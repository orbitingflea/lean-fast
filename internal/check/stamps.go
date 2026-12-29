package check

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const (
	leanStampVersion          = 6
	revDepPrefixScanThreshold = 128
)

type leanStampPayload struct {
	V              int                    `json:"v"`
	IsModule       bool                   `json:"is_module,omitempty"`
	Prelude        bool                   `json:"prelude,omitempty"`
	InspectsAxioms bool                   `json:"inspects_axioms,omitempty"`
	PrintsProofs   bool                   `json:"prints_proofs,omitempty"`
	Imports        []workspace.ImportSpec `json:"imports,omitempty"`
}

// stampMetrics counts persistent file_stamps cache lookups during a Check call.
type stampMetrics struct {
	hits         int
	misses       int
	writes       int
	leanHits     int
	leanMisses   int
	digestHits   int
	digestMisses int
	oleanHits    int
	oleanMisses  int
}

func stampMatchesStat(st store.FileStamp, fi os.FileInfo) bool {
	if fi == nil || fi.IsDir() {
		return false
	}
	m := fsutil.StatInode(fi)
	if !m.Valid {
		return false
	}
	return st.SizeBytes == fi.Size() && st.MtimeNS == fi.ModTime().UnixNano() && st.Ino == m.Ino
}

func sameFileStat(a, b os.FileInfo) bool {
	if a == nil || b == nil || a.IsDir() || b.IsDir() {
		return false
	}
	mA, mB := fsutil.StatInode(a), fsutil.StatInode(b)
	if !mA.Valid || !mB.Valid {
		return a.Size() == b.Size() && a.ModTime().UnixNano() == b.ModTime().UnixNano()
	}
	return mA.Ino == mB.Ino && a.Size() == b.Size() && a.ModTime().UnixNano() == b.ModTime().UnixNano()
}

func encodeLeanStampJSON(pm workspace.PlannedModule) (string, bool) {
	p := leanStampPayload{
		V:              leanStampVersion,
		IsModule:       pm.Header.IsModule,
		Prelude:        pm.Header.Prelude,
		InspectsAxioms: pm.InspectsAxioms,
		PrintsProofs:   pm.PrintsProofs,
		Imports:        pm.Header.Imports,
	}
	raw, err := json.Marshal(p)
	if err != nil {
		return "", false
	}
	return string(raw), true
}

func decodeLeanStampJSON(raw string) (leanStampPayload, bool) {
	trimmed := strings.TrimSpace(raw)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return leanStampPayload{}, false
	}
	var p leanStampPayload
	if err := json.Unmarshal([]byte(trimmed), &p); err != nil {
		return leanStampPayload{}, false
	}
	if p.V != leanStampVersion {
		return leanStampPayload{}, false
	}
	return p, true
}

// syncPlanFileStamps validates and persists SQLite file_stamps entries for
// checked non-volatile .lean files so later daemonless reverse-dependency scans
// can reuse cached headers when (size, mtime_ns, ino) matches.
//
// On a miss, the on-disk file is re-read and bracketed with os.Stat before and
// after reading; the stamp is skipped if the file changed since planning so
// stale imports are never recorded under a newer stat tuple.
func syncPlanFileStamps(ctx context.Context, st *store.Store, plan *workspace.CheckPlan, metrics *stampMetrics) {
	if st == nil || plan == nil || ctx.Err() != nil {
		return
	}

	var leanMods []workspace.PlannedModule
	seenPath := make(map[string]struct{})
	paths := make([]string, 0)

	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if pm.IsVolatile || pm.AbsFile == "" {
				continue
			}
			clean := filepath.Clean(pm.AbsFile)
			if _, dup := seenPath[clean]; dup {
				continue
			}
			seenPath[clean] = struct{}{}
			leanMods = append(leanMods, pm)
			paths = append(paths, clean)
		}
	}
	if len(paths) == 0 {
		return
	}

	existing, err := st.LoadFileStamps(ctx, paths)
	if err != nil {
		return
	}

	var pending []store.FileStamp
	for _, pm := range leanMods {
		if ctx.Err() != nil {
			return
		}
		clean := filepath.Clean(pm.AbsFile)
		fiBefore, sErr := os.Stat(clean)
		if sErr != nil || fiBefore.IsDir() {
			continue
		}
		impJSON, ok := encodeLeanStampJSON(pm)
		if !ok {
			continue
		}
		if prev, hit := existing[clean]; hit && stampMatchesStat(prev, fiBefore) &&
			bytes.Equal(prev.SHA256, pm.SourceHash[:]) && prev.ImportsJSON == impJSON {
			if metrics != nil {
				metrics.hits++
				metrics.leanHits++
			}
			continue
		}
		// Skip writing when the file was modified between PlanCheck reading it
		// and stamping here to avoid pairing stale header imports with a new stat tuple.
		if fiBefore.Size() != int64(len(pm.Source)) {
			continue
		}
		diskSrc, rErr := os.ReadFile(clean)
		if rErr != nil {
			continue
		}
		fiAfter, aErr := os.Stat(clean)
		if aErr != nil || !sameFileStat(fiBefore, fiAfter) {
			continue
		}
		diskHash := sha256.Sum256(diskSrc)
		if !bytes.Equal(diskHash[:], pm.SourceHash[:]) {
			continue
		}
		ino := fsutil.StatInode(fiAfter).Ino
		if metrics != nil {
			metrics.misses++
			metrics.leanMisses++
		}
		pending = append(pending, store.FileStamp{
			Path:        clean,
			SizeBytes:   fiAfter.Size(),
			MtimeNS:     fiAfter.ModTime().UnixNano(),
			Ino:         ino,
			SHA256:      append([]byte(nil), pm.SourceHash[:]...),
			ImportsJSON: impJSON,
		})
	}

	flushPendingStamps(ctx, st, pending, metrics)
}

func revDepScanWorkers() int {
	n := runtime.GOMAXPROCS(0)
	if n < 1 {
		return 1
	}
	if n > 16 {
		return 16
	}
	return n
}

func revDepPrefixBases(projectRoot string, srcDirs []string) []string {
	cleanRoot := filepath.Clean(projectRoot)
	rootPrefix := dirPrefixWithSep(cleanRoot)
	seen := map[string]struct{}{cleanRoot: {}}
	bases := []string{cleanRoot}
	for _, sd := range srcDirs {
		if sd == "" {
			continue
		}
		clean := filepath.Clean(sd)
		if !strings.HasPrefix(clean, rootPrefix) {
			continue
		}
		if _, dup := seen[clean]; dup {
			continue
		}
		seen[clean] = struct{}{}
		bases = append(bases, clean)
	}
	sort.Slice(bases, func(i, j int) bool {
		if len(bases[i]) != len(bases[j]) {
			return len(bases[i]) > len(bases[j])
		}
		return bases[i] < bases[j]
	})
	return bases
}

func loadRevDepFileStamps(
	ctx context.Context,
	st *store.Store,
	layout *workspace.ProjectLayout,
	cleanFiles []string,
	seenFile map[string]struct{},
) map[string]store.FileStamp {
	if st == nil || len(cleanFiles) == 0 || ctx.Err() != nil {
		return nil
	}
	if len(cleanFiles) < revDepPrefixScanThreshold || layout.ProjectRoot == "" {
		existing, _ := st.LoadFileStamps(ctx, cleanFiles)
		return existing
	}

	bases := revDepPrefixBases(layout.ProjectRoot, layout.SrcDirs)
	basePrefixes := make([]string, len(bases))
	for i, b := range bases {
		basePrefixes[i] = dirPrefixWithSep(b)
	}
	sep := string(filepath.Separator)

	groups := make(map[string][]string)
	var exact []string
	for _, p := range cleanFiles {
		matched := false
		for i, bp := range basePrefixes {
			if !strings.HasPrefix(p, bp) {
				continue
			}
			matched = true
			rest := p[len(bp):]
			if sub, _, hasSub := strings.Cut(rest, sep); hasSub && sub != "" {
				dir := filepath.Join(bases[i], sub)
				groups[dir] = append(groups[dir], p)
			} else {
				exact = append(exact, p)
			}
			break
		}
		if !matched {
			exact = append(exact, p)
		}
	}

	var prefixDirs []string
	for dir, members := range groups {
		if len(members) >= revDepPrefixScanThreshold {
			prefixDirs = append(prefixDirs, dir)
		} else {
			exact = append(exact, members...)
		}
	}
	if len(prefixDirs) == 0 {
		existing, _ := st.LoadFileStamps(ctx, cleanFiles)
		return existing
	}
	sort.Strings(prefixDirs)
	var keptPrefixes []string
	for _, dir := range prefixDirs {
		covered := false
		for _, prev := range keptPrefixes {
			if strings.HasPrefix(dir, dirPrefixWithSep(prev)) {
				groups[prev] = append(groups[prev], groups[dir]...)
				covered = true
				break
			}
		}
		if !covered {
			keptPrefixes = append(keptPrefixes, dir)
		}
	}

	existing := make(map[string]store.FileStamp, len(cleanFiles))
	for _, dir := range keptPrefixes {
		if err := st.VisitFileStampsByPrefix(ctx, dir, func(fs store.FileStamp) {
			if _, ok := seenFile[fs.Path]; ok {
				existing[fs.Path] = fs
			}
		}); err != nil {
			if ctx.Err() != nil {
				return nil
			}
			exact = append(exact, groups[dir]...)
		}
	}
	if len(exact) > 0 {
		_ = st.VisitFileStamps(ctx, exact, func(fs store.FileStamp) {
			existing[fs.Path] = fs
		})
	}
	return existing
}

type revDepCachedFileResult struct {
	clean          string
	mod            string
	hdr            workspace.ParsedHeader
	valid          bool
	inspectsAxioms bool
	printsProofs   bool
	hit            bool
	miss           bool
	pending        *store.FileStamp
}

// buildWorkspaceReverseDepsCached constructs WorkspaceReverseDeps while reusing
// cached headers and axiom-inspection flags from SQLite file_stamps when each
// file's (size, mtime_ns, ino) tuple is unchanged across daemonless runs.
func buildWorkspaceReverseDepsCached(
	ctx context.Context,
	st *store.Store,
	layout *workspace.ProjectLayout,
	metrics *stampMetrics,
) (*workspace.WorkspaceReverseDeps, error) {
	if layout == nil || layout.ProjectRoot == "" || (layout.PackageName == "" && len(layout.Libs) == 0) {
		return &workspace.WorkspaceReverseDeps{
			RevImporters:   map[string][]workspace.WorkspaceModuleNode{},
			InspectsAxioms: map[string]bool{},
			PrintsProofs:   map[string]bool{},
			Headers:        map[string]workspace.ParsedHeader{},
		}, nil
	}
	files, err := workspace.EnumerateWorkspaceLeanFiles(layout, layout.ProjectRoot, false)
	if err != nil {
		return nil, err
	}
	cleanFiles := make([]string, 0, len(files))
	seenFile := make(map[string]struct{}, len(files))
	for _, f := range files {
		clean := filepath.Clean(f)
		if _, dup := seenFile[clean]; dup {
			continue
		}
		seenFile[clean] = struct{}{}
		cleanFiles = append(cleanFiles, clean)
	}

	existing := loadRevDepFileStamps(ctx, st, layout, cleanFiles, seenFile)

	results := make([]revDepCachedFileResult, len(cleanFiles))
	if len(cleanFiles) > 0 {
		workers := min(revDepScanWorkers(), len(cleanFiles))
		var nextIdx atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				for {
					if ctx.Err() != nil {
						return
					}
					i := int(nextIdx.Add(1) - 1)
					if i >= len(cleanFiles) {
						return
					}
					clean := cleanFiles[i]
					mod, _ := workspace.MapFileToModule(layout, clean)
					if mod == "" {
						continue
					}
					fiBefore, sErr := os.Stat(clean)
					if sErr != nil || fiBefore.IsDir() {
						continue
					}

					if prev, ok := existing[clean]; ok && stampMatchesStat(prev, fiBefore) && len(prev.SHA256) == sha256.Size {
						if dec, decOK := decodeLeanStampJSON(prev.ImportsJSON); decOK {
							results[i] = revDepCachedFileResult{
								clean: clean,
								mod:   mod,
								hdr: workspace.ParsedHeader{
									IsModule: dec.IsModule,
									Prelude:  dec.Prelude,
									Imports:  dec.Imports,
								},
								valid:          true,
								inspectsAxioms: dec.InspectsAxioms,
								printsProofs:   dec.PrintsProofs,
								hit:            true,
							}
							continue
						}
					}

					src, rErr := os.ReadFile(clean)
					if rErr != nil {
						continue
					}
					an := leanlex.AnalyzeSource(src)
					parsed, hErr := leanlex.ScanHeader(src)
					if hErr != nil {
						continue
					}

					var pendingStamp *store.FileStamp
					if fiAfter, aErr := os.Stat(clean); aErr == nil && sameFileStat(fiBefore, fiAfter) && int64(len(src)) == fiAfter.Size() {
						sum := sha256.Sum256(src)
						if rawJSON, mErr := json.Marshal(leanStampPayload{
							V:              leanStampVersion,
							IsModule:       parsed.IsModule,
							Prelude:        parsed.Prelude,
							InspectsAxioms: an.InspectsAxioms,
							PrintsProofs:   an.PrintsProofs,
							Imports:        parsed.Imports,
						}); mErr == nil {
							ino := fsutil.StatInode(fiAfter).Ino
							pendingStamp = &store.FileStamp{
								Path:        clean,
								SizeBytes:   fiAfter.Size(),
								MtimeNS:     fiAfter.ModTime().UnixNano(),
								Ino:         ino,
								SHA256:      sum[:],
								ImportsJSON: string(rawJSON),
							}
						}
					}
					results[i] = revDepCachedFileResult{
						clean:          clean,
						mod:            mod,
						hdr:            parsed,
						valid:          true,
						inspectsAxioms: an.InspectsAxioms,
						printsProofs:   an.PrintsProofs,
						miss:           true,
						pending:        pendingStamp,
					}
				}
			}()
		}
		wg.Wait()
	}

	if err := ctx.Err(); err != nil {
		return nil, err
	}

	rev := make(map[string][]workspace.WorkspaceModuleNode)
	seenEdge := make(map[string]map[string]bool)
	inspects := make(map[string]bool, len(cleanFiles))
	prints := make(map[string]bool, len(cleanFiles))
	headers := make(map[string]workspace.ParsedHeader, len(cleanFiles))
	var pending []store.FileStamp

	for _, r := range results {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		if !r.valid {
			continue
		}
		if metrics != nil {
			if r.hit {
				metrics.hits++
				metrics.leanHits++
			} else if r.miss {
				metrics.misses++
				metrics.leanMisses++
			}
		}
		if r.pending != nil {
			pending = append(pending, *r.pending)
		}
		if r.inspectsAxioms {
			inspects[r.mod] = true
		}
		if r.printsProofs {
			prints[r.mod] = true
		}
		headers[r.mod] = r.hdr
		node := workspace.WorkspaceModuleNode{Module: r.mod, AbsFile: r.clean}
		for _, imp := range r.hdr.Imports {
			if imp.Module == "" || imp.Module == r.mod {
				continue
			}
			mSeen := seenEdge[imp.Module]
			if mSeen == nil {
				mSeen = make(map[string]bool)
				seenEdge[imp.Module] = mSeen
			}
			if !mSeen[r.mod] {
				mSeen[r.mod] = true
				rev[imp.Module] = append(rev[imp.Module], node)
			}
		}
	}

	for k := range rev {
		nodes := rev[k]
		sort.Slice(nodes, func(i, j int) bool {
			if nodes[i].Module != nodes[j].Module {
				return nodes[i].Module < nodes[j].Module
			}
			return nodes[i].AbsFile < nodes[j].AbsFile
		})
	}

	flushPendingStamps(ctx, st, pending, metrics)

	return &workspace.WorkspaceReverseDeps{
		RevImporters:   rev,
		InspectsAxioms: inspects,
		PrintsProofs:   prints,
		Headers:        headers,
	}, nil
}

func flushPendingStamps(ctx context.Context, st *store.Store, pending []store.FileStamp, metrics *stampMetrics) {
	if st == nil || len(pending) == 0 || ctx.Err() != nil {
		return
	}
	if err := st.UpsertFileStamps(ctx, pending); err == nil {
		if metrics != nil {
			metrics.writes += len(pending)
		}
		_, _ = st.PruneFileStamps(ctx, store.DefaultMaxFileStamps)
	}
}
