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

const leanStampVersion = 1

type leanStampPayload struct {
	V              int                    `json:"v"`
	IsModule       bool                   `json:"is_module,omitempty"`
	Prelude        bool                   `json:"prelude,omitempty"`
	InspectsAxioms bool                   `json:"inspects_axioms,omitempty"`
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
			Headers:        map[string]workspace.ParsedHeader{},
		}, nil
	}
	if err := ctx.Err(); err != nil {
		return nil, err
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

	var existing map[string]store.FileStamp
	if st != nil && len(cleanFiles) > 0 && ctx.Err() == nil {
		existing = loadRevDepFileStamps(ctx, st, layout.ProjectRoot, cleanFiles)
	}

	type revDepFileResult struct {
		ok           bool
		mod          string
		clean        string
		hdr          workspace.ParsedHeader
		inspectsAx   bool
		hit          bool
		miss         bool
		hasPending   bool
		pendingStamp store.FileStamp
	}

	results := make([]revDepFileResult, len(cleanFiles))
	if len(cleanFiles) > 0 {
		workers := runtime.GOMAXPROCS(0)
		if workers > 16 {
			workers = 16
		}
		if workers > len(cleanFiles) {
			workers = len(cleanFiles)
		}
		if workers < 1 {
			workers = 1
		}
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

					var hdr workspace.ParsedHeader
					var inspectsAx bool
					usedCache := false
					if prev, ok := existing[clean]; ok && stampMatchesStat(prev, fiBefore) && len(prev.SHA256) == sha256.Size {
						if dec, decOK := decodeLeanStampJSON(prev.ImportsJSON); decOK {
							hdr = workspace.ParsedHeader{
								IsModule: dec.IsModule,
								Prelude:  dec.Prelude,
								Imports:  dec.Imports,
							}
							inspectsAx = dec.InspectsAxioms
							usedCache = true
						}
					}

					if usedCache {
						results[i] = revDepFileResult{
							ok:         true,
							mod:        mod,
							clean:      clean,
							hdr:        hdr,
							inspectsAx: inspectsAx,
							hit:        true,
						}
						continue
					}

					src, rErr := os.ReadFile(clean)
					if rErr != nil {
						continue
					}
					parsed, hErr := leanlex.ScanHeader(src)
					if hErr != nil {
						continue
					}
					hdr = parsed
					inspectsAx = leanlex.InspectsAxioms(src)

					res := revDepFileResult{
						ok:         true,
						mod:        mod,
						clean:      clean,
						hdr:        hdr,
						inspectsAx: inspectsAx,
						miss:       true,
					}
					// Only persist the file_stamps row when pre- and post-read stats match
					// so concurrent edits cannot cache stale imports under a new tuple.
					if fiAfter, aErr := os.Stat(clean); aErr == nil && sameFileStat(fiBefore, fiAfter) && int64(len(src)) == fiAfter.Size() {
						sum := sha256.Sum256(src)
						if rawJSON, mErr := json.Marshal(leanStampPayload{
							V:              leanStampVersion,
							IsModule:       hdr.IsModule,
							Prelude:        hdr.Prelude,
							InspectsAxioms: inspectsAx,
							Imports:        hdr.Imports,
						}); mErr == nil {
							ino := fsutil.StatInode(fiAfter).Ino
							res.hasPending = true
							res.pendingStamp = store.FileStamp{
								Path:        clean,
								SizeBytes:   fiAfter.Size(),
								MtimeNS:     fiAfter.ModTime().UnixNano(),
								Ino:         ino,
								SHA256:      sum[:],
								ImportsJSON: string(rawJSON),
							}
						}
					}
					results[i] = res
				}
			}()
		}
		wg.Wait()
		if err := ctx.Err(); err != nil {
			return nil, err
		}
	}

	rev := make(map[string][]workspace.WorkspaceModuleNode)
	seenEdge := make(map[string]map[string]bool)
	inspects := make(map[string]bool, len(cleanFiles))
	headers := make(map[string]workspace.ParsedHeader, len(cleanFiles))
	var pending []store.FileStamp

	for _, r := range results {
		if !r.ok {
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
		if r.hasPending {
			pending = append(pending, r.pendingStamp)
		}
		if r.inspectsAx {
			inspects[r.mod] = true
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
		Headers:        headers,
	}, nil
}

// loadRevDepFileStamps loads cached file_stamps for cleanFiles, using a single
// primary-key prefix range scan on large workspaces instead of chunked IN (...)
// queries.
func loadRevDepFileStamps(ctx context.Context, st *store.Store, projectRoot string, cleanFiles []string) map[string]store.FileStamp {
	const prefixScanThreshold = 128
	if projectRoot == "" || len(cleanFiles) <= prefixScanThreshold {
		existing, _ := st.LoadFileStamps(ctx, cleanFiles)
		return existing
	}
	existing, err := st.LoadFileStampsByPrefix(ctx, projectRoot)
	if err != nil {
		fallback, _ := st.LoadFileStamps(ctx, cleanFiles)
		return fallback
	}
	rootPrefix := filepath.Clean(projectRoot)
	sep := string(filepath.Separator)
	if !strings.HasSuffix(rootPrefix, sep) {
		rootPrefix += sep
	}
	var outside []string
	for _, p := range cleanFiles {
		if !strings.HasPrefix(p, rootPrefix) {
			outside = append(outside, p)
		}
	}
	if len(outside) > 0 {
		if extra, eErr := st.LoadFileStamps(ctx, outside); eErr == nil {
			for k, v := range extra {
				existing[k] = v
			}
		}
	}
	return existing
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
