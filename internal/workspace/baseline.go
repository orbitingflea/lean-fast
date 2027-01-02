package workspace

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// ModuleBaseline records the last successfully verified export, axiom, and source hashes for a module.
type ModuleBaseline struct {
	OleanExportHash      string            `json:"olean_export_hash,omitempty"`
	PrivateExportHash    string            `json:"private_export_hash,omitempty"`
	AxiomDigest          string            `json:"axiom_digest,omitempty"`
	SourceHash           string            `json:"source_hash,omitempty"`
	PrivateExportDeps    map[string]bool   `json:"private_export_deps,omitempty"`
	UpstreamExportHashes map[string]string `json:"upstream_export_hashes,omitempty"`
	UpstreamAxiomDigests map[string]string `json:"upstream_axiom_digests,omitempty"`
	UpstreamSourceHashes map[string]string `json:"upstream_source_hashes,omitempty"`
	GitHead              string            `json:"git_head,omitempty"`
	CleanGitHead         string            `json:"clean_git_head,omitempty"`
}

func (b ModuleBaseline) effectiveGitHead() string {
	if b.GitHead != "" {
		return b.GitHead
	}
	return b.CleanGitHead
}

func cloneModuleBaseline(mb ModuleBaseline) ModuleBaseline {
	mb.PrivateExportDeps = maps.Clone(mb.PrivateExportDeps)
	mb.UpstreamExportHashes = maps.Clone(mb.UpstreamExportHashes)
	mb.UpstreamAxiomDigests = maps.Clone(mb.UpstreamAxiomDigests)
	mb.UpstreamSourceHashes = maps.Clone(mb.UpstreamSourceHashes)
	return mb
}

func hasGitMarker(dir string) bool {
	cur := filepath.Clean(dir)
	for {
		if _, err := os.Lstat(filepath.Join(cur, ".git")); err == nil {
			return true
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return false
		}
		cur = parent
	}
}

func baselineGit(ctx context.Context, dir string, args ...string) *exec.Cmd {
	cmd := exec.CommandContext(ctx, "git", append([]string{"--no-optional-locks", "-C", dir}, args...)...)
	var cleanEnv []string
	for _, kv := range os.Environ() {
		k, _, _ := strings.Cut(kv, "=")
		switch k {
		case "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
			"GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE":
			continue
		}
		cleanEnv = append(cleanEnv, kv)
	}
	cmd.Env = append(cleanEnv, "GIT_TERMINAL_PROMPT=0")
	cmd.WaitDelay = time.Second
	return cmd
}

func gitExactDirHeadCommit(ctx context.Context, dir string) string {
	if strings.TrimSpace(dir) == "" {
		return ""
	}
	cleanDir := filepath.Clean(dir)
	if _, err := os.Lstat(filepath.Join(cleanDir, ".git")); err != nil {
		return ""
	}
	realDir := cleanDir
	if r, err := filepath.EvalSymlinks(cleanDir); err == nil {
		realDir = r
	}
	cmd := baselineGit(ctx, realDir, "rev-parse", "--verify", "--quiet", "HEAD")
	if parent := filepath.Dir(realDir); parent != realDir {
		cmd.Env = append(cmd.Env, "GIT_CEILING_DIRECTORIES="+parent)
	}
	out, err := cmd.Output()
	if err != nil {
		return ""
	}
	return strings.ToLower(strings.TrimSpace(string(out)))
}

func gitHeadCommit(ctx context.Context, dir string) string {
	if strings.TrimSpace(dir) == "" || !hasGitMarker(dir) {
		return ""
	}
	out, err := baselineGit(ctx, dir, "rev-parse", "--verify", "HEAD").Output()
	if err != nil {
		return ""
	}
	return strings.TrimSpace(string(out))
}

func gitCleanHeadCommit(ctx context.Context, dir string, plan *CheckPlan) string {
	head := gitHeadCommit(ctx, dir)
	if head == "" {
		return ""
	}
	return gitCleanHeadCommitForHead(ctx, dir, head, plan)
}

func gitCleanHeadCommitForHead(ctx context.Context, dir, head string, plan *CheckPlan) string {
	if head == "" {
		return ""
	}
	out, err := baselineGit(ctx, dir, "status", "--porcelain=v1", "-z", "--untracked-files=all").Output()
	if err != nil {
		return ""
	}
	entries := bytes.Split(out, []byte{0})
	for i := 0; i < len(entries); i++ {
		e := entries[i]
		if len(e) < 4 {
			continue
		}
		if !isIgnoredGitStatusPath(filepath.ToSlash(string(e[3:]))) {
			return ""
		}
		x, y := e[0], e[1]
		if (x == 'R' || x == 'C' || y == 'R' || y == 'C') && i+1 < len(entries) {
			i++
			if !isIgnoredGitStatusPath(filepath.ToSlash(string(entries[i]))) {
				return ""
			}
		}
	}
	if !plannedSourcesMatchCommit(ctx, dir, head, plan) {
		return ""
	}
	return head
}

type plannedCommitBlob struct {
	size   int64
	sha256 [32]byte
}

func decodeTrackedAssetSHA256(st TrackedAssetStamp) ([32]byte, bool) {
	var out [32]byte
	if st.Size < 0 || len(st.SHA256) != 64 {
		return out, false
	}
	n, err := hex.Decode(out[:], []byte(st.SHA256))
	return out, err == nil && n == len(out)
}

func plannedSourcesMatchCommit(ctx context.Context, dir, head string, plan *CheckPlan) bool {
	var requests strings.Builder
	var blobs []plannedCommitBlob
	addBlob := func(absPath string, size int64, sum [32]byte) bool {
		if ctx.Err() != nil || absPath == "" || size < 0 {
			return false
		}
		rel, err := filepath.Rel(dir, absPath)
		if err != nil || strings.ContainsAny(rel, "\r\n") {
			return false
		}
		fmt.Fprintf(&requests, "%s:./%s\n", head, filepath.ToSlash(rel))
		blobs = append(blobs, plannedCommitBlob{size: size, sha256: sum})
		return true
	}
	for _, level := range plan.Levels {
		for _, pm := range level {
			if pm.AbsFile != "" || pm.Source != nil {
				if !addBlob(pm.AbsFile, int64(len(pm.Source)), sha256.Sum256(pm.Source)) {
					return false
				}
			}
			an := pm.Analysis
			if !pm.HasAnalysis && pm.Source != nil {
				an = leanlex.AnalyzeSource(pm.Source)
			}
			if an.NonLiteralInclude {
				return false
			}
			var checkedKeys map[string]struct{}
			if len(an.LiteralIncludePaths) > 0 {
				checkedKeys = make(map[string]struct{}, len(an.LiteralIncludePaths))
				for _, rawRel := range an.LiteralIncludePaths {
					absAsset := resolveTrackedAssetPath(dir, pm.AbsFile, rawRel)
					key := trackedAssetKey(dir, absAsset, rawRel)
					checkedKeys[key] = struct{}{}
					st, ok := pm.TrackedAssets[key]
					if !ok {
						return false
					}
					sum, ok := decodeTrackedAssetSHA256(st)
					if !ok || !addBlob(absAsset, st.Size, sum) {
						return false
					}
				}
			}
			for _, k := range slices.Sorted(maps.Keys(pm.TrackedAssets)) {
				if _, done := checkedKeys[k]; done {
					continue
				}
				st := pm.TrackedAssets[k]
				sum, ok := decodeTrackedAssetSHA256(st)
				if !ok || !addBlob(ResolveProjectBinaryPath(dir, filepath.FromSlash(k)), st.Size, sum) {
					return false
				}
			}
		}
	}
	if len(blobs) == 0 {
		return true
	}
	cmdCtx, cancel := context.WithCancel(ctx)
	defer cancel()
	cmd := baselineGit(cmdCtx, dir, "cat-file", "--batch=%(objecttype) %(objectsize)")
	cmd.Stdin = strings.NewReader(requests.String())
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return false
	}
	if err := cmd.Start(); err != nil {
		return false
	}
	br := bufio.NewReader(stdout)
	h := sha256.New()
	var sum [32]byte
	matched := true
	for _, want := range blobs {
		header, err := br.ReadString('\n')
		if err != nil || header != fmt.Sprintf("blob %d\n", want.size) {
			matched = false
			break
		}
		h.Reset()
		if n, err := io.CopyN(h, br, want.size); err != nil || n != want.size {
			matched = false
			break
		}
		if nl, err := br.ReadByte(); err != nil || nl != '\n' {
			matched = false
			break
		}
		h.Sum(sum[:0])
		if sum != want.sha256 {
			matched = false
			break
		}
	}
	if matched {
		if _, err := br.ReadByte(); !errors.Is(err, io.EOF) {
			matched = false
		}
	}
	if !matched {
		cancel()
	}
	if err := cmd.Wait(); err != nil {
		return false
	}
	return matched
}

// effectivePrivateExportHash returns the private export hash when present, falling back to OleanExportHash.
func (b ModuleBaseline) effectivePrivateExportHash() string {
	if b.PrivateExportHash != "" {
		return b.PrivateExportHash
	}
	return b.OleanExportHash
}

type cachedBaselineFile struct {
	stamp fsutil.StrictFileStamp
	data  map[string]ModuleBaseline
}

// BaselineStore persists per-worktree `last_hashes.json` baselines. A single
// instance is not safe for concurrent use (each Check call owns one and uses it
// serially); Update serializes concurrent writers to the same baseline file
// across stores and processes via an advisory file lock.
type BaselineStore struct {
	ctx             context.Context
	files           map[string]cachedBaselineFile
	loadedDonorRoot string
	loadedDonorHead string
	loadedDonor     map[string]ModuleBaseline
}

var (
	baselineLockTimeout = 30 * time.Second
	baselineFallbackMu  sync.Mutex
)

func lockBaselinePath(ctx context.Context, p string) (func(), bool) {
	ctx, cancel := context.WithTimeout(ctx, baselineLockTimeout)
	defer cancel()
	unlock, err := fsutil.AcquireFileLock(ctx, p+".lock")
	if err == nil {
		return unlock, true
	}
	if errors.Is(err, fsutil.ErrFlockUnsupported) {
		baselineFallbackMu.Lock()
		return baselineFallbackMu.Unlock, true
	}
	return nil, false
}

// NewBaselineStore initializes a BaselineStore.
func NewBaselineStore() *BaselineStore {
	return NewBaselineStoreWithContext(context.Background())
}

func NewBaselineStoreWithContext(ctx context.Context) *BaselineStore {
	return &BaselineStore{ctx: ctx}
}

func (b *BaselineStore) putCache(p string, stamp fsutil.StrictFileStamp, data map[string]ModuleBaseline) {
	if b.files == nil {
		b.files = make(map[string]cachedBaselineFile, 2)
	}
	b.files[p] = cachedBaselineFile{stamp: stamp, data: data}
}

func (b *BaselineStore) readPath(p string) (map[string]ModuleBaseline, bool) {
	st, err := os.Stat(p)
	if err != nil || !st.Mode().IsRegular() {
		delete(b.files, p)
		return nil, false
	}
	stamp, hasStamp := fsutil.StrictStampFromStat(st)
	if hasStamp {
		if entry, ok := b.files[p]; ok && entry.stamp == stamp {
			return entry.data, true
		}
	}
	delete(b.files, p)
	f, err := os.Open(p)
	if err != nil {
		return nil, false
	}
	raw, readErr := io.ReadAll(f)
	fdSt, fdErr := f.Stat()
	_ = f.Close()
	var m map[string]ModuleBaseline
	if readErr != nil || json.Unmarshal(raw, &m) != nil || m == nil {
		return nil, false
	}
	if hasStamp && fdErr == nil {
		fdStamp, fdOK := fsutil.StrictStampFromStat(fdSt)
		if postSt, sErr := os.Stat(p); fdOK && fdStamp == stamp && sErr == nil {
			if postStamp, postOK := fsutil.StrictStampFromStat(postSt); postOK && postStamp == stamp {
				b.putCache(p, stamp, m)
			}
		}
	}
	return m, true
}

func (b *BaselineStore) donorBaseline(root, head string) map[string]ModuleBaseline {
	if head == "" {
		return nil
	}
	data, _ := b.readPath(filepath.Join(root, "last_hashes.json"))
	for _, mb := range data {
		if mb.CleanGitHead != head {
			return nil
		}
	}
	return data
}

func localBaselineMatchesHead(mb ModuleBaseline, projectRoot, head string) bool {
	if head != "" {
		return mb.effectiveGitHead() == head
	}
	return projectRoot == "" || mb.effectiveGitHead() == ""
}

// Load merges the donor worktree baseline (if compatible) with the current worktree's baseline.
// In git repositories, local worktree records are scoped to the current HEAD commit so entries
// written on another commit cannot suppress ripples after switching branches or commits.
func (b *BaselineStore) Load(layout *ProjectLayout) map[string]ModuleBaseline {
	if layout == nil {
		return make(map[string]ModuleBaseline)
	}
	if b.ctx != nil && b.ctx.Err() != nil {
		return make(map[string]ModuleBaseline)
	}
	wtRootDir := string(layout.OverlayRoot)
	var donorRoot string
	if layout.DonorOverlayLib != "" {
		if root := filepath.Dir(filepath.Dir(string(layout.DonorOverlayLib))); root != wtRootDir {
			donorRoot = root
		}
	}
	var wt map[string]ModuleBaseline
	if wtRootDir != "" {
		wt, _ = b.readPath(filepath.Join(wtRootDir, "last_hashes.json"))
	}
	head := ""
	if layout.ProjectRoot != "" && (donorRoot != "" || len(wt) > 0) {
		head = gitHeadCommit(b.ctx, layout.ProjectRoot)
		if b.ctx != nil && b.ctx.Err() != nil {
			return make(map[string]ModuleBaseline)
		}
	}
	var donor map[string]ModuleBaseline
	if donorRoot != "" {
		donor = b.donorBaseline(donorRoot, head)
		if len(donor) > 0 {
			b.loadedDonorRoot = donorRoot
			b.loadedDonorHead = head
			b.loadedDonor = donor
		} else if b.loadedDonorRoot != donorRoot || b.loadedDonorHead != head {
			b.loadedDonorRoot = ""
			b.loadedDonorHead = ""
			b.loadedDonor = nil
		}
	}
	out := make(map[string]ModuleBaseline, max(len(donor), len(wt)))
	maps.Copy(out, donor)
	for mod, mb := range wt {
		if !localBaselineMatchesHead(mb, layout.ProjectRoot, head) {
			continue
		}
		out[mod] = mb
	}
	return out
}

func effectiveSourceHash(pm *PlannedModule, res ResolvedModuleArtifact) string {
	if res.SourceHash != "" {
		return res.SourceHash
	}
	if pm != nil && pm.SourceHash != (Hash256{}) {
		return pm.SourceHash.Hex()
	}
	return ""
}

func moduleBaselineEqual(a, b ModuleBaseline) bool {
	return a.OleanExportHash == b.OleanExportHash &&
		a.PrivateExportHash == b.PrivateExportHash &&
		a.AxiomDigest == b.AxiomDigest &&
		a.SourceHash == b.SourceHash &&
		a.GitHead == b.GitHead &&
		a.CleanGitHead == b.CleanGitHead &&
		maps.Equal(a.PrivateExportDeps, b.PrivateExportDeps) &&
		maps.Equal(a.UpstreamExportHashes, b.UpstreamExportHashes) &&
		maps.Equal(a.UpstreamAxiomDigests, b.UpstreamAxiomDigests) &&
		maps.Equal(a.UpstreamSourceHashes, b.UpstreamSourceHashes)
}

func baselineMatches(prev ModuleBaseline, pm *PlannedModule, res ResolvedModuleArtifact, resolved map[string]ResolvedModuleArtifact, inspectsAxioms, printsProofs bool, gitHead, cleanHead string) bool {
	if prev.OleanExportHash != res.OleanExportHash || prev.PrivateExportHash != res.effectivePrivateExportHash() || prev.AxiomDigest != res.AxiomDigest || prev.SourceHash != effectiveSourceHash(pm, res) || prev.GitHead != gitHead || prev.CleanGitHead != cleanHead {
		return false
	}
	privCount, expCount := 0, 0
	matchExp := func(d string) bool {
		if dr, ok := resolved[d]; ok {
			if h := EffectiveUpstreamExportHash(pm, d, dr); h != "" {
				expCount++
				return prev.UpstreamExportHashes[d] == h
			}
		}
		return true
	}
	for d, isPriv := range pm.PrivateExportDeps {
		if isPriv {
			if !prev.PrivateExportDeps[d] || !matchExp(d) {
				return false
			}
			privCount++
		}
	}
	if len(prev.PrivateExportDeps) != privCount {
		return false
	}
	for i, d := range pm.LocalDeps {
		if (i > 0 && d <= pm.LocalDeps[i-1]) || (!pm.PrivateExportDeps[d] && !matchExp(d)) {
			return false
		}
	}
	if len(prev.UpstreamExportHashes) != expCount {
		return false
	}
	if !inspectsAxioms {
		if len(prev.UpstreamAxiomDigests) != 0 {
			return false
		}
	} else {
		axCount := 0
		for i, td := range pm.TransitiveDeps {
			if i > 0 && td <= pm.TransitiveDeps[i-1] {
				return false
			}
			if r, ok := resolved[td]; ok && r.AxiomDigest != "" {
				if prev.UpstreamAxiomDigests[td] != r.AxiomDigest {
					return false
				}
				axCount++
			}
		}
		if len(prev.UpstreamAxiomDigests) != axCount {
			return false
		}
	}
	if !printsProofs {
		return len(prev.UpstreamSourceHashes) == 0
	}
	srcCount := 0
	for i, td := range pm.TransitiveDeps {
		if i > 0 && td <= pm.TransitiveDeps[i-1] {
			return false
		}
		if r, ok := resolved[td]; ok && r.SourceHash != "" {
			if prev.UpstreamSourceHashes[td] != r.SourceHash {
				return false
			}
			srcCount++
		}
	}
	return len(prev.UpstreamSourceHashes) == srcCount
}

// Update persists updated baseline hashes for every module in okMods checked during a wave.
func (b *BaselineStore) Update(
	layout *ProjectLayout,
	plan *CheckPlan,
	okMods map[string]bool,
	resolved map[string]ResolvedModuleArtifact,
) {
	if layout == nil || plan == nil || len(resolved) == 0 || len(okMods) == 0 {
		return
	}
	wtRootDir := string(layout.OverlayRoot)
	if wtRootDir == "" {
		return
	}
	hasCandidate := false
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if !okMods[pm.Module] {
				continue
			}
			if _, ok := resolved[pm.Module]; ok {
				hasCandidate = true
				break
			}
		}
		if hasCandidate {
			break
		}
	}
	if !hasCandidate {
		return
	}
	head := gitHeadCommit(b.ctx, layout.ProjectRoot)
	cleanHead := ""
	if head != "" {
		cleanHead = gitCleanHeadCommitForHead(b.ctx, layout.ProjectRoot, head, plan)
	}
	if b.ctx != nil && b.ctx.Err() != nil {
		return
	}
	p := filepath.Join(wtRootDir, "last_hashes.json")
	unlock, ok := lockBaselinePath(b.ctx, p)
	if !ok {
		return
	}
	defer unlock()

	rawExisting, existed := b.readPath(p)
	existing := make(map[string]ModuleBaseline, len(rawExisting)+len(okMods))
	dirty := false
	pruned := false
	for mod, mb := range rawExisting {
		if !localBaselineMatchesHead(mb, layout.ProjectRoot, head) {
			dirty = true
			pruned = true
			continue
		}
		existing[mod] = mb
	}
	if pruned && !plan.All {
		cleanHead = ""
	}
	if dirty {
		delete(b.files, p)
	}
	var updated map[string]bool
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if !okMods[pm.Module] {
				continue
			}
			res, ok := resolved[pm.Module]
			if !ok {
				continue
			}
			var fallbackAn leanlex.SourceAnalysis
			hasFallbackAn := false
			getFallbackAn := func() leanlex.SourceAnalysis {
				if !hasFallbackAn {
					fallbackAn = leanlex.AnalyzeSource(pm.Source)
					hasFallbackAn = true
				}
				return fallbackAn
			}
			inspectsAxioms := pm.InspectsAxioms || (!pm.HasAnalysis && getFallbackAn().InspectsAxioms)
			printsProofs := pm.PrintsProofs || (!pm.HasAnalysis && getFallbackAn().PrintsProofs)
			prev, hasPrev := existing[pm.Module]
			if existed && hasPrev && baselineMatches(prev, &pm, res, resolved, inspectsAxioms, printsProofs, head, cleanHead) {
				continue
			}
			var upExp map[string]string
			var privDeps map[string]bool
			addUpExp := func(d string) {
				if dr, ok := resolved[d]; ok {
					if h := EffectiveUpstreamExportHash(&pm, d, dr); h != "" {
						if upExp == nil {
							upExp = make(map[string]string, len(pm.LocalDeps)+len(pm.PrivateExportDeps))
						}
						upExp[d] = h
					}
				}
			}
			for _, d := range pm.LocalDeps {
				addUpExp(d)
			}
			for d, isPriv := range pm.PrivateExportDeps {
				if isPriv {
					if privDeps == nil {
						privDeps = make(map[string]bool, len(pm.PrivateExportDeps))
					}
					privDeps[d] = true
					if _, seen := upExp[d]; !seen {
						addUpExp(d)
					}
				}
			}
			var upAx map[string]string
			if inspectsAxioms {
				upAx = BuildUpstreamAxiomDigests(pm.TransitiveDeps, resolved)
			}
			var upSrc map[string]string
			if printsProofs {
				upSrc = buildUpstreamSourceHashes(pm.TransitiveDeps, resolved)
			}
			next := ModuleBaseline{
				OleanExportHash:      res.OleanExportHash,
				PrivateExportHash:    res.effectivePrivateExportHash(),
				AxiomDigest:          res.AxiomDigest,
				SourceHash:           effectiveSourceHash(&pm, res),
				PrivateExportDeps:    privDeps,
				UpstreamExportHashes: upExp,
				UpstreamAxiomDigests: upAx,
				UpstreamSourceHashes: upSrc,
				GitHead:              head,
				CleanGitHead:         cleanHead,
			}
			if existed && hasPrev && moduleBaselineEqual(prev, next) {
				continue
			}
			if !dirty {
				delete(b.files, p)
				dirty = true
			}
			if updated == nil {
				updated = make(map[string]bool, len(okMods))
			}
			updated[pm.Module] = true
			existing[pm.Module] = next
		}
	}
	if !dirty {
		return
	}
	if head != "" && layout.DonorOverlayLib != "" {
		if donorRoot := filepath.Dir(filepath.Dir(string(layout.DonorOverlayLib))); donorRoot != wtRootDir {
			donor := b.donorBaseline(donorRoot, head)
			if len(donor) == 0 && b.loadedDonorRoot == donorRoot && b.loadedDonorHead == head {
				donor = b.loadedDonor
			}
			if len(donor) > 0 {
				materializedCleanHead := ""
				if cleanHead == head {
					materializedCleanHead = head
				}
				for mod, dmb := range donor {
					if updated[mod] {
						continue
					}
					if _, hasPrev := existing[mod]; hasPrev {
						continue
					}
					cloned := cloneModuleBaseline(dmb)
					cloned.GitHead = head
					cloned.CleanGitHead = materializedCleanHead
					existing[mod] = cloned
				}
			}
		}
	}
	if err := fsutil.WriteJSONAtomic(p, existing); err != nil {
		return
	}
	if st, err := os.Stat(p); err == nil {
		if stamp, ok := fsutil.StrictStampFromStat(st); ok {
			b.putCache(p, stamp, existing)
		}
	}
}

// BuildUpstreamAxiomDigests builds a snapshot map of transitive dependency axiom digests.
func BuildUpstreamAxiomDigests(transDeps []string, resolved map[string]ResolvedModuleArtifact) map[string]string {
	if len(transDeps) == 0 {
		return nil
	}
	out := make(map[string]string, len(transDeps))
	for _, td := range transDeps {
		if r, ok := resolved[td]; ok && r.AxiomDigest != "" {
			out[td] = r.AxiomDigest
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func buildUpstreamSourceHashes(transDeps []string, resolved map[string]ResolvedModuleArtifact) map[string]string {
	if len(transDeps) == 0 {
		return nil
	}
	out := make(map[string]string, len(transDeps))
	for _, td := range transDeps {
		if r, ok := resolved[td]; ok && r.SourceHash != "" {
			out[td] = r.SourceHash
		}
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// WorkspaceModuleNode identifies a Lean module and its file path in the workspace.
type WorkspaceModuleNode struct {
	Module  string
	AbsFile string
}

// WorkspaceReverseDeps maps workspace modules to their reverse importers, parsed headers, axiom inspectors, and proof printers.
// Its maps are read-only once constructed; it is not safe for concurrent use.
type WorkspaceReverseDeps struct {
	RevImporters   map[string][]WorkspaceModuleNode
	InspectsAxioms map[string]bool
	PrintsProofs   map[string]bool
	Headers        map[string]ParsedHeader

	accessIdx *importAccessIndex
}

type revImpEdge struct {
	id   int
	node WorkspaceModuleNode
}

// importAccessIndex stores a compact integer-indexed reverse graph derived lazily from
// WorkspaceReverseDeps. In computeImportAccess, states[target].ImportAll is true for consumer iff
// both consumer and target are in Headers and either:
//   - consumer is a `module` file with a non-empty directed path of ImportAll edges to target in Headers, or
//   - consumer is a non-`module` file with any non-empty directed path to target in Headers.
type importAccessIndex struct {
	modToID              map[string]int
	inHeaders            []bool
	isModule             []bool
	inspectsAxioms       []bool
	printsProofs         []bool
	revPriv              [][]int        // reverse ImportAll edges within Headers
	revAll               [][]int        // reverse all edges within Headers (nil when !hasNonModule)
	revImp               [][]revImpEdge // integer-indexed copy of RevImporters
	nodeByID             []WorkspaceModuleNode
	hasNonModule         bool
	hasAnyAxiomInspector bool
	hasAnyProofPrinter   bool
	headersInRev         bool
	uniqueNodePerMod     bool
}

func (w *WorkspaceReverseDeps) getAccessIndex() *importAccessIndex {
	if w.accessIdx != nil {
		return w.accessIdx
	}
	idx := buildImportAccessIndex(w)
	w.accessIdx = idx
	return idx
}

func buildImportAccessIndex(w *WorkspaceReverseDeps) *importAccessIndex {
	capHint := len(w.Headers)
	if len(w.RevImporters) > capHint {
		capHint = len(w.RevImporters)
	}
	modToID := make(map[string]int, capHint)
	intern := func(mod string) int {
		if id, ok := modToID[mod]; ok {
			return id
		}
		id := len(modToID)
		modToID[mod] = id
		return id
	}

	hasNonModule := false
	for mod, hdr := range w.Headers {
		intern(mod)
		if !hdr.IsModule {
			hasNonModule = true
		}
	}
	for mod, nodes := range w.RevImporters {
		intern(mod)
		for _, n := range nodes {
			intern(n.Module)
		}
	}

	n := len(modToID)
	inHeaders := make([]bool, n)
	isModule := make([]bool, n)
	inspectsAxioms := make([]bool, n)
	printsProofs := make([]bool, n)
	revPriv := make([][]int, n)
	var revAll [][]int
	if hasNonModule {
		revAll = make([][]int, n)
	}
	revImp := make([][]revImpEdge, n)
	nodeByID := make([]WorkspaceModuleNode, n)
	hasNode := make([]bool, n)
	uniqueNodePerMod := true

	for mod, hdr := range w.Headers {
		id := modToID[mod]
		inHeaders[id] = true
		isModule[id] = hdr.IsModule
	}
	hasAnyAxiomInspector := false
	for mod, yes := range w.InspectsAxioms {
		if !yes {
			continue
		}
		if id, ok := modToID[mod]; ok {
			inspectsAxioms[id] = true
			hasAnyAxiomInspector = true
		}
	}
	hasAnyProofPrinter := false
	for mod, yes := range w.PrintsProofs {
		if !yes {
			continue
		}
		if id, ok := modToID[mod]; ok {
			printsProofs[id] = true
			hasAnyProofPrinter = true
		}
	}

	for mod, nodes := range w.RevImporters {
		if len(nodes) == 0 {
			continue
		}
		id := modToID[mod]
		edges := make([]revImpEdge, len(nodes))
		for i, node := range nodes {
			nid := modToID[node.Module]
			edges[i] = revImpEdge{id: nid, node: node}
			if !hasNode[nid] {
				hasNode[nid] = true
				nodeByID[nid] = node
			} else if nodeByID[nid] != node {
				uniqueNodePerMod = false
			}
		}
		revImp[id] = edges
	}

	seenPriv := make([]int, n)
	var seenAll []int
	if hasNonModule {
		seenAll = make([]int, n)
	}
	for mod, hdr := range w.Headers {
		u := modToID[mod]
		stamp := u + 1
		for _, imp := range hdr.Imports {
			v, ok := modToID[imp.Module]
			if !ok || !inHeaders[v] {
				continue
			}
			if imp.ImportAll && seenPriv[v] != stamp {
				seenPriv[v] = stamp
				revPriv[v] = append(revPriv[v], u)
			}
			if hasNonModule && seenAll[v] != stamp {
				seenAll[v] = stamp
				revAll[v] = append(revAll[v], u)
			}
		}
	}

	headersInRev := uniqueNodePerMod
	if headersInRev {
		inRevStamp := make([]int, n)
		checkGraph := revPriv
		if hasNonModule {
			checkGraph = revAll
		}
		for v := 0; v < n && headersInRev; v++ {
			if !inHeaders[v] || len(checkGraph[v]) == 0 {
				continue
			}
			stamp := v + 1
			for _, e := range revImp[v] {
				inRevStamp[e.id] = stamp
			}
			for _, u := range checkGraph[v] {
				if u != v && inRevStamp[u] != stamp {
					headersInRev = false
					break
				}
			}
		}
	}

	return &importAccessIndex{
		modToID:              modToID,
		inHeaders:            inHeaders,
		isModule:             isModule,
		inspectsAxioms:       inspectsAxioms,
		printsProofs:         printsProofs,
		revPriv:              revPriv,
		revAll:               revAll,
		revImp:               revImp,
		nodeByID:             nodeByID,
		hasNonModule:         hasNonModule,
		hasAnyAxiomInspector: hasAnyAxiomInspector,
		hasAnyProofPrinter:   hasAnyProofPrinter,
		headersInRev:         headersInRev,
		uniqueNodePerMod:     uniqueNodePerMod,
	}
}

func canReachReverse(rev [][]int, startID, wantID int) bool {
	direct := rev[startID]
	if len(direct) == 0 {
		return false
	}
	visited := make([]bool, len(rev))
	queue := make([]int, 0, len(direct))
	for _, u := range direct {
		if u == wantID {
			return true
		}
		if !visited[u] {
			visited[u] = true
			queue = append(queue, u)
		}
	}
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		for _, nxt := range rev[cur] {
			if nxt == wantID {
				return true
			}
			if !visited[nxt] {
				visited[nxt] = true
				queue = append(queue, nxt)
			}
		}
	}
	return false
}

func markReverseReachable(rev [][]int, startID int, stamp []uint32, gen uint32, queue []int) []int {
	queue = queue[:0]
	for _, u := range rev[startID] {
		if stamp[u] != gen {
			stamp[u] = gen
			queue = append(queue, u)
		}
	}
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		for _, nxt := range rev[cur] {
			if stamp[nxt] != gen {
				stamp[nxt] = gen
				queue = append(queue, nxt)
			}
		}
	}
	return queue
}

func nextEpoch(gen *uint32, stamp []uint32) uint32 {
	*gen++
	if *gen == 0 {
		clear(stamp)
		*gen = 1
	}
	return *gen
}

type scannedRevDepFile struct {
	clean          string
	mod            string
	hdr            ParsedHeader
	hasHeader      bool
	inspectsAxioms bool
	printsProofs   bool
}

// buildWorkspaceReverseDeps scans all workspace Lean files to construct reverse importer edges.
func buildWorkspaceReverseDeps(layout *ProjectLayout) (*WorkspaceReverseDeps, error) {
	if layout == nil || layout.ProjectRoot == "" || (layout.PackageName == "" && len(layout.Libs) == 0) {
		return &WorkspaceReverseDeps{
			RevImporters:   map[string][]WorkspaceModuleNode{},
			InspectsAxioms: map[string]bool{},
			PrintsProofs:   map[string]bool{},
			Headers:        map[string]ParsedHeader{},
		}, nil
	}
	files, err := EnumerateWorkspaceLeanFiles(layout, layout.ProjectRoot, false)
	if err != nil {
		return nil, err
	}
	results := make([]scannedRevDepFile, len(files))
	if len(files) > 0 {
		workers := min(walkLeanWorkers(), len(files))
		var nextIdx atomic.Int64
		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				for {
					i := int(nextIdx.Add(1) - 1)
					if i >= len(files) {
						return
					}
					clean := filepath.Clean(files[i])
					src, rErr := os.ReadFile(clean)
					if rErr != nil {
						continue
					}
					mod, _ := MapFileToModule(layout, clean)
					if mod == "" {
						continue
					}
					an := leanlex.AnalyzeSource(src)
					res := scannedRevDepFile{
						clean:          clean,
						mod:            mod,
						inspectsAxioms: an.InspectsAxioms,
						printsProofs:   an.PrintsProofs,
					}
					if hdr, hErr := leanlex.ScanHeader(src); hErr == nil {
						res.hdr = hdr
						res.hasHeader = true
					}
					results[i] = res
				}
			}()
		}
		wg.Wait()
	}

	rev := make(map[string][]WorkspaceModuleNode)
	seenEdge := make(map[string]map[string]bool)
	inspects := make(map[string]bool, len(files))
	prints := make(map[string]bool, len(files))
	headers := make(map[string]ParsedHeader, len(files))
	for _, r := range results {
		if r.mod == "" {
			continue
		}
		if r.inspectsAxioms {
			inspects[r.mod] = true
		}
		if r.printsProofs {
			prints[r.mod] = true
		}
		if !r.hasHeader {
			continue
		}
		headers[r.mod] = r.hdr
		node := WorkspaceModuleNode{Module: r.mod, AbsFile: r.clean}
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
		sortWorkspaceModuleNodes(rev[k])
	}
	return &WorkspaceReverseDeps{
		RevImporters:   rev,
		InspectsAxioms: inspects,
		PrintsProofs:   prints,
		Headers:        headers,
	}, nil
}

func sortWorkspaceModuleNodes(nodes []WorkspaceModuleNode) {
	sort.Slice(nodes, func(i, j int) bool {
		if nodes[i].Module != nodes[j].Module {
			return nodes[i].Module < nodes[j].Module
		}
		return nodes[i].AbsFile < nodes[j].AbsFile
	})
}

// usesPrivateExport reports whether consumerMod observes targetMod's private/`import all` environment.
func (w *WorkspaceReverseDeps) usesPrivateExport(consumerMod, targetMod string) bool {
	if w == nil || len(w.Headers) == 0 {
		return false
	}
	idx := w.getAccessIndex()
	cID, okC := idx.modToID[consumerMod]
	if !okC || !idx.inHeaders[cID] {
		return false
	}
	tID, okT := idx.modToID[targetMod]
	if !okT || !idx.inHeaders[tID] {
		return false
	}
	if idx.isModule[cID] {
		return canReachReverse(idx.revPriv, tID, cID)
	}
	return canReachReverse(idx.revAll, tID, cID)
}

// directImporters returns all workspace modules that directly import mod.
func (w *WorkspaceReverseDeps) directImporters(mod string) []WorkspaceModuleNode {
	if w == nil {
		return nil
	}
	return w.RevImporters[mod]
}

// transitiveAxiomInspectors returns all transitive reverse importers that contain axiom queries.
func (w *WorkspaceReverseDeps) transitiveAxiomInspectors(rootMod string) []WorkspaceModuleNode {
	if w == nil || len(w.RevImporters) == 0 {
		return nil
	}
	idx := w.getAccessIndex()
	if !idx.hasAnyAxiomInspector {
		return nil
	}
	rootID, ok := idx.modToID[rootMod]
	if !ok || len(idx.revImp[rootID]) == 0 {
		return nil
	}
	visited := make([]bool, len(idx.inHeaders))
	visited[rootID] = true
	queue := append([]revImpEdge(nil), idx.revImp[rootID]...)
	var out []WorkspaceModuleNode
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		if visited[cur.id] {
			continue
		}
		visited[cur.id] = true
		if idx.inspectsAxioms[cur.id] {
			out = append(out, cur.node)
		}
		for _, nxt := range idx.revImp[cur.id] {
			if !visited[nxt.id] {
				queue = append(queue, nxt)
			}
		}
	}
	sortWorkspaceModuleNodes(out)
	return out
}

// privateImporters returns all transitive reverse importers that observe rootMod's private/`import all` environment.
func (w *WorkspaceReverseDeps) privateImporters(rootMod string) []WorkspaceModuleNode {
	if w == nil || len(w.RevImporters) == 0 || len(w.Headers) == 0 {
		return nil
	}
	idx := w.getAccessIndex()
	rootID, ok := idx.modToID[rootMod]
	if !ok || !idx.inHeaders[rootID] {
		return nil
	}
	if !idx.hasNonModule && len(idx.revPriv[rootID]) == 0 {
		return nil
	}

	n := len(idx.inHeaders)
	privStamp := make([]uint32, n)
	privNodes := markReverseReachable(idx.revPriv, rootID, privStamp, 1, nil)
	var allStamp []uint32
	var allNodes []int
	if idx.hasNonModule {
		allStamp = make([]uint32, n)
		allNodes = markReverseReachable(idx.revAll, rootID, allStamp, 1, nil)
	}

	var out []WorkspaceModuleNode
	if idx.headersInRev && idx.uniqueNodePerMod {
		if !idx.hasNonModule {
			for _, u := range privNodes {
				if u != rootID {
					out = append(out, idx.nodeByID[u])
				}
			}
		} else {
			for _, u := range allNodes {
				if u != rootID && (!idx.isModule[u] || privStamp[u] == 1) {
					out = append(out, idx.nodeByID[u])
				}
			}
		}
		sortWorkspaceModuleNodes(out)
		return out
	}

	visited := make([]bool, n)
	visited[rootID] = true
	queue := append([]revImpEdge(nil), idx.revImp[rootID]...)
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		if visited[cur.id] {
			continue
		}
		visited[cur.id] = true
		if idx.inHeaders[cur.id] {
			if idx.isModule[cur.id] {
				if privStamp[cur.id] == 1 {
					out = append(out, cur.node)
				}
			} else if allStamp != nil && allStamp[cur.id] == 1 {
				out = append(out, cur.node)
			}
		}
		for _, nxt := range idx.revImp[cur.id] {
			if !visited[nxt.id] {
				queue = append(queue, nxt)
			}
		}
	}
	sortWorkspaceModuleNodes(out)
	return out
}

type waveRippleItem struct {
	mod                string
	res                ResolvedModuleArtifact
	privExp            string
	srcHash            string
	unbaselinedSelf    bool
	expChangedSelf     bool
	privExpChangedSelf bool
	axChangedSelf      bool
	srcChangedSelf     bool
	srcUpgradeSelf     bool
}

type staleCheckState struct {
	expHash      string
	privExpHash  string
	axDigest     string
	srcHash      string
	needExp      bool
	needPrivExp  bool
	needAx       bool
	needSrc      bool
	expStale     bool
	privExpStale bool
	axStale      bool
	srcStale     bool
}

type rippleDigestKind uint8

const (
	rippleExport rippleDigestKind = iota
	rippleAxiom
	rippleSource
)

type rippleScratch struct {
	privStamp []uint32
	privGen   uint32
	allStamp  []uint32
	allGen    uint32
	bfsStamp  []uint32
	bfsGen    uint32
	privQueue []int
	allQueue  []int
	bfsQueue  []revImpEdge
}

func (s *rippleScratch) walkRevImp(idx *importAccessIndex, rootID int, visit func(revImpEdge)) {
	if len(idx.revImp[rootID]) == 0 {
		return
	}
	bfsGen := nextEpoch(&s.bfsGen, s.bfsStamp)
	s.bfsStamp[rootID] = bfsGen
	s.bfsQueue = append(s.bfsQueue[:0], idx.revImp[rootID]...)
	for head := 0; head < len(s.bfsQueue); head++ {
		cur := s.bfsQueue[head]
		if s.bfsStamp[cur.id] == bfsGen {
			continue
		}
		s.bfsStamp[cur.id] = bfsGen
		visit(cur)
		for _, nxt := range idx.revImp[cur.id] {
			if s.bfsStamp[nxt.id] != bfsGen {
				s.bfsQueue = append(s.bfsQueue, nxt)
			}
		}
	}
}

func detectStaleBaselineChildren(
	preBaseline map[string]ModuleBaseline,
	needExpCheck map[string]*staleCheckState,
	needAxCheck map[string]*staleCheckState,
	needSrcCheck map[string]*staleCheckState,
) {
	if len(needExpCheck) == 0 && len(needAxCheck) == 0 && len(needSrcCheck) == 0 {
		return
	}
	checkExpEntry := func(bMod ModuleBaseline, dep string, oldExp string, st *staleCheckState) {
		if oldExp == "" {
			return
		}
		if bMod.PrivateExportDeps[dep] {
			if st.needPrivExp && oldExp != st.privExpHash {
				st.privExpStale = true
				st.needPrivExp = false
				if !st.needExp {
					delete(needExpCheck, dep)
				}
			}
		} else if st.needExp && oldExp != st.expHash {
			st.expStale = true
			st.needExp = false
			if !st.needPrivExp {
				delete(needExpCheck, dep)
			}
		}
	}
	for _, bMod := range preBaseline {
		if len(needExpCheck) > 0 && len(bMod.UpstreamExportHashes) > 0 {
			if len(bMod.UpstreamExportHashes) <= len(needExpCheck) {
				for dep, oldExp := range bMod.UpstreamExportHashes {
					if st := needExpCheck[dep]; st != nil {
						checkExpEntry(bMod, dep, oldExp, st)
					}
				}
			} else {
				for dep, st := range needExpCheck {
					if oldExp := bMod.UpstreamExportHashes[dep]; oldExp != "" {
						checkExpEntry(bMod, dep, oldExp, st)
					}
				}
			}
		}
		if len(needAxCheck) > 0 && len(bMod.UpstreamAxiomDigests) > 0 {
			if len(bMod.UpstreamAxiomDigests) <= len(needAxCheck) {
				for dep, oldAx := range bMod.UpstreamAxiomDigests {
					if oldAx == "" {
						continue
					}
					if st := needAxCheck[dep]; st != nil && oldAx != st.axDigest {
						st.axStale = true
						st.needAx = false
						delete(needAxCheck, dep)
					}
				}
			} else {
				for dep, st := range needAxCheck {
					if oldAx := bMod.UpstreamAxiomDigests[dep]; oldAx != "" && oldAx != st.axDigest {
						st.axStale = true
						st.needAx = false
						delete(needAxCheck, dep)
					}
				}
			}
		}
		if len(needSrcCheck) > 0 && len(bMod.UpstreamSourceHashes) > 0 {
			if len(bMod.UpstreamSourceHashes) <= len(needSrcCheck) {
				for dep, oldSrc := range bMod.UpstreamSourceHashes {
					if oldSrc == "" {
						continue
					}
					if st := needSrcCheck[dep]; st != nil && oldSrc != st.srcHash {
						st.srcStale = true
						st.needSrc = false
						delete(needSrcCheck, dep)
					}
				}
			} else {
				for dep, st := range needSrcCheck {
					if oldSrc := bMod.UpstreamSourceHashes[dep]; oldSrc != "" && oldSrc != st.srcHash {
						st.srcStale = true
						st.needSrc = false
						delete(needSrcCheck, dep)
					}
				}
			}
		}
		if len(needExpCheck) == 0 && len(needAxCheck) == 0 && len(needSrcCheck) == 0 {
			break
		}
	}
}

// NextRippleTargets determines downstream modules needing verification because a wave altered an
// export signature, altered an axiom digest, altered source observed by `#print`, or checked an
// unbaselined cold target.
// When buildRevDeps is nil, it falls back to buildWorkspaceReverseDeps only when a module needs rippling.
func NextRippleTargets(
	plan *CheckPlan,
	preBaseline map[string]ModuleBaseline,
	waveResolved map[string]ResolvedModuleArtifact,
	revDepsPtr **WorkspaceReverseDeps,
	alreadyPromoted map[string]bool,
	buildRevDeps func(*ProjectLayout) (*WorkspaceReverseDeps, error),
) ([]string, []string, error) {
	if len(waveResolved) == 0 {
		return nil, nil, nil
	}

	waveItems := make([]waveRippleItem, 0, len(waveResolved))
	staleBuf := make([]staleCheckState, 0, len(waveResolved))
	var staleByMod map[string]*staleCheckState
	var needExpCheck map[string]*staleCheckState
	var needAxCheck map[string]*staleCheckState
	var needSrcCheck map[string]*staleCheckState
	getStaleState := func(mod string, res ResolvedModuleArtifact, privExp, srcHash string) *staleCheckState {
		if staleByMod == nil {
			staleByMod = make(map[string]*staleCheckState, len(waveResolved))
		}
		if st := staleByMod[mod]; st != nil {
			return st
		}
		staleBuf = append(staleBuf, staleCheckState{
			expHash:     res.OleanExportHash,
			privExpHash: privExp,
			axDigest:    res.AxiomDigest,
			srcHash:     srcHash,
		})
		st := &staleBuf[len(staleBuf)-1]
		staleByMod[mod] = st
		return st
	}

	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			res, ok := waveResolved[pm.Module]
			if !ok {
				continue
			}
			prev, hasPrev := preBaseline[pm.Module]
			unbaselinedSelf := !hasPrev && pm.IsTarget
			expChangedSelf := hasPrev && prev.OleanExportHash != res.OleanExportHash
			privExp := res.effectivePrivateExportHash()
			privExpChangedSelf := hasPrev && prev.effectivePrivateExportHash() != privExp
			axChangedSelf := hasPrev && prev.AxiomDigest != res.AxiomDigest
			srcHash := effectiveSourceHash(&pm, res)
			srcChangedSelf := hasPrev && prev.SourceHash != srcHash
			srcUpgradeSelf := hasPrev && prev.SourceHash == "" && srcHash != ""

			waveItems = append(waveItems, waveRippleItem{
				mod:                pm.Module,
				res:                res,
				privExp:            privExp,
				srcHash:            srcHash,
				unbaselinedSelf:    unbaselinedSelf,
				expChangedSelf:     expChangedSelf,
				privExpChangedSelf: privExpChangedSelf,
				axChangedSelf:      axChangedSelf,
				srcChangedSelf:     srcChangedSelf,
				srcUpgradeSelf:     srcUpgradeSelf,
			})

			if len(preBaseline) > 0 {
				wantExp := !unbaselinedSelf && !expChangedSelf
				wantPrivExp := !unbaselinedSelf && !privExpChangedSelf
				wantAx := !unbaselinedSelf && !axChangedSelf
				// Check baselined #print consumers in memory even when SourceHash changed so
				// proof-only edits skip workspace reverse-dep scans when no #print consumer exists.
				wantSrc := !unbaselinedSelf && !srcUpgradeSelf
				if wantExp || wantPrivExp || wantAx || wantSrc {
					st := getStaleState(pm.Module, res, privExp, srcHash)
					if wantExp || wantPrivExp {
						st.needExp = st.needExp || wantExp
						st.needPrivExp = st.needPrivExp || wantPrivExp
						if needExpCheck == nil {
							needExpCheck = make(map[string]*staleCheckState, len(waveResolved))
						}
						needExpCheck[pm.Module] = st
					}
					if wantAx {
						st.needAx = true
						if needAxCheck == nil {
							needAxCheck = make(map[string]*staleCheckState, len(waveResolved))
						}
						needAxCheck[pm.Module] = st
					}
					if wantSrc {
						st.needSrc = true
						if needSrcCheck == nil {
							needSrcCheck = make(map[string]*staleCheckState, len(waveResolved))
						}
						needSrcCheck[pm.Module] = st
					}
				}
			}
		}
	}

	if len(waveItems) == 0 {
		return nil, nil, nil
	}

	detectStaleBaselineChildren(preBaseline, needExpCheck, needAxCheck, needSrcCheck)

	var (
		promotedFiles map[string]bool
		nodes         []WorkspaceModuleNode
		idx           *importAccessIndex
		skipID        []bool
		scratch       rippleScratch
	)
	ensureIndex := func() (*importAccessIndex, error) {
		if idx != nil {
			return idx, nil
		}
		var rd *WorkspaceReverseDeps
		if revDepsPtr != nil {
			rd = *revDepsPtr
		}
		if rd == nil {
			build := buildRevDeps
			if build == nil {
				build = buildWorkspaceReverseDeps
			}
			var err error
			rd, err = build(plan.Layout)
			if err != nil {
				return nil, err
			}
			if revDepsPtr != nil {
				*revDepsPtr = rd
			}
		}
		idx = rd.getAccessIndex()
		n := len(idx.inHeaders)
		promotedFiles = make(map[string]bool)
		skipID = make([]bool, n)
		for m, yes := range alreadyPromoted {
			if yes {
				if id, ok := idx.modToID[m]; ok {
					skipID[id] = true
				}
			}
		}
		for m := range waveResolved {
			if id, ok := idx.modToID[m]; ok {
				skipID[id] = true
			}
		}
		scratch.privStamp = make([]uint32, n)
		if idx.hasNonModule {
			scratch.allStamp = make([]uint32, n)
		}
		scratch.bfsStamp = make([]uint32, n)
		return idx, nil
	}

	addNode := func(depID int, n WorkspaceModuleNode) {
		if alreadyPromoted[n.Module] || promotedFiles[n.AbsFile] {
			return
		}
		promotedFiles[n.AbsFile] = true
		if depID >= 0 && idx.uniqueNodePerMod {
			skipID[depID] = true
		}
		nodes = append(nodes, n)
	}

	for _, item := range waveItems {
		var expStale, privExpStale, axStale, srcStale bool
		if st := staleByMod[item.mod]; st != nil {
			expStale = st.expStale
			privExpStale = st.privExpStale
			axStale = st.axStale
			srcStale = st.srcStale
		}
		needPub := item.unbaselinedSelf || item.expChangedSelf || expStale
		needPriv := item.unbaselinedSelf || item.privExpChangedSelf || privExpStale
		needAx := item.unbaselinedSelf || item.axChangedSelf || axStale
		needSrc := item.unbaselinedSelf || item.srcUpgradeSelf || srcStale
		if !needPub && !needPriv && !needAx && !needSrc {
			continue
		}

		curIdx, err := ensureIndex()
		if err != nil {
			return nil, nil, err
		}
		rootID, hasRoot := curIdx.modToID[item.mod]
		if !hasRoot {
			continue
		}

		promoteNode := func(depID int, dep WorkspaceModuleNode, changedSelf bool, curDigest string, kind rippleDigestKind) {
			if skipID[depID] {
				return
			}
			if !curIdx.uniqueNodePerMod && promotedFiles[dep.AbsFile] {
				return
			}
			if bDep, ok := preBaseline[dep.Module]; ok {
				var oldDigest string
				switch kind {
				case rippleAxiom:
					oldDigest = bDep.UpstreamAxiomDigests[item.mod]
				case rippleSource:
					oldDigest = bDep.UpstreamSourceHashes[item.mod]
				default:
					oldDigest = bDep.UpstreamExportHashes[item.mod]
				}
				if curDigest != "" && oldDigest == curDigest {
					return
				}
				addNode(depID, dep)
				return
			}
			if changedSelf || item.unbaselinedSelf {
				addNode(depID, dep)
			}
		}

		computedPriv := false
		computedAll := false
		ensurePriv := func() {
			if computedPriv {
				return
			}
			computedPriv = true
			gen := nextEpoch(&scratch.privGen, scratch.privStamp)
			scratch.privQueue = markReverseReachable(curIdx.revPriv, rootID, scratch.privStamp, gen, scratch.privQueue)
		}
		ensureAll := func() {
			if computedAll {
				return
			}
			computedAll = true
			gen := nextEpoch(&scratch.allGen, scratch.allStamp)
			scratch.allQueue = markReverseReachable(curIdx.revAll, rootID, scratch.allStamp, gen, scratch.allQueue)
		}
		isPrivConsumer := func(id int) bool {
			if !curIdx.inHeaders[rootID] || !curIdx.inHeaders[id] {
				return false
			}
			if curIdx.isModule[id] {
				ensurePriv()
				return scratch.privStamp[id] == scratch.privGen
			}
			ensureAll()
			return scratch.allStamp[id] == scratch.allGen
		}

		if needPub {
			for _, edge := range curIdx.revImp[rootID] {
				if isPrivConsumer(edge.id) {
					continue
				}
				promoteNode(edge.id, edge.node, item.expChangedSelf, item.res.OleanExportHash, rippleExport)
			}
		}

		if needPriv && curIdx.inHeaders[rootID] && (curIdx.hasNonModule || len(curIdx.revPriv[rootID]) > 0) {
			ensurePriv()
			if curIdx.hasNonModule {
				ensureAll()
			}
			if curIdx.headersInRev && curIdx.uniqueNodePerMod {
				if !curIdx.hasNonModule {
					for _, u := range scratch.privQueue {
						if u != rootID {
							promoteNode(u, curIdx.nodeByID[u], item.privExpChangedSelf, item.privExp, rippleExport)
						}
					}
				} else {
					privGen := scratch.privGen
					for _, u := range scratch.allQueue {
						if u != rootID && (!curIdx.isModule[u] || scratch.privStamp[u] == privGen) {
							promoteNode(u, curIdx.nodeByID[u], item.privExpChangedSelf, item.privExp, rippleExport)
						}
					}
				}
			} else {
				privGen := scratch.privGen
				allGen := scratch.allGen
				scratch.walkRevImp(curIdx, rootID, func(cur revImpEdge) {
					if !curIdx.inHeaders[cur.id] {
						return
					}
					if curIdx.isModule[cur.id] {
						if scratch.privStamp[cur.id] == privGen {
							promoteNode(cur.id, cur.node, item.privExpChangedSelf, item.privExp, rippleExport)
						}
					} else if scratch.allStamp[cur.id] == allGen {
						promoteNode(cur.id, cur.node, item.privExpChangedSelf, item.privExp, rippleExport)
					}
				})
			}
		}

		if needAx && curIdx.hasAnyAxiomInspector {
			scratch.walkRevImp(curIdx, rootID, func(cur revImpEdge) {
				if curIdx.inspectsAxioms[cur.id] {
					promoteNode(cur.id, cur.node, item.axChangedSelf, item.res.AxiomDigest, rippleAxiom)
				}
			})
		}

		if needSrc && curIdx.hasAnyProofPrinter {
			scratch.walkRevImp(curIdx, rootID, func(cur revImpEdge) {
				if curIdx.printsProofs[cur.id] {
					promoteNode(cur.id, cur.node, item.srcChangedSelf, item.srcHash, rippleSource)
				}
			})
		}
	}

	if len(nodes) == 0 {
		return nil, nil, nil
	}
	sortWorkspaceModuleNodes(nodes)
	files := make([]string, len(nodes))
	mods := make([]string, len(nodes))
	for i, n := range nodes {
		files[i] = n.AbsFile
		mods[i] = n.Module
	}
	return files, mods, nil
}
