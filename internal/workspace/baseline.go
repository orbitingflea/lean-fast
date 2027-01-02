package workspace

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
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
	data  *baselineFile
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
	loadedDonor     *baselineFile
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

func (b *BaselineStore) putCache(p string, stamp fsutil.StrictFileStamp, data *baselineFile) {
	if b.files == nil {
		b.files = make(map[string]cachedBaselineFile, 2)
	}
	b.files[p] = cachedBaselineFile{stamp: stamp, data: data}
}

func (b *BaselineStore) readFile(p string) (*baselineFile, bool) {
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
	if readErr != nil {
		return nil, false
	}
	parsed, ok := decodeBaselineFile(raw)
	if !ok {
		return nil, false
	}
	if hasStamp && fdErr == nil {
		fdStamp, fdOK := fsutil.StrictStampFromStat(fdSt)
		if postSt, sErr := os.Stat(p); fdOK && fdStamp == stamp && sErr == nil {
			if postStamp, postOK := fsutil.StrictStampFromStat(postSt); postOK && postStamp == stamp {
				b.putCache(p, stamp, parsed)
			}
		}
	}
	return parsed, true
}

func (b *BaselineStore) donorBaselineFile(root, head string) *baselineFile {
	if head == "" {
		return nil
	}
	data, ok := b.readFile(filepath.Join(root, "last_hashes.json"))
	if !ok || data.verifiedCount() == 0 {
		return nil
	}
	for _, rec := range data.Modules {
		if rec.CleanGitHead != head {
			return nil
		}
	}
	return data
}

func localRecordMatchesHead(rec baselineRecord, projectRoot, head string) bool {
	if head != "" {
		return rec.effectiveGitHead() == head
	}
	return projectRoot == "" || rec.effectiveGitHead() == ""
}

// Load merges the donor worktree baseline (if compatible) with the current worktree's baseline.
// In git repositories, local worktree records are scoped to the current HEAD commit so entries
// written on another commit cannot suppress ripples after switching branches or commits.
func (b *BaselineStore) Load(layout *ProjectLayout) *BaselineSnapshot {
	if layout == nil {
		return &BaselineSnapshot{}
	}
	if b.ctx != nil && b.ctx.Err() != nil {
		return &BaselineSnapshot{}
	}
	wtRootDir := string(layout.OverlayRoot)
	var donorRoot string
	if layout.DonorOverlayLib != "" {
		if root := filepath.Dir(filepath.Dir(string(layout.DonorOverlayLib))); root != wtRootDir {
			donorRoot = root
		}
	}
	var wt *baselineFile
	if wtRootDir != "" {
		wt, _ = b.readFile(filepath.Join(wtRootDir, "last_hashes.json"))
	}
	head := ""
	if layout.ProjectRoot != "" && (donorRoot != "" || (wt != nil && len(wt.Modules) > 0)) {
		head = gitHeadCommit(b.ctx, layout.ProjectRoot)
		if b.ctx != nil && b.ctx.Err() != nil {
			return &BaselineSnapshot{}
		}
	}
	var donor *baselineFile
	if donorRoot != "" {
		donor = b.donorBaselineFile(donorRoot, head)
		if donor != nil {
			b.loadedDonorRoot = donorRoot
			b.loadedDonorHead = head
			b.loadedDonor = donor
		} else if b.loadedDonorRoot != donorRoot || b.loadedDonorHead != head {
			b.loadedDonorRoot = ""
			b.loadedDonorHead = ""
			b.loadedDonor = nil
		}
	}
	merged := mergeBaselineFiles(donor, wt, layout.ProjectRoot, head, false, "")
	return newBaselineSnapshot(merged)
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

func canonicalUniqueStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	strict := true
	for i := 1; i < len(in); i++ {
		if in[i] <= in[i-1] {
			strict = false
			break
		}
	}
	if strict {
		return slices.Clone(in)
	}
	out := slices.Clone(in)
	slices.Sort(out)
	return slices.Compact(out)
}

type plannedBaselineInfo struct {
	pm             *PlannedModule
	res            ResolvedModuleArtifact
	hasRes         bool
	inspectsAxioms bool
	printsProofs   bool
	localDeps      []string
	allPriv        bool
	importAllDeps  []string
	irregularPriv  bool
}

func classifyBaselinePrivateDeps(pm *PlannedModule, canonLocalDeps []string) (allPriv bool, importAllDeps []string, irregularPriv bool) {
	if len(pm.Header.Imports) > 0 && (len(canonLocalDeps) > 0 || len(pm.TransitiveDeps) > 0) {
		var impAll []string
		var canonTrans []string
		hasCanonTrans := false
		for _, imp := range pm.Header.Imports {
			if !imp.ImportAll {
				continue
			}
			if _, ok := slices.BinarySearch(canonLocalDeps, imp.Module); ok {
				impAll = append(impAll, imp.Module)
				continue
			}
			if len(pm.TransitiveDeps) > 0 {
				if !hasCanonTrans {
					canonTrans = canonicalUniqueStrings(pm.TransitiveDeps)
					hasCanonTrans = true
				}
				if _, ok := slices.BinarySearch(canonTrans, imp.Module); ok {
					impAll = append(impAll, imp.Module)
				}
			}
		}
		importAllDeps = canonicalUniqueStrings(impAll)
	} else if len(pm.PrivateExportDeps) > 0 && len(canonLocalDeps) > 0 && len(pm.Header.Imports) == 0 {
		var impAll []string
		for _, d := range canonLocalDeps {
			if pm.PrivateExportDeps[d] {
				impAll = append(impAll, d)
			}
		}
		importAllDeps = impAll
	}

	if pm.derivedPrivateExact &&
		pm.Header.IsModule == pm.derivedIsModule &&
		len(pm.LocalDeps) == pm.derivedLocalLen &&
		len(pm.TransitiveDeps) == pm.derivedTransLen &&
		len(pm.PrivateExportDeps) == pm.derivedPrivLen {
		return pm.derivedAllPrivate, importAllDeps, false
	}
	if pm.Header.IsModule && len(pm.Header.Imports) > 0 {
		return false, importAllDeps, false
	}

	privCount := 0
	for _, v := range pm.PrivateExportDeps {
		if v {
			privCount++
		}
	}
	if !pm.Header.IsModule {
		if len(canonLocalDeps) == 0 {
			return false, importAllDeps, privCount > 0
		}
		if privCount == 0 {
			return false, importAllDeps, true
		}
		if len(pm.TransitiveDeps) > 0 {
			allCovered := true
			seen := 0
			var prev string
			for i, td := range pm.TransitiveDeps {
				if i > 0 && td == prev {
					continue
				}
				prev = td
				if !pm.PrivateExportDeps[td] {
					allCovered = false
					break
				}
				seen++
			}
			if allCovered && seen == privCount {
				return true, importAllDeps, false
			}
		} else if len(canonLocalDeps) == privCount {
			allLocal := true
			for _, ld := range canonLocalDeps {
				if !pm.PrivateExportDeps[ld] {
					allLocal = false
					break
				}
			}
			if allLocal {
				return true, importAllDeps, false
			}
		}
		return false, importAllDeps, true
	}
	if privCount == 0 || len(importAllDeps) == privCount {
		return false, importAllDeps, false
	}
	return false, importAllDeps, true
}

func exportHashForPriv(isPriv bool, dr ResolvedModuleArtifact) string {
	if isPriv {
		return dr.effectivePrivateExportHash()
	}
	return dr.OleanExportHash
}

func resolvedDepSourceHash(infos map[string]plannedBaselineInfo, dep string, dr ResolvedModuleArtifact) string {
	var depPM *PlannedModule
	if dInfo, ok := infos[dep]; ok {
		depPM = dInfo.pm
	}
	return effectiveSourceHash(depPM, dr)
}

func collectReachableDeps(info plannedBaselineInfo, infos map[string]plannedBaselineInfo) []string {
	if info.pm == nil {
		return nil
	}
	seen := make(map[string]struct{}, len(info.localDeps)+len(info.pm.TransitiveDeps))
	out := make([]string, 0, len(info.localDeps)+len(info.pm.TransitiveDeps))
	add := func(d string) {
		if _, ok := seen[d]; !ok {
			seen[d] = struct{}{}
			out = append(out, d)
		}
	}
	for _, d := range info.localDeps {
		add(d)
	}
	for _, d := range info.pm.TransitiveDeps {
		add(d)
	}
	for head := 0; head < len(out); head++ {
		if dInfo, ok := infos[out[head]]; ok {
			for _, d := range dInfo.localDeps {
				add(d)
			}
			if dInfo.pm != nil {
				for _, d := range dInfo.pm.TransitiveDeps {
					add(d)
				}
			}
		}
	}
	return out
}

func collectImportAllDeps(info plannedBaselineInfo, infos map[string]plannedBaselineInfo) []string {
	if len(info.importAllDeps) == 0 {
		return nil
	}
	seen := make(map[string]struct{}, len(info.importAllDeps))
	out := make([]string, 0, len(info.importAllDeps))
	add := func(d string) {
		if _, ok := seen[d]; !ok {
			seen[d] = struct{}{}
			out = append(out, d)
		}
	}
	for _, d := range info.importAllDeps {
		add(d)
	}
	for head := 0; head < len(out); head++ {
		if dInfo, ok := infos[out[head]]; ok {
			for _, d := range dInfo.importAllDeps {
				add(d)
			}
		}
	}
	return out
}

func collectExportDeps(info plannedBaselineInfo, infos map[string]plannedBaselineInfo, reachable []string) map[string]bool {
	pm := info.pm
	if pm == nil {
		return nil
	}
	expDeps := make(map[string]bool, len(info.localDeps)+len(pm.PrivateExportDeps))
	if !pm.Header.IsModule {
		for _, d := range reachable {
			expDeps[d] = true
		}
	} else {
		for _, d := range info.localDeps {
			expDeps[d] = false
		}
		for _, d := range collectImportAllDeps(info, infos) {
			expDeps[d] = true
		}
	}
	for d, isPriv := range pm.PrivateExportDeps {
		if isPriv {
			expDeps[d] = true
		}
	}
	return expDeps
}

func snapshotMatchesModule(
	snap *BaselineSnapshot,
	prev baselineRecord,
	info plannedBaselineInfo,
	infos map[string]plannedBaselineInfo,
	resolved map[string]ResolvedModuleArtifact,
	gitHead, cleanHead string,
) bool {
	pm, res := info.pm, info.res
	if prev.DepOnly ||
		prev.OleanExportHash != res.OleanExportHash ||
		prev.effectivePrivateExportHash() != res.effectivePrivateExportHash() ||
		prev.AxiomDigest != res.AxiomDigest ||
		prev.SourceHash != effectiveSourceHash(pm, res) ||
		prev.GitHead != gitHead ||
		prev.CleanGitHead != cleanHead {
		return false
	}
	needAllReach := prev.AllDepsPrivate || prev.InspectsAxioms || prev.PrintsProofs
	var reachable []string
	if !pm.Header.IsModule || info.inspectsAxioms || info.printsProofs ||
		(prev.CheckedGen > 0 && (needAllReach || len(prev.UpstreamAxiomDigests) > 0 || len(prev.UpstreamSourceHashes) > 0)) {
		reachable = collectReachableDeps(info, infos)
	}
	expDeps := collectExportDeps(info, infos, reachable)
	var allReach map[string]struct{}
	var privReach map[string]struct{}
	var prevLocalSet map[string]struct{}
	if prev.CheckedGen > 0 {
		if prev.InspectsAxioms != info.inspectsAxioms ||
			prev.PrintsProofs != info.printsProofs ||
			prev.AllDepsPrivate != info.allPriv ||
			!slices.Equal(prev.LocalDeps, info.localDeps) ||
			!slices.Equal(prev.ImportAllDeps, info.importAllDeps) {
			return false
		}
		if snap.file != nil {
			if needAllReach {
				allReach = make(map[string]struct{}, len(pm.TransitiveDeps)+4)
				var queue []string
				enqAll := func(deps []string) {
					for _, d := range deps {
						if _, seen := allReach[d]; !seen {
							allReach[d] = struct{}{}
							queue = append(queue, d)
						}
					}
				}
				enqAll(prev.LocalDeps)
				for head := 0; head < len(queue); head++ {
					if dRec, ok := snap.file.Modules[queue[head]]; ok {
						ld, _, _ := depsAtGen(dRec, prev.CheckedGen)
						enqAll(ld)
					}
				}
			}
			if !prev.AllDepsPrivate {
				prevLocalSet = make(map[string]struct{}, len(prev.LocalDeps))
				for _, d := range prev.LocalDeps {
					prevLocalSet[d] = struct{}{}
				}
				if len(prev.ImportAllDeps) > 0 {
					privReach = make(map[string]struct{}, len(prev.ImportAllDeps)*2)
					pQueue := make([]string, 0, len(prev.ImportAllDeps))
					enqPriv := func(deps []string) {
						for _, d := range deps {
							if _, seen := privReach[d]; !seen {
								privReach[d] = struct{}{}
								pQueue = append(pQueue, d)
							}
						}
					}
					enqPriv(prev.ImportAllDeps)
					for head := 0; head < len(pQueue); head++ {
						if dRec, ok := snap.file.Modules[pQueue[head]]; ok {
							_, _, imp := depsAtGen(dRec, prev.CheckedGen)
							enqPriv(imp)
						}
					}
				}
			}
		}
	}

	obsExp := func(d string) (string, bool, bool) {
		if h := prev.UpstreamExportHashes[d]; h != "" {
			return h, prev.PrivateExportDeps[d], true
		}
		if prev.CheckedGen == 0 || snap.file == nil {
			return "", false, false
		}
		depRec, ok := snap.file.Modules[d]
		if !ok {
			return "", false, false
		}
		if prev.AllDepsPrivate {
			if _, in := allReach[d]; in {
				_, priv, _, _ := hashAtGen(depRec, prev.CheckedGen)
				return priv, true, priv != ""
			}
			return "", false, false
		}
		if _, in := privReach[d]; in {
			_, priv, _, _ := hashAtGen(depRec, prev.CheckedGen)
			return priv, true, priv != ""
		}
		if _, in := prevLocalSet[d]; in {
			pub, _, _, _ := hashAtGen(depRec, prev.CheckedGen)
			return pub, false, pub != ""
		}
		return "", false, false
	}
	obsAx := func(d string) (string, bool) {
		if h := prev.UpstreamAxiomDigests[d]; h != "" {
			return h, true
		}
		if prev.CheckedGen == 0 || !prev.InspectsAxioms || snap.file == nil {
			return "", false
		}
		if _, in := allReach[d]; in {
			if depRec, ok := snap.file.Modules[d]; ok {
				_, _, ax, _ := hashAtGen(depRec, prev.CheckedGen)
				return ax, ax != ""
			}
		}
		return "", false
	}
	obsSrc := func(d string) (string, bool) {
		if h := prev.UpstreamSourceHashes[d]; h != "" {
			return h, true
		}
		if prev.CheckedGen == 0 || !prev.PrintsProofs || snap.file == nil {
			return "", false
		}
		if _, in := allReach[d]; in {
			if depRec, ok := snap.file.Modules[d]; ok {
				_, _, _, src := hashAtGen(depRec, prev.CheckedGen)
				return src, src != ""
			}
		}
		return "", false
	}

	if prev.CheckedGen > 0 {
		var transSet map[string]struct{}
		if needAllReach || len(prev.UpstreamAxiomDigests) > 0 || len(prev.UpstreamSourceHashes) > 0 {
			transSet = make(map[string]struct{}, len(reachable))
			for _, td := range reachable {
				transSet[td] = struct{}{}
			}
		}
		for d := range allReach {
			if _, inExp := expDeps[d]; !inExp {
				if _, _, hasExp := obsExp(d); hasExp {
					return false
				}
			}
			if _, inTrans := transSet[d]; !inTrans {
				if prev.InspectsAxioms {
					if _, hasAx := obsAx(d); hasAx {
						return false
					}
				}
				if prev.PrintsProofs {
					if _, hasSrc := obsSrc(d); hasSrc {
						return false
					}
				}
			}
		}
		for d := range privReach {
			if _, inExp := expDeps[d]; !inExp {
				if _, _, hasExp := obsExp(d); hasExp {
					return false
				}
			}
		}
		for d := range prev.UpstreamExportHashes {
			if _, inExp := expDeps[d]; !inExp {
				return false
			}
		}
		for d := range prev.UpstreamAxiomDigests {
			if _, inTrans := transSet[d]; !inTrans {
				return false
			}
		}
		for d := range prev.UpstreamSourceHashes {
			if _, inTrans := transSet[d]; !inTrans {
				return false
			}
		}
	}

	for d, wantPriv := range expDeps {
		dr, ok := resolved[d]
		wantHash := ""
		if ok {
			wantHash = exportHashForPriv(wantPriv, dr)
		}
		gotHash, gotPriv, hasGot := obsExp(d)
		if wantHash == "" {
			if hasGot {
				return false
			}
			continue
		}
		if !hasGot || gotHash != wantHash || gotPriv != wantPriv {
			return false
		}
	}
	if prev.CheckedGen == 0 {
		privCount := 0
		for d, isPriv := range expDeps {
			if !isPriv {
				continue
			}
			if pm.PrivateExportDeps[d] {
				if !prev.PrivateExportDeps[d] {
					return false
				}
				privCount++
				continue
			}
			if dr, ok := resolved[d]; ok && exportHashForPriv(true, dr) != "" {
				privCount++
			}
		}
		if len(prev.PrivateExportDeps) != privCount {
			return false
		}
		wantExpCount := 0
		for d, isPriv := range expDeps {
			if dr, ok := resolved[d]; ok && exportHashForPriv(isPriv, dr) != "" {
				wantExpCount++
			}
		}
		if len(prev.UpstreamExportHashes) != wantExpCount {
			return false
		}
	}

	if !info.inspectsAxioms {
		if len(prev.UpstreamAxiomDigests) != 0 {
			return false
		}
	} else {
		wantAxCount := 0
		for _, td := range reachable {
			wantAx := ""
			if r, ok := resolved[td]; ok {
				wantAx = r.AxiomDigest
			}
			gotAx, okAx := obsAx(td)
			if wantAx == "" {
				if okAx {
					return false
				}
				continue
			}
			if !okAx || gotAx != wantAx {
				return false
			}
			wantAxCount++
		}
		if prev.CheckedGen == 0 && len(prev.UpstreamAxiomDigests) != wantAxCount {
			return false
		}
	}

	if !info.printsProofs {
		return len(prev.UpstreamSourceHashes) == 0
	}
	wantSrcCount := 0
	for _, td := range reachable {
		wantSrc := ""
		if r, ok := resolved[td]; ok {
			wantSrc = resolvedDepSourceHash(infos, td, r)
		}
		gotSrc, okSrc := obsSrc(td)
		if wantSrc == "" {
			if okSrc {
				return false
			}
			continue
		}
		if !okSrc || gotSrc != wantSrc {
			return false
		}
		wantSrcCount++
	}
	if prev.CheckedGen == 0 && len(prev.UpstreamSourceHashes) != wantSrcCount {
		return false
	}
	return true
}

func appendHistoryBeforeOverwrite(rec *baselineRecord, prev baselineRecord, nextHashes baselineRecord, newGen, minOtherGen uint64) {
	if minOtherGen == 0 || minOtherGen >= newGen {
		return
	}
	if !recordHashesEqual(prev, nextHashes) {
		rec.HashHistory = appendHashSpan(rec.HashHistory, baselineHashSpan{
			UntilGen:          newGen,
			OleanExportHash:   prev.OleanExportHash,
			PrivateExportHash: prev.PrivateExportHash,
			AxiomDigest:       prev.AxiomDigest,
			SourceHash:        prev.SourceHash,
		})
	}
	if !recordDepsEqual(prev, nextHashes) {
		rec.DepsHistory = appendDepsSpan(rec.DepsHistory, baselineDepsSpan{
			UntilGen:       newGen,
			LocalDeps:      slices.Clone(prev.LocalDeps),
			AllDepsPrivate: prev.AllDepsPrivate,
			ImportAllDeps:  slices.Clone(prev.ImportAllDeps),
		})
	}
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
	totalPlanned := 0
	hasCandidate := false
	for _, lvl := range plan.Levels {
		totalPlanned += len(lvl)
		if !hasCandidate {
			for _, pm := range lvl {
				if okMods[pm.Module] {
					if _, ok := resolved[pm.Module]; ok {
						hasCandidate = true
						break
					}
				}
			}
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

	rawExisting, existed := b.readFile(p)
	existing := &baselineFile{
		Version: baselineSchemaVersion,
		Modules: make(map[string]baselineRecord),
	}
	dirty := false
	pruned := false
	if existed && rawExisting != nil {
		existing.Version = rawExisting.Version
		existing.Gen = rawExisting.Gen
		existing.Modules = make(map[string]baselineRecord, len(rawExisting.Modules))
		for mod, rec := range rawExisting.Modules {
			if !localRecordMatchesHead(rec, layout.ProjectRoot, head) {
				dirty = true
				if !rec.DepOnly {
					pruned = true
				}
				continue
			}
			existing.Modules[mod] = rec
		}
	}
	if pruned && !plan.All {
		cleanHead = ""
	}
	if dirty {
		delete(b.files, p)
	}

	infos := make(map[string]plannedBaselineInfo, totalPlanned)
	orderedMods := make([]string, 0, totalPlanned)
	for li := range plan.Levels {
		lvl := plan.Levels[li]
		for mi := range lvl {
			pm := &lvl[mi]
			res, hasRes := resolved[pm.Module]
			var inspectsAxioms, printsProofs bool
			if okMods[pm.Module] && hasRes {
				if pm.HasAnalysis {
					inspectsAxioms = pm.InspectsAxioms
					printsProofs = pm.PrintsProofs
				} else {
					an := leanlex.AnalyzeSource(pm.Source)
					inspectsAxioms = pm.InspectsAxioms || an.InspectsAxioms
					printsProofs = pm.PrintsProofs || an.PrintsProofs
				}
			}
			canonLocal := canonicalUniqueStrings(pm.LocalDeps)
			allPriv, impAll, irregularPriv := classifyBaselinePrivateDeps(pm, canonLocal)
			infos[pm.Module] = plannedBaselineInfo{
				pm:             pm,
				res:            res,
				hasRes:         hasRes,
				inspectsAxioms: inspectsAxioms,
				printsProofs:   printsProofs,
				localDeps:      canonLocal,
				allPriv:        allPriv,
				importAllDeps:  impAll,
				irregularPriv:  irregularPriv,
			}
			orderedMods = append(orderedMods, pm.Module)
		}
	}

	completePlan := make(map[string]bool, totalPlanned)
	for _, mod := range orderedMods {
		info := infos[mod]
		ok := info.hasRes && !(len(info.localDeps) == 0 && len(info.pm.TransitiveDeps) > 0)
		if ok {
			for _, d := range info.localDeps {
				if !completePlan[d] {
					ok = false
					break
				}
			}
		}
		if ok && !info.pm.derivedPrivateExact {
			for _, td := range info.pm.TransitiveDeps {
				if !completePlan[td] {
					ok = false
					break
				}
			}
			if ok {
				for _, d := range info.importAllDeps {
					if _, inLocal := slices.BinarySearch(info.localDeps, d); !inLocal {
						ok = false
						break
					}
				}
			}
			if ok {
				for d, isPriv := range info.pm.PrivateExportDeps {
					if isPriv && !completePlan[d] {
						ok = false
						break
					}
				}
			}
		}
		completePlan[mod] = ok
	}

	type baselineNodeState struct {
		selfMatch      bool
		pubMatch       bool
		privMatch      bool
		subPrivMatch   bool
		subImpAllMatch bool
		subAxMatch     bool
		subSrcMatch    bool
		pubChg         uint64
		privChg        uint64
		subDepsChg     uint64
		subPrivChg     uint64
		subImpAllChg   uint64
		subAxChg       uint64
		subSrcChg      uint64
	}
	var nodeStates map[string]baselineNodeState
	if existed && existing.Version == baselineSchemaVersion {
		nodeStates = make(map[string]baselineNodeState, totalPlanned)
		for _, mod := range orderedMods {
			info := infos[mod]
			rec, hasRec := existing.Modules[mod]
			pubMatch := hasRec && info.hasRes && rec.OleanExportHash == info.res.OleanExportHash
			privMatch := hasRec && info.hasRes && rec.effectivePrivateExportHash() == info.res.effectivePrivateExportHash()
			axMatch := hasRec && info.hasRes && rec.AxiomDigest == info.res.AxiomDigest
			srcMatch := hasRec && info.hasRes && rec.SourceHash == effectiveSourceHash(info.pm, info.res)
			localDepsMatch := hasRec && slices.Equal(rec.LocalDeps, info.localDeps)
			impAllDepsMatch := hasRec && slices.Equal(rec.ImportAllDeps, info.importAllDeps)
			selfMatch := pubMatch && privMatch && axMatch && srcMatch &&
				localDepsMatch && impAllDepsMatch && rec.AllDepsPrivate == info.allPriv

			var pub, priv, ax, src, deps uint64
			if hasRec {
				pub, priv, ax, src, deps = recordChangeGens(rec)
			}
			sPrivMatch := privMatch && localDepsMatch
			sAxMatch := axMatch && localDepsMatch
			sSrcMatch := srcMatch && localDepsMatch
			sDeps, sPriv, sAx, sSrc := deps, priv, ax, src
			for _, d := range info.localDeps {
				ds := nodeStates[d]
				if !ds.subPrivMatch {
					sPrivMatch = false
				}
				if !ds.subAxMatch {
					sAxMatch = false
				}
				if !ds.subSrcMatch {
					sSrcMatch = false
				}
				sDeps = max(sDeps, ds.subDepsChg)
				sPriv = max(sPriv, ds.subPrivChg)
				sAx = max(sAx, ds.subAxChg)
				sSrc = max(sSrc, ds.subSrcChg)
			}
			sImpAllMatch := privMatch && impAllDepsMatch
			sImpAll := max(priv, deps)
			for _, d := range info.importAllDeps {
				ds := nodeStates[d]
				if !ds.subImpAllMatch {
					sImpAllMatch = false
				}
				sImpAll = max(sImpAll, ds.subImpAllChg)
			}
			nodeStates[mod] = baselineNodeState{
				selfMatch:      selfMatch,
				pubMatch:       pubMatch,
				privMatch:      privMatch,
				subPrivMatch:   sPrivMatch,
				subImpAllMatch: sImpAllMatch,
				subAxMatch:     sAxMatch,
				subSrcMatch:    sSrcMatch,
				pubChg:         pub,
				privChg:        priv,
				subDepsChg:     sDeps,
				subPrivChg:     sPriv,
				subImpAllChg:   sImpAll,
				subAxChg:       sAx,
				subSrcChg:      sSrc,
			}
		}
	}

	canCompactLegacy := func(info plannedBaselineInfo) bool {
		if info.irregularPriv || !completePlan[info.pm.Module] {
			return false
		}
		checkDep := func(d string) bool {
			if okMods[d] {
				return true
			}
			dRec, exists := existing.Modules[d]
			if !exists || dRec.DepOnly {
				return true
			}
			dInfo, hasPlan := infos[d]
			if !hasPlan {
				return true
			}
			return dRec.AllDepsPrivate == dInfo.allPriv &&
				slices.Equal(dRec.LocalDeps, dInfo.localDeps) &&
				slices.Equal(dRec.ImportAllDeps, dInfo.importAllDeps)
		}
		for _, d := range collectReachableDeps(info, infos) {
			if !checkDep(d) {
				return false
			}
		}
		return true
	}

	var existingSnap *BaselineSnapshot
	getExistingSnap := func() *BaselineSnapshot {
		if existingSnap == nil {
			existingSnap = newBaselineSnapshot(existing)
		}
		return existingSnap
	}

	var toUpdate map[string]bool
	for _, mod := range orderedMods {
		if !okMods[mod] {
			continue
		}
		info := infos[mod]
		if !info.hasRes {
			continue
		}
		prev, hasPrev := existing.Modules[mod]
		if existed && hasPrev && !prev.DepOnly && !(prev.CheckedGen == 0 && canCompactLegacy(info)) {
			if nodeStates != nil &&
				!prev.hasOverrides() &&
				!info.irregularPriv &&
				completePlan[mod] &&
				prev.CheckedGen > 0 &&
				prev.GitHead == head &&
				prev.CleanGitHead == cleanHead &&
				prev.InspectsAxioms == info.inspectsAxioms &&
				prev.PrintsProofs == info.printsProofs &&
				nodeStates[mod].selfMatch {
				depsMatch := true
				var reqGen uint64
				if info.allPriv {
					for _, d := range info.localDeps {
						ds := nodeStates[d]
						if !ds.subPrivMatch {
							depsMatch = false
							break
						}
						reqGen = max(reqGen, ds.subDepsChg, ds.subPrivChg)
					}
				} else {
					for _, d := range info.localDeps {
						ds := nodeStates[d]
						if !ds.pubMatch {
							depsMatch = false
							break
						}
						reqGen = max(reqGen, ds.pubChg)
					}
					if depsMatch {
						for _, d := range info.importAllDeps {
							ds := nodeStates[d]
							if !ds.subImpAllMatch {
								depsMatch = false
								break
							}
							reqGen = max(reqGen, ds.subImpAllChg)
						}
					}
				}
				if depsMatch && info.inspectsAxioms {
					for _, d := range info.localDeps {
						ds := nodeStates[d]
						if !ds.subAxMatch {
							depsMatch = false
							break
						}
						reqGen = max(reqGen, ds.subDepsChg, ds.subAxChg)
					}
				}
				if depsMatch && info.printsProofs {
					for _, d := range info.localDeps {
						ds := nodeStates[d]
						if !ds.subSrcMatch {
							depsMatch = false
							break
						}
						reqGen = max(reqGen, ds.subDepsChg, ds.subSrcChg)
					}
				}
				if depsMatch && prev.CheckedGen >= reqGen {
					continue
				}
				if snapshotMatchesModule(getExistingSnap(), prev, info, infos, resolved, head, cleanHead) {
					continue
				}
			} else if snapshotMatchesModule(getExistingSnap(), prev, info, infos, resolved, head, cleanHead) {
				continue
			}
		}
		if !dirty {
			delete(b.files, p)
			dirty = true
		}
		if toUpdate == nil {
			toUpdate = make(map[string]bool, len(okMods))
		}
		toUpdate[mod] = true
	}
	if !dirty {
		return
	}

	var nextFile *baselineFile
	if head != "" && layout.DonorOverlayLib != "" {
		if donorRoot := filepath.Dir(filepath.Dir(string(layout.DonorOverlayLib))); donorRoot != wtRootDir {
			donor := b.donorBaselineFile(donorRoot, head)
			if donor == nil && b.loadedDonorRoot == donorRoot && b.loadedDonorHead == head {
				donor = b.loadedDonor
			}
			if donor != nil {
				materializedCleanHead := ""
				if cleanHead == head {
					materializedCleanHead = head
				}
				nextFile = mergeBaselineFiles(donor, existing, layout.ProjectRoot, head, true, materializedCleanHead)
			}
		}
	}
	if nextFile == nil {
		nextFile = cloneBaselineFile(existing)
	}
	nextFile.Version = baselineSchemaVersion

	if len(toUpdate) > 0 {
		var maxGen uint64 = nextFile.Gen
		for _, rec := range nextFile.Modules {
			if g := maxRecordGen(rec); g > maxGen {
				maxGen = g
			}
		}
		newGen := maxGen + 1
		nextFile.Gen = newGen

		var minOtherGen uint64
		for mod, rec := range nextFile.Modules {
			if rec.DepOnly || toUpdate[mod] || rec.CheckedGen == 0 {
				continue
			}
			if minOtherGen == 0 || rec.CheckedGen < minOtherGen {
				minOtherGen = rec.CheckedGen
			}
		}

		neededDeps := make(map[string]bool)
		var depQueue []string
		addNeeded := func(d string) {
			if !toUpdate[d] && !neededDeps[d] {
				neededDeps[d] = true
				depQueue = append(depQueue, d)
			}
		}
		for mod := range toUpdate {
			if !completePlan[mod] {
				continue
			}
			info := infos[mod]
			for _, d := range info.localDeps {
				addNeeded(d)
			}
			if info.irregularPriv {
				for _, d := range info.pm.TransitiveDeps {
					addNeeded(d)
				}
				for d, isPriv := range info.pm.PrivateExportDeps {
					if isPriv {
						addNeeded(d)
					}
				}
			}
		}
		for head := 0; head < len(depQueue); head++ {
			if dInfo, ok := infos[depQueue[head]]; ok {
				for _, d := range dInfo.localDeps {
					addNeeded(d)
				}
			}
		}

		divergentVerifiedDeps := make(map[string]bool)
		divergentVerifiedDepGraph := make(map[string]bool)
		for dep := range neededDeps {
			resD, hasResD := resolved[dep]
			if !hasResD {
				continue
			}
			dInfo, hasPlan := infos[dep]
			privHash := resD.effectivePrivateExportHash()
			if privHash == resD.OleanExportHash {
				privHash = ""
			}
			var pmForSrc *PlannedModule
			if hasPlan {
				pmForSrc = dInfo.pm
			}
			desired := baselineRecord{
				OleanExportHash:   resD.OleanExportHash,
				PrivateExportHash: privHash,
				AxiomDigest:       resD.AxiomDigest,
				SourceHash:        effectiveSourceHash(pmForSrc, resD),
				GitHead:           head,
				CleanGitHead:      cleanHead,
				DepOnly:           true,
			}
			if hasPlan {
				desired.LocalDeps = dInfo.localDeps
				desired.AllDepsPrivate = dInfo.allPriv
				desired.ImportAllDeps = dInfo.importAllDeps
			}
			prev, exists := nextFile.Modules[dep]
			if !exists {
				if minOtherGen > 0 && minOtherGen < newGen {
					desired.HashHistory = []baselineHashSpan{{UntilGen: newGen}}
					desired.DepsHistory = []baselineDepsSpan{{UntilGen: newGen}}
				}
				nextFile.Modules[dep] = desired
				continue
			}
			if prev.DepOnly {
				if !hasPlan {
					desired.LocalDeps = prev.LocalDeps
					desired.AllDepsPrivate = prev.AllDepsPrivate
					desired.ImportAllDeps = prev.ImportAllDeps
				}
				desired.HashHistory = prev.HashHistory
				desired.DepsHistory = prev.DepsHistory
				appendHistoryBeforeOverwrite(&desired, prev, desired, newGen, minOtherGen)
				nextFile.Modules[dep] = desired
				continue
			}
			if !recordHashesEqual(prev, desired) {
				divergentVerifiedDeps[dep] = true
			}
			if hasPlan && !recordDepsEqual(prev, desired) {
				divergentVerifiedDeps[dep] = true
				divergentVerifiedDepGraph[dep] = true
			}
		}

		for _, mod := range orderedMods {
			if !toUpdate[mod] {
				continue
			}
			info := infos[mod]
			pm, res := info.pm, info.res
			privHash := res.effectivePrivateExportHash()
			if privHash == res.OleanExportHash {
				privHash = ""
			}
			var reachable []string
			hasReachable := false
			getReachable := func() []string {
				if !hasReachable {
					reachable = collectReachableDeps(info, infos)
					hasReachable = true
				}
				return reachable
			}
			hasDivergentGraph := false
			if len(divergentVerifiedDepGraph) > 0 {
				for _, td := range getReachable() {
					if divergentVerifiedDepGraph[td] {
						hasDivergentGraph = true
						break
					}
				}
			}
			nextRec := baselineRecord{
				OleanExportHash:   res.OleanExportHash,
				PrivateExportHash: privHash,
				AxiomDigest:       res.AxiomDigest,
				SourceHash:        effectiveSourceHash(pm, res),
				GitHead:           head,
				CleanGitHead:      cleanHead,
				DepOnly:           false,
				CheckedGen:        newGen,
				LocalDeps:         info.localDeps,
				AllDepsPrivate:    info.allPriv,
				ImportAllDeps:     info.importAllDeps,
				InspectsAxioms:    info.inspectsAxioms,
				PrintsProofs:      info.printsProofs,
			}
			if prev, exists := nextFile.Modules[mod]; exists {
				nextRec.HashHistory = prev.HashHistory
				nextRec.DepsHistory = prev.DepsHistory
				appendHistoryBeforeOverwrite(&nextRec, prev, nextRec, newGen, minOtherGen)
			} else if minOtherGen > 0 && minOtherGen < newGen {
				nextRec.HashHistory = []baselineHashSpan{{UntilGen: newGen}}
				nextRec.DepsHistory = []baselineDepsSpan{{UntilGen: newGen}}
			}

			useExplicit := !completePlan[mod] || hasDivergentGraph
			if info.irregularPriv || useExplicit || len(divergentVerifiedDeps) > 0 {
				if useExplicit {
					nextRec.CheckedGen = 0
				}
				var expReachable []string
				if !pm.Header.IsModule {
					expReachable = getReachable()
				}
				needExpOverride := func(d string) bool {
					return info.irregularPriv || useExplicit || divergentVerifiedDeps[d]
				}
				for d, isPriv := range collectExportDeps(info, infos, expReachable) {
					if !needExpOverride(d) {
						continue
					}
					if pm.PrivateExportDeps[d] {
						if nextRec.PrivateExportDeps == nil {
							nextRec.PrivateExportDeps = make(map[string]bool)
						}
						nextRec.PrivateExportDeps[d] = true
					}
					if dr, ok := resolved[d]; ok {
						if h := exportHashForPriv(isPriv, dr); h != "" {
							if nextRec.UpstreamExportHashes == nil {
								nextRec.UpstreamExportHashes = make(map[string]string)
							}
							nextRec.UpstreamExportHashes[d] = h
							if isPriv {
								if nextRec.PrivateExportDeps == nil {
									nextRec.PrivateExportDeps = make(map[string]bool)
								}
								nextRec.PrivateExportDeps[d] = true
							}
						}
					}
				}
				if info.inspectsAxioms && (useExplicit || len(divergentVerifiedDeps) > 0) {
					for _, td := range getReachable() {
						if !useExplicit && !divergentVerifiedDeps[td] {
							continue
						}
						if dr, ok := resolved[td]; ok && dr.AxiomDigest != "" {
							if nextRec.UpstreamAxiomDigests == nil {
								nextRec.UpstreamAxiomDigests = make(map[string]string)
							}
							nextRec.UpstreamAxiomDigests[td] = dr.AxiomDigest
						}
					}
				}
				if info.printsProofs && (useExplicit || len(divergentVerifiedDeps) > 0) {
					for _, td := range getReachable() {
						if !useExplicit && !divergentVerifiedDeps[td] {
							continue
						}
						if dr, ok := resolved[td]; ok {
							if srcHash := resolvedDepSourceHash(infos, td, dr); srcHash != "" {
								if nextRec.UpstreamSourceHashes == nil {
									nextRec.UpstreamSourceHashes = make(map[string]string)
								}
								nextRec.UpstreamSourceHashes[td] = srcHash
							}
						}
					}
				}
			}

			nextFile.Modules[mod] = nextRec
		}
	}

	gcBaselineFile(nextFile)

	if err := fsutil.WriteCompactJSONAtomic(p, nextFile); err != nil {
		return
	}
	if st, err := os.Stat(p); err == nil {
		if stamp, ok := fsutil.StrictStampFromStat(st); ok {
			b.putCache(p, stamp, nextFile)
		}
	}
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
	preBaseline *BaselineSnapshot,
	needExpCheck map[string]*staleCheckState,
	needAxCheck map[string]*staleCheckState,
	needSrcCheck map[string]*staleCheckState,
) {
	if preBaseline == nil || preBaseline.Len() == 0 {
		return
	}
	if len(needExpCheck) == 0 && len(needAxCheck) == 0 && len(needSrcCheck) == 0 {
		return
	}
	checkExpEntry := func(isPriv bool, dep, oldExp string, st *staleCheckState) {
		if oldExp == "" {
			return
		}
		if isPriv {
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
	for _, mod := range preBaseline.overrideMods {
		bMod := preBaseline.file.Modules[mod]
		if len(needExpCheck) > 0 && len(bMod.UpstreamExportHashes) > 0 {
			if len(bMod.UpstreamExportHashes) <= len(needExpCheck) {
				for dep, oldExp := range bMod.UpstreamExportHashes {
					if st := needExpCheck[dep]; st != nil {
						checkExpEntry(bMod.PrivateExportDeps[dep], dep, oldExp, st)
					}
				}
			} else {
				for dep, st := range needExpCheck {
					if oldExp := bMod.UpstreamExportHashes[dep]; oldExp != "" {
						checkExpEntry(bMod.PrivateExportDeps[dep], dep, oldExp, st)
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
			return
		}
	}

	if preBaseline.file == nil || preBaseline.file.Version != baselineSchemaVersion {
		return
	}

	candidates := make(map[string]*staleCheckState, len(needExpCheck)+len(needAxCheck)+len(needSrcCheck))
	for dep, st := range needExpCheck {
		candidates[dep] = st
	}
	if preBaseline.hasAnyAxiomInspector {
		for dep, st := range needAxCheck {
			candidates[dep] = st
		}
	}
	if preBaseline.hasAnyProofPrinter {
		for dep, st := range needSrcCheck {
			candidates[dep] = st
		}
	}
	for dep, st := range candidates {
		depRec, ok := preBaseline.file.Modules[dep]
		if !ok {
			continue
		}
		mayExp, mayPriv, mayAx, maySrc := depHasPotentiallyStaleHash(
			depRec, st, preBaseline.hasAnyAxiomInspector, preBaseline.hasAnyProofPrinter,
		)
		if !mayExp && !mayPriv && !mayAx && !maySrc {
			continue
		}
		rs := preBaseline.buildDepReachSet(dep)
		for consumer := range rs.allReach {
			cRec, exists := preBaseline.getVerifiedRecord(consumer)
			if !exists || cRec.CheckedGen == 0 {
				continue
			}
			if mayExp || mayPriv {
				if h, ok := preBaseline.observedWithReach(&rs, consumer, rippleExport); ok && h != "" {
					isPriv := cRec.PrivateExportDeps[dep]
					if cRec.UpstreamExportHashes[dep] == "" {
						if cRec.AllDepsPrivate {
							isPriv = true
						} else if len(cRec.ImportAllDeps) > 0 {
							if _, inPriv := rs.privReach[consumer]; inPriv &&
								(rs.exact || reachesAtGen(preBaseline.file.Modules, consumer, dep, cRec.CheckedGen, true)) {
								isPriv = true
							}
						}
					}
					checkExpEntry(isPriv, dep, h, st)
				}
			}
			if mayAx && st.needAx && cRec.InspectsAxioms {
				if oldAx, ok := preBaseline.observedWithReach(&rs, consumer, rippleAxiom); ok && oldAx != "" && oldAx != st.axDigest {
					st.axStale = true
					st.needAx = false
					delete(needAxCheck, dep)
				}
			}
			if maySrc && st.needSrc && cRec.PrintsProofs {
				if oldSrc, ok := preBaseline.observedWithReach(&rs, consumer, rippleSource); ok && oldSrc != "" && oldSrc != st.srcHash {
					st.srcStale = true
					st.needSrc = false
					delete(needSrcCheck, dep)
				}
			}
			if !st.needExp && !st.needPrivExp && (!mayAx || !st.needAx) && (!maySrc || !st.needSrc) {
				break
			}
		}
	}
}

// NextRippleTargets determines downstream modules needing verification because a wave altered an
// export signature, altered an axiom digest, altered source observed by `#print`, or checked an
// unbaselined cold target.
// When buildRevDeps is nil, it falls back to buildWorkspaceReverseDeps only when a module needs rippling.
func NextRippleTargets(
	plan *CheckPlan,
	preBaseline *BaselineSnapshot,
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
			prev, hasPrev := preBaseline.Get(pm.Module)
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

			if preBaseline.Len() > 0 {
				wantExp := !unbaselinedSelf && !expChangedSelf
				wantPrivExp := !unbaselinedSelf && !privExpChangedSelf
				wantAx := !unbaselinedSelf && !axChangedSelf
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

		var reachBuilt bool
		var reachSet depReachSet
		getReach := func() *depReachSet {
			if !reachBuilt {
				reachSet = preBaseline.buildDepReachSet(item.mod)
				reachBuilt = true
			}
			return &reachSet
		}

		promoteNode := func(depID int, dep WorkspaceModuleNode, changedSelf bool, curDigest string, kind rippleDigestKind) {
			if skipID[depID] {
				return
			}
			if !curIdx.uniqueNodePerMod && promotedFiles[dep.AbsFile] {
				return
			}
			if preBaseline.Has(dep.Module) {
				oldDigest, _ := preBaseline.observedWithReach(getReach(), dep.Module, kind)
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
