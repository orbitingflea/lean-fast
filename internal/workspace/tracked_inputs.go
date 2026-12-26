package workspace

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

const (
	cachedDiagModSrcPrefix = "@modsrc:"
	cachedDiagSrcDirPrefix = "@srcdir:"
)

// CachedModuleDiag stores a diagnostic with worktree-relative file paths for cross-worktree reuse.
type CachedModuleDiag struct {
	RelFile  string `json:"rel_file,omitempty"`
	Line     int    `json:"line"`
	Col      int    `json:"col"`
	EndLine  int    `json:"end_line,omitempty"`
	EndCol   int    `json:"end_col,omitempty"`
	Severity string `json:"severity"`
	IsSorry  bool   `json:"is_sorry,omitempty"`
	Message  string `json:"message"`
}

func countCachedWarnings(diags []CachedModuleDiag) int {
	n := 0
	for _, d := range diags {
		if d.Severity == "warning" {
			n++
		}
	}
	return n
}

func longestContainingDir(absTarget string, dirs []string) (string, int, string) {
	bestDir := ""
	bestIdx := -1
	bestRel := ""
	for idx, d := range dirs {
		if strings.TrimSpace(d) == "" {
			continue
		}
		cd := filepath.Clean(d)
		rel, err := filepath.Rel(cd, absTarget)
		if err != nil || !IsCleanSubpath(rel) {
			continue
		}
		if len(cd) > len(bestDir) {
			bestDir = cd
			bestIdx = idx
			bestRel = rel
		}
	}
	return bestDir, bestIdx, bestRel
}

// DehydrateCachedDiagFile normalizes diagFile into a worktree-portable relative tag when possible.
func DehydrateCachedDiagFile(diagFile, modAbsFile, projectRoot string, srcDirs ...string) string {
	if diagFile == "" {
		return ""
	}
	cleanMod := filepath.Clean(modAbsFile)
	if filepath.Clean(diagFile) == cleanMod {
		return ""
	}
	absDiag := ""
	if filepath.IsAbs(diagFile) {
		absDiag = filepath.Clean(diagFile)
	} else if projectRoot != "" {
		cand := filepath.Clean(filepath.Join(projectRoot, filepath.FromSlash(diagFile)))
		if cand == cleanMod {
			return ""
		}
		absDiag = cand
	}
	if !filepath.IsAbs(diagFile) {
		for _, sd := range srcDirs {
			if strings.TrimSpace(sd) == "" {
				continue
			}
			if filepath.Clean(filepath.Join(sd, filepath.FromSlash(diagFile))) == cleanMod {
				return ""
			}
		}
	}
	if absDiag == cleanMod && absDiag != "" {
		return ""
	}
	if absDiag != "" {
		if projectRoot != "" {
			if rel, err := filepath.Rel(filepath.Clean(projectRoot), absDiag); err == nil && IsCleanSubpath(rel) {
				return filepath.ToSlash(rel)
			}
		}
		if modSrc, _, _ := longestContainingDir(cleanMod, srcDirs); modSrc != "" {
			if rel, err := filepath.Rel(modSrc, absDiag); err == nil && IsCleanSubpath(rel) {
				return cachedDiagModSrcPrefix + filepath.ToSlash(rel)
			}
		}
		if sd, idx, rel := longestContainingDir(absDiag, srcDirs); sd != "" {
			return fmt.Sprintf("%s%d:%s", cachedDiagSrcDirPrefix, idx, filepath.ToSlash(rel))
		}
	}
	if filepath.IsAbs(diagFile) {
		return filepath.Clean(diagFile)
	}
	return filepath.ToSlash(diagFile)
}

// RehydrateCachedDiagAbsFile expands a portable relFile tag back into an absolute path in projectRoot.
func RehydrateCachedDiagAbsFile(relFile, modAbsFile, projectRoot string, srcDirs ...string) string {
	if relFile == "" {
		return modAbsFile
	}
	cleanMod := filepath.Clean(modAbsFile)
	if strings.HasPrefix(relFile, cachedDiagModSrcPrefix) {
		sub := filepath.FromSlash(strings.TrimPrefix(relFile, cachedDiagModSrcPrefix))
		if modSrc, _, _ := longestContainingDir(cleanMod, srcDirs); modSrc != "" {
			return filepath.Join(modSrc, sub)
		}
		return filepath.Join(filepath.Dir(cleanMod), sub)
	}
	if strings.HasPrefix(relFile, cachedDiagSrcDirPrefix) {
		rest := strings.TrimPrefix(relFile, cachedDiagSrcDirPrefix)
		if colon := strings.IndexByte(rest, ':'); colon > 0 {
			if idx, err := strconv.Atoi(rest[:colon]); err == nil && idx >= 0 && idx < len(srcDirs) && strings.TrimSpace(srcDirs[idx]) != "" {
				return filepath.Join(filepath.Clean(srcDirs[idx]), filepath.FromSlash(rest[colon+1:]))
			}
		}
	}
	if filepath.IsAbs(relFile) {
		return relFile
	}
	if projectRoot != "" {
		cand := filepath.Join(projectRoot, filepath.FromSlash(relFile))
		if len(srcDirs) > 0 {
			if _, err := os.Stat(cand); err != nil {
				if modSrc, _, _ := longestContainingDir(cleanMod, srcDirs); modSrc != "" {
					alt := filepath.Join(modSrc, filepath.FromSlash(relFile))
					if st, aErr := os.Stat(alt); aErr == nil && !st.IsDir() {
						return alt
					}
				}
			}
		}
		return cand
	}
	return modAbsFile
}

// TrackedAssetStamp records file size and content digest for an included asset or native binary.
type TrackedAssetStamp struct {
	ModTimeUnixNano int64  `json:"mtime_ns"`
	Size            int64  `json:"size"`
	SHA256          string `json:"sha256"`
}

func resolveTrackedAssetPath(projectRoot, modAbsFile, rel string) string {
	if filepath.IsAbs(rel) {
		return filepath.Clean(rel)
	}
	if modAbsFile != "" {
		cand := filepath.Join(filepath.Dir(modAbsFile), rel)
		if _, err := os.Stat(cand); err == nil {
			return cand
		}
		if projectRoot == "" {
			return cand
		}
	}
	if projectRoot != "" {
		candRoot := filepath.Join(projectRoot, rel)
		if _, err := os.Stat(candRoot); err == nil || modAbsFile == "" {
			return candRoot
		}
	}
	return filepath.Join(filepath.Dir(modAbsFile), rel)
}

func trackedAssetKey(projectRoot, resolvedPath, rawRel string) string {
	if projectRoot != "" {
		if rel, err := filepath.Rel(projectRoot, resolvedPath); err == nil && IsCleanSubpath(rel) {
			return filepath.ToSlash(rel)
		}
	}
	return filepath.ToSlash(rawRel)
}

func readTrackedAssetStamp(absPath string) TrackedAssetStamp {
	st, err := os.Stat(absPath)
	if err != nil || st.IsDir() {
		return TrackedAssetStamp{ModTimeUnixNano: -1, Size: -1, SHA256: "missing"}
	}
	sum, err := fsutil.StrictHashFileWithOptions(absPath, st, fsutil.HashOptions{})
	if err != nil {
		return TrackedAssetStamp{ModTimeUnixNano: -1, Size: -1, SHA256: "missing"}
	}
	return TrackedAssetStamp{
		ModTimeUnixNano: st.ModTime().UnixNano(),
		Size:            st.Size(),
		SHA256:          sum.Hex(),
	}
}

// ResolveProjectBinaryPath resolves a relative dynlib/plugin binary path against projectRoot.
func ResolveProjectBinaryPath(projectRoot, raw string) string {
	cleaned := filepath.Clean(raw)
	if filepath.IsAbs(cleaned) || projectRoot == "" {
		return cleaned
	}
	return filepath.Join(projectRoot, cleaned)
}

func stampTrackedArtifactGroup(assets map[string]TrackedAssetStamp, projectRoot string, raws []string) []string {
	if len(raws) == 0 {
		return nil
	}
	keys := make([]string, 0, len(raws))
	for _, raw := range raws {
		absPath := ResolveProjectBinaryPath(projectRoot, raw)
		key := trackedAssetKey(projectRoot, absPath, raw)
		if _, exists := assets[key]; !exists {
			assets[key] = readTrackedAssetStamp(absPath)
		}
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}

func writeStampedKeyList(h io.Writer, assets map[string]TrackedAssetStamp, keys []string) {
	fsutil.WriteFramed(h, []byte(strconv.Itoa(len(keys))))
	for _, k := range keys {
		st := assets[k]
		fsutil.WriteFramed(h, []byte(k))
		fsutil.WriteFramed(h, []byte(strconv.FormatInt(st.Size, 10)))
		fsutil.WriteFramed(h, []byte(st.SHA256))
	}
}

func collectTrackedModuleInputsWithAnalysis(
	projectRoot string,
	absFile string,
	an leanlex.SourceAnalysis,
	dynlibs []string,
	plugins []string,
	clientEnv map[string]string,
) (map[string]TrackedAssetStamp, map[string]string, bool, string) {
	assetPaths := an.LiteralIncludePaths
	envKeys := an.LiteralGetEnvKeys
	dynEnv := an.DynamicIOGetEnv || an.NonLiteralInclude
	if len(assetPaths) == 0 && len(dynlibs) == 0 && len(plugins) == 0 && len(envKeys) == 0 && !dynEnv {
		return nil, nil, false, ""
	}

	var assets map[string]TrackedAssetStamp
	if len(assetPaths) > 0 || len(dynlibs) > 0 || len(plugins) > 0 {
		assets = make(map[string]TrackedAssetStamp, len(assetPaths)+len(dynlibs)+len(plugins))
		for _, rawRel := range assetPaths {
			absAsset := resolveTrackedAssetPath(projectRoot, absFile, rawRel)
			key := trackedAssetKey(projectRoot, absAsset, rawRel)
			assets[key] = readTrackedAssetStamp(absAsset)
		}
	}
	dynlibKeys := stampTrackedArtifactGroup(assets, projectRoot, dynlibs)
	pluginKeys := stampTrackedArtifactGroup(assets, projectRoot, plugins)

	var envVars map[string]string
	type envState struct {
		key     string
		present bool
		val     string
	}
	envStates := make([]envState, 0, len(envKeys))
	for _, k := range envKeys {
		v, ok := clientEnv[k]
		if ok {
			if envVars == nil {
				envVars = make(map[string]string)
			}
			envVars[k] = v
		}
		envStates = append(envStates, envState{key: k, present: ok, val: v})
	}

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFINP2"))
	assetKeys := make([]string, 0, len(assets))
	for k := range assets {
		assetKeys = append(assetKeys, k)
	}
	sort.Strings(assetKeys)
	writeStampedKeyList(h, assets, assetKeys)
	writeStampedKeyList(h, assets, dynlibKeys)
	writeStampedKeyList(h, assets, pluginKeys)
	fsutil.WriteFramed(h, []byte(strconv.Itoa(len(envStates))))
	for _, es := range envStates {
		fsutil.WriteFramed(h, []byte(es.key))
		if es.present {
			fsutil.WriteFramed(h, []byte{1})
			fsutil.WriteFramed(h, []byte(es.val))
		} else {
			fsutil.WriteFramed(h, []byte{0})
		}
	}
	if dynEnv {
		fsutil.WriteFramed(h, []byte{1})
	} else {
		fsutil.WriteFramed(h, []byte{0})
	}
	return assets, envVars, dynEnv, fmt.Sprintf("%x", h.Sum(nil))
}

func leanFileStem(p string) string {
	base := filepath.Base(p)
	ext := filepath.Ext(base)
	if ext != "" {
		return strings.TrimSuffix(base, ext)
	}
	return base
}

func modPathToRootPath(absFile, mod string) (string, bool) {
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) == 0 || strings.TrimSpace(absFile) == "" {
		return "", false
	}
	cur := filepath.Clean(absFile)
	for i := len(segs) - 1; i >= 1; i-- {
		if leanFileStem(cur) != segs[i] {
			return "", false
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", false
		}
		cur = parent
	}
	if leanFileStem(cur) != segs[0] {
		return "", false
	}
	return strings.TrimSuffix(cur, filepath.Ext(cur)) + ".lean", true
}

type cachedRootHeader struct {
	state         HeaderRootStatus
	imports       map[string]struct{}
	malformedHash string
}

func classifyHeaderRootCached(absFile, mod string, cache map[string]cachedRootHeader) (HeaderRootStatus, string) {
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) <= 1 {
		return HeaderRootSelf, ""
	}
	rootPath, ok := modPathToRootPath(absFile, mod)
	if !ok {
		return HeaderRootAbsent, ""
	}
	cleanRoot := filepath.Clean(rootPath)
	var entry cachedRootHeader
	hasEntry := false
	if cache != nil {
		entry, hasEntry = cache[cleanRoot]
	}
	if !hasEntry {
		raw, err := os.ReadFile(cleanRoot)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				entry = cachedRootHeader{state: HeaderRootAbsent}
			} else {
				entry = cachedRootHeader{state: HeaderRootMalformed, malformedHash: "read_err"}
			}
		} else if hdr, hErr := leanlex.ScanHeader(raw); hErr != nil {
			sum := sha256.Sum256(raw)
			entry = cachedRootHeader{
				state:         HeaderRootMalformed,
				malformedHash: fmt.Sprintf("%x", sum[:]),
			}
		} else {
			imps := make(map[string]struct{}, len(hdr.Imports))
			for _, imp := range hdr.Imports {
				imps[imp.Module] = struct{}{}
			}
			entry = cachedRootHeader{state: HeaderRootListed, imports: imps}
		}
		if cache != nil {
			cache[cleanRoot] = entry
		}
	}
	switch entry.state {
	case HeaderRootAbsent:
		return HeaderRootAbsent, ""
	case HeaderRootMalformed:
		return HeaderRootMalformed, entry.malformedHash
	default:
		if _, listed := entry.imports[mod]; listed {
			return HeaderRootListed, ""
		}
		return HeaderRootUnlisted, ""
	}
}
