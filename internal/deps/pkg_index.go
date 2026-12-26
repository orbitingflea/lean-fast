package deps

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

type manifestEntry struct {
	pkg             lakefile.ManifestPackage
	baseDir, pkgDir string
	managed         bool
}

type pkgInfo struct {
	name, rootDir, baseDir, manifest string
	cfg                              lakefile.Config
	hints                            lakefile.DynamicHints
	srcDirs                          []string
	isCached                         bool
}

type projectIndex struct {
	projRoot, lakeDir, pkgsDir string
	entries                    []manifestEntry
	rootCfg                    lakefile.Config
	localSrcDirs, excluded     []string
	packages                   []*pkgInfo
	cc                         *canonCache
}

func (idx *projectIndex) canonCache() *canonCache {
	if idx.cc == nil {
		idx.cc = newCanonCache()
	}
	return idx.cc
}

func readManifestEntries(ctx context.Context, projRoot string) (manifestName, lakeDir, pkgsDir string, entries []manifestEntry, hasManaged bool, err error) {
	mp := filepath.Join(projRoot, "lake-manifest.json")
	_, exists, isDir, err := resolveFileInside(projRoot, mp)
	if err != nil {
		return "", "", "", nil, false, err
	}
	if !exists {
		return "", "", "", nil, false, errMissing("missing lake-manifest.json in %s", projRoot)
	}
	if isDir {
		return "", "", "", nil, false, errInvalid("lake-manifest.json in %s is a directory", projRoot)
	}
	m, err := lakefile.ReadManifest(projRoot)
	if err != nil {
		var pe *os.PathError
		if errors.As(err, &pe) {
			return "", "", "", nil, false, &depError{abstract.ErrOther, fmt.Sprintf("read %s: %v", mp, err), err}
		}
		return "", "", "", nil, false, errInvalid("invalid lake-manifest.json in %s: %v", projRoot, err)
	}
	if fsutil.ContainsNUL(m.Name) || fsutil.ContainsNUL(m.LakeDir) || fsutil.ContainsNUL(m.PackagesDir) {
		return "", "", "", nil, false, errInvalid("lake-manifest.json contains NUL byte")
	}
	manifestName = lakefile.TrimGuillemets(strings.TrimSpace(m.Name))
	lakeDir = filepath.Join(projRoot, ".lake")
	if strings.TrimSpace(m.LakeDir) != "" {
		lakeDir = lakefile.ResolveSubPath(projRoot, strings.TrimSpace(m.LakeDir))
	}
	pkgsDir = filepath.Join(lakeDir, "packages")
	if strings.TrimSpace(m.PackagesDir) != "" {
		pkgsDir = lakefile.ResolveSubPath(projRoot, strings.TrimSpace(m.PackagesDir))
	}
	entries = make([]manifestEntry, 0, len(m.Packages))
	for _, p := range m.Packages {
		if err := ctx.Err(); err != nil {
			return "", "", "", nil, false, err
		}
		if fsutil.ContainsNUL(p.Name) || fsutil.ContainsNUL(p.Dir) || fsutil.ContainsNUL(p.SubDir) || fsutil.ContainsNUL(p.ConfigFile) || fsutil.ContainsNUL(p.ManifestFile) {
			return "", "", "", nil, false, errInvalid("manifest package %q contains NUL byte", p.Name)
		}
		name := strings.TrimSpace(p.Name)
		if name == "" {
			return "", "", "", nil, false, errInvalid("manifest contains package with empty name")
		}
		managed := p.Type != "path" || p.Copy
		base := lakefile.ResolveSubPath(projRoot, strings.TrimSpace(p.Dir))
		if managed {
			trim := lakefile.TrimGuillemets(name)
			if !isSafeSeg(name) {
				return "", "", "", nil, false, errInvalid("invalid manifest package name %q", p.Name)
			}
			base = filepath.Join(pkgsDir, name)
			if _, sErr := os.Stat(base); sErr != nil && trim != name && isSafeSeg(trim) {
				if alt := filepath.Join(pkgsDir, trim); isRealDir(alt) {
					base = alt
				}
			}
		}
		pkgDir := base
		if sub := strings.TrimSpace(p.SubDir); sub != "" {
			if pkgDir, err = safeJoinRel(base, sub); err != nil {
				return "", "", "", nil, false, errInvalid("package %q has invalid subDir %q: %v", p.Name, p.SubDir, err)
			}
		}
		if cf := strings.TrimSpace(p.ConfigFile); cf != "" {
			if _, err = safeJoinRel(pkgDir, cf); err != nil {
				return "", "", "", nil, false, errInvalid("package %q has invalid configFile %q", p.Name, cf)
			}
		}
		hasManaged = hasManaged || managed
		entries = append(entries, manifestEntry{p, base, pkgDir, managed})
	}
	return manifestName, lakeDir, pkgsDir, entries, hasManaged, nil
}

func validateManifest(ctx context.Context, projRoot string) (bool, error) {
	_, _, _, entries, hasManaged, err := readManifestEntries(ctx, projRoot)
	if err != nil {
		return false, err
	}
	for _, e := range entries {
		mode := dirMissingAsDep
		if e.managed {
			mode = dirAllowMissing
		}
		if _, _, err := checkDir(e.pkgDir, "package "+e.pkg.Name, mode); err != nil {
			return false, err
		}
	}
	return hasManaged, nil
}

func applyDynamicLakefileHints(pkgDir string, data []byte) (lakefile.Config, lakefile.DynamicHints) {
	var cfg lakefile.Config
	h := lakefile.ScanDynamicHints(data)
	cfg.PkgName = h.PkgName
	cfg.Requires = append([]string(nil), h.Requires...)
	if sd := strings.TrimSpace(h.PkgSrcDir); sd != "" && !fsutil.ContainsNUL(sd) {
		if joined, err := safeJoinRel(pkgDir, sd); err == nil && pathWithin(canonPath(pkgDir), canonPath(joined)) {
			cfg.PkgSrcDir = sd
		}
	}
	lakefile.FinalizeConfig(&cfg, pkgDir)
	// FinalizeConfig synthesizes a default LibTargetSpec when PkgName is non-empty;
	// drop it so target-free seeding walks localSrcDirs for dynamic lakefiles.
	cfg.Libs = nil
	return cfg, h
}

// loadLakefile loads declarative configs via internal/lakefile.LoadDeclarative
// without spawning subprocesses. When a dynamic lakefile.lean triggers
// lakefile.ErrEvalRequired (or an explicit non-default .lean configFile is
// configured), it delegates zero-subprocess hint scanning to
// lakefile.ScanDynamicHints while keeping Config.Libs empty so target-free
// seeding still walks local dirs.
func loadLakefile(ctx context.Context, pkgDir, explicit string) (lakefile.Config, lakefile.DynamicHints, bool, error) {
	var fallback lakefile.Config
	canon := canonPath(pkgDir)
	if exp := strings.TrimSpace(explicit); exp != "" {
		p, err := safeJoinRel(canon, exp)
		if err != nil {
			return fallback, lakefile.DynamicHints{}, false, errInvalid("invalid configFile %q in %s: %v", exp, pkgDir, err)
		}
		res, ex, isDir, err := resolveFileInside(canon, p)
		if err != nil || !ex {
			return fallback, lakefile.DynamicHints{}, false, err
		}
		if isDir {
			return fallback, lakefile.DynamicHints{}, false, errInvalid("configFile %q in %s is a directory", exp, pkgDir)
		}
		expClean := filepath.Clean(filepath.FromSlash(exp))
		if strings.HasSuffix(strings.ToLower(expClean), ".toml") {
			cfg, err := lakefile.Load(ctx, toolchain.Toolchain{}, canon, p, "toml", lakefile.LoadOptions{})
			if err != nil {
				return fallback, lakefile.DynamicHints{}, false, errInvalid("parse %s: %v", p, err)
			}
			return cfg, lakefile.DynamicHints{}, true, nil
		}
		if expClean != "lakefile.lean" {
			if strings.HasSuffix(strings.ToLower(expClean), ".lean") {
				data, rErr := os.ReadFile(res)
				if rErr != nil {
					return fallback, lakefile.DynamicHints{}, false, &depError{abstract.ErrOther, fmt.Sprintf("read %s: %v", res, rErr), rErr}
				}
				cfg, h := applyDynamicLakefileHints(canon, data)
				return cfg, h, true, nil
			}
			return fallback, lakefile.DynamicHints{}, true, nil
		}
	}
	leanPath := ""
	for _, n := range []string{"lakefile.lean", "lakefile.toml"} {
		res, ex, isDir, err := resolveFileInside(canon, filepath.Join(canon, n))
		if err != nil {
			return fallback, lakefile.DynamicHints{}, false, err
		}
		if ex && !isDir {
			if n == "lakefile.lean" {
				leanPath = res
			}
			break
		}
	}
	cfg, err := lakefile.LoadDeclarative(canon)
	if err == nil {
		return *cfg, lakefile.DynamicHints{}, true, nil
	}
	if errors.Is(err, os.ErrNotExist) {
		return fallback, lakefile.DynamicHints{}, false, nil
	}
	if errors.Is(err, lakefile.ErrEvalRequired) {
		if leanPath != "" {
			data, rErr := os.ReadFile(leanPath)
			if rErr != nil {
				return fallback, lakefile.DynamicHints{}, false, &depError{abstract.ErrOther, fmt.Sprintf("read %s: %v", leanPath, rErr), rErr}
			}
			dynCfg, h := applyDynamicLakefileHints(canon, data)
			return dynCfg, h, true, nil
		}
		return fallback, lakefile.DynamicHints{}, true, nil
	}
	return fallback, lakefile.DynamicHints{}, false, errInvalid("parse lakefile in %s: %v", pkgDir, err)
}

func declaresCacheExe(cfg lakefile.Config) bool {
	for _, l := range cfg.Libs {
		if l.IsExe && isCacheName(l.Name) {
			return true
		}
	}
	return false
}

func isCacheHost(manifestName string, cfg lakefile.Config, h lakefile.DynamicHints) bool {
	return declaresCacheExe(cfg) || len(h.CacheExes) > 0 ||
		isMathlibName(manifestName) || isMathlibName(cfg.PkgName)
}

func loadProjectIndex(ctx context.Context, projRoot string) (*projectIndex, error) {
	cc := newCanonCache()
	projRoot = cc.canon(projRoot)
	manifestName, lDir, pDir, entries, _, err := readManifestEntries(ctx, projRoot)
	if err != nil {
		return nil, err
	}
	rootCfg, rootHints, _, err := loadLakefile(ctx, projRoot, "")
	if err != nil {
		return nil, err
	}
	idx := &projectIndex{
		projRoot:     projRoot,
		lakeDir:      lDir,
		pkgsDir:      pDir,
		entries:      entries,
		rootCfg:      rootCfg,
		localSrcDirs: pkgSrcDirs(cc, projRoot, rootCfg, rootHints),
		cc:           cc,
	}
	addExcl := func(raw string) {
		if strings.TrimSpace(raw) == "" {
			return
		}
		if c := cc.canon(raw); !pathWithin(c, projRoot) {
			idx.excluded = append(idx.excluded, c)
		}
	}
	addExcl(filepath.Join(projRoot, ".lake"))
	addExcl(filepath.Join(projRoot, ".git"))
	addExcl(lDir)
	addExcl(pDir)
	byLower, cacheQ := make(map[string]*pkgInfo, len(entries)), []*pkgInfo(nil)
	for _, e := range entries {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		addExcl(e.baseDir)
		cp, _, err := checkDir(e.pkgDir, "package "+e.pkg.Name, dirMissingAsDep)
		if err != nil {
			return nil, err
		}
		cc.entries[cp] = cp
		if e.pkg.SubDir != "" {
			if rb, be := filepath.EvalSymlinks(e.baseDir); be == nil && !pathWithin(rb, cp) {
				return nil, errInvalid("package %q subDir %q escapes package directory", e.pkg.Name, e.pkg.SubDir)
			}
		}
		addExcl(cp)
		cfg, hints, ok, err := loadLakefile(ctx, cp, e.pkg.ConfigFile)
		if err != nil {
			return nil, err
		}
		if !ok {
			return nil, errMissing("package %q at %s is missing its Lake config file", e.pkg.Name, cp)
		}
		name := lakefile.TrimGuillemets(strings.TrimSpace(e.pkg.Name))
		if name == "" {
			name = strings.TrimSpace(e.pkg.Name)
		}
		mf := strings.TrimSpace(e.pkg.ManifestFile)
		if mf == "" {
			mf = "lake-manifest.json"
		} else if _, se := safeJoinRel(cp, mf); se != nil {
			mf = ""
		}
		cached := isCacheHost(name, cfg, hints)
		pi := &pkgInfo{name, cp, e.baseDir, mf, cfg, hints, pkgSrcDirs(cc, cp, cfg, hints), cached}
		idx.packages, byLower[strings.ToLower(name)] = append(idx.packages, pi), pi
		if cached {
			cacheQ = append(cacheQ, pi)
		}
	}
	enqDep := func(raw string) {
		if d := byLower[strings.ToLower(lakefile.TrimGuillemets(strings.TrimSpace(raw)))]; d != nil && !d.isCached {
			d.isCached, cacheQ = true, append(cacheQ, d)
		}
	}
	if isCacheHost(manifestName, rootCfg, rootHints) {
		for _, p := range idx.packages {
			p.isCached = true
		}
		cacheQ = nil
	}
	for len(cacheQ) > 0 {
		cur := cacheQ[0]
		cacheQ = cacheQ[1:]
		for _, r := range cur.cfg.Requires {
			enqDep(r)
		}
		if sub := filepath.Join(cur.rootDir, filepath.FromSlash(cur.manifest)); cur.manifest != "" {
			if _, ok := cc.resolveRegularInside(cur.rootDir, sub); ok {
				var sm struct{ Packages []struct{ Name string } }
				if data, rErr := os.ReadFile(sub); rErr == nil && json.Unmarshal(data, &sm) == nil {
					for _, sp := range sm.Packages {
						enqDep(sp.Name)
					}
				}
			}
		}
	}
	idx.excluded = pruneNestedDirsWithCache(idx.excluded, cc)
	return idx, nil
}

func resolvePkgHintSubDir(cc *canonCache, pkgRoot, pkgSrcDir, rel string) string {
	rel = strings.TrimSpace(rel)
	if rel == "" || fsutil.ContainsNUL(rel) {
		return ""
	}
	sl := filepath.FromSlash(rel)
	if filepath.IsAbs(sl) {
		return ""
	}
	base := lakefile.ResolveSubPath(pkgRoot, pkgSrcDir)
	rawJoined := lakefile.ResolveSubPath(base, sl)
	canon := canonPath
	if cc != nil {
		canon = cc.canon
	}
	joined := canon(rawJoined)
	if !pathWithin(canon(pkgRoot), joined) {
		return ""
	}
	return joined
}

func pkgSrcDirs(cc *canonCache, pkgRoot string, cfg lakefile.Config, hints lakefile.DynamicHints) []string {
	canon := canonPath
	if cc != nil {
		canon = cc.canon
	}
	out := []string{canon(lakefile.ResolveSubPath(pkgRoot, cfg.PkgSrcDir))}
	seen := map[string]struct{}{out[0]: {}}
	add := func(dir string) {
		if strings.TrimSpace(dir) == "" {
			return
		}
		if c := canon(dir); !hasKey(seen, c) {
			seen[c], out = struct{}{}, append(out, c)
		}
	}
	for _, l := range cfg.Libs {
		if !l.IsExe && strings.TrimSpace(l.SrcDir) != "" {
			add(l.SrcDir)
		}
	}
	for _, rel := range hints.LibSrcDirs {
		add(resolvePkgHintSubDir(cc, pkgRoot, cfg.PkgSrcDir, rel))
	}
	return out
}

type dirCandidate struct {
	pkg   *pkgInfo
	dir   string
	order int
}

type topDirIndex struct {
	dirByTop     map[string][]dirCandidate
	fileByTop    map[string][]dirCandidate
	fallbackDirs []dirCandidate
	nextOrder    int
}

func newTopDirIndex() topDirIndex {
	return topDirIndex{
		dirByTop:  make(map[string][]dirCandidate),
		fileByTop: make(map[string][]dirCandidate),
	}
}

func (idx *topDirIndex) addDir(pkg *pkgInfo, dir string) {
	cand := dirCandidate{pkg: pkg, dir: dir, order: idx.nextOrder}
	idx.nextOrder++
	ents, err := os.ReadDir(dir)
	if err != nil {
		if st, sErr := os.Stat(dir); sErr == nil && st.IsDir() {
			idx.fallbackDirs = append(idx.fallbackDirs, cand)
		}
		return
	}
	seenDir := map[string]struct{}{}
	seenFile := map[string]struct{}{}
	for _, e := range ents {
		low := strings.ToLower(e.Name())
		if base, ok := strings.CutSuffix(low, ".lean"); ok && base != "" {
			if !hasKey(seenFile, base) {
				seenFile[base] = struct{}{}
				idx.fileByTop[base] = append(idx.fileByTop[base], cand)
			}
		}
		if e.IsDir() || e.Type()&fs.ModeSymlink != 0 {
			if !hasKey(seenDir, low) {
				seenDir[low] = struct{}{}
				idx.dirByTop[low] = append(idx.dirByTop[low], cand)
			}
		}
	}
}

// visit calls fn for every candidate matching segs in exact registration order,
// stopping as soon as fn returns true.
func (idx *topDirIndex) visit(segs []string, fn func(dirCandidate) bool) {
	if len(segs) == 0 {
		return
	}
	topKey := strings.ToLower(segs[0])
	var cands []dirCandidate
	if len(segs) == 1 {
		cands = idx.fileByTop[topKey]
	} else {
		cands = idx.dirByTop[topKey]
	}
	if len(idx.fallbackDirs) == 0 {
		for _, c := range cands {
			if fn(c) {
				return
			}
		}
		return
	}
	i, j := 0, 0
	for i < len(cands) || j < len(idx.fallbackDirs) {
		var c dirCandidate
		if j >= len(idx.fallbackDirs) || (i < len(cands) && cands[i].order < idx.fallbackDirs[j].order) {
			c = cands[i]
			i++
		} else {
			c = idx.fallbackDirs[j]
			j++
		}
		if fn(c) {
			return
		}
	}
}

type localDirIndex struct {
	top topDirIndex
}

func newLocalDirIndex(dirs []string) *localDirIndex {
	li := &localDirIndex{top: newTopDirIndex()}
	for _, d := range dirs {
		li.top.addDir(nil, d)
	}
	return li
}

func (li *localDirIndex) resolve(projRoot string, excluded []string, cc *canonCache, rel string, segs []string) (string, bool) {
	var found string
	li.top.visit(segs, func(cand dirCandidate) bool {
		if res, ok := cc.resolveRegularInside(projRoot, filepath.Join(cand.dir, rel)); ok && !anyWithin(excluded, res) {
			found = res
			return true
		}
		return false
	})
	return found, found != ""
}

type pkgModuleResolver struct {
	cc                *canonCache
	top               topDirIndex
	exactMatch        map[string]*pkgInfo
	strictPrefixMatch map[string]*pkgInfo
}

func newPkgModuleResolver(pkgs []*pkgInfo, cc *canonCache, includeExe bool) *pkgModuleResolver {
	if cc == nil {
		cc = newCanonCache()
	}
	r := &pkgModuleResolver{
		cc:                cc,
		top:               newTopDirIndex(),
		exactMatch:        make(map[string]*pkgInfo),
		strictPrefixMatch: make(map[string]*pkgInfo),
	}
	setFirst := func(m map[string]*pkgInfo, key string, p *pkgInfo) {
		if _, exists := m[key]; !exists {
			m[key] = p
		}
	}
	for _, p := range pkgs {
		for _, d := range p.srcDirs {
			r.top.addDir(p, d)
		}
		if includeExe {
			for _, l := range p.cfg.Libs {
				if l.IsExe && l.SrcDir != "" && isCacheName(l.Name) {
					r.top.addDir(p, l.SrcDir)
				}
			}
			for _, ex := range p.hints.CacheExes {
				if sd := resolvePkgHintSubDir(cc, p.rootDir, p.cfg.PkgSrcDir, ex.SrcDir); sd != "" {
					r.top.addDir(p, sd)
				}
			}
		}
		for _, l := range p.cfg.Libs {
			if l.IsExe {
				continue
			}
			for _, root := range l.Roots {
				if root = strings.TrimSpace(root); root != "" {
					setFirst(r.exactMatch, root, p)
					setFirst(r.strictPrefixMatch, root, p)
				}
			}
			for _, g := range l.Globs {
				if b, ok := strings.CutSuffix(g, ".+"); ok && b != "" {
					setFirst(r.strictPrefixMatch, b, p)
				} else if b, ok := strings.CutSuffix(g, ".*"); ok && b != "" {
					setFirst(r.exactMatch, b, p)
					setFirst(r.strictPrefixMatch, b, p)
				} else {
					setFirst(r.exactMatch, g, p)
				}
			}
		}
		for _, ln := range p.hints.LibNames {
			if ln = strings.TrimSpace(ln); ln != "" {
				setFirst(r.exactMatch, ln, p)
				setFirst(r.strictPrefixMatch, ln, p)
			}
		}
	}
	return r
}

func (r *pkgModuleResolver) resolve(mod, rel string, segs []string) (*pkgInfo, string, string) {
	var hitPkg *pkgInfo
	var hitJoined, hitCanon string
	r.top.visit(segs, func(cand dirCandidate) bool {
		joined := filepath.Join(cand.dir, rel)
		if res, ok := r.cc.resolveRegularInside(r.cc.canon(cand.pkg.rootDir), joined); ok {
			hitPkg, hitJoined, hitCanon = cand.pkg, joined, res
			return true
		}
		return false
	})
	if hitPkg != nil {
		return hitPkg, hitJoined, hitCanon
	}
	if p := r.exactMatch[mod]; p != nil {
		return p, "", ""
	}
	for i := len(mod) - 1; i > 0; i-- {
		if mod[i] == '.' {
			if p := r.strictPrefixMatch[mod[:i]]; p != nil {
				return p, "", ""
			}
		}
	}
	return nil, "", ""
}
