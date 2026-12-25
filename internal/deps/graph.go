package deps

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// ErrInvalidInput matches invalid-input errors returned by package deps (for
// example NUL bytes, negative trim targets, non-directory paths, broken
// symlinks, or path escapes).
var ErrInvalidInput = errors.New("invalid input")

// ErrorKind returns the classified abstract.ErrorKind for an error returned by
// package deps (including context cancellation and deadline expiration).
func ErrorKind(err error) (abstract.ErrorKind, bool) {
	if err == nil {
		return "", false
	}
	if errors.Is(err, context.Canceled) {
		return abstract.ErrCanceled, true
	}
	if errors.Is(err, context.DeadlineExceeded) {
		return abstract.ErrTimedOut, true
	}
	var de *depError
	if errors.As(err, &de) {
		return de.kind, true
	}
	if errors.Is(err, ErrInvalidInput) {
		return abstract.ErrInvalidInput, true
	}
	return "", false
}

type depError struct {
	kind abstract.ErrorKind
	msg  string
	err  error
}

func (e *depError) Error() string { return e.msg }
func (e *depError) Unwrap() error { return e.err }
func (e *depError) Is(target error) bool {
	return e != nil && target == ErrInvalidInput && e.kind == abstract.ErrInvalidInput
}

func errInvalid(f string, a ...any) error {
	return &depError{kind: abstract.ErrInvalidInput, msg: fmt.Sprintf(f, a...)}
}
func errMissing(f string, a ...any) error {
	return &depError{kind: abstract.ErrMissingDep, msg: fmt.Sprintf(f, a...)}
}
func isCacheName(s string) bool {
	return strings.EqualFold(lakefile.TrimGuillemets(strings.TrimSpace(s)), "cache")
}
func isMathlibName(s string) bool {
	return strings.EqualFold(lakefile.TrimGuillemets(strings.TrimSpace(s)), "mathlib")
}
func isSafeSeg(s string) bool {
	return s != "" && s != "." && s != ".." && !strings.ContainsAny(s, `/\`) && !fsutil.ContainsNUL(s)
}
func hasKey(m map[string]struct{}, k string) bool { _, ok := m[k]; return ok }

func pathWithin(base, cand string) bool {
	rel, err := filepath.Rel(filepath.Clean(base), filepath.Clean(cand))
	return err == nil && (rel == "." || (rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))))
}

func anyWithin(roots []string, p string) bool {
	for _, r := range roots {
		if pathWithin(r, p) {
			return true
		}
	}
	return false
}

func isRealDir(p string) bool {
	info, err := os.Lstat(p)
	return err == nil && info.Mode()&os.ModeSymlink == 0 && info.IsDir()
}

func canonPath(p string) string {
	if c, err := toolchain.CanonicalPathAllowMissingTail(p); err == nil {
		return c
	}
	return filepath.Clean(p)
}

func subPath(base, raw string) string {
	if raw = strings.TrimSpace(raw); raw == "" {
		return filepath.Clean(base)
	}
	if p := filepath.FromSlash(raw); filepath.IsAbs(p) {
		return filepath.Clean(p)
	} else {
		return filepath.Clean(filepath.Join(base, p))
	}
}

func safeJoinRel(base, rel string) (string, error) {
	r := filepath.FromSlash(strings.TrimSpace(rel))
	if fsutil.ContainsNUL(rel) || filepath.IsAbs(r) {
		return "", errors.New("path must be relative without NUL")
	}
	if r == "" || r == "." {
		return filepath.Clean(base), nil
	}
	if j := filepath.Clean(filepath.Join(filepath.Clean(base), r)); pathWithin(base, j) {
		return j, nil
	}
	return "", errors.New("path escapes base directory")
}

func modRelPath(mod string) (string, []string, bool) {
	segs := leanlex.SplitModuleSegments(mod)
	for _, s := range segs {
		if !isSafeSeg(s) {
			return "", nil, false
		}
	}
	if len(segs) == 0 {
		return "", nil, false
	}
	rel := append([]string(nil), segs...)
	rel[len(rel)-1] += ".lean"
	return filepath.Join(rel...), segs, true
}

func isRegularInside(root, p string) bool {
	if st, err := os.Stat(p); err != nil || !st.Mode().IsRegular() {
		return false
	}
	res, err := filepath.EvalSymlinks(p)
	return err == nil && pathWithin(canonPath(root), res)
}

type dirMode uint8

const (
	dirRequire dirMode = iota
	dirAllowMissing
	dirMissingAsDep
)

func checkDir(raw, label string, mode dirMode) (string, bool, error) {
	if fsutil.ContainsNUL(raw) {
		return "", false, errInvalid("%s path contains NUL byte", label)
	}
	t := strings.TrimSpace(raw)
	if t == "" {
		if mode == dirAllowMissing {
			return "", false, nil
		}
		return "", false, errInvalid("%s directory is required", label)
	}
	p := absClean(t)
	li, err := os.Lstat(p)
	if errors.Is(err, os.ErrNotExist) {
		switch mode {
		case dirAllowMissing:
			return "", false, nil
		case dirMissingAsDep:
			return "", false, errMissing("missing %s directory at %s", label, raw)
		}
		return "", false, errInvalid("%s directory %q does not exist", label, raw)
	}
	if err != nil {
		return "", false, &depError{abstract.ErrOther, fmt.Sprintf("stat %s %q: %v", label, raw, err), err}
	}
	st, err := os.Stat(p)
	if errors.Is(err, os.ErrNotExist) && li.Mode()&os.ModeSymlink != 0 {
		return "", false, errInvalid("%s directory %q is a broken symlink", label, raw)
	}
	if err != nil {
		return "", false, &depError{abstract.ErrOther, fmt.Sprintf("stat %s %q: %v", label, raw, err), err}
	}
	if !st.IsDir() {
		return "", false, errInvalid("%s path %q is not a directory", label, raw)
	}
	return canonPath(p), true, nil
}

// resolveFileInside verifies a file symlink (if any) stays within root.
func resolveFileInside(root, p string) (canon string, exists, isDir bool, err error) {
	li, err := os.Lstat(p)
	if errors.Is(err, os.ErrNotExist) {
		return "", false, false, nil
	}
	if err != nil {
		return "", false, false, &depError{abstract.ErrOther, fmt.Sprintf("stat %s: %v", p, err), err}
	}
	st, sErr := os.Stat(p)
	if errors.Is(sErr, os.ErrNotExist) && li.Mode()&os.ModeSymlink != 0 {
		return "", false, false, errInvalid("%s is a broken symlink", p)
	}
	if sErr != nil {
		return "", false, false, &depError{abstract.ErrOther, fmt.Sprintf("stat %s: %v", p, sErr), sErr}
	}
	res, rErr := filepath.EvalSymlinks(p)
	if rErr != nil || !pathWithin(canonPath(root), res) {
		return "", false, false, errInvalid("%s escapes root directory %s", p, root)
	}
	return res, true, st.IsDir(), nil
}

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
}

func readManifestEntries(ctx context.Context, projRoot string) (manifestName, lakeDir, pkgsDir string, entries []manifestEntry, hasManaged bool, err error) {
	projRoot = canonPath(projRoot)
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
		lakeDir = subPath(projRoot, m.LakeDir)
	}
	pkgsDir = filepath.Join(lakeDir, "packages")
	if strings.TrimSpace(m.PackagesDir) != "" {
		pkgsDir = subPath(projRoot, m.PackagesDir)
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
		base := subPath(projRoot, p.Dir)
		if managed {
			trim := lakefile.TrimGuillemets(name)
			if !isSafeSeg(name) {
				if !isSafeSeg(trim) {
					return "", "", "", nil, false, errInvalid("invalid manifest package name %q", p.Name)
				}
				name = trim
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
	lakefile.FinalizeConfig(&fallback, pkgDir)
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
	projRoot = canonPath(projRoot)
	manifestName, lDir, pDir, entries, _, err := readManifestEntries(ctx, projRoot)
	if err != nil {
		return nil, err
	}
	rootCfg, rootHints, _, err := loadLakefile(ctx, projRoot, "")
	if err != nil {
		return nil, err
	}
	idx := &projectIndex{projRoot: projRoot, lakeDir: lDir, pkgsDir: pDir, entries: entries, rootCfg: rootCfg, localSrcDirs: pkgSrcDirs(projRoot, rootCfg, rootHints)}
	addExcl := func(raw string) {
		if c := canonPath(raw); strings.TrimSpace(raw) != "" && !pathWithin(c, projRoot) {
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
		pi := &pkgInfo{name, cp, e.baseDir, mf, cfg, hints, pkgSrcDirs(cp, cfg, hints), cached}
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
		if sub := filepath.Join(cur.rootDir, filepath.FromSlash(cur.manifest)); cur.manifest != "" && isRegularInside(cur.rootDir, sub) {
			var sm struct{ Packages []struct{ Name string } }
			if data, rErr := os.ReadFile(sub); rErr == nil && json.Unmarshal(data, &sm) == nil {
				for _, sp := range sm.Packages {
					enqDep(sp.Name)
				}
			}
		}
	}
	idx.excluded = pruneNestedDirs(idx.excluded)
	return idx, nil
}

func discoverBoundaries(ctx context.Context, projRoot string, targets []abstract.FilePath) (*projectIndex, []abstract.ModuleName, []string, error) {
	idx, err := loadProjectIndex(ctx, projRoot)
	if err != nil {
		return nil, nil, nil, err
	}
	seeds, err := idx.collectSeeds(ctx, targets)
	if err != nil {
		return nil, nil, nil, err
	}
	seen, depRoots, uncached := map[string]struct{}{}, map[string]struct{}{}, map[string]struct{}{}
	var queue []string
	enq := func(p string) {
		if c := canonPath(p); !hasKey(seen, c) {
			seen[c], queue = struct{}{}, append(queue, c)
		}
	}
	for _, s := range seeds {
		enq(s)
	}
	for len(queue) > 0 {
		if err := ctx.Err(); err != nil {
			return nil, nil, nil, err
		}
		fp := queue[0]
		queue = queue[1:]
		data, err := os.ReadFile(fp)
		if err != nil {
			return nil, nil, nil, &depError{abstract.ErrOther, fmt.Sprintf("read module %s: %v", fp, err), err}
		}
		imps, err := scanModuleImports(data)
		if err != nil {
			return nil, nil, nil, errInvalid("parse imports in %s: %v", fp, err)
		}
		for _, mod := range imps {
			rel, _, ok := modRelPath(mod)
			if !ok {
				continue
			}
			isLocal := false
			for _, d := range idx.localSrcDirs {
				if c := filepath.Join(d, rel); isRegularInside(idx.projRoot, c) && !anyWithin(idx.excluded, canonPath(c)) {
					enq(c)
					isLocal = true
					break
				}
			}
			if !isLocal {
				if p, cand := resolvePkgModule(idx.packages, mod, false); p != nil {
					if p.isCached {
						depRoots[mod] = struct{}{}
					} else {
						uncached[p.name] = struct{}{}
						if cand != "" {
							enq(cand)
						}
					}
				}
			}
		}
	}
	var roots []abstract.ModuleName
	for m := range depRoots {
		roots = append(roots, abstract.ModuleName(m))
	}
	sort.Slice(roots, func(i, j int) bool { return roots[i] < roots[j] })
	var ulist []string
	for name := range uncached {
		ulist = append(ulist, name)
	}
	sort.Strings(ulist)
	return idx, roots, ulist, nil
}

func resolvePkgModule(pkgs []*pkgInfo, mod string, includeExe bool) (*pkgInfo, string) {
	rel, _, ok := modRelPath(mod)
	if !ok {
		return nil, ""
	}
	for _, p := range pkgs {
		for _, d := range p.srcDirs {
			if c := filepath.Join(d, rel); isRegularInside(p.rootDir, c) {
				return p, c
			}
		}
		if includeExe {
			for _, l := range p.cfg.Libs {
				if l.IsExe && l.SrcDir != "" && isCacheName(l.Name) {
					if c := filepath.Join(l.SrcDir, rel); isRegularInside(p.rootDir, c) {
						return p, c
					}
				}
			}
			for _, ex := range p.hints.CacheExes {
				if sd := resolvePkgHintSubDir(p.rootDir, p.cfg.PkgSrcDir, ex.SrcDir); sd != "" {
					if c := filepath.Join(sd, rel); isRegularInside(p.rootDir, c) {
						return p, c
					}
				}
			}
		}
	}
	var best *pkgInfo
	bestLen := -1
	for _, p := range pkgs {
		for _, l := range p.cfg.Libs {
			if l.IsExe {
				continue
			}
			for _, r := range l.Roots {
				if r = strings.TrimSpace(r); r != "" && (mod == r || strings.HasPrefix(mod, r+".")) && len(r) > bestLen {
					bestLen, best = len(r), p
				}
			}
			for _, g := range l.Globs {
				if g = strings.TrimSpace(g); g == "" {
					continue
				}
				if b, ok := strings.CutSuffix(g, ".+"); ok && b != "" && strings.HasPrefix(mod, b+".") && len(b) > bestLen {
					bestLen, best = len(b), p
				} else if b, ok := strings.CutSuffix(g, ".*"); ok && b != "" && (mod == b || strings.HasPrefix(mod, b+".")) && len(b) > bestLen {
					bestLen, best = len(b), p
				} else if mod == g && len(g) > bestLen {
					bestLen, best = len(g), p
				}
			}
		}
		for _, ln := range p.hints.LibNames {
			if ln = strings.TrimSpace(ln); ln != "" && (mod == ln || strings.HasPrefix(mod, ln+".")) && len(ln) > bestLen {
				bestLen, best = len(ln), p
			}
		}
	}
	return best, ""
}

func validateTargets(ctx context.Context, projRoot string, targets []abstract.FilePath) ([]string, error) {
	projRoot = canonPath(projRoot)
	seen, out := map[string]struct{}{}, make([]string, 0, len(targets))
	for _, t := range targets {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		raw := strings.TrimSpace(string(t))
		if fsutil.ContainsNUL(string(t)) || raw == "" {
			return nil, errInvalid("target file path is empty or contains NUL")
		}
		p := subPath(projRoot, raw)
		if !pathWithin(projRoot, p) && !pathWithin(projRoot, canonPath(p)) {
			return nil, errInvalid("target path %q escapes project directory %s", raw, projRoot)
		}
		canon, exists, isDir, err := resolveFileInside(projRoot, p)
		if err != nil {
			return nil, err
		}
		if !exists {
			return nil, errInvalid("target file %q does not exist", raw)
		}
		if st, sErr := os.Stat(canon); sErr != nil || isDir || !st.Mode().IsRegular() || !strings.HasSuffix(strings.ToLower(p), ".lean") {
			return nil, errInvalid("target path %q must be a regular .lean file", raw)
		}
		if !hasKey(seen, canon) {
			seen[canon], out = struct{}{}, append(out, canon)
		}
	}
	sort.Strings(out)
	return out, nil
}

func (idx *projectIndex) collectSeeds(ctx context.Context, targets []abstract.FilePath) ([]string, error) {
	if len(targets) > 0 {
		return validateTargets(ctx, idx.projRoot, targets)
	}
	seen, out := map[string]struct{}{}, []string(nil)
	add := func(p string) {
		if c := canonPath(p); pathWithin(idx.projRoot, c) && !anyWithin(idx.excluded, c) && filepath.Base(c) != "lakefile.lean" && !hasKey(seen, c) {
			seen[c], out = struct{}{}, append(out, c)
		}
	}
	walkSub := func(root string) error {
		if _, err := os.Lstat(root); err != nil {
			return nil
		}
		return walkRealDirs(ctx, root, func(d string) bool {
			b := filepath.Base(d)
			_, gErr := os.Lstat(filepath.Join(d, ".git"))
			return b != ".lake" && b != ".git" && b != ".worktrees" && gErr != nil && !anyWithin(idx.excluded, canonPath(d))
		}, func(p string, _ fs.FileInfo) error {
			if strings.HasSuffix(filepath.Base(p), ".lean") {
				add(p)
			}
			return nil
		})
	}
	seedMod := func(srcDir, mod string) bool {
		if rel, _, ok := modRelPath(mod); ok && isRegularInside(idx.projRoot, filepath.Join(srcDir, rel)) {
			add(filepath.Join(srcDir, rel))
			return true
		}
		return false
	}
	seedDir := func(srcDir, mod string) error {
		_, segs, ok := modRelPath(mod)
		if !ok {
			return nil
		}
		sub := filepath.Join(append([]string{srcDir}, segs...)...)
		if info, err := os.Lstat(sub); err != nil || info.Mode()&os.ModeSymlink != 0 || !info.IsDir() {
			return nil
		}
		if _, gErr := os.Lstat(filepath.Join(sub, ".git")); gErr == nil || !pathWithin(idx.projRoot, canonPath(sub)) || anyWithin(idx.excluded, canonPath(sub)) {
			return nil
		}
		return walkSub(sub)
	}
	for _, l := range idx.rootCfg.Libs {
		if strings.TrimSpace(l.SrcDir) == "" {
			continue
		}
		for _, g := range l.Globs {
			b := strings.TrimSuffix(strings.TrimSuffix(g, ".+"), ".*")
			if !strings.HasSuffix(g, ".+") {
				seedMod(l.SrcDir, b)
			}
			if strings.HasSuffix(g, ".+") || strings.HasSuffix(g, ".*") {
				if err := seedDir(l.SrcDir, b); err != nil {
					return nil, err
				}
			}
		}
		if len(l.Globs) == 0 {
			for _, r := range l.Roots {
				if !seedMod(l.SrcDir, r) && !l.IsExe {
					if err := seedDir(l.SrcDir, r); err != nil {
						return nil, err
					}
				}
			}
		}
	}
	if len(idx.rootCfg.Libs) == 0 {
		for _, d := range pruneNestedDirs(idx.localSrcDirs) {
			if pathWithin(idx.projRoot, d) {
				if err := walkSub(d); err != nil {
					return nil, err
				}
			}
		}
	}
	sort.Strings(out)
	return out, nil
}

func resolvePkgHintSubDir(pkgRoot, pkgSrcDir, rel string) string {
	rel = strings.TrimSpace(rel)
	if rel == "" || fsutil.ContainsNUL(rel) {
		return ""
	}
	sl := filepath.FromSlash(rel)
	if filepath.IsAbs(sl) {
		return ""
	}
	base := lakefile.ResolveSubPath(pkgRoot, pkgSrcDir)
	joined := canonPath(lakefile.ResolveSubPath(base, sl))
	if !pathWithin(canonPath(pkgRoot), joined) {
		return ""
	}
	return joined
}

func pkgSrcDirs(pkgRoot string, cfg lakefile.Config, hints lakefile.DynamicHints) []string {
	out := []string{canonPath(lakefile.ResolveSubPath(pkgRoot, cfg.PkgSrcDir))}
	seen := map[string]struct{}{out[0]: {}}
	add := func(dir string) {
		if strings.TrimSpace(dir) == "" {
			return
		}
		if c := canonPath(dir); !hasKey(seen, c) {
			seen[c], out = struct{}{}, append(out, c)
		}
	}
	for _, l := range cfg.Libs {
		if !l.IsExe && strings.TrimSpace(l.SrcDir) != "" {
			add(l.SrcDir)
		}
	}
	for _, rel := range hints.LibSrcDirs {
		add(resolvePkgHintSubDir(pkgRoot, cfg.PkgSrcDir, rel))
	}
	return out
}

func pruneNestedDirs(dirs []string) []string {
	seen, clean := map[string]struct{}{}, make([]string, 0, len(dirs))
	for _, d := range dirs {
		if c := canonPath(d); !hasKey(seen, c) {
			seen[c], clean = struct{}{}, append(clean, c)
		}
	}
	sort.Slice(clean, func(i, j int) bool {
		return len(clean[i]) < len(clean[j]) || (len(clean[i]) == len(clean[j]) && clean[i] < clean[j])
	})
	var out []string
	for _, d := range clean {
		if !anyWithin(out, d) {
			out = append(out, d)
		}
	}
	return out
}

func walkRealDirs(ctx context.Context, root string, visitDir func(string) bool, onFile func(string, fs.FileInfo) error) error {
	return filepath.WalkDir(root, func(p string, _ fs.DirEntry, err error) error {
		if ctx.Err() != nil {
			return ctx.Err()
		}
		if err != nil {
			if errors.Is(err, os.ErrNotExist) && p != root {
				return nil
			}
			return err
		}
		if p == root {
			return nil
		}
		info, lErr := os.Lstat(p)
		if errors.Is(lErr, os.ErrNotExist) || (lErr == nil && info.Mode()&os.ModeSymlink != 0) {
			return nil
		}
		if lErr != nil {
			return lErr
		}
		if info.IsDir() {
			if visitDir != nil && !visitDir(p) {
				return fs.SkipDir
			}
			return nil
		}
		if info.Mode().IsRegular() {
			return onFile(p, info)
		}
		return nil
	})
}

// scanModuleImports uses leanlex.ScanHeader and continues across Lean 4.36
// `private [meta] import [all]` directives.
func scanModuleImports(src []byte) ([]string, error) {
	hdr, err := leanlex.ScanHeader(src)
	if err != nil {
		return nil, err
	}
	seen, out := map[string]struct{}{}, []string(nil)
	add := func(specs []leanlex.ImportSpec, skipInit bool) {
		if skipInit && len(specs) >= 2 && specs[0].Module == "Init" && specs[1].Module == "Init" {
			specs = specs[2:]
		}
		for _, sp := range specs {
			if sp.Module != "" && !hasKey(seen, sp.Module) {
				seen[sp.Module], out = struct{}{}, append(out, sp.Module)
			}
		}
	}
	add(hdr.Imports, !hdr.Prelude)
	rest := src[hdr.HeaderEndByte:]
	if hdr.HeaderEndByte == 0 {
		rest = bytes.TrimPrefix(rest, []byte{0xEF, 0xBB, 0xBF})
	}
	for {
		var ok bool
		if rest, err = trimHeaderTrivia(rest); err != nil {
			return nil, err
		}
		if rest, ok = cutKW(rest, "private"); !ok {
			return out, nil
		}
		if rest, err = trimHeaderTrivia(rest); err != nil {
			return nil, err
		}
		if _, ok = cutKW(rest, "import"); !ok {
			m, mOK := cutKW(rest, "meta")
			if !mOK {
				return out, nil
			}
			if m, err = trimHeaderTrivia(m); err != nil {
				return nil, err
			}
			if _, ok = cutKW(m, "import"); !ok {
				return out, nil
			}
		}
		sub, err := leanlex.ScanHeader(rest)
		if err != nil {
			return nil, err
		}
		if sub.HeaderEndByte == 0 {
			return out, nil
		}
		add(sub.Imports, true)
		rest = rest[sub.HeaderEndByte:]
	}
}

func trimHeaderTrivia(b []byte) ([]byte, error) {
	for len(b) > 0 {
		if r, w := utf8.DecodeRune(b); unicode.IsSpace(r) {
			b = b[w:]
		} else if bytes.HasPrefix(b, []byte("--")) {
			if nl := bytes.IndexByte(b, '\n'); nl < 0 {
				return nil, nil
			} else {
				b = b[nl+1:]
			}
		} else if bytes.HasPrefix(b, []byte("/-")) && (len(b) < 3 || (b[2] != '-' && b[2] != '!')) {
			b = b[2:]
			for d := 1; d > 0; {
				if len(b) == 0 {
					return nil, errors.New("unterminated block comment in module header")
				}
				if bytes.HasPrefix(b, []byte("/-")) {
					d, b = d+1, b[2:]
				} else if bytes.HasPrefix(b, []byte("-/")) {
					d, b = d-1, b[2:]
				} else {
					b = b[1:]
				}
			}
		} else {
			return b, nil
		}
	}
	return b, nil
}

func cutKW(b []byte, kw string) ([]byte, bool) {
	if !bytes.HasPrefix(b, []byte(kw)) {
		return b, false
	}
	rest := b[len(kw):]
	if len(rest) == 0 {
		return rest, true
	}
	r, _ := utf8.DecodeRune(rest)
	if unicode.IsSpace(r) || strings.ContainsRune(".:;,()[]{}\"`@#\u00ab\u00bb\u27e8\u27e9", r) ||
		bytes.HasPrefix(rest, []byte("--")) || bytes.HasPrefix(rest, []byte("/-")) {
		return rest, true
	}
	return b, false
}
