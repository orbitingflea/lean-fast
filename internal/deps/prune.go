package deps

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
)

// Opt-in expendable intermediates inside external package `.lake/build` dirs
// (longest first for exact stem derivation). Under Lake v4.36
// (`Module.checkArtifactsExist`), a subsequent `lake build` re-unpacks or
// rebuilds dropped `.c`/`.ilean` files.
var expendableSuffixes = []string{
	".c.o.noexport.hash", ".setup.json.hash", ".c.o.export.hash",
	".c.o.noexport", ".setup.json", ".c.o.export",
	".ilean.hash", ".c.o.hash", ".c.hash", ".ilean", ".c.o", ".c",
}

func matchExpendable(base string) (string, bool) {
	if base == "" || base[0] == '.' {
		return "", false
	}
	for _, s := range expendableSuffixes {
		if strings.HasSuffix(base, s) && len(base) > len(s) {
			return s, true
		}
	}
	return "", false
}

func pruneNonProofFiles(ctx context.Context, projRoot string, idx *projectIndex, dryRun bool) (reclaimed int64, removed int, err error) {
	if ctx.Err() != nil {
		return 0, 0, ctx.Err()
	}
	cc := idx.canonCache()
	projRoot = cc.canon(projRoot)
	rootBuild := cc.canon(filepath.Join(projRoot, ".lake", "build"))
	manifestBuild := cc.canon(filepath.Join(idx.lakeDir, "build"))

	type ownedBuildCand struct {
		owner string
		dir   string
	}
	var raw []ownedBuildCand
	var excl []string
	managedBuildDir := map[string]string{}

	for _, e := range idx.entries {
		if !e.managed { // Never prune uncopied local `type: "path"` dependencies.
			if bd, bErr := pkgBuildDir(e.pkgDir); bErr == nil {
				if c := cc.canon(bd); !pathWithin(c, projRoot) {
					excl = append(excl, c)
				}
			}
			if c := cc.canon(filepath.Join(e.baseDir, ".lake", "build")); !pathWithin(c, projRoot) {
				excl = append(excl, c)
			}
			if c := cc.canon(e.pkgDir); !pathWithin(c, projRoot) {
				excl = append(excl, c)
			}
			continue
		}
		realBase, ok := realDirInside(projRoot, e.baseDir)
		if !ok {
			continue
		}
		realPkg := realBase
		if e.pkg.SubDir != "" {
			raw = append(raw, ownedBuildCand{owner: realBase, dir: filepath.Join(realBase, ".lake", "build")})
			if realPkg, ok = realDirInside(realBase, e.pkgDir); !ok {
				continue
			}
		}
		bd, bErr := pkgBuildDir(realPkg)
		if bErr != nil {
			return 0, 0, bErr
		}
		if v, vOK := realDirInside(realBase, bd); vOK {
			managedBuildDir[realPkg] = v
			raw = append(raw, ownedBuildCand{owner: realBase, dir: v})
		}
	}
	if okDir, ok := realDirInside(projRoot, idx.pkgsDir); ok {
		ents, rErr := os.ReadDir(okDir)
		if rErr != nil {
			return 0, 0, &depError{abstract.ErrOther, fmt.Sprintf("read packages dir %s: %v", okDir, rErr), rErr}
		}
		for _, e := range ents {
			if sub := filepath.Join(okDir, e.Name()); isRealDir(sub) {
				raw = append(raw, ownedBuildCand{owner: sub, dir: filepath.Join(sub, ".lake", "build")})
			}
		}
	}

	var buildDirs []string
	for _, cand := range raw {
		v, ok := realDirInside(cand.owner, cand.dir)
		if !ok {
			continue
		}
		if !pathWithin(projRoot, v) || pathsOverlap(rootBuild, v) || pathsOverlap(manifestBuild, v) || anyOverlaps(excl, v) {
			continue
		}
		buildDirs = append(buildDirs, v)
	}
	buildDirs = pruneNestedDirsWithCache(buildDirs, cc)
	if len(buildDirs) == 0 {
		return 0, 0, nil
	}
	protByDir, err := collectCacheProtected(ctx, idx, managedBuildDir)
	if err != nil {
		return 0, 0, err
	}
	type cand struct {
		path  string
		inode inodeKey
		nlink uint64
		has   bool
		alloc int64
	}
	var cands []cand
	for _, root := range buildDirs {
		rules := protByDir[cc.canon(root)]
		err = walkRealDirs(ctx, root, nil, func(p string, info fs.FileInfo) error {
			suf, ok := matchExpendable(filepath.Base(p))
			rel, rErr := filepath.Rel(root, p)
			relSlash := filepath.ToSlash(rel)
			stem := strings.TrimSuffix(relSlash, suf)
			for _, pfx := range []string{"lib/lean/", "ir/", "c/", "lib/"} {
				if rest, cut := strings.CutPrefix(stem, pfx); cut {
					stem = rest
					break
				}
			}
			if !ok || rErr != nil || strings.HasPrefix(relSlash, "bin/") || matchesRule(rules, stem) {
				return nil
			}
			m := fsutil.StatInode(info)
			cands = append(cands, cand{p, inodeKey{m.Dev, m.Ino}, m.Nlink, m.Valid, m.AllocBytes})
			return nil
		})
		if err != nil {
			return 0, 0, err
		}
	}
	unlinked := map[inodeKey]uint64{}
	for _, c := range cands {
		if err = ctx.Err(); err != nil {
			return reclaimed, removed, err
		}
		if !dryRun {
			if rErr := os.Remove(c.path); errors.Is(rErr, os.ErrNotExist) {
				continue
			} else if rErr != nil {
				return reclaimed, removed, &depError{abstract.ErrOther, fmt.Sprintf("remove %s: %v", c.path, rErr), rErr}
			}
		}
		removed++
		if !c.has {
			reclaimed = satAdd(reclaimed, c.alloc)
		} else {
			unlinked[c.inode]++
			if c.nlink > 0 && unlinked[c.inode] == c.nlink {
				reclaimed = satAdd(reclaimed, c.alloc)
			}
		}
	}
	return reclaimed, removed, nil
}

func matchesRule(rules []string, stem string) bool {
	for _, r := range rules {
		if r == stem || (strings.HasSuffix(r, "/") && strings.HasPrefix(stem, r)) {
			return true
		}
	}
	return false
}

func pkgBuildDir(pkgDir string) (string, error) {
	mp := filepath.Join(pkgDir, "lake-manifest.json")
	_, exists, isDir, err := resolveFileInside(pkgDir, mp)
	if err != nil {
		return "", err
	}
	if !exists {
		return filepath.Join(pkgDir, ".lake", "build"), nil
	}
	if isDir {
		return "", errInvalid("lake-manifest.json in %s is a directory", pkgDir)
	}
	m, err := lakefile.ReadManifest(pkgDir)
	if err != nil {
		var pe *os.PathError
		if errors.As(err, &pe) {
			return "", &depError{abstract.ErrOther, fmt.Sprintf("read %s: %v", mp, err), err}
		}
		return "", errInvalid("invalid lake-manifest.json in %s: %v", pkgDir, err)
	}
	if m != nil && strings.TrimSpace(m.LakeDir) != "" {
		if fsutil.ContainsNUL(m.LakeDir) {
			return "", errInvalid("lake-manifest.json in %s contains NUL byte in lakeDir", pkgDir)
		}
		return filepath.Join(lakefile.ResolveSubPath(pkgDir, strings.TrimSpace(m.LakeDir)), "build"), nil
	}
	return filepath.Join(pkgDir, ".lake", "build"), nil
}

// realDirInside checks that cand rebases onto the canonical root directory and
// that every path component beneath root is a real non-symlink directory staying
// strictly inside root.
func realDirInside(root, cand string) (string, bool) {
	cr := canonPath(root)
	cc, ok := rebaseOntoCanonRoot(cr, cand)
	if !ok || cc == cr {
		return "", false
	}
	rel, err := filepath.Rel(cr, cc)
	if err != nil || !pathWithin(cr, cc) {
		return "", false
	}
	cur := cr
	for _, part := range strings.Split(rel, string(filepath.Separator)) {
		if part == "" || part == "." {
			continue
		}
		if cur = filepath.Join(cur, part); !isRealDir(cur) {
			return "", false
		}
	}
	res, err := filepath.EvalSymlinks(cur)
	return res, err == nil && pathWithin(cr, res)
}

// rebaseOntoCanonRoot replaces the shallowest ancestor prefix of cand whose
// symlink resolution equals canonRoot, preserving unverified trailing segments
// so subsequent Lstat checks still reject internal symlinks.
func rebaseOntoCanonRoot(canonRoot, cand string) (string, bool) {
	clean := filepath.Clean(cand)
	if pathWithin(canonRoot, clean) {
		return clean, true
	}
	abs, err := filepath.Abs(clean)
	if err == nil {
		clean = abs
	}
	if pathWithin(canonRoot, clean) {
		return clean, true
	}
	best := ""
	var tail []string
	for cur := clean; ; {
		if res, rErr := filepath.EvalSymlinks(cur); rErr == nil && filepath.Clean(res) == canonRoot {
			rebased := canonRoot
			for i := len(tail) - 1; i >= 0; i-- {
				rebased = filepath.Join(rebased, tail[i])
			}
			best = rebased
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			break
		}
		tail = append(tail, filepath.Base(cur))
		cur = parent
	}
	return best, best != ""
}

func collectCacheProtected(ctx context.Context, idx *projectIndex, managedBuildDir map[string]string) (map[string][]string, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	cc := idx.canonCache()
	out, seen, visited := map[string][]string{}, map[string]struct{}{}, map[string]struct{}{}
	var queue []string
	addRule := func(p *pkgInfo, rule string) {
		if rule == "" || rule == "/" {
			return
		}
		bds := []string{cc.canon(filepath.Join(p.baseDir, ".lake", "build"))}
		if bd, ok := managedBuildDir[p.rootDir]; ok && bd != "" {
			bds = append(bds, bd)
		}
		for _, bd := range bds {
			if k := bd + "\x00" + rule; !hasKey(seen, k) {
				seen[k], out[bd] = struct{}{}, append(out[bd], rule)
			}
		}
	}
	enq := func(fp string) error {
		info, err := os.Lstat(fp)
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		if err != nil {
			return &depError{abstract.ErrOther, fmt.Sprintf("stat %s: %v", fp, err), err}
		}
		if info.Mode()&os.ModeSymlink == 0 && info.Mode().IsRegular() {
			if c := cc.canon(fp); !hasKey(visited, c) {
				visited[c], queue = struct{}{}, append(queue, c)
			}
		}
		return nil
	}
	enqTree := func(base string, segs []string) error {
		if base == "" {
			return nil
		}
		sub := filepath.Join(append([]string{base}, segs...)...)
		info, err := os.Lstat(sub)
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		if err != nil {
			return &depError{abstract.ErrOther, fmt.Sprintf("stat %s: %v", sub, err), err}
		}
		if info.Mode()&os.ModeSymlink != 0 || !info.IsDir() {
			return nil
		}
		return walkRealDirs(ctx, sub, nil, func(p string, _ fs.FileInfo) error {
			if strings.HasSuffix(p, ".lean") {
				return enq(p)
			}
			return nil
		})
	}
	pkgs := append([]*pkgInfo(nil), idx.packages...)
	seenPkg := map[string]struct{}{}
	for _, p := range pkgs {
		seenPkg[p.rootDir] = struct{}{}
	}
	if okDir, ok := realDirInside(idx.projRoot, idx.pkgsDir); ok {
		ents, err := os.ReadDir(okDir)
		if err != nil {
			return nil, &depError{abstract.ErrOther, fmt.Sprintf("read packages dir %s: %v", okDir, err), err}
		}
		for _, e := range ents {
			if err := ctx.Err(); err != nil {
				return nil, err
			}
			sub := filepath.Join(okDir, e.Name())
			c := cc.canon(sub)
			if isRealDir(sub) && !hasKey(seenPkg, c) {
				seenPkg[c] = struct{}{}
				cfg, hints, _, err := loadLakefile(ctx, c, "")
				if err != nil {
					return nil, err
				}
				pkgs = append(pkgs, &pkgInfo{name: e.Name(), rootDir: c, baseDir: c, cfg: cfg, hints: hints, srcDirs: pkgSrcDirs(cc, c, cfg, hints)})
			}
		}
	}
	protectMathlibFallback := func(p *pkgInfo) error {
		addRule(p, "Cache")
		addRule(p, "Cache/")
		for _, sd := range p.srcDirs {
			if err := enq(filepath.Join(sd, "Cache.lean")); err != nil {
				return err
			}
			if err := enqTree(sd, []string{"Cache"}); err != nil {
				return err
			}
		}
		return nil
	}
	protectExeNS := func(p *pkgInfo, segs []string, stem string) ([]string, bool) {
		nsSegs := segs
		if len(segs) > 1 {
			nsSegs = segs[:len(segs)-1]
		}
		ns := strings.Join(nsSegs, "/")
		if !otherLibOwns(p.cfg, p.hints.LibNames, ns) {
			addRule(p, ns)
			addRule(p, ns+"/")
			return nsSegs, true
		}
		if len(segs) > 1 {
			addRule(p, stem+"/")
		}
		return nil, false
	}
	for _, p := range pkgs {
		if declaresCacheExe(p.cfg) {
			for _, l := range p.cfg.Libs {
				if !isCacheName(l.Name) {
					continue
				}
				specs := l.Globs
				if l.IsExe || len(specs) == 0 {
					specs = l.Roots
				}
				for _, spec := range specs {
					b := strings.TrimSuffix(strings.TrimSuffix(spec, ".+"), ".*")
					rel, segs, ok := modRelPath(b)
					if !ok {
						continue
					}
					stem := strings.Join(segs, "/")
					if !strings.HasSuffix(spec, ".+") {
						addRule(p, stem)
						if err := enq(filepath.Join(l.SrcDir, rel)); err != nil {
							return nil, err
						}
					}
					if l.IsExe {
						protectExeNS(p, segs, stem)
					} else if strings.HasSuffix(spec, ".+") || strings.HasSuffix(spec, ".*") || len(l.Globs) == 0 {
						if len(l.Globs) > 0 {
							addRule(p, stem+"/")
						}
						if err := enqTree(l.SrcDir, segs); err != nil {
							return nil, err
						}
					}
				}
			}
			continue
		}
		for _, ex := range p.hints.CacheExes {
			searchDirs := p.srcDirs
			if sd := resolvePkgHintSubDir(cc, p.rootDir, p.cfg.PkgSrcDir, ex.SrcDir); sd != "" {
				searchDirs = append([]string{sd}, searchDirs...)
			}
			if ex.Root == "" {
				addRule(p, "cache")
				addRule(p, "cache/")
				for _, sd := range searchDirs {
					if err := enq(filepath.Join(sd, "cache.lean")); err != nil {
						return nil, err
					}
					if err := enqTree(sd, []string{"cache"}); err != nil {
						return nil, err
					}
				}
				if err := protectMathlibFallback(p); err != nil {
					return nil, err
				}
				continue
			}
			rel, segs, ok := modRelPath(ex.Root)
			if !ok {
				continue
			}
			stem := strings.Join(segs, "/")
			addRule(p, stem)
			for _, sd := range searchDirs {
				if err := enq(filepath.Join(sd, rel)); err != nil {
					return nil, err
				}
			}
			if nsSegs, owned := protectExeNS(p, segs, stem); owned {
				for _, sd := range searchDirs {
					if err := enqTree(sd, nsSegs); err != nil {
						return nil, err
					}
				}
			}
		}
		if isMathlibName(p.name) || isMathlibName(p.cfg.PkgName) {
			if err := protectMathlibFallback(p); err != nil {
				return nil, err
			}
		}
	}
	pkgRes := newPkgModuleResolver(pkgs, cc, true)
	readBuf := make([]byte, headerReadInitSize)
	for head := 0; head < len(queue); head++ {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		fp := queue[head]
		var imps []string
		var err error
		imps, readBuf, err = readModuleImports(fp, readBuf)
		if err != nil {
			return nil, err
		}
		for _, mod := range imps {
			rel, segs, ok := modRelPath(mod)
			if !ok {
				continue
			}
			if dep, _, dp := pkgRes.resolve(mod, rel, segs); dep != nil {
				addRule(dep, strings.Join(segs, "/"))
				if dp != "" {
					if err := enq(dp); err != nil {
						return nil, err
					}
				}
			}
		}
	}
	return out, nil
}

func otherLibOwns(cfg lakefile.Config, hintLibs []string, slash string) bool {
	dot := strings.ReplaceAll(slash, "/", ".")
	for _, l := range cfg.Libs {
		if l.IsExe || isCacheName(l.Name) {
			continue
		}
		if lakefile.TrimGuillemets(strings.TrimSpace(l.Name)) == dot {
			return true
		}
		for _, x := range append(append([]string(nil), l.Roots...), l.Globs...) {
			if strings.TrimSuffix(strings.TrimSuffix(strings.TrimSpace(x), ".+"), ".*") == dot {
				return true
			}
		}
	}
	for _, name := range hintLibs {
		if !isCacheName(name) && lakefile.TrimGuillemets(strings.TrimSpace(name)) == dot {
			return true
		}
	}
	return false
}
