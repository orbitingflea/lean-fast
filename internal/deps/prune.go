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

// Deny-list checked ahead of expendableSuffixes so required proof, IR, trace,
// native lib, JS widget, archive, and sidecar files can never be pruned.
var protectedSuffixes = []string{
	".olean", ".olean.hash", ".olean.server", ".olean.server.hash",
	".olean.private", ".olean.private.hash",
	".ir", ".ir.hash", ".ir.sig", ".ir.sig.hash", ".trace", ".trace.hash",
	".so", ".so.hash", ".dylib", ".dylib.hash", ".dll", ".dll.hash",
	".a", ".a.hash", ".ltar", ".ltar.hash", ".js", ".js.map", ".wasm",
}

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
	low := strings.ToLower(base)
	for _, s := range protectedSuffixes {
		if strings.HasSuffix(low, s) {
			return "", false
		}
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
	projRoot = canonPath(projRoot)
	rootBuild := canonPath(filepath.Join(projRoot, ".lake", "build"))
	manifestBuild := canonPath(filepath.Join(idx.lakeDir, "build"))
	var raw, excl []string
	for _, e := range idx.entries {
		if !e.managed { // Never prune uncopied local `type: "path"` dependencies.
			excl = append(excl, canonPath(pkgBuildDir(e.pkgDir)), canonPath(filepath.Join(e.baseDir, ".lake", "build")))
			if c := canonPath(e.pkgDir); !pathWithin(c, projRoot) {
				excl = append(excl, c)
			}
			continue
		}
		if !pathWithin(canonPath(e.pkgDir), projRoot) {
			raw = append(raw, pkgBuildDir(e.pkgDir))
		}
		if e.pkg.SubDir != "" && !pathWithin(canonPath(e.baseDir), projRoot) {
			raw = append(raw, filepath.Join(e.baseDir, ".lake", "build"))
		}
	}
	if okDir, ok := realDirInside(projRoot, idx.pkgsDir); ok {
		ents, _ := os.ReadDir(okDir)
		for _, e := range ents {
			if sub := filepath.Join(okDir, e.Name()); isRealDir(sub) {
				raw = append(raw, filepath.Join(sub, ".lake", "build"))
			}
		}
	}
	var buildDirs []string
	for _, cand := range raw {
		if v, ok := realDirInside(projRoot, cand); ok && !pathWithin(rootBuild, v) && !pathWithin(manifestBuild, v) && !anyWithin(excl, v) {
			buildDirs = append(buildDirs, v)
		}
	}
	buildDirs = pruneNestedDirs(buildDirs)
	if len(buildDirs) == 0 {
		return 0, 0, nil
	}
	protByDir := collectCacheProtected(ctx, idx)
	type cand struct {
		path  string
		inode inodeKey
		has   bool
		alloc int64
	}
	var cands []cand
	kept := map[inodeKey]struct{}{}
	nlinks := map[inodeKey]uint64{}
	for _, root := range buildDirs {
		rules := protByDir[canonPath(root)]
		err = walkRealDirs(ctx, root, nil, func(p string, info fs.FileInfo) error {
			m := fsutil.StatInode(info)
			k := inodeKey{m.Dev, m.Ino}
			if m.Valid && m.Nlink > nlinks[k] {
				nlinks[k] = m.Nlink
			}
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
				if m.Valid {
					kept[k] = struct{}{}
				}
				return nil
			}
			cands = append(cands, cand{p, k, m.Valid, m.AllocBytes})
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
			if _, live := kept[c.inode]; !live {
				if n := nlinks[c.inode]; n > 0 && unlinked[c.inode] == n {
					reclaimed = satAdd(reclaimed, c.alloc)
				}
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

func pkgBuildDir(pkgDir string) string {
	if m, err := lakefile.ReadManifest(pkgDir); err == nil && m != nil && strings.TrimSpace(m.LakeDir) != "" {
		return filepath.Join(subPath(pkgDir, m.LakeDir), "build")
	}
	return filepath.Join(pkgDir, ".lake", "build")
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

func collectCacheProtected(ctx context.Context, idx *projectIndex) map[string][]string {
	out, seen, visited := map[string][]string{}, map[string]struct{}{}, map[string]struct{}{}
	var queue []string
	addRule := func(p *pkgInfo, rule string) {
		if rule == "" || rule == "/" {
			return
		}
		for _, bd := range []string{canonPath(pkgBuildDir(p.rootDir)), canonPath(filepath.Join(p.baseDir, ".lake", "build"))} {
			if k := bd + "\x00" + rule; !hasKey(seen, k) {
				seen[k], out[bd] = struct{}{}, append(out[bd], rule)
			}
		}
	}
	enq := func(fp string) {
		if info, err := os.Lstat(fp); err == nil && info.Mode()&os.ModeSymlink == 0 && info.Mode().IsRegular() {
			if c := canonPath(fp); !hasKey(visited, c) {
				visited[c], queue = struct{}{}, append(queue, c)
			}
		}
	}
	enqTree := func(base string, segs []string) {
		sub := filepath.Join(append([]string{base}, segs...)...)
		if base != "" && isRealDir(sub) {
			_ = walkRealDirs(ctx, sub, nil, func(p string, _ fs.FileInfo) error {
				if strings.HasSuffix(p, ".lean") {
					enq(p)
				}
				return nil
			})
		}
	}
	pkgs := append([]*pkgInfo(nil), idx.packages...)
	seenPkg := map[string]struct{}{}
	for _, p := range pkgs {
		seenPkg[p.rootDir] = struct{}{}
	}
	if okDir, ok := realDirInside(idx.projRoot, idx.pkgsDir); ok {
		ents, _ := os.ReadDir(okDir)
		for _, e := range ents {
			sub := filepath.Join(okDir, e.Name())
			c := canonPath(sub)
			if isRealDir(sub) && !hasKey(seenPkg, c) {
				seenPkg[c] = struct{}{}
				cfg, hints, _, _ := loadLakefile(ctx, c, "")
				pkgs = append(pkgs, &pkgInfo{name: e.Name(), rootDir: c, baseDir: c, cfg: cfg, hints: hints, srcDirs: pkgSrcDirs(c, cfg, hints)})
			}
		}
	}
	protectMathlibFallback := func(p *pkgInfo) {
		addRule(p, "Cache")
		addRule(p, "Cache/")
		for _, sd := range p.srcDirs {
			enq(filepath.Join(sd, "Cache.lean"))
			enqTree(sd, []string{"Cache"})
		}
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
						if l.SrcDir != "" {
							enq(filepath.Join(l.SrcDir, rel))
						}
					}
					if l.IsExe {
						ns := segs[0]
						if len(segs) > 1 {
							ns = strings.Join(segs[:len(segs)-1], "/")
						}
						if !otherLibOwns(p.cfg, p.hints.LibNames, ns) {
							addRule(p, ns)
							addRule(p, ns+"/")
						} else if len(segs) > 1 {
							addRule(p, stem+"/")
						}
					} else if strings.HasSuffix(spec, ".+") || strings.HasSuffix(spec, ".*") || len(l.Globs) == 0 {
						if len(l.Globs) > 0 {
							addRule(p, stem+"/")
						}
						enqTree(l.SrcDir, segs)
					}
				}
			}
			continue
		}
		if p.hints.HasCacheExe {
			for _, ex := range p.hints.CacheExes {
				searchDirs := p.srcDirs
				if sd := resolvePkgHintSubDir(p.rootDir, p.cfg.PkgSrcDir, ex.SrcDir); sd != "" {
					searchDirs = append([]string{sd}, searchDirs...)
				}
				if ex.Root == "" {
					addRule(p, "cache")
					addRule(p, "cache/")
					for _, sd := range searchDirs {
						enq(filepath.Join(sd, "cache.lean"))
						enqTree(sd, []string{"cache"})
					}
					protectMathlibFallback(p)
					continue
				}
				rel, segs, ok := modRelPath(ex.Root)
				if !ok {
					continue
				}
				stem := strings.Join(segs, "/")
				addRule(p, stem)
				for _, sd := range searchDirs {
					enq(filepath.Join(sd, rel))
				}
				ns := segs[0]
				if len(segs) > 1 {
					ns = strings.Join(segs[:len(segs)-1], "/")
				}
				if !otherLibOwns(p.cfg, p.hints.LibNames, ns) {
					addRule(p, ns)
					addRule(p, ns+"/")
					nsSegs := segs
					if len(segs) > 1 {
						nsSegs = segs[:len(segs)-1]
					}
					for _, sd := range searchDirs {
						enqTree(sd, nsSegs)
					}
				} else if len(segs) > 1 {
					addRule(p, stem+"/")
				}
			}
			if isMathlibName(p.name) || isMathlibName(p.cfg.PkgName) {
				protectMathlibFallback(p)
			}
			continue
		}
		if isMathlibName(p.name) || isMathlibName(p.cfg.PkgName) {
			protectMathlibFallback(p)
		}
	}
	for len(queue) > 0 && ctx.Err() == nil {
		fp := queue[0]
		queue = queue[1:]
		data, err := os.ReadFile(fp)
		if err != nil {
			continue
		}
		if imps, err := scanModuleImports(data); err == nil {
			for _, mod := range imps {
				if dep, dp := resolvePkgModule(pkgs, mod, true); dep != nil {
					if _, segs, ok := modRelPath(mod); ok {
						addRule(dep, strings.Join(segs, "/"))
					}
					if dp != "" {
						enq(dp)
					}
				}
			}
		}
	}
	return out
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
