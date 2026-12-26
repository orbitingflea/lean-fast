package deps

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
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
)

func discoverBoundaries(ctx context.Context, projRoot string, targets []abstract.FilePath) (*projectIndex, []abstract.ModuleName, []string, error) {
	idx, err := loadProjectIndex(ctx, projRoot)
	if err != nil {
		return nil, nil, nil, err
	}
	seeds, err := idx.collectSeeds(ctx, targets)
	if err != nil {
		return nil, nil, nil, err
	}
	cc := idx.canonCache()
	seen := make(map[string]struct{}, len(seeds))
	seenMod := make(map[string]struct{})
	depRoots, uncached := map[string]struct{}{}, map[string]struct{}{}
	queue := make([]string, 0, len(seeds))
	enqCanon := func(c string) {
		if !hasKey(seen, c) {
			seen[c] = struct{}{}
			queue = append(queue, c)
		}
	}
	for _, s := range seeds {
		enqCanon(s)
	}
	var localIdx *localDirIndex
	var pkgRes *pkgModuleResolver
	readBuf := make([]byte, headerReadInitSize)
	for head := 0; head < len(queue); head++ {
		if err := ctx.Err(); err != nil {
			return nil, nil, nil, err
		}
		fp := queue[head]
		var imps []string
		imps, readBuf, err = readModuleImports(fp, readBuf)
		if err != nil {
			return nil, nil, nil, err
		}
		for _, mod := range imps {
			if hasKey(seenMod, mod) {
				continue
			}
			seenMod[mod] = struct{}{}
			rel, segs, ok := modRelPath(mod)
			if !ok {
				continue
			}
			if localIdx == nil {
				localIdx = newLocalDirIndex(idx.localSrcDirs)
			}
			if c, isLocal := localIdx.resolve(idx.projRoot, idx.excluded, cc, rel, segs); isLocal {
				enqCanon(c)
				continue
			}
			if pkgRes == nil {
				pkgRes = newPkgModuleResolver(idx.packages, cc, false)
			}
			if p, _, canonCand := pkgRes.resolve(mod, rel, segs); p != nil {
				if p.isCached {
					depRoots[mod] = struct{}{}
				} else {
					uncached[p.name] = struct{}{}
					if canonCand != "" {
						enqCanon(canonCand)
					}
				}
			}
		}
	}
	roots := make([]abstract.ModuleName, 0, len(depRoots))
	for m := range depRoots {
		roots = append(roots, abstract.ModuleName(m))
	}
	sort.Slice(roots, func(i, j int) bool { return roots[i] < roots[j] })
	ulist := make([]string, 0, len(uncached))
	for name := range uncached {
		ulist = append(ulist, name)
	}
	sort.Strings(ulist)
	return idx, roots, ulist, nil
}

func validateTargets(ctx context.Context, projRoot string, targets []abstract.FilePath) ([]string, error) {
	seen, out := map[string]struct{}{}, make([]string, 0, len(targets))
	for _, t := range targets {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		raw := strings.TrimSpace(string(t))
		if fsutil.ContainsNUL(string(t)) || raw == "" {
			return nil, errInvalid("target file path is empty or contains NUL")
		}
		p := lakefile.ResolveSubPath(projRoot, raw)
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
	cc := idx.canonCache()
	seen, out := map[string]struct{}{}, []string(nil)
	addCanon := func(c string) {
		if pathWithin(idx.projRoot, c) && !anyWithin(idx.excluded, c) && filepath.Base(c) != "lakefile.lean" && !hasKey(seen, c) {
			seen[c], out = struct{}{}, append(out, c)
		}
	}
	walkSub := func(root string) error {
		cRoot := cc.canon(root)
		if _, err := os.Lstat(cRoot); err != nil {
			return nil
		}
		return filepath.WalkDir(cRoot, func(p string, d fs.DirEntry, err error) error {
			if ctx.Err() != nil {
				return ctx.Err()
			}
			if err != nil {
				if errors.Is(err, os.ErrNotExist) && p != cRoot {
					return nil
				}
				return err
			}
			if p == cRoot || d == nil {
				return nil
			}
			typ := d.Type()
			if typ&os.ModeSymlink != 0 {
				return nil
			}
			if d.IsDir() {
				b := d.Name()
				if b == ".lake" || b == ".git" || b == ".worktrees" || anyWithin(idx.excluded, p) {
					return fs.SkipDir
				}
				if _, gErr := os.Lstat(filepath.Join(p, ".git")); gErr == nil {
					return fs.SkipDir
				}
				return nil
			}
			if typ.IsRegular() && strings.HasSuffix(d.Name(), ".lean") {
				addCanon(p)
			}
			return nil
		})
	}
	seedMod := func(srcDir, mod string) bool {
		if rel, _, ok := modRelPath(mod); ok {
			if res, inside := cc.resolveRegularInside(idx.projRoot, filepath.Join(srcDir, rel)); inside {
				addCanon(res)
				return true
			}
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
		cSub := cc.canon(sub)
		if _, gErr := os.Lstat(filepath.Join(sub, ".git")); gErr == nil || !pathWithin(idx.projRoot, cSub) || anyWithin(idx.excluded, cSub) {
			return nil
		}
		return walkSub(cSub)
	}
	for _, l := range idx.rootCfg.Libs {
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
		for _, d := range pruneNestedDirsWithCache(idx.localSrcDirs, cc) {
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

const (
	headerReadInitSize = 4096
	headerMinLookahead = 16
)

// readModuleImports incrementally reads only the Lean module header prefix
// needed to determine imports, reusing buf across calls.
func readModuleImports(fp string, buf []byte) ([]string, []byte, error) {
	f, err := os.Open(fp)
	if err != nil {
		return nil, buf, &depError{abstract.ErrOther, fmt.Sprintf("read module %s: %v", fp, err), err}
	}
	defer f.Close()

	if cap(buf) < headerReadInitSize {
		buf = make([]byte, headerReadInitSize)
	}
	n := 0
	chunk := headerReadInitSize
	for {
		if n+chunk > cap(buf) {
			newCap := cap(buf) * 2
			if newCap < n+chunk {
				newCap = n + chunk
			}
			grown := make([]byte, newCap)
			copy(grown, buf[:n])
			buf = grown
		}
		buf = buf[:cap(buf)]
		got, rErr := f.Read(buf[n : n+chunk])
		n += got
		eof := errors.Is(rErr, io.EOF) || (got == 0 && rErr == nil)
		if rErr != nil && !eof {
			return nil, buf, &depError{abstract.ErrOther, fmt.Sprintf("read module %s: %v", fp, rErr), rErr}
		}
		imps, done, parseErr := scanModuleImportsPrefix(buf[:n], eof)
		if done || eof {
			if parseErr != nil {
				return nil, buf, errInvalid("parse imports in %s: %v", fp, parseErr)
			}
			return imps, buf, nil
		}
		if chunk < 256*1024 {
			chunk *= 4
		}
	}
}

func scanModuleImports(src []byte) ([]string, error) {
	imps, _, err := scanModuleImportsPrefix(src, true)
	return imps, err
}

func scanModuleImportsPrefix(src []byte, eof bool) ([]string, bool, error) {
	hdr, err := leanlex.ScanHeader(src)
	if err != nil {
		if !eof {
			return nil, false, nil
		}
		return nil, true, err
	}
	rest := src[hdr.HeaderEndByte:]
	if hdr.HeaderEndByte == 0 {
		if !eof && len(rest) < 3 {
			return nil, false, nil
		}
		rest = bytes.TrimPrefix(rest, []byte{0xEF, 0xBB, 0xBF})
	}
	rest, err = trimHeaderTrivia(rest)
	if err != nil {
		if !eof {
			return nil, false, nil
		}
		return nil, true, err
	}
	if !eof && !hasCompleteNonHeaderLookahead(rest) {
		return nil, false, nil
	}
	specs := hdr.Imports
	if !hdr.Prelude && len(specs) >= 2 && specs[0].Module == "Init" && specs[1].Module == "Init" {
		specs = specs[2:]
	}
	seen, out := map[string]struct{}{}, []string(nil)
	for _, sp := range specs {
		if sp.Module != "" && !hasKey(seen, sp.Module) {
			seen[sp.Module], out = struct{}{}, append(out, sp.Module)
		}
	}
	return out, true, nil
}

// hasCompleteNonHeaderLookahead reports whether rest (already trimmed of
// leading header trivia) has enough trailing bytes to rule out an incomplete
// header keyword or speculative `public`/`meta` prefix.
func hasCompleteNonHeaderLookahead(rest []byte) bool {
	if len(rest) < headerMinLookahead {
		return false
	}
	cur := rest
	if next, ok := cutKW(cur, "public"); ok {
		var err error
		if cur, err = trimHeaderTrivia(next); err != nil || len(cur) < headerMinLookahead {
			return false
		}
	}
	if next, ok := cutKW(cur, "meta"); ok {
		var err error
		if cur, err = trimHeaderTrivia(next); err != nil || len(cur) < headerMinLookahead {
			return false
		}
	}
	return true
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
