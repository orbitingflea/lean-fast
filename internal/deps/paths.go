package deps

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"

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
	cb, cc := filepath.Clean(base), filepath.Clean(cand)
	if runtime.GOOS != "windows" && filepath.IsAbs(cb) && filepath.IsAbs(cc) {
		if cc == cb {
			return true
		}
		if len(cc) <= len(cb) || !strings.HasPrefix(cc, cb) {
			return false
		}
		if cb[len(cb)-1] == filepath.Separator {
			return true
		}
		return cc[len(cb)] == filepath.Separator
	}
	rel, err := filepath.Rel(cb, cc)
	return err == nil && (rel == "." || (rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))))
}

func pathsOverlap(a, b string) bool {
	return pathWithin(a, b) || pathWithin(b, a)
}

func anyWithin(roots []string, p string) bool {
	for _, r := range roots {
		if pathWithin(r, p) {
			return true
		}
	}
	return false
}

func anyOverlaps(roots []string, p string) bool {
	for _, r := range roots {
		if pathsOverlap(r, p) {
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

type canonCache struct {
	entries map[string]string
}

func newCanonCache() *canonCache {
	return &canonCache{entries: make(map[string]string)}
}

func (cc *canonCache) canon(p string) string {
	abs, err := filepath.Abs(p)
	if err != nil {
		return canonPath(p)
	}
	if c, ok := cc.entries[abs]; ok {
		return c
	}
	if runtime.GOOS == "windows" {
		res := canonPath(abs)
		cc.entries[abs] = res
		return res
	}
	return cc.canonAbsUnix(abs)
}

func (cc *canonCache) canonAbsUnix(abs string) string {
	if c, ok := cc.entries[abs]; ok {
		return c
	}
	parent := filepath.Dir(abs)
	if parent == abs {
		cc.entries[abs] = abs
		return abs
	}
	li, err := os.Lstat(abs)
	if (err == nil && li.Mode()&os.ModeSymlink == 0) || errors.Is(err, os.ErrNotExist) {
		pCanon := cc.canonAbsUnix(parent)
		res := filepath.Join(pCanon, filepath.Base(abs))
		cc.entries[abs] = res
		return res
	}
	res := canonPath(abs)
	cc.entries[abs] = res
	return res
}

// resolveRegularInside verifies p resolves to a regular file within the
// already-canonicalized canonRoot and returns its canonical path.
func (cc *canonCache) resolveRegularInside(canonRoot, p string) (string, bool) {
	if runtime.GOOS == "windows" {
		if st, err := os.Stat(p); err != nil || !st.Mode().IsRegular() {
			return "", false
		}
		res, err := filepath.EvalSymlinks(p)
		if err != nil || !pathWithin(canonRoot, res) {
			return "", false
		}
		return res, true
	}
	li, err := os.Lstat(p)
	if err != nil {
		return "", false
	}
	if li.Mode()&os.ModeSymlink != 0 {
		st, sErr := os.Stat(p)
		if sErr != nil || !st.Mode().IsRegular() {
			return "", false
		}
		res, rErr := filepath.EvalSymlinks(p)
		if rErr != nil || !pathWithin(canonRoot, res) {
			return "", false
		}
		return res, true
	}
	if !li.Mode().IsRegular() {
		return "", false
	}
	abs, err := filepath.Abs(p)
	if err != nil {
		res, rErr := filepath.EvalSymlinks(p)
		if rErr != nil || !pathWithin(canonRoot, res) {
			return "", false
		}
		return res, true
	}
	dirCanon := cc.canonAbsUnix(filepath.Dir(abs))
	res := filepath.Join(dirCanon, filepath.Base(abs))
	if !pathWithin(canonRoot, res) {
		return "", false
	}
	return res, true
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

func pruneNestedDirs(dirs []string) []string {
	if len(dirs) == 0 {
		return nil
	}
	return pruneNestedDirsWithCache(dirs, newCanonCache())
}

func pruneNestedDirsWithCache(dirs []string, cc *canonCache) []string {
	seen := make(map[string]struct{}, len(dirs))
	clean := make([]string, 0, len(dirs))
	for _, d := range dirs {
		if c := cc.canon(d); !hasKey(seen, c) {
			seen[c] = struct{}{}
			clean = append(clean, c)
		}
	}
	sort.Slice(clean, func(i, j int) bool {
		return len(clean[i]) < len(clean[j]) || (len(clean[i]) == len(clean[j]) && clean[i] < clean[j])
	})
	kept := make(map[string]struct{}, len(clean))
	out := make([]string, 0, len(clean))
	for _, d := range clean {
		if hasKeptAncestor(kept, d) {
			continue
		}
		kept[d] = struct{}{}
		out = append(out, d)
	}
	return out
}

func hasKeptAncestor(kept map[string]struct{}, d string) bool {
	if len(kept) == 0 {
		return false
	}
	for cur := filepath.Dir(d); ; {
		if hasKey(kept, cur) && pathWithin(cur, d) {
			return true
		}
		if cur == ".." {
			return false
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return false
		}
		cur = parent
	}
}

func walkRealDirs(ctx context.Context, root string, visitDir func(string) bool, onFile func(string, fs.FileInfo) error) error {
	return filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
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
		typ := d.Type()
		if typ&os.ModeSymlink != 0 {
			return nil
		}
		if d.IsDir() {
			if visitDir != nil && !visitDir(p) {
				return fs.SkipDir
			}
			return nil
		}
		if !typ.IsRegular() {
			return nil
		}
		info, lErr := d.Info()
		if errors.Is(lErr, os.ErrNotExist) {
			return nil
		}
		if lErr != nil {
			return lErr
		}
		if info.Mode()&os.ModeSymlink != 0 || !info.Mode().IsRegular() {
			return nil
		}
		return onFile(p, info)
	})
}
