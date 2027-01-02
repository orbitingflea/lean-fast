package check

import (
	"container/heap"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

var (
	exportTmpSeq     atomic.Uint64
	exportLinkFile   = os.Link
	exportRenameFile = os.Rename
	exportRemoveFile = os.Remove
)

var allExportArtifactSuffixes = []string{
	".olean",
	".olean.server",
	".olean.private",
	".ir",
	".ir.sig",
}

var allowedExportSuffixes = map[string]bool{
	".olean":         true,
	".olean.server":  true,
	".olean.private": true,
	".ir":            true,
	".ir.sig":        true,
}

type plannedModuleExport struct {
	mod     string
	dstStem string
	parts   []plannedPartCopy
	emitted map[string]bool
}

type plannedPartCopy struct {
	src    string
	dst    string
	relDst string
	suffix string
}

type stringMinHeap []string

func (h stringMinHeap) Len() int           { return len(h) }
func (h stringMinHeap) Less(i, j int) bool { return h[i] < h[j] }
func (h stringMinHeap) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *stringMinHeap) Push(x any)        { *h = append(*h, x.(string)) }
func (h *stringMinHeap) Pop() any {
	old := *h
	n := len(old)
	v := old[n-1]
	*h = old[:n-1]
	return v
}

// orderExportModules returns the module names in resolved in deterministic
// topological dependency order (dependencies before importers, breaking ties
// alphabetically) so exported `.olean` mtimes are monotonic with imports.
func orderExportModules(
	resolved map[string]workspace.ResolvedModuleArtifact,
	deps map[string][]string,
) []string {
	if len(resolved) <= 1 || len(deps) == 0 {
		mods := make([]string, 0, len(resolved))
		for mod := range resolved {
			mods = append(mods, mod)
		}
		sort.Strings(mods)
		return mods
	}

	inDegree := make(map[string]int, len(resolved))
	revAdj := make(map[string][]string, len(resolved))
	for mod := range resolved {
		inDegree[mod] = 0
	}
	for mod := range resolved {
		rawDeps := deps[mod]
		if len(rawDeps) == 0 {
			continue
		}
		seen := make(map[string]bool, len(rawDeps))
		for _, dep := range rawDeps {
			if dep == mod || seen[dep] {
				continue
			}
			if _, ok := resolved[dep]; !ok {
				continue
			}
			seen[dep] = true
			inDegree[mod]++
			revAdj[dep] = append(revAdj[dep], mod)
		}
	}

	ready := &stringMinHeap{}
	for mod, deg := range inDegree {
		if deg == 0 {
			*ready = append(*ready, mod)
		}
	}
	heap.Init(ready)

	ordered := make([]string, 0, len(resolved))
	emitted := make(map[string]bool, len(resolved))
	for ready.Len() > 0 {
		mod := heap.Pop(ready).(string)
		ordered = append(ordered, mod)
		emitted[mod] = true
		for _, child := range revAdj[mod] {
			inDegree[child]--
			if inDegree[child] == 0 {
				heap.Push(ready, child)
			}
		}
	}

	if len(ordered) < len(resolved) {
		rem := make([]string, 0, len(resolved)-len(ordered))
		for mod := range resolved {
			if !emitted[mod] {
				rem = append(rem, mod)
			}
		}
		sort.Strings(rem)
		ordered = append(ordered, rem...)
	}
	return ordered
}

// exportResolvedArtifactsOrdered materializes clean, unstubbed `.olean` (and
// companion `.olean.*`/`.ir*`) files for every module in resolved into
// exportDir in topological dependency order.
//
// It validates every module and source artifact up front before touching
// exportDir, copies each file atomically via a same-directory temporary file
// and rename, removes stale companion suffixes for each exported module, and
// when pruneStale is true (CheckAll runs) removes stale exported artifact files
// left behind by deleted modules without touching unrelated files.
func exportResolvedArtifactsOrdered(
	ctx context.Context,
	exportDir string,
	resolved map[string]workspace.ResolvedModuleArtifact,
	deps map[string][]string,
	pruneStale bool,
) *abstract.Failure {
	if f := failureFromContext(ctx); f != nil {
		return f
	}
	cleanExport := filepath.Clean(exportDir)
	if cleanExport == "" {
		return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir is empty")
	}

	mods := orderExportModules(resolved, deps)

	plans := make([]plannedModuleExport, 0, len(mods))
	exportedRelPaths := make(map[string]bool, len(mods)*2)

	for _, mod := range mods {
		art := resolved[mod]
		if !art.Unstubbed || art.HasStubbedTheorems {
			return makeFailure(
				abstract.ErrOther, false,
				"refusing to export stubbed artifact for module %s", mod,
			)
		}
		if len(art.OleanParts) == 0 || strings.TrimSpace(art.BaseOleanPath) == "" {
			return makeFailure(
				abstract.ErrOther, false,
				"module %s produced no .olean artifacts to export", mod,
			)
		}
		srcBase := filepath.Clean(art.BaseOleanPath)
		if !strings.HasSuffix(srcBase, ".olean") {
			return makeFailure(
				abstract.ErrOther, false,
				"unexpected base .olean path %q for module %s", art.BaseOleanPath, mod,
			)
		}
		srcStem := strings.TrimSuffix(srcBase, ".olean")

		dstBase := filepath.Clean(workspace.ModuleArtifactBase(cleanExport, mod))
		relBase, rErr := filepath.Rel(cleanExport, dstBase)
		if rErr != nil || !workspace.IsCleanSubpath(relBase) {
			return makeFailure(
				abstract.ErrInvalidInput, false,
				"module %s maps outside export_olean_dir %q", mod, cleanExport,
			)
		}
		dstStem := strings.TrimSuffix(dstBase, ".olean")

		srcPaths := make([]string, 0, len(art.OleanParts)+len(art.IRParts))
		srcPaths = append(srcPaths, art.OleanParts...)
		srcPaths = append(srcPaths, art.IRParts...)

		emitted := make(map[string]bool, len(srcPaths))
		parts := make([]plannedPartCopy, 0, len(srcPaths))
		for _, rawSrc := range srcPaths {
			src := filepath.Clean(strings.TrimSpace(rawSrc))
			if src == "" || !strings.HasPrefix(src, srcStem) {
				return makeFailure(
					abstract.ErrOther, false,
					"unexpected artifact path %q for module %s", rawSrc, mod,
				)
			}
			suffix := strings.TrimPrefix(src, srcStem)
			if !allowedExportSuffixes[suffix] {
				return makeFailure(
					abstract.ErrOther, false,
					"unexpected artifact suffix %q for module %s", suffix, mod,
				)
			}
			if emitted[suffix] {
				continue
			}
			fi, sErr := os.Stat(src)
			if sErr != nil {
				return makeFailure(
					abstract.ErrOther, false,
					"stat artifact %q for module %s: %v", src, mod, sErr,
				)
			}
			if !fi.Mode().IsRegular() {
				return makeFailure(
					abstract.ErrOther, false,
					"artifact %q for module %s is not a regular file", src, mod,
				)
			}
			dst := dstStem + suffix
			relDst, relErr := filepath.Rel(cleanExport, dst)
			if relErr != nil || !workspace.IsCleanSubpath(relDst) {
				return makeFailure(
					abstract.ErrInvalidInput, false,
					"artifact %q for module %s escapes export_olean_dir", dst, mod,
				)
			}
			emitted[suffix] = true
			relSlash := filepath.ToSlash(relDst)
			exportedRelPaths[relSlash] = true
			parts = append(parts, plannedPartCopy{
				src:    src,
				dst:    dst,
				relDst: relSlash,
				suffix: suffix,
			})
		}
		if !emitted[".olean"] {
			return makeFailure(
				abstract.ErrOther, false,
				"module %s missing primary .olean artifact", mod,
			)
		}
		plans = append(plans, plannedModuleExport{
			mod:     mod,
			dstStem: dstStem,
			parts:   parts,
			emitted: emitted,
		})
	}

	if err := ensureExportRootDir(cleanExport); err != nil {
		return makeFailure(abstract.ErrInvalidInput, false, "prepare export_olean_dir %q: %v", cleanExport, err)
	}

	unlockExport, lockErr := fsutil.AcquireDirLock(ctx, cleanExport)
	if lockErr != nil {
		if f := failureFromContext(ctx); f != nil {
			return f
		}
		return makeFailure(abstract.ErrOther, false, "lock export_olean_dir %q: %v", cleanExport, lockErr)
	}
	defer unlockExport()

	if err := prevalidateExportDestination(ctx, cleanExport, plans, pruneStale); err != nil {
		if f := failureFromContext(ctx); f != nil {
			return f
		}
		return makeFailure(abstract.ErrOther, false, "validate export_olean_dir %q: %v", cleanExport, err)
	}

	var modMaxMTime map[string]time.Time
	if len(deps) > 0 {
		modMaxMTime = make(map[string]time.Time, len(plans))
	}

	for _, p := range plans {
		if f := failureFromContext(ctx); f != nil {
			return f
		}
		relDir, rErr := filepath.Rel(cleanExport, filepath.Dir(p.dstStem+".olean"))
		if rErr != nil {
			return makeFailure(abstract.ErrOther, false, "resolve export subdir for %s: %v", p.mod, rErr)
		}
		if relDir != "." {
			if err := mkdirAllNoSymlinks(cleanExport, relDir); err != nil {
				return makeFailure(abstract.ErrOther, false, "create export dir for %s: %v", p.mod, err)
			}
		}
		var depMTimeFloor time.Time
		if modMaxMTime != nil {
			for _, dep := range deps[p.mod] {
				if dep == p.mod {
					continue
				}
				if dt := modMaxMTime[dep]; dt.After(depMTimeFloor) {
					depMTimeFloor = dt
				}
			}
		}
		var ownMaxMTime time.Time
		type stagedPart struct {
			part    plannedPartCopy
			tmpPath string
			existed bool
		}
		staged := make([]stagedPart, 0, len(p.parts))
		var stales []string
		baks := make(map[string]string, len(allExportArtifactSuffixes))
		cleanupTemps := func() {
			for _, s := range staged {
				if s.tmpPath != "" {
					_ = os.Remove(s.tmpPath)
				}
			}
			for _, bak := range baks {
				_ = os.Remove(bak)
			}
		}
		for _, part := range p.parts {
			if f := failureFromContext(ctx); f != nil {
				cleanupTemps()
				return f
			}
			tmpPath, existed, err := stageExportFile(part.src, part.dst)
			if err != nil {
				cleanupTemps()
				return makeFailure(abstract.ErrOther, false, "export %s (%s): %v", p.mod, part.suffix, err)
			}
			if modMaxMTime != nil {
				if st, sErr := os.Stat(tmpPath); sErr == nil {
					mt := st.ModTime()
					if !depMTimeFloor.IsZero() && mt.Before(depMTimeFloor) {
						if cErr := os.Chtimes(tmpPath, depMTimeFloor, depMTimeFloor); cErr == nil {
							mt = depMTimeFloor
						}
					}
					if mt.After(ownMaxMTime) {
						ownMaxMTime = mt
					}
				}
			}
			staged = append(staged, stagedPart{part: part, tmpPath: tmpPath, existed: existed})
		}
		for _, suffix := range allExportArtifactSuffixes {
			if p.emitted[suffix] {
				continue
			}
			stale := p.dstStem + suffix
			_, ok, lErr := statExistingRegularFile(stale)
			if lErr != nil {
				cleanupTemps()
				return makeFailure(abstract.ErrOther, false, "inspect stale companion %q for %s: %v", stale, p.mod, lErr)
			}
			if ok {
				stales = append(stales, stale)
			}
		}
		if f := failureFromContext(ctx); f != nil {
			cleanupTemps()
			return f
		}
		backup := func(dst string) (bool, error) {
			bak := filepath.Join(filepath.Dir(dst), fmt.Sprintf(".%s.bak.tmp.%d.%d", filepath.Base(dst), os.Getpid(), exportTmpSeq.Add(1)))
			ok, err := backupExportFile(dst, bak)
			if err != nil || !ok {
				return false, err
			}
			baks[dst] = bak
			return true, nil
		}
		for i := range staged {
			if staged[i].existed {
				ok, err := backup(staged[i].part.dst)
				if err != nil {
					cleanupTemps()
					return makeFailure(abstract.ErrOther, false, "backup %q for %s: %v", staged[i].part.dst, p.mod, err)
				}
				staged[i].existed = ok
			}
		}
		for _, stale := range stales {
			if _, err := backup(stale); err != nil {
				cleanupTemps()
				return makeFailure(abstract.ErrOther, false, "backup %q for %s: %v", stale, p.mod, err)
			}
		}
		if f := failureFromContext(ctx); f != nil {
			cleanupTemps()
			return f
		}
		rollback := func(committed, removed int) string {
			var errs []string
			restore := func(dst string) {
				if bak := baks[dst]; bak != "" {
					if rErr := exportRenameFile(bak, dst); rErr != nil {
						errs = append(errs, fmt.Sprintf("restore %q from %q: %v", dst, bak, rErr))
					}
					delete(baks, dst)
				}
			}
			for i := removed - 1; i >= 0; i-- {
				restore(stales[i])
			}
			for i := committed - 1; i >= 0; i-- {
				if staged[i].existed {
					restore(staged[i].part.dst)
				} else if rmErr := exportRemoveFile(staged[i].part.dst); rmErr != nil && !errors.Is(rmErr, os.ErrNotExist) {
					errs = append(errs, fmt.Sprintf("remove %q: %v", staged[i].part.dst, rmErr))
				}
			}
			cleanupTemps()
			return strings.Join(errs, "; ")
		}
		for i := range staged {
			if err := exportRenameFile(staged[i].tmpPath, staged[i].part.dst); err != nil {
				if rb := rollback(i, 0); rb != "" {
					return makeFailure(abstract.ErrOther, false, "export %s (%s): %v (rollback errors: %s)", p.mod, staged[i].part.suffix, err, rb)
				}
				return makeFailure(abstract.ErrOther, false, "export %s (%s): %v", p.mod, staged[i].part.suffix, err)
			}
			staged[i].tmpPath = ""
		}
		for i, stale := range stales {
			if rmErr := exportRemoveFile(stale); rmErr != nil && !errors.Is(rmErr, os.ErrNotExist) {
				if rb := rollback(len(staged), i); rb != "" {
					return makeFailure(abstract.ErrOther, false, "remove stale companion %q for %s: %v (rollback errors: %s)", stale, p.mod, rmErr, rb)
				}
				return makeFailure(abstract.ErrOther, false, "remove stale companion %q for %s: %v", stale, p.mod, rmErr)
			}
		}
		if modMaxMTime != nil && !ownMaxMTime.IsZero() {
			modMaxMTime[p.mod] = ownMaxMTime
		}
		cleanupTemps()
	}

	if pruneStale {
		if _, err := pruneStaleExportArtifacts(ctx, cleanExport, cleanExport, exportedRelPaths); err != nil {
			if f := failureFromContext(ctx); f != nil {
				return f
			}
			return makeFailure(abstract.ErrOther, false, "prune stale exported artifacts in %q: %v", cleanExport, err)
		}
	}
	return nil
}

func prevalidateExportDestination(
	ctx context.Context,
	cleanExport string,
	plans []plannedModuleExport,
	pruneStale bool,
) error {
	for _, p := range plans {
		if err := ctx.Err(); err != nil {
			return err
		}
		relDir, rErr := filepath.Rel(cleanExport, filepath.Dir(p.dstStem+".olean"))
		if rErr != nil {
			return fmt.Errorf("resolve export subdir for %s: %w", p.mod, rErr)
		}
		if relDir != "." {
			if err := validateExistingSubdirNoSymlinks(cleanExport, relDir); err != nil {
				return fmt.Errorf("export subdir for %s: %w", p.mod, err)
			}
		}
		for _, suffix := range allExportArtifactSuffixes {
			dstPath := p.dstStem + suffix
			if _, _, lErr := statExistingRegularFile(dstPath); lErr != nil {
				return fmt.Errorf("inspect destination %q for %s: %w", dstPath, p.mod, lErr)
			}
		}
	}
	if pruneStale {
		if err := validateNoSymlinkedExportEntries(ctx, cleanExport); err != nil {
			return err
		}
	}
	return nil
}

func validateExistingSubdirNoSymlinks(rootDir, relSubDir string) error {
	cleanRel := filepath.Clean(relSubDir)
	if cleanRel == "." || cleanRel == "" {
		return nil
	}
	if !workspace.IsCleanSubpath(cleanRel) {
		return fmt.Errorf("subdir %q escapes export root", relSubDir)
	}
	cur := rootDir
	for _, seg := range strings.Split(filepath.ToSlash(cleanRel), "/") {
		if seg == "" || seg == "." {
			continue
		}
		cur = filepath.Join(cur, seg)
		lfi, err := os.Lstat(cur)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				return nil
			}
			return err
		}
		if lfi.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("refusing to traverse symlink %q inside export_olean_dir", cur)
		}
		if !lfi.IsDir() {
			return fmt.Errorf("path %q exists and is not a directory", cur)
		}
	}
	return nil
}

func checkPruneSymlinkEntry(full, name string) error {
	if isExportedArtifactFilename(name) {
		return fmt.Errorf("refusing symlinked artifact %q inside export_olean_dir", full)
	}
	st, err := os.Stat(full)
	if err != nil || st.IsDir() {
		return fmt.Errorf("refusing symlinked directory or broken symlink %q inside export_olean_dir", full)
	}
	return nil
}

func validateNoSymlinkedExportEntries(ctx context.Context, curDir string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	entries, err := os.ReadDir(curDir)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		return err
	}
	for _, entry := range entries {
		if err := ctx.Err(); err != nil {
			return err
		}
		name := entry.Name()
		if isExportTempFilename(name) {
			continue
		}
		full := filepath.Join(curDir, name)
		typ := entry.Type()
		if typ&os.ModeSymlink != 0 {
			if err := checkPruneSymlinkEntry(full, name); err != nil {
				return err
			}
			continue
		}
		if typ.IsDir() {
			if err := validateNoSymlinkedExportEntries(ctx, full); err != nil {
				return err
			}
		}
	}
	return nil
}

func ensureExportRootDir(exportDir string) error {
	cleanExport := filepath.Clean(exportDir)
	lfi, err := os.Lstat(cleanExport)
	if err == nil {
		if lfi.Mode()&os.ModeSymlink != 0 {
			return errors.New("path must not be a symlink")
		}
		if !lfi.IsDir() {
			return errors.New("path exists and is not a directory")
		}
		return nil
	}
	if !errors.Is(err, os.ErrNotExist) {
		return err
	}

	// Find the deepest existing ancestor via os.Lstat and create missing tail
	// segments via mkdirAllNoSymlinks so symlinks are never silently traversed.
	existing := filepath.Dir(cleanExport)
	var base string
	for {
		afi, aErr := os.Lstat(existing)
		if aErr == nil {
			if afi.Mode()&os.ModeSymlink != 0 {
				resolved, rErr := filepath.EvalSymlinks(existing)
				if rErr != nil {
					return fmt.Errorf("ancestor %q is a broken or dangling symlink: %w", existing, rErr)
				}
				rfi, sErr := os.Stat(resolved)
				if sErr != nil || !rfi.IsDir() {
					return fmt.Errorf("symlink ancestor %q does not resolve to a directory", existing)
				}
				base = filepath.Clean(resolved)
			} else {
				if !afi.IsDir() {
					return fmt.Errorf("ancestor %q exists and is not a directory", existing)
				}
				base = existing
			}
			break
		}
		if !errors.Is(aErr, os.ErrNotExist) {
			return aErr
		}
		next := filepath.Dir(existing)
		if next == existing {
			return fmt.Errorf("no existing ancestor directory for %q", cleanExport)
		}
		existing = next
	}

	relTail, rErr := filepath.Rel(existing, cleanExport)
	if rErr != nil || !workspace.IsCleanSubpath(relTail) {
		return fmt.Errorf("resolve missing export directory tail for %q", cleanExport)
	}
	if err := mkdirAllNoSymlinks(base, relTail); err != nil {
		return err
	}
	lfi, err = os.Lstat(cleanExport)
	if err != nil {
		return err
	}
	if lfi.Mode()&os.ModeSymlink != 0 || !lfi.IsDir() {
		return errors.New("path is not a real directory")
	}
	return nil
}

func mkdirAllNoSymlinks(rootDir, relSubDir string) error {
	cleanRel := filepath.Clean(relSubDir)
	if cleanRel == "." || cleanRel == "" {
		return nil
	}
	if !workspace.IsCleanSubpath(cleanRel) {
		return fmt.Errorf("subdir %q escapes export root", relSubDir)
	}
	cur := rootDir
	for _, seg := range strings.Split(filepath.ToSlash(cleanRel), "/") {
		if seg == "" || seg == "." {
			continue
		}
		cur = filepath.Join(cur, seg)
		lfi, err := os.Lstat(cur)
		if err == nil {
			if lfi.Mode()&os.ModeSymlink != 0 {
				return fmt.Errorf("refusing to traverse symlink %q inside export_olean_dir", cur)
			}
			if !lfi.IsDir() {
				return fmt.Errorf("path %q exists and is not a directory", cur)
			}
			continue
		}
		if !errors.Is(err, os.ErrNotExist) {
			return err
		}
		if mkErr := os.Mkdir(cur, 0o755); mkErr != nil {
			if errors.Is(mkErr, os.ErrExist) {
				reLfi, reErr := os.Lstat(cur)
				if reErr != nil {
					return reErr
				}
				if reLfi.Mode()&os.ModeSymlink != 0 || !reLfi.IsDir() {
					return fmt.Errorf("path %q is not a real directory", cur)
				}
				continue
			}
			return mkErr
		}
	}
	return nil
}

func statExistingRegularFile(path string) (os.FileInfo, bool, error) {
	lfi, err := os.Lstat(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil, false, nil
		}
		return nil, false, err
	}
	if lfi.Mode()&os.ModeSymlink != 0 {
		return nil, false, fmt.Errorf("refusing symlinked path %q", path)
	}
	if lfi.IsDir() {
		return nil, false, fmt.Errorf("path %q is a directory", path)
	}
	if !lfi.Mode().IsRegular() {
		return nil, false, fmt.Errorf("path %q is not a regular file", path)
	}
	return lfi, true, nil
}

func copyFileToNew(srcPath, dstPath string, perm os.FileMode) error {
	src, err := os.Open(srcPath)
	if err != nil {
		return err
	}
	defer func() {
		_ = src.Close()
	}()

	dst, err := os.OpenFile(dstPath, os.O_CREATE|os.O_EXCL|os.O_WRONLY, perm)
	if err != nil {
		return err
	}
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(dstPath)
		}
	}()

	if _, err := io.Copy(dst, src); err != nil {
		_ = dst.Close()
		return err
	}
	if err := dst.Close(); err != nil {
		return err
	}
	cleanup = false
	return nil
}

func backupExportFile(dst, bak string) (bool, error) {
	if err := exportLinkFile(dst, bak); err == nil {
		return true, nil
	} else if errors.Is(err, os.ErrNotExist) {
		return false, nil
	}
	lfi, ok, err := statExistingRegularFile(dst)
	if err != nil || !ok {
		return false, err
	}
	if err := copyFileToNew(dst, bak, lfi.Mode().Perm()|0o200); err != nil {
		return false, err
	}
	return true, nil
}

func stageExportFile(srcPath, dstPath string) (string, bool, error) {
	_, existed, err := statExistingRegularFile(dstPath)
	if err != nil {
		return "", false, err
	}
	seq := exportTmpSeq.Add(1)
	tmpPath := filepath.Join(
		filepath.Dir(dstPath),
		fmt.Sprintf(".%s.tmp.%d.%d", filepath.Base(dstPath), os.Getpid(), seq),
	)
	if err := copyFileToNew(srcPath, tmpPath, 0o644); err != nil {
		return "", false, err
	}
	return tmpPath, existed, nil
}

func isExportedArtifactFilename(name string) bool {
	for _, suf := range allExportArtifactSuffixes {
		if strings.HasSuffix(name, suf) {
			return true
		}
	}
	return false
}

func isExportTempFilename(name string) bool {
	return strings.HasPrefix(name, ".") && strings.Contains(name, ".tmp.")
}

func pruneStaleExportArtifacts(ctx context.Context, rootDir, curDir string, keepRel map[string]bool) (bool, error) {
	if err := ctx.Err(); err != nil {
		return false, err
	}
	entries, err := os.ReadDir(curDir)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return false, nil
		}
		return false, err
	}
	prunedAny := false
	for _, entry := range entries {
		if err := ctx.Err(); err != nil {
			return prunedAny, err
		}
		name := entry.Name()
		if isExportTempFilename(name) {
			continue
		}
		full := filepath.Join(curDir, name)
		typ := entry.Type()
		if typ&os.ModeSymlink != 0 {
			if err := checkPruneSymlinkEntry(full, name); err != nil {
				return prunedAny, err
			}
			continue
		}
		if typ.IsDir() {
			childPruned, err := pruneStaleExportArtifacts(ctx, rootDir, full, keepRel)
			if err != nil {
				return prunedAny, err
			}
			if childPruned {
				prunedAny = true
				if subEntries, rErr := os.ReadDir(full); rErr == nil && len(subEntries) == 0 {
					_ = os.Remove(full)
				}
			}
			continue
		}
		if !typ.IsRegular() || !isExportedArtifactFilename(name) {
			continue
		}
		rel, rErr := filepath.Rel(rootDir, full)
		if rErr != nil || !workspace.IsCleanSubpath(rel) {
			continue
		}
		if !keepRel[filepath.ToSlash(rel)] {
			if rmErr := os.Remove(full); rmErr != nil && !errors.Is(rmErr, os.ErrNotExist) {
				return prunedAny, rmErr
			}
			prunedAny = true
		}
	}
	return prunedAny, nil
}
