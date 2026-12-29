package workspace

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"

	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func resolveTargets(ctx context.Context, layout *ProjectLayout, baseWD string, in CheckPlanInput) ([]discoveredTarget, error) {
	if in.Stdin != nil {
		if in.All {
			return nil, errors.New("--stdin cannot be combined with --all")
		}
		if strings.TrimSpace(in.Stdin.Target) == "" {
			return nil, errors.New("stdin target file path is required")
		}
		absT, err := resolvePathFrom(baseWD, in.Stdin.Target)
		if err != nil {
			return nil, err
		}
		if len(in.Targets) > 1 {
			return nil, errors.New("--stdin allows at most one matching target")
		}
		if len(in.Targets) == 1 {
			t0, err := resolvePathFrom(baseWD, in.Targets[0])
			if err != nil || t0 != absT {
				return nil, fmt.Errorf("--stdin target %q does not match positional target %q", absT, in.Targets[0])
			}
		}
		mod, sd := MapFileToModule(layout, absT)
		return []discoveredTarget{{
			mod:        mod,
			absFile:    absT,
			srcDir:     sd,
			inMemBytes: in.Stdin.Content,
			volatile:   true,
		}}, nil
	}

	var out []discoveredTarget
	seenFile := make(map[string]bool)
	addFile := func(absFile string) {
		clean := filepath.Clean(absFile)
		if seenFile[clean] || filepath.Base(clean) == "lakefile.lean" {
			return
		}
		seenFile[clean] = true
		mod, sd := MapFileToModule(layout, clean)
		out = append(out, discoveredTarget{mod: mod, absFile: clean, srcDir: sd})
	}

	if in.All {
		files, err := EnumerateWorkspaceLeanFiles(layout, baseWD, false)
		if err != nil {
			return nil, err
		}
		for _, f := range files {
			addFile(f)
		}
		return sortTargets(out), nil
	}

	if len(in.Targets) > 0 {
		for _, raw := range in.Targets {
			cand, err := resolvePathFrom(baseWD, raw)
			if err == nil {
				if st, sErr := os.Stat(cand); sErr == nil {
					if st.IsDir() {
						files, wErr := walkLeanDir(cand)
						if wErr != nil {
							return nil, wErr
						}
						for _, f := range files {
							addFile(f)
						}
						continue
					}
					if filepath.Ext(cand) != ".lean" {
						return nil, fmt.Errorf("target file %s is not a .lean source file", cand)
					}
					addFile(cand)
					continue
				}
			}
			modName := strings.TrimSuffix(strings.TrimSpace(raw), ".lean")
			if mf, _, ok := findLocalModuleInDirs(layout.SrcDirs, modName); ok {
				addFile(mf)
				continue
			}
			return nil, fmt.Errorf("target %q not found as .lean file, directory, or workspace module", raw)
		}
		return sortTargets(out), nil
	}

	gitDir := layout.ProjectRoot
	if gitDir == "" {
		gitDir = baseWD
	}
	dirtyFiles, err := discoverGitDirtyLeanFiles(ctx, gitDir)
	if err != nil {
		return nil, err
	}
	for _, f := range dirtyFiles {
		addFile(f)
	}
	return sortTargets(out), nil
}

func sortTargets(ts []discoveredTarget) []discoveredTarget {
	sort.Slice(ts, func(i, j int) bool {
		if ts[i].mod != ts[j].mod {
			return ts[i].mod < ts[j].mod
		}
		return ts[i].absFile < ts[j].absFile
	})
	return ts
}

func resolvePathFrom(baseWD, p string) (string, error) {
	if !filepath.IsAbs(p) {
		p = filepath.Join(baseWD, p)
	}
	return toolchain.CanonicalPathAllowMissingTail(p)
}

// MapFileToModule maps absFile to its Lean module name and owning source root.
func MapFileToModule(layout *ProjectLayout, absFile string) (string, string) {
	clean := filepath.Clean(absFile)
	if bestLib, m, ok := selectBestMatchingLib(clean, layout.Libs); ok {
		return m.mod, bestLib.SrcDir
	}

	bestLen := -1
	bestMod := ""
	bestSrc := ""
	for _, sd := range layout.SrcDirs {
		rel, err := filepath.Rel(sd, clean)
		if err != nil || !IsCleanSubpath(rel) {
			continue
		}
		if len(sd) > bestLen {
			bestLen = len(sd)
			bestSrc = sd
			bestMod = leanlex.SlashPathToModule(filepath.ToSlash(strings.TrimSuffix(rel, ".lean")))
		}
	}
	if bestMod != "" {
		return bestMod, bestSrc
	}
	dir := filepath.Dir(clean)
	stem := strings.TrimSuffix(filepath.Base(clean), ".lean")
	return leanlex.FormatModuleSegments([]string{stem}), dir
}

func findLocalModuleFile(layout *ProjectLayout, requester *PlannedModule, mod string) (string, string, bool) {
	dirs := layout.SrcDirs
	if requester.SrcDir != "" {
		has := false
		for _, d := range dirs {
			if d == requester.SrcDir {
				has = true
				break
			}
		}
		if !has {
			dirs = append([]string{requester.SrcDir}, dirs...)
		}
	}
	return findLocalModuleInDirs(dirs, mod)
}

func findLocalModuleInDirs(srcDirs []string, mod string) (string, string, bool) {
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) == 0 {
		return "", "", false
	}
	for _, sd := range srcDirs {
		elems := make([]string, 0, 1+len(segs))
		elems = append(elems, sd)
		elems = append(elems, segs...)
		cand := filepath.Join(elems...) + ".lean"
		if st, err := os.Stat(cand); err == nil && !st.IsDir() {
			return filepath.Clean(cand), sd, true
		}
	}
	return "", "", false
}

func checkMissingExternalPackage(layout *ProjectLayout, mod string) error {
	if len(layout.MissingPackages) == 0 {
		return nil
	}
	segs := leanlex.SplitModuleSegments(mod)
	if len(segs) == 0 {
		return nil
	}
	root := segs[0]
	switch root {
	case "Init", "Std", "Lean", "Lake":
		return nil
	}
	allDirs := make([]ReadOnlySearchDir, 0, len(layout.PackageSearchDirs)+1)
	allDirs = append(allDirs, layout.PackageSearchDirs...)
	allDirs = append(allDirs, layout.Toolchain.Sysroot.LibLeanDir())
	for _, d := range allDirs {
		dirPath := filepath.Join(string(d), root)
		if isDir(dirPath) {
			return nil
		}
		if st, err := os.Stat(dirPath + ".olean"); err == nil && !st.IsDir() {
			return nil
		}
	}
	matchedMissing := len(layout.PackageSearchDirs) == 0
	if !matchedMissing {
		normRoot := strings.ReplaceAll(strings.ReplaceAll(strings.ToLower(root), "-", ""), "_", "")
		for _, mp := range layout.MissingPackages {
			normMP := strings.ReplaceAll(strings.ReplaceAll(strings.ToLower(mp), "-", ""), "_", "")
			if normRoot == normMP {
				matchedMissing = true
				break
			}
		}
	}
	if !matchedMissing {
		return nil
	}
	return fmt.Errorf(
		"external module %q (root %q) has no built artifacts in search paths (missing packages: %s); set CheckRequest.SharedDepsDir or LEAN_FAST_DONOR, or use a linked git worktree created via `git worktree add`",
		mod, root, strings.Join(layout.MissingPackages, ", "),
	)
}

func moduleBasePath(srcDir, mod string) string {
	segs := leanlex.SplitModuleSegments(mod)
	return filepath.Join(append([]string{srcDir}, segs...)...)
}

// EnumerateWorkspaceLeanFiles returns unique `.lean` source files belonging to configured workspace targets.
func EnumerateWorkspaceLeanFiles(layout *ProjectLayout, baseWD string, _ bool) ([]string, error) {
	if len(layout.Libs) == 0 {
		root := layout.ProjectRoot
		if root == "" {
			root = baseWD
		}
		return walkLeanDir(root)
	}

	defSet := make(map[string]bool, len(layout.DefaultTargets))
	for _, dt := range layout.DefaultTargets {
		if n := lakefile.CleanTargetName(dt); n != "" {
			defSet[n] = true
		}
	}
	var selected []LibTargetSpec
	for _, lib := range layout.Libs {
		if !lib.IsExe || defSet[lakefile.CleanTargetName(lib.Name)] {
			selected = append(selected, lib)
		}
	}
	if len(selected) == 0 {
		selected = append(selected, layout.Libs...)
	}

	var out []string
	seen := make(map[string]struct{})
	addPath := func(p string) {
		clean := filepath.Clean(p)
		if _, dup := seen[clean]; dup {
			return
		}
		seen[clean] = struct{}{}
		out = append(out, clean)
	}
	addRootFile := func(base string) {
		if st, err := os.Stat(base + ".lean"); err == nil && !st.IsDir() {
			addPath(base + ".lean")
		}
	}
	addSubDir := func(base string) error {
		if !isDir(base) {
			return nil
		}
		sub, err := walkLeanDir(base)
		if err != nil {
			return err
		}
		for _, f := range sub {
			addPath(f)
		}
		return nil
	}

	for _, lib := range selected {
		for _, r := range lib.Roots {
			base := moduleBasePath(lib.SrcDir, r)
			addRootFile(base)
			if !lib.IsExe {
				if err := addSubDir(base); err != nil {
					return nil, err
				}
			}
		}
		if lib.IsExe {
			continue
		}
		for _, g := range lib.Globs {
			prefix := strings.TrimSuffix(strings.TrimSuffix(g, ".*"), ".+")
			base := moduleBasePath(lib.SrcDir, prefix)
			if !strings.HasSuffix(g, ".+") {
				addRootFile(base)
			}
			if strings.HasSuffix(g, ".*") || strings.HasSuffix(g, ".+") {
				if err := addSubDir(base); err != nil {
					return nil, err
				}
			}
		}
	}
	if len(selected) > 0 && len(out) == 0 {
		return nil, fmt.Errorf("no workspace Lean source files matched selected targets")
	}
	return out, nil
}

func shouldSkipWorkspaceDir(name string) bool {
	return name == ".git" || name == ".lake" || name == ".worktrees" || name == ".github"
}

func walkLeanWorkers() int {
	n := runtime.GOMAXPROCS(0)
	if n < 1 {
		return 1
	}
	if n > 16 {
		return 16
	}
	return n
}

func walkLeanDir(root string) ([]string, error) {
	st, err := os.Lstat(root)
	if err != nil {
		return nil, err
	}
	if !st.IsDir() {
		if filepath.Ext(st.Name()) == ".lean" && st.Name() != "lakefile.lean" {
			return []string{root}, nil
		}
		return nil, nil
	}

	var (
		mu           sync.Mutex
		cond         = sync.NewCond(&mu)
		queue        = []string{root}
		active       int
		firstErr     error
		firstErrPath string
		files        []string
	)

	workers := walkLeanWorkers()
	var wg sync.WaitGroup
	wg.Add(workers)
	for range workers {
		go func() {
			defer wg.Done()
			for {
				mu.Lock()
				for len(queue) == 0 && active > 0 && firstErr == nil {
					cond.Wait()
				}
				if firstErr != nil || (len(queue) == 0 && active == 0) {
					cond.Broadcast()
					mu.Unlock()
					return
				}
				dir := queue[len(queue)-1]
				queue = queue[:len(queue)-1]
				active++
				mu.Unlock()

				entries, readErr := os.ReadDir(dir)
				if readErr != nil {
					mu.Lock()
					if firstErr == nil || dir < firstErrPath {
						firstErr = readErr
						firstErrPath = dir
					}
					active--
					cond.Broadcast()
					mu.Unlock()
					return
				}

				var localDirs []string
				var localFiles []string
				for _, d := range entries {
					name := d.Name()
					if d.IsDir() {
						if shouldSkipWorkspaceDir(name) {
							continue
						}
						localDirs = append(localDirs, filepath.Join(dir, name))
						continue
					}
					if filepath.Ext(name) == ".lean" && name != "lakefile.lean" {
						localFiles = append(localFiles, filepath.Join(dir, name))
					}
				}

				mu.Lock()
				if firstErr == nil {
					if len(localDirs) > 0 {
						queue = append(queue, localDirs...)
					}
					if len(localFiles) > 0 {
						files = append(files, localFiles...)
					}
				}
				active--
				if len(localDirs) > 0 || (len(queue) == 0 && active == 0) {
					cond.Broadcast()
				}
				mu.Unlock()
			}
		}()
	}
	wg.Wait()

	if firstErr != nil {
		return nil, firstErr
	}
	sort.Strings(files)
	return files, nil
}

func isIgnoredGitStatusPath(slash string) bool {
	return slash == "" ||
		strings.HasSuffix(slash, "/") ||
		strings.HasPrefix(slash, ".lake/") ||
		strings.HasPrefix(slash, ".worktrees/") ||
		strings.HasPrefix(slash, ".git/")
}

func discoverGitDirtyLeanFiles(ctx context.Context, dir string) ([]string, error) {
	topOut, err := exec.CommandContext(ctx, "git", "--no-optional-locks", "-C", dir, "rev-parse", "--show-toplevel").Output()
	if err != nil {
		return nil, fmt.Errorf("no explicit targets given and %q is not a git repository", dir)
	}
	repoTop := strings.TrimSpace(string(topOut))
	realTop, err := toolchain.CanonicalPathAllowMissingTail(repoTop)
	if err != nil {
		realTop = repoTop
	}

	out, err := exec.CommandContext(ctx, "git", "--no-optional-locks", "-C", realTop, "status", "--porcelain=v1", "-z", "--untracked-files=all").Output()
	if err != nil {
		return nil, fmt.Errorf("git status failed in %s: %w", realTop, err)
	}

	var dirty []string
	seen := make(map[string]bool)
	entries := bytes.Split(out, []byte{0})
	for i := 0; i < len(entries); i++ {
		e := entries[i]
		if len(e) < 4 {
			continue
		}
		x, y := e[0], e[1]
		relPath := string(e[3:])
		isRenameOrCopy := x == 'R' || x == 'C' || y == 'R' || y == 'C'
		isDeleted := x == 'D' || y == 'D'
		if !isDeleted {
			slash := filepath.ToSlash(relPath)
			if !isIgnoredGitStatusPath(slash) && strings.HasSuffix(slash, ".lean") && filepath.Base(slash) != "lakefile.lean" {
				absP := filepath.Join(realTop, filepath.FromSlash(relPath))
				if st, sErr := os.Stat(absP); sErr == nil && !st.IsDir() && !seen[absP] {
					seen[absP] = true
					dirty = append(dirty, absP)
				}
			}
		}
		if isRenameOrCopy && i+1 < len(entries) {
			i++
		}
	}
	return dirty, nil
}
