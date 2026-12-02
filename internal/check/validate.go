package check

import (
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

type validatedInputs struct {
	absProj         string
	canonProj       string
	cacheDir        string
	canonSharedDeps string
	exportOleanDir  string
	targets         []string
	stdinTarget     string
	isStdin         bool
}

func validateInputs(cfg abstract.Config, req abstract.CheckRequest) (validatedInputs, *abstract.Failure) {
	var out validatedInputs

	if cfg.MaxQueueWait < 0 {
		return out, makeFailure(abstract.ErrInvalidInput, false, "config max_queue_wait must not be negative (got %s)", cfg.MaxQueueWait)
	}
	if req.ModuleTimeout < 0 {
		return out, makeFailure(abstract.ErrInvalidInput, false, "request module_timeout must not be negative (got %s)", req.ModuleTimeout)
	}
	if req.MaxRamPerFileMiB < 0 {
		return out, makeFailure(abstract.ErrInvalidInput, false, "request max_ram_per_file_mib must not be negative (got %d)", req.MaxRamPerFileMiB)
	}
	if int64(req.MaxRamPerFileMiB) > maxAllowedMiB {
		return out, makeFailure(abstract.ErrInvalidInput, false, "request max_ram_per_file_mib %d overflows byte limit", req.MaxRamPerFileMiB)
	}

	rawProj := strings.TrimSpace(string(cfg.ProjectDir))
	if rawProj == "" {
		return out, makeFailure(abstract.ErrInvalidInput, false, "config project_dir is required")
	}
	if fsutil.ContainsNUL(string(cfg.ProjectDir)) || fsutil.ContainsNUL(string(cfg.CacheDir)) || fsutil.ContainsNUL(string(cfg.DepCacheDir)) {
		return out, makeFailure(abstract.ErrInvalidInput, false, "config path contains NUL byte")
	}
	if fsutil.ContainsNUL(string(req.SharedDepsDir)) || fsutil.ContainsNUL(string(req.StdinFile)) || fsutil.ContainsNUL(string(req.ExportOleanDir)) {
		return out, makeFailure(abstract.ErrInvalidInput, false, "request path contains NUL byte")
	}
	for i, k := range req.ForwardEnvKeys {
		if fsutil.ContainsNUL(k) || strings.TrimSpace(k) == "" || strings.ContainsRune(k, '=') {
			return out, makeFailure(abstract.ErrInvalidInput, false, "invalid forward_env_keys[%d] %q", i, k)
		}
	}

	absProj, err := filepath.Abs(rawProj)
	if err != nil {
		return out, makeFailure(abstract.ErrInvalidInput, false, "resolve project_dir %q: %v", cfg.ProjectDir, err)
	}
	absProj = filepath.Clean(absProj)
	projInfo, err := os.Stat(absProj)
	if err != nil {
		return out, makeFailure(abstract.ErrInvalidInput, false, "project_dir %q: %v", cfg.ProjectDir, err)
	}
	if !projInfo.IsDir() {
		return out, makeFailure(abstract.ErrInvalidInput, false, "project_dir %q is not a directory", cfg.ProjectDir)
	}
	canonProj, err := filepath.EvalSymlinks(absProj)
	if err != nil {
		return out, makeFailure(abstract.ErrInvalidInput, false, "canonicalize project_dir %q: %v", cfg.ProjectDir, err)
	}
	out.absProj = absProj
	out.canonProj = filepath.Clean(canonProj)

	resolvedCache, err := fsutil.ResolveCacheDir(string(cfg.CacheDir))
	if err != nil {
		return out, makeFailure(abstract.ErrInvalidInput, false, "resolve cache_dir: %v", err)
	}
	if f := checkCacheDirPath(resolvedCache); f != nil {
		return out, f
	}
	canonCache, err := toolchain.CanonicalPathAllowMissingTail(resolvedCache)
	if err != nil {
		return out, makeFailure(abstract.ErrInvalidInput, false, "canonicalize cache_dir %q: %v", resolvedCache, err)
	}
	out.cacheDir = canonCache

	rawShared := strings.TrimSpace(string(req.SharedDepsDir))
	if rawShared != "" {
		sharedCanon, f := validateSharedDepsDir(rawShared)
		if f != nil {
			return out, f
		}
		out.canonSharedDeps = sharedCanon
	}

	rawExport := string(req.ExportOleanDir)
	if rawExport != "" {
		trimmedExport := strings.TrimSpace(rawExport)
		if trimmedExport == "" {
			return out, makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir must not be whitespace-only")
		}
		if strings.TrimSpace(string(req.StdinFile)) != "" {
			return out, makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir cannot be combined with stdin_file")
		}
		exportCanon, f := validateExportOleanDir(trimmedExport, out.canonProj, out.cacheDir, out.canonSharedDeps)
		if f != nil {
			return out, f
		}
		out.exportOleanDir = exportCanon
	}

	rawStdin := strings.TrimSpace(string(req.StdinFile))
	if rawStdin == "" && len(req.StdinContent) > 0 {
		return out, makeFailure(abstract.ErrInvalidInput, false, "stdin_content requires a non-empty stdin_file")
	}

	if rawStdin != "" {
		if req.CheckAll {
			return out, makeFailure(abstract.ErrInvalidInput, false, "stdin_file cannot be combined with check_all")
		}
		stdinCanon, f := resolvePathInsideProject(out.absProj, out.canonProj, rawStdin, true, false)
		if f != nil {
			return out, f
		}
		if filepath.Ext(stdinCanon) != ".lean" {
			return out, makeFailure(abstract.ErrInvalidInput, false, "stdin_file %q must have .lean extension", req.StdinFile)
		}
		if len(req.Targets) > 1 {
			return out, makeFailure(abstract.ErrInvalidInput, false, "stdin_file allows at most one matching target")
		}
		if len(req.Targets) == 1 {
			rawT := strings.TrimSpace(string(req.Targets[0]))
			if fsutil.ContainsNUL(string(req.Targets[0])) {
				return out, makeFailure(abstract.ErrInvalidInput, false, "target path contains NUL byte")
			}
			tCanon, f := resolvePathInsideProject(out.absProj, out.canonProj, rawT, true, false)
			if f != nil {
				return out, f
			}
			if tCanon != stdinCanon {
				return out, makeFailure(abstract.ErrInvalidInput, false, "stdin_file %q does not match target %q", req.StdinFile, req.Targets[0])
			}
		}
		out.isStdin = true
		out.stdinTarget = stdinCanon
		return out, nil
	}

	if !req.CheckAll && len(req.Targets) == 0 {
		return out, makeFailure(abstract.ErrInvalidInput, false, "at least one target is required when check_all is false and stdin_file is empty")
	}

	if len(req.Targets) > 0 {
		out.targets = make([]string, 0, len(req.Targets))
		for i, rawFP := range req.Targets {
			if fsutil.ContainsNUL(string(rawFP)) {
				return out, makeFailure(abstract.ErrInvalidInput, false, "targets[%d] contains NUL byte", i)
			}
			raw := strings.TrimSpace(string(rawFP))
			if raw == "" {
				return out, makeFailure(abstract.ErrInvalidInput, false, "targets[%d] must not be empty", i)
			}
			canonT, f := resolvePathInsideProject(out.absProj, out.canonProj, raw, false, true)
			if f != nil {
				return out, f
			}
			fi, sErr := os.Stat(canonT)
			if sErr != nil {
				return out, makeFailure(abstract.ErrInvalidInput, false, "target %q: %v", rawFP, sErr)
			}
			if fi.IsDir() {
				if f := validateDirNoEscapingSymlinks(out.canonProj, canonT); f != nil {
					return out, f
				}
			} else if filepath.Ext(canonT) != ".lean" {
				return out, makeFailure(abstract.ErrInvalidInput, false, "target %q is not a .lean file or directory", rawFP)
			}
			out.targets = append(out.targets, canonT)
		}
	}

	return out, nil
}

func checkCacheDirPath(resolved string) *abstract.Failure {
	clean := filepath.Clean(resolved)
	fi, err := os.Stat(clean)
	if err == nil {
		if !fi.IsDir() {
			return makeFailure(abstract.ErrInvalidInput, false, "cache_dir %q is not a directory", resolved)
		}
		return nil
	}
	if lfi, lerr := os.Lstat(clean); lerr == nil && lfi.Mode()&os.ModeSymlink != 0 {
		return makeFailure(abstract.ErrInvalidInput, false, "cache_dir %q is a broken symlink", resolved)
	}
	if errors.Is(err, os.ErrNotExist) {
		return nil
	}
	return makeFailure(abstract.ErrInvalidInput, false, "cache_dir %q: %v", resolved, err)
}

func validateSharedDepsDir(raw string) (string, *abstract.Failure) {
	abs, err := filepath.Abs(raw)
	if err != nil {
		return "", makeFailure(abstract.ErrInvalidInput, false, "resolve shared_deps_dir %q: %v", raw, err)
	}
	clean := filepath.Clean(abs)
	lfi, err := os.Lstat(clean)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return "", makeFailure(abstract.ErrMissingDep, false, "shared_deps_dir %q does not exist", raw)
		}
		return "", makeFailure(abstract.ErrInvalidInput, false, "stat shared_deps_dir %q: %v", raw, err)
	}
	if lfi.Mode()&os.ModeSymlink != 0 {
		return "", makeFailure(abstract.ErrInvalidInput, false, "shared_deps_dir %q must not be a symlink", raw)
	}
	if !lfi.IsDir() {
		return "", makeFailure(abstract.ErrInvalidInput, false, "shared_deps_dir %q is not a directory", raw)
	}
	canon, err := filepath.EvalSymlinks(clean)
	if err != nil {
		return "", makeFailure(abstract.ErrInvalidInput, false, "canonicalize shared_deps_dir %q: %v", raw, err)
	}
	return filepath.Clean(canon), nil
}

func pathContains(parent, child string) bool {
	cp := filepath.Clean(parent)
	cc := filepath.Clean(child)
	if cp == cc {
		return true
	}
	rel, err := filepath.Rel(cp, cc)
	return err == nil && workspace.IsCleanSubpath(rel)
}

func pathsOverlap(a, b string) bool {
	return pathContains(a, b) || pathContains(b, a)
}

func canonPathBestEffort(p string) string {
	trimmed := strings.TrimSpace(p)
	if trimmed == "" {
		return ""
	}
	c, err := toolchain.CanonicalPathAllowMissingTail(trimmed)
	if err != nil {
		return filepath.Clean(trimmed)
	}
	return filepath.Clean(c)
}

// resolvePathAndSymlinkTargets returns the lexical path, its canonicalized form,
// and any symlink hop targets (including dangling symlink targets) so overlap
// checks catch writes targeting external directories behind symlinked `.lake`
// or `.git` entries.
func resolvePathAndSymlinkTargets(p string) []string {
	trimmed := strings.TrimSpace(p)
	if trimmed == "" {
		return nil
	}
	clean := filepath.Clean(trimmed)
	seen := make(map[string]bool, 4)
	out := make([]string, 0, 4)
	add := func(cand string) {
		if cand == "" {
			return
		}
		c := filepath.Clean(cand)
		if !seen[c] {
			seen[c] = true
			out = append(out, c)
		}
	}
	add(clean)
	add(canonPathBestEffort(clean))

	cur := clean
	for hops := 0; hops < 16; hops++ {
		lfi, err := os.Lstat(cur)
		if err != nil || lfi.Mode()&os.ModeSymlink == 0 {
			break
		}
		target, rErr := os.Readlink(cur)
		if rErr != nil || strings.TrimSpace(target) == "" {
			break
		}
		if !filepath.IsAbs(target) {
			target = filepath.Join(filepath.Dir(cur), target)
		}
		target = filepath.Clean(target)
		if seen[target] {
			break
		}
		add(target)
		add(canonPathBestEffort(target))
		cur = target
	}
	return out
}

func pathsOverlapWithTargets(exportDir, protected string) bool {
	for _, cand := range resolvePathAndSymlinkTargets(protected) {
		if pathsOverlap(exportDir, cand) {
			return true
		}
	}
	return false
}

func validateNoLakeOverlap(exportDir, dir, label string) *abstract.Failure {
	if strings.TrimSpace(dir) == "" {
		return nil
	}
	lakePaths := []string{
		filepath.Join(dir, ".lake"),
		filepath.Join(dir, ".lake", "build"),
		filepath.Join(dir, ".lake", "build", "lib"),
		filepath.Join(dir, ".lake", "build", "lib", "lean"),
		filepath.Join(dir, ".lake", "packages"),
	}
	for _, lp := range lakePaths {
		if pathsOverlapWithTargets(exportDir, lp) {
			return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap %s .lake directory", exportDir, label)
		}
	}
	return nil
}

func validateNoGitOverlap(exportDir, startDir string) *abstract.Failure {
	if strings.TrimSpace(startDir) == "" {
		return nil
	}
	cleanStart := filepath.Clean(startDir)
	if pathsOverlapWithTargets(exportDir, filepath.Join(cleanStart, ".git")) {
		return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap .git directory", exportDir)
	}

	cur := cleanStart
	for {
		dotGit := filepath.Join(cur, ".git")
		if _, err := os.Lstat(dotGit); err == nil {
			if pathsOverlapWithTargets(exportDir, dotGit) {
				return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap .git directory %q", exportDir, dotGit)
			}
			if fi, sErr := os.Stat(dotGit); sErr == nil && fi.Mode().IsRegular() {
				if raw, rErr := os.ReadFile(dotGit); rErr == nil {
					line := fsutil.FirstNonEmptyLine(raw)
					if strings.HasPrefix(line, "gitdir:") {
						gitDir := strings.TrimSpace(strings.TrimPrefix(line, "gitdir:"))
						if gitDir != "" {
							if !filepath.IsAbs(gitDir) {
								gitDir = filepath.Join(cur, gitDir)
							}
							gitDir = filepath.Clean(gitDir)
							if pathsOverlapWithTargets(exportDir, gitDir) {
								return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap git metadata directory %q", exportDir, gitDir)
							}
							canonGitDir := canonPathBestEffort(gitDir)
							if commBytes, cErr := os.ReadFile(filepath.Join(canonGitDir, "commondir")); cErr == nil {
								commonRel := fsutil.FirstNonEmptyLine(commBytes)
								if commonRel != "" {
									commonGit := commonRel
									if !filepath.IsAbs(commonGit) {
										commonGit = filepath.Join(canonGitDir, commonRel)
									}
									commonGit = filepath.Clean(commonGit)
									if pathsOverlapWithTargets(exportDir, commonGit) {
										return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap git common directory %q", exportDir, commonGit)
									}
								}
							}
						}
					}
				}
			}
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			break
		}
		cur = parent
	}
	return nil
}

func validateExportOleanDir(raw, canonProj, canonCache, canonSharedDeps string) (string, *abstract.Failure) {
	abs, err := filepath.Abs(raw)
	if err != nil {
		return "", makeFailure(abstract.ErrInvalidInput, false, "resolve export_olean_dir %q: %v", raw, err)
	}
	clean := filepath.Clean(abs)
	if lfi, lErr := os.Lstat(clean); lErr == nil {
		if lfi.Mode()&os.ModeSymlink != 0 {
			return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not be a symlink", raw)
		}
		if !lfi.IsDir() {
			return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q is not a directory", raw)
		}
	} else if !errors.Is(lErr, os.ErrNotExist) {
		return "", makeFailure(abstract.ErrInvalidInput, false, "stat export_olean_dir %q: %v", raw, lErr)
	} else {
		// Ensure the deepest existing ancestor is a real directory (or a valid
		// symlink resolving to a directory) so paths beneath a regular file or
		// dangling symlink fail fast as ErrInvalidInput instead of bypassing
		// canonicalization and overlap checks.
		probe := filepath.Dir(clean)
		for {
			lfi, sErr := os.Lstat(probe)
			if sErr == nil {
				if lfi.Mode()&os.ModeSymlink != 0 {
					resolved, rErr := filepath.EvalSymlinks(probe)
					if rErr != nil {
						return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q traverses broken or dangling symlink %q: %v", raw, probe, rErr)
					}
					rfi, rStatErr := os.Stat(resolved)
					if rStatErr != nil || !rfi.IsDir() {
						return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q has non-directory symlink ancestor %q", raw, probe)
					}
					break
				}
				if !lfi.IsDir() {
					return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q has non-directory ancestor %q", raw, probe)
				}
				break
			}
			if !errors.Is(sErr, os.ErrNotExist) {
				return "", makeFailure(abstract.ErrInvalidInput, false, "stat ancestor of export_olean_dir %q: %v", raw, sErr)
			}
			next := filepath.Dir(probe)
			if next == probe {
				break
			}
			probe = next
		}
	}

	canon, err := toolchain.CanonicalPathAllowMissingTail(clean)
	if err != nil {
		return "", makeFailure(abstract.ErrInvalidInput, false, "canonicalize export_olean_dir %q: %v", raw, err)
	}
	canon = filepath.Clean(canon)

	if pathContains(canon, canonProj) {
		return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not equal or contain project_dir", raw)
	}
	if f := validateNoLakeOverlap(canon, canonProj, "project"); f != nil {
		return "", f
	}
	if f := validateNoGitOverlap(canon, canonProj); f != nil {
		return "", f
	}
	if pathsOverlapWithTargets(canon, canonCache) {
		return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap cache_dir", raw)
	}
	if canonSharedDeps != "" {
		if pathsOverlapWithTargets(canon, canonSharedDeps) {
			return "", makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap shared_deps_dir", raw)
		}
		if f := validateNoLakeOverlap(canon, canonSharedDeps, "shared_deps_dir"); f != nil {
			return "", f
		}
		if f := validateNoGitOverlap(canon, canonSharedDeps); f != nil {
			return "", f
		}
	}
	return canon, nil
}

func validateExportOleanDirWithLayout(exportDir, canonProj string, layout *workspace.ProjectLayout) *abstract.Failure {
	if exportDir == "" || layout == nil {
		return nil
	}

	canonRoot := canonProj
	if layout.ProjectRoot != "" {
		if cr := canonPathBestEffort(layout.ProjectRoot); cr != "" {
			canonRoot = cr
		}
	}
	if canonRoot != "" {
		if pathContains(exportDir, canonRoot) {
			return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not equal or contain project root %q", exportDir, canonRoot)
		}
		if f := validateNoLakeOverlap(exportDir, canonRoot, "project"); f != nil {
			return f
		}
		if f := validateNoGitOverlap(exportDir, canonRoot); f != nil {
			return f
		}
		if primary := canonPathBestEffort(workspace.DetectGitWorktreePrimaryRepo(canonRoot)); primary != "" && primary != canonRoot {
			if pathsOverlapWithTargets(exportDir, primary) {
				return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap git worktree primary checkout %q", exportDir, primary)
			}
			if f := validateNoLakeOverlap(exportDir, primary, "git worktree primary checkout"); f != nil {
				return f
			}
			if f := validateNoGitOverlap(exportDir, primary); f != nil {
				return f
			}
		}
	}

	if layout.DonorRoot != "" {
		cd := canonPathBestEffort(layout.DonorRoot)
		if cd != "" && cd != canonRoot {
			if pathsOverlapWithTargets(exportDir, cd) {
				return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap donor checkout %q", exportDir, cd)
			}
			if f := validateNoLakeOverlap(exportDir, cd, "donor checkout"); f != nil {
				return f
			}
			if f := validateNoGitOverlap(exportDir, cd); f != nil {
				return f
			}
		}
	}
	if layout.DonorLocalBuildDir != "" {
		if pathsOverlapWithTargets(exportDir, string(layout.DonorLocalBuildDir)) {
			return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap donor build directory %q", exportDir, layout.DonorLocalBuildDir)
		}
	}
	if layout.Toolchain.Sysroot != "" {
		if pathsOverlapWithTargets(exportDir, string(layout.Toolchain.Sysroot)) {
			return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap Lean toolchain sysroot", exportDir)
		}
	}
	for _, sd := range layout.PackageSearchDirs {
		if pathsOverlapWithTargets(exportDir, string(sd)) {
			return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap dependency search path %q", exportDir, sd)
		}
	}
	for _, srcDir := range layout.SrcDirs {
		cs := canonPathBestEffort(srcDir)
		if cs != "" && cs != canonRoot && pathsOverlapWithTargets(exportDir, srcDir) {
			return makeFailure(abstract.ErrInvalidInput, false, "export_olean_dir %q must not overlap project source directory %q", exportDir, cs)
		}
	}
	return nil
}

// resolvePathInsideProject maps raw (relative or absolute) onto canonProj,
// rejecting lexical path traversal (`..` escaping ProjectDir) and any symlink
// component under canonProj that resolves outside canonProj or is dangling.
// Symlinked ancestor prefixes above ProjectDir (e.g. a symlinked TMPDIR) are
// preserved safely through absProj / rebaseOntoCanonRoot matching.
func resolvePathInsideProject(absProj, canonProj, raw string, allowMissingLeaf, allowDir bool) (string, *abstract.Failure) {
	var rel string
	if !filepath.IsAbs(raw) {
		cleaned := filepath.Clean(raw)
		if !workspace.IsCleanSubpath(cleaned) {
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q escapes project directory", raw)
		}
		if cleaned == "." && !allowDir {
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q must name a file inside project directory", raw)
		}
		rel = cleaned
	} else {
		cleaned := filepath.Clean(raw)
		matched, ok := relativeUnderProject(absProj, canonProj, cleaned)
		if !ok {
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q is outside project directory %q", raw, absProj)
		}
		if matched == "." && !allowDir {
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q must name a file inside project directory", raw)
		}
		rel = matched
	}

	if rel == "." {
		return canonProj, nil
	}

	parts := strings.Split(filepath.ToSlash(rel), "/")
	cur := canonProj
	for i, seg := range parts {
		if seg == "" || seg == "." {
			continue
		}
		if seg == ".." {
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q escapes project directory", raw)
		}
		isLeaf := i == len(parts)-1
		cur = filepath.Join(cur, seg)
		lfi, err := os.Lstat(cur)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) && allowMissingLeaf {
				continue
			}
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q: %v", raw, err)
		}
		if lfi.Mode()&os.ModeSymlink != 0 {
			resolved, rErr := filepath.EvalSymlinks(cur)
			if rErr != nil {
				return "", makeFailure(abstract.ErrInvalidInput, false, "path %q traverses broken symlink %q", raw, cur)
			}
			resolved = filepath.Clean(resolved)
			if !pathWithinRoot(canonProj, resolved) {
				return "", makeFailure(abstract.ErrInvalidInput, false, "path %q escapes project directory via symlink", raw)
			}
			if isLeaf && !allowDir {
				if st, sErr := os.Stat(resolved); sErr == nil && st.IsDir() {
					return "", makeFailure(abstract.ErrInvalidInput, false, "path %q refers to a directory", raw)
				}
			}
			cur = resolved
			continue
		}
		if !isLeaf && !lfi.IsDir() {
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q has non-directory component %q", raw, cur)
		}
		if isLeaf && lfi.IsDir() && !allowDir {
			return "", makeFailure(abstract.ErrInvalidInput, false, "path %q refers to a directory", raw)
		}
	}
	return filepath.Clean(cur), nil
}

func relativeUnderProject(absProj, canonProj, cleanAbs string) (string, bool) {
	for _, root := range []string{canonProj, absProj} {
		if root == "" {
			continue
		}
		if r, err := filepath.Rel(root, cleanAbs); err == nil && workspace.IsCleanSubpath(r) {
			return r, true
		}
	}
	// Handle callers supplying an alternate symlinked ancestor prefix pointing to canonProj.
	cur := cleanAbs
	var tail []string
	for {
		if realCur, err := filepath.EvalSymlinks(cur); err == nil && filepath.Clean(realCur) == canonProj {
			if len(tail) == 0 {
				return ".", true
			}
			parts := make([]string, 0, len(tail))
			for i := len(tail) - 1; i >= 0; i-- {
				parts = append(parts, tail[i])
			}
			return filepath.Join(parts...), true
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", false
		}
		tail = append(tail, filepath.Base(cur))
		cur = parent
	}
}

func pathWithinRoot(canonRoot, target string) bool {
	rel, err := filepath.Rel(canonRoot, filepath.Clean(target))
	if err != nil {
		return false
	}
	return workspace.IsCleanSubpath(rel)
}

func validateDirNoEscapingSymlinks(canonProj, dir string) *abstract.Failure {
	var fail *abstract.Failure
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, wErr error) error {
		if wErr != nil {
			fail = makeFailure(abstract.ErrInvalidInput, false, "walk target dir %q: %v", path, wErr)
			return filepath.SkipAll
		}
		if d.IsDir() {
			name := d.Name()
			if path != dir && (name == ".git" || name == ".lake" || name == ".worktrees" || name == ".github") {
				return filepath.SkipDir
			}
			return nil
		}
		if d.Type()&os.ModeSymlink != 0 && filepath.Ext(d.Name()) == ".lean" {
			resolved, rErr := filepath.EvalSymlinks(path)
			if rErr != nil {
				fail = makeFailure(abstract.ErrInvalidInput, false, "target symlink %q is broken", path)
				return filepath.SkipAll
			}
			if !pathWithinRoot(canonProj, resolved) {
				fail = makeFailure(abstract.ErrInvalidInput, false, "target symlink %q escapes project directory", path)
				return filepath.SkipAll
			}
		}
		return nil
	})
	if fail != nil {
		return fail
	}
	if err != nil {
		return makeFailure(abstract.ErrInvalidInput, false, "walk target dir %q: %v", dir, err)
	}
	return nil
}

// validatePlannedLocalFiles guards against transitive `import` chains discovering
// a symlinked .lean file inside ProjectDir whose target escapes outside ProjectDir.
func validatePlannedLocalFiles(canonProj string, plan *workspace.CheckPlan) *abstract.Failure {
	if plan == nil || canonProj == "" {
		return nil
	}
	root := canonProj
	if plan.Layout != nil && plan.Layout.ProjectRoot != "" {
		if r, err := filepath.EvalSymlinks(plan.Layout.ProjectRoot); err == nil {
			root = filepath.Clean(r)
		}
	}
	for _, lvl := range plan.Levels {
		for _, pm := range lvl {
			if pm.IsVolatile || pm.AbsFile == "" {
				continue
			}
			resolved, err := filepath.EvalSymlinks(pm.AbsFile)
			if err != nil {
				return makeFailure(abstract.ErrInvalidInput, false, "module %s path %q: %v", pm.Module, pm.AbsFile, err)
			}
			if !pathWithinRoot(root, resolved) {
				return makeFailure(abstract.ErrInvalidInput, false, "module %s path %q escapes project directory via symlink", pm.Module, pm.AbsFile)
			}
		}
	}
	return nil
}

// buildClientEnv captures the scrubbed toolchain environment from baseEnv,
// retaining only safe defaults plus explicit caller opt-ins in forwardKeys,
// and forces LAKE_CACHE_DIR="" so spawned lean/lake/worker processes never
// touch any shared lake cache directory.
func buildClientEnv(baseEnv []string, forwardKeys []string) map[string]string {
	cleaned := toolchain.SanitizeClientEnv(baseEnv, nil, forwardKeys)
	cleaned["LAKE_CACHE_DIR"] = ""
	return cleaned
}

// buildWorkerEnv formats the child process environment with unsafe toolchain
// overrides stripped and LAKE_CACHE_DIR explicitly set to empty.
func buildWorkerEnv(baseEnv []string, clientEnv map[string]string) []string {
	stripped := toolchain.StripUnsafeToolchainEnv(baseEnv, clientEnv)
	kv := make(map[string]string, len(stripped)+1)
	for _, entry := range stripped {
		k, v, ok := strings.Cut(entry, "=")
		if !ok || k == "" {
			continue
		}
		kv[k] = v
	}
	kv["LAKE_CACHE_DIR"] = ""
	keys := make([]string, 0, len(kv))
	for k := range kv {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([]string, 0, len(keys))
	for _, k := range keys {
		out = append(out, k+"="+kv[k])
	}
	return out
}
