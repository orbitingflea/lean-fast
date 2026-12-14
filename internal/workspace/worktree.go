package workspace

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

// DetectGitWorktreePrimaryRepo locates the primary checkout directory for a linked git worktree via
// its `.git` gitdir file and `commondir` pointer without invoking git.
func DetectGitWorktreePrimaryRepo(dir string) string {
	cur := dir
	for {
		dotGit := filepath.Join(cur, ".git")
		st, err := os.Lstat(dotGit)
		if err == nil && st.Mode().IsRegular() {
			raw, rErr := os.ReadFile(dotGit)
			if rErr != nil {
				return ""
			}
			line := fsutil.FirstNonEmptyLine(raw)
			if !strings.HasPrefix(line, "gitdir:") {
				return ""
			}
			gitDir := strings.TrimSpace(strings.TrimPrefix(line, "gitdir:"))
			if !filepath.IsAbs(gitDir) {
				gitDir = filepath.Join(cur, gitDir)
			}
			commBytes, cErr := os.ReadFile(filepath.Join(gitDir, "commondir"))
			if cErr != nil {
				return ""
			}
			commonRel := strings.TrimSpace(string(commBytes))
			commonGit := commonRel
			if !filepath.IsAbs(commonGit) {
				commonGit = filepath.Join(gitDir, commonRel)
			}
			realCommonGit, eErr := filepath.EvalSymlinks(commonGit)
			if eErr != nil {
				realCommonGit = filepath.Clean(commonGit)
			}
			if filepath.Base(realCommonGit) == ".git" {
				return filepath.Dir(realCommonGit)
			}
			return ""
		}
		if err == nil && st.IsDir() {
			return ""
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return ""
		}
		cur = parent
	}
}

func isValidGitHexRev(s string) bool {
	if len(s) != 40 && len(s) != 64 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) {
			return false
		}
	}
	return true
}

// readGitHeadRev resolves the checked-out commit hash (lowercase hex) for a git checkout or
// linked git worktree at dir. Uses direct `.git` file parsing on the fast path, falling back
// to `git rev-parse` for alternative ref backends such as Git 2.45+ reftable storage.
func readGitHeadRev(dir string) string {
	if strings.TrimSpace(dir) == "" {
		return ""
	}
	dotGit := filepath.Join(dir, ".git")
	st, err := os.Lstat(dotGit)
	if err != nil {
		return ""
	}
	if rev := readGitHeadRevFiles(dir, dotGit, st); rev != "" {
		return rev
	}
	return readGitHeadRevCLI(dir)
}

func readGitHeadRevFiles(dir, dotGit string, st os.FileInfo) string {
	var gitDir, commonDir string
	if st.IsDir() {
		gitDir = dotGit
		commonDir = dotGit
	} else if st.Mode().IsRegular() {
		raw, rErr := os.ReadFile(dotGit)
		if rErr != nil {
			return ""
		}
		line := fsutil.FirstNonEmptyLine(raw)
		if !strings.HasPrefix(line, "gitdir:") {
			return ""
		}
		gitDir = strings.TrimSpace(strings.TrimPrefix(line, "gitdir:"))
		if gitDir == "" {
			return ""
		}
		if !filepath.IsAbs(gitDir) {
			gitDir = filepath.Join(dir, gitDir)
		}
		gitDir = filepath.Clean(gitDir)
		commonDir = gitDir
		if commBytes, cErr := os.ReadFile(filepath.Join(gitDir, "commondir")); cErr == nil {
			if commonRel := strings.TrimSpace(string(commBytes)); commonRel != "" {
				if filepath.IsAbs(commonRel) {
					commonDir = filepath.Clean(commonRel)
				} else {
					commonDir = filepath.Clean(filepath.Join(gitDir, commonRel))
				}
			}
		}
	} else {
		return ""
	}

	headBytes, err := os.ReadFile(filepath.Join(gitDir, "HEAD"))
	if err != nil {
		return ""
	}
	cur := strings.TrimSpace(string(headBytes))
	for depth := 0; depth < 4; depth++ {
		if isValidGitHexRev(cur) {
			return strings.ToLower(cur)
		}
		if !strings.HasPrefix(cur, "ref:") {
			return ""
		}
		refName := strings.TrimSpace(strings.TrimPrefix(cur, "ref:"))
		if refName == "" || !IsCleanSubpath(filepath.FromSlash(refName)) {
			return ""
		}
		resolved := ""
		for _, base := range []string{gitDir, commonDir} {
			if refBytes, rErr := os.ReadFile(filepath.Join(base, filepath.FromSlash(refName))); rErr == nil {
				resolved = strings.TrimSpace(string(refBytes))
				if resolved != "" {
					break
				}
			}
		}
		if resolved == "" {
			if packed, pErr := os.ReadFile(filepath.Join(commonDir, "packed-refs")); pErr == nil {
				for _, line := range strings.Split(string(packed), "\n") {
					line = strings.TrimSpace(line)
					if line == "" || strings.HasPrefix(line, "#") || strings.HasPrefix(line, "^") {
						continue
					}
					fields := strings.Fields(line)
					if len(fields) == 2 && fields[1] == refName {
						resolved = fields[0]
						break
					}
				}
			}
		}
		if resolved == "" {
			return ""
		}
		cur = resolved
	}
	if isValidGitHexRev(cur) {
		return strings.ToLower(cur)
	}
	return ""
}

func readGitHeadRevCLI(dir string) string {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, "git", "-C", dir, "rev-parse", "--verify", "--quiet", "HEAD")
	var cleanEnv []string
	for _, kv := range os.Environ() {
		k, _, _ := strings.Cut(kv, "=")
		switch k {
		case "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
			"GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE":
			continue
		}
		cleanEnv = append(cleanEnv, kv)
	}
	cleanEnv = append(cleanEnv, "GIT_TERMINAL_PROMPT=0")
	cmd.Env = cleanEnv
	out, err := cmd.Output()
	if err != nil {
		return ""
	}
	rev := strings.TrimSpace(string(out))
	if !isValidGitHexRev(rev) {
		return ""
	}
	return strings.ToLower(rev)
}
