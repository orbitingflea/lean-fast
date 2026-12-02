package workspace

import (
	"os"
	"path/filepath"
	"strings"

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
