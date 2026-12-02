//go:build !unix

package deps

import (
	"context"
	"os/exec"
	"time"
)

func runCmd(ctx context.Context, bin string, args []string, workDir string, env []string, stdout, stderr *tailBuf) error {
	c := exec.CommandContext(ctx, bin, args...)
	c.Dir, c.Env, c.Stdout, c.Stderr, c.WaitDelay = workDir, env, stdout, stderr, 2*time.Second
	return c.Run()
}
