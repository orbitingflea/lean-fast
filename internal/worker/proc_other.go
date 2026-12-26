//go:build !unix

package worker

import (
	"context"
	"io"
	"os/exec"
	"time"
)

func runWorkerCmd(ctx context.Context, bin string, args []string, workDir string, env []string, out io.Writer) error {
	c := exec.CommandContext(ctx, bin, args...)
	c.Dir = workDir
	c.Env = env
	c.Stdout = out
	c.Stderr = out
	c.WaitDelay = 2 * time.Second
	return c.Run()
}
