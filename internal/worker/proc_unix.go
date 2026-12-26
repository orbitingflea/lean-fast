//go:build unix

package worker

import (
	"context"
	"errors"
	"io"
	"os/exec"
	"syscall"
	"time"
)

func runWorkerCmd(ctx context.Context, bin string, args []string, workDir string, env []string, out io.Writer) error {
	mk := func(pg bool) *exec.Cmd {
		c := exec.CommandContext(ctx, bin, args...)
		c.Dir = workDir
		c.Env = env
		c.Stdout = out
		c.Stderr = out
		c.WaitDelay = 2 * time.Second
		if pg {
			c.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
			c.Cancel = func() error {
				if c.Process == nil {
					return nil
				}
				if err := syscall.Kill(-c.Process.Pid, syscall.SIGKILL); !errors.Is(err, syscall.ESRCH) {
					return err
				}
				return nil
			}
		}
		return c
	}
	cmd := mk(true)
	if err := cmd.Start(); err != nil {
		var errno syscall.Errno
		if errors.As(err, &errno) && (errno == syscall.EPERM || errno == syscall.ENOSYS) {
			return mk(false).Run()
		}
		return err
	}
	return cmd.Wait()
}
