//go:build linux

package lakefile

import (
	"os/exec"
	"syscall"
)

func setEvalProcAttrs(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
}
