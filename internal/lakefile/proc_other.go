//go:build !linux

package lakefile

import "os/exec"

func setEvalProcAttrs(_ *exec.Cmd) {}
