//go:build !(linux || darwin || freebsd || openbsd || netbsd || dragonfly)

package tickets

import (
	"errors"
	"os"
)

const flockSupported = false

var errFlockUnsupported = errors.New("tickets: file locking is unsupported on this OS")

func openNoFollow(string, openMode) (*os.File, error) { return nil, errFlockUnsupported }
func flockOp(*os.File, bool, bool) (bool, error)      { return false, errFlockUnsupported }
