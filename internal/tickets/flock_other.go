//go:build !(linux || darwin || freebsd || openbsd || netbsd || dragonfly)

package tickets

import (
	"errors"
	"fmt"
	"io"
	"os"
)

const flockSupported = false

var errFlockUnsupported = errors.New("tickets: file locking is unsupported on this OS")

type gateLock struct{}

func (*gateLock) Close() error { return nil }

func openNoFollow(string, openMode) (*os.File, error) { return nil, errFlockUnsupported }
func flockOp(*os.File, bool, bool) (bool, error)      { return false, errFlockUnsupported }
func lockGate(string, openMode) (*gateLock, error)    { return nil, errFlockUnsupported }

func renameTicket(oldpath, newpath string) error { return os.Rename(oldpath, newpath) }

func probeTicketFile(string, bool, bool, []byte) (bool, []byte, error) {
	return false, nil, errFlockUnsupported
}

func readHostFileNoPoll(path string, maxBytes int) ([]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, fmt.Errorf("tickets: open %s: %w", HostLimitsFile, err)
	}
	defer f.Close()
	if fi, serr := f.Stat(); serr != nil {
		return nil, fmt.Errorf("tickets: stat %s: %w", HostLimitsFile, serr)
	} else if !fi.Mode().IsRegular() {
		return nil, invalidf("%s must be a regular file", HostLimitsFile)
	}
	data, err := io.ReadAll(io.LimitReader(f, int64(maxBytes)+1))
	if err != nil {
		return nil, fmt.Errorf("tickets: read %s: %w", HostLimitsFile, err)
	}
	return data, nil
}
