//go:build darwin

package fsutil

import (
	"io/fs"
	"syscall"
)

// StrictStampFromStat extracts a StrictFileStamp from info when the host OS
// exposes inode and nanosecond ctime metadata (Linux/Darwin) for a regular file.
func StrictStampFromStat(info fs.FileInfo) (StrictFileStamp, bool) {
	if info == nil || !info.Mode().IsRegular() {
		return StrictFileStamp{}, false
	}
	st, ok := info.Sys().(*syscall.Stat_t)
	if !ok || st == nil {
		return StrictFileStamp{}, false
	}
	return StrictFileStamp{
		dev:       uint64(st.Dev),
		ino:       uint64(st.Ino),
		size:      int64(st.Size),
		mtimeSec:  int64(st.Mtimespec.Sec),
		mtimeNsec: int64(st.Mtimespec.Nsec),
		ctimeSec:  int64(st.Ctimespec.Sec),
		ctimeNsec: int64(st.Ctimespec.Nsec),
	}, true
}
