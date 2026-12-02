//go:build darwin

package fsutil

import (
	"io/fs"
	"syscall"
)

func strictKeyFromStat(info fs.FileInfo) (strictContentKey, bool) {
	if info == nil || !info.Mode().IsRegular() {
		return strictContentKey{}, false
	}
	st, ok := info.Sys().(*syscall.Stat_t)
	if !ok || st == nil {
		return strictContentKey{}, false
	}
	return strictContentKey{
		dev:       uint64(st.Dev),
		ino:       uint64(st.Ino),
		size:      int64(st.Size),
		mtimeSec:  int64(st.Mtimespec.Sec),
		mtimeNsec: int64(st.Mtimespec.Nsec),
		ctimeSec:  int64(st.Ctimespec.Sec),
		ctimeNsec: int64(st.Ctimespec.Nsec),
	}, true
}
