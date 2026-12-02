//go:build unix

package fsutil

import (
	"io/fs"
	"math"
	"syscall"
)

// StatInode reads inode identity, link count and allocated bytes from info.
// AllocBytes uses st_blocks*512 (POSIX 512-byte units regardless of filesystem
// block size), saturating at math.MaxInt64. Without a *syscall.Stat_t it falls
// back to the logical size with Valid=false.
func StatInode(info fs.FileInfo) InodeMeta {
	if info == nil {
		return InodeMeta{}
	}
	st, ok := info.Sys().(*syscall.Stat_t)
	if !ok || st == nil {
		return InodeMeta{Nlink: 1, AllocBytes: max(info.Size(), 0)}
	}
	m := InodeMeta{Dev: uint64(st.Dev), Ino: uint64(st.Ino), Nlink: uint64(st.Nlink), Valid: true}
	switch blocks := int64(st.Blocks); {
	case blocks <= 0:
	case blocks > math.MaxInt64/512:
		m.AllocBytes = math.MaxInt64
	default:
		m.AllocBytes = blocks * 512
	}
	return m
}
