//go:build !unix

package fsutil

import "io/fs"

// StatInode returns the logical size as AllocBytes with Valid=false, since
// inode identity is unavailable on this platform.
func StatInode(info fs.FileInfo) InodeMeta {
	if info == nil {
		return InodeMeta{}
	}
	return InodeMeta{Nlink: 1, AllocBytes: max(info.Size(), 0)}
}
