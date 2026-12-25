//go:build !linux && !darwin

package fsutil

import "io/fs"

// StrictStampFromStat returns false on platforms without inode/ctime metadata.
func StrictStampFromStat(fs.FileInfo) (StrictFileStamp, bool) {
	return StrictFileStamp{}, false
}
