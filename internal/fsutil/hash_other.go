//go:build !linux && !darwin

package fsutil

import "io/fs"

func strictKeyFromStat(fs.FileInfo) (strictContentKey, bool) {
	return strictContentKey{}, false
}
