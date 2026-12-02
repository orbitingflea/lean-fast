package fsutil

import (
	"math"
	"strings"
)

const bytesPerMiB int64 = 1024 * 1024

// InodeMeta is the platform-neutral result of StatInode. Dev, Ino and Nlink
// are meaningful only when Valid is true.
type InodeMeta struct {
	Dev        uint64
	Ino        uint64
	Nlink      uint64
	AllocBytes int64
	Valid      bool
}

// BytesToMiBRound converts bytes to MiB with half-up rounding; b <= 0 gives 0.
func BytesToMiBRound(b int64) int64 {
	if b <= 0 {
		return 0
	}
	q := b / bytesPerMiB
	if b%bytesPerMiB >= bytesPerMiB/2 {
		q++
	}
	return q
}

// BytesToMiBCeil converts bytes to MiB rounding up; b <= 0 gives 0. Values too
// close to math.MaxInt64 to round up without overflow are truncated instead.
func BytesToMiBCeil(b int64) int64 {
	if b <= 0 {
		return 0
	}
	if b > math.MaxInt64-(bytesPerMiB-1) {
		return b / bytesPerMiB
	}
	return (b + bytesPerMiB - 1) / bytesPerMiB
}

// ContainsNUL reports whether s contains a NUL byte.
func ContainsNUL(s string) bool { return strings.IndexByte(s, 0) >= 0 }
