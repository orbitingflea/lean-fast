//go:build unix

package fsutil

import (
	"math"
	"syscall"
	"testing"
)

func TestStatInodeUnixBlocks(t *testing.T) {
	cases := []struct {
		blocks int64
		want   int64
	}{
		{-1, 0},
		{0, 0}, // sparse file with no allocated blocks
		{8, 4096},
		{math.MaxInt64 / 512, math.MaxInt64 / 512 * 512},
		{math.MaxInt64/512 + 1, math.MaxInt64},
		{math.MaxInt64, math.MaxInt64},
	}
	for _, tc := range cases {
		st := &syscall.Stat_t{Dev: 7, Ino: 9, Nlink: 3, Blocks: tc.blocks}
		got := StatInode(fakeInfo{size: 1 << 20, sys: st})
		want := InodeMeta{Dev: 7, Ino: 9, Nlink: 3, AllocBytes: tc.want, Valid: true}
		if got != want {
			t.Errorf("blocks=%d: StatInode = %+v, want %+v", tc.blocks, got, want)
		}
	}
	if got := StatInode(fakeInfo{size: 10, sys: (*syscall.Stat_t)(nil)}); got != (InodeMeta{Nlink: 1, AllocBytes: 10}) {
		t.Errorf("nil *Stat_t: StatInode = %+v", got)
	}
}
