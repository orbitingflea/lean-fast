//go:build unix

package fsutil

import (
	"math"
	"os"
	"path/filepath"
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

func TestHashRejectsSpecialFiles(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "device")
	if err := os.Symlink(os.DevNull, path); err != nil {
		t.Fatal(err)
	}
	if _, err := CollectDirTree(dir, nil); err == nil {
		t.Error("collected a symlink to a device")
	}
	if _, err := StrictHashFile(path); err == nil {
		t.Error("hashed a symlink to a device")
	}
	info, err := os.Stat(path)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := StrictHashFilesWithOptions([]FileToHash{{Path: path, Info: info}}, HashOptions{}); err == nil {
		t.Error("batch hashed a device")
	}
}

func TestHashRejectsReplacedFile(t *testing.T) {
	path := filepath.Join(t.TempDir(), "entry")
	if err := os.WriteFile(path, nil, 0600); err != nil {
		t.Fatal(err)
	}
	info, err := os.Stat(path)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Remove(path); err != nil {
		t.Fatal(err)
	}
	if err := syscall.Mkfifo(path, 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := StrictHashFileWithOptions(path, info, HashOptions{NoCache: true}); err == nil {
		t.Fatal("hashed a FIFO after a regular file was replaced")
	}
}
