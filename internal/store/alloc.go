package store

import (
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"sort"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
)

type inodeKey struct {
	dev uint64
	ino uint64
}

// ComputeAllocBytes returns the allocated disk size in bytes for paths using
// Unix st_blocks*512 (falling back to FileInfo.Size on non-Unix platforms).
// Regular files sharing the same (dev, ino) are counted once across all paths
// so hardlinks are not double-counted. Missing paths are skipped and symlinks
// are not followed.
func ComputeAllocBytes(paths ...string) (int64, error) {
	seen := make(map[inodeKey]struct{})
	return computeAllocBytesInto(seen, paths...)
}

func computeAllocBytesInto(seen map[inodeKey]struct{}, paths ...string) (int64, error) {
	var total int64

	for _, p := range paths {
		if p == "" {
			continue
		}
		info, err := os.Lstat(p)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				continue
			}
			return 0, err
		}
		if !info.IsDir() {
			if info.Mode().IsRegular() {
				total += recordAlloc(seen, info)
			}
			continue
		}
		err = filepath.WalkDir(p, func(_ string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				if errors.Is(walkErr, os.ErrNotExist) {
					return nil
				}
				return walkErr
			}
			if d.IsDir() || d.Type()&os.ModeSymlink != 0 || !d.Type().IsRegular() {
				return nil
			}
			fi, infoErr := d.Info()
			if infoErr != nil {
				if errors.Is(infoErr, os.ErrNotExist) {
					return nil
				}
				return infoErr
			}
			total += recordAlloc(seen, fi)
			return nil
		})
		if err != nil {
			return 0, err
		}
	}
	return total, nil
}

func recordAlloc(seen map[inodeKey]struct{}, info fs.FileInfo) int64 {
	meta := fsutil.StatInode(info)
	if meta.Valid {
		key := inodeKey{dev: meta.Dev, ino: meta.Ino}
		if _, dup := seen[key]; dup {
			return 0
		}
		seen[key] = struct{}{}
	}
	return meta.AllocBytes
}

type inodeBatchEntry struct {
	alloc int64
	nlink uint64
	links uint64
}

// collapseNestedPaths returns a deduplicated list of paths, dropping any path
// that sits beneath another path already in the slice.
func collapseNestedPaths(paths []string) []string {
	cleaned := make([]string, 0, len(paths))
	for _, p := range paths {
		if p == "" {
			continue
		}
		cleaned = append(cleaned, filepath.Clean(p))
	}
	sort.Slice(cleaned, func(i, j int) bool {
		if len(cleaned[i]) != len(cleaned[j]) {
			return len(cleaned[i]) < len(cleaned[j])
		}
		return cleaned[i] < cleaned[j]
	})
	out := make([]string, 0, len(cleaned))
	kept := make(map[string]struct{}, len(cleaned))
	for _, p := range cleaned {
		if _, dup := kept[p]; dup {
			continue
		}
		if hasKeptAncestor(kept, p) {
			continue
		}
		kept[p] = struct{}{}
		out = append(out, p)
	}
	return out
}

func hasKeptAncestor(kept map[string]struct{}, p string) bool {
	volLen := len(filepath.VolumeName(p))
	if len(p) > volLen+1 && p[volLen] == filepath.Separator {
		if _, ok := kept[p[:volLen+1]]; ok {
			return true
		}
	}
	for i := volLen + 1; i < len(p); i++ {
		if p[i] == filepath.Separator {
			if _, ok := kept[p[:i]]; ok {
				return true
			}
		}
	}
	return false
}

// measureRemovableTrees reports how many non-directory entries live under paths
// (counting an empty existing directory as 1 entry) and the allocated disk
// bytes that removing all paths together would release. Hardlinked regular
// files only count toward reclaimed bytes when every remaining link (st_nlink)
// belongs to this removal set.
func measureRemovableTrees(paths []string) (files int, reclaimedBytes int64, err error) {
	inodes := make(map[inodeKey]*inodeBatchEntry)
	roots := collapseNestedPaths(paths)

	for _, clean := range roots {
		info, lerr := os.Lstat(clean)
		if lerr != nil {
			if errors.Is(lerr, os.ErrNotExist) {
				continue
			}
			return 0, 0, lerr
		}
		if !info.IsDir() {
			files++
			if info.Mode().IsRegular() {
				addBatchInode(inodes, info, &reclaimedBytes)
			}
			continue
		}

		subEntries := 0
		werr := filepath.WalkDir(clean, func(_ string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				if errors.Is(walkErr, os.ErrNotExist) {
					return nil
				}
				return walkErr
			}
			if d.IsDir() {
				return nil
			}
			subEntries++
			if d.Type()&os.ModeSymlink != 0 || !d.Type().IsRegular() {
				return nil
			}
			fi, infoErr := d.Info()
			if infoErr != nil {
				if errors.Is(infoErr, os.ErrNotExist) {
					return nil
				}
				return infoErr
			}
			addBatchInode(inodes, fi, &reclaimedBytes)
			return nil
		})
		if werr != nil {
			return 0, 0, werr
		}
		if subEntries == 0 {
			// Count an empty directory itself so callers see non-zero progress when reaping it.
			files++
		} else {
			files += subEntries
		}
	}

	for _, entry := range inodes {
		if entry.nlink == 0 || entry.links >= entry.nlink {
			reclaimedBytes += entry.alloc
		}
	}
	return files, reclaimedBytes, nil
}

func addBatchInode(inodes map[inodeKey]*inodeBatchEntry, info fs.FileInfo, fallbackTotal *int64) {
	meta := fsutil.StatInode(info)
	if !meta.Valid {
		*fallbackTotal += meta.AllocBytes
		return
	}
	key := inodeKey{dev: meta.Dev, ino: meta.Ino}
	entry, ok := inodes[key]
	if !ok {
		inodes[key] = &inodeBatchEntry{
			alloc: meta.AllocBytes,
			nlink: meta.Nlink,
			links: 1,
		}
		return
	}
	entry.links++
}
