package toolchain

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"hash"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toml"
)

// ToolchainDigestSummaryCache is an optional extension to fsutil.FileDigestCache
// that caches a toolchain's final digest under one row per sysroot keyed by a
// SHA-256 fingerprint of all stat-verified toolchain files.
type ToolchainDigestSummaryCache interface {
	LookupToolchainSummary(realSys string, stampHash fsutil.Hash256) (fsutil.Hash256, bool)
	StoreToolchainSummary(realSys string, stampHash, digest fsutil.Hash256)
}

// Toolchain describes a verified Lean toolchain sysroot and content/stat digest.
type Toolchain struct {
	RawID      string         `json:"raw_id"`
	Sanitized  string         `json:"sanitized"`
	Sysroot    SysrootDir     `json:"sysroot"`
	Digest     fsutil.Hash256 `json:"-"`
	SourceFile string         `json:"source_file,omitempty"`
}

// ResolveOptions configures toolchain lookup.
type ResolveOptions struct {
	ClientEnv      map[string]string
	FallbackDirs   []string
	DigestCache    fsutil.FileDigestCache
	BypassCache    bool
	ReuseToolchain *Toolchain
}

// SanitizeToolchainID normalizes an elan toolchain identifier into its directory name.
func SanitizeToolchainID(raw string) string {
	s := strings.TrimSpace(raw)
	s = strings.ReplaceAll(s, "/", "--")
	s = strings.ReplaceAll(s, ":", "---")
	return s
}

// Resolve locates and hashes the Lean toolchain for startPath without invoking `lake`.
func Resolve(ctx context.Context, startPath string, opts ResolveOptions) (Toolchain, error) {
	rawID, srcFile, err := findLeanToolchainID(startPath, opts.FallbackDirs)
	if err != nil {
		return Toolchain{}, err
	}
	if rawID == "" {
		rawID, err = readDefaultElanToolchain(opts.ClientEnv)
		if err != nil {
			return Toolchain{}, err
		}
	}
	hashOpts := fsutil.HashOptions{NoCache: opts.BypassCache}
	if !opts.BypassCache {
		hashOpts.Cache = opts.DigestCache
	}
	if rawID == "" {
		sysroot, fbID, fbErr := resolveViaElanCLI(ctx, "", opts.ClientEnv)
		if fbErr != nil {
			return Toolchain{}, fmt.Errorf("no lean-toolchain file found from %q and elan fallback failed: %w", startPath, fbErr)
		}
		return finalizeToolchain(fbID, SanitizeToolchainID(fbID), sysroot, "", hashOpts, opts.ReuseToolchain)
	}

	sanitized := SanitizeToolchainID(rawID)
	elanHome, err := resolveElanHome(opts.ClientEnv)
	if err == nil && elanHome != "" {
		cand := filepath.Join(elanHome, "toolchains", sanitized)
		if info, statErr := os.Stat(cand); statErr == nil && info.IsDir() {
			return finalizeToolchain(rawID, sanitized, cand, srcFile, hashOpts, opts.ReuseToolchain)
		}
	}

	sysroot, _, fbErr := resolveViaElanCLI(ctx, rawID, opts.ClientEnv)
	if fbErr != nil {
		return Toolchain{}, fmt.Errorf("lean toolchain %q (dir %q) not installed under elan: %w", rawID, sanitized, fbErr)
	}
	return finalizeToolchain(rawID, sanitized, sysroot, srcFile, hashOpts, opts.ReuseToolchain)
}

func finalizeToolchain(rawID, sanitized, rawSysroot, srcFile string, hashOpts fsutil.HashOptions, reuse *Toolchain) (Toolchain, error) {
	realSys, evalErr := filepath.EvalSymlinks(rawSysroot)
	if evalErr != nil {
		realSys = filepath.Clean(rawSysroot)
	}
	sys := SysrootDir(realSys)
	if evalErr == nil && !hashOpts.NoCache && canReuseToolchainDigest(rawID, realSys, reuse) {
		return Toolchain{
			RawID:      rawID,
			Sanitized:  sanitized,
			Sysroot:    sys,
			Digest:     reuse.Digest,
			SourceFile: srcFile,
		}, nil
	}
	digest, err := computeToolchainDigest(rawID, realSys, sys, hashOpts)
	if err != nil {
		return Toolchain{}, err
	}
	return Toolchain{
		RawID:      rawID,
		Sanitized:  sanitized,
		Sysroot:    sys,
		Digest:     digest,
		SourceFile: srcFile,
	}, nil
}

func canReuseToolchainDigest(rawID, realSys string, reuse *Toolchain) bool {
	if reuse == nil || rawID == "" || reuse.RawID != rawID || reuse.Digest.IsZero() || reuse.Sysroot == "" {
		return false
	}
	reuseReal, err := filepath.EvalSymlinks(string(reuse.Sysroot))
	return err == nil && reuseReal == realSys
}

func computeToolchainDigest(rawID, realSys string, sys SysrootDir, hashOpts fsutil.HashOptions) (fsutil.Hash256, error) {
	libLeanDir := string(sys.LibLeanDir())

	if err := verifyExecutable(sys.BinLean()); err != nil {
		return fsutil.Hash256{}, fmt.Errorf("toolchain %q missing lean binary: %w", rawID, err)
	}
	if err := verifyExecutable(sys.BinLeanc()); err != nil {
		return fsutil.Hash256{}, fmt.Errorf("toolchain %q missing leanc binary: %w", rawID, err)
	}
	leanBin := sys.BinLean()
	leanInfo, err := os.Stat(leanBin)
	if err != nil || leanInfo.IsDir() {
		return fsutil.Hash256{}, fmt.Errorf("toolchain %q missing %s", rawID, leanBin)
	}
	initOlean := filepath.Join(libLeanDir, "Init.olean")
	initInfo, err := os.Stat(initOlean)
	if err != nil || initInfo.IsDir() {
		return fsutil.Hash256{}, fmt.Errorf("toolchain %q missing %s", rawID, initOlean)
	}

	var summaryCache ToolchainDigestSummaryCache
	if !hashOpts.NoCache && hashOpts.Cache != nil {
		summaryCache, _ = hashOpts.Cache.(ToolchainDigestSummaryCache)
	}

	var prefetchWG sync.WaitGroup
	if !hashOpts.NoCache && hashOpts.Cache != nil && summaryCache == nil {
		prefetchWG.Add(1)
		go func() {
			defer prefetchWG.Done()
			hashOpts.Cache.PrefetchDir(realSys)
		}()
	}
	sysEntries, err := fsutil.CollectDirTree(libLeanDir, func(rel string, _ fs.DirEntry) (bool, error) {
		return filepath.Join(libLeanDir, filepath.FromSlash(rel)) == initOlean, nil
	})
	prefetchWG.Wait()
	if err != nil {
		return fsutil.Hash256{}, fmt.Errorf("walk toolchain lib dir %s: %w", libLeanDir, err)
	}

	var extraBins []namedToolchainFile
	for _, binPath := range []string{sys.BinLeanc(), sys.binLake()} {
		st, sErr := os.Stat(binPath)
		if sErr != nil {
			if os.IsNotExist(sErr) {
				continue
			}
			return fsutil.Hash256{}, fmt.Errorf("stat toolchain binary %s: %w", binPath, sErr)
		}
		if st.IsDir() {
			continue
		}
		extraBins = append(extraBins, namedToolchainFile{
			name: filepath.Base(binPath),
			path: binPath,
			info: st,
		})
	}

	var shlib *namedToolchainFile
	for _, name := range []string{"libleanshared.so", "libleanshared.dylib", "libleanshared.dll"} {
		shlibPath := filepath.Join(libLeanDir, name)
		st, sErr := os.Stat(shlibPath)
		if sErr != nil {
			if os.IsNotExist(sErr) {
				continue
			}
			return fsutil.Hash256{}, fmt.Errorf("stat shared library %s: %w", shlibPath, sErr)
		}
		if st.IsDir() {
			continue
		}
		shlib = &namedToolchainFile{
			name: name,
			path: shlibPath,
			info: st,
		}
		break
	}

	leanFile := namedToolchainFile{name: filepath.Base(leanBin), path: leanBin, info: leanInfo}
	initFile := namedToolchainFile{name: "Init.olean", path: initOlean, info: initInfo}

	var (
		stampHash     fsutil.Hash256
		summaryUsable bool
	)
	if summaryCache != nil {
		stampHash, summaryUsable = computeToolchainStampHash(rawID, realSys, leanFile, extraBins, initFile, shlib, sysEntries)
		if summaryUsable {
			if digest, hit := summaryCache.LookupToolchainSummary(realSys, stampHash); hit {
				return digest, nil
			}
		}
		hashOpts.Cache.PrefetchDir(realSys)
	}

	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFTC3_STRICT"))
	fsutil.WriteFramed(h, []byte(rawID))
	fsutil.WriteFramed(h, []byte(realSys))
	if err := fsutil.WriteStatStampOrContentWithOptions(h, leanFile.path, leanFile.info, true, hashOpts); err != nil {
		return fsutil.Hash256{}, fmt.Errorf("hash lean binary: %w", err)
	}
	for _, b := range extraBins {
		fsutil.WriteFramed(h, []byte(b.name))
		if err := fsutil.WriteStatStampOrContentWithOptions(h, b.path, b.info, true, hashOpts); err != nil {
			return fsutil.Hash256{}, fmt.Errorf("hash toolchain binary %s: %w", b.path, err)
		}
	}
	if err := fsutil.WriteStatStampOrContentWithOptions(h, initFile.path, initFile.info, true, hashOpts); err != nil {
		return fsutil.Hash256{}, fmt.Errorf("hash Init.olean: %w", err)
	}
	if shlib != nil {
		fsutil.WriteFramed(h, []byte(shlib.name))
		if err := fsutil.WriteStatStampOrContentWithOptions(h, shlib.path, shlib.info, true, hashOpts); err != nil {
			return fsutil.Hash256{}, fmt.Errorf("hash shared library %s: %w", shlib.path, err)
		}
	}

	if err := fsutil.WriteTreeFileHashesWithOptions(h, sysEntries, true, hashOpts); err != nil {
		return fsutil.Hash256{}, fmt.Errorf("hash toolchain sysroot %s: %w", libLeanDir, err)
	}

	var digest fsutil.Hash256
	copy(digest[:], h.Sum(nil))
	if summaryCache != nil && summaryUsable && toolchainFilesUnchanged(leanFile, extraBins, initFile, shlib, sysEntries) {
		summaryCache.StoreToolchainSummary(realSys, stampHash, digest)
	}
	return digest, nil
}

type namedToolchainFile struct {
	name string
	path string
	info fs.FileInfo
}

type stampHashWriter struct {
	h   hash.Hash
	buf [4096]byte
	n   int
}

func (w *stampHashWriter) flush() {
	if w.n > 0 {
		_, _ = w.h.Write(w.buf[:w.n])
		w.n = 0
	}
}

func (w *stampHashWriter) ensure(need int) {
	if len(w.buf)-w.n < need {
		w.flush()
	}
}

func (w *stampHashWriter) writeByte(b byte) {
	w.ensure(1)
	w.buf[w.n] = b
	w.n++
}

func (w *stampHashWriter) writeUint64(v uint64) {
	w.ensure(8)
	binary.BigEndian.PutUint64(w.buf[w.n:], v)
	w.n += 8
}

func (w *stampHashWriter) writeFramedString(s string) {
	w.writeUint64(uint64(len(s)))
	for len(s) > 0 {
		w.ensure(1)
		n := copy(w.buf[w.n:], s)
		w.n += n
		s = s[n:]
	}
}

func (w *stampHashWriter) writeStrictStamp(st fsutil.StrictFileStamp) {
	w.ensure(56)
	binary.BigEndian.PutUint64(w.buf[w.n:], st.Dev())
	binary.BigEndian.PutUint64(w.buf[w.n+8:], st.Ino())
	binary.BigEndian.PutUint64(w.buf[w.n+16:], uint64(st.Size()))
	binary.BigEndian.PutUint64(w.buf[w.n+24:], uint64(st.MtimeSec()))
	binary.BigEndian.PutUint64(w.buf[w.n+32:], uint64(st.MtimeNsec()))
	binary.BigEndian.PutUint64(w.buf[w.n+40:], uint64(st.CtimeSec()))
	binary.BigEndian.PutUint64(w.buf[w.n+48:], uint64(st.CtimeNsec()))
	w.n += 56
}

func computeToolchainStampHash(
	rawID, realSys string,
	leanFile namedToolchainFile,
	extraBins []namedToolchainFile,
	initFile namedToolchainFile,
	shlib *namedToolchainFile,
	sysEntries []fsutil.TreeFileEntry,
) (fsutil.Hash256, bool) {
	w := stampHashWriter{h: sha256.New()}
	w.writeFramedString("LFTC3_STAMP_SUMMARY_V1")
	w.writeFramedString(rawID)
	w.writeFramedString(realSys)

	leanStamp, ok := fsutil.StrictStampFromStat(leanFile.info)
	if !ok {
		return fsutil.Hash256{}, false
	}
	w.writeFramedString(leanFile.name)
	w.writeStrictStamp(leanStamp)

	w.writeUint64(uint64(len(extraBins)))
	for _, b := range extraBins {
		st, ok := fsutil.StrictStampFromStat(b.info)
		if !ok {
			return fsutil.Hash256{}, false
		}
		w.writeFramedString(b.name)
		w.writeStrictStamp(st)
	}

	initStamp, ok := fsutil.StrictStampFromStat(initFile.info)
	if !ok {
		return fsutil.Hash256{}, false
	}
	w.writeFramedString(initFile.name)
	w.writeStrictStamp(initStamp)

	if shlib != nil {
		st, ok := fsutil.StrictStampFromStat(shlib.info)
		if !ok {
			return fsutil.Hash256{}, false
		}
		w.writeByte(1)
		w.writeFramedString(shlib.name)
		w.writeStrictStamp(st)
	} else {
		w.writeByte(0)
	}

	w.writeUint64(uint64(len(sysEntries)))
	for _, e := range sysEntries {
		st, ok := fsutil.StrictStampFromStat(e.Info)
		if !ok {
			return fsutil.Hash256{}, false
		}
		w.writeFramedString(e.Rel)
		w.writeStrictStamp(st)
	}

	w.flush()
	var sum fsutil.Hash256
	copy(sum[:], w.h.Sum(nil))
	return sum, true
}

func fileStampMatchesDisk(path string, preInfo fs.FileInfo) bool {
	preStamp, ok := fsutil.StrictStampFromStat(preInfo)
	if !ok {
		return false
	}
	postInfo, err := os.Stat(path)
	if err != nil {
		return false
	}
	postStamp, ok := fsutil.StrictStampFromStat(postInfo)
	return ok && postStamp == preStamp
}

func toolchainFilesUnchanged(
	leanFile namedToolchainFile,
	extraBins []namedToolchainFile,
	initFile namedToolchainFile,
	shlib *namedToolchainFile,
	sysEntries []fsutil.TreeFileEntry,
) bool {
	if !fileStampMatchesDisk(leanFile.path, leanFile.info) {
		return false
	}
	for _, b := range extraBins {
		if !fileStampMatchesDisk(b.path, b.info) {
			return false
		}
	}
	if !fileStampMatchesDisk(initFile.path, initFile.info) {
		return false
	}
	if shlib != nil && !fileStampMatchesDisk(shlib.path, shlib.info) {
		return false
	}
	if len(sysEntries) == 0 {
		return true
	}
	workers := min(runtime.NumCPU(), 8, (len(sysEntries)+63)/64)
	if workers <= 1 {
		for _, e := range sysEntries {
			if !fileStampMatchesDisk(e.Path, e.Info) {
				return false
			}
		}
		return true
	}
	var changed atomic.Bool
	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(workers)
	for range workers {
		go func() {
			defer wg.Done()
			for {
				if changed.Load() {
					return
				}
				start := int(next.Add(64) - 64)
				if start >= len(sysEntries) {
					return
				}
				end := min(start+64, len(sysEntries))
				for i := start; i < end; i++ {
					if !fileStampMatchesDisk(sysEntries[i].Path, sysEntries[i].Info) {
						changed.Store(true)
						return
					}
				}
			}
		}()
	}
	wg.Wait()
	return !changed.Load()
}

func verifyExecutable(p string) error {
	st, err := os.Stat(p)
	if err != nil {
		return err
	}
	if st.IsDir() {
		return fmt.Errorf("%s is a directory", p)
	}
	if runtime.GOOS != "windows" && st.Mode()&0o111 == 0 {
		return fmt.Errorf("%s is not executable", p)
	}
	return nil
}

func findLeanToolchainID(startPath string, fallbackDirs []string) (string, string, error) {
	roots := make([]string, 0, 1+len(fallbackDirs))
	if strings.TrimSpace(startPath) != "" {
		roots = append(roots, startPath)
	}
	for _, fb := range fallbackDirs {
		if strings.TrimSpace(fb) != "" {
			roots = append(roots, fb)
		}
	}
	for _, r := range roots {
		dir, err := AnchorExistingDir(r)
		if err != nil {
			continue
		}
		for {
			tcFile := filepath.Join(dir, "lean-toolchain")
			if data, readErr := os.ReadFile(tcFile); readErr == nil {
				id := fsutil.FirstNonEmptyLine(data)
				if id == "" {
					return "", tcFile, fmt.Errorf("empty lean-toolchain file at %s", tcFile)
				}
				return id, tcFile, nil
			}
			parent := filepath.Dir(dir)
			if parent == dir {
				break
			}
			dir = parent
		}
	}
	return "", "", nil
}

func resolveElanHome(clientEnv map[string]string) (string, error) {
	if v, ok := envLookup(clientEnv, "ELAN_HOME"); ok && strings.TrimSpace(v) != "" {
		return filepath.Clean(strings.TrimSpace(v)), nil
	}
	if home, ok := envLookup(clientEnv, "HOME"); ok && strings.TrimSpace(home) != "" {
		return filepath.Join(filepath.Clean(strings.TrimSpace(home)), ".elan"), nil
	}
	if clientEnv != nil {
		return "", nil
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(home, ".elan"), nil
}

func readDefaultElanToolchain(clientEnv map[string]string) (string, error) {
	if v, ok := envLookup(clientEnv, "ELAN_TOOLCHAIN"); ok && strings.TrimSpace(v) != "" {
		return strings.TrimSpace(v), nil
	}
	elanHome, err := resolveElanHome(clientEnv)
	if err != nil || elanHome == "" {
		return "", nil
	}
	data, err := os.ReadFile(filepath.Join(elanHome, "settings.toml"))
	if err != nil {
		return "", nil
	}
	doc, err := toml.ParseMap(data)
	if err != nil {
		return "", fmt.Errorf("parse elan settings.toml: %w", err)
	}
	if s, ok := doc["default_toolchain"].(string); ok {
		return strings.TrimSpace(s), nil
	}
	return "", nil
}

func resolveViaElanCLI(ctx context.Context, rawID string, clientEnv map[string]string) (string, string, error) {
	elanBin, ok := lookPathInEnv("elan", clientEnv)
	if !ok {
		return "", "", errors.New("elan binary not found in PATH")
	}
	args := []string{"which"}
	if rawID != "" {
		args = append(args, "--toolchain", rawID)
	}
	args = append(args, "lean")
	cmd := exec.CommandContext(ctx, elanBin, args...)
	if clientEnv != nil {
		cmd.Env = StripUnsafeToolchainEnv(nil, clientEnv)
	} else {
		cmd.Env = StripUnsafeToolchainEnv(nil, SanitizeClientEnv(os.Environ(), nil, nil))
	}
	out, err := cmd.Output()
	if err != nil {
		return "", "", fmt.Errorf("elan which lean: %w", err)
	}
	leanBin := strings.TrimSpace(string(out))
	if leanBin == "" {
		return "", "", errors.New("elan which lean returned empty output")
	}
	sysroot := filepath.Dir(filepath.Dir(leanBin))
	usedID := rawID
	if usedID == "" {
		showCmd := exec.CommandContext(ctx, elanBin, "show", "active-toolchain")
		showCmd.Env = cmd.Env
		showOut, showErr := showCmd.Output()
		if showErr != nil {
			return "", "", fmt.Errorf("elan show active-toolchain: %w", showErr)
		}
		fields := strings.Fields(string(showOut))
		if len(fields) == 0 {
			return "", "", errors.New("elan show active-toolchain returned empty output")
		}
		usedID = fields[0]
	}
	return sysroot, usedID, nil
}
