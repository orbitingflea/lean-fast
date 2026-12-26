//go:build linux

package runner

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

const defaultCgroupRoot = "/sys/fs/cgroup"

var systemdCapsCache sync.Map // map[string]systemdRunCaps

func probeMemoryCapWithRoot(ctx context.Context, env []string, cgroupRoot string) (scopeProbeInfo, error) {
	pathEnv, _ := lookupEnv(env, "PATH")
	systemdRunBin, _, err := resolveExecutable("systemd-run", "/", pathEnv)
	if err != nil {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: systemd-run not found (%w)", err)
	}
	systemctlBin, _, err := resolveExecutable("systemctl", "/", pathEnv)
	if err != nil {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: systemctl not found (%w)", err)
	}

	rootControllersPath := filepath.Join(cgroupRoot, "cgroup.controllers")
	rootControllers, err := os.ReadFile(rootControllersPath)
	if err != nil {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: cgroup v2 unified hierarchy not readable at %s: %w", rootControllersPath, err)
	}
	if !slices.Contains(strings.Fields(string(rootControllers)), "memory") {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: kernel cgroup v2 root lacks memory controller (%q)", strings.TrimSpace(string(rootControllers)))
	}

	probeCtx, cancel := context.WithTimeout(ctx, systemdCtlTimeout)
	defer cancel()

	userRootRel, err := queryUserRootCgroup(probeCtx, systemctlBin, env)
	if err != nil {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: systemd user session unreachable: %w", err)
	}

	userRootDir, ok := safeCgroupSubdir(cgroupRoot, userRootRel)
	if !ok {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: unexpected user manager cgroup path %q", userRootRel)
	}
	ctrlPath := filepath.Join(userRootDir, "cgroup.controllers")
	ctrlBytes, err := os.ReadFile(ctrlPath)
	if err != nil {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: cannot read delegated controllers at %s: %w", ctrlPath, err)
	}
	if !slices.Contains(strings.Fields(string(ctrlBytes)), "memory") {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: memory controller is not delegated to user systemd slice (%s has %q)", ctrlPath, strings.TrimSpace(string(ctrlBytes)))
	}
	caps, err := probeSystemdRunCaps(probeCtx, systemdRunBin)
	if err != nil {
		return scopeProbeInfo{}, fmt.Errorf("hard memory cap unavailable: %w", err)
	}
	return scopeProbeInfo{
		systemdRunBin: systemdRunBin,
		systemctlBin:  systemctlBin,
		userRootRel:   userRootRel,
		caps:          caps,
		hasCaps:       true,
	}, nil
}

func probeSystemdRunCaps(ctx context.Context, systemdRunBin string) (systemdRunCaps, error) {
	if cached, ok := systemdCapsCache.Load(systemdRunBin); ok {
		return cached.(systemdRunCaps), nil
	}

	verCtx, cancelVer := context.WithTimeout(ctx, systemdCtlTimeout)
	defer cancelVer()
	verOut, err := exec.CommandContext(verCtx, systemdRunBin, "--version").CombinedOutput()
	if err != nil {
		return systemdRunCaps{}, fmt.Errorf("probe systemd-run --version failed: %w", err)
	}
	major, ok := parseSystemdMajorVersion(string(verOut))
	if !ok {
		return systemdRunCaps{}, fmt.Errorf("probe systemd-run --version: unrecognized output %q", firstErrorLine(verOut))
	}

	helpCtx, cancelHelp := context.WithTimeout(ctx, systemdCtlTimeout)
	defer cancelHelp()
	helpOut, err := exec.CommandContext(helpCtx, systemdRunBin, "--help").CombinedOutput()
	if err != nil {
		return systemdRunCaps{}, fmt.Errorf("probe systemd-run --help failed: %w", err)
	}

	caps := systemdRunCaps{
		noExpandEnv:    strings.Contains(string(helpOut), "--expand-environment"),
		oomPolicyScope: major >= 253,
	}
	systemdCapsCache.Store(systemdRunBin, caps)
	return caps, nil
}

func parseSystemdMajorVersion(raw string) (int, bool) {
	for _, line := range strings.Split(raw, "\n") {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) < 2 || !strings.EqualFold(fields[0], "systemd") {
			return 0, false
		}
		tok := fields[1]
		end := 0
		for end < len(tok) && tok[end] >= '0' && tok[end] <= '9' {
			end++
		}
		if end == 0 {
			return 0, false
		}
		n, err := strconv.Atoi(tok[:end])
		if err != nil || n <= 0 {
			return 0, false
		}
		return n, true
	}
	return 0, false
}

type scopeProps struct {
	LoadState     string
	ActiveState   string
	Result        string
	ControlGroup  string
	MemoryPeak    int64
	MemoryCurrent int64
}

func (p scopeProps) isActiveOrStopping() bool {
	switch p.ActiveState {
	case "active", "activating", "deactivating", "reloading":
		return true
	default:
		return false
	}
}

func (p scopeProps) isTransitioning() bool {
	if p.LoadState != "loaded" {
		return false
	}
	return p.ActiveState != "inactive" && p.ActiveState != "failed"
}

func (p scopeProps) isEnded() bool {
	return p.LoadState == "not-found" || p.ActiveState == "inactive" || p.ActiveState == "failed"
}

func runSystemctl(ctx context.Context, systemctlBin string, env []string, args ...string) (string, error) {
	cmd := exec.CommandContext(ctx, systemctlBin, append([]string{"--user"}, args...)...)
	cmd.Env = env
	var out, errBuf bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &errBuf
	if err := cmd.Run(); err != nil {
		if msg := strings.TrimSpace(errBuf.String()); msg != "" {
			return "", fmt.Errorf("%w: %s", err, msg)
		}
		return "", err
	}
	return out.String(), nil
}

func queryUserRootCgroup(ctx context.Context, systemctlBin string, env []string) (string, error) {
	out, err := runSystemctl(ctx, systemctlBin, env, "show", "-p", "ControlGroup", "--value", "--", "-.slice")
	if err != nil {
		return "", err
	}
	rel := strings.TrimSpace(out)
	if rel == "" || !strings.HasPrefix(rel, "/") {
		return "", fmt.Errorf("empty ControlGroup from user systemd manager")
	}
	return rel, nil
}

func queryScopeProps(ctx context.Context, systemctlBin string, env []string, unitName string) (scopeProps, error) {
	if !isValidScopeUnit(unitName) {
		return scopeProps{}, fmt.Errorf("invalid systemd scope unit name %q", unitName)
	}
	out, err := runSystemctl(ctx, systemctlBin, env,
		"show",
		"-p", "LoadState",
		"-p", "ActiveState",
		"-p", "Result",
		"-p", "ControlGroup",
		"-p", "MemoryPeak",
		"-p", "MemoryCurrent",
		"--", unitName)
	if err != nil {
		return scopeProps{}, err
	}
	parsed := parseSystemctlShow(out)
	if parsed.LoadState == "" && parsed.ActiveState == "" {
		return scopeProps{}, errors.New("empty systemctl show output")
	}
	return parsed, nil
}

func queryScopeDirFromSystemd(systemctlBin string, env []string, cgroupRoot, unitName string) string {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	props, err := queryScopeProps(ctx, systemctlBin, env, unitName)
	if err != nil || props.ControlGroup == "" {
		return ""
	}
	dir, ok := safeScopeDir(cgroupRoot, props.ControlGroup, unitName)
	if !ok {
		return ""
	}
	return dir
}

func systemctlKillScope(ctx context.Context, systemctlBin string, env []string, unitName string) error {
	if !isValidScopeUnit(unitName) {
		return fmt.Errorf("invalid systemd scope unit name %q", unitName)
	}
	_, err := runSystemctl(ctx, systemctlBin, env, "kill", "--signal=SIGKILL", "--", unitName)
	return err
}

func resetFailedScopeCmd(ctx context.Context, systemctlBin string, env []string, unitName string) error {
	if !isValidScopeUnit(unitName) {
		return fmt.Errorf("invalid systemd scope unit name %q", unitName)
	}
	_, err := runSystemctl(ctx, systemctlBin, env, "reset-failed", "--", unitName)
	return err
}

func writeCgroupKill(cgroupRoot, dir, unitName string) bool {
	if !isValidScopeUnit(unitName) || dir == "" {
		return false
	}
	cleanRoot := filepath.Clean(cgroupRoot)
	cleanDir := filepath.Clean(dir)
	if filepath.Base(cleanDir) != unitName {
		return false
	}
	rel, err := filepath.Rel(cleanRoot, cleanDir)
	if err != nil || rel == "." || strings.HasPrefix(rel, "..") {
		return false
	}
	f, err := os.OpenFile(filepath.Join(cleanDir, "cgroup.kill"), os.O_WRONLY, 0)
	if err != nil {
		return false
	}
	_, werr := f.WriteString("1\n")
	cerr := f.Close()
	return werr == nil && cerr == nil
}

func dirExists(dir string) bool {
	info, err := os.Stat(dir)
	return err == nil && info.IsDir()
}

func safeCgroupSubdir(cgroupRoot, rel string) (string, bool) {
	if !strings.HasPrefix(rel, "/") || strings.ContainsRune(rel, 0) {
		return "", false
	}
	for _, seg := range strings.Split(rel, "/") {
		if seg == ".." {
			return "", false
		}
	}
	cleanedRel := path.Clean(rel)
	if cleanedRel == "/" {
		return "", false
	}
	root := filepath.Clean(cgroupRoot)
	return filepath.Join(root, filepath.FromSlash(strings.TrimPrefix(cleanedRel, "/"))), true
}

func safeScopeDir(cgroupRoot, rel, unitName string) (string, bool) {
	if !isValidScopeUnit(unitName) {
		return "", false
	}
	dir, ok := safeCgroupSubdir(cgroupRoot, rel)
	if !ok {
		return "", false
	}
	if filepath.Base(dir) != unitName {
		return "", false
	}
	return dir, true
}

func parseCgroupV2Path(content string) (string, bool) {
	for _, line := range strings.Split(content, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "0::") {
			p := strings.TrimPrefix(line, "0::")
			if strings.HasPrefix(p, "/") {
				return p, true
			}
		}
	}
	return "", false
}

func parseMemoryEventsOOMKill(content string) int64 {
	var total int64
	for _, line := range strings.Split(content, "\n") {
		fields := strings.Fields(line)
		if len(fields) != 2 {
			continue
		}
		if fields[0] != "oom_kill" && fields[0] != "oom_group_kill" {
			continue
		}
		if v, err := strconv.ParseInt(fields[1], 10, 64); err == nil && v > 0 {
			if v > total {
				total = v
			}
		}
	}
	return total
}

func parseSystemctlShow(content string) scopeProps {
	var p scopeProps
	for _, line := range strings.Split(content, "\n") {
		line = strings.TrimSpace(line)
		eq := strings.IndexByte(line, '=')
		if eq <= 0 {
			continue
		}
		k := line[:eq]
		v := strings.TrimSpace(line[eq+1:])
		switch k {
		case "LoadState":
			p.LoadState = v
		case "ActiveState":
			p.ActiveState = v
		case "Result":
			p.Result = v
		case "ControlGroup":
			p.ControlGroup = v
		case "MemoryPeak":
			if n, ok := parsePositiveInt64(v); ok {
				p.MemoryPeak = n
			}
		case "MemoryCurrent":
			if n, ok := parsePositiveInt64(v); ok {
				p.MemoryCurrent = n
			}
		}
	}
	return p
}

func parsePositiveInt64(raw string) (int64, bool) {
	u, err := strconv.ParseUint(strings.TrimSpace(raw), 10, 64)
	if err != nil || u == 0 || u > 1<<62 {
		return 0, false
	}
	return int64(u), true
}

func updateMaxInt64(dst *atomic.Int64, val int64) {
	if val <= 0 {
		return
	}
	for {
		cur := dst.Load()
		if val <= cur {
			return
		}
		if dst.CompareAndSwap(cur, val) {
			return
		}
	}
}

type scopeCreateWatch struct {
	fd int
}

func openScopeCreateWatch(sliceDir string) scopeCreateWatch {
	if sliceDir == "" {
		return scopeCreateWatch{fd: -1}
	}
	fd, err := syscall.InotifyInit1(syscall.IN_CLOEXEC | syscall.IN_NONBLOCK)
	if err != nil {
		return scopeCreateWatch{fd: -1}
	}
	if _, err := syscall.InotifyAddWatch(fd, sliceDir, syscall.IN_CREATE|syscall.IN_ONLYDIR); err != nil {
		_ = syscall.Close(fd)
		return scopeCreateWatch{fd: -1}
	}
	return scopeCreateWatch{fd: fd}
}

func (w scopeCreateWatch) active() bool {
	return w.fd >= 0
}

func (w *scopeCreateWatch) close() {
	if w.fd >= 0 {
		_ = syscall.Close(w.fd)
		w.fd = -1
	}
}

func (w scopeCreateWatch) seen(unitName string) (created, overflow bool) {
	if w.fd < 0 {
		return false, false
	}
	buf := make([]byte, 4096)
	for {
		n, err := syscall.Read(w.fd, buf)
		if n > 0 {
			evCreated, evOverflow := scanInotifyEvents(buf[:n], unitName)
			if evCreated {
				created = true
			}
			if evOverflow {
				overflow = true
			}
		}
		if err != nil {
			if errors.Is(err, syscall.EINTR) {
				continue
			}
			return created, overflow
		}
		if n == 0 {
			return created, overflow
		}
	}
}

func scanInotifyEvents(data []byte, unitName string) (created, overflow bool) {
	const hdrSize = syscall.SizeofInotifyEvent
	off := 0
	for off+hdrSize <= len(data) {
		mask := binary.NativeEndian.Uint32(data[off+4 : off+8])
		nameLenU := binary.NativeEndian.Uint32(data[off+12 : off+16])
		if mask&syscall.IN_Q_OVERFLOW != 0 {
			overflow = true
		}
		off += hdrSize
		if uint64(nameLenU) > uint64(len(data)-off) {
			break
		}
		nameLen := int(nameLenU)
		if nameLen > 0 && mask&syscall.IN_CREATE != 0 {
			raw := bytes.TrimRight(data[off:off+nameLen], "\x00")
			if string(raw) == unitName {
				created = true
			}
		}
		off += nameLen
	}
	return created, overflow
}

func scopeObserved(w scopeCreateWatch, watchDir, target, slice string, tracker *scopeTracker, props scopeProps) bool {
	if tracker.dir() != "" || props.LoadState == "loaded" || props.MemoryPeak > 0 {
		return true
	}
	if !w.active() {
		return false
	}
	created, overflow := w.seen(target)
	if created || overflow {
		return true
	}
	return target == slice && watchDir != "" && dirExists(filepath.Join(watchDir, slice))
}

func firstErrorLine(stderr []byte) string {
	s := strings.TrimSpace(string(stderr))
	if s == "" {
		return ""
	}
	if nl := strings.IndexByte(s, '\n'); nl >= 0 {
		s = strings.TrimSpace(s[:nl])
	}
	const maxLen = 200
	if len(s) > maxLen {
		return s[:maxLen] + "..."
	}
	return s
}
