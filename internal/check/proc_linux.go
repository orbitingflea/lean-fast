//go:build linux

package check

import (
	"bytes"
	"encoding/binary"
	"errors"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"unsafe"
)

func configureChildProc(cmd *exec.Cmd) {
	if cmd == nil {
		return
	}
	cmd.SysProcAttr = &syscall.SysProcAttr{
		Setpgid:   true,
		Pdeathsig: syscall.SIGKILL,
	}
}

// killPGID terminates a child process group when pgid > 0 (falling back to pid
// if the group does not exist, e.g. for a non-group-leader subprocess). When
// pgid <= 0, it kills only root pid and its Linux /proc descendants directly
// without touching the caller's process group.
func killPGID(pgid, pid int) error {
	if pgid > 0 && pgid != syscall.Getpgrp() {
		err := syscall.Kill(-pgid, syscall.SIGKILL)
		if pid > 0 && (pid != pgid || errors.Is(err, syscall.ESRCH)) {
			if kErr := killProcessTree(pid); err == nil || errors.Is(err, syscall.ESRCH) {
				err = kErr
			}
		}
		return err
	}
	if pid > 0 {
		return killProcessTree(pid)
	}
	return nil
}

// waitWorkerAndSweep waits for the worker leader (cmd) to exit and ensures any
// surviving grandchildren remaining in its process group (-pgid) are killed.
// Using waitid(P_PID, pid, ..., WEXITED|WNOWAIT) holds the leader as an
// unreaped zombie until the -pgid SIGKILL completes, eliminating both PID/PGID
// reuse hazards and cmd.Wait pipe-drain hangs from leaked descendants holding
// inherited stdout/stderr descriptors.
func waitWorkerAndSweep(cmd *exec.Cmd, pid, pgid int) {
	waitWorkerAndSweepBeforeReap(cmd, pid, pgid, nil)
}

func init() {
	waitWorkerWithBeforeReap = waitWorkerAndSweepBeforeReap
}

func waitWorkerAndSweepBeforeReap(cmd *exec.Cmd, pid, pgid int, beforeReap func()) {
	if cmd == nil {
		return
	}
	waited := false
	if pid > 0 && pgid > 0 && pgid != syscall.Getpgrp() {
		const pPID = 1
		var siginfo [16]uint64 // 128 bytes: sizeof(siginfo_t) on Linux.
		flags := uintptr(syscall.WEXITED | syscall.WNOWAIT)
		for {
			_, _, errno := syscall.Syscall6(
				syscall.SYS_WAITID,
				pPID,
				uintptr(pid),
				uintptr(unsafe.Pointer(&siginfo[0])),
				flags,
				0,
				0,
			)
			if errno == syscall.EINTR {
				continue
			}
			waited = errno == 0
			break
		}
		if waited {
			_ = syscall.Kill(-pgid, syscall.SIGKILL)
			if beforeReap != nil {
				beforeReap()
			}
		}
	}
	_ = cmd.Wait()
	if !waited && beforeReap != nil {
		beforeReap()
	}
}

func killProcessTree(rootPID int) error {
	if rootPID <= 0 {
		return nil
	}
	selfPID := os.Getpid()
	visited := map[int]struct{}{rootPID: {}}
	queue := []int{rootPID}
	var order []int
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if cur > 0 && cur != selfPID {
			order = append(order, cur)
		}
		for _, child := range readProcChildren(cur) {
			if child <= 0 || child == selfPID {
				continue
			}
			if _, seen := visited[child]; !seen {
				visited[child] = struct{}{}
				queue = append(queue, child)
			}
		}
	}
	// Terminate children bottom-up, then rootPID, ignoring races where a
	// descendant already exited while reporting rootPID's kill error first.
	var rootErr error
	for i := len(order) - 1; i >= 0; i-- {
		p := order[i]
		if kErr := syscall.Kill(p, syscall.SIGKILL); p == rootPID {
			rootErr = kErr
		}
	}
	return rootErr
}

const (
	linuxATFDCWD    = -100
	direntReclenOff = int(unsafe.Offsetof(syscall.Dirent{}.Reclen))
	direntTypeOff   = int(unsafe.Offsetof(syscall.Dirent{}.Type))
	direntNameOff   = int(unsafe.Offsetof(syscall.Dirent{}.Name))
)

var (
	procRootPathNul = [...]byte{'/', 'p', 'r', 'o', 'c', 0}
	rssAnonPrefix   = []byte("RssAnon:")
	nlRssAnonPrefix = []byte("\nRssAnon:")
	procScratchPool = sync.Pool{New: func() any { return &procScratch{visited: make(map[int]struct{}, 16)} }}
)

type procScratch struct {
	dirBuf   [8192]byte
	readBuf  [4096]byte
	children []int
	queue    []int
	visited  map[int]struct{}
}

func putProcScratch(sc *procScratch) {
	if cap(sc.children) > 256 || cap(sc.queue) > 256 || len(sc.visited) > 256 {
		return
	}
	sc.children, sc.queue = sc.children[:0], sc.queue[:0]
	clear(sc.visited)
	procScratchPool.Put(sc)
}

func openAtNul(dirfd int, nulPath []byte, flags int) (int, error) {
	for {
		fd, _, errno := syscall.Syscall6(syscall.SYS_OPENAT, uintptr(dirfd), uintptr(unsafe.Pointer(&nulPath[0])), uintptr(flags|syscall.O_CLOEXEC), 0, 0, 0)
		if errno != syscall.EINTR {
			if errno != 0 {
				return -1, errno
			}
			return int(fd), nil
		}
	}
}

func openProcPID(pid int, suffix string, flags int) (int, error) {
	var pathBuf [64]byte
	b := strconv.AppendInt(append(pathBuf[:0], "/proc/"...), int64(pid), 10)
	return openAtNul(linuxATFDCWD, append(append(b, suffix...), 0), flags)
}

func readOnce(fd int, buf []byte) (int, error) {
	for {
		if n, err := syscall.Read(fd, buf); err != syscall.EINTR {
			return n, err
		}
	}
}

func readProcFD(fd int, buf []byte, total int, stopAtNL bool) ([]byte, bool) {
	var grown []byte
	for {
		if grown == nil && total == len(buf) {
			grown = append(make([]byte, 0, len(buf)*2), buf...)
		}
		dst := buf
		if grown == nil {
			dst = buf[total:]
		}
		n, err := readOnce(fd, dst)
		if err != nil {
			return nil, false
		}
		if grown != nil {
			if n == 0 {
				return grown, true
			}
			grown = append(grown, buf[:n]...)
		} else if total += n; n == 0 || (stopAtNL && total < len(buf) && buf[total-1] == '\n') {
			return buf[:total], true
		}
	}
}

func nextASCIIField(s string, i int) (string, int) {
	for i < len(s) && (s[i] == ' ' || (s[i] >= '\t' && s[i] <= '\r')) {
		i++
	}
	start := i
	for i < len(s) && !(s[i] == ' ' || (s[i] >= '\t' && s[i] <= '\r')) {
		i++
	}
	return s[start:i], i
}

func forEachProcNumericFile(dirFD int, dirBuf []byte, suffix string, fn func(pid, fd int)) {
	var relBuf [64]byte
	for {
		n, err := syscall.ReadDirent(dirFD, dirBuf)
		if err == syscall.EINTR {
			continue
		}
		if err != nil || n <= 0 {
			return
		}
		for off := 0; off+direntNameOff <= n; {
			reclen := int(binary.NativeEndian.Uint16(dirBuf[off+direntReclenOff:]))
			if reclen < direntNameOff || off+reclen > n {
				break
			}
			dt, raw := dirBuf[off+direntTypeOff], dirBuf[off+direntNameOff:off+reclen]
			off += reclen
			if dt != syscall.DT_DIR && dt != syscall.DT_UNKNOWN {
				continue
			}
			if nul := bytes.IndexByte(raw, 0); nul >= 0 {
				raw = raw[:nul]
			}
			if len(raw) == 0 || raw[0] < '0' || raw[0] > '9' || len(raw)+len(suffix)+1 > len(relBuf) {
				continue
			}
			if pid, err := strconv.Atoi(unsafe.String(unsafe.SliceData(raw), len(raw))); err == nil && pid > 0 {
				if fd, oErr := openAtNul(dirFD, append(append(append(relBuf[:0], raw...), suffix...), 0), syscall.O_RDONLY); oErr == nil {
					fn(pid, fd)
					_ = syscall.Close(fd)
				}
			}
		}
	}
}

// readProcessTreeAnonBytesWithGroup returns the summed private anonymous RSS
// (RssAnon) in bytes for rootPID and all reachable descendant processes discovered
// via /proc/<pid>/task/*/children (and optionally same-process-group scan).
// File-backed mmap pages such as shared .olean regions are excluded.
func readProcessTreeAnonBytesWithGroup(rootPID, pgid int, scanGroup bool) int64 {
	if rootPID <= 0 {
		return 0
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)

	sc.queue = append(sc.queue[:0], rootPID)
	sc.visited[rootPID] = struct{}{}
	var total int64
	hasRoot := false
	for head := 0; head < len(sc.queue); head++ {
		pid := sc.queue[head]
		if anon, ok := sc.readStatusAnon(pid); ok {
			hasRoot = hasRoot || pid == rootPID
			total += anon
		}
		sc.children = sc.appendChildren(sc.children[:0], pid)
		for _, child := range sc.children {
			if _, seen := sc.visited[child]; !seen && child > 0 {
				sc.visited[child] = struct{}{}
				sc.queue = append(sc.queue, child)
			}
		}
	}
	if scanGroup && pgid > 0 && hasRoot {
		sc.children = sc.appendGroupPIDs(sc.children[:0], pgid)
		for _, member := range sc.children {
			if _, seen := sc.visited[member]; !seen && member > 0 {
				sc.visited[member] = struct{}{}
				if anon, ok := sc.readStatusAnon(member); ok {
					total += anon
				}
			}
		}
	}
	return total
}

func readProcStatusAnonBytes(pid int) (int64, bool) {
	if pid <= 0 {
		return 0, false
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	return sc.readStatusAnon(pid)
}

func (sc *procScratch) readStatusAnon(pid int) (int64, bool) {
	fd, err := openProcPID(pid, "/status", syscall.O_RDONLY)
	if err != nil {
		return 0, false
	}
	defer syscall.Close(fd)
	return readProcStatusAnonFromFD(fd, sc.readBuf[:])
}

func parseRssAnonInBuf(data []byte, requireNL bool) (int64, bool) {
	start := 0
	if !bytes.HasPrefix(data, rssAnonPrefix) {
		idx := bytes.Index(data, nlRssAnonPrefix)
		if idx < 0 {
			return 0, false
		}
		start = idx + 1
	}
	rest := data[start:]
	if nl := bytes.IndexByte(rest, '\n'); nl >= 0 {
		rest = rest[:nl]
	} else if requireNL {
		return 0, false
	}
	return parseProcKBLine(unsafe.String(unsafe.SliceData(rest), len(rest))), true
}

func readProcStatusAnonFromFD(fd int, buf []byte) (int64, bool) {
	n, err := readOnce(fd, buf)
	if err != nil {
		return 0, false
	}
	if v, found := parseRssAnonInBuf(buf[:n], true); found {
		return v, true
	}
	if n == 0 {
		return 0, true
	}
	if data, ok := readProcFD(fd, buf, n, false); ok {
		v, _ := parseRssAnonInBuf(data, false)
		return v, true
	}
	return 0, false
}

func parseProcKBLine(line string) int64 {
	_, pos := nextASCIIField(line, 0)
	tok, _ := nextASCIIField(line, pos)
	if v, err := strconv.ParseInt(tok, 10, 64); err == nil && v >= 0 {
		return v * 1024
	}
	return 0
}

func readProcChildren(pid int) []int {
	if pid <= 0 {
		return nil
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	return sc.appendChildren(nil, pid)
}

func (sc *procScratch) appendChildren(dst []int, pid int) []int {
	taskFD, err := openProcPID(pid, "/task", syscall.O_RDONLY|syscall.O_DIRECTORY)
	if err != nil {
		return dst
	}
	defer syscall.Close(taskFD)
	forEachProcNumericFile(taskFD, sc.dirBuf[:], "/children", func(_ int, fd int) {
		if data, ok := readProcFD(fd, sc.readBuf[:], 0, false); ok && len(data) > 0 {
			s := unsafe.String(unsafe.SliceData(data), len(data))
			for pos := 0; pos < len(s); {
				var tok string
				if tok, pos = nextASCIIField(s, pos); tok == "" {
					break
				}
				if cp, pErr := strconv.Atoi(tok); pErr == nil && cp > 0 {
					dst = append(dst, cp)
				}
			}
		}
	})
	return dst
}

func readProcessGroupPIDs(pgid int) []int {
	if pgid <= 0 {
		return nil
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	return sc.appendGroupPIDs(nil, pgid)
}

func (sc *procScratch) appendGroupPIDs(dst []int, pgid int) []int {
	procFD, err := openAtNul(linuxATFDCWD, procRootPathNul[:], syscall.O_RDONLY|syscall.O_DIRECTORY)
	if err != nil {
		return dst
	}
	defer syscall.Close(procFD)
	forEachProcNumericFile(procFD, sc.dirBuf[:], "/stat", func(pid, fd int) {
		if raw, ok := readProcFD(fd, sc.readBuf[:], 0, true); ok {
			if pgrp, ok := parseProcStatPGRP(unsafe.String(unsafe.SliceData(raw), len(raw))); ok && pgrp == pgid {
				dst = append(dst, pid)
			}
		}
	})
	return dst
}

// parseProcStatPGRP extracts field 5 (pgrp) from Linux /proc/<pid>/stat,
// jumping past comm (`(...)`) safely even when the process name contains spaces or ')'.
func parseProcStatPGRP(statLine string) (int, bool) {
	closeParen := strings.LastIndexByte(statLine, ')')
	if closeParen < 0 || closeParen+2 >= len(statLine) {
		return 0, false
	}
	// Fields after ')': [0]=state, [1]=ppid, [2]=pgrp.
	_, pos := nextASCIIField(statLine, closeParen+1)
	_, pos = nextASCIIField(statLine, pos)
	tok, _ := nextASCIIField(statLine, pos)
	if pgrp, err := strconv.Atoi(tok); err == nil && pgrp > 0 {
		return pgrp, true
	}
	return 0, false
}
