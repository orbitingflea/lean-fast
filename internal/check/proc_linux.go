//go:build linux

package check

import (
	"bytes"
	"encoding/binary"
	"errors"
	"os"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"unsafe"
)

// killPGID terminates root pid's Linux /proc descendant tree and, when pgid > 0
// differs from the caller's process group, sweeps process group -pgid.
func killPGID(pgid, pid int) error {
	var treeErr error
	if pid > 0 {
		treeErr = killProcessTree(pid)
	}
	if pgid > 0 && pgid != syscall.Getpgrp() {
		pgErr := syscall.Kill(-pgid, syscall.SIGKILL)
		if pid <= 0 || errors.Is(treeErr, syscall.ESRCH) {
			return pgErr
		}
		if treeErr == nil && pgErr != nil && !errors.Is(pgErr, syscall.ESRCH) {
			return pgErr
		}
	}
	return treeErr
}

const maxPidfdDepth = 16

var (
	pidfdOpenFn        = pidfdOpen
	pidfdSendSignalFn  = pidfdSendSignal
	pidfdCloseFn       = syscall.Close
	killPIDFn          = syscall.Kill
	readProcChildrenFn = readProcChildrenChecked
	devNullPathNul     = [...]byte{'/', 'd', 'e', 'v', '/', 'n', 'u', 'l', 'l', 0}
	emergencyFDMu      sync.RWMutex
	emergencyFDs       = [2]int{-1, -1}
)

func init() {
	emergencyFDMu.Lock()
	refillEmergencyFDsLocked()
	emergencyFDMu.Unlock()
}

func refillEmergencyFDsLocked() {
	for i := range emergencyFDs {
		if emergencyFDs[i] < 0 {
			if fd, err := openAtNul(linuxATFDCWD, devNullPathNul[:], syscall.O_RDONLY); err == nil {
				emergencyFDs[i] = fd
			}
		}
	}
}

func acquireEmergencyFDs() func() {
	emergencyFDMu.Lock()
	for i := range emergencyFDs {
		if emergencyFDs[i] >= 0 {
			_ = syscall.Close(emergencyFDs[i])
			emergencyFDs[i] = -1
		}
	}
	return func() {
		refillEmergencyFDsLocked()
		emergencyFDMu.Unlock()
	}
}

func isFDErr(err error) bool {
	return errors.Is(err, syscall.EMFILE) || errors.Is(err, syscall.ENFILE)
}

func isPidfdFallbackErr(err error) bool {
	return errors.Is(err, syscall.ENOSYS) ||
		errors.Is(err, syscall.EPERM) ||
		isFDErr(err)
}

func killProcessTree(rootPID int) error {
	selfPID := os.Getpid()
	if rootPID <= 0 || rootPID == selfPID {
		return nil
	}
	emergencyFDMu.RLock()
	rootFD, err := pidfdOpenFn(rootPID)
	if err != nil {
		emergencyFDMu.RUnlock()
		if isPidfdFallbackErr(err) {
			return killProcessTreeProc(rootPID, selfPID, -1, false, isFDErr(err))
		}
		return err
	}
	defer func() { _ = pidfdCloseFn(rootFD) }()
	if err := pidfdSendSignalFn(rootFD, 0); err != nil {
		emergencyFDMu.RUnlock()
		if errors.Is(err, syscall.ENOSYS) || errors.Is(err, syscall.EPERM) {
			return killProcessTreeProc(rootPID, selfPID, rootFD, false, false)
		}
		return err
	}
	visited := map[int]struct{}{rootPID: {}}
	err, fallback, fdFallback := killSubtreePidfd(rootPID, rootFD, 0, selfPID, visited)
	emergencyFDMu.RUnlock()
	if fallback {
		return preferErr(err, killProcessTreeProc(rootPID, selfPID, rootFD, true, fdFallback))
	}
	return err
}

func killSubtreePidfd(curPID, curFD, depth, selfPID int, visited map[int]struct{}) (error, bool, bool) {
	if err := pidfdSendSignalFn(curFD, 0); err != nil {
		if errors.Is(err, syscall.ENOSYS) || errors.Is(err, syscall.EPERM) {
			return nil, true, false
		}
		return err, false, false
	}
	children, rErr := readProcChildrenFn(curPID)
	if rErr != nil {
		return nil, true, isFDErr(rErr)
	}
	var firstErr error
	for _, child := range children {
		if child <= 0 || child == selfPID {
			continue
		}
		if _, seen := visited[child]; seen {
			continue
		}
		if depth >= maxPidfdDepth {
			if err := pidfdSendSignalFn(curFD, 0); err != nil {
				if errors.Is(err, syscall.ENOSYS) || errors.Is(err, syscall.EPERM) {
					return firstErr, true, false
				}
				break
			}
			if sErr := killSubtreeProcVerified(child, curPID, selfPID, visited, true); sErr != nil {
				if isFDErr(sErr) {
					return firstErr, true, true
				}
				if !errors.Is(sErr, syscall.ESRCH) && firstErr == nil {
					firstErr = sErr
				}
			}
			continue
		}
		childFD, cErr := pidfdOpenFn(child)
		if cErr != nil {
			if isPidfdFallbackErr(cErr) {
				return firstErr, true, isFDErr(cErr)
			}
			if !errors.Is(cErr, syscall.ESRCH) && firstErr == nil {
				firstErr = cErr
			}
			continue
		}
		ppid, _, ok, statErr := readProcStatPPIDAndStart(child)
		if statErr != nil {
			_ = pidfdCloseFn(childFD)
			return firstErr, true, isFDErr(statErr)
		}
		probeErr := pidfdSendSignalFn(curFD, 0)
		if errors.Is(probeErr, syscall.ENOSYS) || errors.Is(probeErr, syscall.EPERM) {
			_ = pidfdCloseFn(childFD)
			return firstErr, true, false
		}
		if !ok || ppid != curPID || probeErr != nil {
			_ = pidfdCloseFn(childFD)
			continue
		}
		visited[child] = struct{}{}
		subErr, fb, subFD := killSubtreePidfd(child, childFD, depth+1, selfPID, visited)
		_ = pidfdCloseFn(childFD)
		if subErr != nil && !errors.Is(subErr, syscall.ESRCH) && firstErr == nil {
			firstErr = subErr
		}
		if fb {
			return firstErr, true, subFD
		}
	}
	kErr := pidfdSendSignalFn(curFD, syscall.SIGKILL)
	if errors.Is(kErr, syscall.ENOSYS) || errors.Is(kErr, syscall.EPERM) {
		return firstErr, true, false
	}
	if kErr != nil {
		if errors.Is(kErr, syscall.ESRCH) {
			return preferErr(firstErr, kErr), false, false
		}
		return kErr, false, false
	}
	return firstErr, false, false
}

func readPidfdPID(fd int) (int, error) {
	var pathBuf [48]byte
	b := strconv.AppendInt(append(pathBuf[:0], "/proc/self/fdinfo/"...), int64(fd), 10)
	infoFD, err := openAtNul(linuxATFDCWD, append(b, 0), syscall.O_RDONLY)
	if err != nil {
		return 0, err
	}
	defer syscall.Close(infoFD)
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	data, ok := readProcFD(infoFD, sc.readBuf[:], 0, false)
	if !ok {
		return 0, syscall.EIO
	}
	s := unsafe.String(unsafe.SliceData(data), len(data))
	for len(s) > 0 {
		line := s
		if nl := strings.IndexByte(s, '\n'); nl >= 0 {
			line = s[:nl]
			s = s[nl+1:]
		} else {
			s = ""
		}
		if strings.HasPrefix(line, "Pid:") {
			tok, _ := nextASCIIField(line, len("Pid:"))
			pid, pErr := strconv.Atoi(tok)
			if pErr != nil {
				return 0, pErr
			}
			return pid, nil
		}
	}
	return 0, syscall.EINVAL
}

func pidfdMatchesPID(rootFD, rootPID int, canSignal bool) (bool, error) {
	if canSignal {
		err := pidfdSendSignalFn(rootFD, 0)
		if err == nil {
			return true, nil
		}
		if errors.Is(err, syscall.ESRCH) {
			return false, nil
		}
		if !errors.Is(err, syscall.ENOSYS) && !errors.Is(err, syscall.EPERM) {
			return false, err
		}
	}
	pid, err := readPidfdPID(rootFD)
	if err != nil {
		return false, err
	}
	return pid == rootPID, nil
}

func preferErr(primary, fallback error) error {
	if primary != nil {
		return primary
	}
	return fallback
}

func killProcessTreeProc(rootPID, selfPID, rootFD int, canSignalRootFD, useEmergency bool) error {
	err := killProcessTreeProcOnce(rootPID, selfPID, rootFD, canSignalRootFD, useEmergency)
	if !useEmergency && isFDErr(err) {
		return killProcessTreeProcOnce(rootPID, selfPID, rootFD, canSignalRootFD, true)
	}
	return err
}

func killProcessTreeProcOnce(rootPID, selfPID, rootFD int, canSignalRootFD, useEmergency bool) error {
	if useEmergency {
		release := acquireEmergencyFDs()
		defer release()
	} else {
		emergencyFDMu.RLock()
		defer emergencyFDMu.RUnlock()
	}

	_, rootStart, ok, statErr := readProcStatPPIDAndStart(rootPID)
	if statErr != nil {
		if !useEmergency && isFDErr(statErr) {
			return statErr
		}
		if rootFD >= 0 && canSignalRootFD {
			if kErr := pidfdSendSignalFn(rootFD, syscall.SIGKILL); kErr != nil && !errors.Is(kErr, syscall.ESRCH) {
				return kErr
			}
		}
		return statErr
	}
	if !ok {
		return syscall.ESRCH
	}
	if rootFD >= 0 {
		alive, aliveErr := pidfdMatchesPID(rootFD, rootPID, canSignalRootFD)
		if aliveErr != nil {
			if !useEmergency && isFDErr(aliveErr) {
				return aliveErr
			}
			if canSignalRootFD {
				_ = pidfdSendSignalFn(rootFD, syscall.SIGKILL)
			}
			return aliveErr
		}
		if !alive {
			return syscall.ESRCH
		}
	}

	visited := map[int]struct{}{rootPID: {}}
	childErr := killChildrenProc(rootPID, rootStart, selfPID, visited, !useEmergency)
	if !useEmergency && isFDErr(childErr) {
		return childErr
	}

	if rootFD >= 0 && canSignalRootFD {
		kErr := pidfdSendSignalFn(rootFD, syscall.SIGKILL)
		if kErr == nil {
			return childErr
		}
		if !errors.Is(kErr, syscall.ENOSYS) && !errors.Is(kErr, syscall.EPERM) {
			if errors.Is(kErr, syscall.ESRCH) {
				return preferErr(childErr, kErr)
			}
			return kErr
		}
	}

	if _, curStart, ok, sErr := readProcStatPPIDAndStart(rootPID); sErr != nil {
		if !useEmergency && isFDErr(sErr) {
			return sErr
		}
		return preferErr(childErr, sErr)
	} else if !ok || curStart != rootStart {
		return preferErr(childErr, syscall.ESRCH)
	}
	if rootFD >= 0 {
		alive, aliveErr := pidfdMatchesPID(rootFD, rootPID, false)
		if aliveErr != nil {
			if !useEmergency && isFDErr(aliveErr) {
				return aliveErr
			}
			return preferErr(childErr, aliveErr)
		}
		if !alive {
			return preferErr(childErr, syscall.ESRCH)
		}
	}
	if kErr := killPIDFn(rootPID, syscall.SIGKILL); kErr != nil {
		if errors.Is(kErr, syscall.ESRCH) {
			return preferErr(childErr, kErr)
		}
		return kErr
	}
	return childErr
}

func killChildrenProc(parentPID int, parentStart uint64, selfPID int, visited map[int]struct{}, deferOnFDErr bool) error {
	children, firstErr := readProcChildrenFn(parentPID)
	if deferOnFDErr && isFDErr(firstErr) {
		return firstErr
	}
	for _, child := range children {
		if child <= 0 || child == selfPID {
			continue
		}
		if _, seen := visited[child]; seen {
			continue
		}
		_, curStart, ok, statErr := readProcStatPPIDAndStart(parentPID)
		if statErr != nil {
			if deferOnFDErr && isFDErr(statErr) {
				return statErr
			}
			if firstErr == nil {
				firstErr = statErr
			}
		}
		if !ok || curStart != parentStart {
			return firstErr
		}
		if err := killSubtreeProcVerified(child, parentPID, selfPID, visited, deferOnFDErr); err != nil {
			if deferOnFDErr && isFDErr(err) {
				return err
			}
			if firstErr == nil {
				firstErr = err
			}
		}
	}
	return firstErr
}

func killSubtreeProcVerified(pid, expectedPPID, selfPID int, visited map[int]struct{}, deferOnFDErr bool) error {
	ppid, startTime, ok, statErr := readProcStatPPIDAndStart(pid)
	if statErr != nil {
		return statErr
	}
	if !ok || ppid != expectedPPID {
		return nil
	}
	visited[pid] = struct{}{}
	firstErr := killChildrenProc(pid, startTime, selfPID, visited, deferOnFDErr)
	if deferOnFDErr && isFDErr(firstErr) {
		return firstErr
	}
	curPPID, curStart, ok, sErr := readProcStatPPIDAndStart(pid)
	if sErr != nil {
		if deferOnFDErr && isFDErr(sErr) {
			return sErr
		}
		if firstErr == nil {
			firstErr = sErr
		}
	}
	if !ok || curPPID != expectedPPID || curStart != startTime {
		return firstErr
	}
	if kErr := killPIDFn(pid, syscall.SIGKILL); kErr != nil && !errors.Is(kErr, syscall.ESRCH) && firstErr == nil {
		firstErr = kErr
	}
	return firstErr
}

func pidfdOpen(pid int) (int, error) {
	for {
		fd, _, errno := syscall.Syscall(linuxSysPidfdOpen, uintptr(pid), 0, 0)
		if errno == syscall.EINTR {
			continue
		}
		if errno != 0 {
			return -1, errno
		}
		return int(fd), nil
	}
}

func pidfdSendSignal(fd int, sig syscall.Signal) error {
	for {
		_, _, errno := syscall.Syscall6(linuxSysPidfdSendSignal, uintptr(fd), uintptr(sig), 0, 0, 0, 0)
		if errno == syscall.EINTR {
			continue
		}
		if errno != 0 {
			return errno
		}
		return nil
	}
}

const (
	linuxATFDCWD            = -100
	linuxSysPidfdSendSignal = 424
	linuxSysPidfdOpen       = 434
	direntReclenOff         = int(unsafe.Offsetof(syscall.Dirent{}.Reclen))
	direntTypeOff           = int(unsafe.Offsetof(syscall.Dirent{}.Type))
	direntNameOff           = int(unsafe.Offsetof(syscall.Dirent{}.Name))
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
	tids     []int
	queue    []int
	visited  map[int]struct{}
}

func putProcScratch(sc *procScratch) {
	if cap(sc.children) > 256 || cap(sc.tids) > 256 || cap(sc.queue) > 256 || len(sc.visited) > 256 {
		return
	}
	sc.children, sc.tids, sc.queue = sc.children[:0], sc.tids[:0], sc.queue[:0]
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

func forEachNumericDirEntry(dirFD int, dirBuf []byte, fn func(id int, raw []byte) error) error {
	for {
		n, err := syscall.ReadDirent(dirFD, dirBuf)
		if err == syscall.EINTR {
			continue
		}
		if err != nil || n <= 0 {
			return nil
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
			if len(raw) == 0 || raw[0] < '0' || raw[0] > '9' {
				continue
			}
			if id, err := strconv.Atoi(unsafe.String(unsafe.SliceData(raw), len(raw))); err == nil && id > 0 {
				if err := fn(id, raw); err != nil {
					return err
				}
			}
		}
	}
}

func forEachProcNumericFile(dirFD int, dirBuf []byte, suffix string, fn func(pid, fd int)) error {
	var relBuf [64]byte
	return forEachNumericDirEntry(dirFD, dirBuf, func(pid int, raw []byte) error {
		if len(raw)+len(suffix)+1 > len(relBuf) {
			return nil
		}
		fd, oErr := openAtNul(dirFD, append(append(append(relBuf[:0], raw...), suffix...), 0), syscall.O_RDONLY)
		if oErr == nil {
			fn(pid, fd)
			_ = syscall.Close(fd)
		} else if isFDErr(oErr) {
			return oErr
		}
		return nil
	})
}

// readProcessTreeAnonBytesWithGroup returns the summed private anonymous RSS
// (RssAnon) in bytes for rootPID and all reachable descendant processes discovered
// via /proc/<pid>/task/*/children (and optionally same-process-group scan).
// File-backed mmap pages such as shared .olean regions are excluded.
func readProcessTreeAnonBytesWithGroup(rootPID, pgid int, scanGroup bool) int64 {
	if rootPID <= 0 {
		return 0
	}
	emergencyFDMu.RLock()
	defer emergencyFDMu.RUnlock()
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
		sc.children, _ = sc.appendChildren(sc.children[:0], pid)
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
	children, _ := readProcChildrenChecked(pid)
	return children
}

func readProcChildrenChecked(pid int) ([]int, error) {
	if pid <= 0 {
		return nil, nil
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	return sc.appendChildren(nil, pid)
}

func (sc *procScratch) appendChildren(dst []int, pid int) ([]int, error) {
	taskFD, err := openProcPID(pid, "/task", syscall.O_RDONLY|syscall.O_DIRECTORY)
	if err != nil {
		if isFDErr(err) {
			return dst, err
		}
		return dst, nil
	}
	sc.tids = sc.tids[:0]
	_ = forEachNumericDirEntry(taskFD, sc.dirBuf[:], func(tid int, _ []byte) error {
		sc.tids = append(sc.tids, tid)
		return nil
	})
	_ = syscall.Close(taskFD)

	var pathBuf [80]byte
	prefix := strconv.AppendInt(append(pathBuf[:0], "/proc/"...), int64(pid), 10)
	prefix = append(prefix, "/task/"...)
	for _, tid := range sc.tids {
		b := strconv.AppendInt(prefix, int64(tid), 10)
		fd, oErr := openAtNul(linuxATFDCWD, append(append(b, "/children"...), 0), syscall.O_RDONLY)
		if oErr != nil {
			if isFDErr(oErr) {
				return dst, oErr
			}
			continue
		}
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
		_ = syscall.Close(fd)
	}
	return dst, nil
}

func (sc *procScratch) appendGroupPIDs(dst []int, pgid int) []int {
	procFD, err := openAtNul(linuxATFDCWD, procRootPathNul[:], syscall.O_RDONLY|syscall.O_DIRECTORY)
	if err != nil {
		return dst
	}
	defer syscall.Close(procFD)
	_ = forEachProcNumericFile(procFD, sc.dirBuf[:], "/stat", func(pid, fd int) {
		if raw, ok := readProcFD(fd, sc.readBuf[:], 0, true); ok {
			if pgrp, ok := parseProcStatID(unsafe.String(unsafe.SliceData(raw), len(raw)), procStatFieldPGRP); ok && pgrp == pgid {
				dst = append(dst, pid)
			}
		}
	})
	return dst
}

const (
	procStatFieldPPID      = 1
	procStatFieldPGRP      = 2
	procStatFieldStartTime = 19
)

func readProcStatPPIDAndStart(pid int) (ppid int, startTime uint64, ok bool, fdErr error) {
	if pid <= 0 {
		return 0, 0, false, nil
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	fd, err := openProcPID(pid, "/stat", syscall.O_RDONLY)
	if err != nil {
		if errors.Is(err, syscall.EMFILE) || errors.Is(err, syscall.ENFILE) {
			return 0, 0, false, err
		}
		return 0, 0, false, nil
	}
	defer syscall.Close(fd)
	raw, ok := readProcFD(fd, sc.readBuf[:], 0, true)
	if !ok {
		return 0, 0, false, nil
	}
	s := unsafe.String(unsafe.SliceData(raw), len(raw))
	ppid, ok = parseProcStatID(s, procStatFieldPPID)
	if !ok {
		return 0, 0, false, nil
	}
	tok, ok := parseProcStatToken(s, procStatFieldStartTime)
	if !ok {
		return 0, 0, false, nil
	}
	startTime, err = strconv.ParseUint(tok, 10, 64)
	if err != nil {
		return 0, 0, false, nil
	}
	return ppid, startTime, true, nil
}

// parseProcStatToken extracts the 0-based field after comm (`(...)`) from Linux
// /proc/<pid>/stat (0=state, 1=ppid, 2=pgrp, 19=starttime), jumping past comm
// safely even when the process name contains spaces or ')'.
func parseProcStatToken(statLine string, fieldIdx int) (string, bool) {
	closeParen := strings.LastIndexByte(statLine, ')')
	if closeParen < 0 || closeParen+2 >= len(statLine) {
		return "", false
	}
	pos := closeParen + 1
	var tok string
	for i := 0; i <= fieldIdx; i++ {
		tok, pos = nextASCIIField(statLine, pos)
		if tok == "" {
			return "", false
		}
	}
	return tok, true
}

func parseProcStatID(statLine string, fieldIdx int) (int, bool) {
	tok, ok := parseProcStatToken(statLine, fieldIdx)
	if !ok {
		return 0, false
	}
	v, err := strconv.Atoi(tok)
	if err != nil || v <= 0 {
		return 0, false
	}
	return v, true
}
