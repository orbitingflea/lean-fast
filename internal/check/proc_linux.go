//go:build linux

package check

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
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
	if cmd == nil {
		return
	}
	if pid > 0 && pgid > 0 && pgid != syscall.Getpgrp() {
		const pPID = 1
		var siginfo [16]uint64 // 128 bytes: sizeof(siginfo_t) on Linux.
		flags := uintptr(syscall.WEXITED | syscall.WNOWAIT)
		waited := false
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
		}
	}
	_ = cmd.Wait()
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

// readProcessTreeAnonBytesWithGroup returns the summed private anonymous RSS
// (RssAnon) in bytes for rootPID and all reachable descendant processes discovered
// via /proc/<pid>/task/*/children (and optionally same-process-group scan).
// File-backed mmap pages such as shared .olean regions are excluded.
func readProcessTreeAnonBytesWithGroup(rootPID, pgid int, scanGroup bool) int64 {
	if rootPID <= 0 {
		return 0
	}
	visited := make(map[int]struct{}, 8)
	queue := []int{rootPID}
	visited[rootPID] = struct{}{}

	var total int64
	hasRoot := false
	for len(queue) > 0 {
		pid := queue[0]
		queue = queue[1:]
		anon, ok := readProcStatusAnonBytes(pid)
		if ok {
			if pid == rootPID {
				hasRoot = true
			}
			total += anon
		}
		for _, child := range readProcChildren(pid) {
			if _, seen := visited[child]; !seen && child > 0 {
				visited[child] = struct{}{}
				queue = append(queue, child)
			}
		}
	}

	// Include any reparented member that stayed inside the same process group.
	if scanGroup && pgid > 0 && hasRoot {
		for _, member := range readProcessGroupPIDs(pgid) {
			if _, seen := visited[member]; seen || member <= 0 {
				continue
			}
			visited[member] = struct{}{}
			if anon, ok := readProcStatusAnonBytes(member); ok {
				total += anon
			}
		}
	}
	return total
}

func readProcStatusAnonBytes(pid int) (int64, bool) {
	if pid <= 0 {
		return 0, false
	}
	data, err := os.ReadFile(fmt.Sprintf("/proc/%d/status", pid))
	if err != nil {
		return 0, false
	}
	for _, line := range strings.Split(string(data), "\n") {
		if strings.HasPrefix(line, "RssAnon:") {
			return parseProcKBLine(line), true
		}
	}
	return 0, true
}

func parseProcKBLine(line string) int64 {
	fields := strings.Fields(line)
	if len(fields) < 2 {
		return 0
	}
	v, err := strconv.ParseInt(fields[1], 10, 64)
	if err != nil || v < 0 {
		return 0
	}
	return v * 1024
}

func readProcChildren(pid int) []int {
	pattern := filepath.Join("/proc", strconv.Itoa(pid), "task", "*", "children")
	matches, err := filepath.Glob(pattern)
	if err != nil || len(matches) == 0 {
		return nil
	}
	var out []int
	for _, p := range matches {
		data, rErr := os.ReadFile(p)
		if rErr != nil || len(data) == 0 {
			continue
		}
		for _, tok := range strings.Fields(string(data)) {
			if cp, pErr := strconv.Atoi(tok); pErr == nil && cp > 0 {
				out = append(out, cp)
			}
		}
	}
	return out
}

func readProcessGroupPIDs(pgid int) []int {
	if pgid <= 0 {
		return nil
	}
	ents, err := os.ReadDir("/proc")
	if err != nil {
		return nil
	}
	var out []int
	for _, ent := range ents {
		if !ent.IsDir() {
			continue
		}
		pid, err := strconv.Atoi(ent.Name())
		if err != nil || pid <= 0 {
			continue
		}
		raw, rErr := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
		if rErr != nil {
			continue
		}
		if pgrp, ok := parseProcStatPGRP(string(raw)); ok && pgrp == pgid {
			out = append(out, pid)
		}
	}
	return out
}

// parseProcStatPGRP extracts field 5 (pgrp) from Linux /proc/<pid>/stat,
// jumping past comm (`(...)`) safely even when the process name contains spaces or ')'.
func parseProcStatPGRP(statLine string) (int, bool) {
	closeParen := strings.LastIndexByte(statLine, ')')
	if closeParen < 0 || closeParen+2 >= len(statLine) {
		return 0, false
	}
	fields := strings.Fields(statLine[closeParen+1:])
	// fields[0]=state, fields[1]=ppid, fields[2]=pgrp.
	if len(fields) < 3 {
		return 0, false
	}
	pgrp, err := strconv.Atoi(fields[2])
	if err != nil || pgrp <= 0 {
		return 0, false
	}
	return pgrp, true
}
