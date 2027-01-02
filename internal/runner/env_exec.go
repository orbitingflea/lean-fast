package runner

import (
	"crypto/rand"
	"encoding/hex"
	"errors"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

var systemdBusEnvKeys = []string{"XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"}

func resolveExecutable(command, workDir, pathEnv string) (string, int, error) {
	if strings.ContainsRune(command, '/') {
		candidate := command
		if !filepath.IsAbs(candidate) {
			candidate = filepath.Join(workDir, candidate)
		}
		return checkCandidate(command, candidate, false)
	}

	if pathEnv == "" {
		return "", exitCodeNotFound, fmt.Errorf("executable %q not found: PATH is empty", command)
	}

	var firstPermErr error
	for _, dir := range filepath.SplitList(pathEnv) {
		if dir == "" {
			dir = workDir
		} else if !filepath.IsAbs(dir) {
			dir = filepath.Join(workDir, dir)
		}
		candidate := filepath.Join(dir, command)
		resolved, code, err := checkCandidate(candidate, candidate, true)
		if err == nil {
			return resolved, 0, nil
		}
		if code == exitCodeNoExec && firstPermErr == nil {
			firstPermErr = err
		}
	}
	if firstPermErr != nil {
		return "", exitCodeNoExec, firstPermErr
	}
	return "", exitCodeNotFound, fmt.Errorf("executable %q not found in PATH", command)
}

func checkCandidate(display, candidate string, skipDir bool) (string, int, error) {
	info, err := os.Stat(candidate)
	if err != nil {
		if errors.Is(err, os.ErrPermission) {
			return "", exitCodeNoExec, fmt.Errorf("executable %q not accessible: %w", display, err)
		}
		if skipDir || errors.Is(err, os.ErrNotExist) || errors.Is(err, syscall.ENOTDIR) {
			return "", exitCodeNotFound, fmt.Errorf("executable %q not found: %w", display, err)
		}
		return "", exitCodeNoExec, fmt.Errorf("executable %q: %w", display, err)
	}
	if info.IsDir() {
		if skipDir {
			return "", exitCodeNotFound, fmt.Errorf("%q is a directory", display)
		}
		return "", exitCodeNoExec, fmt.Errorf("executable %q is a directory", display)
	}
	if !info.Mode().IsRegular() {
		return "", exitCodeNoExec, fmt.Errorf("executable %q is not a regular file", display)
	}
	if err := checkExecutablePerm(candidate, info); err != nil {
		return "", exitCodeNoExec, fmt.Errorf("executable %q is not executable: %w", display, err)
	}
	abs, err := filepath.Abs(candidate)
	if err != nil {
		return candidate, 0, nil
	}
	return abs, 0, nil
}

func isSentinelActive(env []string) bool {
	prefix := SentinelEnvVar + "="
	for _, entry := range env {
		if !strings.HasPrefix(entry, prefix) {
			continue
		}
		trimmed := strings.TrimSpace(entry[len(prefix):])
		if trimmed != "" && trimmed != "0" {
			return true
		}
	}
	return false
}

func lookupEnv(env []string, key string) (string, bool) {
	found := false
	val := ""
	prefix := key + "="
	for _, entry := range env {
		if strings.HasPrefix(entry, prefix) {
			val = entry[len(prefix):]
			found = true
		}
	}
	return val, found
}

func buildChildEnv(baseEnv []string, extra map[string]string, cacheDir abstract.DirPath, exclusiveCacheLock bool) []string {
	kv := envSliceToMap(baseEnv)
	for k, v := range extra {
		kv[k] = v
	}
	kv[SentinelEnvVar] = "1"
	if exclusiveCacheLock {
		kv[ExecCacheEnvVar] = string(cacheDir)
	} else {
		delete(kv, ExecCacheEnvVar)
	}
	return formatSortedEnv(kv)
}

func envSliceToMap(env []string) map[string]string {
	kv := make(map[string]string, len(env))
	for _, entry := range env {
		eq := strings.IndexByte(entry, '=')
		if eq <= 0 {
			continue
		}
		kv[entry[:eq]] = entry[eq+1:]
	}
	return kv
}

func ensureSystemdEnv(env []string) []string {
	kv := envSliceToMap(env)
	for _, key := range systemdBusEnvKeys {
		if hostVal, ok := os.LookupEnv(key); ok && hostVal != "" {
			kv[key] = hostVal
		} else if cur := kv[key]; cur == "" {
			delete(kv, key)
		}
	}
	return formatSortedEnv(kv)
}

func buildScopedBusEnv(childEnv, systemdCtlEnv []string) ([]string, []string) {
	kv := envSliceToMap(childEnv)
	ctlKV := envSliceToMap(systemdCtlEnv)
	var setEnv []string
	for _, key := range systemdBusEnvKeys {
		ctlVal, hasCtl := ctlKV[key]
		if childVal, hasChild := kv[key]; hasChild && (!hasCtl || childVal != ctlVal) {
			setEnv = append(setEnv, key+"="+childVal)
		}
		if hasCtl {
			kv[key] = ctlVal
		} else {
			delete(kv, key)
		}
	}
	return formatSortedEnv(kv), setEnv
}

func formatSortedEnv(kv map[string]string) []string {
	out := make([]string, 0, len(kv))
	for _, k := range slices.Sorted(maps.Keys(kv)) {
		out = append(out, k+"="+kv[k])
	}
	return out
}

func setEnv(env []string, key, val string) []string {
	kv := envSliceToMap(env)
	kv[key] = val
	return formatSortedEnv(kv)
}

func makeScopeUnitName() string {
	var b [4]byte
	if _, err := rand.Read(b[:]); err != nil {
		return fmt.Sprintf("%s%d-%x.scope", scopeUnitPrefix, os.Getpid(), time.Now().UnixNano())
	}
	return fmt.Sprintf("%s%d-%s.scope", scopeUnitPrefix, os.Getpid(), hex.EncodeToString(b[:]))
}

func isValidScopeUnit(unit string) bool {
	if len(unit) <= len(".scope") || len(unit) > 255 || !strings.HasSuffix(unit, ".scope") {
		return false
	}
	if strings.HasPrefix(unit, "-") || strings.HasPrefix(unit, ".") || strings.Contains(unit, "..") {
		return false
	}
	for i := 0; i < len(unit); i++ {
		c := unit[i]
		switch {
		case c >= 'a' && c <= 'z', c >= 'A' && c <= 'Z', c >= '0' && c <= '9':
		case c == ':', c == '-', c == '_', c == '.', c == '@':
		default:
			return false
		}
	}
	return true
}
