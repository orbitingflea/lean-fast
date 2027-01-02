// Package tickets coordinates daemonless lean-fast checks and exclusive runs
// across processes via atomic flock ticket files under <cacheDir>/tickets/.
package tickets

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
)

const (
	// HostLimitsFile is the optional JSON config loaded from cacheDir.
	HostLimitsFile          = "host.json"
	EnvCacheDiskMiB         = "LEAN_FAST_CACHE_DISK_MIB"
	EnvTotalRamMiB          = "LEAN_FAST_TOTAL_RAM_MIB"
	EnvMaxConcurrent        = "LEAN_FAST_MAX_CONCURRENT"
	EnvDynamicRamMultiplier = "LEAN_FAST_DYNAMIC_RAM_MULTIPLIER"
	EnvDefaultExecRamMiB    = "LEAN_FAST_DEFAULT_EXEC_RAM_MIB"
	DefaultDynamicRamMult   = 2.0
	DefaultExecRamMiB       = abstract.MiB(4096)
	maxDynamicRamMultiplier = 100.0
	maxHostJSONBytes        = 1 << 20
)

// ErrInvalidInput marks invalid host.json, environment overrides, or arguments.
var ErrInvalidInput = errors.New("invalid input")

func invalidf(format string, a ...any) error {
	return fmt.Errorf("tickets: %w: %s", ErrInvalidInput, fmt.Sprintf(format, a...))
}

// HostConfig holds both the public HostLimits and internal host tuning loaded
// from <cacheDir>/host.json with environment variable fallbacks.
type HostConfig struct {
	Limits               abstract.HostLimits
	DynamicRamMultiplier float64
	DefaultExecRamMiB    abstract.MiB
}

// EffectiveDefaultExecRamMiB returns the default RAM cap for exec when no
// per-invocation MaxRamMiB is given: DefaultExecRamMiB (or explicit
// default_exec_ram_mib) clamped to MaxTotalRamMiB when bounded, or 0 when both
// are unset.
func EffectiveDefaultExecRamMiB(cfg HostConfig) abstract.MiB {
	if cfg.DefaultExecRamMiB > 0 {
		if cfg.Limits.MaxTotalRamMiB > 0 {
			return min(cfg.DefaultExecRamMiB, cfg.Limits.MaxTotalRamMiB)
		}
		return cfg.DefaultExecRamMiB
	}
	if cfg.Limits.MaxTotalRamMiB > 0 {
		return min(DefaultExecRamMiB, cfg.Limits.MaxTotalRamMiB)
	}
	return 0
}

// LoadHostConfig loads optional <cacheDir>/host.json with env var fallbacks
// without creating cacheDir or host.json. DynamicRamMultiplier defaults to
// DefaultDynamicRamMult (2.0); explicit 0 disables dynamic per-file sizing.
func LoadHostConfig(cacheDir string) (HostConfig, error) {
	if _, err := checkDir(cacheDir); err != nil {
		return HostConfig{}, err
	}
	raw, err := readHostJSON(filepath.Join(cacheDir, HostLimitsFile))
	if err != nil {
		return HostConfig{}, err
	}
	var vals [3]int64
	src := [3]strictInt{raw.MaxCacheDiskMiB, raw.MaxTotalRamMiB, raw.MaxConcurrentChecks}
	envs := [3]string{EnvCacheDiskMiB, EnvTotalRamMiB, EnvMaxConcurrent}
	for i := range 3 {
		if src[i].set {
			vals[i] = src[i].val
		} else if s, ok := os.LookupEnv(envs[i]); ok && s != "" {
			if vals[i], err = parseNonNegInt(strings.TrimSpace(s), envs[i]); err != nil {
				return HostConfig{}, err
			}
		}
	}
	if vals[2] > int64(math.MaxInt) {
		return HostConfig{}, invalidf("max_concurrent_checks %d overflows int", vals[2])
	}
	mult := DefaultDynamicRamMult
	if raw.DynamicRamMultiplier.set {
		mult = raw.DynamicRamMultiplier.val
	} else if s, ok := os.LookupEnv(EnvDynamicRamMultiplier); ok && s != "" {
		if mult, err = parseDynamicMultiplier(strings.TrimSpace(s), EnvDynamicRamMultiplier); err != nil {
			return HostConfig{}, err
		}
	}
	var defaultExecRam int64
	if raw.DefaultExecRamMiB.set {
		defaultExecRam = raw.DefaultExecRamMiB.val
	} else if s, ok := os.LookupEnv(EnvDefaultExecRamMiB); ok && s != "" {
		if defaultExecRam, err = parseNonNegInt(strings.TrimSpace(s), EnvDefaultExecRamMiB); err != nil {
			return HostConfig{}, err
		}
	}
	return HostConfig{
		Limits: abstract.HostLimits{
			MaxCacheDiskMiB:     abstract.MiB(vals[0]),
			MaxTotalRamMiB:      abstract.MiB(vals[1]),
			MaxConcurrentChecks: int(vals[2]),
		},
		DynamicRamMultiplier: mult,
		DefaultExecRamMiB:    abstract.MiB(defaultExecRam),
	}, nil
}

// LoadHostLimits loads optional <cacheDir>/host.json with env var fallbacks
// without creating cacheDir or host.json. A value of 0 means unlimited for all
// HostLimits fields; explicit fields in host.json override env values.
func LoadHostLimits(cacheDir string) (abstract.HostLimits, error) {
	cfg, err := LoadHostConfig(cacheDir)
	if err != nil {
		return abstract.HostLimits{}, err
	}
	return cfg.Limits, nil
}

func checkDir(dir string) (bool, error) {
	if strings.TrimSpace(dir) == "" {
		return false, invalidf("directory path is required")
	}
	clean := filepath.Clean(dir)
	fi, err := os.Stat(clean)
	if err == nil {
		if !fi.IsDir() {
			return false, invalidf("%q is not a directory", dir)
		}
		return true, nil
	}
	if lfi, lerr := os.Lstat(clean); lerr == nil && lfi.Mode()&os.ModeSymlink != 0 {
		return false, invalidf("%q is a bad symlink", dir)
	}
	if errors.Is(err, os.ErrNotExist) {
		return false, nil
	}
	return false, err
}

type strictInt struct {
	set bool
	val int64
}

func (n *strictInt) UnmarshalJSON(b []byte) error {
	if n.set {
		return invalidf("duplicate key in %s", HostLimitsFile)
	}
	v, err := parseNonNegInt(string(bytes.TrimSpace(b)), HostLimitsFile+" field")
	if err != nil {
		return err
	}
	n.set, n.val = true, v
	return nil
}

func parseNonNegInt(s, label string) (int64, error) {
	if s == "" || s[0] == '-' || s[0] == '+' {
		return 0, invalidf("%s must be a non-negative integer, got %q", label, s)
	}
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil {
		return 0, invalidf("%s must be a non-negative integer, got %q", label, s)
	}
	return v, nil
}

type strictMultiplier struct {
	set bool
	val float64
}

func (m *strictMultiplier) UnmarshalJSON(b []byte) error {
	if m.set {
		return invalidf("duplicate key in %s", HostLimitsFile)
	}
	v, err := parseDynamicMultiplier(string(bytes.TrimSpace(b)), "dynamic_ram_multiplier")
	if err != nil {
		return err
	}
	m.set, m.val = true, v
	return nil
}

func parseDynamicMultiplier(s, label string) (float64, error) {
	if !isStrictNonNegDecimal(s) {
		return 0, invalidf("%s must be 0 or a finite decimal in [1, %.0f], got %q", label, maxDynamicRamMultiplier, s)
	}
	v, err := strconv.ParseFloat(s, 64)
	if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, invalidf("%s must be 0 or a finite decimal in [1, %.0f], got %q", label, maxDynamicRamMultiplier, s)
	}
	if v == 0 {
		for i := 0; i < len(s); i++ {
			if s[i] != '0' && s[i] != '.' {
				return 0, invalidf("%s must be 0 or a finite decimal in [1, %.0f], got %q", label, maxDynamicRamMultiplier, s)
			}
		}
		return 0, nil
	}
	if v < 1 || v > maxDynamicRamMultiplier {
		return 0, invalidf("%s must be 0 or a finite decimal in [1, %.0f], got %q", label, maxDynamicRamMultiplier, s)
	}
	return v, nil
}

// isStrictNonNegDecimal matches ^(0|[1-9][0-9]*)(\.[0-9]+)?$.
func isStrictNonNegDecimal(s string) bool {
	if s == "" {
		return false
	}
	intPart, fracPart, hasDot := strings.Cut(s, ".")
	if intPart == "" {
		return false
	}
	if len(intPart) > 1 && intPart[0] == '0' {
		return false
	}
	for i := 0; i < len(intPart); i++ {
		if intPart[i] < '0' || intPart[i] > '9' {
			return false
		}
	}
	if hasDot {
		if fracPart == "" {
			return false
		}
		for i := 0; i < len(fracPart); i++ {
			if fracPart[i] < '0' || fracPart[i] > '9' {
				return false
			}
		}
	}
	return true
}

type rawHostLimits struct {
	MaxCacheDiskMiB      strictInt        `json:"max_cache_disk_mib"`
	MaxTotalRamMiB       strictInt        `json:"max_total_ram_mib"`
	MaxConcurrentChecks  strictInt        `json:"max_concurrent_checks"`
	DynamicRamMultiplier strictMultiplier `json:"dynamic_ram_multiplier"`
	DefaultExecRamMiB    strictInt        `json:"default_exec_ram_mib"`
}

func readHostJSON(path string) (rawHostLimits, error) {
	lfi, err := os.Lstat(path)
	if errors.Is(err, os.ErrNotExist) {
		return rawHostLimits{}, nil
	}
	if err != nil {
		return rawHostLimits{}, fmt.Errorf("tickets: stat %s: %w", HostLimitsFile, err)
	}
	if lfi.Mode()&os.ModeSymlink != 0 {
		sfi, serr := os.Stat(path)
		if serr != nil || !sfi.Mode().IsRegular() {
			return rawHostLimits{}, invalidf("%s is a bad symlink", HostLimitsFile)
		}
	} else if !lfi.Mode().IsRegular() {
		return rawHostLimits{}, invalidf("%s must be a regular file", HostLimitsFile)
	}
	f, err := os.Open(path)
	if err != nil {
		return rawHostLimits{}, fmt.Errorf("tickets: open %s: %w", HostLimitsFile, err)
	}
	defer f.Close()
	if fi, serr := f.Stat(); serr != nil {
		return rawHostLimits{}, fmt.Errorf("tickets: stat %s: %w", HostLimitsFile, serr)
	} else if !fi.Mode().IsRegular() {
		return rawHostLimits{}, invalidf("%s must be a regular file", HostLimitsFile)
	}
	data, err := io.ReadAll(io.LimitReader(f, maxHostJSONBytes+1))
	if err != nil {
		return rawHostLimits{}, fmt.Errorf("tickets: read %s: %w", HostLimitsFile, err)
	}
	trimmed := bytes.TrimSpace(data)
	if len(data) > maxHostJSONBytes || len(trimmed) == 0 || trimmed[0] != '{' {
		return rawHostLimits{}, invalidf("%s must be a JSON object <= %d bytes", HostLimitsFile, maxHostJSONBytes)
	}
	dec := json.NewDecoder(bytes.NewReader(trimmed))
	dec.DisallowUnknownFields()
	var raw rawHostLimits
	if err := dec.Decode(&raw); err != nil {
		if errors.Is(err, ErrInvalidInput) {
			return rawHostLimits{}, err
		}
		return rawHostLimits{}, invalidf("invalid %s: %v", HostLimitsFile, err)
	}
	var extra any
	if err := dec.Decode(&extra); err != io.EOF {
		return rawHostLimits{}, invalidf("unexpected trailing content in %s", HostLimitsFile)
	}
	return raw, nil
}
