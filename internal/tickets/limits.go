// Package tickets coordinates daemonless lean-fast checks and exclusive runs
// across processes via atomic flock ticket files under <cacheDir>/tickets/.
package tickets

import (
	"context"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/rattlepolicy"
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

	hasEffectiveDefaultExec bool
	effectiveDefaultExec    abstract.MiB
	loadedDefaultExec       abstract.MiB
	loadedMaxTotalRam       abstract.MiB
}

// EffectiveDefaultExecRamMiB returns the default RAM cap for exec when no
// per-invocation MaxRamMiB is given: DefaultExecRamMiB (or explicit
// default_exec_ram_mib) clamped to MaxTotalRamMiB when bounded, or 0 when both
// are unset.
func EffectiveDefaultExecRamMiB(cfg HostConfig) (abstract.MiB, error) {
	if cfg.hasEffectiveDefaultExec &&
		cfg.DefaultExecRamMiB == cfg.loadedDefaultExec &&
		cfg.Limits.MaxTotalRamMiB == cfg.loadedMaxTotalRam {
		return cfg.effectiveDefaultExec, nil
	}
	var v int64
	if err := rattlepolicy.QueryOK(context.Background(), fmt.Sprintf("HE %d %d", cfg.DefaultExecRamMiB, cfg.Limits.MaxTotalRamMiB), &v); err != nil {
		return 0, err
	}
	return abstract.MiB(v), nil
}

// LoadHostConfig loads optional <cacheDir>/host.json with env var fallbacks
// without creating cacheDir or host.json. DynamicRamMultiplier defaults to
// DefaultDynamicRamMult (2.0); explicit 0 disables dynamic per-file sizing.
func LoadHostConfig(cacheDir string) (HostConfig, error) {
	return LoadHostConfigContext(context.Background(), cacheDir)
}

// LoadHostConfigContext is LoadHostConfig bounded by ctx.
func LoadHostConfigContext(ctx context.Context, cacheDir string) (HostConfig, error) {
	if err := ctx.Err(); err != nil {
		return HostConfig{}, err
	}
	if _, err := checkDir(cacheDir); err != nil {
		return HostConfig{}, err
	}
	data, present, err := readHostJSONBytes(filepath.Join(cacheDir, HostLimitsFile))
	if err != nil {
		return HostConfig{}, err
	}
	var envVals [5]string
	var envSet [5]bool
	anyEnv := false
	for i, key := range [5]string{EnvCacheDiskMiB, EnvTotalRamMiB, EnvMaxConcurrent, EnvDynamicRamMultiplier, EnvDefaultExecRamMiB} {
		s, ok := os.LookupEnv(key)
		if ok && s != "" {
			envVals[i] = s
			envSet[i] = true
			anyEnv = true
		}
	}
	if !present && !anyEnv {
		return HostConfig{
			DynamicRamMultiplier:    DefaultDynamicRamMult,
			hasEffectiveDefaultExec: true,
		}, nil
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "HL %s %s", rattlepolicy.BoolArg(present), rattlepolicy.EncodeHexOrDash(data))
	for i := range envVals {
		fmt.Fprintf(&sb, " %s %s", rattlepolicy.BoolArg(envSet[i]), rattlepolicy.EncodeHexOrDash([]byte(envVals[i])))
	}
	var disk, ram, conc, defExec, effExec int64
	var multHex string
	tag, err := rattlepolicy.Query(ctx, sb.String(), &disk, &ram, &conc, &defExec, &effExec, &multHex)
	if err != nil {
		return HostConfig{}, err
	}
	if tag == "ERR invalid_input" {
		return HostConfig{}, invalidf("invalid %s or environment override", HostLimitsFile)
	}
	if tag != "OK" {
		return HostConfig{}, fmt.Errorf("tickets: unexpected policy HL reply %q", tag)
	}
	if conc > int64(math.MaxInt) {
		return HostConfig{}, invalidf("max_concurrent_checks %d overflows int", conc)
	}
	multBytes, err := hex.DecodeString(multHex)
	if err != nil {
		return HostConfig{}, err
	}
	mult, err := strconv.ParseFloat(string(multBytes), 64)
	if err != nil {
		return HostConfig{}, invalidf("invalid dynamic_ram_multiplier %q", string(multBytes))
	}
	return HostConfig{
		Limits:                  abstract.HostLimits{MaxCacheDiskMiB: abstract.MiB(disk), MaxTotalRamMiB: abstract.MiB(ram), MaxConcurrentChecks: int(conc)},
		DynamicRamMultiplier:    mult,
		DefaultExecRamMiB:       abstract.MiB(defExec),
		hasEffectiveDefaultExec: true,
		effectiveDefaultExec:    abstract.MiB(effExec),
		loadedDefaultExec:       abstract.MiB(defExec),
		loadedMaxTotalRam:       abstract.MiB(ram),
	}, nil
}

// LoadHostLimits loads optional <cacheDir>/host.json with env var fallbacks
// without creating cacheDir or host.json. A value of 0 means unlimited for all
// HostLimits fields; explicit fields in host.json override env values.
func LoadHostLimits(cacheDir string) (abstract.HostLimits, error) {
	return loadHostLimits(context.Background(), cacheDir)
}

func loadHostLimits(ctx context.Context, cacheDir string) (abstract.HostLimits, error) {
	cfg, err := LoadHostConfigContext(ctx, cacheDir)
	return cfg.Limits, err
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

func readHostJSONBytes(path string) ([]byte, bool, error) {
	lfi, err := os.Lstat(path)
	if errors.Is(err, os.ErrNotExist) {
		return nil, false, nil
	}
	if err != nil {
		return nil, false, fmt.Errorf("tickets: stat %s: %w", HostLimitsFile, err)
	}
	if lfi.Mode()&os.ModeSymlink != 0 {
		if sfi, serr := os.Stat(path); serr != nil || !sfi.Mode().IsRegular() {
			return nil, false, invalidf("%s is a bad symlink", HostLimitsFile)
		}
	} else if !lfi.Mode().IsRegular() {
		return nil, false, invalidf("%s must be a regular file", HostLimitsFile)
	}
	f, err := os.Open(path)
	if err != nil {
		return nil, false, fmt.Errorf("tickets: open %s: %w", HostLimitsFile, err)
	}
	defer f.Close()
	if fi, serr := f.Stat(); serr != nil {
		return nil, false, fmt.Errorf("tickets: stat %s: %w", HostLimitsFile, serr)
	} else if !fi.Mode().IsRegular() {
		return nil, false, invalidf("%s must be a regular file", HostLimitsFile)
	}
	data, err := io.ReadAll(io.LimitReader(f, maxHostJSONBytes+1))
	if err != nil {
		return nil, false, fmt.Errorf("tickets: read %s: %w", HostLimitsFile, err)
	}
	if len(data) > maxHostJSONBytes {
		return nil, false, invalidf("%s must be a JSON object <= %d bytes", HostLimitsFile, maxHostJSONBytes)
	}
	return data, true, nil
}
