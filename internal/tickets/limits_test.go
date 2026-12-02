package tickets

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/abstract"
)

func clearLimitEnv(t *testing.T) {
	t.Helper()
	t.Setenv(EnvCacheDiskMiB, "")
	t.Setenv(EnvTotalRamMiB, "")
	t.Setenv(EnvMaxConcurrent, "")
	t.Setenv(EnvDynamicRamMultiplier, "")
}

func TestLoadHostLimitsAbsentLeavesDiskUntouched(t *testing.T) {
	clearLimitEnv(t)
	absent := filepath.Join(t.TempDir(), "does-not-exist", "nested")
	lim, err := LoadHostLimits(absent)
	if err != nil {
		t.Fatalf("LoadHostLimits absent dir: %v", err)
	}
	if lim != (abstract.HostLimits{}) {
		t.Fatalf("got %+v, want zero HostLimits", lim)
	}
	if _, err := os.Stat(filepath.Dir(absent)); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected parent dir absent, stat err = %v", err)
	}
}

func TestLoadHostLimitsEnvFallbackAndOverride(t *testing.T) {
	clearLimitEnv(t)
	t.Setenv(EnvCacheDiskMiB, "4096")
	t.Setenv(EnvTotalRamMiB, "16384")
	t.Setenv(EnvMaxConcurrent, " 6 ")

	absent := filepath.Join(t.TempDir(), "absent-cache")
	lim, err := LoadHostLimits(absent)
	if err != nil {
		t.Fatalf("LoadHostLimits env fallback: %v", err)
	}
	want := abstract.HostLimits{MaxCacheDiskMiB: 4096, MaxTotalRamMiB: 16384, MaxConcurrentChecks: 6}
	if lim != want {
		t.Fatalf("got %+v, want %+v", lim, want)
	}
	if _, err := os.Stat(absent); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("LoadHostLimits must not create cacheDir, stat err = %v", err)
	}

	// Explicit host.json fields (including explicit 0 = unlimited) win over env;
	// omitted fields still fall back to env.
	dir := t.TempDir()
	hostPath := filepath.Join(dir, HostLimitsFile)
	if err := os.WriteFile(hostPath, []byte(`{"max_cache_disk_mib": 2048, "max_total_ram_mib": 0}`+"\n  "), 0o600); err != nil {
		t.Fatal(err)
	}
	lim, err = LoadHostLimits(dir)
	if err != nil {
		t.Fatalf("LoadHostLimits partial override: %v", err)
	}
	want = abstract.HostLimits{MaxCacheDiskMiB: 2048, MaxTotalRamMiB: 0, MaxConcurrentChecks: 6}
	if lim != want {
		t.Fatalf("got %+v, want %+v", lim, want)
	}

	// Empty JSON object falls back to env for all three fields.
	if err := os.WriteFile(hostPath, []byte(`{}`), 0o600); err != nil {
		t.Fatal(err)
	}
	lim, err = LoadHostLimits(dir)
	if err != nil {
		t.Fatalf("LoadHostLimits empty object: %v", err)
	}
	want = abstract.HostLimits{MaxCacheDiskMiB: 4096, MaxTotalRamMiB: 16384, MaxConcurrentChecks: 6}
	if lim != want {
		t.Fatalf("got %+v, want %+v", lim, want)
	}
}

func TestLoadHostLimitsInvalidJSON(t *testing.T) {
	clearLimitEnv(t)
	cases := []struct {
		name string
		body string
	}{
		{"empty", ""},
		{"whitespace", " \n\t "},
		{"null", "null"},
		{"array", "[]"},
		{"number", "123"},
		{"string", `"hello"`},
		{"syntax", `{`},
		{"unknown_key", `{"unknown_field": 1}`},
		{"unknown_with_valid", `{"max_total_ram_mib": 100, "extra": 2}`},
		{"negative_disk", `{"max_cache_disk_mib": -1}`},
		{"negative_ram", `{"max_total_ram_mib": -5}`},
		{"negative_conc", `{"max_concurrent_checks": -1}`},
		{"negative_zero", `{"max_total_ram_mib": -0}`},
		{"float", `{"max_total_ram_mib": 1.5}`},
		{"float_zero_frac", `{"max_total_ram_mib": 1.0}`},
		{"exponent", `{"max_total_ram_mib": 1e3}`},
		{"string_value", `{"max_total_ram_mib": "100"}`},
		{"bool_value", `{"max_total_ram_mib": true}`},
		{"null_value", `{"max_total_ram_mib": null}`},
		{"duplicate_key", `{"max_total_ram_mib": 100, "max_total_ram_mib": 200}`},
		{"overflow_int64", `{"max_total_ram_mib": 99999999999999999999999}`},
		{"trailing_object", `{"max_total_ram_mib": 100} {}`},
		{"trailing_number", `{"max_total_ram_mib": 100} 42`},
		{"trailing_garbage", `{"max_total_ram_mib": 100} junk`},
		{"trailing_comma", `{"max_total_ram_mib": 100},`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, HostLimitsFile), []byte(tc.body), 0o600); err != nil {
				t.Fatal(err)
			}
			_, err := LoadHostLimits(dir)
			if err == nil {
				t.Fatalf("expected error for %q", tc.body)
			}
			if !errors.Is(err, ErrInvalidInput) {
				t.Fatalf("expected ErrInvalidInput, got %v", err)
			}
		})
	}
}

func TestLoadHostLimitsOversizedFile(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()
	pad := bytes.Repeat([]byte(" "), maxHostJSONBytes+10)
	data := append([]byte("{}"), pad...)
	if err := os.WriteFile(filepath.Join(dir, HostLimitsFile), data, 0o600); err != nil {
		t.Fatal(err)
	}
	_, err := LoadHostLimits(dir)
	if !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("expected ErrInvalidInput for oversized host.json, got %v", err)
	}
}

func TestLoadHostLimitsInvalidEnv(t *testing.T) {
	dir := t.TempDir()
	badVals := []string{"-1", "-0", "+5", "1.5", "abc", "   ", "9999999999999999999999"}
	for _, envKey := range []string{EnvCacheDiskMiB, EnvTotalRamMiB, EnvMaxConcurrent} {
		for _, v := range badVals {
			t.Run(envKey+"="+strings.TrimSpace(v), func(t *testing.T) {
				clearLimitEnv(t)
				t.Setenv(envKey, v)
				_, err := LoadHostLimits(dir)
				if !errors.Is(err, ErrInvalidInput) {
					t.Fatalf("env %s=%q: expected ErrInvalidInput, got %v", envKey, v, err)
				}
			})
		}
	}
}

func TestLoadHostLimitsPathValidation(t *testing.T) {
	clearLimitEnv(t)

	for _, bad := range []string{"", "   "} {
		if _, err := LoadHostLimits(bad); !errors.Is(err, ErrInvalidInput) {
			t.Fatalf("LoadHostLimits(%q): expected ErrInvalidInput, got %v", bad, err)
		}
	}

	// Regular file used as cacheDir.
	base := t.TempDir()
	regFile := filepath.Join(base, "not-a-dir")
	if err := os.WriteFile(regFile, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadHostLimits(regFile); !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("regular file cacheDir: expected ErrInvalidInput, got %v", err)
	}

	// Broken symlink used as cacheDir (with and without trailing slash).
	badDirLink := filepath.Join(base, "dangling-cache")
	if err := os.Symlink(filepath.Join(base, "missing-target"), badDirLink); err != nil {
		t.Fatal(err)
	}
	for _, p := range []string{badDirLink, badDirLink + "/"} {
		if _, err := LoadHostLimits(p); !errors.Is(err, ErrInvalidInput) {
			t.Fatalf("broken cacheDir symlink %q: expected ErrInvalidInput, got %v", p, err)
		}
	}

	// Self-referential symlink loop used as cacheDir.
	loopCache := filepath.Join(base, "loop-cache")
	if err := os.Symlink(loopCache, loopCache); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadHostLimits(loopCache); !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("loop cacheDir symlink: expected ErrInvalidInput, got %v", err)
	}

	// host.json is a directory.
	dirWithSub := t.TempDir()
	if err := os.Mkdir(filepath.Join(dirWithSub, HostLimitsFile), 0o700); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadHostLimits(dirWithSub); !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("host.json directory: expected ErrInvalidInput, got %v", err)
	}

	// host.json is a dangling symlink.
	dirBadSym := t.TempDir()
	if err := os.Symlink(filepath.Join(dirBadSym, "no-such-file.json"), filepath.Join(dirBadSym, HostLimitsFile)); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadHostLimits(dirBadSym); !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("dangling host.json symlink: expected ErrInvalidInput, got %v", err)
	}

	// host.json is a self-referential symlink loop.
	dirLoop := t.TempDir()
	loopPath := filepath.Join(dirLoop, HostLimitsFile)
	if err := os.Symlink(loopPath, loopPath); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadHostLimits(dirLoop); !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("loop host.json symlink: expected ErrInvalidInput, got %v", err)
	}

	// host.json is a symlink pointing to a directory.
	dirSymDir := t.TempDir()
	sub := filepath.Join(dirSymDir, "sub")
	if err := os.Mkdir(sub, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(sub, filepath.Join(dirSymDir, HostLimitsFile)); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadHostLimits(dirSymDir); !errors.Is(err, ErrInvalidInput) {
		t.Fatalf("symlink-to-dir host.json: expected ErrInvalidInput, got %v", err)
	}

	// host.json is a valid symlink to a regular file.
	dirGoodSym := t.TempDir()
	realFile := filepath.Join(dirGoodSym, "real.json")
	if err := os.WriteFile(realFile, []byte(`{"max_cache_disk_mib": 128, "max_total_ram_mib": 512, "max_concurrent_checks": 2}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(realFile, filepath.Join(dirGoodSym, HostLimitsFile)); err != nil {
		t.Fatal(err)
	}
	got, err := LoadHostLimits(dirGoodSym)
	if err != nil {
		t.Fatalf("valid symlink host.json: %v", err)
	}
	want := abstract.HostLimits{MaxCacheDiskMiB: 128, MaxTotalRamMiB: 512, MaxConcurrentChecks: 2}
	if got != want {
		t.Fatalf("got %+v, want %+v", got, want)
	}
}

func TestDefaultMaxConcurrentPositive(t *testing.T) {
	if n := defaultMaxConcurrent(); n < 1 {
		t.Fatalf("DefaultMaxConcurrent() = %d, want >= 1", n)
	}
}

func TestLoadHostConfigDynamicRamMultiplier(t *testing.T) {
	clearLimitEnv(t)
	dir := t.TempDir()

	// Default is 2.0 when neither host.json nor env sets dynamic_ram_multiplier.
	cfg, err := LoadHostConfig(dir)
	if err != nil {
		t.Fatalf("LoadHostConfig default: %v", err)
	}
	if cfg.DynamicRamMultiplier != DefaultDynamicRamMult {
		t.Fatalf("default DynamicRamMultiplier = %v, want %v", cfg.DynamicRamMultiplier, DefaultDynamicRamMult)
	}

	// Env fallback parses decimal and explicit 0 (disabled).
	t.Setenv(EnvDynamicRamMultiplier, " 1.5 ")
	cfg, err = LoadHostConfig(dir)
	if err != nil || cfg.DynamicRamMultiplier != 1.5 {
		t.Fatalf("env 1.5: got (%+v, %v)", cfg, err)
	}
	t.Setenv(EnvDynamicRamMultiplier, "0")
	cfg, err = LoadHostConfig(dir)
	if err != nil || cfg.DynamicRamMultiplier != 0 {
		t.Fatalf("env 0: got (%+v, %v)", cfg, err)
	}

	// host.json overrides env (including explicit 0 and fractional values).
	hostPath := filepath.Join(dir, HostLimitsFile)
	if err := os.WriteFile(hostPath, []byte(`{"max_total_ram_mib": 4096, "dynamic_ram_multiplier": 2.5}`), 0o600); err != nil {
		t.Fatal(err)
	}
	cfg, err = LoadHostConfig(dir)
	if err != nil || cfg.DynamicRamMultiplier != 2.5 || cfg.Limits.MaxTotalRamMiB != 4096 {
		t.Fatalf("host.json 2.5: got (%+v, %v)", cfg, err)
	}
	t.Setenv(EnvDynamicRamMultiplier, "3.0")
	if err := os.WriteFile(hostPath, []byte(`{"dynamic_ram_multiplier": 0}`), 0o600); err != nil {
		t.Fatal(err)
	}
	cfg, err = LoadHostConfig(dir)
	if err != nil || cfg.DynamicRamMultiplier != 0 {
		t.Fatalf("host.json explicit 0 override: got (%+v, %v)", cfg, err)
	}

	// Invalid values are rejected with ErrInvalidInput.
	badJSON := []string{
		`{"dynamic_ram_multiplier": -1}`,
		`{"dynamic_ram_multiplier": 0.5}`,
		`{"dynamic_ram_multiplier": 0.` + strings.Repeat("0", 350) + `1}`,
		`{"dynamic_ram_multiplier": 101}`,
		`{"dynamic_ram_multiplier": 1e1}`,
		`{"dynamic_ram_multiplier": "2"}`,
		`{"dynamic_ram_multiplier": 2, "dynamic_ram_multiplier": 3}`,
	}
	for _, body := range badJSON {
		if err := os.WriteFile(hostPath, []byte(body), 0o600); err != nil {
			t.Fatal(err)
		}
		if _, err := LoadHostConfig(dir); !errors.Is(err, ErrInvalidInput) {
			t.Fatalf("body %s: expected ErrInvalidInput, got %v", body, err)
		}
	}
	if err := os.Remove(hostPath); err != nil {
		t.Fatal(err)
	}
	for _, envVal := range []string{"-2", "0.9", "0." + strings.Repeat("0", 350) + "1", "0x2p0", "1_5", "02", "2.", ".5", "1e2", "NaN", "Inf", "abc"} {
		t.Setenv(EnvDynamicRamMultiplier, envVal)
		if _, err := LoadHostConfig(dir); !errors.Is(err, ErrInvalidInput) {
			t.Fatalf("env %q: expected ErrInvalidInput, got %v", envVal, err)
		}
	}
}
