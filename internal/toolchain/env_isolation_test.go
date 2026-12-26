package toolchain

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestStripUnsafeToolchainEnvFiltersBaseVarsAndSecrets(t *testing.T) {
	baseEnv := []string{
		"PATH=/usr/bin",
		"HOME=/tmp/host-home",
		"CC=/tmp/host-cc",
		"ELAN_TOOLCHAIN=host-stale-tc",
		"LEAN_PATH=/evil/path",
		"LEAN_FAST_DONOR=/tmp/donor",
		"HOST_ONLY_VAR=leaked",
		"MY_SECRET_TOKEN=topsecret",
	}
	clientEnv := map[string]string{
		"ELAN_TOOLCHAIN": "client-tc",
		"CLIENT_KEY":     "client-val",
		"LEAN_PATH":      "/evil/client-path",
	}

	toMap := func(kvs []string) map[string]string {
		m := make(map[string]string, len(kvs))
		for _, kv := range kvs {
			if k, v, ok := strings.Cut(kv, "="); ok {
				m[k] = v
			}
		}
		return m
	}

	// Non-nil clientEnv is authoritative and must not inherit baseEnv keys.
	envWithClient := toMap(StripUnsafeToolchainEnv(baseEnv, clientEnv))
	if envWithClient["ELAN_TOOLCHAIN"] != "client-tc" || envWithClient["CLIENT_KEY"] != "client-val" {
		t.Fatalf("expected clientEnv entries preserved, got %v", envWithClient)
	}
	for _, forbidden := range []string{"PATH", "HOME", "CC", "LEAN_PATH", "LEAN_FAST_DONOR", "HOST_ONLY_VAR", "MY_SECRET_TOKEN"} {
		if _, exists := envWithClient[forbidden]; exists {
			t.Fatalf("expected %q omitted when clientEnv != nil, got %v", forbidden, envWithClient)
		}
	}

	// Nil clientEnv sanitizes baseEnv via allowlist and strips unsafe/secret keys.
	envFromBase := toMap(StripUnsafeToolchainEnv(baseEnv, nil))
	if envFromBase["PATH"] != "/usr/bin" || envFromBase["HOME"] != "/tmp/host-home" || envFromBase["ELAN_TOOLCHAIN"] != "host-stale-tc" {
		t.Fatalf("expected allowlisted baseEnv vars preserved when clientEnv == nil, got %v", envFromBase)
	}
	for _, forbidden := range []string{"LEAN_PATH", "LEAN_FAST_DONOR", "HOST_ONLY_VAR", "MY_SECRET_TOKEN"} {
		if _, exists := envFromBase[forbidden]; exists {
			t.Fatalf("expected %q stripped when clientEnv == nil, got %v", forbidden, envFromBase)
		}
	}
}

func TestSanitizeAndStripDonorEnvIsolation(t *testing.T) {
	san := SanitizeClientEnv([]string{
		"PATH=/usr/bin",
		"LEAN_FAST_DONOR=/tmp/donor-wt",
		"LF_UNRELATED=nope",
		"LF_EXPLICIT_BASE=explicit-val",
		"MY_SECRET_TOKEN=secret",
	}, nil, []string{"LF_EXPLICIT_BASE"})
	if san["LEAN_FAST_DONOR"] != "/tmp/donor-wt" {
		t.Fatalf("expected LEAN_FAST_DONOR forwarded by SanitizeClientEnv, got %v", san)
	}
	if san["LF_EXPLICIT_BASE"] != "explicit-val" {
		t.Fatalf("expected explicit env var LF_EXPLICIT_BASE, got %v", san)
	}
	for _, drop := range []string{"LF_UNRELATED", "MY_SECRET_TOKEN"} {
		if _, ok := san[drop]; ok {
			t.Fatalf("expected %q omitted by SanitizeClientEnv, got %v", drop, san)
		}
	}
	for _, kv := range StripUnsafeToolchainEnv(nil, san) {
		if strings.HasPrefix(kv, "LEAN_FAST_DONOR=") {
			t.Fatalf("expected StripUnsafeToolchainEnv to omit LEAN_FAST_DONOR from child lean env, got %q", kv)
		}
	}
}

func TestResolveViaElanCLIDoesNotLeakHostEnvWhenClientEnvProvided(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX shell wrapper test")
	}
	fakeBinDir := t.TempDir()
	fakeSysroot := t.TempDir()
	for _, sub := range []string{"bin", filepath.Join("lib", "lean")} {
		if err := os.MkdirAll(filepath.Join(fakeSysroot, sub), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, exe := range []string{"lean", "leanc"} {
		if err := os.WriteFile(filepath.Join(fakeSysroot, "bin", exe), []byte("#!/bin/sh\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(fakeSysroot, "lib", "lean", "Init.olean"), []byte("init"), 0o644); err != nil {
		t.Fatal(err)
	}

	envDump := filepath.Join(t.TempDir(), "elan-env.txt")
	fakeElan := fmt.Sprintf(`#!/bin/sh
env > '%s'
if [ "$1" = "which" ]; then
  printf '%s\n'
  exit 0
fi
if [ "$1" = "show" ]; then
  printf 'leanprover/lean4:v4.36.0 (default)\n'
  exit 0
fi
exit 1
`, envDump, filepath.Join(fakeSysroot, "bin", "lean"))
	if err := os.WriteFile(filepath.Join(fakeBinDir, "elan"), []byte(fakeElan), 0o755); err != nil {
		t.Fatal(err)
	}

	t.Setenv("HOME", "/tmp/host-leaked-home")
	t.Setenv("CC", "/tmp/host-leaked-cc")
	t.Setenv("XDG_CACHE_HOME", "/tmp/host-leaked-xdg")
	t.Setenv("HOST_ONLY_VAR", "host-leaked-val")
	t.Setenv("HOST_SECRET_TOKEN", "host-secret")

	proj := t.TempDir()
	if err := os.WriteFile(filepath.Join(proj, "lean-toolchain"), []byte("leanprover/lean4:v4.36.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	emptyElanHome := t.TempDir()
	clientEnv := map[string]string{
		"PATH":      fakeBinDir + ":/usr/bin:/bin",
		"ELAN_HOME": emptyElanHome,
		"LEAN_PATH": "/evil/lean-path",
	}

	tc, err := Resolve(context.Background(), proj, ResolveOptions{ClientEnv: clientEnv})
	if err != nil {
		t.Fatalf("Resolve via fake elan: %v", err)
	}
	if tc.RawID != "leanprover/lean4:v4.36.0" {
		t.Fatalf("unexpected RawID: %q", tc.RawID)
	}

	raw, err := os.ReadFile(envDump)
	if err != nil {
		t.Fatalf("read elan env dump: %v", err)
	}
	gotEnv := make(map[string]string)
	for _, line := range strings.Split(string(raw), "\n") {
		if k, v, ok := strings.Cut(line, "="); ok {
			gotEnv[k] = v
		}
	}
	if gotEnv["ELAN_HOME"] != emptyElanHome {
		t.Fatalf("expected ELAN_HOME=%q, got %q", emptyElanHome, gotEnv["ELAN_HOME"])
	}
	for _, forbidden := range []string{"HOME", "CC", "XDG_CACHE_HOME", "HOST_ONLY_VAR", "HOST_SECRET_TOKEN", "LEAN_PATH"} {
		if _, exists := gotEnv[forbidden]; exists {
			t.Fatalf("expected %q omitted when clientEnv is provided, got %v", forbidden, gotEnv)
		}
	}

	if _, ok := lookPathInEnv("elan", map[string]string{}); ok {
		t.Fatal("expected lookPathInEnv with empty non-nil clientEnv not to fall back to host PATH")
	}
	if home, err := resolveElanHome(map[string]string{}); err != nil || home != "" {
		t.Fatalf("expected resolveElanHome with empty non-nil clientEnv to return empty without host fallback, got %q, %v", home, err)
	}
}
