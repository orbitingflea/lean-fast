package toolchain

import (
	"strings"
	"testing"
)

func TestStripUnsafeToolchainEnvFiltersDaemonVarsAndSecrets(t *testing.T) {
	baseEnv := []string{
		"PATH=/usr/bin",
		"HOME=/tmp/daemon-home",
		"ELAN_TOOLCHAIN=daemon-stale-tc",
		"LEAN_PATH=/evil/path",
		"DAEMON_ONLY_VAR=leaked",
		"MY_SECRET_TOKEN=topsecret",
	}
	clientEnv := map[string]string{
		"ELAN_TOOLCHAIN": "client-tc",
		"CLIENT_KEY":     "client-val",
	}

	got := StripUnsafeToolchainEnv(baseEnv, clientEnv)
	envMap := make(map[string]string, len(got))
	for _, kv := range got {
		k, v, ok := strings.Cut(kv, "=")
		if ok {
			envMap[k] = v
		}
	}

	if envMap["PATH"] != "/usr/bin" || envMap["HOME"] != "/tmp/daemon-home" {
		t.Fatalf("expected allowlisted base env vars preserved, got %v", envMap)
	}
	if envMap["ELAN_TOOLCHAIN"] != "client-tc" || envMap["CLIENT_KEY"] != "client-val" {
		t.Fatalf("expected clientEnv entries preserved, got %v", envMap)
	}
	for _, forbidden := range []string{"LEAN_PATH", "DAEMON_ONLY_VAR", "MY_SECRET_TOKEN"} {
		if _, exists := envMap[forbidden]; exists {
			t.Fatalf("expected %q to be stripped when clientEnv != nil, got %v", forbidden, envMap)
		}
	}
}

func TestSanitizeAndStripDonorEnvIsolation(t *testing.T) {
	if defaultAllowedClientEnvKeys["LEAN_FAST_DONOR"] {
		t.Fatal("LEAN_FAST_DONOR must not be in defaultAllowedClientEnvKeys (would fragment LFIC4)")
	}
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
