//go:build formal

package toolchain

import (
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

var (
	formalBaselineList = strings.Fields("AR CC CPATH CXX DYLD_LIBRARY_PATH ELAN_HOME ELAN_TOOLCHAIN HOME LAKE_ARTIFACT_CACHE LAKE_CACHE_DIR LAKE_HOME LAKE_NO_CACHE LAKE_PKG_URL_MAP LANG LC_ALL LC_CTYPE LD_LIBRARY_PATH LEAN_AR LEAN_BACKTRACE LEAN_CC LEAN_GITHASH LEAN_NUM_THREADS LIBRARY_PATH NIX_PATH NIX_SSL_CERT_FILE PATH SSL_CERT_DIR SSL_CERT_FILE TEMP TMP TMPDIR TZ XDG_CACHE_HOME XDG_CONFIG_HOME XDG_DATA_HOME")
	formalSecretFrags  = strings.Fields("ACCESS_KEY API_KEY AUTH BEARER COOKIE CREDENTIAL NETRC PASSWD PASSWORD PGPASS PRIVATE_KEY SECRET SESSION SIGNING TOKEN")
	formalUnsafeExact  = []string{"", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE", "LAKE_CONFIG"}
)

func formalSanitizeOracle(environ, ref, exp []string) map[string]string {
	inTrim := func(xs []string, k string) bool {
		return slices.ContainsFunc(xs, func(x string) bool { return strings.TrimSpace(x) == k })
	}
	out := map[string]string{}
	for _, kv := range environ {
		if k, v, ok := strings.Cut(kv, "="); ok && k != "" {
			u := strings.ToUpper(strings.TrimSpace(k))
			secret := slices.ContainsFunc(formalSecretFrags, func(f string) bool { return strings.Contains(u, f) })
			if inTrim(exp, k) || (!secret && (slices.Contains(formalBaselineList, k) || k == "LEAN_FAST_DONOR" || inTrim(ref, k))) {
				out[k] = v
			}
		}
	}
	return out
}

func formalStripOracle(baseEnv []string, clientEnv map[string]string) []string {
	src := clientEnv
	if src == nil {
		src = formalSanitizeOracle(baseEnv, nil, nil)
	}
	var keys []string
	for k := range src {
		if !slices.Contains(formalUnsafeExact, k) && !strings.HasPrefix(k, "LEAN_FAST_") {
			keys = append(keys, k)
		}
	}
	slices.Sort(keys)
	out := make([]string, len(keys))
	for i, k := range keys {
		out[i] = k + "=" + src[k]
	}
	return out
}

func TestFormalSanitizeClientEnvLattice(t *testing.T) {
	keys := append(slices.Clone(formalBaselineList), "LEAN_FAST_DONOR", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE", "LAKE_CONFIG", "LEAN_FAST_EXTRA", "HOST_ONLY", "CUSTOM_OPT")
	for i, f := range formalSecretFrags {
		keys = append(keys, []string{"MY_" + f + "_VAL", "app_" + strings.ToLower(f) + "_1"}[i&1])
	}
	for _, k := range keys {
		for mask := range 8 {
			env := []string{"MALFORMED_NO_EQ", "=emptykey", "EMPTY_VAL="}
			if mask&1 != 0 {
				env = append(env, k+"=old", k+"=val=1")
			}
			ref := [][]string{nil, {" ", "  " + k + "  "}}[(mask>>1)&1]
			exp := [][]string{nil, {"", "\t" + k + "\n"}}[(mask>>2)&1]
			if got, want := SanitizeClientEnv(env, ref, exp), formalSanitizeOracle(env, ref, exp); !maps.Equal(got, want) {
				t.Fatalf("I14 key=%q mask=%03b: got %v, want %v", k, mask, got, want)
			}
		}
	}
}

func TestFormalToolchainEnvIsolationLattice(t *testing.T) {
	hostBase := []string{
		"PATH=/host/bin", "HOME=/host/home", "CC=/host/cc", "ELAN_HOME=/host/elan", "ELAN_TOOLCHAIN=host-tc",
		"LEAN_FAST_DONOR=/host/donor", "LEAN_FAST_TOTAL_RAM_MIB=4096", "LEAN_PATH=/host/lean", "LEAN_SRC_PATH=/host/src",
		"LEAN_SYSROOT=/host/sys", "LAKE=/host/lake", "LAKE_CONFIG=/host/cfg", "API_KEY=host-secret", "HOST_ONLY=leak", "NO_EQUALS", "=empty", "CC=/host/cc2",
	}
	probes := [][2]string{{"PATH", "/client/bin"}, {"CUSTOM", "cval"}, {"API_KEY", "explicit-secret"}, {"LEAN_PATH", "/evil"}, {"LEAN_FAST_DONOR", "/client/donor"}, {"", "empty"}}
	for _, base := range [][]string{nil, hostBase} {
		for mask := -1; mask < 1<<len(probes); mask++ {
			var cenv map[string]string
			if mask >= 0 {
				cenv = map[string]string{}
				for i, kv := range probes {
					if mask&(1<<i) != 0 {
						cenv[kv[0]] = kv[1]
					}
				}
			}
			if got, want := StripUnsafeToolchainEnv(base, cenv), formalStripOracle(base, cenv); !slices.Equal(got, want) {
				t.Fatalf("I15 strip base=%d mask=%d: got %v, want %v", len(base), mask, got, want)
			}
		}
	}
	for _, uk := range []string{"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE", "LAKE_CONFIG", "LEAN_FAST_", "LEAN_FAST_DONOR", "LEAN_FAST_TOKEN"} {
		cenv := []string{"PATH=/c/bin", "CUSTOM=1", "MY_TOKEN=s", uk + "=bad"}
		for mask := range 16 {
			ref := [][]string{nil, {"CUSTOM", "MY_TOKEN", uk}}[mask&1]
			var exp []string
			for i, k := range []string{"MY_TOKEN", uk, "CUSTOM"} {
				if mask&(2<<i) != 0 {
					exp = append(exp, k)
				}
			}
			if got, want := StripUnsafeToolchainEnv(hostBase, SanitizeClientEnv(cenv, ref, exp)), formalStripOracle(hostBase, formalSanitizeOracle(cenv, ref, exp)); !slices.Equal(got, want) {
				t.Fatalf("I15 compose uk=%q mask=%04b: got %v, want %v", uk, mask, got, want)
			}
		}
	}
	if runtime.GOOS == "windows" {
		return
	}
	must := func(err error) {
		if err != nil {
			t.Fatal(err)
		}
	}
	mkFixture := func(tag string) (home, elan, bin string) {
		home, elan, bin = t.TempDir(), t.TempDir(), t.TempDir()
		for _, f := range [][2]string{
			{filepath.Join(elan, "settings.toml"), "default_toolchain = \"" + tag + "-elan-tc\"\n"},
			{filepath.Join(home, ".elan", "settings.toml"), "default_toolchain = \"" + tag + "-home-tc\"\n"},
			{filepath.Join(bin, "fakeelan"), "#!/bin/sh\n"},
		} {
			must(os.MkdirAll(filepath.Dir(f[0]), 0o755))
			must(os.WriteFile(f[0], []byte(f[1]), 0o755))
		}
		return
	}
	hostHome, hostElan, hostBin := mkFixture("host")
	clientHome, clientElan, clientBin := mkFixture("client")
	checkLookup := func(tag string, cenv map[string]string, wantHome, wantTC, wantBin string) {
		gotHome, err := resolveElanHome(cenv)
		gotTC, err2 := readDefaultElanToolchain(cenv)
		gotBin, ok := lookPathInEnv("fakeelan", cenv)
		if err != nil || err2 != nil || gotHome != wantHome || gotTC != wantTC || gotBin != wantBin || ok != (wantBin != "") {
			t.Fatalf("I15 %s: home=%q/%q tc=%q/%q bin=%q(%v)/%q", tag, gotHome, wantHome, gotTC, wantTC, gotBin, ok, wantBin)
		}
	}
	t.Setenv("HOME", hostHome)
	t.Setenv("PATH", hostBin)
	for mask := range 4 {
		hElan, hTC := []string{"", hostElan}[mask&1], []string{"", "host-env-tc"}[mask>>1]
		t.Setenv("ELAN_HOME", hElan)
		t.Setenv("ELAN_TOOLCHAIN", hTC)
		wantHome, wantTC := []string{filepath.Join(hostHome, ".elan"), hElan}[mask&1], []string{"host-home-tc", "host-elan-tc"}[mask&1]
		if hTC != "" {
			wantTC = hTC
		}
		checkLookup("nil-client", nil, wantHome, wantTC, filepath.Join(hostBin, "fakeelan"))
	}
	t.Setenv("ELAN_HOME", hostElan)
	t.Setenv("ELAN_TOOLCHAIN", "host-env-tc")
	for state := range 81 {
		d, cenv := [4]int{state % 3, state / 3 % 3, state / 9 % 3, state / 27}, map[string]string{}
		for i, kv := range [4][2]string{{"ELAN_HOME", clientElan}, {"HOME", clientHome}, {"ELAN_TOOLCHAIN", "client-env-tc"}, {"PATH", clientBin}} {
			if d[i] > 0 {
				cenv[kv[0]] = []string{"", "  ", kv[1]}[d[i]]
			}
		}
		wantHome, wantTC, wantBin := "", "", ""
		if d[0] == 2 {
			wantHome, wantTC = clientElan, "client-elan-tc"
		} else if d[1] == 2 {
			wantHome, wantTC = filepath.Join(clientHome, ".elan"), "client-home-tc"
		}
		if d[2] == 2 {
			wantTC = "client-env-tc"
		}
		if d[3] == 2 {
			wantBin = filepath.Join(clientBin, "fakeelan")
		}
		checkLookup("client", cenv, wantHome, wantTC, wantBin)
		if v, ok := envLookup(cenv, "ELAN_TOOLCHAIN"); v != cenv["ELAN_TOOLCHAIN"] || ok != (d[2] != 0) {
			t.Fatalf("I15 envLookup state=%v: got (%q,%v)", d, v, ok)
		}
	}
}
