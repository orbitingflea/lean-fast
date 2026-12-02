package toolchain

import (
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
)

var defaultAllowedClientEnvKeys = map[string]bool{
	"AR":                  true,
	"CC":                  true,
	"CPATH":               true,
	"CXX":                 true,
	"DYLD_LIBRARY_PATH":   true,
	"ELAN_HOME":           true,
	"ELAN_TOOLCHAIN":      true,
	"HOME":                true,
	"LAKE_ARTIFACT_CACHE": true,
	"LAKE_CACHE_DIR":      true,
	"LAKE_HOME":           true,
	"LAKE_NO_CACHE":       true,
	"LAKE_PKG_URL_MAP":    true,
	"LANG":                true,
	"LC_ALL":              true,
	"LC_CTYPE":            true,
	"LD_LIBRARY_PATH":     true,
	"LEAN_AR":             true,
	"LEAN_BACKTRACE":      true,
	"LEAN_CC":             true,
	"LEAN_GITHASH":        true,
	"LEAN_NUM_THREADS":    true,
	"LIBRARY_PATH":        true,
	"NIX_PATH":            true,
	"NIX_SSL_CERT_FILE":   true,
	"PATH":                true,
	"SSL_CERT_DIR":        true,
	"SSL_CERT_FILE":       true,
	"TEMP":                true,
	"TMP":                 true,
	"TMPDIR":              true,
	"TZ":                  true,
	"XDG_CACHE_HOME":      true,
	"XDG_CONFIG_HOME":     true,
	"XDG_DATA_HOME":       true,
}

var daemonResetEnvKeys = map[string]bool{
	"ELAN_HOME":           true,
	"ELAN_TOOLCHAIN":      true,
	"LAKE_ARTIFACT_CACHE": true,
	"LAKE_CACHE_DIR":      true,
	"LAKE_HOME":           true,
	"LAKE_NO_CACHE":       true,
	"LAKE_PKG_URL_MAP":    true,
	"LEAN_AR":             true,
	"LEAN_BACKTRACE":      true,
	"LEAN_CC":             true,
	"LEAN_GITHASH":        true,
	"LEAN_NUM_THREADS":    true,
}

var secretEnvKeyFragments = []string{
	"ACCESS_KEY",
	"API_KEY",
	"AUTH",
	"BEARER",
	"COOKIE",
	"CREDENTIAL",
	"NETRC",
	"PASSWD",
	"PASSWORD",
	"PGPASS",
	"PRIVATE_KEY",
	"SECRET",
	"SESSION",
	"SIGNING",
	"TOKEN",
}

func isSecretEnvKey(key string) bool {
	upper := strings.ToUpper(strings.TrimSpace(key))
	if upper == "" {
		return false
	}
	for _, frag := range secretEnvKeyFragments {
		if strings.Contains(upper, frag) {
			return true
		}
	}
	return false
}

// SanitizeClientEnv filters environ down to safe baseline toolchain keys plus statically
// referenced non-secret keys and explicit opt-in keys (which may override secret filtering).
func SanitizeClientEnv(environ []string, referencedKeys, explicitKeys []string) map[string]string {
	refSet := make(map[string]bool, len(referencedKeys))
	for _, k := range referencedKeys {
		k = strings.TrimSpace(k)
		if k != "" {
			refSet[k] = true
		}
	}
	explicitSet := make(map[string]bool, len(explicitKeys))
	for _, k := range explicitKeys {
		k = strings.TrimSpace(k)
		if k != "" {
			explicitSet[k] = true
		}
	}

	out := make(map[string]string)
	for _, kv := range environ {
		k, v, ok := strings.Cut(kv, "=")
		if !ok || k == "" {
			continue
		}
		if explicitSet[k] {
			out[k] = v
			continue
		}
		if isSecretEnvKey(k) {
			continue
		}
		if defaultAllowedClientEnvKeys[k] || k == "LEAN_FAST_DONOR" || refSet[k] {
			out[k] = v
		}
	}
	return out
}

func envLookup(clientEnv map[string]string, key string) (string, bool) {
	if clientEnv == nil {
		return os.LookupEnv(key)
	}
	v, ok := clientEnv[key]
	return v, ok
}

func lookPathInEnv(file string, clientEnv map[string]string) (string, bool) {
	if clientEnv == nil {
		p, err := exec.LookPath(file)
		return p, err == nil
	}
	pathVal, ok := clientEnv["PATH"]
	if !ok || pathVal == "" {
		p, err := exec.LookPath(file)
		return p, err == nil
	}
	for _, dir := range filepath.SplitList(pathVal) {
		if dir == "" {
			dir = "."
		}
		cand := filepath.Join(dir, file)
		if st, err := os.Stat(cand); err == nil && !st.IsDir() && st.Mode()&0o111 != 0 {
			return cand, true
		}
	}
	return "", false
}

// StripUnsafeToolchainEnv builds a child process environment overriding toolchain/lake/elan keys
// from clientEnv and stripping internal lean-fast variables and unsafe overrides (`LEAN_PATH`, etc.).
// When clientEnv is non-nil, unrelated variables and secrets in baseEnv are excluded rather than
// leaked to child processes.
func StripUnsafeToolchainEnv(baseEnv []string, clientEnv map[string]string) []string {
	merged := make(map[string]string, len(baseEnv)+len(clientEnv))
	for _, kv := range baseEnv {
		k, v, ok := strings.Cut(kv, "=")
		if !ok || k == "" || isUnsafeToolchainEnvKey(k) || isSecretEnvKey(k) {
			continue
		}
		if clientEnv != nil {
			if !defaultAllowedClientEnvKeys[k] || daemonResetEnvKeys[k] {
				continue
			}
		}
		merged[k] = v
	}
	for k, v := range clientEnv {
		if k == "" || isUnsafeToolchainEnvKey(k) {
			continue
		}
		merged[k] = v
	}
	keys := make([]string, 0, len(merged))
	for k := range merged {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([]string, 0, len(keys))
	for _, k := range keys {
		out = append(out, k+"="+merged[k])
	}
	return out
}

func isUnsafeToolchainEnvKey(k string) bool {
	return k == "LEAN_PATH" ||
		k == "LEAN_SRC_PATH" ||
		k == "LEAN_SYSROOT" ||
		k == "LAKE" ||
		k == "LAKE_CONFIG" ||
		strings.HasPrefix(k, "LEAN_FAST_")
}
