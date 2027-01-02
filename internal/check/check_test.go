package check

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/procutil"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const fakeWorkerPrefix = "lean-fast-fake-worker-"

func TestMain(m *testing.M) {
	if strings.HasPrefix(filepath.Base(os.Args[0]), fakeWorkerPrefix) {
		os.Exit(runFakeWorkerProcess())
	}
	// Keep host.json tests offline even when this host runs memgated; memgate
	// tests opt back in through their own base environment.
	if _, ok := os.LookupEnv(memgate.EnvToggle); !ok {
		_ = os.Setenv(memgate.EnvToggle, "0")
	}
	code := m.Run()
	cleanupSharedRealLeanWorker()
	os.Exit(code)
}

type fakeWorkerSpec struct {
	Mode              string                      `json:"mode,omitempty"` // ok, fail, init_fail, hang_init, hang_check, eof_init, eof_check, bad_init_json, bad_frame, leak_child
	InitDiags         []workerDiagJSON            `json:"init_diags,omitempty"`
	InitFatalErr      string                      `json:"init_fatal_err,omitempty"`
	CheckOK           *bool                       `json:"check_ok,omitempty"`
	Diags             []workerDiagJSON            `json:"diags,omitempty"`
	SorryCount        int                         `json:"sorry_count,omitempty"`
	SorryDecls        []string                    `json:"sorry_decls,omitempty"`
	TheoremsTotal     int                         `json:"theorems_total,omitempty"`
	TheoremHits       int                         `json:"theorem_hits,omitempty"`
	PeakAnonBytes     int64                       `json:"peak_anon_bytes,omitempty"`
	SleepMS           int                         `json:"sleep_ms,omitempty"`
	AllocMiB          int                         `json:"alloc_mib,omitempty"`
	ExportHash        string                      `json:"export_hash,omitempty"`
	ExportHashByMod   map[string]string           `json:"export_hash_by_mod,omitempty"`
	AxiomDigest       string                      `json:"axiom_digest,omitempty"`
	ProofGetKey       string                      `json:"proof_get_key,omitempty"`
	StoredProofs      []workerStoredProof         `json:"stored_proofs,omitempty"`
	EnvDumpPath       string                      `json:"env_dump_path,omitempty"`
	ArgsDumpPath      string                      `json:"args_dump_path,omitempty"`
	CallCountPath     string                      `json:"call_count_path,omitempty"`
	ProofReplyPath    string                      `json:"proof_reply_path,omitempty"`
	PIDFilePath       string                      `json:"pid_file_path,omitempty"`
	ChildPIDFilePath  string                      `json:"child_pid_file_path,omitempty"`
	ReadyFilePath     string                      `json:"ready_file_path,omitempty"`
	CheckFrameLogPath string                      `json:"check_frame_log_path,omitempty"`
	FailModules       map[string]bool             `json:"fail_modules,omitempty"`
	DiagsByMod        map[string][]workerDiagJSON `json:"diags_by_mod,omitempty"`
	EmitBadParts      bool                        `json:"emit_bad_parts,omitempty"`
}

func runFakeWorkerProcess() int {
	specPath := os.Args[0] + ".json"
	raw, err := os.ReadFile(specPath)
	if err != nil {
		_, _ = fmt.Fprintf(os.Stderr, "fake worker missing spec %s: %v\n", specPath, err)
		return 2
	}
	var spec fakeWorkerSpec
	if err := json.Unmarshal(raw, &spec); err != nil {
		_, _ = fmt.Fprintf(os.Stderr, "fake worker bad spec: %v\n", err)
		return 2
	}

	if spec.EnvDumpPath != "" {
		_ = os.WriteFile(spec.EnvDumpPath, []byte(strings.Join(os.Environ(), "\n")+"\n"), 0o600)
	}
	if spec.ArgsDumpPath != "" {
		_ = os.WriteFile(spec.ArgsDumpPath, []byte(strings.Join(os.Args[1:], "\n")+"\n"), 0o600)
	}
	if spec.PIDFilePath != "" {
		writeTestFileAtomic(spec.PIDFilePath, []byte(fmt.Sprintf("%d\n", os.Getpid())))
	}
	if spec.CallCountPath != "" {
		f, oErr := os.OpenFile(spec.CallCountPath, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o600)
		if oErr == nil {
			_, _ = f.WriteString("1\n")
			_ = f.Close()
		}
	}

	var outFile *os.File
	for i := 1; i+1 < len(os.Args); i++ {
		if os.Args[i] == "--out-fd" && os.Args[i+1] == "3" {
			outFile = os.NewFile(3, "out-fd")
			break
		}
	}
	if outFile == nil {
		_, _ = fmt.Fprintln(os.Stderr, "missing --out-fd 3")
		return 2
	}
	defer func() { _ = outFile.Close() }()

	writeJSON := func(v any) {
		b, _ := json.Marshal(v)
		_, _ = outFile.Write(append(b, '\n'))
	}

	var holdBuf []byte
	if spec.AllocMiB > 0 {
		sz := spec.AllocMiB * 1024 * 1024
		holdBuf = make([]byte, sz)
		for i := 0; i < sz; i += 4096 {
			holdBuf[i] = byte(i)
		}
	}
	_ = holdBuf

	if spec.Mode == "leak_child" || spec.Mode == "leak_child_early_exit" || spec.Mode == "leak_child_early_exit_stderr" || spec.Mode == "leak_child_graceful" {
		c := exec.Command("sleep", "60")
		if spec.Mode == "leak_child_early_exit_stderr" {
			c.Stderr = os.Stderr
		}
		if err := c.Start(); err == nil && c.Process != nil && spec.ChildPIDFilePath != "" {
			writeTestFileAtomic(spec.ChildPIDFilePath, []byte(fmt.Sprintf("%d\n", c.Process.Pid)))
		}
		if spec.Mode == "leak_child_early_exit" || spec.Mode == "leak_child_early_exit_stderr" {
			_, _ = fmt.Fprintln(os.Stderr, "worker exited after spawning child")
			return 1
		}
	}

	reader := bufio.NewReader(os.Stdin)
	line, err := reader.ReadBytes('\n')
	if err != nil {
		return 1
	}
	var initReq map[string]any
	if json.Unmarshal(line, &initReq) != nil || initReq["op"] != "init" {
		return 1
	}

	switch spec.Mode {
	case "eof_init":
		_, _ = fmt.Fprintln(os.Stderr, "simulated stderr crash on init")
		return 1
	case "bad_init_json":
		_, _ = outFile.WriteString("not-json\n")
		return 0
	case "hang_init":
		time.Sleep(15 * time.Second)
		return 0
	case "init_fail":
		writeJSON(workerInitAck{
			Op:       "init_ack",
			OK:       false,
			Diags:    spec.InitDiags,
			FatalErr: spec.InitFatalErr,
		})
		return 0
	}

	writeJSON(workerInitAck{Op: "init_ack", OK: true, Diags: spec.InitDiags})

	if spec.Mode == "stall_before_check" {
		if spec.ReadyFilePath != "" {
			writeTestFileAtomic(spec.ReadyFilePath, []byte("ready\n"))
		}
		time.Sleep(15 * time.Second)
		return 0
	}

	line, err = reader.ReadBytes('\n')
	if err != nil {
		return 0
	}
	var checkReq workerCheckFrame
	if json.Unmarshal(line, &checkReq) != nil || checkReq.Op != "check" {
		return 1
	}
	if spec.CheckFrameLogPath != "" {
		b, _ := json.Marshal(checkReq)
		f, oErr := os.OpenFile(spec.CheckFrameLogPath, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o600)
		if oErr == nil {
			_, _ = f.Write(append(b, '\n'))
			_ = f.Close()
		}
	}

	switch spec.Mode {
	case "eof_check":
		_, _ = fmt.Fprintln(os.Stderr, "simulated crash during check")
		return 1
	case "bad_frame":
		_, _ = outFile.WriteString("{broken\n")
		return 0
	case "hang_check", "leak_child":
		if spec.ReadyFilePath != "" {
			writeTestFileAtomic(spec.ReadyFilePath, []byte("ready\n"))
		}
		time.Sleep(15 * time.Second)
		return 0
	}

	if spec.SleepMS > 0 {
		time.Sleep(time.Duration(spec.SleepMS) * time.Millisecond)
	}

	if spec.ProofGetKey != "" {
		writeJSON(workerProofGetReq{Op: "proof_get", ID: 1, Key: spec.ProofGetKey})
		rLine, rErr := reader.ReadBytes('\n')
		if rErr == nil && spec.ProofReplyPath != "" {
			_ = os.WriteFile(spec.ProofReplyPath, rLine, 0o600)
		}
	}

	isOK := true
	if spec.CheckOK != nil {
		isOK = *spec.CheckOK
	}
	if spec.Mode == "fail" || spec.FailModules[checkReq.Module] {
		isOK = false
	}

	var oleanParts []string
	if (isOK || spec.EmitBadParts) && checkReq.EmitOleanBase != "" {
		_ = os.MkdirAll(filepath.Dir(checkReq.EmitOleanBase), 0o700)
		_ = os.WriteFile(checkReq.EmitOleanBase, []byte("fake-olean-"+checkReq.Module), 0o600)
		oleanParts = []string{checkReq.EmitOleanBase}
	}

	expHash := spec.ExportHash
	if h, ok := spec.ExportHashByMod[checkReq.Module]; ok {
		expHash = h
	}
	if expHash == "" {
		sum := sha256.Sum256([]byte(checkReq.Module + ":" + checkReq.Content))
		expHash = hex.EncodeToString(sum[:])
	}
	axDigest := spec.AxiomDigest
	if axDigest == "" {
		axDigest = expHash
	}
	diags := spec.Diags
	if dm, ok := spec.DiagsByMod[checkReq.Module]; ok {
		diags = dm
	}

	writeJSON(workerCheckResp{
		Op:                   "check_resp",
		ReqID:                checkReq.ReqID,
		OK:                   isOK,
		TheoremsTotal:        spec.TheoremsTotal,
		TheoremHits:          spec.TheoremHits,
		SorryCount:           spec.SorryCount,
		SorryDecls:           spec.SorryDecls,
		OleanParts:           oleanParts,
		OleanExportHash:      expHash,
		PrivateExportHash:    expHash,
		ModuleAutomationHash: expHash,
		AxiomDigest:          axDigest,
		Diags:                diags,
		PeakAnonBytes:        spec.PeakAnonBytes,
		StoredProofs:         spec.StoredProofs,
	})

	// Wait briefly for shutdown frame / EOF.
	_, _ = io.ReadAll(os.Stdin)
	return 0
}

var fakeWorkerSeq int
var fakeWorkerMu sync.Mutex

func makeFakeWorker(t testing.TB, spec fakeWorkerSpec) string {
	t.Helper()
	fakeWorkerMu.Lock()
	fakeWorkerSeq++
	id := fakeWorkerSeq
	fakeWorkerMu.Unlock()

	dir := t.TempDir()
	bin := filepath.Join(dir, fmt.Sprintf("%s%d", fakeWorkerPrefix, id))
	exe, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	if err := os.Symlink(exe, bin); err != nil {
		t.Fatalf("symlink fake worker: %v", err)
	}
	b, err := json.Marshal(spec)
	if err != nil {
		t.Fatalf("marshal fake worker spec: %v", err)
	}
	if err := os.WriteFile(bin+".json", b, 0o600); err != nil {
		t.Fatalf("write fake worker spec: %v", err)
	}
	return bin
}

func makeFakeProject(t testing.TB, files map[string]string) (projDir, cacheDir string, baseEnv []string) {
	t.Helper()
	root := t.TempDir()
	elanHome := filepath.Join(root, "elan")
	tcID := "leanprover/lean4:v4.99.0-test"
	san := "leanprover--lean4---v4.99.0-test"
	sys := filepath.Join(elanHome, "toolchains", san)
	for _, d := range []string{filepath.Join(sys, "bin"), filepath.Join(sys, "lib", "lean")} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatalf("mkdir toolchain dir: %v", err)
		}
	}
	for _, b := range []string{"lean", "leanc", "lake"} {
		if err := os.WriteFile(filepath.Join(sys, "bin", b), []byte("#!/bin/sh\nexit 0\n"), 0o755); err != nil {
			t.Fatalf("write fake %s: %v", b, err)
		}
	}
	if err := os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init"), 0o644); err != nil {
		t.Fatalf("write Init.olean: %v", err)
	}

	projDir = filepath.Join(root, "proj")
	if err := os.MkdirAll(projDir, 0o755); err != nil {
		t.Fatalf("mkdir proj: %v", err)
	}
	if err := os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte(tcID+"\n"), 0o644); err != nil {
		t.Fatalf("write lean-toolchain: %v", err)
	}
	if _, hasLake := files["lakefile.toml"]; !hasLake {
		if _, hasLeanLake := files["lakefile.lean"]; !hasLeanLake {
			lakeToml := "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n\n[[lean_lib]]\nname = \"Demo\"\n"
			if err := os.WriteFile(filepath.Join(projDir, "lakefile.toml"), []byte(lakeToml), 0o644); err != nil {
				t.Fatalf("write lakefile.toml: %v", err)
			}
		}
	}
	for rel, content := range files {
		p := filepath.Join(projDir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", p, err)
		}
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatalf("write %s: %v", p, err)
		}
	}
	cacheDir = filepath.Join(root, "cache")
	pathVal := os.Getenv("PATH")
	if pathVal == "" {
		pathVal = "/usr/bin:/bin"
	}
	baseEnv = []string{
		"PATH=" + pathVal,
		"HOME=" + root,
		"ELAN_HOME=" + elanHome,
		"LAKE_CACHE_DIR=/should/be/cleared",
	}
	return projDir, cacheDir, baseEnv
}

func validLFPCv5Payload(name string) string {
	return fmt.Sprintf(`{"schema":"LFPCv8","records":[{"added":[{"n":["s",null,%q],"l":[],"t":"abcd"}],"own_aux":[],"deps":[],"field_lookups":[],"decl_axioms":[],"sorry_decls":[],"diags":[]}]}`, name)
}

func countLines(t *testing.T, p string) int {
	t.Helper()
	b, err := os.ReadFile(p)
	if err != nil {
		if os.IsNotExist(err) {
			return 0
		}
		t.Fatalf("read %s: %v", p, err)
	}
	trimmed := strings.TrimSpace(string(b))
	if trimmed == "" {
		return 0
	}
	return len(strings.Split(trimmed, "\n"))
}

func writeHostJSON(t *testing.T, cacheDir, body string) {
	t.Helper()
	if err := os.MkdirAll(cacheDir, 0o700); err != nil {
		t.Fatalf("mkdir cacheDir: %v", err)
	}
	if err := os.WriteFile(filepath.Join(cacheDir, tickets.HostLimitsFile), []byte(body), 0o600); err != nil {
		t.Fatalf("write host.json: %v", err)
	}
}

func TestValidationRejectsInvalidInputs(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a : Nat := 1\n",
		"README.txt":  "not lean\n",
	})
	outsideDir := t.TempDir()
	outsideFile := filepath.Join(outsideDir, "Outside.lean")
	if err := os.WriteFile(outsideFile, []byte("def x := 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	escLink := filepath.Join(projDir, "Demo", "Escape.lean")
	if err := os.Symlink(outsideFile, escLink); err != nil {
		t.Fatal(err)
	}
	brokenLink := filepath.Join(projDir, "Demo", "Broken.lean")
	if err := os.Symlink(filepath.Join(outsideDir, "no-such.lean"), brokenLink); err != nil {
		t.Fatal(err)
	}
	realFile := filepath.Join(outsideDir, "notdir")
	if err := os.WriteFile(realFile, []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}
	sharedLink := filepath.Join(outsideDir, "shared-sym")
	if err := os.Symlink(projDir, sharedLink); err != nil {
		t.Fatal(err)
	}
	baseCfg := abstract.Config{
		ProjectDir: abstract.DirPath(projDir),
		CacheDir:   abstract.DirPath(cacheDir),
	}

	cases := []struct {
		name string
		cfg  abstract.Config
		req  abstract.CheckRequest
		want abstract.ErrorKind
	}{
		{
			name: "empty_project_dir",
			cfg:  abstract.Config{CacheDir: abstract.DirPath(cacheDir)},
			req:  abstract.CheckRequest{CheckAll: true},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "missing_project_dir",
			cfg:  abstract.Config{ProjectDir: abstract.DirPath(filepath.Join(outsideDir, "missing")), CacheDir: abstract.DirPath(cacheDir)},
			req:  abstract.CheckRequest{CheckAll: true},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "file_as_project_dir",
			cfg:  abstract.Config{ProjectDir: abstract.DirPath(realFile), CacheDir: abstract.DirPath(cacheDir)},
			req:  abstract.CheckRequest{CheckAll: true},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "file_as_cache_dir",
			cfg:  abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(realFile)},
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "nul_in_project_dir",
			cfg:  abstract.Config{ProjectDir: abstract.DirPath(projDir + "\x00"), CacheDir: abstract.DirPath(cacheDir)},
			req:  abstract.CheckRequest{CheckAll: true},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "negative_queue_wait",
			cfg:  abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: -time.Second},
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "negative_module_timeout",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, ModuleTimeout: -time.Millisecond},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "negative_max_ram_per_file",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: -1},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "overflow_max_ram_per_file",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: abstract.MiB(maxAllowedMiB + 1)},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "empty_targets_no_checkall_no_stdin",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "stdin_content_without_stdin_file",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{StdinContent: []byte("def x := 1\n")},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "stdin_with_check_all",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{CheckAll: true, StdinFile: "Demo/A.lean", StdinContent: []byte("def x := 1\n")},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "stdin_non_lean_ext",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{StdinFile: "README.txt", StdinContent: []byte("x")},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "stdin_mismatched_target",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{StdinFile: "Demo/A.lean", Targets: []abstract.FilePath{"Demo/Other.lean"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "stdin_path_traversal",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{StdinFile: "../Outside.lean", StdinContent: []byte("def x := 1\n")},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "stdin_symlink_escape",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{StdinFile: "Demo/Escape.lean", StdinContent: []byte("def x := 1\n")},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_traversal",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"../Outside.lean"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_abs_outside",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{abstract.FilePath(outsideFile)}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_symlink_escape",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Escape.lean"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_broken_symlink",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Broken.lean"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_non_lean_file",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"README.txt"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_dir_contains_escaping_symlink",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_missing",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/DoesNotExist.lean"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "target_empty_string",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"  "}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "bad_forward_env_key_equals",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, ForwardEnvKeys: []string{"FOO=bar"}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "bad_forward_env_key_empty",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, ForwardEnvKeys: []string{""}},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "missing_shared_deps_dir",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SharedDepsDir: abstract.DirPath(filepath.Join(outsideDir, "no-donor"))},
			want: abstract.ErrMissingDep,
		},
		{
			name: "symlink_shared_deps_dir",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SharedDepsDir: abstract.DirPath(sharedLink)},
			want: abstract.ErrInvalidInput,
		},
		{
			name: "file_shared_deps_dir",
			cfg:  baseCfg,
			req:  abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SharedDepsDir: abstract.DirPath(realFile)},
			want: abstract.ErrInvalidInput,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res := Check(context.Background(), tc.cfg, tc.req, WithBaseEnv(baseEnv))
			if res.Passed {
				t.Fatalf("expected failure, got Passed=true")
			}
			if res.Failure == nil || res.Failure.Kind != tc.want {
				t.Fatalf("got Failure=%+v, want kind=%q", res.Failure, tc.want)
			}
		})
	}

	// Ensure cache directory was never created during input validation failures.
	if _, err := os.Stat(cacheDir); !os.IsNotExist(err) {
		t.Fatalf("expected cacheDir not created on validation failure, got err=%v", err)
	}
}

func TestTransitiveImportSymlinkEscapeRejected(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Main.lean": "import Demo.Esc\ndef x := 1\n",
	})
	outside := filepath.Join(t.TempDir(), "Esc.lean")
	if err := os.WriteFile(outside, []byte("def e := 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(projDir, "Demo", "Esc.lean")); err != nil {
		t.Fatal(err)
	}
	callLog := filepath.Join(t.TempDir(), "calls")
	bin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog})
	res := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Main.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
	)
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("expected ErrInvalidInput for escaping import symlink, got %+v", res)
	}
	if countLines(t, callLog) != 0 {
		t.Fatalf("worker must not spawn for escaping symlink import")
	}
}

func TestFailFastTotalRamNeverClamps(t *testing.T) {
	t.Run("explicit_request_exceeds_host", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a := 1\n",
		})
		writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 1024}`)
		callLog := filepath.Join(t.TempDir(), "calls")
		bin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog})

		res := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 2048},
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin),
		)
		if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded || res.Failure.Retryable {
			t.Fatalf("expected non-retryable ErrTotalRamExceeded, got passed=%v failure=%+v", res.Passed, res.Failure)
		}
		if countLines(t, callLog) != 0 {
			t.Fatalf("expected zero worker spawns on ErrTotalRamExceeded, got %d", countLines(t, callLog))
		}
	})

	t.Run("project_proof_memory_json_exceeds_host", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean":        "def a := 1\n",
			".proof-memory.json": `{"max_private_mb": 4096}`,
		})
		writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 2048}`)
		callLog := filepath.Join(t.TempDir(), "calls")
		bin := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog})

		res := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin),
		)
		if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded || res.Failure.Retryable {
			t.Fatalf("expected ErrTotalRamExceeded from .proof-memory.json, got %+v", res.Failure)
		}
		if countLines(t, callLog) != 0 {
			t.Fatalf("worker must not spawn when .proof-memory.json exceeds host max_total_ram_mib")
		}
	})

	t.Run("explicit_lower_override_overrides_proof_memory_json", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean":        "def a := 1\n",
			".proof-memory.json": `{"max_private_mb": 4096}`,
		})
		writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 2048}`)
		frameLog := filepath.Join(t.TempDir(), "frames.jsonl")
		bin := makeFakeWorker(t, fakeWorkerSpec{CheckFrameLogPath: frameLog})

		res := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 512, SkipReverseDeps: true},
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin),
		)
		if !res.Passed || res.Failure != nil {
			t.Fatalf("expected pass with explicit MaxRamPerFileMiB=512, got %+v", res)
		}
		data, err := os.ReadFile(frameLog)
		if err != nil {
			t.Fatal(err)
		}
		var cf workerCheckFrame
		if err := json.Unmarshal(data, &cf); err != nil {
			t.Fatal(err)
		}
		wantBytes := int64(512) * 1024 * 1024
		if cf.LimitAnonBytes != wantBytes {
			t.Fatalf("worker limit_anon_bytes=%d, want %d", cf.LimitAnonBytes, wantBytes)
		}
		if !cf.VerifyCodegen {
			t.Fatalf("expected verify_codegen=true by default")
		}
	})

	t.Run("invalid_proof_memory_json_rejected", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean":        "def a := 1\n",
			".proof-memory.json": `{"max_private_mb": 16}`, // below min 64
		})
		res := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			WithBaseEnv(baseEnv),
		)
		if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("expected ErrInvalidInput for bad .proof-memory.json, got %+v", res.Failure)
		}
	})

	t.Run("invalid_host_json_rejected", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a := 1\n",
		})
		writeHostJSON(t, cacheDir, `{"unknown_field": 123}`)
		res := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			WithBaseEnv(baseEnv),
		)
		if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("expected ErrInvalidInput for bad host.json, got %+v", res.Failure)
		}
	})

	t.Run("default_claim_uses_host_limit_or_zero_when_unlimited", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a := 1\n",
		})
		frameLog := filepath.Join(t.TempDir(), "frames.jsonl")
		bin := makeFakeWorker(t, fakeWorkerSpec{CheckFrameLogPath: frameLog})

		// Host unlimited -> claimMiB == 0 -> limit_anon_bytes == 0.
		res := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin),
		)
		if !res.Passed {
			t.Fatalf("unexpected failure: %+v", res)
		}
		var cf workerCheckFrame
		raw, err := os.ReadFile(frameLog)
		if err != nil {
			t.Fatal(err)
		}
		if err := json.Unmarshal(raw, &cf); err != nil {
			t.Fatal(err)
		}
		if cf.LimitAnonBytes != 0 {
			t.Fatalf("expected limit_anon_bytes=0 when unlimited, got %d", cf.LimitAnonBytes)
		}

		// With host.json max_total_ram_mib = 1536 and no project config -> defaults to 1536.
		cache2 := filepath.Join(t.TempDir(), "cache2")
		writeHostJSON(t, cache2, `{"max_total_ram_mib": 1536}`)
		frameLog2 := filepath.Join(t.TempDir(), "frames2.jsonl")
		bin2 := makeFakeWorker(t, fakeWorkerSpec{CheckFrameLogPath: frameLog2})
		res2 := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cache2)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin2),
		)
		if !res2.Passed {
			t.Fatalf("unexpected failure: %+v", res2)
		}
		raw2, err := os.ReadFile(frameLog2)
		if err != nil {
			t.Fatal(err)
		}
		var cf2 workerCheckFrame
		if err := json.Unmarshal(raw2, &cf2); err != nil {
			t.Fatal(err)
		}
		if cf2.LimitAnonBytes != 1536*mibBytes {
			t.Fatalf("expected default limit_anon_bytes=%d, got %d", 1536*mibBytes, cf2.LimitAnonBytes)
		}
	})
}

func TestEnvScrubbingAndLakeCacheDirCleared(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	baseEnv = append(baseEnv,
		"MY_SECRET_TOKEN=topsecret",
		"UNRELATED_VAR=hidden",
		"CUSTOM_BUILD_FLAG=enabled",
		"EXPLICIT_TOKEN=opted-in",
		"LAKE_CACHE_DIR=/bad/lake/cache",
		"LEAN_PATH=/bad/lean/path",
		"LEAN_FAST_INTERNAL=dropme",
	)
	envDump := filepath.Join(t.TempDir(), "env.txt")
	bin := makeFakeWorker(t, fakeWorkerSpec{EnvDumpPath: envDump})

	res := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Demo/A.lean"},
			SkipReverseDeps: true,
			ForwardEnvKeys:  []string{"CUSTOM_BUILD_FLAG", "EXPLICIT_TOKEN", "LAKE_CACHE_DIR"},
		},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
	)
	if !res.Passed {
		t.Fatalf("unexpected failure: %+v", res)
	}
	raw, err := os.ReadFile(envDump)
	if err != nil {
		t.Fatal(err)
	}
	envMap := map[string]string{}
	for _, line := range strings.Split(strings.TrimSpace(string(raw)), "\n") {
		if k, v, ok := strings.Cut(line, "="); ok {
			envMap[k] = v
		}
	}
	if v, ok := envMap["LAKE_CACHE_DIR"]; !ok || v != "" {
		t.Fatalf("expected LAKE_CACHE_DIR=\"\", got ok=%v val=%q", ok, v)
	}
	if _, ok := envMap["MY_SECRET_TOKEN"]; ok {
		t.Fatalf("secret env var leaked into worker")
	}
	if _, ok := envMap["UNRELATED_VAR"]; ok {
		t.Fatalf("unrelated env var leaked into worker")
	}
	if _, ok := envMap["LEAN_PATH"]; ok {
		t.Fatalf("unsafe LEAN_PATH leaked into worker")
	}
	if _, ok := envMap["LEAN_FAST_INTERNAL"]; ok {
		t.Fatalf("internal LEAN_FAST_* var leaked into worker")
	}
	if envMap["CUSTOM_BUILD_FLAG"] != "enabled" {
		t.Fatalf("forwarded CUSTOM_BUILD_FLAG=%q, want enabled", envMap["CUSTOM_BUILD_FLAG"])
	}
	if envMap["EXPLICIT_TOKEN"] != "opted-in" {
		t.Fatalf("forwarded EXPLICIT_TOKEN=%q, want opted-in", envMap["EXPLICIT_TOKEN"])
	}
}

func TestQueueWaitAndQueueTimeout(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 1024, "max_concurrent_checks": 1}`)

	holder, _, f := tickets.AcquireCheck(context.Background(), cacheDir, 1024, 0)
	if f != nil {
		t.Fatalf("acquire holder ticket: %+v", f)
	}
	defer func() { _ = holder.Release() }()

	// Contending check times out with ErrQueueTimedOut (retryable).
	res := Check(
		context.Background(),
		abstract.Config{
			ProjectDir:   abstract.DirPath(projDir),
			CacheDir:     abstract.DirPath(cacheDir),
			MaxQueueWait: 80 * time.Millisecond,
		},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 512},
		WithBaseEnv(baseEnv),
	)
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrQueueTimedOut || !res.Failure.Retryable {
		t.Fatalf("expected retryable ErrQueueTimedOut, got %+v", res)
	}
	if res.QueueWait < 50*time.Millisecond {
		t.Fatalf("expected non-trivial QueueWait >= 50ms, got %s", res.QueueWait)
	}

	bin := makeFakeWorker(t, fakeWorkerSpec{})
	ticketsDir := filepath.Join(cacheDir, "tickets")
	releaseDone := make(chan struct{})
	go func() {
		defer close(releaseDone)
		deadline := time.Now().Add(2 * time.Second)
		for time.Now().Before(deadline) {
			if ents, err := os.ReadDir(ticketsDir); err == nil {
				for _, e := range ents {
					if strings.HasPrefix(e.Name(), "slot-wait-") || strings.HasPrefix(e.Name(), "wait-") {
						time.Sleep(60 * time.Millisecond)
						_ = holder.Release()
						return
					}
				}
			}
			time.Sleep(5 * time.Millisecond)
		}
		_ = holder.Release()
	}()
	res2 := Check(
		context.Background(),
		abstract.Config{
			ProjectDir:   abstract.DirPath(projDir),
			CacheDir:     abstract.DirPath(cacheDir),
			MaxQueueWait: 2 * time.Second,
		},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 512, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
	)
	<-releaseDone
	if !res2.Passed || res2.Failure != nil {
		t.Fatalf("expected pass after holder released, got %+v", res2)
	}
	if res2.QueueWait < 50*time.Millisecond {
		t.Fatalf("expected QueueWait >= 50ms, got %s", res2.QueueWait)
	}

	// After Check returns, ticket must be released cleanly.
	snap, err := tickets.Inspect(cacheDir)
	if err != nil {
		t.Fatalf("inspect tickets: %v", err)
	}
	if snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 {
		t.Fatalf("expected 0 active tickets after Check return, got %+v", snap)
	}
}

func TestContextCanceledBeforeAndDuring(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	canceledCtx, cancel := context.WithCancel(context.Background())
	cancel()

	res := Check(
		canceledCtx,
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
		WithBaseEnv(baseEnv),
	)
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled {
		t.Fatalf("expected ErrCanceled before start, got %+v", res.Failure)
	}

	// Already expired context deadline returns ErrTimedOut.
	dlCtx, cancelDL := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
	defer cancelDL()
	resDL := Check(
		dlCtx,
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
		WithBaseEnv(baseEnv),
	)
	if resDL.Passed || resDL.Failure == nil || resDL.Failure.Kind != abstract.ErrTimedOut {
		t.Fatalf("expected ErrTimedOut for expired deadline, got %+v", resDL.Failure)
	}

	// Cancel mid-flight during a hung worker check + spawned grandchild process.
	tmpDir := t.TempDir()
	pidFile := filepath.Join(tmpDir, "worker.pid")
	childPIDFile := filepath.Join(tmpDir, "child.pid")
	readyFile := filepath.Join(tmpDir, "ready")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		Mode:             "leak_child",
		PIDFilePath:      pidFile,
		ChildPIDFilePath: childPIDFile,
		ReadyFilePath:    readyFile,
	})
	midCtx, cancelMid := context.WithCancel(context.Background())
	defer cancelMid()
	waitCtx, cancelWait := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancelWait()
	var canceledAt atomic.Int64
	waitDone := make(chan struct{})
	go func() {
		defer close(waitDone)
		if waitForFiles(waitCtx, nil, pidFile, childPIDFile, readyFile) {
			canceledAt.Store(time.Now().UnixNano())
		}
		cancelMid()
	}()
	resMid := Check(
		midCtx,
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
	)
	cancelWait()
	<-waitDone
	ts := canceledAt.Load()
	if ts == 0 {
		t.Fatalf("worker did not reach ready state before cancel: %+v", resMid)
	}
	if resMid.Passed || resMid.Failure == nil || resMid.Failure.Kind != abstract.ErrCanceled {
		t.Fatalf("expected ErrCanceled mid-flight, got %+v", resMid)
	}
	if elapsed := time.Since(time.Unix(0, ts)); elapsed > 5*time.Second {
		t.Fatalf("cancellation took too long: %s", elapsed)
	}
	assertProcessDeadFromFile(t, pidFile)
	assertProcessDeadFromFile(t, childPIDFile)
}

func TestModuleTimeoutKillsWorkerAndGrandchild(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	tmpDir := t.TempDir()
	pidFile := filepath.Join(tmpDir, "worker.pid")
	childPIDFile := filepath.Join(tmpDir, "child.pid")
	readyFile := filepath.Join(tmpDir, "ready")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		Mode:             "leak_child",
		PIDFilePath:      pidFile,
		ChildPIDFilePath: childPIDFile,
		ReadyFilePath:    readyFile,
	})
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	var firedAt atomic.Int64
	res := Check(
		ctx,
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Demo/A.lean"},
			ModuleTimeout:   50 * time.Millisecond,
			SkipReverseDeps: true,
		},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
		withTimeoutAfterFiles(&firedAt, pidFile, childPIDFile, readyFile),
	)
	if firedAt.Load() == 0 {
		t.Fatalf("module timeout never fired after worker startup: %+v", res)
	}
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut || !res.Failure.Retryable {
		t.Fatalf("expected retryable ErrTimedOut, got %+v", res)
	}
	if len(res.Modules) != 1 || res.Modules[0].Failure == nil || res.Modules[0].Failure.Kind != abstract.ErrTimedOut {
		t.Fatalf("expected module timeout failure, got %+v", res.Modules)
	}
	assertProcessDeadFromFile(t, pidFile)
	assertProcessDeadFromFile(t, childPIDFile)
}

func TestEarlyExitWorkerSweepsGrandchild(t *testing.T) {
	cases := []struct {
		name      string
		mode      string
		linuxOnly bool
	}{
		{name: "no_inherited_pipes", mode: "leak_child_early_exit"},
		{name: "inherited_stderr_pipe", mode: "leak_child_early_exit_stderr", linuxOnly: true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if tc.linuxOnly && runtime.GOOS != "linux" {
				t.Skip("Linux waitid(WNOWAIT) unblocks stderr pipe before cmd.Wait")
			}
			projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
				"Demo/A.lean": "def a := 1\n",
			})
			pidFile := filepath.Join(t.TempDir(), "worker.pid")
			childPIDFile := filepath.Join(t.TempDir(), "child.pid")
			bin := makeFakeWorker(t, fakeWorkerSpec{
				Mode:             tc.mode,
				PIDFilePath:      pidFile,
				ChildPIDFilePath: childPIDFile,
			})
			start := time.Now()
			res := Check(
				context.Background(),
				abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
				abstract.CheckRequest{
					Targets:         []abstract.FilePath{"Demo/A.lean"},
					SkipReverseDeps: true,
				},
				WithBaseEnv(baseEnv),
				withWorkerBinary(bin),
			)
			if res.Passed || res.Failure == nil {
				t.Fatalf("expected failure for early-exit worker, got %+v", res)
			}
			if !strings.Contains(res.Failure.Message, "worker exited after spawning child") {
				t.Fatalf("expected worker stderr preserved in failure message, got %q", res.Failure.Message)
			}
			if elapsed := time.Since(start); elapsed > 5*time.Second {
				t.Fatalf("early-exit worker check took too long (%s); stderr pipe hung on grandchild", elapsed)
			}
			if _, err := os.Stat(childPIDFile); err != nil {
				t.Fatalf("expected child pid file to be written: %v", err)
			}
			assertProcessDeadFromFile(t, pidFile)
			assertProcessDeadFromFile(t, childPIDFile)
		})
	}

	t.Run("graceful_pass_with_orphan_child", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a := 1\n",
		})
		pidFile := filepath.Join(t.TempDir(), "worker.pid")
		childPIDFile := filepath.Join(t.TempDir(), "child.pid")
		bin := makeFakeWorker(t, fakeWorkerSpec{
			Mode:             "leak_child_graceful",
			PIDFilePath:      pidFile,
			ChildPIDFilePath: childPIDFile,
		})
		res := Check(
			context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{
				Targets:         []abstract.FilePath{"Demo/A.lean"},
				SkipReverseDeps: true,
			},
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin),
		)
		if !res.Passed || res.Failure != nil {
			t.Fatalf("expected passing check with graceful exit, got %+v", res)
		}
		if _, err := os.Stat(childPIDFile); err != nil {
			t.Fatalf("expected child pid file to be written: %v", err)
		}
		assertProcessDeadFromFile(t, pidFile)
		assertProcessDeadFromFile(t, childPIDFile)
	})
}

func TestFileRamExceededWatchdogAndSelfReported(t *testing.T) {
	t.Run("watchdog_kills_oversized_worker", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a := 1\n",
		})
		pidFile := filepath.Join(t.TempDir(), "worker.pid")
		bin := makeFakeWorker(t, fakeWorkerSpec{
			Mode:        "hang_check",
			PIDFilePath: pidFile,
		})
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		req := abstract.CheckRequest{
			Targets:          []abstract.FilePath{"Demo/A.lean"},
			MaxRamPerFileMiB: 10,
			SkipReverseDeps:  true,
		}
		res := Check(
			context.Background(), cfg, req,
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin),
			withSampleInterval(10*time.Millisecond),
			withMemSampleFn(func(pid, pgid int) int64 {
				data, err := os.ReadFile(pidFile)
				if err != nil || strings.TrimSpace(string(data)) == "" {
					return 2 * mibBytes
				}
				return 16 * mibBytes
			}),
		)
		if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrFileRamExceeded || res.Failure.Retryable {
			t.Fatalf("expected ErrFileRamExceeded, got %+v", res)
		}
		if len(res.Modules) != 1 || res.Modules[0].PeakRamMiB != 16 || res.Modules[0].Failure == nil || res.Modules[0].Failure.Kind != abstract.ErrFileRamExceeded {
			t.Fatalf("unexpected module result: %+v", res.Modules)
		}
		assertProcessDeadFromFile(t, pidFile)
	})

	t.Run("worker_reported_peak_cleans_emitted_artifacts", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a := 1\n",
		})
		proofKey := strings.Repeat("ab", 32)
		bin := makeFakeWorker(t, fakeWorkerSpec{
			PeakAnonBytes: 25 * mibBytes,
			StoredProofs:  []workerStoredProof{{Key: proofKey, Payload: validLFPCv5Payload("a")}},
		})
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		res := Check(
			context.Background(), cfg,
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 20, SkipReverseDeps: true},
			WithBaseEnv(baseEnv),
			withWorkerBinary(bin),
			withMemSampleFn(func(pid, pgid int) int64 { return 2 * mibBytes }),
		)
		if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrFileRamExceeded {
			t.Fatalf("expected ErrFileRamExceeded on completion peak, got %+v", res)
		}
		if res.Modules[0].PeakRamMiB != 25 {
			t.Fatalf("PeakRamMiB=%d, want 25", res.Modules[0].PeakRamMiB)
		}
		// Proof & module MUST NOT be persisted when RAM cap was exceeded.
		st, err := store.OpenReadOnly(context.Background(), cacheDir)
		if err != nil {
			t.Fatalf("OpenReadOnly: %v", err)
		}
		defer func() { _ = st.Close() }()
		stats, err := st.Stats(context.Background())
		if err != nil {
			t.Fatal(err)
		}
		if stats.CachedModules != 0 || stats.CachedProofs != 0 {
			t.Fatalf("over-RAM run leaked cached artifacts: %+v", stats)
		}
	})

	if runtime.GOOS == "linux" {
		t.Run("linux_real_rss_anon_exceeds_limit", func(t *testing.T) {
			projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
				"Demo/A.lean": "def a := 1\n",
			})
			bin := makeFakeWorker(t, fakeWorkerSpec{
				AllocMiB: 18,
				SleepMS:  250,
			})
			res := Check(
				context.Background(),
				abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
				abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 4, SkipReverseDeps: true},
				WithBaseEnv(baseEnv),
				withWorkerBinary(bin),
				withSampleInterval(10*time.Millisecond),
			)
			if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrFileRamExceeded {
				t.Fatalf("expected real Linux RssAnon kill ErrFileRamExceeded, got %+v", res)
			}
			if len(res.Modules) != 1 || res.Modules[0].PeakRamMiB < 5 {
				t.Fatalf("expected PeakRamMiB >= 5, got %+v", res.Modules)
			}
		})
	}
}

func TestProofCacheRPCAndValidation(t *testing.T) {
	if validateLFPCv5Payload([]byte(`not json`)) {
		t.Fatal("accepted non-JSON proof payload")
	}
	if validateLFPCv5Payload([]byte(`{"schema":"LFPCv7","records":[]}`)) {
		t.Fatal("accepted stale LFPCv7 proof schema version")
	}
	if validateLFPCv5Payload([]byte(`{"schema":"LFPCv8","records":[{"added":[],"deps":[],"field_lookups":[],"decl_axioms":[],"sorry_decls":[],"diags":[]}]}`)) {
		t.Fatal("accepted LFPCv8 record missing own_aux")
	}
	if validateLFPCv5Payload([]byte(`{"schema":"LFPCv8","records":[{"added":[],"own_aux":[],"deps":[],"decl_axioms":[],"sorry_decls":[],"diags":[]}]}`)) {
		t.Fatal("accepted LFPCv8 record missing field_lookups")
	}
	if validateLFPCv5Payload([]byte(`{"schema":"LFPCv8","records":[{"added":[],"own_aux":[],"deps":[],"field_lookups":[],"decl_axioms":[],"sorry_decls":[],"diags":[{"s":"error"}]}]}`)) {
		t.Fatal("accepted proof record containing error diag")
	}
	if !validateLFPCv5Payload([]byte(validLFPCv5Payload("foo"))) {
		t.Fatal("rejected valid LFPCv8 payload")
	}
	if isValidProofKey("") || isValidProofKey("zzzz") || !isValidProofKey("deadbeef") {
		t.Fatal("isValidProofKey mismatch")
	}

	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	goodKey := strings.Repeat("1a", 32)
	goodPayload := validLFPCv5Payload("Demo.thm")
	badKey := strings.Repeat("2b", 32)

	// Run 1: stores valid LFPCv5 proof, rejects invalid proof key/payload.
	bin1 := makeFakeWorker(t, fakeWorkerSpec{
		TheoremsTotal: 2,
		TheoremHits:   0,
		StoredProofs: []workerStoredProof{
			{Key: goodKey, Payload: goodPayload},
			{Key: "not-hex!", Payload: goodPayload},
			{Key: badKey, Payload: `{"schema":"WRONG","records":[]}`},
		},
	})
	res1 := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin1),
	)
	if !res1.Passed || res1.Modules[0].TheoremsTotal != 2 || res1.Modules[0].TheoremsReused != 0 {
		t.Fatalf("unexpected run 1 result: %+v", res1)
	}

	// Verify DB holds only goodKey, not badKey. Also seed a corrupt entry directly to prove proof_get filters it.
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	if _, found, err := st.GetProof(context.Background(), goodKey); err != nil || !found {
		t.Fatalf("expected goodKey in store, found=%v err=%v", found, err)
	}
	if _, found, err := st.GetProof(context.Background(), badKey); err != nil || found {
		t.Fatalf("badKey must not be stored, found=%v err=%v", found, err)
	}
	corruptKey := strings.Repeat("3c", 32)
	if err := st.PutProof(context.Background(), corruptKey, []byte(`{"schema":"BAD"}`)); err != nil {
		t.Fatal(err)
	}
	_ = st.Close()

	// Edit Demo/A.lean so CAS misses and worker calls proof_get RPC for goodKey.
	if err := os.WriteFile(filepath.Join(projDir, "Demo", "A.lean"), []byte("def a := 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	replyPath := filepath.Join(t.TempDir(), "reply.json")
	bin2 := makeFakeWorker(t, fakeWorkerSpec{
		ProofGetKey:    goodKey,
		ProofReplyPath: replyPath,
		TheoremsTotal:  2,
		TheoremHits:    1,
	})
	res2 := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin2),
	)
	if !res2.Passed || res2.Modules[0].TheoremsReused != 1 {
		t.Fatalf("unexpected run 2 result: %+v", res2)
	}
	replyRaw, err := os.ReadFile(replyPath)
	if err != nil {
		t.Fatal(err)
	}
	var got workerProofGetResp
	if err := json.Unmarshal(replyRaw, &got); err != nil {
		t.Fatal(err)
	}
	if !got.Found || got.Payload != goodPayload {
		t.Fatalf("proof_get reply mismatch: %+v", got)
	}

	// Asking for corruptKey yields found=false.
	if err := os.WriteFile(filepath.Join(projDir, "Demo", "A.lean"), []byte("def a := 3\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	replyPath2 := filepath.Join(t.TempDir(), "reply2.json")
	bin3 := makeFakeWorker(t, fakeWorkerSpec{ProofGetKey: corruptKey, ProofReplyPath: replyPath2})
	res3 := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin3),
	)
	if !res3.Passed {
		t.Fatalf("run 3 failed: %+v", res3)
	}
	raw2, _ := os.ReadFile(replyPath2)
	var got2 workerProofGetResp
	_ = json.Unmarshal(raw2, &got2)
	if got2.Found {
		t.Fatalf("expected corrupt proof record to return found=false, got %+v", got2)
	}
}

func TestWarningSorryBypassCacheAndInfoMapping(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "theorem a : True := by sorry\n",
	})
	callLog := filepath.Join(t.TempDir(), "calls")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		CallCountPath: callLog,
		SorryCount:    1,
		SorryDecls:    []string{"a"},
		Diags: []workerDiagJSON{
			{File: filepath.Join(projDir, "Demo/A.lean"), Line: 1, Col: 8, Severity: "warning", IsSorry: true, Message: "declaration uses `sorry`"},
			{File: filepath.Join(projDir, "Demo/A.lean"), Line: 1, Col: 0, Severity: "information", Message: "Prop"},
		},
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	// Cold check without DenySorry/FailOnWarning -> passes and caches.
	r1 := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !r1.Passed || r1.Modules[0].ModuleCacheHit {
		t.Fatalf("r1=%+v, want pass & cache miss", r1)
	}
	if countLines(t, callLog) != 1 {
		t.Fatalf("expected 1 worker call, got %d", countLines(t, callLog))
	}
	var sawInfo, sawSorry bool
	for _, d := range r1.Modules[0].Diagnostics {
		if d.Severity == abstract.SeverityInfo {
			sawInfo = true
		}
		if d.Severity == abstract.SeverityWarning && d.IsSorry {
			sawSorry = true
		}
		if d.File != "Demo/A.lean" {
			t.Fatalf("expected relative diag path Demo/A.lean, got %q", d.File)
		}
	}
	if !sawInfo || !sawSorry {
		t.Fatalf("missing expected mapped diagnostics: %+v", r1.Modules[0].Diagnostics)
	}

	// Warm CAS hit with DenySorry=true -> MUST FAIL without re-invoking worker.
	r2 := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, DenySorry: true, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if r2.Passed || !r2.Modules[0].ModuleCacheHit || r2.Failure != nil {
		t.Fatalf("expected cached DenySorry failure without infra Failure, got %+v", r2)
	}
	if countLines(t, callLog) != 1 {
		t.Fatalf("warm hit must not re-run worker, calls=%d", countLines(t, callLog))
	}

	// Warm CAS hit with FailOnWarning=true -> MUST FAIL without re-invoking worker.
	r3 := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, FailOnWarning: true, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if r3.Passed || !r3.Modules[0].ModuleCacheHit || r3.Failure != nil {
		t.Fatalf("expected cached FailOnWarning failure, got %+v", r3)
	}
	if countLines(t, callLog) != 1 {
		t.Fatalf("warm hit must not re-run worker, calls=%d", countLines(t, callLog))
	}

	// BypassCache=true MUST re-invoke worker (and drop --proof-cache-rpc).
	argsDump := filepath.Join(t.TempDir(), "args.txt")
	binNoCache := makeFakeWorker(t, fakeWorkerSpec{CallCountPath: callLog, ArgsDumpPath: argsDump})
	r4 := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, BypassCache: true, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(binNoCache))
	if !r4.Passed || r4.Modules[0].ModuleCacheHit {
		t.Fatalf("expected BypassCache fresh check pass, got %+v", r4)
	}
	if countLines(t, callLog) != 2 {
		t.Fatalf("expected worker re-run under BypassCache, calls=%d", countLines(t, callLog))
	}
	argsRaw, _ := os.ReadFile(argsDump)
	if strings.Contains(string(argsRaw), "--proof-cache-rpc") {
		t.Fatalf("BypassCache worker must not receive --proof-cache-rpc: %q", string(argsRaw))
	}
}

func TestStdinVolatileAndReadOnlyProject(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def diskVersion := 1\n",
	})
	diskFile := filepath.Join(projDir, "Demo", "A.lean")
	snapBefore := snapshotTree(t, projDir)

	// Mark ProjectDir and Demo dir read-only to guarantee Check never mutates ProjectDir.
	if err := os.Chmod(filepath.Join(projDir, "Demo"), 0o555); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(projDir, 0o555); err != nil {
		t.Fatal(err)
	}
	defer func() {
		_ = os.Chmod(projDir, 0o755)
		_ = os.Chmod(filepath.Join(projDir, "Demo"), 0o755)
	}()

	frameLog := filepath.Join(t.TempDir(), "frame.jsonl")
	bin := makeFakeWorker(t, fakeWorkerSpec{CheckFrameLogPath: frameLog})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	inMem := []byte("def unsavedBuffer := 42\n")
	res := Check(context.Background(), cfg, abstract.CheckRequest{
		StdinFile:    "Demo/A.lean",
		StdinContent: inMem,
	}, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !res.Passed || len(res.Modules) != 1 || res.Modules[0].ModuleCacheHit {
		t.Fatalf("expected stdin check pass, got %+v", res)
	}
	rawFrame, err := os.ReadFile(frameLog)
	if err != nil {
		t.Fatal(err)
	}
	var cf workerCheckFrame
	if err := json.Unmarshal(rawFrame, &cf); err != nil {
		t.Fatal(err)
	}
	if cf.Content != string(inMem) || cf.EmitOleanBase != "" {
		t.Fatalf("stdin frame mismatch: content=%q emit=%q", cf.Content, cf.EmitOleanBase)
	}
	gotDisk, _ := os.ReadFile(diskFile)
	if string(gotDisk) != "def diskVersion := 1\n" {
		t.Fatalf("disk file mutated: %q", string(gotDisk))
	}

	// Restore permissions for snapshot comparison (compare ignoring dir mode bits changed temporarily).
	_ = os.Chmod(projDir, 0o755)
	_ = os.Chmod(filepath.Join(projDir, "Demo"), 0o755)
	snapAfter := snapshotTree(t, projDir)
	if snapBefore != snapAfter {
		t.Fatalf("ProjectDir mutated!\nbefore:\n%s\nafter:\n%s", snapBefore, snapAfter)
	}
}

func TestEnforceBudgetEvictedUnder24h(t *testing.T) {
	now := time.Unix(1_700_000_000, 0)
	nowMu := sync.Mutex{}
	nowFn := func() time.Time {
		nowMu.Lock()
		defer nowMu.Unlock()
		return now
	}
	advance := func(d time.Duration) {
		nowMu.Lock()
		now = now.Add(d)
		nowMu.Unlock()
	}

	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	// Pre-populate store with large proof rows exceeding 1 MiB.
	st, err := store.Open(cacheDir, store.WithNow(nowFn))
	if err != nil {
		t.Fatal(err)
	}
	bigBlob := make([]byte, 700*1024)
	for i := range bigBlob {
		bigBlob[i] = byte('a' + (i % 26))
	}
	for i := 0; i < 4; i++ {
		if err := st.PutProof(context.Background(), fmt.Sprintf("%064x", i+1), bigBlob); err != nil {
			t.Fatal(err)
		}
		advance(time.Second)
	}
	_ = st.Close()

	// Set tight 1 MiB disk cache budget and run Check -> recent entries (< 24h) evicted.
	writeHostJSON(t, cacheDir, `{"max_cache_disk_mib": 1}`)
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	res := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), WithNow(nowFn), withWorkerBinary(bin),
	)
	if !res.Passed || res.EvictedUnder24h == 0 {
		t.Fatalf("expected EvictedUnder24h > 0 on <24h eviction, got passed=%v evicted=%d failure=%+v",
			res.Passed, res.EvictedUnder24h, res.Failure)
	}
}

func TestFileStampsWarmReuseAcrossSeparateChecks(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Dep.lean":  "def d := 1\n",
		"Demo/User.lean": "import Demo.Dep\ndef u := d\n",
	})
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	// Run 1: cold stamps (misses + writes).
	var m1 stampMetrics
	r1 := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(bin), withStampObserver(func(m stampMetrics) { m1 = m }))
	if !r1.Passed || len(r1.Modules) != 2 {
		t.Fatalf("r1 expected 2 modules (Dep + rippled User), got %+v", r1)
	}
	if m1.misses == 0 || m1.writes == 0 {
		t.Fatalf("expected cold file_stamps misses/writes > 0, got %+v", m1)
	}

	// Verify SQLite file_stamps table persisted rows.
	stats, err := store.StatsOffline(context.Background(), cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	if stats.CachedFileStamps < 2 {
		t.Fatalf("expected >= 2 persisted file_stamps, got %+v", stats)
	}

	// Run 2 (separate Check invocation): unchanged files MUST hit file_stamps with 0 writes.
	var m2 stampMetrics
	r2 := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(bin), withStampObserver(func(m stampMetrics) { m2 = m }))
	if !r2.Passed {
		t.Fatalf("r2 failed: %+v", r2)
	}
	if m2.hits == 0 || m2.writes != 0 {
		t.Fatalf("expected warm file_stamps hit with 0 writes, got %+v", m2)
	}

	depPath := filepath.Join(projDir, "Demo", "Dep.lean")
	if err := os.WriteFile(depPath, []byte("def d := 2 -- edited\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	var m3 stampMetrics
	r3 := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(bin), withStampObserver(func(m stampMetrics) { m3 = m }))
	if !r3.Passed || len(r3.Modules) != 2 {
		t.Fatalf("r3 expected ripple back to User.lean, got %+v", r3)
	}
	if m3.hits == 0 || m3.misses == 0 {
		t.Fatalf("expected both hit (unchanged User.lean) and miss (edited Dep.lean), got %+v", m3)
	}
}

func TestRippleSkipReverseDepsAndUpstreamFailure(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Dep.lean":  "def d := 1\n",
		"Demo/User.lean": "import Demo.Dep\ndef u := d\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	// With SkipReverseDeps: only Dep runs on cold check.
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	rSkip := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !rSkip.Passed || len(rSkip.Modules) != 1 || rSkip.Modules[0].Module != "Demo.Dep" {
		t.Fatalf("expected only Demo.Dep checked with SkipReverseDeps, got %+v", rSkip.Modules)
	}

	// CheckAll checks both; if Dep fails, User is skipped cleanly without calling worker for User.
	cacheFail := filepath.Join(t.TempDir(), "cache-fail")
	callLog := filepath.Join(t.TempDir(), "calls")
	binFail := makeFakeWorker(t, fakeWorkerSpec{
		CallCountPath: callLog,
		FailModules:   map[string]bool{"Demo.Dep": true},
		DiagsByMod: map[string][]workerDiagJSON{
			"Demo.Dep": {{File: "Demo/Dep.lean", Line: 1, Col: 0, Severity: "error", Message: "boom"}},
		},
	})
	rFail := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheFail)},
		abstract.CheckRequest{CheckAll: true},
		WithBaseEnv(baseEnv), withWorkerBinary(binFail),
	)
	if rFail.Passed || rFail.Failure != nil || len(rFail.Modules) != 2 {
		t.Fatalf("expected Passed=false, Failure=nil, 2 modules, got %+v", rFail)
	}
	if countLines(t, callLog) != 1 {
		t.Fatalf("expected downstream User skipped without spawning worker, calls=%d", countLines(t, callLog))
	}
	if rFail.Modules[0].Passed || rFail.Modules[1].Passed {
		t.Fatalf("expected neither module to pass, got %+v", rFail.Modules)
	}
	if rFail.Modules[0].Skipped || !rFail.Modules[1].Skipped {
		t.Fatalf("expected only the downstream module to be skipped, got %+v", rFail.Modules)
	}
}

func TestPartialRecheckTransitiveRippleAndNoopBaselineSkip(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a : Nat := 1\n",
		"Demo/B.lean": "import Demo.A\ndef b : Nat := a + 1\n",
		"Demo/C.lean": "import Demo.B\ndef c : Nat := a + b\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	// 1. Seed baseline for A -> B -> C via CheckAll.
	okBin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.A": "exp-a-v1",
			"Demo.B": "exp-b-stable",
			"Demo.C": "exp-c-v1",
		},
	})
	rInit := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true},
		WithBaseEnv(baseEnv), withWorkerBinary(okBin))
	if !rInit.Passed || len(rInit.Modules) != 3 {
		t.Fatalf("initial CheckAll failed: %+v", rInit)
	}

	// Locate worktree last_hashes.json and verify warm no-op CheckAll & SkipReverseDeps skip rewriting it.
	matches, err := filepath.Glob(filepath.Join(cacheDir, "worktrees", "*", "last_hashes.json"))
	if err != nil || len(matches) != 1 {
		t.Fatalf("expected 1 last_hashes.json, got %v err=%v", matches, err)
	}
	hashesPath := matches[0]
	past := time.Now().Add(-10 * time.Second).Truncate(time.Second)
	if err := os.Chtimes(hashesPath, past, past); err != nil {
		t.Fatal(err)
	}
	for _, req := range []abstract.CheckRequest{
		{CheckAll: true},
		{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
	} {
		rNoop := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(okBin))
		if !rNoop.Passed {
			t.Fatalf("warm no-op %+v failed: %+v", req, rNoop)
		}
		if st, err := os.Stat(hashesPath); err != nil || !st.ModTime().Equal(past) {
			t.Fatalf("warm no-op %+v unexpectedly rewrote last_hashes.json (err=%v, mtime=%v vs %v)", req, err, st.ModTime(), past)
		}
	}

	// 2. Edit A so its export hash changes and breaks transitive consumer C (while B's own export hash stays stable).
	if err := os.WriteFile(filepath.Join(projDir, "Demo", "A.lean"), []byte("def a : Bool := true\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	breakCBin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.A": "exp-a-v2-broken",
			"Demo.B": "exp-b-stable",
		},
		FailModules: map[string]bool{"Demo.C": true},
		DiagsByMod: map[string][]workerDiagJSON{
			"Demo.C": {{File: "Demo/C.lean", Line: 2, Col: 0, Severity: "error", Message: "type mismatch from Demo.A"}},
		},
	})

	// Run `check Demo/A.lean` TWICE: both runs MUST ripple to Demo.C and fail!
	for attempt := 1; attempt <= 2; attempt++ {
		res := Check(context.Background(), cfg, abstract.CheckRequest{
			Targets: []abstract.FilePath{"Demo/A.lean"},
		}, WithBaseEnv(baseEnv), withWorkerBinary(breakCBin))
		if res.Passed || res.Failure != nil {
			t.Fatalf("attempt %d: expected Passed=false Failure=nil on broken transitive ripple, got %+v", attempt, res)
		}
		var sawCFail bool
		for _, m := range res.Modules {
			if m.Module == "Demo.C" && !m.Passed {
				sawCFail = true
			}
		}
		if !sawCFail {
			t.Fatalf("attempt %d: expected Demo.C to fail via ripple, got modules=%+v", attempt, res.Modules)
		}
	}
}

func TestRippleFailureDoesNotCommitUpstreamBaseline(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
		"Demo/C.lean": "import Demo.A\n#check missingName\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	bin := makeFakeWorker(t, fakeWorkerSpec{ExportHash: "d1", FailModules: map[string]bool{"Demo.C": true}})
	if r := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true}, WithBaseEnv(baseEnv), withWorkerBinary(bin)); !r.Passed {
		t.Fatalf("SkipReverseDeps run failed: %+v", r)
	}
	for attempt := 1; attempt <= 2; attempt++ {
		res := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}}, WithBaseEnv(baseEnv), withWorkerBinary(bin))
		if res.Passed || res.Failure != nil || len(res.Modules) != 2 {
			t.Fatalf("attempt %d: expected ripple failure with 2 modules, got %+v", attempt, res)
		}
	}
}

func TestIssue87BaselineDonorIneligibleDoesNotHideBrokenImporter(t *testing.T) {
	t.Run("a_only_branch_then_switch_and_donor_ineligible", func(t *testing.T) {
		donorDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a : Nat := 1\n",
		})
		runGit(t, donorDir, "init")
		runGit(t, donorDir, "add", ".")
		runGit(t, donorDir, "commit", "-m", "c0-a-only")
		runGit(t, donorDir, "branch", "a-only")

		if err := os.WriteFile(filepath.Join(donorDir, "Demo", "B.lean"), []byte("import Demo.A\ndef b : Nat := a + 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		runGit(t, donorDir, "add", ".")
		runGit(t, donorDir, "commit", "-m", "c1-with-b")
		runGit(t, donorDir, "branch", "with-b")

		wtDir := filepath.Join(t.TempDir(), "wt")
		runGit(t, donorDir, "worktree", "add", wtDir, "a-only")
		t.Cleanup(func() {
			_ = exec.Command("git", "-C", donorDir, "worktree", "remove", "--force", wtDir).Run()
		})

		donorCfg := abstract.Config{ProjectDir: abstract.DirPath(donorDir), CacheDir: abstract.DirPath(cacheDir)}
		wtCfg := abstract.Config{ProjectDir: abstract.DirPath(wtDir), CacheDir: abstract.DirPath(cacheDir)}

		// Donor records a clean CheckAll baseline at c1 (A and B both passing at exp-a-v1).
		okV1Bin := makeFakeWorker(t, fakeWorkerSpec{
			ExportHashByMod: map[string]string{"Demo.A": "exp-a-v1", "Demo.B": "exp-b-v1"},
		})
		if r := Check(context.Background(), donorCfg, abstract.CheckRequest{CheckAll: true},
			WithBaseEnv(baseEnv), withWorkerBinary(okV1Bin)); !r.Passed || len(r.Modules) != 2 {
			t.Fatalf("donor CheckAll failed: %+v", r)
		}

		// Worktree checks A on the A-only branch with exp-a-v2 (which will break B on c1).
		if err := os.WriteFile(filepath.Join(wtDir, "Demo", "A.lean"), []byte("def a : Bool := true\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		breakBBin := makeFakeWorker(t, fakeWorkerSpec{
			ExportHashByMod: map[string]string{"Demo.A": "exp-a-v2"},
			FailModules:     map[string]bool{"Demo.B": true},
			DiagsByMod: map[string][]workerDiagJSON{
				"Demo.B": {{File: "Demo/B.lean", Line: 2, Col: 0, Severity: "error", Message: "broken against Demo.A v2"}},
			},
		})
		if r := Check(context.Background(), wtCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			WithBaseEnv(baseEnv), withWorkerBinary(breakBBin)); !r.Passed {
			t.Fatalf("expected A-only branch check to pass, got %+v", r)
		}

		// Switch worktree to c1 and apply the breaking edit to A.
		runGit(t, wtDir, "checkout", "--force", "--detach", "with-b")
		if err := os.WriteFile(filepath.Join(wtDir, "Demo", "A.lean"), []byte("def a : Bool := true\n"), 0o644); err != nil {
			t.Fatal(err)
		}

		// First check sees donor baseline and fails on B.
		if r := Check(context.Background(), wtCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			WithBaseEnv(baseEnv), withWorkerBinary(breakBBin)); r.Passed || r.Failure != nil {
			t.Fatalf("expected check with eligible donor to ripple to broken B, got %+v", r)
		}

		// Donor now becomes ineligible (dirty checkout checked in donor).
		if err := os.WriteFile(filepath.Join(donorDir, "Demo", "Dirty.lean"), []byte("def d := 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if r := Check(context.Background(), donorCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dirty.lean"}},
			WithBaseEnv(baseEnv), withWorkerBinary(okV1Bin)); !r.Passed {
			t.Fatalf("donor dirty check failed: %+v", r)
		}

		// Repeating check on Demo/A.lean in wt must still ripple to broken Demo/B.lean!
		for attempt := 1; attempt <= 2; attempt++ {
			res := Check(context.Background(), wtCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
				WithBaseEnv(baseEnv), withWorkerBinary(breakBBin))
			if res.Passed || res.Failure != nil {
				t.Fatalf("attempt %d: expected ripple failure on Demo.B after donor became ineligible, got %+v", attempt, res)
			}
			var sawBFail bool
			for _, m := range res.Modules {
				if m.Module == "Demo.B" && !m.Passed {
					sawBFail = true
				}
			}
			if !sawBFail {
				t.Fatalf("attempt %d: expected Demo.B to fail, got modules=%+v", attempt, res.Modules)
			}
		}
	})

	t.Run("cold_other_target_does_not_baseline_unverified_dependency", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "def a : Bool := true\n",
			"Demo/B.lean": "import Demo.A\ndef b : Nat := a + 1\n",
			"Demo/C.lean": "import Demo.A\ndef c : Bool := a\n",
		})
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

		breakBBin := makeFakeWorker(t, fakeWorkerSpec{
			ExportHashByMod: map[string]string{"Demo.A": "exp-a-v2", "Demo.C": "exp-c-v2"},
			FailModules:     map[string]bool{"Demo.B": true},
			DiagsByMod: map[string][]workerDiagJSON{
				"Demo.B": {{File: "Demo/B.lean", Line: 2, Col: 0, Severity: "error", Message: "broken against Demo.A v2"}},
			},
		})

		// Cold check of Demo/C.lean succeeds without checking Demo/B.lean and must not baseline Demo.A.
		rC := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/C.lean"}},
			WithBaseEnv(baseEnv), withWorkerBinary(breakBBin))
		if !rC.Passed || rC.Failure != nil {
			t.Fatalf("expected cold check of Demo/C.lean to pass, got %+v", rC)
		}

		// Subsequent check of Demo/A.lean must treat Demo.A as unbaselined and ripple to broken Demo.B.
		for attempt := 1; attempt <= 2; attempt++ {
			rA := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
				WithBaseEnv(baseEnv), withWorkerBinary(breakBBin))
			if rA.Passed || rA.Failure != nil {
				t.Fatalf("attempt %d: expected Demo/A.lean to ripple to broken Demo.B, got %+v", attempt, rA)
			}
			var sawBFail bool
			for _, m := range rA.Modules {
				if m.Module == "Demo.B" && !m.Passed {
					sawBFail = true
				}
			}
			if !sawBFail {
				t.Fatalf("attempt %d: expected Demo.B failure, got modules=%+v", attempt, rA.Modules)
			}
		}
	})

	t.Run("donor_materialization_preserves_importers_and_proof_printers_after_donor_churn", func(t *testing.T) {
		donorDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "theorem a : True := trivial\n",
			"Demo/B.lean": "import Demo.A\n#print a\n",
			"Demo/C.lean": "import Demo.A\ndef c : True := a\n",
		})
		runGit(t, donorDir, "init")
		runGit(t, donorDir, "add", ".")
		runGit(t, donorDir, "commit", "-m", "c1")

		wtDir := filepath.Join(t.TempDir(), "wt")
		runGit(t, donorDir, "worktree", "add", "--detach", wtDir, "HEAD")
		t.Cleanup(func() {
			_ = exec.Command("git", "-C", donorDir, "worktree", "remove", "--force", wtDir).Run()
		})

		donorCfg := abstract.Config{ProjectDir: abstract.DirPath(donorDir), CacheDir: abstract.DirPath(cacheDir)}
		wtCfg := abstract.Config{ProjectDir: abstract.DirPath(wtDir), CacheDir: abstract.DirPath(cacheDir)}

		okBin := makeFakeWorker(t, fakeWorkerSpec{
			ExportHashByMod: map[string]string{"Demo.A": "exp-a-stable", "Demo.B": "exp-b-v1", "Demo.C": "exp-c-v1"},
		})
		if r := Check(context.Background(), donorCfg, abstract.CheckRequest{CheckAll: true},
			WithBaseEnv(baseEnv), withWorkerBinary(okBin)); !r.Passed || len(r.Modules) != 3 {
			t.Fatalf("donor CheckAll failed: %+v", r)
		}

		// Worktree edits C (leaving A unchanged) and checks Demo/C.lean, which writes local baseline
		// and materializes donor's B (#print consumer) for this commit.
		if err := os.WriteFile(filepath.Join(wtDir, "Demo", "C.lean"), []byte("import Demo.A\ndef c : True := a\ndef c2 : Nat := 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if r := Check(context.Background(), wtCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/C.lean"}},
			WithBaseEnv(baseEnv), withWorkerBinary(okBin)); !r.Passed {
			t.Fatalf("wt check Demo/C.lean failed: %+v", r)
		}

		// Make donor ineligible (dirty + new commit).
		if err := os.WriteFile(filepath.Join(donorDir, "Demo", "C.lean"), []byte("import Demo.A\ndef c : True := a\ndef d : Nat := 2\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		runGit(t, donorDir, "add", ".")
		runGit(t, donorDir, "commit", "-m", "c2")
		if r := Check(context.Background(), donorCfg, abstract.CheckRequest{CheckAll: true},
			WithBaseEnv(baseEnv), withWorkerBinary(okBin)); !r.Passed {
			t.Fatalf("donor c2 CheckAll failed: %+v", r)
		}

		// Proof-only edit to Demo/A.lean (unchanged export hash, changed source hash) must still
		// ripple to materialized #print consumer Demo/B.lean and fail!
		if err := os.WriteFile(filepath.Join(wtDir, "Demo", "A.lean"), []byte("theorem a : True := by trivial\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		breakBProofBin := makeFakeWorker(t, fakeWorkerSpec{
			ExportHashByMod: map[string]string{"Demo.A": "exp-a-stable", "Demo.C": "exp-c-v1"},
			FailModules:     map[string]bool{"Demo.B": true},
			DiagsByMod: map[string][]workerDiagJSON{
				"Demo.B": {{File: "Demo/B.lean", Line: 2, Col: 0, Severity: "error", Message: "proof print changed"}},
			},
		})
		for attempt := 1; attempt <= 2; attempt++ {
			res := Check(context.Background(), wtCfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
				WithBaseEnv(baseEnv), withWorkerBinary(breakBProofBin))
			if res.Passed || res.Failure != nil {
				t.Fatalf("attempt %d: expected proof-only edit on A to ripple to #print consumer B after donor churn, got %+v", attempt, res)
			}
			var sawBFail bool
			for _, m := range res.Modules {
				if m.Module == "Demo.B" && !m.Passed {
					sawBFail = true
				}
			}
			if !sawBFail {
				t.Fatalf("attempt %d: expected Demo.B failure, got modules=%+v", attempt, res.Modules)
			}
		}
	})

	t.Run("branch_switch_c0_c1_c0_does_not_tear_local_baseline", func(t *testing.T) {
		projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
			"Demo/A.lean": "theorem a : True := trivial\n",
			"Demo/B.lean": "import Demo.A\n#guard_msgs in #print a\n",
		})
		runGit(t, projDir, "init")
		runGit(t, projDir, "add", ".")
		runGit(t, projDir, "commit", "-m", "c0")
		runGit(t, projDir, "branch", "-M", "base-c0")

		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		okBin := makeFakeWorker(t, fakeWorkerSpec{
			ExportHashByMod: map[string]string{"Demo.A": "exp-a-stable", "Demo.B": "exp-b-v1"},
		})
		if r := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true},
			WithBaseEnv(baseEnv), withWorkerBinary(okBin)); !r.Passed {
			t.Fatalf("c0 CheckAll failed: %+v", r)
		}

		runGit(t, projDir, "checkout", "-b", "feat")
		if err := os.WriteFile(filepath.Join(projDir, "Demo", "B.lean"), []byte("import Demo.A\n#guard_msgs in #print a\ndef helper : Nat := 1\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		runGit(t, projDir, "add", ".")
		runGit(t, projDir, "commit", "-m", "c1")
		if r := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/B.lean"}},
			WithBaseEnv(baseEnv), withWorkerBinary(okBin)); !r.Passed {
			t.Fatalf("c1 check B failed: %+v", r)
		}

		runGit(t, projDir, "checkout", "--force", "base-c0")
		if err := os.WriteFile(filepath.Join(projDir, "Demo", "A.lean"), []byte("theorem a : True := by exact id trivial\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		breakBBin := makeFakeWorker(t, fakeWorkerSpec{
			ExportHashByMod: map[string]string{"Demo.A": "exp-a-stable"},
			FailModules:     map[string]bool{"Demo.B": true},
			DiagsByMod: map[string][]workerDiagJSON{
				"Demo.B": {{File: "Demo/B.lean", Line: 2, Col: 0, Severity: "error", Message: "proof print changed"}},
			},
		})
		res := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
			WithBaseEnv(baseEnv), withWorkerBinary(breakBBin))
		if res.Passed || res.Failure != nil {
			t.Fatalf("expected proof-only edit on c0 after c0->c1->c0 to ripple to #print consumer B, got %+v", res)
		}
		var sawBFail bool
		for _, m := range res.Modules {
			if m.Module == "Demo.B" && !m.Passed {
				sawBFail = true
			}
		}
		if !sawBFail {
			t.Fatalf("expected Demo.B failure, got modules=%+v", res.Modules)
		}
	})
}

func TestLaterWaveDependencyChangePreservesEarlierWaveBaseline(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a : Nat := 1\n",
		"Demo/B.lean": "import Demo.A\ndef b : Nat := a + 1\n",
		"Demo/C.lean": "import Demo.A\ndef c : Nat := a + 2\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	aPath := filepath.Join(projDir, "Demo", "A.lean")
	hashFor := func(mod, content string) string {
		sum := sha256.Sum256([]byte(mod + ":" + content))
		return hex.EncodeToString(sum[:])
	}

	okBin := makeFakeWorker(t, fakeWorkerSpec{})
	if rInit := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true},
		WithBaseEnv(baseEnv), withWorkerBinary(okBin)); !rInit.Passed || len(rInit.Modules) != 3 {
		t.Fatalf("initial CheckAll failed: %+v", rInit)
	}

	v1Src := "def a : Nat := 2\n"
	v2Src := "def a : Bool := true\n"
	if err := os.WriteFile(aPath, []byte(v1Src), 0o644); err != nil {
		t.Fatal(err)
	}

	mutated := false
	rMid := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets: []abstract.FilePath{"Demo/B.lean"},
	}, WithBaseEnv(baseEnv), withWorkerBinary(okBin), withClaimObserver(func(mod string, _ abstract.MiB, _ bool) {
		if mod == "Demo.B" && !mutated {
			mutated = true
			if err := os.WriteFile(aPath, []byte(v2Src), 0o644); err != nil {
				t.Errorf("mutate Demo/A.lean between waves: %v", err)
			}
		}
	}))
	if !mutated {
		t.Fatal("expected Demo.B worker run in wave 0 to trigger mid-ripple edit")
	}
	if !rMid.Passed || rMid.Failure != nil {
		t.Fatalf("mid-ripple check failed: %+v", rMid)
	}

	matches, err := filepath.Glob(filepath.Join(cacheDir, "worktrees", "*", "last_hashes.json"))
	if err != nil || len(matches) != 1 {
		t.Fatalf("expected 1 last_hashes.json, got %v err=%v", matches, err)
	}
	saved := workspace.NewBaselineStore().Load(&workspace.ProjectLayout{
		OverlayRoot: workspace.OverlayDir(filepath.Dir(matches[0])),
	})
	wantV1 := hashFor("Demo.A", v1Src)
	wantV2 := hashFor("Demo.A", v2Src)
	if mbA, ok := saved.Get("Demo.A"); !ok || mbA.OleanExportHash != wantV2 {
		t.Fatalf("Demo.A baseline hash = %q (ok=%v), want v2 %q", mbA.OleanExportHash, ok, wantV2)
	}
	if got, _, ok := saved.ObservedExportHash("Demo.C", "Demo.A"); !ok || got != wantV2 {
		t.Fatalf("Demo.C baseline upstream Demo.A = %q (ok=%v), want v2 %q", got, ok, wantV2)
	}
	if got, _, ok := saved.ObservedExportHash("Demo.B", "Demo.A"); !ok || got != wantV1 {
		t.Fatalf("Demo.B baseline upstream Demo.A = %q (ok=%v), want v1 %q (not overwritten by wave 1)", got, ok, wantV1)
	}

	breakBBin := makeFakeWorker(t, fakeWorkerSpec{
		FailModules: map[string]bool{"Demo.B": true},
		DiagsByMod: map[string][]workerDiagJSON{
			"Demo.B": {{File: "Demo/B.lean", Line: 2, Col: 0, Severity: "error", Message: "broken against Demo.A v2"}},
		},
	})
	rNext := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets: []abstract.FilePath{"Demo/A.lean"},
	}, WithBaseEnv(baseEnv), withWorkerBinary(breakBBin))
	if rNext.Passed || rNext.Failure != nil {
		t.Fatalf("expected subsequent check of Demo/A.lean to ripple to broken Demo.B and fail, got %+v", rNext)
	}
	sawBFail := false
	for _, m := range rNext.Modules {
		if m.Module == "Demo.B" && !m.Passed {
			sawBFail = true
		}
	}
	if !sawBFail {
		t.Fatalf("expected Demo.B failure in ripple results, got %+v", rNext.Modules)
	}
}

func TestRamKillRecordsClaimFloorOnLowSample(t *testing.T) {
	st, err := store.Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()
	ctx, key := context.Background(), "ram_peak:demo/A.lean"
	recordModuleRamEstimate(ctx, st, key, 150, true)
	job := &moduleJob{w: &waveExecContext{store: st}, pm: &workspace.PlannedModule{Module: "Demo.A"}, ramKey: key}
	job.finishWorker(ctx, workerAttempt{outcome: workerRunOutcome{PeakAnonBytes: 50 * mibBytes}, capMiB: 1024, softKilled: true, softCapMiB: 300})
	if got, ok := loadModuleRamEstimate(ctx, st, key); !ok || got != 300 {
		t.Fatalf("soft-killed retry estimate = (%d, %v), want (300, true)", got, ok)
	}
	job.finishWorker(ctx, workerAttempt{outcome: workerRunOutcome{KilledByRAM: true}, capMiB: 512})
	if got, ok := loadModuleRamEstimate(ctx, st, key); !ok || got != 512 {
		t.Fatalf("hard-killed zero-sample estimate = (%d, %v), want (512, true)", got, ok)
	}
}

func TestWorkerProtocolErrorPaths(t *testing.T) {
	projDir, _, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	t.Run("init_rejected_returns_module_error_no_infra_failure", func(t *testing.T) {
		cache := filepath.Join(t.TempDir(), "c")
		bin := makeFakeWorker(t, fakeWorkerSpec{Mode: "init_fail", InitFatalErr: "unknown module Bad"})
		res := Check(context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cache)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
			WithBaseEnv(baseEnv), withWorkerBinary(bin),
		)
		if res.Passed || res.Failure != nil || len(res.Modules) != 1 || res.Modules[0].Passed || len(res.Modules[0].Diagnostics) != 1 {
			t.Fatalf("expected header error diag with Failure=nil, got %+v", res)
		}
	})
	for _, mode := range []string{"eof_init", "bad_init_json", "eof_check", "bad_frame"} {
		t.Run(mode, func(t *testing.T) {
			cache := filepath.Join(t.TempDir(), "c")
			bin := makeFakeWorker(t, fakeWorkerSpec{Mode: mode})
			res := Check(context.Background(),
				abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cache)},
				abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
				WithBaseEnv(baseEnv), withWorkerBinary(bin),
			)
			if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrOther {
				t.Fatalf("mode %s: expected ErrOther, got %+v", mode, res)
			}
		})
	}
}

func TestSymlinkedTempDirCompatibility(t *testing.T) {
	realProj, realCache, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	realRoot := filepath.Dir(realProj)
	linkRoot := filepath.Join(t.TempDir(), "link-tmp")
	if err := os.Symlink(realRoot, linkRoot); err != nil {
		t.Fatal(err)
	}
	symProj := filepath.Join(linkRoot, filepath.Base(realProj))
	symCache := filepath.Join(linkRoot, filepath.Base(realCache))
	symTarget := filepath.Join(symProj, "Demo", "A.lean")
	bin := makeFakeWorker(t, fakeWorkerSpec{})

	r1 := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(symProj), CacheDir: abstract.DirPath(symCache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{abstract.FilePath(symTarget)}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !r1.Passed || r1.Modules[0].File != "Demo/A.lean" || r1.Modules[0].ModuleCacheHit {
		t.Fatalf("symlinked ancestor check failed: %+v", r1)
	}
	r2 := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(realProj), CacheDir: abstract.DirPath(realCache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !r2.Passed || !r2.Modules[0].ModuleCacheHit {
		t.Fatalf("expected warm CAS hit across canonical vs symlinked paths, got %+v", r2)
	}
}

func TestEmptyProjectCheckAllSucceeds(t *testing.T) {
	root := t.TempDir()
	elanHome := filepath.Join(root, "elan")
	sys := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-test")
	_ = os.MkdirAll(filepath.Join(sys, "bin"), 0o755)
	_ = os.MkdirAll(filepath.Join(sys, "lib", "lean"), 0o755)
	for _, b := range []string{"lean", "leanc", "lake"} {
		_ = os.WriteFile(filepath.Join(sys, "bin", b), []byte("#!/bin/sh\nexit 0\n"), 0o755)
	}
	_ = os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init"), 0o644)
	proj := filepath.Join(root, "empty")
	_ = os.MkdirAll(proj, 0o755)
	_ = os.WriteFile(filepath.Join(proj, "lean-toolchain"), []byte("leanprover/lean4:v4.99.0-test\n"), 0o644)
	cache := filepath.Join(root, "cache")
	res := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cache)},
		abstract.CheckRequest{CheckAll: true},
		WithBaseEnv([]string{"PATH=" + os.Getenv("PATH"), "HOME=" + root, "ELAN_HOME=" + elanHome}),
	)
	if !res.Passed || len(res.Modules) != 0 || res.Failure != nil {
		t.Fatalf("expected empty pass, got passed=%v mods=%d failure=%+v", res.Passed, len(res.Modules), res.Failure)
	}
}

func TestConcurrentChecksNeverDeadlock(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
		"Demo/B.lean": "def b := 2\n",
	})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 1024, "max_concurrent_checks": 2}`)
	bin := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 40})

	var wg sync.WaitGroup
	errs := make(chan string, 4)
	for i := 0; i < 4; i++ {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			tgt := abstract.FilePath("Demo/A.lean")
			if idx%2 == 1 {
				tgt = "Demo/B.lean"
			}
			res := Check(
				context.Background(),
				abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: 5 * time.Second},
				abstract.CheckRequest{Targets: []abstract.FilePath{tgt}, MaxRamPerFileMiB: 512, SkipReverseDeps: true},
				WithBaseEnv(baseEnv), withWorkerBinary(bin),
			)
			if !res.Passed || res.Failure != nil {
				errs <- fmt.Sprintf("worker %d failed: %+v", idx, res)
			}
		}(i)
	}
	wg.Wait()
	close(errs)
	for e := range errs {
		t.Fatal(e)
	}
	snap, err := tickets.Inspect(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	if snap.ActiveChecks != 0 || snap.ReservedRamMiB != 0 {
		t.Fatalf("leaked tickets: %+v", snap)
	}
}

func TestTailBufferAndHelpers(t *testing.T) {
	tb := newTailBuffer(8)
	_, _ = tb.Write([]byte("abcd"))
	_, _ = tb.Write([]byte("efghij"))
	if got := tb.String(); got != "cdefghij" {
		t.Fatalf("tailBuffer=%q, want cdefghij", got)
	}
	_, _ = tb.Write([]byte("0123456789"))
	if got := tb.String(); got != "23456789" {
		t.Fatalf("tailBuffer=%q, want 23456789", got)
	}
	if bytesToMiB(0) != 0 || bytesToMiB(1) != 1 || bytesToMiB(mibBytes) != 1 || bytesToMiB(mibBytes+1) != 2 {
		t.Fatalf("bytesToMiB rounding mismatch")
	}
	if runtime.GOOS == "linux" {
		if readProcessTreeAnonBytesWithGroup(os.Getpid(), 0, false) <= 0 {
			t.Fatalf("expected positive RssAnon for self process on Linux")
		}
	}
}

func TestSharedDepsProofMemoryAndErrorClassifiers(t *testing.T) {
	// Shared donor checkout holding .proof-memory.json exceeding host limit fails fast.
	root := t.TempDir()
	elanHome := filepath.Join(root, "elan")
	sys := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-test")
	_ = os.MkdirAll(filepath.Join(sys, "bin"), 0o755)
	_ = os.MkdirAll(filepath.Join(sys, "lib", "lean"), 0o755)
	for _, b := range []string{"lean", "leanc", "lake"} {
		_ = os.WriteFile(filepath.Join(sys, "bin", b), []byte("#!/bin/sh\nexit 0\n"), 0o755)
	}
	_ = os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init"), 0o644)

	donorDir := filepath.Join(root, "donor")
	_ = os.MkdirAll(donorDir, 0o755)
	_ = os.WriteFile(filepath.Join(donorDir, "lean-toolchain"), []byte("leanprover/lean4:v4.99.0-test\n"), 0o644)
	_ = os.WriteFile(filepath.Join(donorDir, "lakefile.toml"), []byte("name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"), 0o644)
	_ = os.WriteFile(filepath.Join(donorDir, ".proof-memory.json"), []byte(`{"max_private_mb": 4096}`), 0o644)

	projDir := filepath.Join(root, "proj")
	_ = os.MkdirAll(filepath.Join(projDir, "Demo"), 0o755)
	_ = os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte("leanprover/lean4:v4.99.0-test\n"), 0o644)
	_ = os.WriteFile(filepath.Join(projDir, "lakefile.toml"), []byte("name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"), 0o644)
	_ = os.WriteFile(filepath.Join(projDir, "Demo", "A.lean"), []byte("def a := 1\n"), 0o644)

	cacheDir := filepath.Join(root, "cache")
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 1024}`)
	baseEnv := []string{"PATH=" + os.Getenv("PATH"), "HOME=" + root, "ELAN_HOME=" + elanHome}

	res := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SharedDepsDir: abstract.DirPath(donorDir)},
		WithBaseEnv(baseEnv),
	)
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded {
		t.Fatalf("expected ErrTotalRamExceeded via donor .proof-memory.json, got %+v", res.Failure)
	}

	// Unrelated package donor does not share project config.
	otherDonor := filepath.Join(root, "other")
	_ = os.MkdirAll(otherDonor, 0o755)
	_ = os.WriteFile(filepath.Join(otherDonor, "lakefile.toml"), []byte("name = \"unrelated\"\n"), 0o644)
	if sharedDepsSharesProject(projDir, otherDonor) {
		t.Fatalf("expected unrelated package not to share project config")
	}

	// refinePerFileLimit fails fast when layout discovers a dynamic donor limit > host max.
	lim, rf := refinePerFileLimit(0,
		resolvedRamBudget{limits: abstract.HostLimits{MaxTotalRamMiB: 512}, claimMiB: 512},
		&workspace.ProjectLayout{MaxInstanceMB: 2048},
	)
	if rf == nil || rf.Kind != abstract.ErrTotalRamExceeded || lim != 0 {
		t.Fatalf("expected ErrTotalRamExceeded from refinePerFileLimit, got lim=%d f=%+v", lim, rf)
	}
	limOK, rfOK := refinePerFileLimit(0,
		resolvedRamBudget{limits: abstract.HostLimits{MaxTotalRamMiB: 2048}, claimMiB: 2048},
		&workspace.ProjectLayout{MaxInstanceMB: 512},
	)
	if rfOK != nil || limOK != 512*mibBytes {
		t.Fatalf("expected tightened 512 MiB limit, got lim=%d f=%+v", limOK, rfOK)
	}

	if f := classifyPlanError(context.Background(), context.Canceled); f.Kind != abstract.ErrCanceled {
		t.Fatalf("got %+v, want ErrCanceled", f)
	}
	if f := classifyPlanError(context.Background(), context.DeadlineExceeded); f.Kind != abstract.ErrTimedOut {
		t.Fatalf("got %+v, want ErrTimedOut", f)
	}
	if f := classifyStoreError(fmt.Errorf("wrap: %w", store.ErrPathEscape)); f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("got %+v, want ErrInvalidInput", f)
	}
	if f := classifyStoreError(errors.New("disk full")); f.Kind != abstract.ErrOther {
		t.Fatalf("got %+v, want ErrOther", f)
	}

	// Missing lean-toolchain in SharedDepsDir yields ErrMissingDep from Check end-to-end.
	noTCDonor := filepath.Join(root, "notc-donor")
	_ = os.MkdirAll(noTCDonor, 0o755)
	cache2 := filepath.Join(root, "cache2")
	rMiss := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cache2)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SharedDepsDir: abstract.DirPath(noTCDonor)},
		WithBaseEnv(baseEnv),
	)
	if rMiss.Passed || rMiss.Failure == nil || rMiss.Failure.Kind != abstract.ErrMissingDep {
		t.Fatalf("expected ErrMissingDep for donor missing lean-toolchain, got %+v", rMiss.Failure)
	}

	// Import cycle yields ErrInvalidInput.
	cycProj, cycCache, cycEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "import Demo.B\n",
		"Demo/B.lean": "import Demo.A\n",
	})
	rCyc := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(cycProj), CacheDir: abstract.DirPath(cycCache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
		WithBaseEnv(cycEnv),
	)
	if rCyc.Passed || rCyc.Failure == nil || rCyc.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("expected ErrInvalidInput for import cycle, got %+v", rCyc.Failure)
	}

	// Silent sorry (SorryCount > 0 with zero sorry diagnostics) fails DenySorry gate.
	if !hasFailureGate(false, nil, 0, 1, nil, false, true) {
		t.Fatal("expected silent sorry to fail DenySorry gate")
	}
	// resolveWorkerBinaryPaths resolves relative paths against projectRoot.
	bins := resolveWorkerBinaryPaths(projDir, []string{" ", "build/libfoo.so"})
	if len(bins) != 1 || bins[0] != filepath.Join(projDir, "build", "libfoo.so") {
		t.Fatalf("resolveWorkerBinaryPaths=%v", bins)
	}
}

func TestDonorMustElaborateAndDirectoryTargetStamps(t *testing.T) {
	donorLib := filepath.Join(t.TempDir(), "donor", ".lake", "build", "lib", "lean")
	aDonorBase := workspace.ModuleArtifactBase(donorLib, "Demo.A")
	bDonorBase := workspace.ModuleArtifactBase(donorLib, "Demo.B")
	aPre := &workspace.ResolvedModuleArtifact{
		Module:           "Demo.A",
		BaseOleanPath:    aDonorBase,
		BackendCompiled:  true,
		DonorTraceLoaded: true,
		OleanExportHash:  "exp-a",
	}
	bPre := &workspace.ResolvedModuleArtifact{
		Module:           "Demo.B",
		BaseOleanPath:    bDonorBase,
		BackendCompiled:  true,
		DonorTraceLoaded: true,
		OleanExportHash:  "exp-b",
	}
	plan := &workspace.CheckPlan{
		Layout: &workspace.ProjectLayout{
			DonorLocalBuildDir: workspace.ReadOnlySearchDir(donorLib),
		},
		Levels: [][]workspace.PlannedModule{
			{{Module: "Demo.A", InitialPlan: workspace.PlanLinkDonor, PreResolved: aPre}},
			{{Module: "Demo.B", InitialPlan: workspace.PlanLinkDonor, LocalDeps: []string{"Demo.A"}, TransitiveDeps: []string{"Demo.A"}, PreResolved: bPre}},
		},
	}
	pm := workspace.PlannedModule{
		Module:         "Demo.C",
		InitialPlan:    workspace.PlanLinkDonor,
		IsTarget:       true,
		LocalDeps:      []string{"Demo.B"},
		TransitiveDeps: []string{"Demo.A", "Demo.B"},
		PreResolved: &workspace.ResolvedModuleArtifact{
			Module:           "Demo.C",
			BackendCompiled:  true,
			DonorTraceLoaded: true,
			OleanExportHash:  "exp-c",
		},
	}
	resolvedAllDonor := map[string]workspace.ResolvedModuleArtifact{
		"Demo.A": *aPre,
		"Demo.B": *bPre,
	}
	if must, art := donorMustElaborate(plan, &pm, resolvedAllDonor, false, false, false); must || art == nil {
		t.Fatalf("expected traced donor with donor-linked transitive deps to skip elaboration")
	}

	// If transitive dep Demo.A re-elaborated into CAS (different BaseOleanPath),
	// Demo.C must elaborate even though direct dep Demo.B still carries a hash.
	reElabA := *aPre
	reElabA.BaseOleanPath = filepath.Join(t.TempDir(), "modules", "aa", "key", "lib", "lean", "Demo", "A.olean")
	if must, _ := donorMustElaborate(plan, &pm, map[string]workspace.ResolvedModuleArtifact{
		"Demo.A": reElabA,
		"Demo.B": *bPre,
	}, false, false, false); !must {
		t.Fatalf("expected re-elaborated transitive dep Demo.A to force Demo.C elaboration")
	}

	// Changed export hash on transitive dep also forces elaboration.
	changedA := *aPre
	changedA.OleanExportHash = "exp-a-changed"
	if must, _ := donorMustElaborate(plan, &pm, map[string]workspace.ResolvedModuleArtifact{
		"Demo.A": changedA,
		"Demo.B": *bPre,
	}, false, false, false); !must {
		t.Fatalf("expected changed OleanExportHash on Demo.A to force Demo.C elaboration")
	}

	// Stubbed theorem on transitive dep also forces elaboration.
	stubbedA := *aPre
	stubbedA.HasStubbedTheorems = true
	if must, _ := donorMustElaborate(plan, &pm, map[string]workspace.ResolvedModuleArtifact{
		"Demo.A": stubbedA,
		"Demo.B": *bPre,
	}, false, false, false); !must {
		t.Fatalf("expected stubbed transitive dep Demo.A to force Demo.C elaboration")
	}

	pm.PreResolved.DonorMayHaveSilentSorry = true
	if must, _ := donorMustElaborate(plan, &pm, resolvedAllDonor, false, true, false); !must {
		t.Fatalf("expected silent-sorry donor to force elaboration when DenySorry=true")
	}
	pm.PreResolved.DonorMayHaveSilentSorry = false
	pm.PreResolved.DonorTraceLoaded = false
	if must, _ := donorMustElaborate(plan, &pm, resolvedAllDonor, false, false, false); !must {
		t.Fatalf("expected untraced target donor to force elaboration")
	}

	// Directory target check stamps local .lean files and external .olean SHA256.
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "import ExtPkg.Mod\ndef a := 1\n",
	})
	extLib := filepath.Join(projDir, ".lake", "packages", "extpkg", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(filepath.Join(extLib, "ExtPkg"), 0o755); err != nil {
		t.Fatal(err)
	}
	extOlean := filepath.Join(extLib, "ExtPkg", "Mod.olean")
	if err := os.WriteFile(extOlean, []byte("stub-not-olean"), 0o644); err != nil {
		t.Fatal(err)
	}
	manifest := `{"name":"demo","lakeDir":".lake","packagesDir":".lake/packages","packages":[{"name":"extpkg","rev":"abc123","type":"git","url":"https://example.invalid/extpkg"}]}`
	if err := os.WriteFile(filepath.Join(projDir, "lake-manifest.json"), []byte(manifest), 0o644); err != nil {
		t.Fatal(err)
	}
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo"}, SkipReverseDeps: true}
	r1 := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if !r1.Passed || len(r1.Modules) != 1 || r1.Modules[0].Module != "Demo.A" {
		t.Fatalf("directory target check failed: %+v", r1)
	}
	if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
		st, err := store.Open(cacheDir)
		if err != nil {
			t.Fatalf("store.Open: %v", err)
		}
		canonExtOlean := extOlean
		if resolved, rErr := filepath.EvalSymlinks(extOlean); rErr == nil {
			canonExtOlean = resolved
		}
		gotExt, err := st.LoadFileStamps(context.Background(), []string{canonExtOlean})
		_ = st.Close()
		if err != nil {
			t.Fatalf("LoadFileStamps: %v", err)
		}
		extRow, ok := gotExt[canonExtOlean]
		if !ok {
			t.Fatalf("expected external .olean stamp row persisted in file_stamps for %s", canonExtOlean)
		}
		wantExtSHA := sha256.Sum256([]byte("stub-not-olean"))
		if !bytes.Equal(extRow.SHA256, wantExtSHA[:]) {
			t.Fatalf("ext .olean sha256 mismatch: got %x want %x", extRow.SHA256, wantExtSHA)
		}
	}
}

func TestKillNonLeaderChildAndWatchdogExitedSafety(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("unix process signaling only")
	}
	// Spawn a non-group-leader subprocess (Setpgid NOT set) and verify both
	// killPGID(0, pid) and killPGID(pid, pid) (ESRCH fallback) terminate it
	// without disturbing this test process group.
	for _, passPGID := range []bool{false, true} {
		name := "pgid_zero"
		if passPGID {
			name = "pgid_esrch_fallback"
		}
		t.Run(name, func(t *testing.T) {
			cmd := exec.Command("sleep", "60")
			if err := cmd.Start(); err != nil {
				t.Fatalf("start sleep: %v", err)
			}
			pid := cmd.Process.Pid
			pgid := 0
			if passPGID {
				pgid = pid
			}
			done := make(chan error, 1)
			go func() {
				done <- cmd.Wait()
			}()
			if err := killPGID(pgid, pid); err != nil {
				t.Fatalf("killPGID(%d, %d) returned err: %v", pgid, pid, err)
			}
			select {
			case err := <-done:
				if err == nil {
					t.Fatalf("expected sleep to exit with kill signal, got nil")
				}
			case <-time.After(3 * time.Second):
				_ = cmd.Process.Kill()
				t.Fatalf("non-leader child %d was not killed by killPGID(%d, %d)", pid, pgid, pid)
			}
		})
	}

	// Verify startMemWatchdog + stop(false) never runs sampleFn/killFn after exitedCh closes.
	exited := make(chan struct{})
	close(exited)
	var samples atomic.Int32
	var kills atomic.Int32
	w := startMemWatchdog(
		os.Getpid(), 0, 1, 5*time.Millisecond,
		func(int, int) int64 { samples.Add(1); return 100 },
		func(int, int) error { kills.Add(1); return nil },
		exited,
	)
	peak, killed := w.stop(false)
	if samples.Load() != 0 || kills.Load() != 0 || peak != 0 || killed {
		t.Fatalf("expected zero samples/kills on already-exited child, got samples=%d kills=%d peak=%d killed=%v",
			samples.Load(), kills.Load(), peak, killed)
	}

	// Also test stop(false) after one live initial sample does NOT re-sample post-stop.
	var liveSamples atomic.Int32
	w2 := startMemWatchdog(
		os.Getpid(), 0, 0, time.Hour,
		func(int, int) int64 { liveSamples.Add(1); return 4096 },
		func(int, int) error { return nil },
		nil,
	)
	if liveSamples.Load() != 1 {
		t.Fatalf("expected 1 initial sample, got %d", liveSamples.Load())
	}
	peak2, killed2 := w2.stop(false)
	if killed2 || peak2 != 4096 || liveSamples.Load() != 1 {
		t.Fatalf("stop(false) unexpectedly ran extra sample: count=%d peak=%d killed=%v", liveSamples.Load(), peak2, killed2)
	}
}

func TestDynamicLakefileEvalOverLimitFailsEvenWhenChildExitsZero(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("unix shell stub lean binary")
	}
	for _, sleepChild := range []bool{false, true} {
		name := "zero_exit_after_spike"
		if sleepChild {
			name = "hanging_child_killed_by_watchdog"
		}
		t.Run(name, func(t *testing.T) {
			root := t.TempDir()
			projDir := filepath.Join(root, "proj")
			cacheDir := filepath.Join(root, "cache")
			elanHome := filepath.Join(root, "elan")
			tcID := "leanprover/lean4:v4.99.0-eval"
			tcRoot := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-eval")
			for _, d := range []string{filepath.Join(tcRoot, "bin"), filepath.Join(tcRoot, "lib", "lean")} {
				if err := os.MkdirAll(d, 0o755); err != nil {
					t.Fatal(err)
				}
			}
			for _, b := range []string{"leanc", "lake"} {
				_ = os.WriteFile(filepath.Join(tcRoot, "bin", b), []byte("#!/bin/sh\nexit 0\n"), 0o755)
			}
			_ = os.WriteFile(filepath.Join(tcRoot, "lib", "lean", "Init.olean"), []byte("stub"), 0o644)

			evalLog := filepath.Join(root, "eval.log")
			evalDone := filepath.Join(root, "eval.done")
			var script string
			if sleepChild {
				script = "#!/bin/sh\nexec sleep 30\n"
			} else {
				script = fmt.Sprintf(`#!/bin/sh
printf '%%d\n' "$$" >> %s
echo 'LF_LAKEVAL_JSON={"pkg_name":"dyn","src_dir":".","packages_dir":".lake/packages","build_type":"release","precompile_modules":false,"requires_module_system":false,"allow_non_modules":true,"pkg_weak_args":[],"pkg_more_args":[],"pkg_lean_options":[],"requires":[],"extern_libs":[],"default_targets":[],"libs":[{"name":"Dyn","src_dir":".","roots":["Dyn"],"globs":["Dyn.+"],"build_type":"release","precompile_modules":false,"requires_module_system":false,"allow_non_modules":true,"weak_args":[],"more_args":[],"lean_options":[]}],"exes":[]}'
: > %s.tmp && mv %s.tmp %s
exit 0
`, shellSingleQuote(evalLog), shellSingleQuote(evalDone), shellSingleQuote(evalDone), shellSingleQuote(evalDone))
			}
			if err := os.WriteFile(filepath.Join(tcRoot, "bin", "lean"), []byte(script), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.MkdirAll(filepath.Join(projDir, "Dyn"), 0o755); err != nil {
				t.Fatal(err)
			}
			// Dynamic lakefile.lean uses meta if so Load runs evalViaLean.
			lakeContent := fmt.Sprintf("import Lake\nopen Lake DSL\n-- case:%s\nmeta if true then\npackage dyn\n", name)
			_ = os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte(tcID+"\n"), 0o644)
			_ = os.WriteFile(filepath.Join(projDir, "lakefile.lean"), []byte(lakeContent), 0o644)
			_ = os.WriteFile(filepath.Join(projDir, "Dyn", "A.lean"), []byte("def a := 1\n"), 0o644)

			t.Setenv("ELAN_HOME", elanHome)
			baseEnv := []string{
				"PATH=" + os.Getenv("PATH"),
				"HOME=" + root,
				"ELAN_HOME=" + elanHome,
			}
			bin := makeFakeWorker(t, fakeWorkerSpec{})
			start := time.Now()
			// For zero_exit_after_spike, record peak spike below nothing to avoid killing before stdout,
			// or even on instant spike exceeding limit (64 MiB), Check must return ErrFileRamExceeded.
			var spiked atomic.Bool
			res := Check(
				context.Background(),
				abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
				abstract.CheckRequest{Targets: []abstract.FilePath{"Dyn/A.lean"}, MaxRamPerFileMiB: 64, SkipReverseDeps: true},
				WithBaseEnv(baseEnv),
				withWorkerBinary(bin),
				withSampleInterval(5*time.Millisecond),
				withMemSampleFn(func(pid, pgid int) int64 {
					if runtime.GOOS != "windows" && pgid != pid {
						t.Errorf("expected pgid=%d for lakefile eval process-group leader, got %d", pid, pgid)
					}
					if !sleepChild && !spiked.Load() {
						// Synchronize on the shell stub completing its log and JSON output
						// before reporting the RAM spike.
						synced := false
						deadline := time.Now().Add(5 * time.Second)
						for time.Now().Before(deadline) {
							if _, err := os.Stat(evalDone); err == nil {
								if runtime.GOOS != "linux" || !isPIDAlive(pid) {
									synced = true
									break
								}
							}
							time.Sleep(5 * time.Millisecond)
						}
						if !synced {
							t.Errorf("timed out waiting for lakefile evaluator %d to complete before RAM spike", pid)
						}
					}
					spiked.Store(true)
					return 512 * mibBytes
				}),
			)
			elapsed := time.Since(start)
			if !spiked.Load() {
				t.Fatalf("expected EvalHooks.TrackProcess memSampleFn to run")
			}
			if sleepChild && elapsed > 5*time.Second {
				t.Fatalf("hanging lakefile eval was not killed promptly (took %s)", elapsed)
			}
			if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrFileRamExceeded {
				t.Fatalf("expected ErrFileRamExceeded for over-limit dynamic lakefile eval, got passed=%v failure=%+v", res.Passed, res.Failure)
			}

			// A subsequent Check on the exact same lakefile.lean must not reuse a
			// poisoned cached eval from the over-RAM exit-0 run.
			if !sleepChild {
				firstEvalPIDs := readPIDLog(t, evalLog)
				if len(firstEvalPIDs) != 1 {
					t.Fatalf("expected 1 dynamic lakefile eval on first Check, got %d (%v)", len(firstEvalPIDs), firstEvalPIDs)
				}
				var sampleMu sync.Mutex
				secondSampledPIDs := make(map[int]bool)
				res2 := Check(
					context.Background(),
					abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
					abstract.CheckRequest{Targets: []abstract.FilePath{"Dyn/A.lean"}, MaxRamPerFileMiB: 64, SkipReverseDeps: true},
					WithBaseEnv(baseEnv),
					withWorkerBinary(bin),
					withSampleInterval(5*time.Millisecond),
					withMemSampleFn(func(pid, pgid int) int64 {
						sampleMu.Lock()
						secondSampledPIDs[pid] = true
						sampleMu.Unlock()
						return 1 * mibBytes
					}),
				)
				allEvalPIDs := readPIDLog(t, evalLog)
				if len(allEvalPIDs) != 2 {
					t.Fatalf("expected second Check to re-evaluate dynamic lakefile (2 evals total), got %d (%v)", len(allEvalPIDs), allEvalPIDs)
				}
				secondEvalPID := allEvalPIDs[1]
				sampleMu.Lock()
				evalSampled := secondSampledPIDs[secondEvalPID]
				sampleMu.Unlock()
				if !evalSampled {
					t.Fatalf("expected second Check watchdog to sample lakefile evaluator pid %d, sampled %v", secondEvalPID, secondSampledPIDs)
				}
				if !res2.Passed || res2.Failure != nil {
					t.Fatalf("expected second Check under RAM limit to pass, got passed=%v failure=%+v", res2.Passed, res2.Failure)
				}
			}
		})
	}
}

func readPIDLog(t *testing.T, logPath string) []int {
	t.Helper()
	raw, err := os.ReadFile(logPath)
	if err != nil {
		t.Fatalf("read eval PID log %s: %v", logPath, err)
	}
	var pids []int
	for _, line := range strings.Split(strings.TrimSpace(string(raw)), "\n") {
		if strings.TrimSpace(line) == "" {
			continue
		}
		var pid int
		if _, err := fmt.Sscanf(strings.TrimSpace(line), "%d", &pid); err != nil || pid <= 0 {
			t.Fatalf("invalid PID line %q in %s", line, logPath)
		}
		pids = append(pids, pid)
	}
	return pids
}

func parseProcStatDetails(s string) (ppid, pgrp int, startTime string, ok bool) {
	closeParen := strings.LastIndexByte(s, ')')
	if closeParen < 0 || closeParen+2 >= len(s) {
		return 0, 0, "", false
	}
	fields := strings.Fields(s[closeParen+1:])
	if len(fields) < 20 {
		return 0, 0, "", false
	}
	if _, err := fmt.Sscanf(fields[1], "%d", &ppid); err != nil {
		return 0, 0, "", false
	}
	if _, err := fmt.Sscanf(fields[2], "%d", &pgrp); err != nil {
		return 0, 0, "", false
	}
	return ppid, pgrp, fields[19], ppid > 0 && pgrp > 0
}

func readProcStatDetails(pid int) (ppid, pgrp int, startTime string, ok bool) {
	raw, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return 0, 0, "", false
	}
	return parseProcStatDetails(string(raw))
}

func readPIDFile(pidFile string) (int, bool) {
	pid, _, ok := readPIDFileWithStart(pidFile)
	return pid, ok
}

func readPIDFileWithStart(pidFile string) (int, string, bool) {
	raw, err := os.ReadFile(pidFile)
	if err != nil {
		return 0, "", false
	}
	s := strings.TrimSpace(string(raw))
	var pid int
	if _, err := fmt.Sscanf(s, "%d", &pid); err != nil || pid <= 0 {
		return 0, "", false
	}
	_, _, startTime, _ := parseProcStatDetails(s)
	return pid, startTime, true
}

type testPIDGuard struct {
	pidFile   string
	confirmed atomic.Bool
	mu        sync.Mutex
	pid       int
	startTime string
}

func registerPIDCleanup(t *testing.T, pidFile string) *testPIDGuard {
	t.Helper()
	g := &testPIDGuard{pidFile: pidFile}
	t.Cleanup(func() {
		if g.confirmed.Load() {
			return
		}
		g.killBestEffort()
	})
	return g
}

func (g *testPIDGuard) record(pid int, startTime string) {
	g.mu.Lock()
	g.pid = pid
	g.startTime = startTime
	g.mu.Unlock()
}

func (g *testPIDGuard) assertDead(t *testing.T) {
	t.Helper()
	assertProcessDeadFromFile(t, g.pidFile)
	g.confirmed.Store(true)
}

func (g *testPIDGuard) killBestEffort() {
	g.mu.Lock()
	pid, wantStart := g.pid, g.startTime
	g.mu.Unlock()
	if pid <= 0 || wantStart == "" {
		filePID, fileStart, ok := readPIDFileWithStart(g.pidFile)
		if !ok {
			return
		}
		if pid <= 0 {
			pid = filePID
		}
		if wantStart == "" {
			wantStart = fileStart
		}
	}
	if pid <= 0 || wantStart == "" {
		return
	}
	if runtime.GOOS == "linux" {
		if _, _, curStart, ok := readProcStatDetails(pid); !ok || curStart != wantStart {
			return
		}
	}
	if proc, err := os.FindProcess(pid); err == nil {
		_ = proc.Kill()
	}
}

func shellSingleQuote(s string) string {
	return "'" + strings.ReplaceAll(s, "'", `'\''`) + "'"
}

func TestDynamicLakefileEvalWatchdogKillsSeparateProcessGroupDescendant(t *testing.T) {
	if runtime.GOOS != "linux" {
		t.Skip("linux /proc process tree watchdog test")
	}
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid not available")
	}
	root := t.TempDir()
	projDir := filepath.Join(root, "proj")
	cacheDir := filepath.Join(root, "cache")
	elanHome := filepath.Join(root, "elan")
	tcID := "leanprover/lean4:v4.99.0-eval-sepgrp"
	tcRoot := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-eval-sepgrp")
	for _, d := range []string{filepath.Join(tcRoot, "bin"), filepath.Join(tcRoot, "lib", "lean")} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, b := range []string{"leanc", "lake"} {
		_ = os.WriteFile(filepath.Join(tcRoot, "bin", b), []byte("#!/bin/sh\nexit 0\n"), 0o755)
	}
	_ = os.WriteFile(filepath.Join(tcRoot, "lib", "lean", "Init.olean"), []byte("stub"), 0o644)

	descPIDFile := filepath.Join(root, "desc.pid")
	descGuard := registerPIDCleanup(t, descPIDFile)
	script := fmt.Sprintf("#!/bin/sh\nsetsid sh -c 'cat /proc/$$/stat > \"$1.tmp\" && mv \"$1.tmp\" \"$1\" && exec sleep 30' _ %s &\nexec sleep 30\n", shellSingleQuote(descPIDFile))
	if err := os.WriteFile(filepath.Join(tcRoot, "bin", "lean"), []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(projDir, "Dyn"), 0o755); err != nil {
		t.Fatal(err)
	}
	_ = os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte(tcID+"\n"), 0o644)
	_ = os.WriteFile(filepath.Join(projDir, "lakefile.lean"), []byte("import Lake\nopen Lake DSL\nmeta if true then\npackage dyn\n"), 0o644)
	_ = os.WriteFile(filepath.Join(projDir, "Dyn", "A.lean"), []byte("def a := 1\n"), 0o644)

	t.Setenv("ELAN_HOME", elanHome)
	baseEnv := []string{
		"PATH=" + os.Getenv("PATH"),
		"HOME=" + root,
		"ELAN_HOME=" + elanHome,
	}
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	var spiked atomic.Bool
	var checkedDesc sync.Once
	start := time.Now()
	res := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Dyn/A.lean"}, MaxRamPerFileMiB: 64, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
		withSampleInterval(5*time.Millisecond),
		withMemSampleFn(func(pid, pgid int) int64 {
			descPID, ok := readPIDFile(descPIDFile)
			if !ok {
				return 1 * mibBytes
			}
			checkedDesc.Do(func() {
				ppid, descPGID, descStart, statOK := readProcStatDetails(descPID)
				if !statOK || ppid != pid || descPGID == pgid {
					t.Errorf("expected descendant %d to be child of %d in separate pgid (got ppid=%d descPGID=%d evalPGID=%d ok=%v)",
						descPID, pid, ppid, descPGID, pgid, statOK)
				} else {
					descGuard.record(descPID, descStart)
				}
				if anon := readProcessTreeAnonBytesWithGroup(pid, pgid, false); anon <= 0 {
					t.Errorf("expected readProcessTreeAnonBytesWithGroup(%d, %d, false) > 0, got %d", pid, pgid, anon)
				}
			})
			spiked.Store(true)
			return 512 * mibBytes
		}),
	)
	if !spiked.Load() {
		t.Fatalf("expected watchdog to observe separate-group descendant and trigger RAM kill")
	}
	if elapsed := time.Since(start); elapsed > 5*time.Second {
		t.Fatalf("lakefile eval watchdog kill took too long: %s", elapsed)
	}
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrFileRamExceeded {
		t.Fatalf("expected ErrFileRamExceeded, got passed=%v failure=%+v", res.Passed, res.Failure)
	}
	descGuard.assertDead(t)
}

func TestKillPGIDKillsSeparateGroupChildAndReparentedGroupMember(t *testing.T) {
	if runtime.GOOS != "linux" {
		t.Skip("linux /proc process tree kill test")
	}
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid not available")
	}
	dir := t.TempDir()
	sepPIDFile := filepath.Join(dir, "sep.pid")
	sepGrandPIDFile := filepath.Join(dir, "sep-grand.pid")
	repPIDFile := filepath.Join(dir, "rep.pid")
	readyFile := filepath.Join(dir, "ready")
	sepGrandGuard := registerPIDCleanup(t, sepGrandPIDFile)
	sepGuard := registerPIDCleanup(t, sepPIDFile)
	repGuard := registerPIDCleanup(t, repPIDFile)

	cmd := exec.Command("sh", "-c", `
		setsid sh -c '
			sh -c "cat /proc/\$\$/stat > \"\$1.tmp\" && mv \"\$1.tmp\" \"\$1\" && exec sleep 30" _ "$2" &
			cat /proc/$$/stat > "$1.tmp" && mv "$1.tmp" "$1"
			exec sleep 30
		' _ "$1" "$2" &
		sh -c 'sh -c "cat /proc/\$\$/stat > \"\$1.tmp\" && mv \"\$1.tmp\" \"\$1\" && exec sleep 30" _ "$1" &' _ "$3"
		while [ ! -f "$1" ] || [ ! -f "$2" ] || [ ! -f "$3" ]; do sleep 0.01; done
		: > "$4"
		exec sleep 30
	`, "_", sepPIDFile, sepGrandPIDFile, repPIDFile, readyFile)
	procutil.ConfigureChildProc(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatalf("start leader: %v", err)
	}
	pid := cmd.Process.Pid
	pgid := procutil.ChildPGID(pid)
	done := make(chan struct{})
	var waitErr error
	go func() {
		waitErr = cmd.Wait()
		close(done)
	}()
	t.Cleanup(func() {
		select {
		case <-done:
			return
		default:
		}
		_ = killPGID(pgid, pid)
		_ = cmd.Process.Kill()
		select {
		case <-done:
		case <-time.After(time.Second):
		}
	})

	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if _, err := os.Stat(readyFile); err == nil {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if _, err := os.Stat(readyFile); err != nil {
		t.Fatalf("timed out waiting for descendants to start")
	}
	sepPID, ok := readPIDFile(sepPIDFile)
	if !ok {
		t.Fatalf("missing sep pid file")
	}
	sepGrandPID, ok := readPIDFile(sepGrandPIDFile)
	if !ok {
		t.Fatalf("missing sep grandchild pid file")
	}
	repPID, ok := readPIDFile(repPIDFile)
	if !ok {
		t.Fatalf("missing rep pid file")
	}
	sepPPID, sepPGID, sepStart, ok := readProcStatDetails(sepPID)
	if !ok || sepPPID != pid || sepPGID == pgid {
		t.Fatalf("sep child %d state unexpected: ppid=%d pgrp=%d (leader pid=%d pgid=%d ok=%v)", sepPID, sepPPID, sepPGID, pid, pgid, ok)
	}
	sepGuard.record(sepPID, sepStart)
	sepGrandPPID, sepGrandPGID, sepGrandStart, ok := readProcStatDetails(sepGrandPID)
	if !ok || sepGrandPPID != sepPID || sepGrandPGID != sepPGID {
		t.Fatalf("sep grandchild %d state unexpected: ppid=%d pgrp=%d (sep pid=%d pgid=%d ok=%v)", sepGrandPID, sepGrandPPID, sepGrandPGID, sepPID, sepPGID, ok)
	}
	sepGrandGuard.record(sepGrandPID, sepGrandStart)
	repPPID, repPGID, repStart, ok := readProcStatDetails(repPID)
	if !ok || repPPID == pid || repPGID != pgid {
		t.Fatalf("rep grandchild %d state unexpected: ppid=%d pgrp=%d (leader pid=%d pgid=%d ok=%v)", repPID, repPPID, repPGID, pid, pgid, ok)
	}
	repGuard.record(repPID, repStart)

	if err := killPGID(pgid, pid); err != nil {
		t.Fatalf("killPGID(%d, %d) returned error: %v", pgid, pid, err)
	}
	select {
	case <-done:
		if waitErr == nil {
			t.Fatalf("expected leader to exit with kill signal, got nil")
		}
	case <-time.After(3 * time.Second):
		t.Fatalf("leader %d did not exit after killPGID", pid)
	}
	sepGrandGuard.assertDead(t)
	sepGuard.assertDead(t)
	repGuard.assertDead(t)
}

func TestStalledStdinPipeDoesNotDeadlockOnTimeout(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	tmpDir := t.TempDir()
	pidFile := filepath.Join(tmpDir, "worker.pid")
	readyFile := filepath.Join(tmpDir, "ready")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		Mode:          "stall_before_check",
		PIDFilePath:   pidFile,
		ReadyFilePath: readyFile,
	})
	// Content > 512 KiB exceeds Linux pipe capacity (64 KiB) so write(checkFrame)
	// blocks inside the OS stdin pipe while the worker refuses to read it.
	huge := []byte("-- " + strings.Repeat("x", 600*1024) + "\ndef a := 1\n")
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	var firedAt atomic.Int64
	res := Check(
		ctx,
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{
			StdinFile:     "Demo/A.lean",
			StdinContent:  huge,
			ModuleTimeout: 150 * time.Millisecond,
		},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
		withTimeoutAfterFiles(&firedAt, pidFile, readyFile),
	)
	ts := firedAt.Load()
	if ts == 0 {
		t.Fatalf("module timeout never fired after worker startup: %+v", res)
	}
	if elapsed := time.Since(time.Unix(0, ts)); elapsed > 4*time.Second {
		t.Fatalf("Check deadlocked on stalled stdin pipe write: took %s after timeout", elapsed)
	}
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut {
		t.Fatalf("expected ErrTimedOut on stalled stdin write, got passed=%v failure=%+v", res.Passed, res.Failure)
	}
	assertProcessDeadFromFile(t, pidFile)
}

func TestCASStagingAtomicPublishAndAbortPreservesExisting(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	// 1. A timed-out cold run must NOT leave artifacts or tmp.* dirs in cache/modules/.
	hangBin := makeFakeWorker(t, fakeWorkerSpec{Mode: "hang_check"})
	rHang := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Demo/A.lean"},
		ModuleTimeout:   120 * time.Millisecond,
		SkipReverseDeps: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(hangBin))
	if rHang.Passed || rHang.Failure == nil || rHang.Failure.Kind != abstract.ErrTimedOut {
		t.Fatalf("expected ErrTimedOut, got %+v", rHang)
	}
	modDir := filepath.Join(cacheDir, store.ModulesDirName)
	if ents, err := os.ReadDir(modDir); err == nil && len(ents) > 0 {
		t.Fatalf("expected empty modules dir after aborted run, found %d entries", len(ents))
	}

	// 2. A RAM-killed worker must NOT emit/retain artifacts or disturb a live CAS entry.
	goodBin := makeFakeWorker(t, fakeWorkerSpec{ExportHash: "eh-good"})
	rGood := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Demo/A.lean"},
		SkipReverseDeps: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(goodBin))
	if !rGood.Passed || len(rGood.Modules) != 1 || rGood.Modules[0].ModuleCacheHit {
		t.Fatalf("cold pass failed: %+v", rGood)
	}

	// Verify zero tmp.* staging directories left under cache/modules, and that
	// .fastmeta records final published paths (not staging tmp.* paths).
	entries, err := os.ReadDir(modDir)
	if err != nil {
		t.Fatalf("readdir modules: %v", err)
	}
	var liveMetaPath string
	var liveOleanPath string
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), "tmp.") {
			t.Fatalf("leaked tmp staging dir %q in modules/", e.Name())
		}
	}
	_ = filepath.WalkDir(modDir, func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil || d.IsDir() {
			return nil
		}
		if strings.HasSuffix(p, ".fastmeta") {
			liveMetaPath = p
		}
		if strings.HasSuffix(p, ".olean") {
			liveOleanPath = p
		}
		return nil
	})
	if liveMetaPath == "" || liveOleanPath == "" {
		t.Fatalf("missing published CAS files: meta=%q olean=%q", liveMetaPath, liveOleanPath)
	}
	metaBytes, err := os.ReadFile(liveMetaPath)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(metaBytes), "tmp.") {
		t.Fatalf("published .fastmeta still references temp staging path: %s", string(metaBytes))
	}
	beforeOlean, err := os.ReadFile(liveOleanPath)
	if err != nil {
		t.Fatal(err)
	}

	// 3. Re-check with an incomplete destination bundle: delete .fastmeta inside
	// bundleDir while keeping the dir existing, forcing publishStagedCAS merge path.
	if err := os.Remove(liveMetaPath); err != nil {
		t.Fatal(err)
	}
	rMerge := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Demo/A.lean"},
		SkipReverseDeps: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(goodBin))
	if !rMerge.Passed || rMerge.Modules[0].ModuleCacheHit {
		t.Fatalf("expected re-elab merge into existing bundle dir, got %+v", rMerge)
	}
	if ents, err := os.ReadDir(modDir); err == nil {
		for _, e := range ents {
			if strings.HasPrefix(e.Name(), "tmp.") {
				t.Fatalf("leaked tmp staging dir %q after merge", e.Name())
			}
		}
	}
	// A subsequent check hits CAS using the merged bundle.
	rHit := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets:         []abstract.FilePath{"Demo/A.lean"},
		SkipReverseDeps: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(goodBin))
	if !rHit.Passed || !rHit.Modules[0].ModuleCacheHit {
		t.Fatalf("expected warm CAS hit after staged merge, got %+v", rHit)
	}
	if afterOlean, err := os.ReadFile(liveOleanPath); err != nil || len(afterOlean) != len(beforeOlean) {
		t.Fatalf("published olean missing/unexpected after merge: err=%v", err)
	}
}

func TestSyncPlanFileStampsSkipsModifiedFile(t *testing.T) {
	projDir, cacheDir, _ := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	aPath := filepath.Join(projDir, "Demo", "A.lean")
	origSrc := []byte("def a := 1\n")
	origHash := sha256.Sum256(origSrc)
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()

	// Simulate an edit occurring right after PlanCheck computed SourceHash
	// (same size, different bytes).
	if err := os.WriteFile(aPath, []byte("def a := 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	plan := &workspace.CheckPlan{
		Levels: [][]workspace.PlannedModule{{
			{
				Module:     "Demo.A",
				AbsFile:    aPath,
				Source:     origSrc,
				SourceHash: workspace.Hash256(origHash),
			},
		}},
	}
	var m stampMetrics
	syncPlanFileStamps(context.Background(), st, plan, &m)
	if m.writes != 0 {
		t.Fatalf("expected 0 writes when on-disk content changed after planning, got %+v", m)
	}
	got, err := st.LoadFileStamps(context.Background(), []string{aPath})
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != 0 {
		t.Fatalf("expected no stale file_stamp row persisted, got %+v", got)
	}
	// Different-size edit also skipped cleanly.
	if err := os.WriteFile(aPath, []byte("def a := 1000\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	syncPlanFileStamps(context.Background(), st, plan, &m)
	if m.writes != 0 {
		t.Fatalf("expected 0 writes on size-changed file, got %+v", m)
	}
}

func snapshotTree(t *testing.T, root string) string {
	t.Helper()
	var rows []string
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		rel, _ := filepath.Rel(root, p)
		info, err := os.Lstat(p)
		if err != nil {
			return err
		}
		if info.IsDir() {
			rows = append(rows, fmt.Sprintf("D %s %o", filepath.ToSlash(rel), info.Mode().Perm()))
			return nil
		}
		data, _ := os.ReadFile(p)
		sum := sha256.Sum256(data)
		rows = append(rows, fmt.Sprintf("F %s %o %d %d %x",
			filepath.ToSlash(rel), info.Mode().Perm(), info.Size(), info.ModTime().UnixNano(), sum[:8]))
		return nil
	})
	if err != nil {
		t.Fatalf("snapshot %s: %v", root, err)
	}
	return strings.Join(rows, "\n")
}

func writeTestFileAtomic(path string, data []byte) {
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, data, 0o600); err == nil {
		_ = os.Rename(tmp, path)
	}
}

func waitForFiles(ctx context.Context, stop <-chan struct{}, paths ...string) bool {
	ticker := time.NewTicker(5 * time.Millisecond)
	defer ticker.Stop()
	for _, path := range paths {
		for {
			if raw, err := os.ReadFile(path); err == nil && strings.TrimSpace(string(raw)) != "" {
				break
			}
			select {
			case <-ctx.Done():
				return false
			case <-stop:
				return false
			case <-ticker.C:
			}
		}
	}
	return true
}

type deferredTimeoutCtx struct {
	context.Context
	done chan struct{}
	once sync.Once
	mu   sync.Mutex
	err  error
}

func (c *deferredTimeoutCtx) Done() <-chan struct{} { return c.done }

func (c *deferredTimeoutCtx) Err() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.err
}

func (c *deferredTimeoutCtx) finish(err error) {
	c.once.Do(func() {
		c.mu.Lock()
		c.err = err
		c.mu.Unlock()
		close(c.done)
	})
}

func withTimeoutAfterFiles(firedAt *atomic.Int64, paths ...string) Option {
	return withModuleTimeoutCtx(func(parent context.Context, d time.Duration) (context.Context, context.CancelFunc) {
		c := &deferredTimeoutCtx{
			Context: parent,
			done:    make(chan struct{}),
		}
		stop := make(chan struct{})
		waitDone := make(chan struct{})
		stopAfter := context.AfterFunc(parent, func() {
			c.finish(parent.Err())
		})
		go func() {
			defer close(waitDone)
			if !waitForFiles(parent, stop, paths...) {
				return
			}
			timer := time.NewTimer(d)
			defer timer.Stop()
			select {
			case <-parent.Done():
			case <-stop:
			case <-timer.C:
				if firedAt != nil {
					firedAt.Store(time.Now().UnixNano())
				}
				c.finish(context.DeadlineExceeded)
			}
		}()
		var cancelOnce sync.Once
		cancel := func() {
			cancelOnce.Do(func() {
				stopAfter()
				close(stop)
				c.finish(context.Canceled)
				<-waitDone
			})
		}
		return c, cancel
	})
}

func assertProcessDeadFromFile(t *testing.T, pidFile string) {
	t.Helper()
	raw, err := os.ReadFile(pidFile)
	if err != nil {
		t.Fatalf("expected PID file %s to exist: %v", pidFile, err)
	}
	var pid int
	if _, err := fmt.Sscanf(strings.TrimSpace(string(raw)), "%d", &pid); err != nil || pid <= 0 {
		t.Fatalf("invalid PID in %s: %q", pidFile, string(raw))
	}
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if !isPIDAlive(pid) {
			return
		}
		time.Sleep(25 * time.Millisecond)
	}
	t.Fatalf("process %d from %s is still alive (leaked!)", pid, pidFile)
}

func TestDigestStampJSONAndLeanV1CollisionSafety(t *testing.T) {
	ctx := context.Background()
	stamp := fsutil.NewStrictFileStamp(66306, 987654321, 4096, 1700000100, 123456789, 1700000200, 987654321)
	eDigest := cachedStampEntry{stamp: stamp, hasStamp: true, hasDigest: true}
	rawDigest, ok := encodeDigestStampJSON(eDigest)
	if !ok {
		t.Fatal("encodeDigestStampJSON failed for digest-only entry")
	}
	// Canonical fast-path JSON must match standard encoding/json round-trip.
	decFast, ok := decodeDigestStampJSON(rawDigest)
	if !ok || decFast.V != 2 || decFast.Dev != 66306 ||
		decFast.MtimeSec != 1700000100 || decFast.MtimeNS != 123456789 ||
		decFast.CtimeSec != 1700000200 || decFast.CtimeNS != 987654321 ||
		decFast.HasOlean {
		t.Fatalf("unexpected decoded simple v2 payload %q -> %+v (ok=%v)", rawDigest, decFast, ok)
	}
	var generic map[string]any
	if err := json.Unmarshal([]byte(rawDigest), &generic); err != nil {
		t.Fatalf("fast-path encoded invalid JSON %q: %v", rawDigest, err)
	}

	// Reordered whitespace-formatted JSON must still parse via fallback.
	pretty := ` { "ctime_ns" : 987654321 , "mtime_s" : -5 , "mtime_ns" : 42 , "dev" : 7 , "v" : 2 , "ctime_s" : -1 , "has_olean" : true , "is_v2" : true , "imports" : ["Init", "Foo.Bar"] } `
	decPretty, ok := decodeDigestStampJSON(pretty)
	if !ok || decPretty.Dev != 7 || decPretty.MtimeSec != -5 || decPretty.MtimeNS != 42 ||
		decPretty.CtimeSec != -1 || decPretty.CtimeNS != 987654321 ||
		!decPretty.HasOlean || !decPretty.IsV2 || !slices.Equal(decPretty.Imports, []string{"Init", "Foo.Bar"}) {
		t.Fatalf("unexpected decoded fallback v2 payload: %+v ok=%v", decPretty, ok)
	}

	// Distinct schema isolation: v:1 payload must NOT decode as v:2, and v:2 must NOT decode as v:1.
	if _, ok := decodeLeanStampJSON(rawDigest); ok {
		t.Fatal("v:2 payload erroneously decoded as v:1 lean stamp")
	}
	v1JSON := `{"v":1,"imports":[{"module":"Init"}]}`
	if _, ok := decodeLeanStampJSON(v1JSON); ok {
		t.Fatal("stale v:1 payload erroneously decoded as current lean stamp")
	}
	if _, ok := decodeDigestStampJSON(v1JSON); ok {
		t.Fatal("v:1 payload erroneously decoded as v:2 digest stamp")
	}
	leanJSON := fmt.Sprintf(`{"v":%d,"imports":[{"module":"Init"}]}`, leanStampVersion)
	if _, ok := decodeDigestStampJSON(leanJSON); ok {
		t.Fatal("lean stamp payload erroneously decoded as v:2 digest stamp")
	}

	invalidCases := []string{
		"",
		"[]",
		`["Init"]`,
		`{"v":2}`,
		`{"v":3,"dev":1,"mtime_s":1,"mtime_ns":0,"ctime_s":1,"ctime_ns":0}`,
		`{"v":2,"dev":1,"mtime_s":1,"mtime_ns":0,"ctime_s":1}`,
		`{"v":2,"dev":1,"mtime_s":1,"mtime_ns":1000000000,"ctime_s":1,"ctime_ns":0}`,
		`{"v":2,"dev":1,"mtime_s":1,"mtime_ns":-1,"ctime_s":1,"ctime_ns":0}`,
		`{"v":2,"dev":1,"mtime_s":1,"mtime_ns":0,"ctime_s":1,"ctime_ns":1000000000}`,
		`{"v":2,"dev":01,"mtime_s":1,"mtime_ns":0,"ctime_s":1,"ctime_ns":0}`,
		`{"v":2,"dev":1,"mtime_s":-0,"mtime_ns":0,"ctime_s":1,"ctime_ns":0}x`,
		`{corrupt`,
	}
	for _, raw := range invalidCases {
		if got, ok := decodeDigestStampJSON(raw); ok {
			t.Fatalf("expected invalid payload %q to be rejected, got %+v", raw, got)
		}
	}

	// Verify merging StoreDigest + StoreOleanImports preserves both fields on one row,
	// dropping stale imports when the file stamp advances, AND preserves pre-existing
	// v:1 .lean rows without clobbering their header imports.
	cacheDir := t.TempDir()
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()

	leanPath := filepath.Join(t.TempDir(), "Local.lean")
	leanHash := sha256.Sum256([]byte("import Foo\n"))
	if err := st.UpsertFileStamps(ctx, []store.FileStamp{{
		Path:        leanPath,
		SizeBytes:   11,
		MtimeNS:     stampMtimeUnixNano(stamp),
		Ino:         stamp.Ino(),
		SHA256:      leanHash[:],
		ImportsJSON: leanJSON,
	}}); err != nil {
		t.Fatal(err)
	}

	oleanPath := filepath.Join(t.TempDir(), "Ext.olean")
	sum1 := fsutil.Hash256(sha256.Sum256([]byte("ext-v1")))
	c1 := newPersistentStampCache(ctx, st)
	c1.PrefetchPaths([]string{leanPath, oleanPath})
	// v:1 row must miss LookupDigest (lacks dev/ctime) and stay intact on StoreDigest.
	if _, hit := c1.LookupDigest(leanPath, stamp); hit {
		t.Fatal("v:1 .lean row must not be trusted as a strict v:2 digest hit")
	}
	c1.StoreDigest(leanPath, stamp, fsutil.Hash256(leanHash))
	c1.StoreDigest(oleanPath, stamp, sum1)
	c1.StoreOleanImports(oleanPath, stamp, []string{"Init", "Dep.A"}, true)
	if wrote := c1.flush(ctx); wrote != 1 {
		t.Fatalf("expected exactly 1 merged write (Ext.olean only, Local.lean preserved), got %d", wrote)
	}

	loaded, err := st.LoadFileStamps(ctx, []string{leanPath, oleanPath})
	if err != nil {
		t.Fatal(err)
	}
	if loaded[leanPath].ImportsJSON != leanJSON {
		t.Fatalf(".lean row was overwritten: got %q want %q", loaded[leanPath].ImportsJSON, leanJSON)
	}

	// Fresh cache reads back BOTH sha256 and decoded olean imports from SQLite.
	c2 := newPersistentStampCache(ctx, st)
	gotSum, hit := c2.LookupDigest(oleanPath, stamp)
	if !hit || gotSum != sum1 {
		t.Fatalf("expected hit for %s digest, got hit=%v sum=%x", oleanPath, hit, gotSum)
	}
	gotImps, isV2, hit := c2.LookupOleanImports(oleanPath, stamp)
	if !hit || !isV2 || !slices.Equal(gotImps, []string{"Init", "Dep.A"}) {
		t.Fatalf("expected hit for %s olean imports, got (%v, v2=%v, hit=%v)", oleanPath, gotImps, isV2, hit)
	}

	// Any single StrictFileStamp field mismatch (dev/ino/size/mtime/ctime) invalidates lookup.
	alteredStamps := []struct {
		name string
		s    fsutil.StrictFileStamp
	}{
		{"dev", fsutil.NewStrictFileStamp(stamp.Dev()+1, stamp.Ino(), stamp.Size(), stamp.MtimeSec(), stamp.MtimeNsec(), stamp.CtimeSec(), stamp.CtimeNsec())},
		{"ino", fsutil.NewStrictFileStamp(stamp.Dev(), stamp.Ino()+1, stamp.Size(), stamp.MtimeSec(), stamp.MtimeNsec(), stamp.CtimeSec(), stamp.CtimeNsec())},
		{"size", fsutil.NewStrictFileStamp(stamp.Dev(), stamp.Ino(), stamp.Size()+1, stamp.MtimeSec(), stamp.MtimeNsec(), stamp.CtimeSec(), stamp.CtimeNsec())},
		{"mtime_s", fsutil.NewStrictFileStamp(stamp.Dev(), stamp.Ino(), stamp.Size(), stamp.MtimeSec()+1, stamp.MtimeNsec(), stamp.CtimeSec(), stamp.CtimeNsec())},
		{"mtime_ns", fsutil.NewStrictFileStamp(stamp.Dev(), stamp.Ino(), stamp.Size(), stamp.MtimeSec(), stamp.MtimeNsec()+1, stamp.CtimeSec(), stamp.CtimeNsec())},
		{"ctime_s", fsutil.NewStrictFileStamp(stamp.Dev(), stamp.Ino(), stamp.Size(), stamp.MtimeSec(), stamp.MtimeNsec(), stamp.CtimeSec()+1, stamp.CtimeNsec())},
		{"ctime_ns", fsutil.NewStrictFileStamp(stamp.Dev(), stamp.Ino(), stamp.Size(), stamp.MtimeSec(), stamp.MtimeNsec(), stamp.CtimeSec(), stamp.CtimeNsec()+1)},
	}
	for _, tc := range alteredStamps {
		if _, hit := c2.LookupDigest(oleanPath, tc.s); hit {
			t.Fatalf("altered %s must invalidate LookupDigest", tc.name)
		}
		if _, _, hit := c2.LookupOleanImports(oleanPath, tc.s); hit {
			t.Fatalf("altered %s must invalidate LookupOleanImports", tc.name)
		}
	}

	// New stamp on Ext.olean replaces stale imports until re-decoded.
	stamp2 := fsutil.NewStrictFileStamp(stamp.Dev(), stamp.Ino(), stamp.Size(), stamp.MtimeSec(), stamp.MtimeNsec(), stamp.CtimeSec()+1, 0)
	sum2 := fsutil.Hash256(sha256.Sum256([]byte("ext-v2")))
	c2.StoreDigest(oleanPath, stamp2, sum2)
	if _, _, hit := c2.LookupOleanImports(oleanPath, stamp2); hit {
		t.Fatal("stale olean imports must not survive stamp change")
	}

	// Verify direct StoreDigest (without prior Prefetch/Lookup) protects an
	// existing v:1 .lean row in SQLite AND preserves existing v:2 olean imports.
	cDirect := newPersistentStampCache(ctx, st)
	cDirect.StoreDigest(leanPath, stamp, fsutil.Hash256(leanHash))
	cDirect.StoreDigest(oleanPath, stamp, sum1)
	if wrote := cDirect.flush(ctx); wrote != 0 {
		t.Fatalf("expected 0 writes for identical digest & protected v:1 row, got %d", wrote)
	}
	recheck, err := st.LoadFileStamps(ctx, []string{leanPath, oleanPath})
	if err != nil {
		t.Fatal(err)
	}
	if recheck[leanPath].ImportsJSON != leanJSON {
		t.Fatalf("direct StoreDigest overwrote .lean row: %q", recheck[leanPath].ImportsJSON)
	}
	if dec, ok := decodeDigestStampJSON(recheck[oleanPath].ImportsJSON); !ok || !dec.HasOlean || !dec.IsV2 {
		t.Fatalf("direct StoreDigest dropped olean imports: %q", recheck[oleanPath].ImportsJSON)
	}

	// Read-only store supports lookup hits and drops flush with zero DB writes.
	ro, err := store.OpenReadOnly(ctx, cacheDir)
	if err != nil {
		t.Fatalf("OpenReadOnly: %v", err)
	}
	defer func() { _ = ro.Close() }()
	cRO := newPersistentStampCache(ctx, ro)
	if got, hit := cRO.LookupDigest(oleanPath, stamp); !hit || got != sum1 {
		t.Fatalf("read-only cache lookup failed: hit=%v", hit)
	}
	cRO.StoreDigest(oleanPath, stamp2, sum2)
	if wrote := cRO.flush(ctx); wrote != 0 {
		t.Fatalf("read-only store flush must write 0 rows, got %d", wrote)
	}
}

func TestPersistentStampCacheGoldenEquivalenceAndPoisonBypass(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	ctx := context.Background()
	fakeElan := t.TempDir()
	tcID := "leanprover/lean4:v4.36.0-golden"
	sys := filepath.Join(fakeElan, "toolchains", toolchain.SanitizeToolchainID(tcID))
	for _, sub := range []string{"bin", filepath.Join("lib", "lean", "Init")} {
		if err := os.MkdirAll(filepath.Join(sys, sub), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, exe := range []string{"lean", "leanc", "lake"} {
		if err := os.WriteFile(filepath.Join(sys, "bin", exe), []byte("#!/bin/sh\n# "+exe+"\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init-golden"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sys, "lib", "lean", "Init", "Core.olean"), []byte("core-golden"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sys, "lib", "lean", "libleanshared.so"), []byte("shlib-golden"), 0o644); err != nil {
		t.Fatal(err)
	}

	proj := t.TempDir()
	if err := os.WriteFile(filepath.Join(proj, "lean-toolchain"), []byte(tcID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	env := map[string]string{"ELAN_HOME": fakeElan}

	// Cold uncached ground-truth Toolchain.Digest.
	coldTC, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{
		ClientEnv:   env,
		BypassCache: true,
	})
	if err != nil {
		t.Fatalf("cold toolchain.Resolve: %v", err)
	}

	cacheDir := t.TempDir()
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()

	// Persist into real SQLite file_stamps and check digest equality.
	sc := newPersistentStampCache(ctx, st)
	cachedTC, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{
		ClientEnv:   env,
		DigestCache: sc,
	})
	if err != nil {
		t.Fatalf("cached toolchain.Resolve: %v", err)
	}
	if cachedTC.Digest != coldTC.Digest {
		t.Fatalf("Toolchain.Digest mismatch: cached=%s cold=%s", cachedTC.Digest.Hex(), coldTC.Digest.Hex())
	}
	if wrote := sc.flush(ctx); wrote != 7 {
		t.Fatalf("expected 7 persisted toolchain stamps (6 files + 1 summary), got %d", wrote)
	}

	realSys, err := filepath.EvalSymlinks(sys)
	if err != nil {
		t.Fatal(err)
	}
	summaryKey := toolchainSummaryRowKey(realSys)
	sumRows, err := st.LoadFileStamps(ctx, []string{summaryKey})
	if err != nil || len(sumRows) != 1 {
		t.Fatalf("LoadFileStamps(toolchain summary): len=%d err=%v", len(sumRows), err)
	}
	if _, ok := decodeLeanStampJSON(sumRows[summaryKey].ImportsJSON); ok {
		t.Fatal("v:4 toolchain summary erroneously decoded as v:1 lean stamp")
	}
	if _, ok := decodeDigestStampJSON(sumRows[summaryKey].ImportsJSON); ok {
		t.Fatal("v:4 toolchain summary erroneously decoded as v:2 digest stamp")
	}
	if _, ok := decodeRamHistoryJSON(sumRows[summaryKey].ImportsJSON); ok {
		t.Fatal("v:4 toolchain summary erroneously decoded as v:3 ram history")
	}
	for _, bad := range []string{"", `{}`, `{"v":2,"stamp_sha256":"` + strings.Repeat("a", 64) + `"}`, `{"v":4}`, `{"v":4,"stamp_sha256":"short"}`, `{"v":4,"stamp_sha256":"` + strings.Repeat("z", 64) + `"}`} {
		if _, ok := decodeToolchainSummaryJSON(bad); ok {
			t.Fatalf("expected invalid summary payload %q to be rejected", bad)
		}
	}

	scWarm := newPersistentStampCache(ctx, st)
	warmTC, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{
		ClientEnv:   env,
		DigestCache: scWarm,
	})
	if err != nil {
		t.Fatalf("warm toolchain.Resolve: %v", err)
	}
	if warmTC.Digest != coldTC.Digest {
		t.Fatalf("warm Toolchain.Digest mismatch: got=%s want=%s", warmTC.Digest.Hex(), coldTC.Digest.Hex())
	}
	if wrote := scWarm.flush(ctx); wrote != 0 {
		t.Fatalf("warm toolchain summary hit expected 0 writes, got %d", wrote)
	}
	if scWarm.digestHits != 1 || scWarm.digestMisses != 0 || len(scWarm.prefetchedDirs) != 0 {
		t.Fatalf("warm summary hit should skip PrefetchDir and hit 1 summary row: hits=%d misses=%d prefetched=%v",
			scWarm.digestHits, scWarm.digestMisses, scWarm.prefetchedDirs)
	}

	// Modifying a toolchain file (same-size overwrite with backdated mtime) must
	// invalidate the summary row, bulk-load cached files, and update the single
	// summary row in place.
	coreOlean := filepath.Join(sys, "lib", "lean", "Init", "Core.olean")
	fixed := time.Unix(1700000150, 123456000)
	_ = os.Chtimes(coreOlean, fixed, fixed)
	origCoreInfo, err := os.Stat(coreOlean)
	if err != nil {
		t.Fatal(err)
	}
	origCoreStamp, _ := fsutil.StrictStampFromStat(origCoreInfo)
	for range 50 {
		if err := os.WriteFile(coreOlean, []byte("core-edit01"), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Chtimes(coreOlean, fixed, fixed)
		if info, sErr := os.Stat(coreOlean); sErr == nil {
			if st2, ok := fsutil.StrictStampFromStat(info); ok && st2 != origCoreStamp {
				break
			}
		}
		time.Sleep(2 * time.Millisecond)
	}
	updatedColdTC, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{
		ClientEnv:   env,
		BypassCache: true,
	})
	if err != nil {
		t.Fatalf("updated cold toolchain.Resolve: %v", err)
	}
	if updatedColdTC.Digest == coldTC.Digest {
		t.Fatal("editing Core.olean must change toolchain digest")
	}
	scEdit := newPersistentStampCache(ctx, st)
	updatedCachedTC, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{
		ClientEnv:   env,
		DigestCache: scEdit,
	})
	if err != nil {
		t.Fatalf("updated cached toolchain.Resolve: %v", err)
	}
	if updatedCachedTC.Digest != updatedColdTC.Digest {
		t.Fatalf("updated cached digest %s != cold %s", updatedCachedTC.Digest.Hex(), updatedColdTC.Digest.Hex())
	}
	if wrote := scEdit.flush(ctx); wrote != 2 {
		t.Fatalf("expected 2 writes after 1 toolchain file edit (file + summary), got %d", wrote)
	}
	statsAfterEdit, err := store.StatsOffline(ctx, cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	if statsAfterEdit.CachedFileStamps != 7 {
		t.Fatalf("expected 7 total file_stamps (1 summary row overwritten in place), got %d", statsAfterEdit.CachedFileStamps)
	}
	poisonSum := sumRows[summaryKey]
	poisonSum.SHA256 = bytes.Repeat([]byte{0xbb}, sha256.Size)
	if updatedRows, err := st.LoadFileStamps(ctx, []string{summaryKey}); err == nil && len(updatedRows) == 1 {
		poisonSum = updatedRows[summaryKey]
		poisonSum.SHA256 = bytes.Repeat([]byte{0xbb}, sha256.Size)
	}
	if err := st.UpsertFileStamps(ctx, []store.FileStamp{poisonSum}); err != nil {
		t.Fatal(err)
	}
	bypassTC, err := toolchain.Resolve(ctx, proj, toolchain.ResolveOptions{
		ClientEnv:   env,
		DigestCache: newPersistentStampCache(ctx, st),
		BypassCache: true,
	})
	if err != nil {
		t.Fatalf("bypass toolchain.Resolve: %v", err)
	}
	if bypassTC.Digest != updatedColdTC.Digest {
		t.Fatalf("BypassCache used poisoned toolchain summary: got %s want %s", bypassTC.Digest.Hex(), updatedColdTC.Digest.Hex())
	}

	// Reload from SQLite with a fresh persistentStampCache on an external package tree.
	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(filepath.Join(pkgLib, "Ext"), 0o755); err != nil {
		t.Fatal(err)
	}
	for name, body := range map[string]string{
		"Ext/Mod.olean":        "mod-olean-v1",
		"Ext/Mod.olean.server": "mod-server-v1",
		"Ext/Mod.ir":           "mod-ir-v1",
	} {
		if err := os.WriteFile(filepath.Join(pkgLib, filepath.FromSlash(name)), []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	pkgDirs := []workspace.ReadOnlySearchDir{workspace.ReadOnlySearchDir(pkgLib)}

	coldExt, err := workspace.ComputeModuleExternalEnvDigestWithCache(coldTC, pkgDirs, []string{"Ext.Mod"}, nil, nil, nil, true)
	if err != nil {
		t.Fatalf("cold external digest: %v", err)
	}
	sc2 := newPersistentStampCache(ctx, st)
	cachedExt, err := workspace.ComputeModuleExternalEnvDigestWithCache(cachedTC, pkgDirs, []string{"Ext.Mod"}, nil, sc2, sc2, false)
	if err != nil {
		t.Fatalf("cached external digest: %v", err)
	}
	if cachedExt != coldExt {
		t.Fatalf("external digest mismatch: cached=%s cold=%s", cachedExt.Hex(), coldExt.Hex())
	}
	if wrote := sc2.flush(ctx); wrote != 3 {
		t.Fatalf("expected 3 persisted external part stamps, got %d", wrote)
	}

	// Poison a file_stamps row matching the live stat tuple -> BypassCache must ignore it.
	modOlean := filepath.Join(pkgLib, "Ext", "Mod.olean")
	rows, err := st.LoadFileStamps(ctx, []string{modOlean})
	if err != nil || len(rows) != 1 {
		t.Fatalf("LoadFileStamps(Mod.olean): len=%d err=%v", len(rows), err)
	}
	poisoned := rows[modOlean]
	poisoned.SHA256 = bytes.Repeat([]byte{0xaa}, sha256.Size)
	if err := st.UpsertFileStamps(ctx, []store.FileStamp{poisoned}); err != nil {
		t.Fatal(err)
	}
	bypassExt, err := workspace.ComputeModuleExternalEnvDigestWithCache(coldTC, pkgDirs, []string{"Ext.Mod"}, nil, newPersistentStampCache(ctx, st), newPersistentStampCache(ctx, st), true)
	if err != nil {
		t.Fatalf("bypass external digest: %v", err)
	}
	if bypassExt != coldExt {
		t.Fatalf("noCache used poisoned SQLite stamp: got %s want %s", bypassExt.Hex(), coldExt.Hex())
	}
}

type stampSubprocReport struct {
	Passed         bool `json:"passed"`
	ModuleCacheHit bool `json:"module_cache_hit"`
	Hits           int  `json:"hits"`
	Misses         int  `json:"misses"`
	Writes         int  `json:"writes"`
	LeanHits       int  `json:"lean_hits"`
	LeanMisses     int  `json:"lean_misses"`
	DigestHits     int  `json:"digest_hits"`
	DigestMisses   int  `json:"digest_misses"`
	OleanHits      int  `json:"olean_hits"`
	OleanMisses    int  `json:"olean_misses"`
}

const subprocStampMarker = "LEAN_FAST_STAMP_SUBPROC_REPORT:"

func TestStampSubprocessHelper(t *testing.T) {
	if os.Getenv("LEAN_FAST_RUN_STAMP_SUBPROC") != "1" {
		return
	}
	projDir := os.Getenv("LF_SUB_PROJ")
	cacheDir := os.Getenv("LF_SUB_CACHE")
	elanHome := os.Getenv("LF_SUB_ELAN")
	workerBin := os.Getenv("LF_SUB_WORKER")
	bypass := os.Getenv("LF_SUB_BYPASS") == "1"

	baseEnv := []string{
		"PATH=" + os.Getenv("PATH"),
		"HOME=" + os.Getenv("HOME"),
		"ELAN_HOME=" + elanHome,
		"LAKE_CACHE_DIR=",
	}
	var m stampMetrics
	res := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Demo/A.lean"},
			SkipReverseDeps: true,
			BypassCache:     bypass,
		},
		WithBaseEnv(baseEnv),
		withWorkerBinary(workerBin),
		withStampObserver(func(got stampMetrics) { m = got }),
	)
	hit := len(res.Modules) == 1 && res.Modules[0].ModuleCacheHit
	rep := stampSubprocReport{
		Passed:         res.Passed,
		ModuleCacheHit: hit,
		Hits:           m.hits,
		Misses:         m.misses,
		Writes:         m.writes,
		LeanHits:       m.leanHits,
		LeanMisses:     m.leanMisses,
		DigestHits:     m.digestHits,
		DigestMisses:   m.digestMisses,
		OleanHits:      m.oleanHits,
		OleanMisses:    m.oleanMisses,
	}
	b, err := json.Marshal(rep)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("\n%s%s\n", subprocStampMarker, string(b))
}

func TestPersistentFileStampsCrossSubprocessReuse(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "import ExtPkg.Mod\ndef a := 1\n",
	})
	elanHome := ""
	for _, kv := range baseEnv {
		if strings.HasPrefix(kv, "ELAN_HOME=") {
			elanHome = strings.TrimPrefix(kv, "ELAN_HOME=")
		}
	}
	if elanHome == "" {
		t.Fatalf("missing ELAN_HOME in fake project env: %v", baseEnv)
	}
	extLib := filepath.Join(projDir, ".lake", "packages", "extpkg", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(filepath.Join(extLib, "ExtPkg"), 0o755); err != nil {
		t.Fatal(err)
	}
	extOlean := filepath.Join(extLib, "ExtPkg", "Mod.olean")
	fixed := time.Unix(1700000300, 123456000)
	if err := os.WriteFile(extOlean, []byte("ext-olean-v1"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(extOlean, fixed, fixed)
	manifest := `{"name":"demo","lakeDir":".lake","packagesDir":".lake/packages","packages":[{"name":"extpkg","rev":"abc123","type":"git","url":"https://example.invalid/extpkg"}]}`
	if err := os.WriteFile(filepath.Join(projDir, "lake-manifest.json"), []byte(manifest), 0o644); err != nil {
		t.Fatal(err)
	}
	workerBin := makeFakeWorker(t, fakeWorkerSpec{})

	runSub := func(bypass bool) stampSubprocReport {
		t.Helper()
		cmd := exec.Command(os.Args[0], "-test.v", "-test.run=^TestStampSubprocessHelper$")
		bypassVal := "0"
		if bypass {
			bypassVal = "1"
		}
		cmd.Env = append(os.Environ(),
			"LEAN_FAST_RUN_STAMP_SUBPROC=1",
			"LF_SUB_PROJ="+projDir,
			"LF_SUB_CACHE="+cacheDir,
			"LF_SUB_ELAN="+elanHome,
			"LF_SUB_WORKER="+workerBin,
			"LF_SUB_BYPASS="+bypassVal,
			"LAKE_CACHE_DIR=",
		)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("subprocess failed: %v\n%s", err, string(out))
		}
		for _, line := range strings.Split(string(out), "\n") {
			if strings.HasPrefix(line, subprocStampMarker) {
				var rep stampSubprocReport
				if jErr := json.Unmarshal([]byte(strings.TrimPrefix(line, subprocStampMarker)), &rep); jErr != nil {
					t.Fatalf("decode report %q: %v", line, jErr)
				}
				return rep
			}
		}
		t.Fatalf("marker missing from subprocess output:\n%s", string(out))
		return stampSubprocReport{}
	}

	// Subprocess 1 (cold): brand-new process, populates SQLite file_stamps.
	r1 := runSub(false)
	if !r1.Passed || r1.ModuleCacheHit {
		t.Fatalf("cold subprocess expected passed miss, got %+v", r1)
	}
	if r1.DigestMisses == 0 || r1.OleanMisses != 1 || r1.LeanMisses != 1 || r1.Writes == 0 {
		t.Fatalf("cold subprocess unexpected metrics: %+v", r1)
	}

	// Subprocess 2 (warm): brand-new process with empty in-memory maps MUST hit
	// the single toolchain summary row (skipping per-file toolchain rows), the
	// external .olean digest+header, and the .lean file with 0 writes.
	r2 := runSub(false)
	if !r2.Passed || !r2.ModuleCacheHit {
		t.Fatalf("warm subprocess expected passed cache hit, got %+v", r2)
	}
	if r2.DigestHits != 2 || r2.DigestMisses != 0 ||
		r2.OleanHits != 1 || r2.OleanMisses != 0 ||
		r2.LeanHits != 1 || r2.LeanMisses != 0 ||
		r2.Writes != 0 {
		t.Fatalf("warm subprocess expected 2 digest hits (toolchain summary + ext olean) & 0 writes (cold=%+v warm=%+v)", r1, r2)
	}

	// Subprocess 3: same-length rewrite of ExtPkg/Mod.olean with backdated mtime
	// MUST invalidate via ctime and re-elaborate Demo.A (cache miss).
	if err := os.WriteFile(extOlean, []byte("ext-olean-v2"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(extOlean, fixed, fixed)
	r3 := runSub(false)
	if !r3.Passed || r3.ModuleCacheHit {
		t.Fatalf("same-size backdated edit MUST invalidate module cache: %+v", r3)
	}
	if r3.DigestMisses != 1 || r3.OleanMisses != 1 || r3.Writes != 1 {
		t.Fatalf("expected exactly 1 updated row (ExtPkg/Mod.olean), got %+v", r3)
	}

	// Subprocess 4: atomic inode rename of ExtPkg/Mod.olean with identical size and backdated mtime.
	tmpOlean := extOlean + ".tmp"
	if err := os.WriteFile(tmpOlean, []byte("ext-olean-v3"), 0o644); err != nil {
		t.Fatal(err)
	}
	_ = os.Chtimes(tmpOlean, fixed, fixed)
	if err := os.Rename(tmpOlean, extOlean); err != nil {
		t.Fatal(err)
	}
	r4 := runSub(false)
	if !r4.Passed || r4.ModuleCacheHit {
		t.Fatalf("atomic rename edit MUST invalidate module cache: %+v", r4)
	}
	if r4.DigestMisses != 1 || r4.OleanMisses != 1 || r4.Writes != 1 {
		t.Fatalf("expected exactly 1 updated row after inode rename, got %+v", r4)
	}

	// Subprocess 4b: same-length rewrite of toolchain Init.olean with backdated mtime
	// MUST invalidate the toolchain summary and re-elaborate Demo.A, updating only the
	// modified toolchain file and the single toolchain summary row (2 writes).
	initOlean := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-test", "lib", "lean", "Init.olean")
	_ = os.Chtimes(initOlean, fixed, fixed)
	origInitInfo, err := os.Stat(initOlean)
	if err != nil {
		t.Fatal(err)
	}
	origInitStamp, _ := fsutil.StrictStampFromStat(origInitInfo)
	for range 50 {
		if err := os.WriteFile(initOlean, []byte("in2!"), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Chtimes(initOlean, fixed, fixed)
		if info, sErr := os.Stat(initOlean); sErr == nil {
			if st2, ok := fsutil.StrictStampFromStat(info); ok && st2 != origInitStamp {
				break
			}
		}
		time.Sleep(2 * time.Millisecond)
	}
	r4b := runSub(false)
	if !r4b.Passed || r4b.ModuleCacheHit {
		t.Fatalf("toolchain file edit MUST invalidate summary and module cache: %+v", r4b)
	}
	if r4b.DigestMisses != 2 || r4b.Writes != 2 {
		t.Fatalf("expected 2 digest misses (toolchain summary + Init.olean) and 2 writes, got %+v", r4b)
	}
	r4c := runSub(false)
	if !r4c.Passed || !r4c.ModuleCacheHit || r4c.DigestHits != 2 || r4c.DigestMisses != 0 || r4c.Writes != 0 {
		t.Fatalf("warm subprocess after toolchain edit expected summary hit & 0 writes, got %+v", r4c)
	}

	// Subprocess 5: BypassCache=true MUST ignore file_stamps (0 hits, 0 misses, 0 writes).
	r5 := runSub(true)
	if !r5.Passed || r5.ModuleCacheHit {
		t.Fatalf("BypassCache subprocess expected fresh elaboration, got %+v", r5)
	}
	if r5.Hits != 0 || r5.Misses != 0 || r5.Writes != 0 {
		t.Fatalf("BypassCache must not read or write file_stamps: %+v", r5)
	}
}

func TestLazyReverseDepGraphSkipsScanWhenUnchangedAndUsesCacheOnRipple(t *testing.T) {
	files := map[string]string{
		"Demo/Dep.lean":  "def d : Nat := 1\n",
		"Demo/User.lean": "import Demo.Dep\ndef u : Nat := d\n",
	}
	for i := 0; i < 6; i++ {
		files[fmt.Sprintf("Demo/Other%d.lean", i)] = fmt.Sprintf("def other%d : Nat := %d\n", i, i)
	}
	projDir, cacheDir, baseEnv := makeFakeProject(t, files)
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	v1Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.Dep":  "exp-dep-v1",
			"Demo.User": "exp-user-v1",
		},
	})
	rSeed := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
	if !rSeed.Passed || len(rSeed.Modules) != 2 {
		t.Fatalf("seed check failed: %+v", rSeed)
	}

	var mWarm stampMetrics
	rWarm := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v1Bin), withStampObserver(func(m stampMetrics) { mWarm = m }))
	if !rWarm.Passed || len(rWarm.Modules) != 1 || !rWarm.Modules[0].ModuleCacheHit {
		t.Fatalf("warm check unexpected result: %+v", rWarm)
	}
	if mWarm.leanHits != 1 || mWarm.leanMisses != 0 || mWarm.writes != 0 {
		t.Fatalf("warm check should only touch Demo/Dep.lean stamp, not scan workspace: %+v", mWarm)
	}

	depPath := filepath.Join(projDir, "Demo", "Dep.lean")
	if err := os.WriteFile(depPath, []byte("def d : Nat := 1 -- proof edit\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	var mProof stampMetrics
	rProof := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v1Bin), withStampObserver(func(m stampMetrics) { mProof = m }))
	if !rProof.Passed || len(rProof.Modules) != 1 || rProof.Modules[0].ModuleCacheHit {
		t.Fatalf("proof-only edit unexpected result: %+v", rProof)
	}
	if mProof.leanHits != 0 || mProof.leanMisses != 1 {
		t.Fatalf("proof-only edit should not scan workspace reverse deps: %+v", mProof)
	}

	v2Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.Dep":  "exp-dep-v2",
			"Demo.User": "exp-user-v1",
		},
	})
	if err := os.WriteFile(depPath, []byte("def d : Nat := 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	var mRipple stampMetrics
	rRipple := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v2Bin), withStampObserver(func(m stampMetrics) { mRipple = m }))
	if !rRipple.Passed || len(rRipple.Modules) != 2 {
		t.Fatalf("export-changing edit expected ripple to Demo.User, got %+v", rRipple)
	}
	if mRipple.leanHits < len(files)-1 {
		t.Fatalf("export-changing ripple should reuse cached file_stamps for workspace files, got %+v", mRipple)
	}

	userPath, err := filepath.EvalSymlinks(filepath.Join(projDir, "Demo", "User.lean"))
	if err != nil {
		t.Fatal(err)
	}
	userPath = filepath.Clean(userPath)
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	rows, err := st.LoadFileStamps(context.Background(), []string{userPath})
	if err != nil || len(rows) != 1 {
		_ = st.Close()
		t.Fatalf("LoadFileStamps(User.lean): len=%d err=%v", len(rows), err)
	}
	poisoned := rows[userPath]
	poisoned.ImportsJSON = fmt.Sprintf(`{"v":%d}`, leanStampVersion)
	if err := st.UpsertFileStamps(context.Background(), []store.FileStamp{poisoned}); err != nil {
		_ = st.Close()
		t.Fatal(err)
	}
	if err := st.Close(); err != nil {
		t.Fatal(err)
	}

	v3Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.Dep":  "exp-dep-v3",
			"Demo.User": "exp-user-v1",
		},
	})
	if err := os.WriteFile(depPath, []byte("def d : Nat := 3\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rPoisoned := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v3Bin))
	if !rPoisoned.Passed || len(rPoisoned.Modules) != 1 {
		t.Fatalf("cached builder should observe file_stamps row for User.lean, got %+v", rPoisoned)
	}

	v4Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.Dep":  "exp-dep-v4",
			"Demo.User": "exp-user-v1",
		},
	})
	if err := os.WriteFile(depPath, []byte("def d : Nat := 4\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	var mBypass stampMetrics
	rBypass := Check(context.Background(), cfg, abstract.CheckRequest{
		Targets:     []abstract.FilePath{"Demo/Dep.lean"},
		BypassCache: true,
	}, WithBaseEnv(baseEnv), withWorkerBinary(v4Bin), withStampObserver(func(m stampMetrics) { mBypass = m }))
	if !rBypass.Passed || len(rBypass.Modules) != 2 {
		t.Fatalf("BypassCache ripple must ignore poisoned file_stamps and promote User.lean, got %+v", rBypass)
	}
	if mBypass.hits != 0 || mBypass.writes != 0 {
		t.Fatalf("BypassCache ripple must not read or write file_stamps, got %+v", mBypass)
	}
}

func TestLazyReverseDepGraphScanErrorOnlyFailsWhenRippleNeeded(t *testing.T) {
	if runtime.GOOS == "windows" || os.Geteuid() == 0 {
		t.Skip("chmod 0o000 directory unreadable check requires non-root unix")
	}
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/Dep.lean":  "def d : Nat := 1\n",
		"Demo/User.lean": "import Demo.Dep\ndef u : Nat := d\n",
	})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}

	v1Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.Dep":  "exp-dep-v1",
			"Demo.User": "exp-user-v1",
		},
	})
	rSeed := Check(context.Background(), cfg, abstract.CheckRequest{CheckAll: true},
		WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
	if !rSeed.Passed || len(rSeed.Modules) != 2 {
		t.Fatalf("seed CheckAll failed: %+v", rSeed)
	}

	blockedDir := filepath.Join(projDir, "Demo", "Blocked")
	if err := os.MkdirAll(blockedDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(blockedDir, 0o000); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		_ = os.Chmod(blockedDir, 0o755)
	})

	rWarm := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
	if !rWarm.Passed || rWarm.Failure != nil || len(rWarm.Modules) != 1 {
		t.Fatalf("warm check should succeed without scanning unreadable sibling dir, got %+v", rWarm)
	}

	depPath := filepath.Join(projDir, "Demo", "Dep.lean")
	if err := os.WriteFile(depPath, []byte("def d : Nat := 1 -- proof edit\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rProof := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
	if !rProof.Passed || rProof.Failure != nil || len(rProof.Modules) != 1 {
		t.Fatalf("proof-only edit should succeed without scanning unreadable sibling dir, got %+v", rProof)
	}

	v2Bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.Dep":  "exp-dep-v2",
			"Demo.User": "exp-user-v1",
		},
	})
	if err := os.WriteFile(depPath, []byte("def d : Nat := 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rRipple := Check(context.Background(), cfg, abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Dep.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(v2Bin))
	if rRipple.Passed || rRipple.Failure == nil || rRipple.Failure.Kind != abstract.ErrOther ||
		!strings.Contains(rRipple.Failure.Message, "scan reverse dependencies") {
		t.Fatalf("export-changing edit must fail with scan reverse dependencies error, got %+v", rRipple)
	}
}

func TestRippleAdvanceContextCancelAndTimeout(t *testing.T) {
	projDir := t.TempDir()
	demoDir := filepath.Join(projDir, "Demo")
	if err := os.MkdirAll(demoDir, 0o755); err != nil {
		t.Fatal(err)
	}
	depFile := filepath.Join(demoDir, "Dep.lean")
	if err := os.WriteFile(depFile, []byte("def d : Nat := 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	plan := &workspace.CheckPlan{
		Layout: &workspace.ProjectLayout{
			ProjectRoot: projDir,
			PackageName: "Demo",
			Libs:        []workspace.LibTargetSpec{{Name: "Demo", SrcDir: projDir, Roots: []string{"Demo"}}},
		},
		Levels: [][]workspace.PlannedModule{{{Module: "Demo.Dep", AbsFile: depFile, IsTarget: true}}},
	}
	wave := map[string]workspace.ResolvedModuleArtifact{
		"Demo.Dep": {Module: "Demo.Dep", OleanExportHash: "pub-new", PrivateExportHash: "pub-new", AxiomDigest: "ax1"},
	}

	cancelCtx, cancel := context.WithCancel(context.Background())
	cancel()
	rip1 := rippleState{promoted: map[string]bool{"Demo.Dep": true}}
	if more, f := rip1.advance(cancelCtx, nil, plan, nil, wave, nil); more || f == nil || f.Kind != abstract.ErrCanceled {
		t.Fatalf("expected ErrCanceled on canceled context with ripple needed, got more=%v f=%+v", more, f)
	}
	matchingPre := workspace.BaselineSnapshotFromMap(map[string]workspace.ModuleBaseline{
		"Demo.Dep": {OleanExportHash: "pub-new", PrivateExportHash: "pub-new", AxiomDigest: "ax1"},
	})
	rip1Noop := rippleState{promoted: map[string]bool{"Demo.Dep": true}}
	if more, f := rip1Noop.advance(cancelCtx, nil, plan, matchingPre, wave, nil); more || f == nil || f.Kind != abstract.ErrCanceled {
		t.Fatalf("expected ErrCanceled on canceled context when no ripple needed, got more=%v f=%+v", more, f)
	}

	dlCtx, dlCancel := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
	defer dlCancel()
	rip2 := rippleState{promoted: map[string]bool{"Demo.Dep": true}}
	if more, f := rip2.advance(dlCtx, nil, plan, nil, wave, nil); more || f == nil || f.Kind != abstract.ErrTimedOut {
		t.Fatalf("expected ErrTimedOut on expired deadline, got more=%v f=%+v", more, f)
	}
}

func BenchmarkCheckLazyReverseDeps(b *testing.B) {
	const workspaceFiles = 2000

	setupLargeWorkspace := func(b *testing.B, seedStamps bool) (string, string, []string, string, string) {
		b.Helper()
		files := make(map[string]string, workspaceFiles+2)
		files["Demo/Target.lean"] = "def targetVal : Nat := 1\n"
		files["Demo/Consumer.lean"] = "import Demo.Target\ndef consumerVal : Nat := targetVal + 1\n"
		for i := 0; i < workspaceFiles; i++ {
			dir := fmt.Sprintf("Demo/G%02d", i/100)
			files[fmt.Sprintf("%s/M%04d.lean", dir, i)] = fmt.Sprintf("def m%d : Nat := %d\n", i, i)
		}
		projDir, cacheDir, baseEnv := makeFakeProject(b, files)
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		v1Bin := makeFakeWorker(b, fakeWorkerSpec{
			ExportHashByMod: map[string]string{
				"Demo.Target":   "exp-target-v1",
				"Demo.Consumer": "exp-consumer-v1",
			},
		})
		req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Target.lean"}}
		if !seedStamps {
			req.Targets = []abstract.FilePath{"Demo/Target.lean", "Demo/Consumer.lean"}
			req.SkipReverseDeps = true
		}
		r := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
		if !r.Passed || len(r.Modules) != 2 {
			b.Fatalf("seed check failed: passed=%v mods=%d failure=%+v", r.Passed, len(r.Modules), r.Failure)
		}
		v2Bin := makeFakeWorker(b, fakeWorkerSpec{
			ExportHashByMod: map[string]string{
				"Demo.Target":   "exp-target-v2",
				"Demo.Consumer": "exp-consumer-v1",
			},
		})
		return projDir, cacheDir, baseEnv, v1Bin, v2Bin
	}

	b.Run("WarmCheck_2000Files_WarmStamps", func(b *testing.B) {
		projDir, cacheDir, baseEnv, v1Bin, _ := setupLargeWorkspace(b, true)
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Target.lean"}}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			res := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
			if !res.Passed || res.Failure != nil || len(res.Modules) != 1 || !res.Modules[0].ModuleCacheHit {
				b.Fatalf("unexpected warm check result: %+v", res)
			}
		}
	})

	b.Run("WarmCheck_2000Files_BypassCache", func(b *testing.B) {
		projDir, cacheDir, baseEnv, v1Bin, _ := setupLargeWorkspace(b, false)
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Target.lean"}, BypassCache: true}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			res := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
			if !res.Passed || res.Failure != nil || len(res.Modules) != 1 {
				b.Fatalf("unexpected bypass-cache check result: %+v", res)
			}
		}
	})

	b.Run("ProofOnlyEdit_2000Files_WarmStamps", func(b *testing.B) {
		projDir, cacheDir, baseEnv, v1Bin, _ := setupLargeWorkspace(b, true)
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Target.lean"}}
		targetPath := filepath.Join(projDir, "Demo", "Target.lean")
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			b.StopTimer()
			if err := os.WriteFile(targetPath, []byte(fmt.Sprintf("def targetVal : Nat := 1 -- edit %d\n", i)), 0o644); err != nil {
				b.Fatal(err)
			}
			b.StartTimer()
			res := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(v1Bin))
			if !res.Passed || res.Failure != nil || len(res.Modules) != 1 || res.Modules[0].ModuleCacheHit {
				b.Fatalf("unexpected proof-only edit result: %+v", res)
			}
		}
	})

	b.Run("ExportChangeRipple_2000Files_WarmStamps", func(b *testing.B) {
		projDir, cacheDir, baseEnv, v1Bin, v2Bin := setupLargeWorkspace(b, true)
		cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
		req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/Target.lean"}}
		targetPath := filepath.Join(projDir, "Demo", "Target.lean")
		bins := []string{v2Bin, v1Bin}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			b.StopTimer()
			if err := os.WriteFile(targetPath, []byte(fmt.Sprintf("def targetVal : Nat := %d\n", i+2)), 0o644); err != nil {
				b.Fatal(err)
			}
			b.StartTimer()
			res := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bins[i%2]))
			if !res.Passed || res.Failure != nil || len(res.Modules) != 2 ||
				res.Modules[0].Module != "Demo.Target" || res.Modules[1].Module != "Demo.Consumer" {
				b.Fatalf("unexpected export-change ripple result: %+v", res)
			}
		}
	})
}

func TestLeanStampVersionInvalidatesStalePrintAxiomsStamp(t *testing.T) {
	ctx := context.Background()
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "theorem a : True := True.intro\n",
		"Demo/B.lean": "import Demo.A\n#printaxioms a\n",
		"Demo/C.lean": "import Demo.A\n#print a\n",
	})
	bPath := filepath.Join(projDir, "Demo", "B.lean")
	bSrc, err := os.ReadFile(bPath)
	if err != nil {
		t.Fatal(err)
	}
	fi, err := os.Stat(bPath)
	if err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(bSrc)
	canonB, err := filepath.EvalSymlinks(bPath)
	if err != nil {
		t.Fatal(err)
	}

	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()

	// Seed a stale v5 stamp that erroneously recorded inspects_axioms=false for `#printaxioms a`.
	staleV5 := `{"v":5,"imports":[{"module":"Demo.A"}]}`
	if _, ok := decodeLeanStampJSON(staleV5); ok {
		t.Fatal("stale v5 lean stamp must be rejected under current leanStampVersion")
	}
	if err := st.UpsertFileStamps(ctx, []store.FileStamp{{
		Path:        filepath.Clean(canonB),
		SizeBytes:   fi.Size(),
		MtimeNS:     fi.ModTime().UnixNano(),
		Ino:         fsutil.StatInode(fi).Ino,
		SHA256:      sum[:],
		ImportsJSON: staleV5,
	}}); err != nil {
		t.Fatal(err)
	}

	// PlanCheck + buildWorkspaceReverseDepsCached must invalidate v5 and refresh Demo.B (InspectsAxioms)
	// and Demo.C (InspectsAxioms + PrintsProofs).
	plan, err := workspace.PlanCheck(ctx, cacheDir, workspace.CheckPlanInput{
		WorktreeDir: projDir,
		Targets:     []string{filepath.Join(projDir, "Demo", "A.lean")},
		ClientEnv:   buildClientEnv(baseEnv, nil),
	})
	if err != nil {
		t.Fatalf("PlanCheck: %v", err)
	}
	var m stampMetrics
	rd, err := buildWorkspaceReverseDepsCached(ctx, st, plan.Layout, &m)
	if err != nil {
		t.Fatalf("buildWorkspaceReverseDepsCached: %v", err)
	}
	if !rd.InspectsAxioms["Demo.B"] || !rd.InspectsAxioms["Demo.C"] || !rd.PrintsProofs["Demo.C"] {
		t.Fatalf("expected Demo.B InspectsAxioms=true and Demo.C InspectsAxioms/PrintsProofs=true, got inspects=%v prints=%v", rd.InspectsAxioms, rd.PrintsProofs)
	}
	if m.leanMisses == 0 || m.writes == 0 {
		t.Fatalf("expected stale v5 stamp to miss and rewrite, got %+v", m)
	}
	// Second scan must hit the refreshed v6 stamps and preserve both flags.
	var m2 stampMetrics
	rd2, err := buildWorkspaceReverseDepsCached(ctx, st, plan.Layout, &m2)
	if err != nil {
		t.Fatalf("second buildWorkspaceReverseDepsCached: %v", err)
	}
	if !rd2.InspectsAxioms["Demo.B"] || !rd2.InspectsAxioms["Demo.C"] || !rd2.PrintsProofs["Demo.C"] || m2.leanMisses != 0 || m2.leanHits < 3 {
		t.Fatalf("expected refreshed v6 stamp hit preserving flags, got inspects=%v prints=%v metrics=%+v", rd2.InspectsAxioms, rd2.PrintsProofs, m2)
	}
}

func TestProofOnlyEditRipplesToTransitivePrintsProofsConsumer(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean":       "theorem foo : 1 = 1 := rfl\n",
		"Demo/Mid.lean":     "import Demo.A\ndef mid := 1\n",
		"Demo/Printer.lean": "import Demo.Mid\n#guard_msgs in #print foo\n",
		"Demo/Plain.lean":   "import Demo.Mid\ndef plain := mid\n",
	})
	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(projDir),
		CacheDir:   abstract.DirPath(cacheDir),
	}
	// Fake worker always returns identical OleanExportHash, PrivateExportHash,
	// and AxiomDigest for Demo.A even after proof-only edits.
	bin := makeFakeWorker(t, fakeWorkerSpec{
		ExportHashByMod: map[string]string{
			"Demo.A":       "exp-a-const",
			"Demo.Mid":     "exp-mid-const",
			"Demo.Printer": "exp-printer-const",
			"Demo.Plain":   "exp-plain-const",
		},
		AxiomDigest: "ax-const",
	})

	// Seed full workspace baseline so Demo.A, Demo.Mid, Demo.Printer, Demo.Plain are baselined.
	seed := Check(context.Background(), cfg,
		abstract.CheckRequest{CheckAll: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !seed.Passed || seed.Failure != nil || len(seed.Modules) != 4 {
		t.Fatalf("seed CheckAll failed: %+v", seed)
	}

	// Unchanged Demo.A must NOT ripple to Demo.Printer or Demo.Plain.
	unchanged := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !unchanged.Passed || unchanged.Failure != nil || len(unchanged.Modules) != 1 || unchanged.Modules[0].Module != "Demo.A" {
		t.Fatalf("expected unchanged Demo.A not to ripple, got %+v", unchanged)
	}

	// Proof-only edit to Demo.A preserves OleanExportHash/PrivateExportHash/AxiomDigest
	// but changes SourceHash, so transitive PrintsProofs consumer Demo.Printer MUST ripple
	// while Demo.Plain MUST NOT.
	if err := os.WriteFile(filepath.Join(projDir, "Demo", "A.lean"), []byte("theorem foo : 1 = 1 := by decide\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rippled := Check(context.Background(), cfg,
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !rippled.Passed || rippled.Failure != nil {
		t.Fatalf("proof-only edit check failed: %+v", rippled)
	}
	gotMods := make(map[abstract.ModuleName]bool, len(rippled.Modules))
	for _, mr := range rippled.Modules {
		gotMods[mr.Module] = true
	}
	if !gotMods["Demo.A"] || !gotMods["Demo.Printer"] {
		t.Fatalf("expected proof-only edit on Demo.A to ripple to transitive #print consumer Demo.Printer, got modules=%+v", rippled.Modules)
	}
	if gotMods["Demo.Plain"] {
		t.Fatalf("expected unrelated consumer Demo.Plain not to ripple on proof-only edit, got modules=%+v", rippled.Modules)
	}
}

func TestBuildWorkspaceReverseDepsCachedPrefixAndPrintsProofs(t *testing.T) {
	projDir := t.TempDir()
	extSrcDir := t.TempDir()
	cacheDir := t.TempDir()

	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatalf("store.Open: %v", err)
	}
	defer func() { _ = st.Close() }()

	writeFile := func(p, content string) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	writeFile(filepath.Join(projDir, "Demo", "Base.lean"), "theorem foo : True := trivial\n")
	const insideCount = 135
	for i := range insideCount {
		var body strings.Builder
		body.WriteString("import Demo.Base\n")
		if i%15 == 0 {
			body.WriteString("#print axioms foo\n")
		}
		if i%15 == 1 {
			body.WriteString("#print foo\n")
		}
		body.WriteString("def v : Nat := 1\n")
		writeFile(filepath.Join(projDir, "Demo", fmt.Sprintf("Grp%02d", i/20), fmt.Sprintf("M%03d.lean", i)), body.String())
	}
	writeFile(filepath.Join(extSrcDir, "Ext", "OutPrinter.lean"), "import Demo.Base\n#print foo\n")
	writeFile(filepath.Join(extSrcDir, "Ext", "OutAxiom.lean"), "import Demo.Base\n#print axioms foo\n")

	if err := st.UpsertFileStamps(context.Background(), []store.FileStamp{{
		Path:        filepath.Join(projDir, ".lake", "build", "lib", "lean", "Demo", "Base.olean"),
		SizeBytes:   16,
		MtimeNS:     1,
		Ino:         1,
		SHA256:      make([]byte, 32),
		ImportsJSON: `[]`,
	}}); err != nil {
		t.Fatalf("seed unrelated stamp: %v", err)
	}

	layout := &workspace.ProjectLayout{
		ProjectRoot: projDir,
		PackageName: "demo",
		SrcDirs:     []string{projDir, extSrcDir},
		Libs: []workspace.LibTargetSpec{
			{Name: "Demo", SrcDir: projDir, Roots: []string{"Demo"}},
			{Name: "Ext", SrcDir: extSrcDir, Roots: []string{"Ext"}},
		},
	}
	totalFiles := 1 + insideCount + 2
	wantInspects := 18 + 2
	wantPrints := 9 + 1

	var coldMetrics stampMetrics
	rdCold, err := buildWorkspaceReverseDepsCached(context.Background(), st, layout, &coldMetrics)
	if err != nil {
		t.Fatalf("cold buildWorkspaceReverseDepsCached: %v", err)
	}
	if coldMetrics.leanMisses != totalFiles || coldMetrics.leanHits != 0 || coldMetrics.writes != totalFiles {
		t.Fatalf("cold metrics = %+v, want misses=%d hits=0 writes=%d", coldMetrics, totalFiles, totalFiles)
	}
	if len(rdCold.Headers) != totalFiles || len(rdCold.RevImporters["Demo.Base"]) != totalFiles-1 {
		t.Fatalf("cold graph counts: headers=%d rev=%d", len(rdCold.Headers), len(rdCold.RevImporters["Demo.Base"]))
	}
	if len(rdCold.InspectsAxioms) != wantInspects || !rdCold.InspectsAxioms["Ext.OutAxiom"] {
		t.Fatalf("cold InspectsAxioms = %d (Ext.OutAxiom=%v), want %d", len(rdCold.InspectsAxioms), rdCold.InspectsAxioms["Ext.OutAxiom"], wantInspects)
	}
	if len(rdCold.PrintsProofs) != wantPrints || !rdCold.PrintsProofs["Ext.OutPrinter"] {
		t.Fatalf("cold PrintsProofs = %d (Ext.OutPrinter=%v), want %d", len(rdCold.PrintsProofs), rdCold.PrintsProofs["Ext.OutPrinter"], wantPrints)
	}

	var warmMetrics stampMetrics
	rdWarm, err := buildWorkspaceReverseDepsCached(context.Background(), st, layout, &warmMetrics)
	if err != nil {
		t.Fatalf("warm buildWorkspaceReverseDepsCached: %v", err)
	}
	if warmMetrics.leanHits != totalFiles || warmMetrics.leanMisses != 0 || warmMetrics.writes != 0 {
		t.Fatalf("warm metrics = %+v, want hits=%d misses=0 writes=0", warmMetrics, totalFiles)
	}
	if !reflect.DeepEqual(rdCold.RevImporters, rdWarm.RevImporters) ||
		!reflect.DeepEqual(rdCold.InspectsAxioms, rdWarm.InspectsAxioms) ||
		!reflect.DeepEqual(rdCold.PrintsProofs, rdWarm.PrintsProofs) ||
		len(rdCold.Headers) != len(rdWarm.Headers) {
		t.Fatal("warm cached reverse-deps graph diverged from cold scan")
	}
	for mod, coldHdr := range rdCold.Headers {
		warmHdr, ok := rdWarm.Headers[mod]
		if !ok || coldHdr.IsModule != warmHdr.IsModule || coldHdr.Prelude != warmHdr.Prelude || !slices.Equal(coldHdr.Imports, warmHdr.Imports) {
			t.Fatalf("header mismatch for %s: cold=%+v warm=%+v", mod, coldHdr, warmHdr)
		}
	}

	cancelCtx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := buildWorkspaceReverseDepsCached(cancelCtx, st, layout, nil); !errors.Is(err, context.Canceled) {
		t.Fatalf("expected context.Canceled, got %v", err)
	}
}
