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
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

// Compile-time check that Check satisfies abstract.CheckFn semantics.
var _ abstract.CheckFn = func(ctx context.Context, cfg abstract.Config, req abstract.CheckRequest) abstract.CheckResult {
	return Check(ctx, cfg, req)
}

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
	os.Exit(m.Run())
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
		_ = os.WriteFile(spec.PIDFilePath, []byte(fmt.Sprintf("%d\n", os.Getpid())), 0o600)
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
			_ = os.WriteFile(spec.ChildPIDFilePath, []byte(fmt.Sprintf("%d\n", c.Process.Pid)), 0o600)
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
			ImportMS: 1,
			Diags:    spec.InitDiags,
			FatalErr: spec.InitFatalErr,
		})
		return 0
	}

	writeJSON(workerInitAck{Op: "init_ack", OK: true, ImportMS: 1, Diags: spec.InitDiags})

	if spec.Mode == "stall_before_check" {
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
		TheoremMisses:        max(spec.TheoremsTotal-spec.TheoremHits, 0),
		SorryCount:           spec.SorryCount,
		SorryDecls:           spec.SorryDecls,
		OleanParts:           oleanParts,
		OleanExportHash:      expHash,
		PrivateExportHash:    expHash,
		ModuleAutomationHash: expHash,
		AxiomDigest:          axDigest,
		ElapsedMS:            1,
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

func makeFakeWorker(t *testing.T, spec fakeWorkerSpec) string {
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

func makeFakeProject(t *testing.T, files map[string]string) (projDir, cacheDir string, baseEnv []string) {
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
	return fmt.Sprintf(`{"schema":"LFPCv5","records":[{"added":[{"n":["s",null,%q],"l":[],"t":"abcd"}],"deps":[],"decl_axioms":[],"sorry_decls":[],"diags":[]}]}`, name)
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

	// Now release holder after 90ms and verify waiting Check succeeds with QueueWait recorded.
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	go func() {
		time.Sleep(90 * time.Millisecond)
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
	pidFile := filepath.Join(t.TempDir(), "worker.pid")
	childPIDFile := filepath.Join(t.TempDir(), "child.pid")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		Mode:             "leak_child",
		PIDFilePath:      pidFile,
		ChildPIDFilePath: childPIDFile,
	})
	midCtx, cancelMid := context.WithCancel(context.Background())
	go func() {
		time.Sleep(150 * time.Millisecond)
		cancelMid()
	}()
	start := time.Now()
	resMid := Check(
		midCtx,
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
	)
	if resMid.Passed || resMid.Failure == nil || resMid.Failure.Kind != abstract.ErrCanceled {
		t.Fatalf("expected ErrCanceled mid-flight, got %+v", resMid)
	}
	if time.Since(start) > 5*time.Second {
		t.Fatalf("cancellation took too long: %s", time.Since(start))
	}
	assertProcessDeadFromFile(t, pidFile)
	assertProcessDeadFromFile(t, childPIDFile)
}

func TestModuleTimeoutKillsWorkerAndGrandchild(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	pidFile := filepath.Join(t.TempDir(), "worker.pid")
	childPIDFile := filepath.Join(t.TempDir(), "child.pid")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		Mode:             "leak_child",
		PIDFilePath:      pidFile,
		ChildPIDFilePath: childPIDFile,
	})
	res := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{
			Targets:         []abstract.FilePath{"Demo/A.lean"},
			ModuleTimeout:   150 * time.Millisecond,
			SkipReverseDeps: true,
		},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
	)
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
			withMemSampleFn(func(pid, pgid int) int64 { return 16 * mibBytes }),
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
	if validateLFPCv5Payload([]byte(`{"schema":"LFPCv4","records":[]}`)) {
		t.Fatal("accepted wrong proof schema version")
	}
	if validateLFPCv5Payload([]byte(`{"schema":"LFPCv5","records":[{"added":[],"deps":[],"decl_axioms":[],"sorry_decls":[],"diags":[{"s":"error"}]}]}`)) {
		t.Fatal("accepted proof record containing error diag")
	}
	if !validateLFPCv5Payload([]byte(validLFPCv5Payload("foo"))) {
		t.Fatal("rejected valid LFPCv5 payload")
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

	// Second scenario: entries older than 24h are evicted with EvictedUnder24h == 0.
	cache2 := filepath.Join(t.TempDir(), "cache-old")
	nowMu.Lock()
	now = time.Unix(1_700_000_000, 0)
	nowMu.Unlock()
	st2, err := store.Open(cache2, store.WithNow(nowFn))
	if err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 3; i++ {
		if err := st2.PutProof(context.Background(), fmt.Sprintf("%064x", i+100), bigBlob); err != nil {
			t.Fatal(err)
		}
		advance(time.Second)
	}
	_ = st2.Close()

	// Advance clock by 25 hours so the seeded proof entries are old (>= 24h).
	advance(25 * time.Hour)
	writeHostJSON(t, cache2, `{"max_cache_disk_mib": 1}`)
	res2 := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cache2)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, BypassCache: true, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), WithNow(nowFn), withWorkerBinary(bin),
	)
	if !res2.Passed {
		t.Fatalf("unexpected fail: %+v", res2)
	}
	if res2.EvictedUnder24h != 0 {
		t.Fatalf("expected EvictedUnder24h=0 for entries >24h old, got %d", res2.EvictedUnder24h)
	}
	stats, err := store.StatsOffline(context.Background(), cache2)
	if err != nil {
		t.Fatal(err)
	}
	if stats.EvictedTotal == 0 {
		t.Fatalf("expected old entries evicted in store counters, got %+v", stats)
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

	// Modify Dep.lean export hash on a new edit so ripple triggers and reads User.lean from file_stamps!
	depPath := filepath.Join(projDir, "Demo", "Dep.lean")
	time.Sleep(10 * time.Millisecond)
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
		t.Fatalf("expected both modules failed, got %+v", rFail.Modules)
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
	realRoot := t.TempDir()
	linkRoot := filepath.Join(t.TempDir(), "link-tmp")
	if err := os.Symlink(realRoot, linkRoot); err != nil {
		t.Fatal(err)
	}
	// Build fake project under realRoot, invoke Check using the symlinked ancestor path!
	elanHome := filepath.Join(realRoot, "elan")
	sys := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-test")
	for _, d := range []string{filepath.Join(sys, "bin"), filepath.Join(sys, "lib", "lean")} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, b := range []string{"lean", "leanc", "lake"} {
		_ = os.WriteFile(filepath.Join(sys, "bin", b), []byte("#!/bin/sh\nexit 0\n"), 0o755)
	}
	_ = os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init"), 0o644)
	_ = os.WriteFile(filepath.Join(sys, "lib", "lean", "Init.olean"), []byte("init"), 0o644)

	realProj := filepath.Join(realRoot, "proj")
	_ = os.MkdirAll(filepath.Join(realProj, "Demo"), 0o755)
	_ = os.WriteFile(filepath.Join(realProj, "lean-toolchain"), []byte("leanprover/lean4:v4.99.0-test\n"), 0o644)
	_ = os.WriteFile(filepath.Join(realProj, "lakefile.toml"), []byte("name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"), 0o644)
	_ = os.WriteFile(filepath.Join(realProj, "Demo", "A.lean"), []byte("def a := 1\n"), 0o644)

	symProj := filepath.Join(linkRoot, "proj")
	symCache := filepath.Join(linkRoot, "cache")
	symTarget := filepath.Join(symProj, "Demo", "A.lean")
	baseEnv := []string{"PATH=" + os.Getenv("PATH"), "HOME=" + realRoot, "ELAN_HOME=" + elanHome}
	bin := makeFakeWorker(t, fakeWorkerSpec{})

	r1 := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(symProj), CacheDir: abstract.DirPath(symCache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{abstract.FilePath(symTarget)}, SkipReverseDeps: true},
		WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if !r1.Passed || r1.Modules[0].File != "Demo/A.lean" || r1.Modules[0].ModuleCacheHit {
		t.Fatalf("symlinked ancestor check failed: %+v", r1)
	}
	// Warm hit via real (canonical) path must reuse the same CAS artifact!
	r2 := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(realProj), CacheDir: abstract.DirPath(filepath.Join(realRoot, "cache"))},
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

	// Error classifiers cover missing dep, toolchain mismatch, cycle, symlink escape, canceled, deadline.
	if f := classifyPlanError(context.Background(), errors.New("external module \"Foo\" has no built artifacts in search paths")); f.Kind != abstract.ErrMissingDep {
		t.Fatalf("got %+v, want ErrMissingDep", f)
	}
	if f := classifyPlanError(context.Background(), errors.New("donor /tmp/x missing lean-toolchain")); f.Kind != abstract.ErrMissingDep {
		t.Fatalf("got %+v, want ErrMissingDep", f)
	}
	if f := classifyPlanError(context.Background(), errors.New("donor /tmp/x uses toolchain v1, workspace requires v2")); f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("got %+v, want ErrInvalidInput", f)
	}
	if f := classifyPlanError(context.Background(), errors.New("import cycle detected: A -> B -> A")); f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("got %+v, want ErrInvalidInput", f)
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

	// Directory target check stamps both local .lean files (v:1) AND external
	// .olean artifacts + toolchain binaries/lib tree (v:2) in file_stamps, and
	// hits with 0 writes on run 2.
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
	var m1, m2 stampMetrics
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo"}, SkipReverseDeps: true} // also covers directory target
	r1 := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin), withStampObserver(func(m stampMetrics) { m1 = m }))
	if !r1.Passed {
		t.Fatalf("r1 failed: %+v", r1)
	}
	if m1.leanMisses != 1 || m1.writes < 1 {
		t.Fatalf("expected Demo/A.lean miss and persisted writes, got %+v", m1)
	}
	if runtime.GOOS == "linux" || runtime.GOOS == "darwin" {
		if m1.digestMisses == 0 || m1.oleanMisses != 1 {
			t.Fatalf("expected toolchain/external digest + olean stamp misses, got %+v", m1)
		}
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
		meta, decOK := decodeDigestStampJSON(extRow.ImportsJSON)
		if !decOK || meta.V != digestStampVersion || !meta.HasOlean || meta.IsV2 {
			t.Fatalf("unexpected ext .olean ImportsJSON payload: %q (dec=%+v ok=%v)", extRow.ImportsJSON, meta, decOK)
		}
	}
	r2 := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin), withStampObserver(func(m stampMetrics) { m2 = m }))
	if !r2.Passed || !r2.Modules[0].ModuleCacheHit {
		t.Fatalf("r2 expected warm cache hit: %+v", r2)
	}
	if m2.leanHits != 1 || m2.writes != 0 {
		t.Fatalf("expected warm stamp hit with 0 writes on run 2, got %+v", m2)
	}

	// Verify symlinked cache.sqlite fails cleanly with ErrInvalidInput.
	badCache := filepath.Join(t.TempDir(), "badcache")
	_ = os.MkdirAll(badCache, 0o700)
	_ = os.Symlink("/nonexistent/db.sqlite", filepath.Join(badCache, store.DBFileName))
	rBadDB := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(badCache)},
		req, WithBaseEnv(baseEnv), withWorkerBinary(bin),
	)
	if rBadDB.Passed || rBadDB.Failure == nil || rBadDB.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("expected ErrInvalidInput for symlinked cache.sqlite, got %+v", rBadDB.Failure)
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

			var script string
			if sleepChild {
				script = "#!/bin/sh\nexec sleep 30\n"
			} else {
				script = `#!/bin/sh
echo 'LF_LAKEVAL_JSON={"pkg_name":"dyn","src_dir":".","packages_dir":".lake/packages","build_type":"release","precompile_modules":false,"requires_module_system":false,"allow_non_modules":true,"pkg_weak_args":[],"pkg_more_args":[],"pkg_lean_options":[],"requires":[],"extern_libs":[],"default_targets":[],"libs":[{"name":"Dyn","src_dir":".","roots":["Dyn"],"globs":["Dyn.+"],"build_type":"release","precompile_modules":false,"requires_module_system":false,"allow_non_modules":true,"weak_args":[],"more_args":[],"lean_options":[]}],"exes":[]}'
exit 0
`
			}
			if err := os.WriteFile(filepath.Join(tcRoot, "bin", "lean"), []byte(script), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.MkdirAll(filepath.Join(projDir, "Dyn"), 0o755); err != nil {
				t.Fatal(err)
			}
			// Unique comment busts internal/lakefile's in-process evalCache across runs.
			lakeContent := fmt.Sprintf("import Lake\nopen Lake DSL\n-- unique:%s:%d\nmeta if true then\npackage dyn\n", name, time.Now().UnixNano())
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
					if pgid != 0 {
						t.Errorf("expected pgid=0 for non-leader lakefile eval watchdog, got %d", pgid)
					}
					if !sleepChild && !spiked.Load() {
						// Let the short shell stub emit LF_LAKEVAL_JSON and exit 0 into a zombie
						// before reporting the RAM spike so PlanCheck returns pErr == nil.
						time.Sleep(100 * time.Millisecond)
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
				t.Fatalf("hanging non-leader lakefile eval was not killed promptly (took %s)", elapsed)
			}
			if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrFileRamExceeded {
				t.Fatalf("expected ErrFileRamExceeded for over-limit dynamic lakefile eval, got passed=%v failure=%+v", res.Passed, res.Failure)
			}
		})
	}
}

func TestStalledStdinPipeDoesNotDeadlockOnTimeout(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{
		"Demo/A.lean": "def a := 1\n",
	})
	pidFile := filepath.Join(t.TempDir(), "worker.pid")
	bin := makeFakeWorker(t, fakeWorkerSpec{
		Mode:        "stall_before_check",
		PIDFilePath: pidFile,
	})
	// Content > 512 KiB exceeds Linux pipe capacity (64 KiB) so write(checkFrame)
	// blocks inside the OS stdin pipe while the worker refuses to read it.
	huge := []byte("-- " + strings.Repeat("x", 600*1024) + "\ndef a := 1\n")
	start := time.Now()
	res := Check(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
		abstract.CheckRequest{
			StdinFile:     "Demo/A.lean",
			StdinContent:  huge,
			ModuleTimeout: 150 * time.Millisecond,
		},
		WithBaseEnv(baseEnv),
		withWorkerBinary(bin),
	)
	elapsed := time.Since(start)
	if elapsed > 4*time.Second {
		t.Fatalf("Check deadlocked on stalled stdin pipe write: took %s", elapsed)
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

func assertProcessDeadFromFile(t *testing.T, pidFile string) {
	t.Helper()
	raw, err := os.ReadFile(pidFile)
	if err != nil {
		return // process didn't even get far enough to write PID
	}
	var pid int
	if _, err := fmt.Sscanf(strings.TrimSpace(string(raw)), "%d", &pid); err != nil || pid <= 0 {
		return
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

func isPIDAlive(pid int) bool {
	if runtime.GOOS == "linux" {
		data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
		if err != nil {
			return false
		}
		// Zombie ('Z') counts as terminated/reaping.
		closeP := strings.LastIndexByte(string(data), ')')
		if closeP > 0 && closeP+2 < len(data) {
			state := strings.Fields(string(data[closeP+1:]))
			if len(state) > 0 && state[0] == "Z" {
				return false
			}
		}
		return true
	}
	return false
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
	if _, ok := decodeDigestStampJSON(v1JSON); ok {
		t.Fatal("v:1 payload erroneously decoded as v:2 digest stamp")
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
		ImportsJSON: v1JSON,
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
	if loaded[leanPath].ImportsJSON != v1JSON {
		t.Fatalf("v:1 .lean row was overwritten: got %q want %q", loaded[leanPath].ImportsJSON, v1JSON)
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
	if recheck[leanPath].ImportsJSON != v1JSON {
		t.Fatalf("direct StoreDigest overwrote v:1 row: %q", recheck[leanPath].ImportsJSON)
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
	if wrote := sc.flush(ctx); wrote != 6 {
		t.Fatalf("expected 6 persisted toolchain stamps, got %d", wrote)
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
	// every toolchain binary, lib/lean file, external .olean digest+header, and .lean file.
	r2 := runSub(false)
	if !r2.Passed || !r2.ModuleCacheHit {
		t.Fatalf("warm subprocess expected passed cache hit, got %+v", r2)
	}
	if r2.DigestHits != r1.DigestMisses || r2.DigestMisses != 0 ||
		r2.OleanHits != 1 || r2.OleanMisses != 0 ||
		r2.LeanHits != 1 || r2.LeanMisses != 0 ||
		r2.Writes != 0 {
		t.Fatalf("warm subprocess expected 100%% file_stamps hit & 0 writes (cold=%+v warm=%+v)", r1, r2)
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

	// Subprocess 5: BypassCache=true MUST ignore file_stamps (0 hits, 0 misses, 0 writes).
	r5 := runSub(true)
	if !r5.Passed || r5.ModuleCacheHit {
		t.Fatalf("BypassCache subprocess expected fresh elaboration, got %+v", r5)
	}
	if r5.Hits != 0 || r5.Misses != 0 || r5.Writes != 0 {
		t.Fatalf("BypassCache must not read or write file_stamps: %+v", r5)
	}
}

func TestBuildWorkspaceReverseDepsCachedParallelAndPrefixScan(t *testing.T) {
	ctx := context.Background()
	projDir := t.TempDir()
	cacheDir := t.TempDir()

	// Create 160 modules (> prefixScanThreshold=128) across nested directories to
	// exercise parallel walkLeanDir, LoadFileStampsByPrefix, and parallel header/axiom scans.
	const totalFiles = 160
	srcDir := filepath.Join(projDir, "Pkg")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		t.Fatal(err)
	}
	baseFile := filepath.Join(srcDir, "Base.lean")
	if err := os.WriteFile(baseFile, []byte("def baseVal : Nat := 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for i := 1; i < totalFiles; i++ {
		subDir := filepath.Join(srcDir, fmt.Sprintf("Sub%02d", i%8))
		if err := os.MkdirAll(subDir, 0o755); err != nil {
			t.Fatal(err)
		}
		var body string
		if i%20 == 0 {
			body = "import Pkg.Base\n#print axioms baseVal\n"
		} else {
			body = fmt.Sprintf("import Pkg.Base\ndef v%d : Nat := baseVal + %d\n", i, i)
		}
		p := filepath.Join(subDir, fmt.Sprintf("Mod%03d.lean", i))
		if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	layout := &workspace.ProjectLayout{
		ProjectRoot: projDir,
		PackageName: "pkg",
		SrcDirs:     []string{projDir},
		Libs: []workspace.LibTargetSpec{{
			Name:   "Pkg",
			SrcDir: projDir,
			Roots:  []string{"Pkg"},
		}},
	}

	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()

	// Cold scan: misses all 160 files, writes 160 file_stamps.
	var mCold stampMetrics
	rdCold, err := buildWorkspaceReverseDepsCached(ctx, st, layout, &mCold)
	if err != nil {
		t.Fatalf("cold buildWorkspaceReverseDepsCached: %v", err)
	}
	if len(rdCold.RevImporters["Pkg.Base"]) != totalFiles-1 {
		t.Fatalf("cold RevImporters[Pkg.Base] = %d, want %d", len(rdCold.RevImporters["Pkg.Base"]), totalFiles-1)
	}
	wantAxiomInspectors := (totalFiles - 1) / 20
	if len(rdCold.InspectsAxioms) != wantAxiomInspectors {
		t.Fatalf("cold InspectsAxioms = %d, want %d", len(rdCold.InspectsAxioms), wantAxiomInspectors)
	}
	if mCold.misses != totalFiles || mCold.writes != totalFiles {
		t.Fatalf("cold metrics = %+v, want misses=%d writes=%d", mCold, totalFiles, totalFiles)
	}

	// Warm scan via LoadFileStampsByPrefix: 100% cache hits, 0 misses, 0 writes.
	var mWarm stampMetrics
	rdWarm, err := buildWorkspaceReverseDepsCached(ctx, st, layout, &mWarm)
	if err != nil {
		t.Fatalf("warm buildWorkspaceReverseDepsCached: %v", err)
	}
	if mWarm.hits != totalFiles || mWarm.misses != 0 || mWarm.writes != 0 {
		t.Fatalf("warm metrics = %+v, want hits=%d misses=0 writes=0", mWarm, totalFiles)
	}
	if len(rdWarm.RevImporters["Pkg.Base"]) != totalFiles-1 || len(rdWarm.InspectsAxioms) != wantAxiomInspectors {
		t.Fatalf("warm revdeps mismatch: rev=%d ax=%d", len(rdWarm.RevImporters["Pkg.Base"]), len(rdWarm.InspectsAxioms))
	}
}
