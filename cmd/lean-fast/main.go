package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"strings"
	"syscall"
	"time"

	leanfast "github.com/orbitingflea/lean-fast"
	"github.com/orbitingflea/lean-fast/abstract"
)

const (
	version       = "0.3.0"
	maxStdinBytes = 64 << 20
)

type cliAPI struct {
	check     abstract.CheckFn
	exec      abstract.ExecFn
	fetchDeps abstract.FetchDepsFn
	status    abstract.StatusFn
	clean     abstract.CleanFn
}

func defaultAPI() cliAPI {
	return cliAPI{
		check:     leanfast.Check,
		exec:      leanfast.Exec,
		fetchDeps: leanfast.FetchDeps,
		status:    leanfast.Status,
		clean:     leanfast.Clean,
	}
}

type sharedOpts struct {
	projectDir   string
	cacheDir     string
	depCacheDir  string
	maxQueueWait time.Duration
	asJSON       bool
}

func (s *sharedOpts) register(fs *flag.FlagSet) {
	fs.StringVar(&s.projectDir, "project-dir", s.projectDir, "project directory (default \".\")")
	fs.StringVar(&s.cacheDir, "cache-dir", s.cacheDir, "cache directory override")
	fs.StringVar(&s.depCacheDir, "dep-cache-dir", s.depCacheDir, "dependency archive cache directory override")
	fs.DurationVar(&s.maxQueueWait, "max-queue-wait", s.maxQueueWait, "maximum time to wait for a lock slot (0 = wait indefinitely)")
	fs.BoolVar(&s.asJSON, "json", s.asJSON, "emit structured JSON output on stdout")
}

func (s *sharedOpts) config() abstract.Config {
	return abstract.Config{
		ProjectDir:   abstract.DirPath(s.projectDir),
		CacheDir:     abstract.DirPath(s.cacheDir),
		DepCacheDir:  abstract.DirPath(s.depCacheDir),
		MaxQueueWait: s.maxQueueWait,
	}
}

func (s *sharedOpts) validate() error {
	if s.maxQueueWait < 0 {
		return fmt.Errorf("--max-queue-wait must not be negative (got %s)", s.maxQueueWait)
	}
	return nil
}

type stringSliceFlag []string

func (f *stringSliceFlag) String() string {
	return strings.Join(*f, ",")
}

func (f *stringSliceFlag) Set(v string) error {
	if strings.TrimSpace(v) == "" || strings.ContainsRune(v, '=') || strings.IndexByte(v, 0) >= 0 {
		return fmt.Errorf("invalid environment variable name %q", v)
	}
	*f = append(*f, v)
	return nil
}

type envMapFlag struct {
	values map[string]string
}

func (f *envMapFlag) String() string {
	return ""
}

func (f *envMapFlag) Set(v string) error {
	k, val, ok := strings.Cut(v, "=")
	if !ok || k == "" || strings.IndexByte(k, 0) >= 0 || strings.IndexByte(val, 0) >= 0 {
		return fmt.Errorf("invalid --env value %q (expected KEY=VALUE)", v)
	}
	if f.values == nil {
		f.values = make(map[string]string)
	}
	f.values[k] = val
	return nil
}

func main() {
	os.Exit(runMain())
}

func runMain() int {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	return run(ctx, os.Args[1:], os.Stdin, os.Stdout, os.Stderr)
}

func run(ctx context.Context, args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	return runWithAPI(ctx, defaultAPI(), args, stdin, stdout, stderr)
}

func runWithAPI(ctx context.Context, api cliAPI, args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	if ctx == nil {
		ctx = context.Background()
	}
	if len(args) == 0 {
		writeRootUsage(stderr)
		return 2
	}

	shared := sharedOpts{projectDir: "."}
	var showVersion bool
	rootFS := flag.NewFlagSet("lean-fast", flag.ContinueOnError)
	rootFS.SetOutput(io.Discard)
	shared.register(rootFS)
	rootFS.BoolVar(&showVersion, "version", false, "show version")
	rootFS.BoolVar(&showVersion, "v", false, "show version")

	if err := rootFS.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeRootUsage(stdout)
			return 0
		}
		asJSON := hasJSONFlag(rootFS, shared.asJSON, args, true)
		return emitUsageError(asJSON, stdout, stderr, err.Error())
	}

	rest := rootFS.Args()
	if showVersion {
		if len(rest) > 0 {
			return emitUsageError(shared.asJSON, stdout, stderr, "--version cannot be combined with a subcommand")
		}
		_, _ = fmt.Fprintf(stdout, "lean-fast %s\n", version)
		return 0
	}
	if len(rest) == 0 {
		if shared.asJSON {
			return emitUsageError(true, stdout, stderr, "missing command (run 'lean-fast --help' for usage)")
		}
		writeRootUsage(stderr)
		return 2
	}

	sub := rest[0]
	subArgs := rest[1:]

	switch sub {
	case "help":
		if len(subArgs) == 0 {
			writeRootUsage(stdout)
			return 0
		}
		if len(subArgs) == 1 && isHelpFlag(subArgs[0]) {
			writeSubUsage(stdout, "help")
			return 0
		}
		if len(subArgs) > 1 {
			return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("unexpected help argument %q", subArgs[1]))
		}
		if !writeSubUsage(stdout, subArgs[0]) {
			return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("unknown command %q", subArgs[0]))
		}
		return 0
	case "version":
		if len(subArgs) == 1 && isHelpFlag(subArgs[0]) {
			writeSubUsage(stdout, "version")
			return 0
		}
		if len(subArgs) > 0 {
			return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("unexpected argument %q for version", subArgs[0]))
		}
		_, _ = fmt.Fprintf(stdout, "lean-fast %s\n", version)
		return 0
	case "check":
		return cmdCheck(ctx, api.check, shared, subArgs, stdin, stdout, stderr)
	case "exec":
		return cmdExec(ctx, api.exec, shared, subArgs, stdout, stderr)
	case "fetch-deps":
		return cmdFetchDeps(ctx, api.fetchDeps, shared, subArgs, stdout, stderr)
	case "status":
		return cmdStatus(ctx, api.status, shared, subArgs, stdout, stderr)
	case "clean":
		return cmdClean(ctx, api.clean, shared, subArgs, stdout, stderr)
	default:
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("unknown command %q (run 'lean-fast --help' for usage)", sub))
	}
}

func cmdCheck(ctx context.Context, fn abstract.CheckFn, shared sharedOpts, args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	var (
		checkAll       bool
		stdinFile      string
		sharedDeps     string
		exportOleanDir string
		failOnWarning  bool
		denySorry      bool
		bypassCache    bool
		skipRevdeps    bool
		moduleTimeout  time.Duration
		maxRamMiB      int64
		forwardEnv     stringSliceFlag
	)

	fs := flag.NewFlagSet("check", flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	shared.register(fs)
	fs.BoolVar(&checkAll, "all", false, "check every local Lean module in the project")
	fs.StringVar(&stdinFile, "stdin-file", "", "check unsaved buffer read from stdin as `file`")
	fs.StringVar(&sharedDeps, "shared-deps", "", "read-only checkout directory providing prebuilt dependencies")
	fs.StringVar(&exportOleanDir, "export-olean-dir", "", "export clean, unstubbed .olean artifacts to `dir` on pass")
	fs.BoolVar(&failOnWarning, "fail-on-warning", false, "treat warnings as verification failures")
	fs.BoolVar(&denySorry, "deny-sorry", false, "fail verification if any declaration uses sorry")
	fs.BoolVar(&bypassCache, "no-cache", false, "bypass module and theorem-proof caches")
	fs.BoolVar(&skipRevdeps, "skip-revdeps", false, "skip automatic reverse-dependency checks")
	fs.DurationVar(&moduleTimeout, "module-timeout", 0, "per-module check timeout (0 = disabled)")
	fs.Int64Var(&maxRamMiB, "max-ram-mb", 0, "per-file RAM cap in MiB (0 = default)")
	fs.Var(&forwardEnv, "forward-env", "forward environment variable `KEY` to workers (repeatable)")

	flagArgs, posArgs := splitInterleavedFlags(fs, args)
	if err := fs.Parse(flagArgs); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeSubUsage(stdout, "check")
			return 0
		}
		asJSON := hasJSONFlag(fs, shared.asJSON, flagArgs, false)
		return emitUsageError(asJSON, stdout, stderr, err.Error())
	}
	if err := shared.validate(); err != nil {
		return emitUsageError(shared.asJSON, stdout, stderr, err.Error())
	}
	if moduleTimeout < 0 {
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("--module-timeout must not be negative (got %s)", moduleTimeout))
	}
	if maxRamMiB < 0 {
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("--max-ram-mb must not be negative (got %d)", maxRamMiB))
	}

	visited := visitedFlags(fs)
	if visited["export-olean-dir"] && strings.TrimSpace(exportOleanDir) == "" {
		return emitUsageError(shared.asJSON, stdout, stderr, "--export-olean-dir requires a non-empty directory path")
	}
	req := abstract.CheckRequest{
		CheckAll:         checkAll,
		SharedDepsDir:    abstract.DirPath(sharedDeps),
		ExportOleanDir:   abstract.DirPath(exportOleanDir),
		FailOnWarning:    failOnWarning,
		DenySorry:        denySorry,
		BypassCache:      bypassCache,
		SkipReverseDeps:  skipRevdeps,
		ModuleTimeout:    moduleTimeout,
		MaxRamPerFileMiB: abstract.MiB(maxRamMiB),
		ForwardEnvKeys:   []string(forwardEnv),
	}
	if len(posArgs) > 0 {
		req.Targets = make([]abstract.FilePath, len(posArgs))
		for i, p := range posArgs {
			req.Targets[i] = abstract.FilePath(p)
		}
	}
	if visited["stdin-file"] {
		if strings.TrimSpace(stdinFile) == "" {
			return emitUsageError(shared.asJSON, stdout, stderr, "--stdin-file requires a non-empty .lean path")
		}
		req.StdinFile = abstract.FilePath(stdinFile)
		if stdin != nil {
			buf, err := io.ReadAll(io.LimitReader(stdin, maxStdinBytes+1))
			if err != nil {
				return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("read stdin: %v", err))
			}
			if len(buf) > maxStdinBytes {
				return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("stdin content exceeds maximum size of %d MiB", maxStdinBytes/(1024*1024)))
			}
			req.StdinContent = buf
		}
	}

	res := fn(ctx, shared.config(), req)
	if shared.asJSON {
		writeCheckJSON(stdout, res)
	} else {
		writeCheckHuman(stdout, stderr, res)
	}
	if res.Failure != nil {
		return exitCodeForFailure(res.Failure)
	}
	if res.Passed {
		return 0
	}
	return 1
}

func cmdExec(ctx context.Context, fn abstract.ExecFn, shared sharedOpts, args []string, stdout, stderr io.Writer) int {
	var (
		workDir   string
		extraEnv  envMapFlag
		timeout   time.Duration
		maxRamMiB int64
		capture   bool
	)

	fs := flag.NewFlagSet("exec", flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	shared.register(fs)
	fs.StringVar(&workDir, "workdir", "", "working directory for the command")
	fs.Var(&extraEnv, "env", "extra environment variable `KEY=VALUE` (repeatable)")
	fs.DurationVar(&timeout, "timeout", 0, "command execution timeout excluding queue wait (0 = disabled)")
	fs.Int64Var(&maxRamMiB, "max-ram-mb", 0, "hard RAM cap in MiB (0 = host default)")
	fs.BoolVar(&capture, "capture", false, "capture stdout and stderr instead of streaming")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeSubUsage(stdout, "exec")
			return 0
		}
		asJSON := hasJSONFlag(fs, shared.asJSON, args, true)
		return emitUsageError(asJSON, stdout, stderr, err.Error())
	}
	if err := shared.validate(); err != nil {
		return emitUsageError(shared.asJSON, stdout, stderr, err.Error())
	}
	if timeout < 0 {
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("--timeout must not be negative (got %s)", timeout))
	}
	if maxRamMiB < 0 {
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("--max-ram-mb must not be negative (got %d)", maxRamMiB))
	}

	cmdArgs := fs.Args()
	if len(cmdArgs) == 0 {
		return emitUsageError(shared.asJSON, stdout, stderr, "exec requires a command to run (e.g. lean-fast exec -- <command> [args...])")
	}

	req := abstract.ExecRequest{
		Command:       cmdArgs[0],
		Args:          cmdArgs[1:],
		WorkDir:       abstract.DirPath(workDir),
		ExtraEnv:      extraEnv.values,
		Timeout:       timeout,
		MaxRamMiB:     abstract.MiB(maxRamMiB),
		CaptureOutput: capture || shared.asJSON,
	}

	res := fn(ctx, shared.config(), req)
	if shared.asJSON {
		writeExecJSON(stdout, res)
	} else {
		writeExecHuman(stdout, stderr, req.CaptureOutput, res)
	}
	if res.Failure != nil {
		return exitCodeForFailure(res.Failure)
	}
	return normalizeChildExitCode(res.ExitCode)
}

func cmdFetchDeps(ctx context.Context, fn abstract.FetchDepsFn, shared sharedOpts, args []string, stdout, stderr io.Writer) int {
	var (
		dropNonProof bool
		dryRun       bool
	)

	fs := flag.NewFlagSet("fetch-deps", flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	shared.register(fs)
	fs.BoolVar(&dropNonProof, "drop-non-proof-files", false, "prune non-proof build intermediates under managed deps")
	fs.BoolVar(&dryRun, "dry-run", false, "discover dependency roots without running lake or deleting files")

	flagArgs, posArgs := splitInterleavedFlags(fs, args)
	if err := fs.Parse(flagArgs); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeSubUsage(stdout, "fetch-deps")
			return 0
		}
		asJSON := hasJSONFlag(fs, shared.asJSON, flagArgs, false)
		return emitUsageError(asJSON, stdout, stderr, err.Error())
	}
	if err := shared.validate(); err != nil {
		return emitUsageError(shared.asJSON, stdout, stderr, err.Error())
	}

	req := abstract.FetchDepsRequest{
		DropNonProofFiles: dropNonProof,
		DryRun:            dryRun,
	}
	if len(posArgs) > 0 {
		req.Targets = make([]abstract.FilePath, len(posArgs))
		for i, p := range posArgs {
			req.Targets[i] = abstract.FilePath(p)
		}
	}

	res := fn(ctx, shared.config(), req)
	if shared.asJSON {
		writeFetchDepsJSON(stdout, res)
	} else {
		writeFetchDepsHuman(stdout, stderr, req.DryRun, res)
	}
	return exitCodeForFailure(res.Failure)
}

func cmdStatus(ctx context.Context, fn abstract.StatusFn, shared sharedOpts, args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("status", flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	shared.register(fs)

	flagArgs, posArgs := splitInterleavedFlags(fs, args)
	if err := fs.Parse(flagArgs); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeSubUsage(stdout, "status")
			return 0
		}
		asJSON := hasJSONFlag(fs, shared.asJSON, flagArgs, false)
		return emitUsageError(asJSON, stdout, stderr, err.Error())
	}
	if len(posArgs) > 0 {
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("unexpected argument %q", posArgs[0]))
	}
	if err := shared.validate(); err != nil {
		return emitUsageError(shared.asJSON, stdout, stderr, err.Error())
	}

	res := fn(ctx, shared.config())
	if shared.asJSON {
		writeStatusJSON(stdout, res)
	} else {
		writeStatusHuman(stdout, stderr, res)
	}
	return exitCodeForFailure(res.Failure)
}

func cmdClean(ctx context.Context, fn abstract.CleanFn, shared sharedOpts, args []string, stdout, stderr io.Writer) int {
	var (
		removeProofs        bool
		removeModules       bool
		removeDeadWorktrees bool
		compact             bool
		cleanAll            bool
		trimDepMiB          int64
		dryRun              bool
	)

	fs := flag.NewFlagSet("clean", flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	shared.register(fs)
	fs.BoolVar(&removeProofs, "proofs", false, "remove cached theorem proofs")
	fs.BoolVar(&removeModules, "modules", false, "remove cached compiled modules")
	fs.BoolVar(&removeDeadWorktrees, "dead-worktrees", false, "remove stale cache entries for deleted worktrees")
	fs.BoolVar(&compact, "compact", false, "compact cache SQLite storage via VACUUM")
	fs.BoolVar(&cleanAll, "all", false, "enable --proofs, --modules, --dead-worktrees, and --compact")
	fs.Int64Var(&trimDepMiB, "trim-dep-cache-mb", 0, "trim dependency archive cache to at most `MiB` (oldest mtime first)")
	fs.BoolVar(&dryRun, "dry-run", false, "preview files removed and reclaimed MiB without deleting")

	flagArgs, posArgs := splitInterleavedFlags(fs, args)
	if err := fs.Parse(flagArgs); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeSubUsage(stdout, "clean")
			return 0
		}
		asJSON := hasJSONFlag(fs, shared.asJSON, flagArgs, false)
		return emitUsageError(asJSON, stdout, stderr, err.Error())
	}
	if len(posArgs) > 0 {
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("unexpected argument %q", posArgs[0]))
	}
	if err := shared.validate(); err != nil {
		return emitUsageError(shared.asJSON, stdout, stderr, err.Error())
	}

	visited := visitedFlags(fs)
	hasTrim := visited["trim-dep-cache-mb"]
	if hasTrim && trimDepMiB < 1 {
		return emitUsageError(shared.asJSON, stdout, stderr, fmt.Sprintf("--trim-dep-cache-mb must be a positive integer >= 1 (got %d)", trimDepMiB))
	}

	if cleanAll {
		removeProofs = true
		removeModules = true
		removeDeadWorktrees = true
		compact = true
	}

	req := abstract.CleanRequest{
		RemoveProofs:        removeProofs,
		RemoveModules:       removeModules,
		RemoveDeadWorktrees: removeDeadWorktrees,
		CompactStorage:      compact,
		TrimDepCacheToMiB:   abstract.MiB(trimDepMiB),
		DryRun:              dryRun,
	}
	if !req.RemoveProofs && !req.RemoveModules && !req.RemoveDeadWorktrees && !req.CompactStorage && req.TrimDepCacheToMiB == 0 {
		return emitUsageError(shared.asJSON, stdout, stderr,
			"clean requires at least one action flag: --proofs, --modules, --dead-worktrees, --compact, --all, or --trim-dep-cache-mb")
	}

	res := fn(ctx, shared.config(), req)
	if shared.asJSON {
		writeCleanJSON(stdout, res)
	} else {
		writeCleanHuman(stdout, stderr, req.DryRun, res)
	}
	return exitCodeForFailure(res.Failure)
}

type boolFlagValue interface {
	IsBoolFlag() bool
}

func isBoolFlag(f *flag.Flag) bool {
	if f == nil {
		return false
	}
	bf, ok := f.Value.(boolFlagValue)
	return ok && bf.IsBoolFlag()
}

func splitInterleavedFlags(fs *flag.FlagSet, args []string) (flagArgs, posArgs []string) {
	for i := 0; i < len(args); i++ {
		a := args[i]
		if a == "--" {
			posArgs = append(posArgs, args[i+1:]...)
			break
		}
		if !strings.HasPrefix(a, "-") || a == "-" {
			posArgs = append(posArgs, a)
			continue
		}
		name := a[1:]
		if strings.HasPrefix(name, "-") {
			name = name[1:]
		}
		if strings.IndexByte(name, '=') >= 0 {
			flagArgs = append(flagArgs, a)
			continue
		}
		flagArgs = append(flagArgs, a)
		if f := fs.Lookup(name); f != nil && !isBoolFlag(f) && i+1 < len(args) {
			i++
			flagArgs = append(flagArgs, args[i])
		}
	}
	return flagArgs, posArgs
}

func hasJSONFlag(fs *flag.FlagSet, initial bool, args []string, stopAtPositional bool) bool {
	res := initial
	for i := 0; i < len(args); i++ {
		a := args[i]
		if a == "--" {
			break
		}
		if !strings.HasPrefix(a, "-") || a == "-" {
			if stopAtPositional {
				break
			}
			continue
		}
		switch a {
		case "--json", "-json", "--json=true", "-json=true", "--json=1", "-json=1":
			res = true
			continue
		case "--json=false", "-json=false", "--json=0", "-json=0":
			res = false
			continue
		}
		name := a[1:]
		if strings.HasPrefix(name, "-") {
			name = name[1:]
		}
		if strings.IndexByte(name, '=') >= 0 {
			continue
		}
		if f := fs.Lookup(name); f != nil && !isBoolFlag(f) && i+1 < len(args) {
			i++
		}
	}
	return res
}

func isHelpFlag(arg string) bool {
	return arg == "-h" || arg == "-help" || arg == "--help"
}

func visitedFlags(fs *flag.FlagSet) map[string]bool {
	m := make(map[string]bool)
	fs.Visit(func(f *flag.Flag) {
		m[f.Name] = true
	})
	return m
}

func writeRootUsage(w io.Writer) {
	_, _ = fmt.Fprint(w, `lean-fast `+version+`

Usage:
  lean-fast [global flags] <command> [flags] [args...]

Commands:
  check       Kernel-check and lint Lean 4 files using one-shot workers
  exec        Run a command under a host RAM cap and exclusive lock
  fetch-deps  Fetch only the remote dependency slice imported by targets
  status      Report live ticket reservations, host limits, and cache disk usage
  clean       Reclaim cache and dependency archive disk space
  help        Show help for lean-fast or a subcommand
  version     Print version

Shared flags (accepted before or after a command):
  --project-dir <dir>        Project directory (default ".")
  --cache-dir <dir>          Cache directory override
  --dep-cache-dir <dir>      Dependency archive cache directory override
  --max-queue-wait <dur>     Maximum wait for a lock slot (default 0, wait indefinitely)
  --json                     Emit structured JSON output on stdout

General flags:
  -h, --help                 Show this help message
  -v, --version              Show version

Exit codes:
  0      Success (for exec, wrapped command exited 0)
  1      Verification failure on check (passed=false, no operational error)
  2      Invalid CLI usage or operational error
  130    Canceled (SIGINT/SIGTERM)
  0-255  For exec, the wrapped command's own exit code on normal completion
`)
}

func writeSubUsage(w io.Writer, sub string) bool {
	switch sub {
	case "check":
		_, _ = fmt.Fprint(w, `Usage: lean-fast check [flags] [targets...]

Kernel-check and lint Lean 4 files using one-shot workers.

Flags:
  --all                    Check every local Lean module in the project
  --stdin-file <path>      Check unsaved buffer from stdin as <path>
  --shared-deps <dir>      Read-only checkout providing prebuilt dependencies
  --export-olean-dir <dir> Export clean, unstubbed .olean artifacts to <dir> on pass
  --fail-on-warning        Treat compiler and linter warnings as failures
  --deny-sorry             Fail verification if any declaration uses sorry
  --no-cache               Bypass module and theorem-proof caches
  --skip-revdeps           Skip automatic reverse-dependency ripple checks
  --module-timeout <dur>   Per-module check timeout (0 = disabled)
  --max-ram-mb <MiB>       Per-file RAM claim/cap in MiB (0 = default)
  --forward-env <KEY>      Forward environment variable to workers (repeatable)

Shared flags:
  --project-dir <dir>      Project directory (default ".")
  --cache-dir <dir>        Cache directory override
  --dep-cache-dir <dir>    Accepted for consistency (unused by check)
  --max-queue-wait <dur>   Maximum wait for a lock slot (0 = wait indefinitely)
  --json                   Emit structured JSON output on stdout
`)
		return true
	case "exec":
		_, _ = fmt.Fprint(w, `Usage: lean-fast exec [flags] [--] <command> [args...]

Wait for active checks to drain under an exclusive lock and run one command tree
capped to --max-ram-mb (or host max_total_ram_mib from host.json). Returns the
command's own exit code (0-255) on normal completion, 2 on usage or operational
errors, and 130 on cancellation.

Flags:
  --workdir <dir>          Working directory for the command
  --env <KEY=VALUE>        Extra environment variable for the command (repeatable)
  --timeout <dur>          Execution timeout excluding queue wait (0 = disabled)
  --max-ram-mb <MiB>       Hard RAM cap in MiB (0 = host default)
  --capture                Buffer stdout and stderr instead of streaming (implied by --json)

Shared flags:
  --project-dir <dir>      Project directory (default ".")
  --cache-dir <dir>        Cache directory override
  --dep-cache-dir <dir>    Accepted for consistency (unused by exec)
  --max-queue-wait <dur>   Maximum wait for an exclusive lock slot
  --json                   Emit structured JSON output on stdout
`)
		return true
	case "fetch-deps":
		_, _ = fmt.Fprint(w, `Usage: lean-fast fetch-deps [flags] [targets...]

Materialize dependencies via lake and fetch only the remote cache slice
imported by targets.

Flags:
  --drop-non-proof-files   Prune non-proof build intermediates in managed deps
  --dry-run                Discover dependency roots without invoking lake or deleting files

Shared flags:
  --project-dir <dir>      Project directory (default ".")
  --cache-dir <dir>        Accepted for consistency (unused by fetch-deps)
  --dep-cache-dir <dir>    Dependency archive cache directory override
  --max-queue-wait <dur>   Accepted for consistency (fetch-deps takes no lock)
  --json                   Emit structured JSON output on stdout
`)
		return true
	case "status":
		_, _ = fmt.Fprint(w, `Usage: lean-fast status [flags]

Report live ticket reservations, host limits, and cache disk usage read-only.

Shared flags:
  --project-dir <dir>      Accepted for consistency (unused by status)
  --cache-dir <dir>        Cache directory override
  --dep-cache-dir <dir>    Dependency archive cache directory override
  --max-queue-wait <dur>   Accepted for consistency (status takes no lock and does not wait)
  --json                   Emit structured JSON output on stdout
`)
		return true
	case "clean":
		_, _ = fmt.Fprint(w, `Usage: lean-fast clean [flags]

Reclaim requested cache and dependency archive disk space under an exclusive lock.
At least one action flag is required.

Flags:
  --proofs                   Remove cached theorem proofs
  --modules                  Remove cached compiled module bundles
  --dead-worktrees           Remove cache entries for deleted git worktrees
  --compact                  Compact cache SQLite storage via VACUUM
  --all                      Enable --proofs, --modules, --dead-worktrees, and --compact
  --trim-dep-cache-mb <MiB>  Trim dependency archive cache to <= MiB (oldest mtime first)
  --dry-run                  Preview files removed and reclaimed MiB without modifying disk

Shared flags:
  --project-dir <dir>        Accepted for consistency (unused by clean)
  --cache-dir <dir>          Cache directory override
  --dep-cache-dir <dir>      Dependency archive cache directory override
  --max-queue-wait <dur>     Maximum wait for an exclusive lock slot
  --json                     Emit structured JSON output on stdout
`)
		return true
	case "help":
		_, _ = fmt.Fprint(w, `Usage: lean-fast help [command]

Show usage text for lean-fast or a specific command.
`)
		return true
	case "version":
		_, _ = fmt.Fprint(w, `Usage: lean-fast version

Print the lean-fast version string.
`)
		return true
	default:
		return false
	}
}
