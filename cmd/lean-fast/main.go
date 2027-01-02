package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"strconv"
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
	fs.StringVar(&s.projectDir, "project-dir", s.projectDir, "")
	fs.StringVar(&s.cacheDir, "cache-dir", s.cacheDir, "")
	fs.StringVar(&s.depCacheDir, "dep-cache-dir", s.depCacheDir, "")
	fs.DurationVar(&s.maxQueueWait, "max-queue-wait", s.maxQueueWait, "")
	fs.BoolVar(&s.asJSON, "json", s.asJSON, "")
}

func (s *sharedOpts) config() abstract.Config {
	return abstract.Config{
		ProjectDir:   abstract.DirPath(s.projectDir),
		CacheDir:     abstract.DirPath(s.cacheDir),
		DepCacheDir:  abstract.DirPath(s.depCacheDir),
		MaxQueueWait: s.maxQueueWait,
	}
}

type stringSliceFlag []string

func (f *stringSliceFlag) String() string { return strings.Join(*f, ",") }

func (f *stringSliceFlag) Set(v string) error {
	if strings.TrimSpace(v) == "" || strings.ContainsRune(v, '=') || strings.IndexByte(v, 0) >= 0 {
		return fmt.Errorf("invalid environment variable name %q", v)
	}
	*f = append(*f, v)
	return nil
}

type envMapFlag struct{ values map[string]string }

func (f *envMapFlag) String() string { return "" }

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

type cliRunner struct {
	ctx            context.Context
	api            cliAPI
	shared         sharedOpts
	stdin          io.Reader
	stdout, stderr io.Writer
}

func (c *cliRunner) usageErr(format string, args ...any) int {
	return emitUsageError(c.shared.asJSON, c.stdout, c.stderr, fmt.Sprintf(format, args...))
}

func (c *cliRunner) newFlagSet(name string) *flag.FlagSet {
	fs := flag.NewFlagSet(name, flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	c.shared.register(fs)
	return fs
}

func (c *cliRunner) parseSubFlags(fs *flag.FlagSet, args []string, allowInterleaved, allowPositional bool) ([]string, int, bool) {
	flagArgs, posArgs, asJSON := scanFlags(fs, args, c.shared.asJSON, !allowInterleaved)
	if err := fs.Parse(flagArgs); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeSubUsage(c.stdout, fs.Name())
			return nil, 0, false
		}
		return nil, emitUsageError(asJSON, c.stdout, c.stderr, err.Error()), false
	}
	if !allowPositional && len(posArgs) > 0 {
		return nil, c.usageErr("unexpected argument %q", posArgs[0]), false
	}
	if c.shared.maxQueueWait < 0 {
		return nil, c.usageErr("--max-queue-wait must not be negative (got %s)", c.shared.maxQueueWait), false
	}
	return posArgs, 0, true
}

func main() { os.Exit(runMain()) }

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

	c := &cliRunner{
		ctx:    ctx,
		api:    api,
		shared: sharedOpts{projectDir: "."},
		stdin:  stdin,
		stdout: stdout,
		stderr: stderr,
	}
	var showVersion bool
	rootFS := c.newFlagSet("lean-fast")
	rootFS.BoolVar(&showVersion, "version", false, "")
	rootFS.BoolVar(&showVersion, "v", false, "")

	flagArgs, rest, asJSON := scanFlags(rootFS, args, c.shared.asJSON, true)
	if err := rootFS.Parse(flagArgs); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			writeRootUsage(stdout)
			return 0
		}
		return emitUsageError(asJSON, stdout, stderr, err.Error())
	}

	if showVersion {
		if len(rest) > 0 {
			return c.usageErr("--version cannot be combined with a subcommand")
		}
		_, _ = fmt.Fprintf(stdout, "lean-fast %s\n", version)
		return 0
	}
	if len(rest) == 0 {
		if c.shared.asJSON {
			return c.usageErr("missing command (run 'lean-fast --help' for usage)")
		}
		writeRootUsage(stderr)
		return 2
	}

	sub, subArgs := rest[0], rest[1:]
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
			return c.usageErr("unexpected help argument %q", subArgs[1])
		}
		if !writeSubUsage(stdout, subArgs[0]) {
			return c.usageErr("unknown command %q", subArgs[0])
		}
		return 0
	case "version":
		if len(subArgs) == 1 && isHelpFlag(subArgs[0]) {
			writeSubUsage(stdout, "version")
			return 0
		}
		if len(subArgs) > 0 {
			return c.usageErr("unexpected argument %q for version", subArgs[0])
		}
		_, _ = fmt.Fprintf(stdout, "lean-fast %s\n", version)
		return 0
	case "check":
		return c.cmdCheck(subArgs)
	case "exec":
		return c.cmdExec(subArgs)
	case "fetch-deps":
		return c.cmdFetchDeps(subArgs)
	case "status":
		return c.cmdStatus(subArgs)
	case "clean":
		return c.cmdClean(subArgs)
	default:
		return c.usageErr("unknown command %q (run 'lean-fast --help' for usage)", sub)
	}
}

func (c *cliRunner) cmdCheck(args []string) int {
	var (
		req            abstract.CheckRequest
		stdinFile      string
		sharedDeps     string
		exportOleanDir string
		maxRamMiB      int64
		forwardEnv     stringSliceFlag
	)

	fs := c.newFlagSet("check")
	fs.BoolVar(&req.CheckAll, "all", false, "")
	fs.StringVar(&stdinFile, "stdin-file", "", "")
	fs.StringVar(&sharedDeps, "shared-deps", "", "")
	fs.StringVar(&exportOleanDir, "export-olean-dir", "", "")
	fs.BoolVar(&req.FailOnWarning, "fail-on-warning", false, "")
	fs.BoolVar(&req.DenySorry, "deny-sorry", false, "")
	fs.BoolVar(&req.BypassCache, "no-cache", false, "")
	fs.BoolVar(&req.SkipReverseDeps, "skip-revdeps", false, "")
	fs.DurationVar(&req.ModuleTimeout, "module-timeout", 0, "")
	fs.Int64Var(&maxRamMiB, "max-ram-mb", 0, "")
	fs.Var(&forwardEnv, "forward-env", "")

	posArgs, code, ok := c.parseSubFlags(fs, args, true, true)
	if !ok {
		return code
	}
	if req.ModuleTimeout < 0 {
		return c.usageErr("--module-timeout must not be negative (got %s)", req.ModuleTimeout)
	}
	if maxRamMiB < 0 {
		return c.usageErr("--max-ram-mb must not be negative (got %d)", maxRamMiB)
	}
	if flagVisited(fs, "export-olean-dir") && strings.TrimSpace(exportOleanDir) == "" {
		return c.usageErr("--export-olean-dir requires a non-empty directory path")
	}

	req.Targets = toFilePaths(posArgs)
	req.SharedDepsDir = abstract.DirPath(sharedDeps)
	req.ExportOleanDir = abstract.DirPath(exportOleanDir)
	req.MaxRamPerFileMiB = abstract.MiB(maxRamMiB)
	req.ForwardEnvKeys = []string(forwardEnv)
	if flagVisited(fs, "stdin-file") {
		if strings.TrimSpace(stdinFile) == "" {
			return c.usageErr("--stdin-file requires a non-empty .lean path")
		}
		req.StdinFile = abstract.FilePath(stdinFile)
		if c.stdin != nil {
			buf, err := io.ReadAll(io.LimitReader(c.stdin, maxStdinBytes+1))
			if err != nil {
				return c.usageErr("read stdin: %v", err)
			}
			if len(buf) > maxStdinBytes {
				return c.usageErr("stdin content exceeds maximum size of %d MiB", maxStdinBytes/(1024*1024))
			}
			req.StdinContent = buf
		}
	}

	res := c.api.check(c.ctx, c.shared.config(), req)
	if c.shared.asJSON {
		writeCheckJSON(c.stdout, res)
	} else {
		writeCheckHuman(c.stdout, c.stderr, res)
	}
	if res.Failure != nil {
		return exitCodeForFailure(res.Failure)
	}
	if res.Passed {
		return 0
	}
	return 1
}

func (c *cliRunner) cmdExec(args []string) int {
	var (
		req       abstract.ExecRequest
		workDir   string
		extraEnv  envMapFlag
		maxRamMiB int64
	)

	fs := c.newFlagSet("exec")
	fs.StringVar(&workDir, "workdir", "", "")
	fs.Var(&extraEnv, "env", "")
	fs.DurationVar(&req.Timeout, "timeout", 0, "")
	fs.Int64Var(&maxRamMiB, "max-ram-mb", 0, "")
	fs.BoolVar(&req.Exclusive, "exclusive", false, "")
	fs.BoolVar(&req.CaptureOutput, "capture", false, "")

	cmdArgs, code, ok := c.parseSubFlags(fs, args, false, true)
	if !ok {
		return code
	}
	if req.Timeout < 0 {
		return c.usageErr("--timeout must not be negative (got %s)", req.Timeout)
	}
	if maxRamMiB < 0 {
		return c.usageErr("--max-ram-mb must not be negative (got %d)", maxRamMiB)
	}
	if len(cmdArgs) == 0 {
		return c.usageErr("exec requires a command to run (e.g. lean-fast exec -- <command> [args...])")
	}

	req.Command = cmdArgs[0]
	req.Args = cmdArgs[1:]
	req.WorkDir = abstract.DirPath(workDir)
	req.ExtraEnv = extraEnv.values
	req.MaxRamMiB = abstract.MiB(maxRamMiB)
	req.CaptureOutput = req.CaptureOutput || c.shared.asJSON

	res := c.api.exec(c.ctx, c.shared.config(), req)
	if c.shared.asJSON {
		writeExecJSON(c.stdout, res)
	} else {
		writeExecHuman(c.stdout, c.stderr, req.CaptureOutput, res)
	}
	if res.Failure != nil {
		return exitCodeForFailure(res.Failure)
	}
	return normalizeChildExitCode(res.ExitCode)
}

func (c *cliRunner) cmdFetchDeps(args []string) int {
	var req abstract.FetchDepsRequest
	fs := c.newFlagSet("fetch-deps")
	fs.BoolVar(&req.DropNonProofFiles, "drop-non-proof-files", false, "")
	fs.BoolVar(&req.DryRun, "dry-run", false, "")

	posArgs, code, ok := c.parseSubFlags(fs, args, true, true)
	if !ok {
		return code
	}
	req.Targets = toFilePaths(posArgs)

	res := c.api.fetchDeps(c.ctx, c.shared.config(), req)
	if c.shared.asJSON {
		writeFetchDepsJSON(c.stdout, res)
	} else {
		writeFetchDepsHuman(c.stdout, c.stderr, req.DryRun, res)
	}
	return exitCodeForFailure(res.Failure)
}

func (c *cliRunner) cmdStatus(args []string) int {
	fs := c.newFlagSet("status")
	if _, code, ok := c.parseSubFlags(fs, args, true, false); !ok {
		return code
	}

	res := c.api.status(c.ctx, c.shared.config())
	if c.shared.asJSON {
		writeStatusJSON(c.stdout, res)
	} else {
		writeStatusHuman(c.stdout, c.stderr, res)
	}
	return exitCodeForFailure(res.Failure)
}

func (c *cliRunner) cmdClean(args []string) int {
	var (
		req        abstract.CleanRequest
		cleanAll   bool
		trimDepMiB int64
	)

	fs := c.newFlagSet("clean")
	fs.BoolVar(&req.RemoveProofs, "proofs", false, "")
	fs.BoolVar(&req.RemoveModules, "modules", false, "")
	fs.BoolVar(&req.RemoveDeadWorktrees, "dead-worktrees", false, "")
	fs.BoolVar(&req.CompactStorage, "compact", false, "")
	fs.BoolVar(&cleanAll, "all", false, "")
	fs.Int64Var(&trimDepMiB, "trim-dep-cache-mb", 0, "")
	fs.BoolVar(&req.DryRun, "dry-run", false, "")

	if _, code, ok := c.parseSubFlags(fs, args, true, false); !ok {
		return code
	}
	if flagVisited(fs, "trim-dep-cache-mb") && trimDepMiB < 1 {
		return c.usageErr("--trim-dep-cache-mb must be a positive integer >= 1 (got %d)", trimDepMiB)
	}
	if cleanAll {
		req.RemoveProofs, req.RemoveModules, req.RemoveDeadWorktrees, req.CompactStorage = true, true, true, true
	}
	req.TrimDepCacheToMiB = abstract.MiB(trimDepMiB)
	if !req.RemoveProofs && !req.RemoveModules && !req.RemoveDeadWorktrees && !req.CompactStorage && req.TrimDepCacheToMiB == 0 {
		return c.usageErr("clean requires at least one action flag: --proofs, --modules, --dead-worktrees, --compact, --all, or --trim-dep-cache-mb")
	}

	res := c.api.clean(c.ctx, c.shared.config(), req)
	if c.shared.asJSON {
		writeCleanJSON(c.stdout, res)
	} else {
		writeCleanHuman(c.stdout, c.stderr, req.DryRun, res)
	}
	return exitCodeForFailure(res.Failure)
}

func toFilePaths(args []string) []abstract.FilePath {
	if len(args) == 0 {
		return nil
	}
	out := make([]abstract.FilePath, len(args))
	for i, p := range args {
		out[i] = abstract.FilePath(p)
	}
	return out
}

func isBoolFlag(f *flag.Flag) bool {
	if f == nil {
		return false
	}
	bf, ok := f.Value.(interface{ IsBoolFlag() bool })
	return ok && bf.IsBoolFlag()
}

// scanFlags separates flag tokens from positional arguments (stopping at the
// first positional when stopAtPositional is true) while tracking whether --json
// is enabled for structured parse-error output.
func scanFlags(fs *flag.FlagSet, args []string, initialJSON, stopAtPositional bool) (flagArgs, posArgs []string, asJSON bool) {
	asJSON = initialJSON
	for i := 0; i < len(args); i++ {
		a := args[i]
		if a == "--" {
			posArgs = append(posArgs, args[i+1:]...)
			break
		}
		if !strings.HasPrefix(a, "-") || a == "-" {
			if stopAtPositional {
				posArgs = append(posArgs, args[i:]...)
				break
			}
			posArgs = append(posArgs, a)
			continue
		}
		flagArgs = append(flagArgs, a)
		name := strings.TrimPrefix(a[1:], "-")
		if k, v, hasEq := strings.Cut(name, "="); hasEq {
			if k == "json" {
				if b, err := strconv.ParseBool(v); err == nil {
					asJSON = b
				}
			}
			continue
		}
		if name == "json" {
			asJSON = true
			continue
		}
		if f := fs.Lookup(name); f != nil && !isBoolFlag(f) && i+1 < len(args) {
			i++
			flagArgs = append(flagArgs, args[i])
		}
	}
	return flagArgs, posArgs, asJSON
}

func isHelpFlag(arg string) bool {
	return arg == "-h" || arg == "-help" || arg == "--help"
}

func flagVisited(fs *flag.FlagSet, name string) bool {
	found := false
	fs.Visit(func(f *flag.Flag) {
		if f.Name == name {
			found = true
		}
	})
	return found
}

type sharedNotes struct {
	unusedProject  bool
	unusedCache    bool
	unusedDepCache bool
	queueWait      string
}

func writeSharedFlags(w io.Writer, heading, sub string, n sharedNotes) {
	unused := func(flag bool, def string) string {
		if flag {
			return fmt.Sprintf("Accepted for consistency (unused by %s)", sub)
		}
		return def
	}
	qw := n.queueWait
	if qw == "" {
		qw = "Maximum wait for a lock slot (default 0, wait indefinitely)"
	}
	_, _ = fmt.Fprintf(w, "%s\n", heading)
	for _, row := range [5][2]string{
		{"--project-dir <dir>", unused(n.unusedProject, `Project directory (default ".")`)},
		{"--cache-dir <dir>", unused(n.unusedCache, "Cache directory override")},
		{"--dep-cache-dir <dir>", unused(n.unusedDepCache, "Dependency archive cache directory override")},
		{"--max-queue-wait <dur>", qw},
		{"--json", "Emit structured JSON output on stdout"},
	} {
		_, _ = fmt.Fprintf(w, "  %-24s %s\n", row[0], row[1])
	}
}

func writeRootUsage(w io.Writer) {
	_, _ = fmt.Fprint(w, `lean-fast `+version+`

Usage:
  lean-fast [global flags] <command> [flags] [args...]

Commands:
  check       Kernel-check and lint Lean 4 files using one-shot workers
  exec        Run a command under a host RAM cap (shared by default, or --exclusive)
  fetch-deps  Fetch only the remote dependency slice imported by targets
  status      Report live ticket reservations, host limits, and cache disk usage
  clean       Reclaim cache and dependency archive disk space
  help        Show help for lean-fast or a subcommand
  version     Print version

`)
	writeSharedFlags(w, "Shared flags (accepted before or after a command):", "", sharedNotes{})
	_, _ = fmt.Fprint(w, `
General flags:
  -h, --help               Show this help message
  -v, --version            Show version

Exit codes:
  0      Success (for exec, wrapped command exited 0)
  1      Verification failure on check (passed=false, no operational error)
  2      Invalid CLI usage or operational error
  130    Canceled (SIGINT/SIGTERM)
  0-255  For exec, the wrapped command's own exit code on normal completion
`)
}

type subUsage struct {
	body       string
	withShared bool
	notes      sharedNotes
}

var subUsages = map[string]subUsage{
	"check": {
		withShared: true,
		notes:      sharedNotes{unusedDepCache: true},
		body: `Usage: lean-fast check [flags] [targets...]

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
`,
	},
	"exec": {
		withShared: true,
		notes:      sharedNotes{unusedDepCache: true, queueWait: "Maximum wait for a RAM or exclusive lock slot"},
		body: `Usage: lean-fast exec [flags] [--] <command> [args...]

Run one command tree capped to --max-ram-mb (defaulting to min(4096 MiB,
max_total_ram_mib) or default_exec_ram_mib when host RAM limits are set),
sharing the max_total_ram_mib budget with concurrent check runs. Pass
--exclusive (or run uncapped) to drain active checks and shared execs first.
Returns the command's own exit code (0-255) on normal completion, 2 on usage
or operational errors, and 130 on cancellation.

Flags:
  --workdir <dir>          Working directory for the command
  --env <KEY=VALUE>        Extra environment variable for the command (repeatable)
  --timeout <dur>          Execution timeout excluding queue wait (0 = disabled)
  --max-ram-mb <MiB>       Hard RAM cap in MiB (0 = host default)
  --exclusive              Drain active checks and shared execs under an exclusive lock
  --capture                Buffer stdout and stderr instead of streaming (implied by --json)
`,
	},
	"fetch-deps": {
		withShared: true,
		notes:      sharedNotes{unusedCache: true, queueWait: "Accepted for consistency (fetch-deps takes no lock)"},
		body: `Usage: lean-fast fetch-deps [flags] [targets...]

Materialize dependencies via lake and fetch only the remote cache slice
imported by targets.

Flags:
  --drop-non-proof-files   Prune non-proof build intermediates in managed deps
  --dry-run                Discover dependency roots without invoking lake or deleting files
`,
	},
	"status": {
		withShared: true,
		notes:      sharedNotes{unusedProject: true, queueWait: "Accepted for consistency (status takes no lock and does not wait)"},
		body: `Usage: lean-fast status [flags]

Report live ticket reservations, host limits, and cache disk usage read-only.
`,
	},
	"clean": {
		withShared: true,
		notes:      sharedNotes{unusedProject: true, queueWait: "Maximum wait for an exclusive lock slot"},
		body: `Usage: lean-fast clean [flags]

Reclaim requested cache and dependency archive disk space under an exclusive lock.
At least one action flag is required.

Flags:
  --proofs                  Remove cached theorem proofs
  --modules                 Remove cached compiled module bundles
  --dead-worktrees          Remove cache entries for deleted git worktrees
  --compact                 Compact cache SQLite storage via VACUUM
  --all                     Enable --proofs, --modules, --dead-worktrees, and --compact
  --trim-dep-cache-mb <MiB> Trim dependency archive cache to <= MiB (oldest mtime first)
  --dry-run                 Preview files removed and reclaimed MiB without modifying disk
`,
	},
	"help": {
		body: "Usage: lean-fast help [command]\n\nShow usage text for lean-fast or a specific command.\n",
	},
	"version": {
		body: "Usage: lean-fast version\n\nPrint the lean-fast version string.\n",
	},
}

func writeSubUsage(w io.Writer, sub string) bool {
	u, ok := subUsages[sub]
	if !ok {
		return false
	}
	_, _ = fmt.Fprint(w, u.body)
	if u.withShared {
		_, _ = fmt.Fprintln(w)
		writeSharedFlags(w, "Shared flags:", sub, u.notes)
	}
	return true
}
