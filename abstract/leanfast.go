package abstract

import (
	"context"
	"time"
)

type DirPath string
type FilePath string
type ModuleName string
type MiB int64

type HostLimits struct {
	MaxCacheDiskMiB     MiB
	MaxTotalRamMiB      MiB
	MaxConcurrentChecks int
}

type Config struct {
	ProjectDir   DirPath
	CacheDir     DirPath
	DepCacheDir  DirPath
	MaxQueueWait time.Duration
}

type ErrorKind string

const (
	ErrInvalidInput     ErrorKind = "invalid_input"
	ErrCanceled         ErrorKind = "canceled"
	ErrQueueTimedOut    ErrorKind = "queue_timed_out"
	ErrTimedOut         ErrorKind = "timed_out"
	ErrFileRamExceeded  ErrorKind = "file_ram_exceeded"
	ErrTotalRamExceeded ErrorKind = "total_ram_exceeded"
	ErrMemoryCapMissing ErrorKind = "memory_cap_missing"
	ErrRecursiveExec    ErrorKind = "recursive_exec"
	ErrMissingDep       ErrorKind = "missing_dependency"
	ErrOther            ErrorKind = "other_reported_error"
)

type Failure struct {
	Kind      ErrorKind
	Message   string
	Retryable bool
}

type Severity string

const (
	SeverityError   Severity = "error"
	SeverityWarning Severity = "warning"
	SeverityInfo    Severity = "info"
)

type Diagnostic struct {
	File     FilePath
	Line     int
	Col      int
	Severity Severity
	IsSorry  bool
	Message  string
}

type CheckRequest struct {
	Targets          []FilePath
	CheckAll         bool
	StdinFile        FilePath
	StdinContent     []byte
	SharedDepsDir    DirPath
	ExportOleanDir   DirPath
	FailOnWarning    bool
	DenySorry        bool
	BypassCache      bool
	SkipReverseDeps  bool
	ModuleTimeout    time.Duration
	MaxRamPerFileMiB MiB
	ForwardEnvKeys   []string
}

type ModuleResult struct {
	Module         ModuleName
	File           FilePath
	Passed         bool
	Skipped        bool
	ModuleCacheHit bool
	TheoremsTotal  int
	TheoremsReused int
	PeakRamMiB     MiB
	Elapsed        time.Duration
	Diagnostics    []Diagnostic
	Failure        *Failure
}

type CheckResult struct {
	Passed          bool
	Modules         []ModuleResult
	QueueWait       time.Duration
	TotalElapsed    time.Duration
	EvictedUnder24h int
	Failure         *Failure
}

type ExecRequest struct {
	Command       string
	Args          []string
	WorkDir       DirPath
	ExtraEnv      map[string]string
	Timeout       time.Duration
	MaxRamMiB     MiB
	Exclusive     bool
	CaptureOutput bool
}

type ExecResult struct {
	ExitCode   int
	PeakRamMiB MiB
	QueueWait  time.Duration
	Elapsed    time.Duration
	Stdout     []byte
	Stderr     []byte
	Failure    *Failure
}

type FetchDepsRequest struct {
	Targets           []FilePath
	DropNonProofFiles bool
	DryRun            bool
}

type FetchDepsResult struct {
	DependencyRoots  []ModuleName
	UncachedPackages []string
	ReclaimedMiB     MiB
	Elapsed          time.Duration
	Failure          *Failure
}

type StatusResult struct {
	ActiveChecks    int
	ActiveExecs     int
	ReservedRamMiB  MiB
	ExclusiveActive bool
	Limits          HostLimits
	CacheDiskMiB    MiB
	DepCacheDiskMiB MiB
	CachedModules   int
	CachedProofs    int
	EvictedTotal    int
	EvictedUnder24h int
	Failure         *Failure
}

type CleanRequest struct {
	RemoveProofs        bool
	RemoveModules       bool
	RemoveDeadWorktrees bool
	CompactStorage      bool
	TrimDepCacheToMiB   MiB
	DryRun              bool
}

type CleanResult struct {
	ReclaimedMiB MiB
	FilesRemoved int
	Failure      *Failure
}

// CheckFn kernel-checks and lints Lean files directly using one-shot workers
// coordinated via file locks under CacheDir (no background server). Never
// modifies SharedDepsDir, the toolchain, or ProjectDir outside an explicit
// ExportOleanDir (which may not target ProjectDir itself, .lake, or .git). When
// ExportOleanDir is set, every resolved module is verified unstubbed and its
// clean checked `.olean` (and companion `.olean.*`/`.ir`) files are written
// there only if the entire check passes. Host limits come from
// CacheDir/host.json (or env defaults); claims above MaxTotalRamMiB fail fast.
type CheckFn func(ctx context.Context, cfg Config, req CheckRequest) CheckResult

// ExecFn runs one command tree, reserving its hard-capped MaxRamMiB from the
// shared host RAM budget alongside active checks (defaulting to a bounded host
// cap when host RAM limits are configured) or draining active checks and shared
// execs under an exclusive lock when Exclusive is true or no RAM cap applies.
// Fails closed without hard RAM cap support; rejects nested calls. Ordinary
// non-zero command exits return ExitCode with Failure == nil.
type ExecFn func(ctx context.Context, cfg Config, req ExecRequest) ExecResult

// FetchDepsFn materializes dependencies via lake, scans imports, and fetches
// only the remote dependency slice targets import into DepCacheDir. DryRun
// leaves disk untouched and fails with missing_dependency if packages are absent.
type FetchDepsFn func(ctx context.Context, cfg Config, req FetchDepsRequest) FetchDepsResult

// StatusFn reports live ticket reservations, host limits, and cache disk usage
// without modifying disk or starting any background process.
type StatusFn func(ctx context.Context, cfg Config) StatusResult

// CleanFn reclaims requested CacheDir and DepCacheDir disk space under an
// exclusive lock (mtime order for dep cache), supporting DryRun previews.
type CleanFn func(ctx context.Context, cfg Config, req CleanRequest) CleanResult
