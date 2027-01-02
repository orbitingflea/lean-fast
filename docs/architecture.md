---
type: Reference
title: Architecture
description: Lean 4 constraints, package layout, on-disk cache layout, transitive .olean hashing, modular worker protocol, host limits, and memgated queue coordination in lean-fast.
tags: [lean-fast, architecture, cache, worker, memgate]
status: stable
generated: { by: antigravity/gemini-4-neon, at: 2026-12-25T15:50:00Z }
sources:
  - id: abstract-contract
    resource: ../abstract/leanfast.go
    title: Public Go interface contract and HostLimits struct
  - id: worker-elab
    resource: ../internal/worker/src/Worker/Elab.lean
    title: Worker snapshot handling (snap? := none, lines 68-88), depSigs replay check (lines 334-358), sorry tracking (line 591), and stub warning suppression (line 669)
  - id: worker-main
    resource: ../internal/worker/src/Worker/Main.lean
    title: Attributed theorem header folding into fileAutoDigest (lines 372-377) and .olean mmap constraint (lines 886-887)
  - id: lean4-module-cpp
    resource: https://github.com/leanprover/lean4/blob/33d75f63a2f8574414ef1960563242930c45438f/src/library/module.cpp
    title: Lean 4 .olean hashed base_addr mmap derivation and clash fallback
  - id: worker-hashing
    resource: ../internal/worker/src/Worker/Hashing.lean
    title: Command span, scope fingerprint, identifier resolution, mkThmHeaderDigest/isSyntacticRfl (lines 357-377), and Merkle hasDefEq hashing (lines 613-620)
  - id: worker-proofcache
    resource: ../internal/worker/src/Worker/ProofCache.lean
    title: ProofCacheRecord (depSigs, sorryDecls, diags) and computeProofCacheKeyHex (lines 102-214)
  - id: workspace-baseline
    resource: ../internal/workspace/baseline.go
    title: NextRippleTargets export-hash and transitive axiom-inspector rippling (lines 308-433)
  - id: check-tests
    resource: ../internal/check/integration_test.go
    title: Theorem reuse, reverse-dep ripple, and readonly worktree integration tests (lines 296, 418, 462; see also export_test.go:843)
  - id: olean-imports
    resource: ../internal/workspace/olean_imports.go
    title: Transitive .olean v2 header import parsing and readOleanImportsWithCache (line 73)
  - id: tickets-limits
    resource: ../internal/tickets/limits.go
    title: HostConfig (including dynamic_ram_multiplier) and host.json precedence over env vars (lines 43-91)
---

# Architecture

## Motivation and Lean 4 constraints

Iterative proof development across multiple `git worktree` checkouts repeats
whole-file elaboration costs on every small edit and copies large
`.lake/packages` trees unless artifacts are shared read-only. Probing Lean 4
established four structural constraints that shape `lean-fast`:

1. Running with `snap? := none` and draining `Command.State.snapshotTasks`
   captures async proof diagnostics without retaining incremental LSP snapshot
   trees.[^worker-elab]
2. Loading any `.olean` twice in one OS process collides on its hashed `mmap`
   `base_addr` and triggers a heap relocation fallback.[^worker-main][^lean4-module-cpp]
3. Cached theorem stubbing keys each `LFPCv5` record on the theorem's raw
   command span (including proof, comments, and indentation), scope
   fingerprint (section `variable`s, `open` declarations, and options), file
   automation digest (`@[simp]`, instances, and similar), identifier-resolution
   hash, module/package identity, and toolchain, external-environment,
   local-module-automation, and tracked-input digests.[^worker-hashing][^worker-proofcache]
   A key hit is replayed only after `tryReplayCachedTheorem` verifies every
   dependency's Merkle signature in `ProofCacheRecord.depSigs` (which includes
   `hasDefEq` tags for dependencies); attributed theorems also fold their
   header digest (including `isSyntacticRfl`) into `fileAutoDigest` for
   subsequent theorems, and records keep `sorryDecls` even when `warn.sorry`
   is suppressed during stub replay.[^worker-elab][^worker-main][^worker-hashing][^worker-proofcache]
   Proof-only edits that leave exported signatures and module `AxiomDigest`
   unchanged reuse unchanged theorems without rippling to plain reverse
   dependencies; when a proof edit alters `AxiomDigest` (for example
   introducing `sorry` or a new axiom), `NextRippleTargets` promotes transitive
   reverse importers that inspect axioms, and when it alters `SourceHash`,
   `NextRippleTargets` promotes transitive reverse importers that print proofs
   (`#print`).[^workspace-baseline][^check-tests]
4. Verification artifacts containing temporary theorem stubs must never enter
   `<repo>/.lake/build` or mutate a shared dependency checkout.[^check-tests]

## Architecture overview

`lean-fast` operates directly with no background server or Unix socket. Each
invocation launches one-shot worker subprocesses as needed and coordinates with
concurrent processes across the machine using advisory `flock` lock files under
`<cacheDir>/tickets/`. When no check is running, zero idle RAM is consumed.

Strict verification defaults are always enabled: kernel typechecking,
compile-time linters, backend codegen verification, SHA-256 external import
hashing, and `lakefile.lean` evaluation fallback cannot be toggled off.

## Package layout

The module forms a clean acyclic dependency graph rooted at
[abstract/leanfast.go](../abstract/leanfast.go):[^abstract-contract]

- `abstract` -- Public Go contract (`abstract/leanfast.go`), depending only on
  the Go standard library (`context` and `time`). Defines typed path aliases,
  `MiB`, `HostLimits`, `Config`, the closed 10-value `ErrorKind`, `Failure`,
  `Severity`, `Diagnostic`, request/result structs, and five entry-point
  function types: `CheckFn`, `ExecFn`, `FetchDepsFn`, `StatusFn`, and `CleanFn`.
- `leanfast` (module root: `doc.go`, `leanfast.go`) -- Public implementation
  package exposing strictly five exported `var` symbols matching `abstract`:
  `Check`, `Exec`, `FetchDeps`, `Status`, and `Clean`.
- `cmd/lean-fast` -- Thin CLI (`main.go`, `render.go`) importing only `abstract`
  and root `leanfast` (no `internal/*` imports). Provides `check`, `exec`,
  `fetch-deps`, `status`, and `clean` subcommands with text and `--json`
  formatting (`0` on success, `1` on failed `check`, `2` on usage or
  operational error, `130` on cancellation, and `0-255` child exit pass-through
  on `exec`).
- `internal/check` -- One-shot module check engine behind `Check`. Acquires one
  zero-RAM shared session lease under `<cacheDir>/tickets/` for the full
  invocation (blocking exclusive `Clean`/`Exec` runs from mutating the cache
  mid-check while allowing module cache hits to skip RAM queuing) and acquires
  at most one per-subprocess check RAM slot around each uncached Lean
  subprocess (dynamic lakefile evaluation or one-shot worker), releasing the
  RAM slot as soon as that subprocess exits. Runs uncached modules serially in
  topological level order, wires `--proof-cache-rpc` over FD 3 to
  `internal/store`, stages and atomically publishes module CAS entries, reuses
  persistent `file_stamps` entries for `.lean` headers, toolchain binaries,
  `lib/lean` trees, external `.olean*`/`.ir*` artifacts, native shared
  libraries, decoded `.olean` headers, and per-file peak RAM estimates, runs
  reverse-dependency ripple waves, enforces Linux `RssAnon` watchdogs (with
  one silent retry at the fixed per-file cap when a dynamically shrunk claim
  trips the watchdog), forces `LAKE_CACHE_DIR=""`, and runs LRU disk budget
  eviction (under the shared session lease while checking budgets, sweeping
  dead worktrees, and reclaiming SQLite freelist/WAL slack, atomically
  upgrading to an exclusive lease via `Session.TryUpgradeExclusive` only when
  live bytes remain over budget and eviction is needed, or falling back to
  proof/stamp-only eviction when concurrent readers are active). When `ExportOleanDir`
  (`--export-olean-dir`) is set, forces unstubbed verification (`RequireUnstubbed`)
  across every resolved module and atomically copies clean `.olean*`/`.ir*`
  artifacts into the export directory under the active session lease only after
  all waves pass (pruning stale exported artifacts on `CheckAll` runs, and
  rejecting paths overlapping `ProjectDir` itself, `.lake`, `.git`, `CacheDir`,
  `SharedDepsDir`, auto-discovered donor roots, toolchain sysroots, dependency
  search paths, or non-root source directories).
- `internal/rattlepolicy` -- Thin Linux/amd64 `memfd_create` bridge embedding
  the Bazel-built verified Rattle policy executable (`verified/policy_cli`) and
  its binary + source-tree SHA-256 manifests, bounding active and idle stateless
  workers with context-aware cancellation (gated to `linux && amd64` at build
  time rather than shipping broken binaries or duplicating unverified Go policy
  logic on other targets).
- `verified/` -- Formally verified Rattle crates under Bazel
  (`verified/tickets`, `verified/eviction`, `verified/policy_cli`, targeting
  `x86_64-linux`). AnTT specifications and proofs establish ticket admission
  safety and progress (mutual exclusion, quota bounds, overflow-checked RAM
  summation, and queue-head gating given precomputed head flags) and eviction
  fast-path/phase/batch invariants; the `#![total]` Rattle parser crate handles
  ticket filenames and strict `host.json`/env parsing with verified bounds and
  termination alongside unit tests.
- `internal/tickets` -- Cross-process advisory `flock` ticket queue and
  read-only `host.json` / env limit loader (`LoadHostConfig`, `LoadHostLimits`,
  `AcquireSession`, `AcquireJobSession`, `Session.TryUpgradeExclusive`,
  `Session.AcquireCheck`, `Session.TryAcquireCheck`,
  `Session.AcquireConcurrencySlot`, `Session.TryAcquireConcurrencySlot`,
  `AcquireCheck`, `AcquireExec`, `AcquireJobExec`, `AcquireExecSlot`,
  `TryAcquireExecSlot`, `AcquireExclusive`, `TryAcquireExclusive`, `Inspect`).
  Delegates all ticket parsing, quota, FIFO, admission, and limit-parsing rules
  to `internal/rattlepolicy`; stale ticket files from crashed processes
  are automatically released by the kernel and reaped on the next check-in.
- `internal/memgate` -- Optional Linux client for `memgated` (`Discover`,
  `InJob`, `Status`, `Claim`, `ClaimUnit`, `WrapUncappedScope`). Auto-discovers
  `$MEMGATED_SOCKET` or `$XDG_RUNTIME_DIR/memgated.sock` when the systemd user
  bus and delegated cgroup v2 memory controller are reachable from the caller's
  environment and the daemon accepts `lean-fast-*` scope names (otherwise, or
  when `LEAN_FAST_MEMGATE=0` or already nested inside a `memgate.slice` scope
  via `MEMRUN_JOB`, falls back to local `tickets/`), verifies same-UID peers
  with `SO_PEERCRED`, and wraps admitted Lean subprocesses in uncapped
  `memgate.slice` scopes (`MemoryAccounting=yes`, no `MemoryMax`) so shared
  `.olean` page cache is never reclaimed per worker.
- `internal/store` -- SQLite-backed cache store at `<cacheDir>/cache.sqlite`
  (`modernc.org/sqlite`, WAL mode, `auto_vacuum = INCREMENTAL`). Stores
  `proofs`, `modules`, `worktrees`, `eviction_counters`, and `file_stamps`
  (including primary-key range scans via `LoadFileStampsByPrefix`).
  Provides `EnforceBudget` global LRU eviction with 24-hour churn counters
  (delegating fast-path, phase, stamp-interleaving, and batch-stop policy
  decisions to `internal/rattlepolicy`),
  `Clean` (`RemoveProofs`, `RemoveModules`, `RemoveDeadWorktrees`, `Compact`),
  and strictly read-only `OpenReadOnly` / `StatsOffline` / `DryRunCleanOffline`
  (coordinating idle `immutable=1` / read-only VFS reads with a shared directory
  `flock` while `Open`/`Close` take a brief exclusive `flock` on idle↔WAL
  transitions, so zero files are written to `cacheDir` and concurrent readers
  never block each other).
- `internal/runner` -- Fail-closed subprocess executor behind `Exec`. On Linux,
  launches capped runs inside transient `systemd-run --user --scope` units with
  hard `MemoryMax` enforcement and cleans up unit state after completion. Fails
  closed with `ErrMemoryCapMissing` when hard cap enforcement is requested on an
  unsupported host. Exports `LEAN_FAST_IN_EXEC=1` to catch and reject nested
  `exec` calls with `ErrRecursiveExec`.
- `internal/deps` -- Dependency boundary scanner and archive cache helper behind
  `FetchDeps`, `DepCacheDiskMiB`, and `TrimDepCache`. Validates/materializes
  manifest packages via `lake script list`, computes external import roots,
  fetches remote slices via `lake exe cache get`, optionally prunes non-proof
  build intermediates, and trims `.ltar` archive caches oldest-mtime first while
  preserving `leantar-*` helper binaries.
- `internal/worker` -- Embedded modular Lean 4 worker compiler
  (`EnsureWorkerBinary`, building cached executable `LFWBIN2` linked against
  each toolchain's `libleanshared`) and embedded sources under
  `internal/worker/src/`: `worker_io.c` and
  `Worker/{Crypto,Hashing,ProofCache,LinterAudit,Elab,Main}.lean`.
- `internal/workspace` -- Project discovery, strict `.proof-memory.json`
  validation, read-only git worktree primary checkout auto-discovery (`.git`
  `commondir`), explicit `donor.json` lookup under `<cacheDir>/worktrees/<key>/`,
  per-file `.olean` v2 header import parsing (`olean_imports.go`) for transitive
  external import hashing, and `LFMODCAS6` module CAS key computation.
- `internal/lakefile` -- Declarative-first `lakefile.toml` and `lakefile.lean`
  parser with `LoadDeclarative`, unified dynamic hint scanner
  (`hints.go`, `ScanDynamicHints`), and fallback to `evalViaLean` only when
  `lakefile.lean` uses unsupported dynamic syntax (`ErrEvalRequired`).
- `internal/toolchain` -- `lean-toolchain` / `elan` discovery, unsafe
  environment scrubbing, and strict SHA-256 sysroot hashing (`LFTC3_STRICT`)
  with optional `fsutil.FileDigestCache` memoization.
- `internal/leanlex` -- Pure-Go Lean 4 header lexer and ambient-I/O taint
  analyzer (`IO.FS`, `IO.Process`, `currentDir`, dynamic `IO.getEnv`,
  `include_*`).
- `internal/toml` -- Zero-dependency TOML parser for `lakefile.toml`.
- `internal/fsutil` -- Atomic JSON writer, cross-platform advisory `flock`
  wrapper (`flock_unix.go` / `flock_other.go`), strict SHA-256 content hashing
  with bounded in-memory digest cache, optional persistent `FileDigestCache`
  (`HashOptions`), and `StrictFileStamp` keys.
- `internal/procutil` -- Cross-platform child process-group setup
  (`Setpgid`, Linux `Pdeathsig`), group kill, and pre-reap wait-and-sweep
  (`waitid(WNOWAIT)` + `SIGKILL` on `-pgid` on Linux) shared by one-shot
  workers and dynamic `lakefile.lean` evaluation.

## On-disk cache layout

Default cache root is `$LEAN_FAST_CACHE_DIR`, else `$XDG_CACHE_HOME/lean-fast/v1`,
else `~/.cache/lean-fast/v1`.

```text
<cacheDir>/
  host.json              Optional host resource limits (read-only)
  cache.sqlite           SQLite store (proofs, modules, worktrees, counters, file_stamps)
  tickets/               Advisory flock leases and checkin.lock gate
  modules/<xx>/<key>/    Content-addressed compiled module bundles (LFMODCAS6)
  worktrees/<key>/       Per-worktree donor metadata and ephemeral scratch dirs
  toolchains/<key>/      Compiled native worker binary cached per Lean toolchain
```

Default dependency archive cache root (`DepCacheDir`) is `$MATHLIB_CACHE_DIR`,
else `$XDG_CACHE_HOME/mathlib`, else `~/.cache/mathlib`.

`status` and `clean --dry-run` are strictly read-only: they never create missing
directories, lock files, or SQLite sidecars and operate cleanly on `0500`
read-only cache trees.

## Workspace planning and transitive `.olean` hashing

`workspace.PlanCheck` builds a topological DAG (`Levels [][]PlannedModule`) with
strictly read-only search paths for dependency packages so neither
`<repo>/.lake/build` nor a shared dependency checkout is ever modified. Linked
`git worktree` checkouts automatically discover their primary checkout via
`.git` `commondir`; callers can override the source explicitly via
`CheckRequest.SharedDepsDir` (`--shared-deps` or `LEAN_FAST_DONOR`).

Per-module external environment digests (`ComputeModuleExternalEnvDigestWithCache`)
decode Lean 4 `.olean` v2 binary headers directly in Go and hash only the
transitive external import closure actually imported by each module, so
unrelated external modules do not invalidate cached keys. `readOleanImports`
reads headers directly from disk; the internal helper `readOleanImportsWithCache`
memoizes decoded import lists keyed by `fsutil.StrictFileStamp` and optional
persistent `OleanImportsCache` (backed by SQLite `file_stamps` in
`internal/check`).[^olean-imports]

## Modular Lean worker (`internal/worker`)

`internal/worker` compiles the embedded `Worker/*.lean` sources on cache miss
under a build lock inside `<cacheDir>/toolchains/<key>/`, bounded in `check`
by a dedicated cold-build timeout (`max(5m, ModuleTimeout)`) so short per-file
timeouts do not cause spurious cold-start failures while hung builds fail with
`timed_out`. Each one-shot worker:

- Enforces one-shot execution: a single `init` followed by a single `check`
  and `shutdown` per subprocess; duplicate `init` or `check` frames are
  rejected with an error response rather than mutating process-global state.
- Reads line-buffered NDJSON commands from `stdin` via `worker_io.c` and writes
  framed NDJSON responses to the inherited output FD (`--out-fd` / `--out-file`),
  isolating user `#eval` and `dbg_trace` output via `IO.FS.withIsolatedStreams`.
- Exchanges `proof_get` / `proof_get_resp` messages over `--proof-cache-rpc` and
  returns `stored_proofs` inside `check_resp` so the Go store owns durable
  proof-cache writes.
- Keys `LFPCv5` theorem records by toolchain digest, external env digest,
  automation/scope digests, identifier-capture fingerprints, and physical-line
  spans, relocating compiler and linter diagnostics across blank-line shifts.
- Retains `snap? := none` in `Elab.lean` and drains `Command.State.snapshotTasks`
  explicitly.
- Keeps kernel typechecking and compile-time linters on (`debug.proofAsSorry`
  is used only when replaying a verified theorem stub).

## Host limits and queue coordination

`HostConfig` is read from `<cacheDir>/host.json` (with env fallbacks
`LEAN_FAST_CACHE_DISK_MIB`, `LEAN_FAST_TOTAL_RAM_MIB`,
`LEAN_FAST_MAX_CONCURRENT`, `LEAN_FAST_DYNAMIC_RAM_MULTIPLIER`, and
`LEAN_FAST_DEFAULT_EXEC_RAM_MIB`; values set in `host.json` take precedence over
environment variables).[^tickets-limits] The public `HostLimits` struct exposes
the first three fields:[^abstract-contract]

- `max_cache_disk_mib`: Global LRU eviction ceiling covering `cache.sqlite`,
  sidecars, and `modules/`. When `check` evicts entries last used within
  24 hours, both `CheckResult.EvictedUnder24h` and `StatusResult.EvictedUnder24h`
  surface the churn count.
- `max_total_ram_mib`: Shared RAM reservation ceiling enforced across active
  `check` and RAM-budgeted `exec` tickets (`--max-ram-mb` > `.proof-memory.json`
  > `max_total_ram_mib` for `check`; `--max-ram-mb` > `min(default_exec_ram_mib, max_total_ram_mib)`
  with default `4096 MiB` for `exec`). Claims exceeding `max_total_ram_mib` fail
  fast with `total_ram_exceeded` instead of being silently clamped.
- `max_concurrent_checks`: Upper bound on simultaneous `check` ticket holders
  (applies only to `check`, not to RAM-budgeted `exec` tickets).

`HostConfig` additionally reads:[^tickets-limits]

- `default_exec_ram_mib` (env fallback `LEAN_FAST_DEFAULT_EXEC_RAM_MIB`, default
  `4096 MiB` clamped against `max_total_ram_mib` when bounded): Default hard
  memory cap for `exec` when `--max-ram-mb` is omitted.
- `dynamic_ram_multiplier` (env fallback `LEAN_FAST_DYNAMIC_RAM_MULTIPLIER`,
  default `2.0`, `0` disables): On Linux (where the `RssAnon` watchdog enforces
  per-file caps), each uncached module claims
  `min(max(256 MiB, ceil(multiplier * est)), fixed_cap)` using its prior peak
  estimate stored in `file_stamps` keyed by repository primary checkout and
  relative path. After each completed worker run, the estimate updates via
  `max(peak_mib, ceil(0.9 * prev_est))`; RAM-killed incomplete runs only raise
  the estimate (never decay a higher prior peak). If a shrunk claim trips the
  watchdog, the worker releases its small RAM slot (keeping its session lease)
  before re-acquiring `fixed_cap` and retrying once.

RAM-budgeted `exec` runs reserve their hard-capped `MaxRamMiB` from the shared
ticket pool (`AcquireExec`, sharing the FIFO `wait` queue with `check` so larger
`exec` requests never starve behind churning smaller checks) and execute
concurrently with `check` runs. `clean`, `exec --exclusive`, and uncapped `exec`
runs acquire an exclusive ticket after active sessions, checks, and shared
`exec` runs drain (`exec-wait` blocks new sessions, standalone `check`, and
shared `exec` entrants from sneaking ahead while allowing already-active
sessions to acquire their remaining per-file RAM slots and finish without
deadlock).

On Linux hosts running `memgated`, `check` and `exec` automatically use
`memgated` as the machine-wide RAM arbiter instead of `host.json`'s static
`max_total_ram_mib` (while keeping local `tickets/` for cache exclusivity,
`max_concurrent_checks`, and offline fallback). Cross-queue lock cycles are
avoided by taking `memgated` claims before local concurrency slots in `check`,
never holding a local cache ticket while queued in `memgated` (and yielding the
claim if local lock acquisition waits behind active check sessions or exclusive
waiters) in both shared (`AcquireExecSlot`) and exclusive (`AcquireExclusive`)
`exec`, skipping queued exclusive waiters for nested `MEMRUN_JOB` check sessions
(`AcquireJobSession`) and shared `exec` runs (`AcquireJobExec`), and failing
fast instead of blocking unboundedly on exclusive cache locks inside
`MEMRUN_JOB`. Uncached Lean workers and dynamic `lakefile.lean` evaluations run
in uncapped `memgate.slice` scopes (accounting non-reclaimable memory while
leaving shared `.olean` page cache uncapped and enforcing private `RssAnon` via
the watchdog); `exec` runs in a `MemoryMax`-capped `memgate.slice` scope with
`MEMRUN_JOB` exported so nested `memrun` calls run in place. When no explicit
`exec` RAM cap is set, the default cap is `min(default_exec_ram_mib, 90% of
memgated max_claim)` (with `default_exec_ram_mib` defaulting to `4096 MiB`); for
`check`, the default cap is 90% of `memgated`'s current `max_claim`.

[^abstract-contract]: `abstract/leanfast.go`
[^worker-elab]: `internal/worker/src/Worker/Elab.lean`
[^worker-main]: `internal/worker/src/Worker/Main.lean`
[^lean4-module-cpp]: Lean 4 `src/library/module.cpp`
[^worker-hashing]: `internal/worker/src/Worker/Hashing.lean`
[^worker-proofcache]: `internal/worker/src/Worker/ProofCache.lean`
[^workspace-baseline]: `internal/workspace/baseline.go`
[^check-tests]: `internal/check/integration_test.go` and `export_test.go`
[^olean-imports]: `internal/workspace/olean_imports.go`
[^tickets-limits]: `internal/tickets/limits.go`
