---
name: verify-lean-fast
description: Formally verify lean-fast's ticket admission, FIFO queuing, concurrency/RAM quotas, deadline cleanup, dynamic RAM estimates, export isolation, workspace planning, donor reuse, ripple promotion, ambient-IO taint analysis, initializer classification, and toolchain env isolation against the real Go code. Use before merging any change to internal/tickets/tickets.go, internal/check/ram_history.go, internal/check/validate.go, internal/leanlex/analyze.go, internal/toolchain/env.go, internal/toolchain/toolchain.go, or the workspace files listed below.
---

# Verify lean-fast core invariants

Run exhaustive Go-native state-matrix and input-lattice checks directly against lean-fast's real ticket queue, dynamic RAM history, export-directory validators, workspace planner, source analyzer, and toolchain env isolator (`//go:build formal` in `internal/tickets/formal_tickets_test.go`, `internal/check/formal_check_test.go`, `internal/workspace/formal_workspace_test.go`, `internal/leanlex/formal_leanlex_test.go`, and `internal/toolchain/formal_env_test.go`). Go-native formal checks run the real `flock` files, SQLite `file_stamps` updates, and filesystem symlinks against independent oracles with no external verifier install.

## Covered code and sync commit

- **Sync commit:** `f5489b1a68b369fda53a594f47ed8cc7a0baf127`
- **Covered files and functions:**
  - `internal/tickets/tickets.go`: `AcquireSession`, `AcquireJobSession`, `Session.TryUpgradeExclusive`, `Session.AcquireCheck`, `Session.TryAcquireCheck`, `Session.AcquireConcurrencySlot`, `Session.TryAcquireConcurrencySlot`, `AcquireCheck`, `AcquireExclusive`, `TryAcquireExclusive`, `Inspect`, `Lease.Release`, `Session.Release`
  - `internal/check/ram_history.go`: `nextRamEstimate`, `computeDynamicClaimMiB`, `decodeRamHistoryJSON`, `recordModuleRamEstimate`, `loadModuleRamEstimate`
  - `internal/check/validate.go`: `validateInputs` (export-dir guards), `validateExportOleanDir`, `validateExportOleanDirWithLayout`, `validateNoLakeOverlap`, `validateNoGitOverlap`, `resolvePathAndSymlinkTargets`, `pathsOverlapWithTargets`, `pathContains`, `pathsOverlap`
  - `internal/workspace/plan.go` — `PlanCheck`, `buildModuleGraph`, `levelModuleGraph`, `propagateRuntimeIR`, `computeModuleKeys`, `classifyCachedOrDonor`
  - `internal/workspace/cas.go` — `checkDonorFreshParts`, `donorPartFreshMTime`
  - `internal/workspace/donor.go` — `parseDonorLakeTraceInfo`
  - `internal/workspace/olean_imports.go` — `computeDigestWithMTime`, `computeDigestUncached`
  - `internal/workspace/baseline.go` — `BaselineStore.Update`, `gitCleanHeadCommit`, `BaselineStore.Load`, `NextRippleTargets`, `detectStaleBaselineChildren`
  - `internal/leanlex/analyze.go` — `AnalyzeSource`, `SourceAnalysis.HasUnkeyedAmbientIO`, `HasAmbientSource`, `ExecutesAmbientIO`, `NeedsDirectNoCache`, `hasOpenedAmbientNamespaceCall`, `hasOpenNamespace`, `classifyInitializers`, `classifySingleInit`, `isDeterministicLinterOrNoopInit`, `isPureInitRHS`, `shadowsPureInitAllocator`, `scanAttributeDecls`
  - `internal/toolchain/env.go` — `SanitizeClientEnv`, `StripUnsafeToolchainEnv`, `envLookup`, `lookPathInEnv`
  - `internal/toolchain/toolchain.go` — `resolveElanHome`, `readDefaultElanToolchain`

Check whether your change touches covered code:

```sh
git diff --name-only f5489b1a68b369fda53a594f47ed8cc7a0baf127 -- internal/tickets/tickets.go internal/check/ram_history.go internal/check/validate.go \
  internal/workspace/plan.go internal/workspace/cas.go internal/workspace/donor.go internal/workspace/olean_imports.go internal/workspace/baseline.go \
  internal/leanlex/analyze.go internal/toolchain/env.go internal/toolchain/toolchain.go
```

## Run the checks

Requires Git and Go 1.26 or later. From the repository root:

```sh
env -u LEAN_FAST_TOTAL_RAM_MIB -u LEAN_FAST_MAX_CONCURRENT -u LEAN_FAST_CACHE_DISK_MIB -u LEAN_FAST_DYNAMIC_RAM_MULTIPLIER \
  go vet -tags formal ./internal/tickets ./internal/check ./internal/workspace ./internal/leanlex ./internal/toolchain && \
env -u LEAN_FAST_TOTAL_RAM_MIB -u LEAN_FAST_MAX_CONCURRENT -u LEAN_FAST_CACHE_DISK_MIB -u LEAN_FAST_DYNAMIC_RAM_MULTIPLIER \
  go test -tags formal -race -count=1 -v -run TestFormal ./internal/tickets ./internal/check ./internal/workspace ./internal/leanlex ./internal/toolchain
```

Normal `go test ./...` omits these files because they carry `//go:build formal`.

## Properties verified

1. **I1 — Ticket mutual exclusion and session admission (`TestFormalTicketsAdmissionAndQuotas`):**
   - *Promise:* An exclusive lease is granted iff no session, check, or exclusive lease is active and no older exclusive waiter is ahead of the caller; `Session.TryUpgradeExclusive` atomically converts an active session into an exclusive lease iff it is the sole active session with no active checks, exclusive leases, or exclusive waiters (leaving the session intact on denial); no session or check is granted while an exclusive lease is active; `AcquireSession` and standalone `AcquireCheck` wait behind `exec-wait`, while `AcquireJobSession` and in-session slots proceed past `exec-wait` so active sessions drain without deadlocking.
   - *Harm if broken:* Exclusive cache mutations race with active checks, or active check sessions deadlock behind queued exclusive runs.

2. **I2 — Concurrency and RAM quotas (`TestFormalTicketsAdmissionAndQuotas`):**
   - *Promise:* Check claims fail fast with `invalid_input` when negative or on a released session and `total_ram_exceeded` when above `max_total_ram_mib`, default `0` to `max_total_ram_mib` when bounded, never exceed `max_concurrent_checks` or `max_total_ram_mib`, let zero-RAM concurrency slots bypass `max_total_ram_mib` while honoring `max_concurrent_checks`, and match read-only `Inspect`.
   - *Harm if broken:* Concurrent Lean workers oversubscribe host RAM or concurrency caps, or valid slots are rejected.

3. **I3 — FIFO queue ordering (`TestFormalTicketsAdmissionAndQuotas`, `TestFormalTicketsFIFOOrdering`):**
   - *Promise:* Smaller check claims never jump ahead of older queued check waiters (`wait`/`slot-wait`), exclusive waiters acquire in arrival order, and under `exec-wait` in-session `slot-wait` drains before `exec-wait` while paused standalone `wait` runs after it.
   - *Harm if broken:* Large builds or exclusive runs starve behind smaller arrivals, or paused standalone waiters deadlock draining sessions.

4. **I4 — Deadline expiry, cancellation, and waiter cleanup (`TestFormalTicketsDeadlineAndCleanup`):**
   - *Promise:* Every blocking ticket entry point returns non-retryable `canceled`, retryable `timed_out`, or retryable `queue_timed_out` accurately and leaves zero leaked waiter lock files behind.
   - *Harm if broken:* Timed-out or canceled callers leak locked waiter files that permanently wedge FIFO admission.

5. **I5 — Dynamic RAM estimate and claim lattice (`TestFormalDynamicRamLattice`):**
   - *Promise:* `nextRamEstimate` locks in spikes (`>= sample`), strictly decays downward toward `max(sample, 1)`, and stays monotone; `computeDynamicClaimMiB` equals `min(max(256, ceil(mult*est)), fixedCap)` when enabled/supported, never exceeds `fixedCap`, and reports `shrunk` iff strictly below `fixedCap`; `recordModuleRamEstimate(..., allowDecay=false)` never lowers a stored peak; `decodeRamHistoryJSON` rejects malformed, wrong-version, or out-of-range payloads.
   - *Harm if broken:* Watchdog kills decay historical peaks into repeated OOM retries, claims overshoot fixed caps, or corrupt stamps weaken bounds.

6. **I6 — Export-directory isolation boundary (`TestFormalExportDirIsolation`):**
   - *Promise:* `validateInputs`, `validateExportOleanDir`, and `validateExportOleanDirWithLayout` reject `export_olean_dir` when whitespace-only, containing NUL, paired with `stdin_file`, a symlink/regular file, traversing a non-directory or dangling-symlink ancestor, equal to/containing the project root, or overlapping `.lake`, `.git` (including worktree `gitdir`/`commondir` and symlink targets), `cache_dir`, `shared_deps_dir`, git primary checkouts, donor roots/build dirs, toolchain sysroots, dependency search paths, or non-root source dirs, while accepting disjoint clean paths.
   - *Harm if broken:* Exporting `.olean` artifacts overwrites or prunes sources, `.lake` builds, git metadata, donor checkouts, or toolchain sysroots.

7. **I7 — Local imports (`TestFormalWorkspaceDAG`)**
   - A non-`module` consumer sees all reachable private exports. A `module` consumer needs an unbroken `import all` path. Meta imports and imports from non-`module` files require runtime intermediate code (IR) throughout the imported subtree. `import all` alone requires IR only at its immediate destination.
   - A missed dependency can leave Lean without code or declarations it needs. Extra dependencies invalidate reusable results.

8. **I8 — Target identity (`TestFormalWorkspaceCollisions`)**
   - Repeating a file yields one module. Distinct files claiming the same module must fail in either order, even with identical contents. Otherwise a requested file can go unchecked.

9. **I9 — Donor freshness (`TestFormalWorkspaceDonorFreshness`)**
   - A donor chain is reusable only up to the first bundle with a part older than an input. Inputs include transitive external `.hash` timestamps and the newest local dependency part. An outdated trace cannot supply diagnostics even when the artifacts are fresh.
   - Reusing stale results can hide errors after an upstream change. The failure prints ticks for the external leaf, Base, Mid and Client, in order. Base's private part is at least tick 1 and all traces are at tick 1.

10. **I10 — Donor history (`TestFormalWorkspaceBaseline`)**
    - Inherit the complete donor baseline only when every record came from a clean donor checkout at the receiving worktree's `HEAD`. Local records take precedence. Partial inheritance can suppress a needed recheck.
    - Failure digits for A, B and C mean current clean commit (0), prior commit (1) or dirty checkout (2). Even a mismatch on locally overridden B disqualifies the donor.

11. **I11 — Ripple promotion (`TestFormalWorkspaceRipple`)**
    - Promote direct public consumers, reachable private consumers, transitive axiom inspectors, and transitive proof printers (`#print`) according to the information that changed (public export, private export, axiom digest, or source hash). Include stale consumers and cold targets' consumers. Skip current and already promoted consumers.
    - Missing a consumer leaves stale checks in place. Extra promotions repeat work.

12. **I12 — Ambient-IO taint and open-namespace lattice (`TestFormalLeanlexAmbientTaint`)**
    - *Promise:* `AnalyzeSource` taints qualified ambient-IO calls, non-literal `getEnv`/`include_str`, and bare calls brought into scope by plain, `_root_.`, multiline, or chained `open` sub-namespaces without false positives from unrelated opens or comments/strings, and combines source traits with execution sites into exact `ExecutesAmbientIO` and `NeedsDirectNoCache` decisions.
    - *Harm if broken:* Modules executing ambient filesystem/process/env I/O get cached or replayed across runs, or pure modules lose cache hits.

13. **I13 — Initializer classification and `addModuleLinter` opaque-init lattice (`TestFormalLeanlexInitLattice`)**
    - *Promise:* `initialize`/`builtin_initialize` is classified pure only for unshadowed, clean-ended `IO.mkRef`/`Std.Mutex.new`/`IO.Mutex.new` (with optional `_root_.`), deterministic only for clean-ended `pure ()` or `addLinter` (never `addModuleLinter`), and fail-closed opaque for `addModuleLinter`, shadowing, bad prefixes/tails, parenthesized forms, and `@[init]`/`attribute [init]`.
    - *Harm if broken:* Opaque module initializers or `addModuleLinter` hooks bypass no-cache isolation, leaking hidden elaboration side effects.

14. **I14 — Client environment sanitization lattice (`TestFormalSanitizeClientEnvLattice`)**
    - *Promise:* `SanitizeClientEnv` keeps explicit opt-in keys (even if secret), drops non-explicit keys matching any secret fragment regardless of case or static references, keeps baseline toolchain keys, `LEAN_FAST_DONOR`, and non-secret referenced keys, and drops unknown host variables and malformed entries.
    - *Harm if broken:* Host secrets leak into worker processes or CAS-sensitive client env keys vanish silently.

15. **I15 — Host-environment isolation and unsafe-key stripping (`TestFormalToolchainEnvIsolationLattice`)**
    - *Promise:* `StripUnsafeToolchainEnv` never leaks `baseEnv` when `clientEnv != nil`, sanitizes `baseEnv` when `clientEnv == nil`, and always strips `LEAN_PATH`, `LEAN_SRC_PATH`, `LEAN_SYSROOT`, `LAKE`, `LAKE_CONFIG`, and all `LEAN_FAST_*` keys (even after explicit opt-in); `envLookup`, `resolveElanHome`, `readDefaultElanToolchain`, and `lookPathInEnv` never fall back to host env when `clientEnv != nil`.
    - *Harm if broken:* Host toolchain overrides or daemon env vars hijack client builds, or internal `LEAN_FAST_*` vars leak to child Lean processes.

## Bounds, assumptions, and what is NOT covered

- **Bounds:** `TestFormalTicketsAdmissionAndQuotas` covers 15 real-flock/real-waiter states across `max_concurrent_checks ∈ {0, 1, 2}`, `max_total_ram_mib ∈ {0, 4}`, and claims `{-1, 0, 1, 2, 4, 5}` (including `Session.TryUpgradeExclusive`); `TestFormalTicketsFIFOOrdering` checks 3 real-goroutine FIFO/drain scenarios; `TestFormalTicketsDeadlineAndCleanup` covers all 6 blocking entry points × 5 exit modes plus released-session rejection; `TestFormalDynamicRamLattice` checks `nextRamEstimate` over `[-2..64]` + large values, `computeDynamicClaimMiB` over `2 × 11 × 11 × 13` tuples (`NaN`/`±Inf` included), 10 decode boundaries, and 9 SQLite transitions; `TestFormalExportDirIsolation` tests 3 `validateInputs` guards, 33 forbidden paths, and 4 disjoint allowed paths on a real git-worktree + symlink fixture.
- **Workspace bounds**
  - I7 enumerates 65,536 four-node cases with four choices (absent/plain/all/meta) for each of six possible edges and all module flags. I8 checks all eight triples of two paths.
  - I9 enumerates 81 timestamp assignments on one chain with synthetic artifacts. I10 writes 27 three-record histories using Git and a linked worktree.
  - I11 checks one root on 27 ordered three-node graphs (absent/plain/all), all module, inspector, proof-printer, and prior promotion masks, and ten change or history cases. The reference follows import paths directly.
  - The workspace checks exclude cycles, concurrent edits, arbitrary file formats, multiple simultaneous ripple roots and Lean execution.
- **Leanlex and toolchain bounds:** I12 checks 60 open-namespace forms × 27 call forms, 9 comment/string/raw-string/guillemet/interpolation boundaries, and 6 × 9 source-trait × execution-site combinations. I13 checks 2 × 6 × 11 × 3 prefix/shadow/head contexts, 2 × 9 × 2 × 4 × 8 × 6 pure-allocator forms, 2 × 15 × 6 × 3 unnamed/linter/`addModuleLinter` forms, and 7 attribute forms. I14 checks 59 keys (all 35 baseline, all 15 secret fragments, donor, unsafe, unknown) × 8 `(inEnv, inRef, inExp)` states. I15 checks 2 × 65 `StripUnsafeToolchainEnv` subsets, 8 × 16 sanitize+strip compositions, 4 `nil`-client host states, and 81 non-nil `clientEnv` states on real temp `settings.toml` and executable fixtures (POSIX). Excludes `ScanHeader` grammar, full `Resolve` sysroot hashing, and `elan` subprocess execution.
- **Assumptions:** Unix `flock`/`O_NOFOLLOW`/`O_CLOEXEC` semantics hold; filesystem symlinks do not race concurrently during validation (post-validation TOCTOU is outside single-process checks); monotonic-enough wall clocks preserve ticket ID order.
- **Not covered:**
  - Open `#75` (`internal/store`): `EnforceBudget` WAL-pinned eviction runaway, orphan `modules/<xx>/<key>` dirs, ghost `modules` rows, and shared-session eviction vs concurrent `check` readers.
  - Open `#76` (`internal/store`): `OpenReadOnly` `immutable=1` torn snapshot under concurrent writes and `-shm` creation on WAL-only DBs.
  - Open `#77` (`internal/runner`, `internal/check`): nested `exec` -> `check` self-deadlock on the same `CacheDir`, detached `setsid` worker descendants holding inherited pipes, and cold worker compilation outside `ModuleTimeout`.
  - Open `#84` (`internal/worker`, `internal/workspace`, `internal/check`): proof-cache gaps for generalized field (dot) notation in tactic proofs and `#print` on imported cached theorems.
  - Deferred packages: `internal/lakefile`, `internal/store`, `internal/worker`, `internal/deps`, `internal/runner`, `internal/fsutil`, `internal/procutil`, `internal/toml`, `cmd/lean-fast`, `internal/tickets/limits.go`, and OS memory watchdog enforcement in `internal/check`.

## Interpreting failures and updating the checks

1. **Read the counterexample:** each failure names the invariant (`I1`–`I15`) and exact state, waiter order, numeric tuple, or path.
2. **Classify:** fix product code for real bugs against `docs/architecture.md` / `abstract/leanfast.go` (never weaken invariants); update both oracle and skill for intentional contract changes; update only the test harness for signature/internal drift.
3. **Prove it fails:** plant a small scratch break in the changed product code, confirm `TestFormal` catches the right invariant, then revert and confirm a clean pass.
4. **Advance the sync commit** only after checks match the new code and pass. If available, run `/maintain-formal-verification-skill` after changes that skipped rechecking.
