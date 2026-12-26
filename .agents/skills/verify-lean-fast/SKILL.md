---
name: verify-lean-fast
description: Formally verify lean-fast's ticket admission, FIFO queuing, concurrency/RAM quotas, deadline cleanup, dynamic RAM estimate/claim lattice, and export-directory isolation invariants against the real Go code. Use before merging any change to internal/tickets/tickets.go, internal/check/ram_history.go, or internal/check/validate.go.
---

# Verify lean-fast core invariants

Run exhaustive Go-native state-matrix and input-lattice checks directly against lean-fast's real ticket queue, dynamic RAM history, and export-directory validators (`//go:build formal` in `internal/tickets/formal_tickets_test.go` and `internal/check/formal_check_test.go`). Go-native formal checks run the real `flock` files, SQLite `file_stamps` updates, and filesystem symlinks against independent oracles with no external verifier install.

## Covered code and sync commit

- **Sync commit:** `a3e89f94dbf8b066969fd852a94a50157bec5b36`
- **Covered files and functions:**
  - `internal/tickets/tickets.go`: `AcquireSession`, `AcquireJobSession`, `Session.AcquireCheck`, `Session.TryAcquireCheck`, `Session.AcquireConcurrencySlot`, `Session.TryAcquireConcurrencySlot`, `AcquireCheck`, `AcquireExclusive`, `TryAcquireExclusive`, `Inspect`, `Lease.Release`, `Session.Release`
  - `internal/check/ram_history.go`: `nextRamEstimate`, `computeDynamicClaimMiB`, `decodeRamHistoryJSON`, `recordModuleRamEstimate`, `loadModuleRamEstimate`
  - `internal/check/validate.go`: `validateInputs` (export-dir guards), `validateExportOleanDir`, `validateExportOleanDirWithLayout`, `validateNoLakeOverlap`, `validateNoGitOverlap`, `resolvePathAndSymlinkTargets`, `pathsOverlapWithTargets`, `pathContains`, `pathsOverlap`

Check whether your change touches covered code:

```sh
git diff --name-only a3e89f94dbf8b066969fd852a94a50157bec5b36 -- internal/tickets/tickets.go internal/check/ram_history.go internal/check/validate.go
```

## Run the checks

Requires Go 1.26 or later. From the repository root:

```sh
env -u LEAN_FAST_TOTAL_RAM_MIB -u LEAN_FAST_MAX_CONCURRENT -u LEAN_FAST_CACHE_DISK_MIB -u LEAN_FAST_DYNAMIC_RAM_MULTIPLIER \
  go vet -tags formal ./internal/tickets ./internal/check && \
env -u LEAN_FAST_TOTAL_RAM_MIB -u LEAN_FAST_MAX_CONCURRENT -u LEAN_FAST_CACHE_DISK_MIB -u LEAN_FAST_DYNAMIC_RAM_MULTIPLIER \
  go test -tags formal -race -v -run TestFormal ./internal/tickets ./internal/check
```

Normal `go test ./...` omits these files because they carry `//go:build formal`.

## Properties verified

1. **I1 — Ticket mutual exclusion and session admission (`TestFormalTicketsAdmissionAndQuotas`):**
   - *Promise:* An exclusive lease is granted iff no session, check, or exclusive lease is active and no older exclusive waiter is ahead of the caller; no session or check is granted while an exclusive lease is active; `AcquireSession` and standalone `AcquireCheck` wait behind `exec-wait`, while `AcquireJobSession` and in-session slots proceed past `exec-wait` so active sessions drain without deadlocking.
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

## Bounds, assumptions, and what is NOT covered

- **Bounds:** `TestFormalTicketsAdmissionAndQuotas` covers 12 real-flock/real-waiter states across `max_concurrent_checks ∈ {0, 1, 2}`, `max_total_ram_mib ∈ {0, 4}`, and claims `{-1, 0, 1, 2, 4, 5}`; `TestFormalTicketsFIFOOrdering` checks 3 real-goroutine FIFO/drain scenarios; `TestFormalTicketsDeadlineAndCleanup` covers all 6 blocking entry points × 5 exit modes plus released-session rejection; `TestFormalDynamicRamLattice` checks `nextRamEstimate` over `[-2..64]` + large values, `computeDynamicClaimMiB` over `2 × 11 × 11 × 13` tuples (`NaN`/`±Inf` included), 10 decode boundaries, and 9 SQLite transitions; `TestFormalExportDirIsolation` tests 3 `validateInputs` guards, 33 forbidden paths, and 4 disjoint allowed paths on a real git-worktree + symlink fixture.
- **Assumptions:** Unix `flock`/`O_NOFOLLOW`/`O_CLOEXEC` semantics hold; filesystem symlinks do not race concurrently during validation (post-validation TOCTOU is outside single-process checks); monotonic-enough wall clocks preserve ticket ID order.
- **Not covered:**
  - Open `#75` (`internal/store`): `EnforceBudget` WAL-pinned eviction runaway, orphan `modules/<xx>/<key>` dirs, ghost `modules` rows, and shared-session eviction vs concurrent `check` readers.
  - Open `#76` (`internal/store`): `OpenReadOnly` `immutable=1` torn snapshot under concurrent writes and `-shm` creation on WAL-only DBs.
  - Open `#77` (`internal/runner`, `internal/check`): nested `exec` -> `check` self-deadlock on the same `CacheDir`, detached `setsid` worker descendants holding inherited pipes, and cold worker compilation outside `ModuleTimeout`.
  - Open `#84` (`internal/worker`, `internal/workspace`, `internal/check`): proof-cache gaps for generalized field (dot) notation in tactic proofs and `#print` on imported cached theorems.
  - Deferred packages: `internal/workspace`, `internal/leanlex`, `internal/toolchain`, `internal/lakefile`, `internal/store`, `internal/worker`, `internal/deps`, `internal/runner`, `internal/fsutil`, `internal/procutil`, `internal/toml`, `cmd/lean-fast`, `internal/tickets/limits.go`, and OS memory watchdog enforcement in `internal/check`.

## Interpreting failures and updating the checks

1. **Read the counterexample:** each failure names the invariant (`I1`–`I6`) and exact state, waiter order, numeric tuple, or path.
2. **Classify:** fix product code for real bugs against `docs/architecture.md` / `abstract/leanfast.go` (never weaken invariants); update both oracle and skill for intentional contract changes; update only the test harness for signature/internal drift.
3. **Prove it fails:** plant a small scratch break in the changed product code, confirm `TestFormal` catches the right invariant, then revert and confirm a clean pass.
4. **Advance the sync commit** only after checks match the new code and pass. If available, run `/maintain-formal-verification-skill` after changes that skipped rechecking.
