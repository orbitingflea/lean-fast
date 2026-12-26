---
name: verify-lean-fast
description: Formally verify lean-fast's ticket queue mutual exclusion and RAM/concurrency conservation, module CAS key and import visibility lattice, reverse-dependency ripple soundness, ambient I/O taint propagation, binary .olean header decoding, workspace/export/env containment, diagnostic failure gate and donor eligibility, fail-closed exec pre-flight, store path containment, dependency cache trimming, and read-only status/dry-run contracts against the real Go code. Use before merging any change to leanfast.go, internal/tickets/tickets.go, internal/tickets/limits.go, internal/workspace/cas.go, internal/workspace/baseline.go, internal/workspace/plan.go, internal/workspace/olean_imports.go, internal/workspace/project_config.go, internal/leanlex/analyze.go, internal/check/validate.go, internal/check/export.go, internal/check/cas.go, internal/check/limits.go, internal/check/ram_history.go, internal/toolchain/env.go, internal/runner/runner.go, internal/store/paths.go, or internal/deps/depcache.go.
---

# Verify lean-fast core invariants

Run exhaustive Go-native state-space and input-lattice checks directly against `lean-fast`'s real Go functions (`//go:build formal` in `formal_api_test.go`, `internal/tickets/formal_tickets_test.go`, `internal/workspace/formal_workspace_test.go`, `internal/check/formal_check_test.go`, `internal/runner/formal_runner_test.go`, `internal/store/formal_paths_test.go`, and `internal/deps/formal_depcache_test.go`).

## Covered code and sync commit

- **Sync commit:** `a3e89f94dbf8b066969fd852a94a50157bec5b36`
- **Covered files and functions:**
  - `leanfast.go`: `Check`, `Exec`, `FetchDeps`, `Status`, `Clean`, `validateConfig`, `rejectNestedExec`
  - `internal/tickets/tickets.go`: `AcquireSession`, `Session.TryAcquireCheck`, `Session.TryAcquireConcurrencySlot`, `AcquireCheck`, `TryAcquireExclusive`, `Inspect`, `Lease.Release`, `Session.Release`, `scanTickets`
  - `internal/tickets/limits.go`: `LoadHostConfig`, `LoadHostLimits`, `parseNonNegInt`, `parseDynamicMultiplier`, `readHostJSON`
  - `internal/workspace/cas.go`: `ComputeModuleCASKeyForModule`, `MatchCASArtifactWithExactKey`, `MatchCASArtifactWithKey`, `IsCompatibleStrongerModuleCASKey`, `BuildLocalArtsForModule`, `computeImportAccess`, `EffectiveUpstreamExportHash`, `metaMatchesModule`, `SaveFastModuleMeta`, `loadFastModuleMeta`
  - `internal/workspace/baseline.go`: `NextRippleTargets`, `WorkspaceReverseDeps` reverse-import and private/axiom access indexing
  - `internal/workspace/plan.go`: `levelModuleGraph`, `propagateRuntimeIR`, `propagateAmbientTaint`
  - `internal/workspace/olean_imports.go`: `readOleanImports`, `decodeModuleImports`, `readName`, `ptrOffset`, `hasSafeModuleSegments`
  - `internal/workspace/project_config.go`: `LoadProjectConfig`
  - `internal/leanlex/analyze.go`: `AnalyzeSource`, `HasUnkeyedAmbientIO`, `HasAmbientSource`, `ExecutesAmbientIO`, `NeedsDirectNoCache`
  - `internal/check/validate.go`: `validateInputs`, `validateExportOleanDir`, `validateExportOleanDirWithLayout`, `resolvePathInsideProject`, `validateDirNoEscapingSymlinks`, `buildClientEnv`, `buildWorkerEnv`
  - `internal/check/export.go`: `exportResolvedArtifacts`, `prevalidateExportDestination`, `ensureExportRootDir`, `mkdirAllNoSymlinks`, `pruneStaleExportArtifacts`
  - `internal/check/cas.go`: `hasFailureGate`, `donorTracker`, `donorModuleEligible`, `donorMustElaborateWithTracker`, `donorMustElaborate`
  - `internal/check/limits.go`: `resolveRamBudget`, `checkClaimAgainstHostTotal`
  - `internal/check/ram_history.go`: `computeDynamicClaimMiB`, `nextRamEstimate`, `recordModuleRamEstimate`, `loadModuleRamEstimate`
  - `internal/toolchain/env.go`: `SanitizeClientEnv`, `StripUnsafeToolchainEnv`, `isSecretEnvKey`
  - `internal/runner/runner.go`: `Run`, `validateInputs`, `resolveExecutable`, `buildChildEnv`, `isSentinelActive`, `isValidScopeUnit`, `mapLockError`
  - `internal/store/paths.go`: `validateKey`, `validateWorktreeKey`, `validateRelDir`, `resolveSubpath`, `ensureNoSymlinkUnder`, `parseTempOwnerPID`
  - `internal/deps/depcache.go`: `isDepCacheArchive`, `resolveDepCacheDir`, `DepCacheDiskMiB`, `TrimDepCache`

Check whether your change touches covered code:

```sh
git diff --name-only a3e89f94dbf8b066969fd852a94a50157bec5b36 -- leanfast.go internal/tickets/tickets.go internal/tickets/limits.go internal/workspace/cas.go internal/workspace/baseline.go internal/workspace/plan.go internal/workspace/olean_imports.go internal/workspace/project_config.go internal/leanlex/analyze.go internal/check/validate.go internal/check/export.go internal/check/cas.go internal/check/limits.go internal/check/ram_history.go internal/toolchain/env.go internal/runner/runner.go internal/store/paths.go internal/deps/depcache.go
```

## Run the checks

Requires only Go 1.26 or later (no external verifier install). From the repository root:

```sh
go vet -tags formal ./... && go test -tags formal -race -v -run TestFormal ./...
```

Normal `go test ./...` omits these files because they carry `//go:build formal`.

## Properties verified

1. **I1 — Ticket queue mutual exclusion, RAM/concurrency conservation, deadlock freedom, and host config lattice (`TestFormalTicketsStateMachine`, `TestFormalHostConfigLattice`):**
   - *Promise:* An exclusive lease never overlaps any active session or check lease; active checks never exceed `max_concurrent_checks` and total reserved RAM never exceeds `max_total_ram_mib`; claims above `max_total_ram_mib` fail fast with non-retryable `total_ram_exceeded` rather than clamping; queued `exec-wait` blocks new sessions and standalone checks while allowing already-active sessions to acquire their remaining per-file slots without deadlock; `Inspect` reports exact live reservations without mutating disk; stale unlocked tickets from dead processes are ignored by `Inspect` and reaped on acquire; `host.json` strictly overrides environment variables and rejects malformed/out-of-range values without creating missing directories.
   - *Harm if broken:* Concurrent `clean` or `exec` corrupts active checks, machine RAM oversubscribes, active checks deadlock against queued `exec`, or invalid host limits silently widen resource bounds.

2. **I2 — Module CAS key soundness, stronger-key monotonicity, and import visibility lattice (`TestFormalModuleCASAndVisibilityLattice`):**
   - *Promise:* Under Lean 4's module visibility lattice, a `module` consumer never receives `.olean.private` without a directed `import all` path, `levelModuleGraph`'s bitset DP agrees with `computeImportAccess`, and `propagateRuntimeIR` marks `NeedsRuntimeIR` whenever `BuildLocalArtsForModule` requires IR; a stored CAS bundle satisfies a query via exact or stronger-key lookup if and only if its `(NeedsRuntimeIR, NeedsBackendCompile, RequireUnstubbed)` flags dominate the query pointwise and it is unstubbed when required; every soundness-relevant input alters the `LFMODCAS6` key, direct-import ordering is canonicalized, volatile buffers never hit CAS, and tampered `.fastmeta` files are rejected.
   - *Harm if broken:* Private module internals leak across plain imports, stubbed or IR-missing cache entries satisfy stricter checks, or stale CAS hits mask real type or axiom errors.

3. **I3 — Reverse-dependency ripple soundness and minimalism (`TestFormalRippleSoundness`):**
   - *Promise:* `NextRippleTargets` promotes direct public importers when public exports change, transitive `import all` and non-`module` importers when private exports change, transitive axiom inspectors when `AxiomDigest` changes, and downstream modules whose recorded baseline is stale relative to the current wave; it skips unchanged modules without scanning the workspace reverse-dep graph and never re-emits `alreadyPromoted` modules.
   - *Harm if broken:* Downstream breakages or newly introduced `sorry`/axioms go undetected across reverse dependencies, or multi-wave ripples loop indefinitely.

4. **I4 — Ambient I/O taint propagation, fail-closed caching, and `.proof-memory.json` validation (`TestFormalAmbientTaintPropagation`):**
   - *Promise:* `leanlex.AnalyzeSource` ignores tokens inside comments and plain/raw string literals while catching interpolated string expressions; `propagateAmbientTaint` forces `NeedsFailClosedNoCache` and `NeedsExclusiveWorker` for direct ambient execution, opaque initializers, shadowed pure-init allocators, and ambient-IO metaprograms while keeping pure runtime `def : IO` cacheable when unexecuted at elaboration time; axiom inspectors force `RequireUnstubbed` on transitive dependencies; `LoadProjectConfig` enforces directory priority, rejects unknown/trailing fields and `max_private_mb < 64`.
   - *Harm if broken:* Non-deterministic compile-time I/O poisons shared caches, `#print axioms` observes stubbed theorems, or malformed `.proof-memory.json` files set unsafe memory caps.

5. **I5 — Binary `.olean` (v2/v4) header parser safety (`TestFormalOleanParserSafety`):**
   - *Promise:* `readOleanImports` decodes exact deduplicated imports from valid v2 and empty-trailer v4 `.olean` images, treats non-`olean` stubs as `(nil, false, nil)`, and fails closed with an error (without panicking or unbounded allocation) on every truncated, wrong-version, mismatched-size, non-empty-v4-trailer, out-of-bounds/overflowing-pointer, cyclic-name, oversized-array, or invalid-string binary; `hasSafeModuleSegments` rejects empty, traversal, separator, and NUL segments.
   - *Harm if broken:* Corrupt or adversarial external `.olean` files crash checks or produce under-hashed external dependency digests.

6. **I6 — Workspace, `ExportOleanDir`, symlink, and environment containment (`TestFormalPathAndExportBoundaries`, `TestFormalEnvIsolation`):**
   - *Promise:* `validateInputs` rejects negative/overflowing limits, NUL bytes, escaping relative/absolute/symlinked targets, and incompatible flag combinations; `validateExportOleanDir` and `validateExportOleanDirWithLayout` reject `ExportOleanDir` overlapping `ProjectDir`, `.lake`, `.git`, `CacheDir`, `SharedDepsDir`, donor checkouts/builds, toolchain sysroots, dependency search paths, non-root source dirs, or symlinks; `exportResolvedArtifacts` never exports stubbed artifacts, refuses symlinked subdirectories before writing, and prunes only stale `.olean*`/`.ir*` artifacts when `pruneStale` is set; `SanitizeClientEnv` and `buildWorkerEnv` block secret env fragments unless explicitly forwarded, strip unsafe toolchain overrides (`LEAN_PATH`, `LEAN_SRC_PATH`, `LEAN_SYSROOT`, `LAKE`, `LAKE_CONFIG`, `LEAN_FAST_*`), and force `LAKE_CACHE_DIR=""`.
   - *Harm if broken:* Checks read outside the repository, pollute `.lake/build`, `.git`, or shared donor trees with artifacts, export stubbed `.olean` files, or leak credentials and ambient toolchain paths into worker subprocesses.

7. **I7 — Diagnostic failure gate, donor-link eligibility, and RAM budget/sizing invariants (`TestFormalFailureGateAndDonorEligibility`, `TestFormalRamBudgetAndDynamicSizing`):**
   - *Promise:* `hasFailureGate` fails if and only if worker execution failed, an error diagnostic exists, `FailOnWarning` sees a warning, or `DenySorry` sees any sorry count/decl/diagnostic; `donorMustElaborateWithTracker` matches reference `donorMustElaborate` and refuses donor reuse when unstubbed/sorry/backend/trace/dep-validity guards fail; `resolveRamBudget` enforces `req.MaxRamPerFileMiB > .proof-memory.json > host.max_total_ram_mib` and fails fast on `total_ram_exceeded` without clamping; `computeDynamicClaimMiB` stays within `[256 MiB, fixedCap]` when shrinking and never exceeds `fixedCap`; `recordModuleRamEstimate` rises immediately on higher peaks and never decays a higher estimate on RAM-killed incomplete runs.
   - *Harm if broken:* Checks report false passes on warnings or `sorry`, reuse stale or stubbed donor artifacts, silently clamp memory limits, or shrink RAM claims into repeated OOM loops.

8. **I8 — Fail-closed `exec` pre-flight, recursion sentinel, and scope-unit validation (`TestFormalRunnerFailClosed`):**
   - *Promise:* `runner.Run` fails closed before acquiring any exclusive lock on recursive `LEAN_FAST_IN_EXEC`, invalid inputs, RAM above the host ceiling, missing (`127`) or non-executable (`126`) commands, canceled/expired contexts, and missing hard memory-cap support (`memory_cap_missing`); `buildChildEnv` forces `LEAN_FAST_IN_EXEC=1` even if `ExtraEnv` tries to clear it; `isValidScopeUnit` rejects glob, flag, traversal, and malformed unit names; `mapLockError` preserves typed failure kinds and exit codes.
   - *Harm if broken:* Nested `exec` deadlocks on exclusive cache locks, unsupported hosts run uncapped commands silently, or malformed unit names reach `systemctl`.

9. **I9 — Store path containment, dependency archive trim safety, and read-only `Status`/`Clean --dry-run` contracts (`TestFormalStorePathContainment`, `TestFormalDepCacheTrimInvariants`, `TestFormalReadOnlyAndTopLevelContracts`):**
   - *Promise:* `internal/store/paths.go` rejects traversal, absolute, backslash, NUL, and symlinked module/worktree paths and validates strict temp-dir PID naming; `TrimDepCache` deletes only `.ltar`/`.ltar.hash`/`.ltar.*.part` archives oldest-mtime first (path tie-break), deduplicates hardlinked inodes, preserves `leantar-*` helpers, dotfiles, and symlinks, and matches `DryRun` counts without modifying disk on `DryRun`; top-level `Status` and `Clean(DryRun)` create zero files/dirs on absent paths and succeed on quiescent `0500` read-only cache trees; all five public entrypoints fail fast with `invalid_input` on nil context, negative `MaxQueueWait`, or NUL config paths.
   - *Harm if broken:* Cache cleanup deletes outside the cache tree or removes `leantar` helpers, or read-only inspection mutates cache directories.

## Bounds, assumptions, and what is NOT covered

- **Bounds:**
  - `TestFormalTicketsStateMachine`: exhaustive BFS over all 104 reachable states and 944 real `flock` transitions with `max_total_ram_mib=4`, `max_concurrent_checks=2`, up to 2 sessions, check claims `{0, 2, 4, 5}`, active exclusive lease, and `{exec-wait, wait, slot-wait}` queues, plus stale-ticket reaping and released-session rejection.
  - `TestFormalHostConfigLattice`: exhaustive 256-case `host.json` × env precedence lattice plus 17 malformed JSON, 6 boundary multiplier, and 10 invalid env cases.
  - `TestFormalModuleCASAndVisibilityLattice`: 512 exhaustive 3-node visibility graphs + diamond join, all 64 `(stored × query)` strength-flag pairs, 15 single-dimension CAS sensitivity mutations, volatile rejection, and 4 tampered `.fastmeta` payloads.
  - `TestFormalRippleSoundness`: 48 exhaustive combinations of `(pubChg, privChg, axChg, coldSelf, staleDown)` on a 6-node mixed `module`/non-`module`/`import all`/axiom-inspector graph, plus `alreadyPromoted` termination.
  - `TestFormalAmbientTaintPropagation`: 168 exhaustive `(14 dep traits × 6 consumer sites × 2 requireUnstubbed)` propagation pairs, comment/string/interpolated masking cases, and 10 `.proof-memory.json` lattice cases.
  - `TestFormalOleanParserSafety`: 6 valid v2/v4 images, 3 non-`olean` stubs, 21 corrupt/adversarial `olean` binaries, and 9 module-segment safety cases.
  - `TestFormalPathAndExportBoundaries` & `TestFormalEnvIsolation`: 26 invalid-input cases, 24 forbidden `ExportOleanDir` overlaps, 2×2 stubbed-export matrix, symlink refusal, `pruneStale` isolation, 30 secret env fragments, and 8 unsafe toolchain overrides.
  - `TestFormalFailureGateAndDonorEligibility` & `TestFormalRamBudgetAndDynamicSizing`: all 512 `hasFailureGate` tuples, 8,192 donor-eligibility & tracker-equivalence cases, 24 RAM budget precedence combinations, 350 dynamic-sizing grid points, and SQLite RAM-history non-decay persistence.
  - `TestFormalRunnerFailClosed`: 20 pre-flight fail-closed cases (with mocked `MemoryCapProbe`, never invoking real `systemd`/`systemctl`), sentinel immutability, 16 scope-unit inputs, and 7 lock-error mappings.
  - `TestFormalStorePathContainment`, `TestFormalDepCacheTrimInvariants`, & `TestFormalReadOnlyAndTopLevelContracts`: 38 store path/PID cases, 15 archive-name classifications, 16 dep-cache precedence masks, real hardlink/mtime/DryRun trim parity, and read-only `0500`/absent cache checks across all 5 top-level APIs.
- **External assumptions:**
  - **E1 (Kernel & filesystem):** Advisory `flock` locks are released by the OS kernel when a holding process exits or is killed; `os.Rename` within one directory is atomic.
  - **E2 (Cryptography):** SHA-256 is collision-resistant for source, toolchain, external-import, and `LFMODCAS6` digests.
  - **E3 (OS memory enforcement):** On Linux, `systemd-run --user --scope` enforces `MemoryMax` accurately when the memory-cap probe succeeds, and `RssAnon` reflects private worker memory.
  - **E4 (Lean 4 runtime):** Lean's kernel typechecker, linters, and `.olean` serializer honor the visibility and artifact boundaries supplied by `lean-fast`.
- **Not covered / known open issues:**
  - **Open issue #75 (`internal/store/evict.go`, `internal/store/ops.go`):** `EnforceBudget` WAL-pinned eviction runaway when `walCheckpointTruncate` sees `busy == 1`, unregistered orphan `modules/<xx>/<key>` dirs, ghost `modules` rows after concurrent eviction, and shared-session eviction racing concurrent `check` readers are known open defects and are intentionally not papered over by weak invariants.
  - **Open issue #76 (`internal/store/store.go`):** `OpenReadOnly` `immutable=1` TOCTOU torn snapshots against live concurrent writers and 32 KiB `-shm` creation when `-wal` exists without `-shm` are known open defects; `TestFormalReadOnlyAndTopLevelContracts` verifies quiescent read-only `0500` trees only.
  - **Open issue #77 (`internal/check`, `internal/worker`):** Nested `exec -> check` on the same `CacheDir` waiting until queue/timeout expiry, detached (`setsid`) worker descendants holding inherited stdout/stderr pipes past `ModuleTimeout`, and cold worker compilation running outside `ModuleTimeout` are known open behavioral tradeoffs.
  - **Open issue #84 (`internal/worker/src/Worker/Hashing.lean`, `internal/workspace`, `internal/check`):** Proof-cache soundness edge cases for generalized field (dot) notation in tactic proofs and `#print` on imported stubbed theorems remain open; Lean-side worker elaboration (`Worker/*.lean`) is outside these Go-only formal checks.
  - **Real `systemd` / `systemctl` execution:** `TestFormalRunnerFailClosed` uses a mock `MemoryCapProbe` and never launches or kills real `systemd` scopes. Never fault-test kill guards against real `systemd` or `systemctl`.

## Interpreting failures and updating the checks

1. **Read the counterexample.** Each failing test prints the violated invariant (`I1`–`I9`) and either the shortest BFS transition trace (`A -> B -> C`) or the exact failing input tuple.
2. **Tell a real bug from an intended change or drift:**
   - **Real bug:** The counterexample can happen in production and breaks a contract documented in `abstract/leanfast.go`, `README.md`, or `docs/architecture.md`. Fix the product code; never weaken a property to make a bug pass.
   - **Intended contract change:** The commit intentionally changes a documented contract. Update the corresponding invariant assertion and its description in this skill.
   - **Harness drift:** A covered function changed signature or moved without breaking the contract. Update the matching `formal_*_test.go` file to match the real code.
3. **Prove the updated check can still fail.** Introduce a small scratch break in product code (such as removing a guard you touched), run `go test -tags formal -race -v -run TestFormal ./...`, confirm it fails on the right invariant, then revert the scratch break and confirm a clean pass.
4. **Move the sync commit forward** only after confirming the checks describe the new code and pass cleanly. After changes that touched covered files without rechecking them, diff from the sync commit, review each changed function against its invariant above, update the checks as needed, and advance the sync commit once they pass.
