# lean-fast

`lean-fast` is a tool for checking Lean 4 files faster than the vanilla `lake` command. It is designed for small machines.

**What's "wrong" with `lake`:** When you make a tiny edit in a big file, `lake build` re-checks the whole file, causing time and memory overhead. If you work on multiple git worktrees side by side (for example with multiple agents), each one duplicates gigabytes of dependencies on disk.

`lean-fast` improves reuse across runs and worktrees without skipping kernel checks, linters, or compiler checks (only native C compilation and linking are skipped):

- **Reuse verified theorem proofs.** We use a theorem-level cache instead of only a file-level cache like `lake`, so unchanged theorems in an edited file are reused across runs instead of re-checking the whole file.
- **Share dependencies.** Multiple git worktrees of the same repository share dependencies in the main checkout instead of copying them.
- **Fine-grained dependency fetching.** When you only use a small module from Mathlib, `lean-fast` fetches only that module and what it imports instead of the whole Mathlib, saving disk space.
- **Machine-wide concurrency and memory limits.** Checkers across the machine share one centralized concurrency control (`host.json` or `LEAN_FAST_*` environment variables), keeping total claimed RAM reservations across active checkers under the configured host limit. Each project (`.proof-memory.json`) or `check` run (`--max-ram-mb`) can declare its own per-file memory limit so concurrency control adapts per workload (runtime private RAM termination runs on Linux; on macOS and FreeBSD this limits reservation budgeting only).

## Getting started

`lean-fast` requires Linux x86-64 (`linux/amd64`) with Go 1.26+ and `elan` (ticket and eviction policies execute inside the embedded Rattle-verified x86-64 Linux binary; unsupported platforms are rejected at build time rather than duplicating unverified policy rules). Install the binary with `go install`.

```bash
go install github.com/orbitingflea/lean-fast/cmd/lean-fast@latest
```

To build from a local checkout instead, run `go install ./cmd/lean-fast` from the repository root.

`go install` writes the binary to `$GOBIN` or `$(go env GOPATH)/bin`, usually `~/go/bin`. Make sure that directory is on your `PATH`.

Then run it from any Lean project:

```bash
lean-fast fetch-deps Main.lean
lean-fast check Main.lean
lean-fast check --all
```

`lean-fast check --all` is the checking equivalent of `lake build`, and it still reuses both the module and theorem caches. Pass `--export-olean-dir <dir>` to materialize clean, unstubbed `.olean` (and companion `.olean.*`/`.ir*`) artifacts for external Lean tools without running C compilation or native linking (only written when the entire check passes; never touches `.lake/build`).

## Other commands

`exec` runs a resource-heavy command under a hard OS memory cap (requires Linux with cgroup v2 and a user `systemd` manager; fails closed if unavailable). When host RAM limits are configured (`max_total_ram_mib` or `default_exec_ram_mib`), `exec` defaults to a bounded cap (`min(4096 MiB, max_total_ram_mib)`, override with `--max-ram-mb`) and reserves its cap from the shared host RAM budget alongside concurrent `check` runs. Pass `--exclusive` to drain active checks and run exclusively:

```bash
lean-fast exec --max-ram-mb 2048 -- <command>
```

`status` displays live runs, host limits, and cache size (read-only):

```bash
lean-fast status
```

`clean` frees disk space from verification caches (`--all`) or trims downloaded dependency archives down to at most the given target in MiB (`--trim-dep-cache-mb`, oldest first; add `--dry-run` to preview):

```bash
lean-fast clean --all
lean-fast clean --trim-dep-cache-mb 2048
```

Run `lean-fast help <command>` for all flags. See [abstract/leanfast.go](abstract/leanfast.go) and [docs/architecture.md](docs/architecture.md) for the interface contract and design details.

## License

`lean-fast` is licensed under the Apache License 2.0. See [LICENSE](LICENSE).
