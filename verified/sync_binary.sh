#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

bazel_flags=()
if [[ -n "${RATTLE_DIR:-}" ]]; then
  bazel_flags+=("--override_module=rattle=${RATTLE_DIR}")
fi

if ! bazel test --jobs=2 "${bazel_flags[@]}" //verified/...; then
  echo "hint: if @rattle cannot be resolved, set RATTLE_DIR=<path-to-rattle>/rattle or add --override_module=rattle=<path>/rattle in user.bazelrc" >&2
  exit 1
fi
bazel build --jobs=2 "${bazel_flags[@]}" //verified/policy_cli:lean_fast_policy

src="bazel-bin/verified/policy_cli/lean_fast_policy"
dst="internal/rattlepolicy/bin/lean_fast_policy_linux_amd64"
manifest="${dst}.sha256"
sources_manifest="${dst}.sources.sha256"

compute_sources_sha256() {
  (
    find .bazelrc .bazelversion MODULE.bazel verified \
      -type f \( -name '*.rt' -o -name '*.antt' -o -name 'BUILD.bazel' -o -name '.bazelrc' -o -name '.bazelversion' -o -name 'MODULE.bazel' \) \
      | LC_ALL=C sort \
      | while IFS= read -r f; do
          sha256sum "$f"
        done
  ) | sha256sum | awk '{print $1}'
}

want_sources="$(compute_sources_sha256)"

if [[ "${1:-}" == "--check" ]]; then
  cmp -s "$src" "$dst" || { echo "mismatch: $dst differs from $src" >&2; exit 1; }
  want="$(sha256sum "$src" | awk '{print $1}')"
  got="$(tr -d '[:space:]' < "$manifest")"
  if [[ "$want" != "$got" ]]; then
    echo "mismatch: $manifest has $got, expected $want" >&2
    exit 1
  fi
  got_sources="$(tr -d '[:space:]' < "$sources_manifest")"
  if [[ "$want_sources" != "$got_sources" ]]; then
    echo "mismatch: $sources_manifest has $got_sources, expected $want_sources" >&2
    exit 1
  fi
  echo "OK: $dst matches Bazel output ($want) and sources ($want_sources)"
  exit 0
fi

mkdir -p "$(dirname "$dst")"
cp -f "$src" "$dst"
chmod 0755 "$dst"
sha256sum "$dst" | awk '{print $1}' > "$manifest"
printf '%s\n' "$want_sources" > "$sources_manifest"
echo "Synced $dst ($(cat "$manifest"), sources $(cat "$sources_manifest"))"
