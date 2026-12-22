#!/usr/bin/env bash
set -euo pipefail

# Build a baseline custom-ir release binary from any git revision in a
# temporary worktree using an isolated CARGO_TARGET_DIR so baseline artifacts
# can never collide with the working tree's target/release/ cache.
#
# Usage: tools/build_baseline.sh <git-rev> <output-binary-path>

if [[ $# -ne 2 ]]; then
  echo "usage: $0 <git-rev> <output-binary-path>" >&2
  exit 2
fi

REV="$1"
OUT="$2"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASELINE_TARGET="${CARGO_BASELINE_TARGET_DIR:-/tmp/custom_ir-baseline-target}"
WORKTREE="$(mktemp -d /tmp/custom_ir-baseline-wt.XXXXXXXX)"
trap 'git -C "$ROOT" worktree remove --force "$WORKTREE" >/dev/null 2>&1 || rm -rf "$WORKTREE"' EXIT

git -C "$ROOT" worktree add --detach "$WORKTREE" "$REV" >/dev/null
mkdir -p "$BASELINE_TARGET" "$(dirname "$OUT")"
RUSTC_WRAPPER="" CARGO_TARGET_DIR="$BASELINE_TARGET" \
  cargo build --manifest-path "$WORKTREE/Cargo.toml" --release --locked --offline -p ir-cli --bin custom-ir
cp "$BASELINE_TARGET/release/custom-ir" "$OUT"
sha256sum "$OUT"
