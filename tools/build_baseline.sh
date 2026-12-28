#!/usr/bin/env bash
set -euo pipefail

# Cargo resolves the SAT crates relative to the custom_ir checkout. Give each
# build its own pair of sibling worktrees, including the selected revision's pin.
#
# Usage: tools/build_baseline.sh <git-rev> <output-binary-path>

if [[ $# -ne 2 ]]; then
  echo "usage: $0 <git-rev> <output-binary-path>" >&2
  exit 2
fi

REV="$1"
OUT="$2"
unset CDPATH
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASELINE_TARGET="${CARGO_BASELINE_TARGET_DIR:-/tmp/custom_ir-baseline-target}"
SOLVER="$ROOT/../sat_solver"
# Both git -C and Cargo change working directories before resolving paths.
TMPDIR="$(cd -- "${TMPDIR:-/tmp}" && pwd -P)"
export TMPDIR
PAIR="$(mktemp -d "$TMPDIR/custom_ir-baseline.XXXXXXXX")"
WORKTREE="$PAIR/custom_ir"
cleanup() {
  local status=$?
  trap '' INT TERM
  if [[ -e "$PAIR/sat_solver/.git" ]]; then
    git -C "$SOLVER" worktree remove --force "$PAIR/sat_solver" || status=1
  fi
  if [[ -e "$WORKTREE/.git" ]]; then
    git -C "$ROOT" worktree remove --force "$WORKTREE" || status=1
  fi
  rm -rf -- "$PAIR" || status=1
  exit "$status"
}
cargo_pid=
cancel() {
  trap '' INT TERM
  if [[ -n "$cargo_pid" ]]; then
    kill -s "$1" -- "-$cargo_pid" 2>/dev/null || :
    wait "$cargo_pid" 2>/dev/null || :
  fi
  exit "$2"
}
trap cleanup EXIT
trap 'cancel INT 130' INT
trap 'cancel TERM 143' TERM

COMMIT="$(git -C "$ROOT" rev-parse --verify --end-of-options "$REV^{commit}")"
git -C "$ROOT" worktree add --detach "$WORKTREE" "$COMMIT" >/dev/null
PIN="$(<"$WORKTREE/sat_solver.rev")"
if [[ ! "$PIN" =~ ^[0-9a-f]{40}$ ]] ||
   ! PIN_COMMIT="$(git -C "$SOLVER" rev-parse --verify --quiet --end-of-options "${PIN}^{commit}")" ||
   [[ "$PIN_COMMIT" != "$PIN" ]]; then
  echo "invalid sat_solver.rev at $REV: expected the exact solver commit ID" >&2
  exit 1
fi
git -C "$SOLVER" worktree add --detach "$PAIR/sat_solver" "$PIN" >/dev/null
mkdir -p "$BASELINE_TARGET" "$(dirname "$OUT")"
# Give Cargo and its build workers a separate process group. Bash can
# interrupt wait to forward cancellation before removing either checkout.
set -m
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 CARGO_TARGET_DIR="$BASELINE_TARGET" \
  cargo build --manifest-path "$WORKTREE/Cargo.toml" --release --locked --offline -p ir-cli --bin custom-ir &
cargo_pid=$!
wait "$cargo_pid"
cargo_pid=
set +m
cp "$BASELINE_TARGET/release/custom-ir" "$OUT"
sha256sum "$OUT"
