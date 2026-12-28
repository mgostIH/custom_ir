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
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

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

# The supervisor is our only background job. Bash sets $! as part of launching
# it, so a trap cannot miss the job between launch and a PID assignment.
cancel_build() {
  trap '' INT TERM
  if [[ -n "${!:-}" ]]; then
    kill -TERM "$!" 2>/dev/null || :
    kill -CONT "$!" 2>/dev/null || :
    wait -f "$!" 2>/dev/null || :
  fi
  exit "$1"
}
trap 'cancel_build 130' INT
trap 'cancel_build 143' TERM
RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 CARGO_TARGET_DIR="$BASELINE_TARGET" \
  python3 - cargo build --manifest-path "$WORKTREE/Cargo.toml" --release --locked --offline -p ir-cli --bin custom-ir <<'PY' &
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

# Adopt orphaned workers on Linux: an unreaped zombie keeps its group alive
# even after SIGKILL, and container PID 1 may never reap it.
if sys.platform == "linux":
    import ctypes
    PR_SET_CHILD_SUBREAPER = 36
    if ctypes.CDLL(None).prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0):
        sys.exit("cannot supervise orphaned Cargo workers")

cancelled = 0

def cancel(signum, frame):
    global cancelled
    cancelled = cancelled or signum

signal.signal(signal.SIGINT, cancel)
signal.signal(signal.SIGTERM, cancel)
if cancelled:
    sys.exit(128 + cancelled)
# A signal during Popen is latched until the new session's PGID is known.
cargo = subprocess.Popen(sys.argv[1:], stdin=subprocess.DEVNULL, start_new_session=True)

def signal_group(signum):
    try:
        os.killpg(cargo.pid, signum)
    except ProcessLookupError:
        pass

def group_members(pgid):
    # A worker can leave the group after forking a helper that stays in it.
    if sys.platform != "linux":
        rows = subprocess.check_output(["ps", "-A", "-o", "pid=", "-o", "pgid=", "-o", "stat="], text=True)
        return [int(pid) for pid, group, state in map(str.split, rows.splitlines())
                if int(group) == pgid and int(pid) != pgid and not state.startswith("Z")]
    while True:
        members = []
        reaped = False
        for path in Path("/proc").glob("[0-9]*/stat"):
            pid = int(path.parent.name)
            if pid == pgid:  # Keep the leader unreaped.
                continue
            try:
                text = path.read_text(encoding="latin-1")
            except (FileNotFoundError, ProcessLookupError, PermissionError):
                continue
            after = text[text.rfind(")") + 2:].split()
            state, ppid, pgrp, num_threads = after[0], int(after[1]), int(after[2]), int(after[17])
            if state == "Z" and num_threads <= 1:
                if ppid == os.getpid():
                    try:
                        reaped = os.waitpid(pid, os.WNOHANG)[0] != 0 or reaped
                    except ChildProcessError:
                        pass
            elif pgrp == pgid:
                members.append(pid)
        if members or not reaped:
            return members

deadline = None
exited = False
while True:
    if not exited:
        exited = os.waitid(os.P_PID, cargo.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG) is not None
    if exited and not group_members(cargo.pid):
        break
    if cancelled:
        if deadline is None:
            signal_group(signal.SIGCONT)
            signal_group(signal.SIGTERM)
            deadline = time.monotonic() + 1
        elif time.monotonic() >= deadline:
            signal_group(signal.SIGKILL)
            deadline = float("inf")
    time.sleep(0.025)

# Release the PID only after the last possible group signal.
status = cargo.wait()
if cancelled:
    sys.exit(128 + cancelled)
sys.exit(status if status >= 0 else 128 - status)
PY
wait -f "$!"
trap 'exit 130' INT
trap 'exit 143' TERM

cp "$BASELINE_TARGET/release/custom-ir" "$OUT"
sha256sum "$OUT"
