#!/usr/bin/env bash
set -euo pipefail

# Unified Round 56 certification runner.
# - Strict `set -euo pipefail` so piped tee logs can never mask failures.
# - Deterministic Z3 discovery: IR_FUZZ_Z3 -> PATH -> cached uv environments/archives.
# - Configurable RAM target/tmp dirs with RUSTC_WRAPPER="".

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

export RUSTC_WRAPPER=""
export PYTHONDONTWRITEBYTECODE=1
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-/tmp/custom_ir-target}"
export TMPDIR="${TMPDIR:-/tmp/r56-tmp}"
LOG_DIR="${R56_LOG_DIR:-/tmp/r56-cert-logs}"
mkdir -p "$CARGO_TARGET_DIR" "$TMPDIR" "$LOG_DIR"

discover_z3() {
  if [[ -n "${IR_FUZZ_Z3:-}" ]]; then
    if [[ ! -x "$IR_FUZZ_Z3" ]]; then
      echo "IR_FUZZ_Z3=$IR_FUZZ_Z3 is not executable" >&2
      exit 1
    fi
    return 0
  fi
  if command -v z3 >/dev/null 2>&1; then
    IR_FUZZ_Z3="$(command -v z3)"
    export IR_FUZZ_Z3
    return 0
  fi
  local candidate
  for candidate in \
    "${HOME}/.cache/uv/environments-v2"/*/bin/z3 \
    "${HOME}/.cache/uv/archive-v0"/*/bin/z3; do
    if [[ -x "$candidate" ]]; then
      IR_FUZZ_Z3="$candidate"
      export IR_FUZZ_Z3
      return 0
    fi
  done
  echo "error: z3 not found in IR_FUZZ_Z3, PATH, or ~/.cache/uv" >&2
  exit 1
}

run_step() {
  local name="$1"
  shift
  echo "==> [$name] $*"
  "$@" 2>&1 | tee "$LOG_DIR/${name}.log"
}

STAGE="${1:-all}"

case "$STAGE" in
  policy)
    run_step solver_pin ./tools/check_solver_pin.sh
    run_step workspace_policy python3 tools/check_workspace_policy.py
    run_step clippy cargo clippy --locked --offline --workspace --all-targets -- -D warnings
    ;;
  test)
    run_step cargo_test cargo test --locked --offline --workspace --no-fail-fast
    run_step cargo_doc cargo test --locked --offline --workspace --doc
    ;;
  python)
    run_step py_trace python3 -m unittest discover -s tools/trace
    run_step py_contracts python3 -m unittest discover -s contracts/runtime
    run_step py_tools python3 -m unittest discover -s tools
    ;;
  oracles)
    discover_z3
    echo "Using IR_FUZZ_Z3=$IR_FUZZ_Z3"
    run_step fuzz_default cargo test --locked --offline --release -p ir-fuzz --test oracles
    run_step fuzz_deep cargo test --locked --offline --release -p ir-fuzz --test oracles -- --ignored --nocapture
    ;;
  all)
    "$ROOT/tools/cert_r56.sh" policy
    "$ROOT/tools/cert_r56.sh" test
    "$ROOT/tools/cert_r56.sh" python
    "$ROOT/tools/cert_r56.sh" oracles
    ;;
  *)
    echo "usage: $0 [policy|test|python|oracles|all]" >&2
    exit 2
    ;;
esac
