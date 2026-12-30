#!/usr/bin/env bash
# Runs the Round 90+ thin-launcher smoke checks and all 15 compiled ir-sdk Rust examples.
# Legacy CLI showcase demos (01..05, 07..09) called retired CLI subcommands removed in R90;
# their full workflows live in the typed ir-sdk examples (01..15) and `custom-ir self-test`.
# Pass --require-all (or REQUIRE_ALL=1) to turn skipped checks into errors.
set -euo pipefail

REQUIRE_ALL="${REQUIRE_ALL:-0}"
for arg in "$@"; do
    case "$arg" in
        --require-all) REQUIRE_ALL=1 ;;
        -h|--help)
            echo "Usage: $0 [--require-all]"
            echo "  --require-all   Fail if any optional check is skipped (same as REQUIRE_ALL=1)."
            exit 0
            ;;
        *)
            echo "error: unknown argument: $arg (expected --require-all or --help)" >&2
            exit 2
            ;;
    esac
done

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="${CUSTOM_IR_BIN:-$ROOT/target/release/custom-ir}"
LINUX_ADAPTER="${CUSTOM_IR_PTRACE_ADAPTER:-$ROOT/target/release/ir-linux-adapter}"
GDB_ADAPTER="${CUSTOM_IR_GDB_ADAPTER:-$ROOT/target/release/ir-gdb-adapter}"
MGBA_ADAPTER="${CUSTOM_IR_MGBA_ADAPTER:-$ROOT/target/release/ir-mgba-adapter}"

if [[ ! -x "$BIN" ]]; then
    echo "custom-ir binary not found at $BIN (set CUSTOM_IR_BIN or build release)" >&2
    exit 1
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/custom-ir-examples.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

PASSED=0
SKIPPED=0

echo "=== Thin Launcher Smoke (index, pseudo JSON v3, self-test) ==="
"$BIN" --version
"$BIN" index elf "$ROOT/tests/fixtures/link/host.elf" --index-out "$TMP/host.index.gz"
"$BIN" pseudo "$ROOT/tests/fixtures/link/host.elf" host_fill --format json >"$TMP/host.pseudo.json"
python3 - "$TMP/host.pseudo.json" <<'PY'
import json, sys
doc = json.load(open(sys.argv[1], encoding="utf-8"))
assert doc["format"] == "custom-ir-pseudo-json" and doc["format_version"] == 3, doc.keys()
assert doc["functions"], "expected functions in pseudo JSON v3"
print("  index + pseudo JSON v3 OK: functions=", len(doc["functions"]))
PY
PASSED=$((PASSED + 1))

"$BIN" self-test compare-ram
set +e
"$BIN" self-test compare-ram --mutate >"$TMP/mutate.txt"
MUT_RC=$?
set -e
if [[ "$MUT_RC" -ne 1 ]]; then
    echo "error: self-test compare-ram --mutate expected exit 1, got $MUT_RC" >&2
    cat "$TMP/mutate.txt" >&2
    exit 1
fi
grep -q "ReplayedCounterexample" "$TMP/mutate.txt"
PASSED=$((PASSED + 1))

if command -v lean >/dev/null 2>&1; then
    "$BIN" self-test export-lean --out "$TMP/add_and_mask.lean" --check
    PASSED=$((PASSED + 1))
else
    "$BIN" self-test export-lean --out "$TMP/add_and_mask.lean"
    echo "  self-test export-lean SKIP kernel check (lean not on PATH)"
    SKIPPED=$((SKIPPED + 1))
fi

if [[ -x "$GDB_ADAPTER" && -x /usr/bin/qemu-x86_64 && -x /usr/bin/cc ]] && command -v cargo >/dev/null 2>&1; then
    env_args=(CUSTOM_IR_GDB_ADAPTER="$GDB_ADAPTER")
    if [[ "$REQUIRE_ALL" -eq 1 ]]; then
        env_args+=(CUSTOM_IR_REQUIRE_LIVE=1)
    fi
    if ! env "${env_args[@]}" cargo test --locked --offline -p ir-sdk --test qemu_patch_live -- --nocapture >"$TMP/qemu.live.txt" 2>&1; then
        cat "$TMP/qemu.live.txt" >&2
        exit 1
    fi
    if ! grep -q "test live_qemu_x86_64_apply_revision_readback_exec_and_revert ... ok" "$TMP/qemu.live.txt"; then
        cat "$TMP/qemu.live.txt" >&2
        echo "error: qemu_patch_live did not report expected test pass" >&2
        exit 1
    fi
    if grep -q "skipping live_qemu_x86_64_apply_revision_readback_exec_and_revert" "$TMP/qemu.live.txt"; then
        cat "$TMP/qemu.live.txt" >&2
        echo "error: qemu_patch_live skipped unexpectedly" >&2
        exit 1
    fi
    echo "  qemu_patch_live OK"
    PASSED=$((PASSED + 1))
else
    echo "  qemu_patch_live SKIP (requires ir-gdb-adapter, /usr/bin/qemu-x86_64, /usr/bin/cc, and cargo)"
    SKIPPED=$((SKIPPED + 1))
fi

# Probe the cross-target toolchain without compiling or running the fixture.
has_x86_64_elf_cc() {
    command -v "${CC:-cc}" >/dev/null 2>&1 && \
        "${CC:-cc}" -x c -march=x86-64 -mssse3 -nostdlib -static -no-pie \
        -Wl,--build-id=none,-e,probe -o "$TMP/utf8-probe" - >/dev/null 2>&1 <<'C'
#if !defined(__x86_64__) || !defined(__ELF__) || !defined(__LP64__)
#error expected x86-64 ELF
#endif
void probe(void) {}
C
}

echo "=== ir-sdk Rust Examples (01..15) ==="
SDK_PASSED=0
SDK_SKIPPED=0
SDK_EXAMPLES=(
    01_inspect_and_annotate
    02_gd_noclip_and_patch_impact
    03_checks_and_isa_safety
    04_simd_and_crc32c_equivalence
    05_concolic_trap_and_patch
    06_lean_export
    07_n64_boot_ranges
    08_live_patch_attestation
    09_emerald_rtc_gameplay
    10_dynamic_materialize
    11_rle_roundtrip_proof
    12_industrial_crc32_proof
    13_live_dynamic_unpacker
    14_overlapping_memmove
    15_simd_utf8_equivalence
)
if command -v cargo >/dev/null 2>&1; then
    sdk_env=()
    if [[ -x "$LINUX_ADAPTER" ]]; then
        sdk_env+=(CUSTOM_IR_PTRACE_ADAPTER="$LINUX_ADAPTER")
    fi
    if [[ -x "$GDB_ADAPTER" ]]; then
        sdk_env+=(CUSTOM_IR_GDB_ADAPTER="$GDB_ADAPTER")
    fi
    if [[ -x "$MGBA_ADAPTER" ]]; then
        sdk_env+=(CUSTOM_IR_MGBA_ADAPTER="$MGBA_ADAPTER")
    fi
    for ex in "${SDK_EXAMPLES[@]}"; do
        if [[ "$ex" == "13_live_dynamic_unpacker" ]] && { [[ ! -x "$LINUX_ADAPTER" ]] || ! command -v "${CC:-cc}" >/dev/null 2>&1; }; then
            echo "  $ex SKIP (requires ir-linux-adapter and compiler for live RW->RX dynamic unpacker)"
            SDK_SKIPPED=$((SDK_SKIPPED + 1))
            continue
        fi
        if [[ "$ex" == "15_simd_utf8_equivalence" ]] && ! has_x86_64_elf_cc; then
            echo "  $ex SKIP (requires an x86-64 ELF compiler with SSSE3 support)"
            SDK_SKIPPED=$((SDK_SKIPPED + 1))
            continue
        fi
        ex_env=("${sdk_env[@]}")
        if [[ "$ex" == "08_live_patch_attestation" && "$REQUIRE_ALL" -eq 1 ]]; then
            ex_env+=(CUSTOM_IR_REQUIRE_LIVE=1)
        fi
        out_file="$TMP/sdk_${ex}.txt"
        env ${ex_env[@]+"${ex_env[@]}"} cargo run --locked --offline --release -p ir-sdk --example "$ex" >"$out_file"
        case "$ex" in
            02_gd_noclip_and_patch_impact)
                if [[ -n "${CUSTOM_IR_GD_EXE:-}" && -n "${CUSTOM_IR_GD_COCOS:-}" ]]; then
                    echo "  $ex OK (synthetic + real GD linked index)"
                else
                    echo "  $ex OK (synthetic only; optional real GD skipped: set CUSTOM_IR_GD_EXE and CUSTOM_IR_GD_COCOS)"
                fi
                SDK_PASSED=$((SDK_PASSED + 1))
                ;;
            05_concolic_trap_and_patch)
                if [[ -n "${CUSTOM_IR_BENCHMARKS_DIR:-}" ]]; then
                    echo "  $ex OK (synthetic + optional benchmark)"
                else
                    echo "  $ex OK (synthetic only; optional benchmark skipped: set CUSTOM_IR_BENCHMARKS_DIR)"
                fi
                SDK_PASSED=$((SDK_PASSED + 1))
                ;;
            06_lean_export)
                if grep -q "SkippedMissingLean" "$out_file"; then
                    echo "  $ex SKIP (export-only; lean not on PATH)"
                    SDK_SKIPPED=$((SDK_SKIPPED + 1))
                elif grep -q "kernel check:[[:space:]]*Checked" "$out_file" \
                    && grep -q "concrete some = 0x0d:[[:space:]]*Checked" "$out_file" \
                    && grep -q "negative some = 0x0e:[[:space:]]*Failed(" "$out_file"; then
                    echo "  $ex OK (Lean kernel verified)"
                    SDK_PASSED=$((SDK_PASSED + 1))
                else
                    cat "$out_file" >&2
                    echo "error: $ex did not report expected Lean kernel results" >&2
                    exit 1
                fi
                ;;
            08_live_patch_attestation)
                if grep -q "linux_diff_ran: true" "$out_file" && grep -q "gdb_session_ran: true" "$out_file"; then
                    echo "  $ex OK (linux diff_exec + mock GDB RSP)"
                    SDK_PASSED=$((SDK_PASSED + 1))
                else
                    echo "  $ex SKIP (build ir-linux-adapter and ir-gdb-adapter for linux diff_exec + mock GDB RSP)"
                    SDK_SKIPPED=$((SDK_SKIPPED + 1))
                fi
                ;;
            09_emerald_rtc_gameplay)
                if grep -q "live_emerald_ran: true" "$out_file"; then
                    echo "  $ex OK (portable contracts + live Emerald replay)"
                    SDK_PASSED=$((SDK_PASSED + 1))
                else
                    echo "  $ex OK (portable contracts only; live Emerald skipped: set POKEEMERALD_DIR, MGBA_BUILD_DIR, and ir-mgba-adapter)"
                    SDK_PASSED=$((SDK_PASSED + 1))
                fi
                ;;
            13_live_dynamic_unpacker)
                if grep -q "13_live_dynamic_unpacker OK:" "$out_file"; then
                    echo "  $ex OK (live RW->RX capture, 2-span FrozenCode, conditional equivalence)"
                    SDK_PASSED=$((SDK_PASSED + 1))
                else
                    cat "$out_file" >&2
                    echo "error: $ex did not report expected live proof output" >&2
                    exit 1
                fi
                ;;
            15_simd_utf8_equivalence)
                if ! grep -q '^15_simd_utf8_equivalence OK:' "$out_file"; then
                    cat "$out_file" >&2
                    echo "error: $ex did not seal the equivalence and verify traces" >&2
                    exit 1
                fi
                echo "  $ex OK (total scalar/SSSE3 induction, standalone finite cert-v2 traces, ten mutants)"
                SDK_PASSED=$((SDK_PASSED + 1))
                ;;
            *)
                echo "  $ex OK"
                SDK_PASSED=$((SDK_PASSED + 1))
                ;;
        esac
    done
else
    echo "  ir-sdk examples SKIP: cargo not on PATH"
    SDK_SKIPPED=${#SDK_EXAMPLES[@]}
fi
SKIPPED=$((SKIPPED + SDK_SKIPPED))

if [[ "$SKIPPED" -eq 0 ]]; then
    echo "All $PASSED launcher/QEMU checks and $SDK_PASSED ir-sdk examples PASSED."
else
    echo "Launcher/QEMU: $PASSED passed; ir-sdk: $SDK_PASSED passed; $SKIPPED skipped (see SKIP messages for prerequisites)."
    if [[ "$REQUIRE_ALL" -eq 1 ]]; then
        echo "error: --require-all / REQUIRE_ALL=1 rejected $SKIPPED skipped check(s)" >&2
        exit 1
    fi
fi
