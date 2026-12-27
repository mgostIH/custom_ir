#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Run all 9 zero-copyright showcase demos and all 10 ir-sdk Rust examples.
set -euo pipefail

REQUIRE_ALL="${REQUIRE_ALL:-0}"
for arg in "$@"; do
    case "$arg" in
        --require-all) REQUIRE_ALL=1 ;;
        --help|-h)
            echo "usage: $0 [--require-all] (or REQUIRE_ALL=1)"
            exit 0
            ;;
        *)
            echo "unknown argument: $arg" >&2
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

echo "=== Demo 01: Incremental RE (import-c + apply-batch + undo + pseudo-json) ==="
cc -O2 -no-pie -g0 "$ROOT/examples/01_incremental_re/demo.c" -o "$TMP/demo01.elf"
"$BIN" elf "$TMP/demo01.elf" --index-all --index-out "$TMP/demo01.index.gz"
"$BIN" overlay init --elf "$TMP/demo01.elf" --output "$TMP/demo01.overlay.json"
"$BIN" overlay import-c --header "$ROOT/examples/01_incremental_re/types.h" \
    --overlay "$TMP/demo01.overlay.json" --elf "$TMP/demo01.elf"
cat >"$TMP/batch01.json" <<'JSON'
{
  "format_version": 1,
  "ops": [
    {"op": "set-enum", "name": "DemoMode", "def": {"width": 32, "members": {"0": {"value": "MODE_OFF", "provenance": "analyst"}, "1": {"value": "MODE_ON", "provenance": "analyst"}}}}
  ]
}
JSON
"$BIN" overlay apply-batch --batch "$TMP/batch01.json" --overlay "$TMP/demo01.overlay.json" --elf "$TMP/demo01.elf" >/dev/null
"$BIN" overlay undo --overlay "$TMP/demo01.overlay.json" >/dev/null
"$BIN" elf "$TMP/demo01.elf" --symbol sum_items --overlay "$TMP/demo01.overlay.json" --format pseudo-json >"$TMP/demo01.pseudo.json"
python3 -c '
import json, sys
doc = json.load(open(sys.argv[1]))
assert doc["format"] == "custom-ir-pseudo-json" and doc["format_version"] == 1, doc.keys()
assert doc["functions"] and doc["functions"][0]["accounting_verified"] is True
assert doc["functions"][0]["blocks"], "expected blocks in pseudo-json"
print("  demo01 OK: format_version=1 blocks=", len(doc["functions"][0]["blocks"]))
' "$TMP/demo01.pseudo.json"
PASSED=$((PASSED + 1))

echo "=== Demo 02: MBA Verification (SMT PROVED + mutant counterexample) ==="
cc -O1 -no-pie -g0 "$ROOT/examples/02_mba_verify/demo.c" -o "$TMP/demo02.elf"
cat >"$TMP/spec_ok.ir" <<'IR'
fn @spec(%x: bv64, %y: bv64) -> bv64 {
bb0:
  %s: bv64 = add %x, %y
  ret %s
}
IR
cat >"$TMP/spec_bad.ir" <<'IR'
fn @spec(%x: bv64, %y: bv64) -> bv64 {
bb0:
  %s: bv64 = add %x, %y
  %b: bv64 = xor %s, 1:bv64
  ret %b
}
IR
cat >"$TMP/contract02.json" <<'JSON'
{
  "registers": [
    {"id": "rdi", "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}},
    {"id": "rsi", "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}},
    {"id": "rsp", "init": {"fixed": "0x6ffffff8:bv64"}}
  ],
  "regions": [
    {"base": "0x6ffff000", "kind": "ram", "bytes": [{"fill": {"count": 4096, "value": 0, "free": "0x00"}}]}
  ],
  "binary_args": [],
  "spec_args": [{"register": "rdi"}, {"register": "rsi"}],
  "outputs": [{"binary": {"register": "rax"}, "spec": {"return": 0}}],
  "preserved": [],
  "binary_exit": "machine_return",
  "binary_bus": "flat",
  "spec_bus": "flat"
}
JSON
"$BIN" verify --elf "$TMP/demo02.elf" --symbol mba_add --spec "$TMP/spec_ok.ir" --contract "$TMP/contract02.json" --sat --format text >"$TMP/demo02.ok.txt"
grep -q "PROVED" "$TMP/demo02.ok.txt"
set +e
"$BIN" verify --elf "$TMP/demo02.elf" --symbol mba_add --spec "$TMP/spec_bad.ir" --contract "$TMP/contract02.json" --sat --format text >"$TMP/demo02.bad.txt"
BAD_RC=$?
set -e
if [[ "$BAD_RC" -eq 0 ]]; then
    echo "expected mutant spec to fail verification" >&2
    exit 1
fi
grep -qi "counterexample" "$TMP/demo02.bad.txt"
echo "  demo02 OK: PROVED + mutant counterexample (rc=$BAD_RC)"
PASSED=$((PASSED + 1))

echo "=== Demo 03: Compositional Receipts (verify helper -> eliminate in caller -> pseudo-json) ==="
cc -O2 -fno-omit-frame-pointer -no-pie -g0 "$ROOT/examples/03_compositional_receipts/demo.c" -o "$TMP/demo03.elf"
cat >"$TMP/helper03.ir" <<'IR'
fn @spec(%x: bv64) -> bv64 {
bb0:
  %d: bv64 = shl %x, 1:bv64
  %r: bv64 = add %d, 1:bv64
  ret %r
}
IR
cat >"$TMP/caller03.ir" <<'IR'
fn @spec(%x: bv64) -> bv64 {
bb0:
  %q: bv64 = shl %x, 2:bv64
  %r: bv64 = add %q, 4:bv64
  ret %r
}
IR
cat >"$TMP/contract03.json" <<'JSON'
{
  "registers": [
    {"id": "rdi", "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}}
  ],
  "regions": [],
  "binary_args": [],
  "spec_args": [{"register": "rdi"}],
  "outputs": [{"binary": {"register": "rax"}, "spec": {"return": 0}}],
  "preserved": [],
  "binary_exit": "return",
  "binary_bus": "flat",
  "spec_bus": "flat"
}
JSON
cat >"$TMP/contract03_caller.json" <<'JSON'
{
  "registers": [
    {"id": "rdi", "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}},
    {"id": "rsp", "init": {"fixed": "0x6ffffff8:bv64"}},
    {"id": "rax", "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}},
    {"id": "rbp", "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}}
  ],
  "regions": [
    {"base": {"entry_sp": -32}, "kind": "ram", "bytes": [{"fill": {"count": 32, "value": 0, "free": 255}}]}
  ],
  "binary_args": [],
  "spec_args": [{"register": "rdi"}],
  "outputs": [{"binary": {"register": "rax"}, "spec": {"return": 0}}],
  "preserved": ["rbp"],
  "binary_exit": "return",
  "binary_bus": "flat",
  "spec_bus": "flat"
}
JSON
"$BIN" verify --elf "$TMP/demo03.elf" --symbol double_plus_one --spec "$TMP/helper03.ir" \
    --contract "$TMP/contract03.json" --sat --require exact-total \
    --export-summary "$TMP/receipts03" --format json >"$TMP/demo03.helper.json"
"$BIN" verify --elf "$TMP/demo03.elf" --symbol caller --spec "$TMP/caller03.ir" \
    --contract "$TMP/contract03_caller.json" --sat --require exact-total \
    --callee-summary "$TMP/receipts03" --export-summary "$TMP/receipts03_caller" \
    --format json >"$TMP/demo03.caller.json"
"$BIN" elf "$TMP/demo03.elf" --symbol caller --receipts "$TMP/receipts03_caller" --format pseudo-json >"$TMP/demo03.json"
python3 -c '
import json, sys
helper = json.load(open(sys.argv[1]))
caller = json.load(open(sys.argv[2]))
pseudo = json.load(open(sys.argv[3]))
assert helper["verdict"] == "proved_equivalent", helper
assert caller["verdict"] == "proved_equivalent", caller
tel = caller["telemetry"]
assert tel["eliminated_callee_activations"] >= 2, tel
assert len(tel["eliminated_sites"]) >= 2, tel
assert pseudo["format"] == "custom-ir-pseudo-json" and pseudo["format_version"] == 1
caller_entry = tel["eliminated_sites"][0]["caller"]
expected_entry = f"{caller_entry['"'"'addr'"'"']}/ctx{caller_entry['"'"'context'"'"']}"
matches = [f for f in pseudo["functions"] if f["entry"] == expected_entry]
assert len(matches) == 1, [f["entry"] for f in pseudo["functions"]]
fn = matches[0]
assert fn["accounting_verified"] is True, fn
anns = fn["site_receipt_annotations"]
distinct = {(a["call_block"], a["invocation"]) for a in anns}
assert len(distinct) >= 2, anns
blocks_by_id = {b["id"]: b for b in fn["blocks"]}
assert all(blocks_by_id[a["call_block"]]["term"]["receipt_annotations"] for a in anns), anns
print("  demo03 OK: helper PROVED, caller eliminated=", tel["eliminated_callee_activations"], "sites=", len(distinct))
' "$TMP/demo03.helper.json" "$TMP/demo03.caller.json" "$TMP/demo03.json"
PASSED=$((PASSED + 1))

echo "=== Demo 04: Live Dynamic Loop (ir-linux-adapter probe -> trace-audit) ==="
cc -O0 -no-pie -g0 "$ROOT/examples/04_live_dynamic_loop/demo.c" -o "$TMP/demo04.elf"
"$BIN" elf "$TMP/demo04.elf" --index-all --index-out "$TMP/demo04.index.gz"
if [[ -x "$LINUX_ADAPTER" ]]; then
    "$BIN" runtime probe --elf "$TMP/demo04.elf" --index "$TMP/demo04.index.gz" \
        --plan-open --trace-out "$TMP/demo04.trace.json" --adapter "$LINUX_ADAPTER" \
        --format json -- 1 >"$TMP/demo04.probe.json"
    "$BIN" trace-audit "$TMP/demo04.index.gz" "$TMP/demo04.trace.json" >"$TMP/demo04.audit.txt"
    echo "  demo04 OK: live ptrace probe + trace-audit clean"
    PASSED=$((PASSED + 1))
else
    echo "  demo04 SKIP: $LINUX_ADAPTER not built"
    SKIPPED=$((SKIPPED + 1))
fi

echo "=== Demo 05: Universal GDB Remote Loop (qemu-x86_64 -g -> ir-gdb-adapter) ==="
wait_for_listen_port() {
    local port="$1"
    local qemu_pid="$2"
    python3 -c '
import os, sys, time
port = int(sys.argv[1])
qemu_pid = int(sys.argv[2])
target_suffix = f":{port:04X}"
allowed_v4 = {"0100007F", "00000000"}
allowed_v6 = {
    "00000000000000000000000001000000",
    "0000000000000000FFFF00000100007F",
    "00000000000000000000000000000000",
}
def alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    try:
        stat = open(f"/proc/{pid}/stat", "r", encoding="utf-8").read()
        rp = stat.rfind(")")
        if rp != -1 and stat[rp + 2:rp + 3] == "Z":
            return False
    except OSError:
        pass
    return True
def listening():
    for path, allowed in (("/proc/net/tcp", allowed_v4), ("/proc/net/tcp6", allowed_v6)):
        try:
            with open(path, "r", encoding="utf-8") as f:
                next(f, None)
                for line in f:
                    parts = line.split()
                    if len(parts) >= 4 and parts[3] == "0A" and parts[1].upper().endswith(target_suffix):
                        ip = parts[1].split(":", 1)[0].upper()
                        if ip in allowed:
                            return True
        except FileNotFoundError:
            continue
    return False
deadline = time.monotonic() + 5.0
while time.monotonic() < deadline:
    if listening():
        sys.exit(0)
    if not alive(qemu_pid):
        sys.exit(f"qemu-x86_64 pid {qemu_pid} exited before listening on 127.0.0.1:{port}")
    time.sleep(0.02)
sys.exit(f"timed out waiting for qemu-x86_64 gdbstub on 127.0.0.1:{port}")
' "$port" "$qemu_pid"
}
if [[ -x "$GDB_ADAPTER" ]] && command -v qemu-x86_64 >/dev/null 2>&1; then
    PORT="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
    qemu-x86_64 -g "$PORT" "$TMP/demo04.elf" 1 >/dev/null 2>&1 &
    QEMU_PID=$!
    trap 'kill "$QEMU_PID" 2>/dev/null || true; rm -rf "$TMP"' EXIT
    wait_for_listen_port "$PORT" "$QEMU_PID"
    "$BIN" runtime probe --gdb "127.0.0.1:$PORT" --elf "$TMP/demo04.elf" \
        --probe exec:dispatch \
        --adapter "$GDB_ADAPTER" --on-close kill --timeout-ms 5000 --format json >"$TMP/demo05.probe.json"
    kill "$QEMU_PID" 2>/dev/null || true
    wait "$QEMU_PID" 2>/dev/null || true
    PORT2="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
    qemu-x86_64 -g "$PORT2" "$TMP/demo04.elf" 1 >/dev/null 2>&1 &
    QEMU_PID=$!
    trap 'kill "$QEMU_PID" 2>/dev/null || true; rm -rf "$TMP"' EXIT
    wait_for_listen_port "$PORT2" "$QEMU_PID"
    "$BIN" runtime probe --gdb "127.0.0.1:$PORT2" --elf "$TMP/demo04.elf" \
        --probe exec:dispatch --probe exec:handler_mul --max-events 1 --trace-out "$TMP/demo05.trace.json" \
        --adapter "$GDB_ADAPTER" --on-close kill --timeout-ms 5000 --format json >"$TMP/demo05.stop.json"
    kill "$QEMU_PID" 2>/dev/null || true
    wait "$QEMU_PID" 2>/dev/null || true
    python3 -c '
import json, sys
doc = json.load(open(sys.argv[1]))
assert doc["event_count"] >= 1, doc
assert any(e["payload"]["kind"] == "Hit" for e in doc["events"]), doc
assert doc["complete"] is True, doc
assert doc["stop"]["reason"]["kind"] == "Exited", doc
assert doc["evidence_level"] == "unverified", doc
assert doc["image_identity_role"] == "bound_base_image", doc
stopped = json.load(open(sys.argv[2]))
assert stopped["evidence_level"] == "verified_at_stop", stopped
assert stopped["image_identity_role"] == "verified", stopped
trace = json.load(open(sys.argv[3]))
assert trace["trace_version"] == 2 and trace["truncated"] is True, trace
print("  demo05 OK: GDB RSP exit=unverified, live-stop trace_v2=verified_at_stop events=", doc["event_count"])
' "$TMP/demo05.probe.json" "$TMP/demo05.stop.json" "$TMP/demo05.trace.json"
    PASSED=$((PASSED + 1))
else
    echo "  demo05 SKIP: ir-gdb-adapter or qemu-x86_64 unavailable"
    SKIPPED=$((SKIPPED + 1))
fi

echo "=== Demo 06: Scripted MCP Agent Loop (slim 12-tool contract) ==="
python3 - "$BIN" "$TMP/demo01.elf" "$TMP/demo01.index.gz" "$TMP/demo01.overlay.json" <<'PY'
import json, os, select, subprocess, sys, time
bin_path, elf, idx, ov = sys.argv[1:]
expected_tools = {
    "find_symbols", "query_index", "disasm", "read_image", "inspect",
    "explain_why", "slice", "annotate", "eval", "compare", "check", "patch",
}
proc = subprocess.Popen(
    [bin_path, "mcp", "--elf", elf, "--index", idx, "--overlay", ov, "--writable-overlay"],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0,
)
rx_buf = bytearray()
def read_line(timeout_s=30.0):
    deadline = time.monotonic() + timeout_s
    fd = proc.stdout.fileno()
    while True:
        nl = rx_buf.find(b"\n")
        if nl != -1:
            line = bytes(rx_buf[:nl])
            del rx_buf[:nl + 1]
            return line.decode("utf-8")
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise TimeoutError(f"timed out waiting for MCP reply after {timeout_s}s")
        ready, _, _ = select.select([fd], [], [], rem)
        if not ready:
            raise TimeoutError(f"timed out waiting for MCP reply after {timeout_s}s")
        chunk = os.read(fd, 65536)
        if not chunk:
            raise EOFError("MCP stdout closed before reply")
        rx_buf.extend(chunk)
def notify(msg):
    proc.stdin.write((json.dumps(msg) + "\n").encode("utf-8"))
    proc.stdin.flush()
def rpc(req):
    notify(req)
    return json.loads(read_line())

try:
    init = rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "demo06", "version": "1"}}})
    assert "result" in init, init
    notify({"jsonrpc": "2.0", "method": "notifications/initialized"})
    tools = rpc({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
    names = {t["name"] for t in tools["result"]["tools"]}
    assert names == expected_tools and len(names) == 12, f"expected slim 12 tools, got {sorted(names)}"
    compact_bytes = len(json.dumps(tools["result"], separators=(",", ":")).encode("utf-8"))
    assert compact_bytes <= 16_000, f"compact tools/list exceeded 16000 B: {compact_bytes}"
    syms = rpc({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "find_symbols", "arguments": {"pattern": "sum_items", "json": True}}})
    assert not syms["result"].get("isError", False), syms
    syms_payload = json.loads(syms["result"]["content"][0]["text"])
    assert not syms_payload.get("truncated"), syms_payload
    syms_doc = json.loads(syms_payload.get("output", ""))
    syms_fns = syms_doc.get("functions") if isinstance(syms_doc, dict) else None
    assert isinstance(syms_fns, list) and any(isinstance(row, dict) and row.get("name") == "sum_items" for row in syms_fns), syms_doc
    qidx = rpc({"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "query_index", "arguments": {"option": "--list-functions", "format": "json"}}})
    assert not qidx["result"].get("isError", False), qidx
    insp = rpc({"jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": {"name": "inspect", "arguments": {"target": "sum_items", "format": "pseudo"}}})
    assert not insp["result"].get("isError", False), insp
    add = rpc({"jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": {"name": "annotate", "arguments": {"action": "assumption_add", "id": "a1", "statement": "items != NULL", "rationale": "caller contract"}}})
    assert not add["result"].get("isError", False), add
    lst = rpc({"jsonrpc": "2.0", "id": 7, "method": "tools/call", "params": {"name": "annotate", "arguments": {"action": "assumption_list"}}})
    assert not lst["result"].get("isError", False), lst
    lst_env = json.loads(lst["result"]["content"][0]["text"])
    lst_doc = json.loads(lst_env["output"])
    rows = lst_doc.get("assumptions") if isinstance(lst_doc, dict) else None
    assert isinstance(rows, list) and any(isinstance(r, dict) and r.get("id") == "a1" and r.get("statement") == "items != NULL" and r.get("rationale") == "caller contract" for r in rows), lst_doc
    batch = rpc({"jsonrpc": "2.0", "id": 8, "method": "tools/call", "params": {"name": "annotate", "arguments": {"action": "batch", "ops": [{"op": "set-enum", "name": "McpMode", "def": {"width": 32, "members": {"0": {"value": "ZERO", "provenance": "agent"}}}}], "policy": "fail"}}})
    assert not batch["result"].get("isError", False), batch
    batch_env = json.loads(batch["result"]["content"][0]["text"])
    batch_doc = json.loads(batch_env["output"])
    assert batch_doc.get("changed") is True and batch_doc.get("revision", 0) >= 1, batch_doc
    proc.stdin.close()
    assert proc.wait(timeout=10) == 0
    rej = subprocess.run([bin_path, "mcp", "--allow-live-runtime"], input="", capture_output=True, text=True, timeout=15)
    rej_out = rej.stderr + rej.stdout
    assert rej.returncode != 0 and "unknown option --allow-live-runtime" in rej_out, (rej.returncode, rej_out)
    print(f"  demo06 OK: MCP tools=12 compact_bytes={compact_bytes} (--allow-live-runtime rejected)")
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait(timeout=5)
PY
PASSED=$((PASSED + 1))

echo "=== Demo 07: First-Class Patch Revision Loop (CLI + compare + live QEMU apply_revision) ==="
cc -O0 -no-pie -g0 "$ROOT/examples/07_patch_revision_loop/demo.c" -o "$TMP/demo07.elf"
python3 - "$BIN" "$TMP/demo07.elf" "$TMP/demo07.patch.json" <<'PY'
import hashlib, json, struct, subprocess, sys

bin_path, elf_path, patch_path = sys.argv[1:]
orig_bytes = open(elf_path, "rb").read()
orig_sha1 = hashlib.sha1(orig_bytes).hexdigest()

# Minimal ELF64 parser to locate `answer()` entry and `mov $0x29,%eax`.
e_phoff = struct.unpack_from("<Q", orig_bytes, 32)[0]
e_shoff = struct.unpack_from("<Q", orig_bytes, 40)[0]
e_phentsize, e_phnum, e_shentsize, e_shnum = struct.unpack_from("<HHHH", orig_bytes, 54)
loads = []
for i in range(e_phnum):
    off = e_phoff + i * e_phentsize
    p_type, _, p_offset, p_vaddr, _, p_filesz, _, _ = struct.unpack_from("<IIQQQQQQ", orig_bytes, off)
    if p_type == 1:
        loads.append((p_vaddr, p_filesz, p_offset))
def va_to_off(va, n):
    for s, l, o in loads:
        if s <= va and va + n <= s + l:
            return o + (va - s)
    raise RuntimeError(f"VA {va:#x} not mapped")

sym_va = None
for i in range(e_shnum):
    soff = e_shoff + i * e_shentsize
    _, sh_type, _, _, sh_offset, sh_size, sh_link, _, _, sh_entsize = struct.unpack_from("<IIQQQQIIQQ", orig_bytes, soff)
    if sh_type == 2 and sh_entsize >= 24:
        str_off = e_shoff + sh_link * e_shentsize
        _, _, _, _, st_off, st_size, _, _, _, _ = struct.unpack_from("<IIQQQQIIQQ", orig_bytes, str_off)
        strtab = orig_bytes[st_off:st_off + st_size]
        for j in range(0, sh_size, sh_entsize):
            st_name, _, _, _, st_value, st_sz = struct.unpack_from("<IBBHQQ", orig_bytes, sh_offset + j)
            end = strtab.index(b"\x00", st_name)
            if strtab[st_name:end] == b"answer":
                sym_va = st_value
                sym_sz = max(st_sz, 16)
                break
assert sym_va is not None, "answer symbol not found"
fn_off = va_to_off(sym_va, sym_sz)
rel = orig_bytes[fn_off:fn_off + sym_sz].index(bytes([0xb8, 0x29, 0x00, 0x00, 0x00]))
patch_va = sym_va + rel

# CLI patch init / add / verify + compare --base-vs-patch --check-callee-saved.
subprocess.run([bin_path, "patch", "init", "--file", patch_path, "--elf", elf_path, "--name", "demo07"], check=True, stdout=subprocess.DEVNULL)
subprocess.run([
    bin_path, "patch", "add", "--file", patch_path, "--elf", elf_path,
    "--addr", hex(patch_va), "--original", "b829000000", "--replacement", "b82a000000", "--label", "ret42",
], check=True, stdout=subprocess.DEVNULL)
verify = json.loads(subprocess.check_output([bin_path, "patch", "verify", "--file", patch_path, "--elf", elf_path, "--format", "json"], text=True))
assert verify["verified"] is True, verify
cli_rev_id = verify["patch"]["revision_id"]

cmp_proc = subprocess.run([
    bin_path, "compare", "--base-vs-patch", "--elf", elf_path, "--patch", patch_path,
    "--symbol", "answer", "--check-callee-saved", "--format", "json",
], text=True, capture_output=True)
assert cmp_proc.returncode == 1, (cmp_proc.returncode, cmp_proc.stderr, cmp_proc.stdout)
cmp_doc = json.loads(cmp_proc.stdout)
assert cmp_doc["verdict"] == "Divergent", cmp_doc
assert 0 in cmp_doc["contract"]["registers"] and 3 in cmp_doc["contract"]["registers"], cmp_doc

assert hashlib.sha1(open(elf_path, "rb").read()).hexdigest() == orig_sha1, "input ELF modified!"
print("  demo07 CLI OK: patch init/add/verify + compare --base-vs-patch --check-callee-saved rev=", cli_rev_id[:12])
PY
if [[ -x "$GDB_ADAPTER" && -x /usr/bin/qemu-x86_64 && -x /usr/bin/cc ]] && command -v cargo >/dev/null 2>&1; then
    env_args=(CUSTOM_IR_GDB_ADAPTER="$GDB_ADAPTER")
    if [[ "$REQUIRE_ALL" -eq 1 ]]; then
        env_args+=(CUSTOM_IR_REQUIRE_LIVE=1)
    fi
    if ! env "${env_args[@]}" cargo test --locked --offline -p ir-cli --test qemu_patch_live -- --nocapture >"$TMP/demo07.live.txt" 2>&1; then
        cat "$TMP/demo07.live.txt" >&2
        exit 1
    fi
    if ! grep -q "test live_qemu_x86_64_apply_revision_readback_exec_and_revert ... ok" "$TMP/demo07.live.txt"; then
        cat "$TMP/demo07.live.txt" >&2
        echo "error: demo07 qemu_patch_live did not report expected test pass" >&2
        exit 1
    fi
    if grep -q "skipping live_qemu_x86_64_apply_revision_readback_exec_and_revert" "$TMP/demo07.live.txt"; then
        cat "$TMP/demo07.live.txt" >&2
        echo "error: demo07 qemu_patch_live skipped unexpectedly" >&2
        exit 1
    fi
    echo "  demo07 OK: CLI patch/compare + independent real QEMU qemu_patch_live (apply_revision/readback/exec(exit=1)/revert/CodeGenerationMutated(2))"
    PASSED=$((PASSED + 1))
else
    echo "  demo07 SKIP: live QEMU apply_revision requires ir-gdb-adapter, /usr/bin/qemu-x86_64, /usr/bin/cc, and cargo"
    SKIPPED=$((SKIPPED + 1))
fi

echo "=== Demo 08: Scalar vs AVX2 Equivalence and Modeled x86 NaN Propagation ==="
cc -nostdlib -no-pie -e scalar_add8 "$ROOT/examples/08_simd_equivalence/kernels.s" -o "$TMP/demo08.elf"
python3 - "$BIN" "$TMP/demo08.elf" <<'PY'
import json, subprocess, sys
bin_path, elf = sys.argv[1:]

def run_cmp(left, right, extra, expect_rc):
    proc = subprocess.run(
        [bin_path, "compare", "--left-elf", elf, "--left-symbol", left,
         "--right-elf", elf, "--right-symbol", right, *extra, "--format", "json"],
        capture_output=True, text=True, timeout=30,
    )
    assert proc.returncode == expect_rc, (left, right, proc.returncode, proc.stderr, proc.stdout)
    return json.loads(proc.stdout)

ram_args = [
    "--ram", "0x100000:32", "--ram", "0x200000:32", "--ram", "0x300000:32",
    "--init-reg", "rdi:0x100000", "--init-reg", "rsi:0x200000", "--init-reg", "rdx:0x300000",
    "--init-reg", "mxcsr:0x1f80", "--assume-default-mxcsr", "--observe", "ram",
]
eq_add = run_cmp("scalar_add8", "avx2_add8", ram_args, 0)
assert eq_add["verdict"] == "Equivalent" and eq_add["contract"]["premises"], eq_add

zero_args = [
    "--ram", "0x100000:32", "--init-reg", "rdi:0x100000",
    "--init-reg", "mxcsr:0x1f80", "--assume-default-mxcsr", "--observe", "ram",
]
eq_zero = run_cmp("scalar_zero32", "avx2_zero32", zero_args, 0)
assert eq_zero["verdict"] == "Equivalent", eq_zero

bug = run_cmp("scalar_add8", "avx2_add8_buggy", ram_args, 1)
assert bug["verdict"] == "Divergent" and bug["failure_kind"] == "ReplayedCounterexample", bug

nan = run_cmp(
    "snan_addss_lr", "snan_addss_rl",
    ["--observe", "return", "--register", "rax", "--assume-default-mxcsr", "--init-reg", "mxcsr:0x1f80"],
    1,
)
assert nan["verdict"] == "Divergent" and nan["failure_kind"] == "ReplayedCounterexample", nan
assert "2143289345" in nan["binary_outputs"] and "2143289347" in nan["spec_outputs"], nan
print("  demo08 OK: scalar=AVX2 Equivalent (add8+zero32), buggy=Divergent(rc=1), x86 sNaN 0x7fc00001 vs 0x7fc00003 Divergent(rc=1)")
PY
PASSED=$((PASSED + 1))

echo "=== Demo 09: Verified Lean 4 Export (export-lean --with-semantics) ==="
cc -nostdlib -no-pie -e int_mix "$ROOT/examples/09_lean_export/kernel.s" -o "$TMP/demo09.elf"
"$BIN" export-lean --elf "$TMP/demo09.elf" --symbol int_mix --name intMix --with-semantics --out "$TMP/demo09.lean"
grep -q "def intMix : Function" "$TMP/demo09.lean"
grep -q "def runFunction" "$TMP/demo09.lean"
if command -v lean >/dev/null 2>&1; then
    python3 - "$TMP/demo09.lean" "$TMP/demo09_ok.lean" "$TMP/demo09_bad.lean" <<'PY'
import subprocess, sys
src_path, ok_path, bad_path = sys.argv[1:]
src = open(src_path, encoding="utf-8").read()
theorem = """
open CustomIR in
theorem intMix_exec_some :
    ((runFunction intMix
      (fun _ _ w => Word.ofNat w 0)
      8
      []
      [
        (0, Word.ofNat 64 0),
        (4, Word.ofNat 64 0x70000008),
        (6, Word.ofNat 64 3),
        (7, Word.ofNat 64 10),
        (16, Word.ofNat 64 0)
      ]
      [(0x70000008, [0x00, 0x90, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00])]).map
      (fun f => (f.exit, f.regs.lookup 0, f.regs.lookup 4, f.traps)))
    = some (.indirectJump 0 0x409000, some (Word.ofNat 64 63), some (Word.ofNat 64 0x70000010), []) := by
  decide
"""
open(ok_path, "w", encoding="utf-8").write(src + theorem)
ok = subprocess.run(["lean", ok_path], capture_output=True, text=True, timeout=120)
assert ok.returncode == 0, f"lean proof failed ({ok.returncode}): {ok.stdout}\n{ok.stderr}"
open(bad_path, "w", encoding="utf-8").write(src + theorem.replace("Word.ofNat 64 63", "Word.ofNat 64 64"))
bad = subprocess.run(["lean", bad_path], capture_output=True, text=True, timeout=120)
assert bad.returncode != 0, "expected negative-control Lean theorem to fail type-checking"
print("  demo09 OK: Lean kernel proved non-vacuous some execution + rejected wrong result (rc=", bad.returncode, ")")
PY
    PASSED=$((PASSED + 1))
else
    echo "  demo09 EXPORT-ONLY (lean not on PATH; kernel check skipped)"
    SKIPPED=$((SKIPPED + 1))
fi

echo "=== ir-sdk Rust Examples (01..10) ==="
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
    echo "All $PASSED showcase demos and $SDK_PASSED ir-sdk examples PASSED."
else
    echo "Showcase: $PASSED passed; ir-sdk: $SDK_PASSED passed; $SKIPPED skipped (build missing adapters or install lean to run all)."
    if [[ "$REQUIRE_ALL" -eq 1 ]]; then
        echo "error: --require-all / REQUIRE_ALL=1 rejected $SKIPPED skipped check(s)" >&2
        exit 1
    fi
fi
