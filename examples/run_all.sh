#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Run all 7 zero-copyright showcase demos end-to-end.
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

if [[ ! -x "$BIN" ]]; then
    echo "custom-ir binary not found at $BIN (set CUSTOM_IR_BIN or build release)" >&2
    exit 1
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/custom-ir-examples.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
PASSED=3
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
if [[ -x "$GDB_ADAPTER" ]] && command -v qemu-x86_64 >/dev/null 2>&1; then
    PORT="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
    qemu-x86_64 -g "$PORT" "$TMP/demo04.elf" 1 >/dev/null 2>&1 &
    QEMU_PID=$!
    trap 'kill "$QEMU_PID" 2>/dev/null || true; rm -rf "$TMP"' EXIT
    sleep 0.25
    "$BIN" runtime probe --gdb "127.0.0.1:$PORT" --elf "$TMP/demo04.elf" \
        --probe exec:dispatch \
        --adapter "$GDB_ADAPTER" --on-close kill --timeout-ms 5000 --format json >"$TMP/demo05.probe.json"
    kill "$QEMU_PID" 2>/dev/null || true
    wait "$QEMU_PID" 2>/dev/null || true
    PORT2="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
    qemu-x86_64 -g "$PORT2" "$TMP/demo04.elf" 1 >/dev/null 2>&1 &
    QEMU_PID=$!
    trap 'kill "$QEMU_PID" 2>/dev/null || true; rm -rf "$TMP"' EXIT
    sleep 0.25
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

echo "=== Demo 06: Scripted MCP Agent Loop ==="
python3 - "$BIN" "$TMP/demo01.elf" "$TMP/demo01.index.gz" "$TMP/demo01.overlay.json" <<'PY'
import json, subprocess, sys
bin_path, elf, idx, ov = sys.argv[1:]
proc = subprocess.Popen(
    [bin_path, "mcp", "--elf", elf, "--index", idx, "--overlay", ov, "--writable-overlay"],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
)
def rpc(req):
    proc.stdin.write(json.dumps(req) + "\n")
    proc.stdin.flush()
    return json.loads(proc.stdout.readline())

init = rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": {"name": "demo06", "version": "1"}}})
assert "result" in init, init
tools = rpc({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
names = {t["name"] for t in tools["result"]["tools"]}
for required in ("find_symbols", "query_function", "decompile_pseudo", "overlay_apply_batch", "assumption_add", "assumption_list"):
    assert required in names, f"missing MCP tool {required}"
decp = rpc({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "decompile_pseudo", "arguments": {"target": "sum_items"}}})
assert not decp["result"].get("isError", False), decp
add = rpc({"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "assumption_add", "arguments": {"id": "a1", "statement": "items != NULL", "rationale": "caller contract"}}})
assert not add["result"].get("isError", False), add
lst = rpc({"jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": {"name": "assumption_list", "arguments": {}}})
assert "a1" in lst["result"]["content"][0]["text"], lst
batch = rpc({"jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": {"name": "overlay_apply_batch", "arguments": {"ops": [{"op": "set-enum", "name": "McpMode", "def": {"width": 32, "members": {"0": {"value": "ZERO", "provenance": "agent"}}}}], "policy": "fail"}}})
assert not batch["result"].get("isError", False), batch
proc.stdin.close()
proc.wait(timeout=10)
print("  demo06 OK: MCP tools=", len(names))
PY
PASSED=$((PASSED + 1))

echo "=== Demo 07: First-Class Patch Revision Loop (CLI + compare + MCP + live QEMU apply_revision) ==="
if [[ -x "$GDB_ADAPTER" ]] && command -v qemu-x86_64 >/dev/null 2>&1; then
    cc -O0 -no-pie -g0 "$ROOT/examples/07_patch_revision_loop/demo.c" -o "$TMP/demo07.elf"
    "$BIN" elf "$TMP/demo07.elf" --index-all --index-out "$TMP/demo07.index.gz"
    python3 - "$BIN" "$GDB_ADAPTER" "$TMP/demo07.elf" "$TMP/demo07.index.gz" "$TMP/demo07.patch.json" <<'PY'
import hashlib, json, os, socket, struct, subprocess, sys, time

bin_path, gdb_adapter, elf_path, idx_path, patch_path = sys.argv[1:]
orig_bytes = open(elf_path, "rb").read()
orig_sha1 = hashlib.sha1(orig_bytes).hexdigest()

# Minimal ELF64 parser to locate `answer()` entry, `mov $0x29,%eax`, and a disjoint byte.
e_entry = struct.unpack_from("<Q", orig_bytes, 24)[0]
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
tail_va = patch_va + 5
tail_orig = orig_bytes[va_to_off(tail_va, 1)]
tail_repl = tail_orig ^ 0xff

# 1. CLI patch init / add / verify + compare --base-vs-patch --check-callee-saved.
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

# 2. Live QEMU -g listener owned by the spawned qemu-x86_64 process.
def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p

def owns_port(pid, port):
    inodes = set()
    try:
        for fd in os.listdir(f"/proc/{pid}/fd"):
            try:
                tgt = os.readlink(f"/proc/{pid}/fd/{fd}")
                if tgt.startswith("socket:[") and tgt.endswith("]"):
                    inodes.add(tgt[8:-1])
            except OSError:
                pass
    except OSError:
        return False
    suffix = f":{port:04X}"
    for table in ("/proc/net/tcp", "/proc/net/tcp6"):
        try:
            for line in open(table).read().splitlines()[1:]:
                cols = line.split()
                if len(cols) >= 10 and cols[1].endswith(suffix) and cols[3] == "0A" and cols[9] in inodes:
                    return True
        except OSError:
            pass
    return False

qemu = None
port = None
env = {**os.environ, "CUSTOM_IR_GDB_ADAPTER": gdb_adapter}
try:
    for _ in range(5):
        cand = free_port()
        qemu = subprocess.Popen(["qemu-x86_64", "-g", str(cand), elf_path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        ready = False
        deadline = time.monotonic() + 5.0
        while time.monotonic() < deadline:
            if qemu.poll() is not None:
                break
            if owns_port(qemu.pid, cand):
                ready = True
                port = cand
                break
            time.sleep(0.01)
        if ready:
            break
        qemu.kill()
        qemu.wait()
        qemu = None
    assert qemu is not None and port is not None, "failed starting qemu-x86_64 with owned GDB port"

    mcp = None
    try:
        mcp = subprocess.Popen(
            [bin_path, "mcp", "--elf", elf_path, "--index", idx_path, "--allow-live-runtime"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env,
        )
        def call(cid, name, args, expect_err=False):
            mcp.stdin.write(json.dumps({"jsonrpc": "2.0", "id": cid, "method": "tools/call", "params": {"name": name, "arguments": args}}) + "\n")
            mcp.stdin.flush()
            resp = json.loads(mcp.stdout.readline())
            assert resp["result"]["isError"] is expect_err, (name, resp)
            return json.loads(resp["result"]["content"][0]["text"])

        c1 = call(1, "patch_create", {"edits": [{"addr": hex(patch_va), "original_hex": "b829000000", "replacement_hex": "b82a000000"}]})
        rev1 = json.loads(c1["output"])
        assert rev1["revision_id"] == cli_rev_id, (rev1, verify)

        c2 = call(2, "patch_apply_inline", {"base_revision_id": cli_rev_id, "edits": [{"addr": hex(tail_va), "original_hex": f"{tail_orig:02x}", "replacement_hex": f"{tail_repl:02x}"}]})
        rev2 = json.loads(c2["output"])
        assert rev2["parent_revision_id"] == cli_rev_id, rev2

        dec = call(3, "decompile_pseudo", {"target": "answer", "revision_id": cli_rev_id})
        assert dec["metadata"] is None and "0x2a" in dec["output"], dec

        ev = call(4, "eval_function", {"entry": "answer", "revision_id": cli_rev_id})
        assert json.loads(ev["output"])["final_regs"]["rax"] == "0x2a", ev

        st = json.loads(call(5, "runtime_session_start", {"backend": "gdb", "gdb_endpoint": f"127.0.0.1:{port}"})["output"])
        sid = st["session_id"]
        call(6, "runtime_session_control", {"session_id": sid, "action": "continue_to_pc", "addr": hex(e_entry)})

        app = call(7, "runtime_session_control", {"session_id": sid, "action": "apply_revision", "revision_id": cli_rev_id})
        app_doc = json.loads(app["output"])
        assert app["metadata"] is None and app_doc["changed_bytes"] == 1 and app_doc["evidence_level"] == "diverged", app

        insp1 = json.loads(call(8, "runtime_session_inspect", {"session_id": sid, "memory": [f"{patch_va:#x}:5"]})["output"])
        assert insp1["memory"][0]["hex"] == "b82a000000", insp1

        rev_back = call(9, "runtime_session_control", {"session_id": sid, "action": "apply_revision", "revision_id": "base"})
        rev_back_doc = json.loads(rev_back["output"])
        assert rev_back["metadata"] is None and rev_back_doc["changed_bytes"] == 1 and rev_back_doc["code_generation"] == 2, rev_back

        insp2 = json.loads(call(10, "runtime_session_inspect", {"session_id": sid, "memory": [f"{patch_va:#x}:5"]})["output"])
        assert insp2["memory"][0]["hex"] == "b829000000", insp2

        call(11, "runtime_session_extract_observations", {"session_id": sid}, expect_err=True)
        closed = call(12, "runtime_session_close", {"session_id": sid})
        assert closed["metadata"] is None, closed

        mcp.stdin.close()
        rc = mcp.wait(timeout=3)
        assert rc == 0, f"expected clean MCP exit 0, got {rc}"
    finally:
        if mcp is not None:
            if mcp.poll() is None:
                try:
                    if mcp.stdin is not None and not mcp.stdin.closed:
                        mcp.stdin.close()
                except OSError:
                    pass
                try:
                    mcp.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    mcp.kill()
                    mcp.wait()
finally:
    if qemu is not None:
        qemu.kill()
        qemu.wait()

assert hashlib.sha1(open(elf_path, "rb").read()).hexdigest() == orig_sha1, "input ELF modified!"
print("  demo07 OK: patch CLI + compare + MCP + live QEMU apply_revision/revert rev=", cli_rev_id[:12])
PY
    PASSED=$((PASSED + 1))
else
    echo "  demo07 SKIP: ir-gdb-adapter or qemu-x86_64 unavailable"
    SKIPPED=$((SKIPPED + 1))
fi

if [[ "$SKIPPED" -eq 0 ]]; then
    echo "All $PASSED showcase demos PASSED."
else
    echo "$PASSED passed, $SKIPPED skipped (build missing adapters to run all 7)."
    if [[ "$REQUIRE_ALL" -eq 1 ]]; then
        echo "error: --require-all / REQUIRE_ALL=1 rejected $SKIPPED skipped demo(s)" >&2
        exit 1
    fi
fi
