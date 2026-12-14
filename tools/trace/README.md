# ir-trace v2 adapters

Traces are existential observations from one execution. They never close an
indirect site and never supply `check` premises. Only capture processes and
memory you are authorized to inspect; register and memory snapshots may contain
secrets. Keep them out of source control.

## Wire format

NDJSON starts with one header object, then one record per line. The JSON form is
the same header with a `records` array. Use SHA-1 of the exact bound image bytes
(40 hex digits). Coordinates and range endpoints allow unsigned JSON integers or
hex strings; use hex strings for 64-bit values. Register values are `0x`-prefixed
hex, including vectors. Unknown fields and mismatched SHA-1 are rejected.

```jsonl
{"trace_version":2,"image_sha1":"0123456789abcdef0123456789abcdef01234567","module_base":"0x9000","arch":"x86"}
{"kind":"hit","rva":"0x100","count":142}
{"kind":"edge","src_rva":"0x100","dst_rva":"0x180","edge_kind":"indirect_call","count":7,"vptr_rva":"0x300"}
{"kind":"snapshot","id":"entry","entry_rva":"0x180","regs":{"rsp":"0x90001008","rdi":"0x90002000"},"memory":[{"addr":"0x90001008","bytes_hex":"0090000000000000","writable":true}]}
{"kind":"observation","entry_rva":"0x180","site_rva":"0x195","reg_ranges":{"rax":["0x1","0x8"]},"non_null_regs":["rax"]}
{"kind":"call_sample","site_rva":"0x100","callee_rva":"0x180","regs":{"rdi":"0x2"},"return_reg":"0x3"}
{"kind":"mem_range","pc_rva":"0x100","min_addr":"0xff00","max_addr":"0xff07","write":true}
{"kind":"vptr_sample","site_rva":"0x100","receiver_addr":"0x8200","vptr_rva":"0x300"}
```

Version 1 accepts the first four record kinds only. Version 2 additionally
accepts scalar call arguments (1–64 distinct registers, optional scalar
`return_reg` value), inclusive memory ranges (`stride` optional unsigned),
and receiver samples with exactly one of `vptr_rva` or `vptr_value` (outside
the module). Only RVA fields move. Register values, `receiver_addr`,
`vptr_value`, and memory range endpoints are raw runtime values.
V2 `edge` accepts `src_context`/`dst_context`; `call_sample` and `vptr_sample`
use `site_context`, and calls also accept `callee_context`. `hit` and
`mem_range` use `context` (ARM 0, Thumb 1). On a multi-mode ISA, an untagged
PC without a known context is only a candidate, not an exact execution hit.
V2 calls, edges and vptr samples can carry `owner_rva` and `owner_context`
when the capture witnesses the entry leading to the site. A sole indexed owner is
not proof: away from entry, unattributed witnesses cannot refute caller
arguments or root-specific exclusions. For `edge` and `vptr_sample`, supply
signed `vptr_offset` for a verified receiver displacement. Set `vptr_at_load`
only when observing the load that actually feeds this transfer. The GDB and
Lua pre-transfer probes never assert this. A displayed writer alone does not
prove immutable table contents. Missing evidence is not a discrepancy.
Untyped call constants are compared only at equal bases.
For an unplaced index, use `trace-audit --base HEX` or index-only MCP startup
`--trace FILE --trace-base HEX`. CLI `query` and `why` take `--trace-base`
too. For snapshot replay, an unplaced PIE uses the captured runtime base.

Edge kinds: `indirect_call`, `indirect_jump`, `direct_call`. `vptr_rva`, snapshot
`note`, and observation `site_rva` are optional. `rva` fields are relative to the
runtime module base; the reader adds the *static* image base and checks both
additions. Linux uses the ELF load bias (zero for fixed-address ELF; its virtual
addresses are then also RVAs). PE uses the runtime module base. GBA uses the
first cartridge window base, `0x08000000`; the mGBA adapter omits mirrors and
non-ROM edges. N64 boot payload uses absolute coordinates with base zero.

Snapshot memory addresses and register values are **not relocated**. Replay
PIE/PE with `--base` equal to the recorded runtime base. Supply the actual
entry stack pointer and return slot or architectural link register; the
sandbox stops at that return boundary. No synthetic stack, scratch buffers,
allocator, or extra writable initial image regions are mapped. Captured memory
may not overlap immutable image regions. Where a capture overlaps executable
segments or lifted N64 instructions, those bytes must be read-only and match
the image. Missing reads fail closed. Register overrides cannot replace the
stack pointer, link register, or PC. For Thumb
snapshots set architectural register `t` to `0x1`.

Caps: 16 MiB per sidecar, 131072 records, 3 MiB per NDJSON record, 1 MiB per
snapshot, and 4 MiB total decoded snapshot memory. Counts must be positive.

## Comparing captures, checking nominations and inspecting live fields

```sh
custom-ir trace-diff --include a.ndjson b.json --exclude control.ndjson --min-hits 2 --index "$INDEX" --format json
custom-ir why --indirect-site --index "$INDEX" --site "$SITE_PC" --trace a.ndjson --verify
custom-ir query "$INDEX" --layout "$SELECTOR" --trace a.ndjson --snapshot memory.ndjson
```

`trace-diff` uses v2 captures with the same digest. The optional v2 `arch`
header (`x86`, `gba`, `mips`) must match the index. Without an index, all
headers must agree, including on omission: untyped captures retain the
wire context and report no inferred architecture. Module coordinates use
RVAs without an index, static addresses with one. Raw addresses are compared
literally, so ASLR and allocator differences can change the result.

Each included capture contributes its hit count per key. A key survives
if the sum reaches `--min-hits` (default 1) and **no** exclusion contains
it. `block_pcs` are explicit hit PCs, not inferred CFG boundaries.
`indirect_edges` key on source, destination, contexts and kind. `call_samples`
are a separate channel keyed on site and destination with their contexts:
a sample does not identify a direct or indirect machine instruction. For
function hits at each call pair, count the larger of the sampled count and
the explicit call edge total per capture, not their sum. Functions use call destinations, observed indexed
entry PCs (including jump landings), and witnessed owners or snapshot entries (presence counts once;
take the maximum across channels). No enclosing function is guessed from
a nearby PC. Each identical vptr sample or range contributes one, keeping
module and external pointers distinct. A truncated capture is flagged;
absence never proves non-execution. Comparisons reject more than 64 captures,
64 MiB total input, 262,144 accumulated per-capture keys, 4 million index
join steps, 65,536 result units (including nested facts), or 4 MiB output.
The key budget includes transfers discarded from the output. MCP also
rejects results over its configured response cap instead of returning a
partial document. Main-image observations cannot bind function facts in
synthetic linked-library windows.

With an index, matched functions include `static.field_deps`: local read
and write coordinates, sites, effect, amount and `may_wrap` as in
`query --field-deps`. `field_deps_truncated` and `field_payload_incomplete`
qualify this static inventory. It does not imply the writes ran. `call_sites`
counts a folded machine call once and includes `unsourced_call_sites` whose
blocks lack a unique instruction PC.

`--verify` checks each nomination against the selected site's recorded
derivation. `CorroboratedWithPremise` reports membership under the listed
static conditions, including any required entry; it does not close a site.
`BlockedBy` distinguishes recorded flow losses from missing attribution or
evidence. `StaticConflict` requires a grounded exclusion by an exhaustive
bound. A missing destination mode can refute the bound only when every
mode is excluded. It cannot confirm membership. Trace-only candidates
and synthetic library addresses without a runtime library binding cannot
corroborate a nomination. Separate samples aren't paired by order; a receiver probe alone
doesn't attest to the load or its offset. Changing the static contract
requires a new index, not a trace.

`--layout` keeps `observed-runtime` data separate from static fields. Hits
are recorded access-PC counts; ranges count observed intersections, not
inferred accesses to every byte. Receivers, table matches and captured input
registers only nominate candidate instances. Probes without `vptr_offset`
are unbound, not assumed to be at offset zero. Table selectors require a
matching table and displacement, even for shared methods. Values are bounded to eight
examples per field, including up to 16 snapshot bytes in memory order.
Adjacent snapshot rows can cover one field; gaps cannot. A truncated
supplement also marks the layout truncated. Fixed guest RAM addresses stay
absolute. `pc_only_ranges` and `unbound_vptr_samples` are not field
intersections. Strided fields with no witnessed element index explicitly
withhold the projection instead of displaying the first element.
Embedded snapshots work directly. A separate `--snapshot` is another v2
capture from the same run (matching SHA-1, architecture and runtime base,
unique snapshot IDs); its snapshots supply layout data only, never
execution coverage for `query_touches`. Use the same
`--trace` and `--snapshot` at **MCP startup** for `query_layout` and
`explain_why` (`kind: "indirect_site", verify: true`). `trace_diff` takes
`include` and optional `exclude` arrays of inline JSON documents or escaped
NDJSON strings, optional `min_hits` and `format`, never paths. The MCP
request cap applies to the whole request.

## Linux ELF (GDB and perf)

Python 3.11+, GNU objdump, and GDB built with Python support. Find the entry and
indirect site virtual addresses using `nm -n` and `objdump -d` on the binary.
Use `--site` repeatedly to select indirect instructions, or omit it to trace
all such sites (maximum 4096 automatic or 256 explicitly selected). GDB single-steps each stop to witness the actual
target; only in-module executable destinations are recorded. The receiver
register defaults to `rdi`; a readable in-module pointer is a candidate vptr,
not a class proof. `--memory REG:SIZE` explicitly selects anonymous memory;
`--heap-bytes N` selects a prefix of `[heap]`. GDB reports the first captured
invocation's native `rax` at the matching return stack pointer.

```sh
python3 tools/trace/linux_trace.py --image "$IMAGE" --output run.ndjson \
  --site "$SITE_RVA" --entry "$ENTRY_RVA" --memory rdi:256 --observe rdi -- "$ARG"
custom-ir trace-audit "$INDEX" run.ndjson
custom-ir query "$INDEX" --indirect-sites --trace run.ndjson
custom-ir eval --elf "$IMAGE" --base "$RUNTIME_BASE" --snapshot run.ndjson --snapshot-id entry --format json
```

Add `--call-samples` for pre-call SysV integer arguments, `--mem-ranges`
for CALL return-address stack writes, and `--vptr-samples` for readable
receiver words (select a valid `--receiver` for the site).
`--vptr-offset N` reads the word at `receiver + N` and attests to that
displacement; omit for generic observational probes. Use
`custom-ir why --indirect-site --index "$INDEX" --site "$SITE_PC" --trace run.ndjson`
to compare observations against the recorded derivation.

```sh
custom-ir check --elf "$IMAGE" --entry "$ENTRY" --reach "$BLOCK" --emit-seed seed.json
custom-ir eval --elf "$IMAGE" --seed seed.json --format json
python3 tools/trace/linux_trace.py --image "$IMAGE" --seed seed.json --output seeded.ndjson --call-samples
```

`eval` replays the concrete checked prefix. In GDB `--seed` instead sets
the witnessed SysV integer argument registers once at the matching entry
(implicit `--entry`, adjusted for load bias). It does not replace the live
stack, install solver RAM or translate pointer arguments. Use scalar inputs;
native execution is a new experiment, not evidence of replay until observed.

Omit `--base` for fixed-address ELF. For hardware branch stacks, when supported
and permitted by the kernel:

```sh
perf record -b -- "$IMAGE"
perf script -F brstack > branches.txt
python3 tools/trace/linux_trace.py --image "$IMAGE" --output perf.ndjson \
  --perf-script branches.txt --module-base "$RUNTIME_BASE"
```

Use a single module mapping/run (the `perf` mmap records can identify the load
bias), or a fixed-address image with base zero. `objdump` classifies the sampled
source instruction; perf samples may overlap and are not exact hit totals.

## mGBA

In the mGBA scripting console, pause a loaded GBA ROM, load `mgba_trace.lua`
and invoke the following with the actual ROM SHA-1 and selected ROM offsets:

```lua
irTrace{image_sha1=sha, output=path, steps=4096, mem_ranges=true,
        sites={[callRva]={call=true, receiver='r0'}, [jumpRva]={}}}
```

This advances up to 16384 instructions, marks the trace truncated, records
ROM hits and samples the actual next PC at user-identified unconditional
indirect transfer sites. Only mark an ABI call with `call=true`. Optional
`receiver` reads an aligned word from work RAM or ROM; `mem_ranges` covers
Thumb immediate-offset loads/stores only (one byte on SRAM). Set
`sites[callRva].vptr_offset` for a verified displacement. Output requires
exclusive `wx` support; on Lua builds without it omit `output` and collect
the returned NDJSON string with a host-side exclusive writer. For bus events
and initial RAM, convert a native instruction capture instead:

```sh
python3 tools/trace/mgba_to_ir_trace.py capture.txt run.ndjson
```

The input is `mgba-trace 1 gba-le` from `tools/capture_mgba.py`. The adapter
preserves the ROM SHA-1, counts step hits and dynamic PC updates, and exports
initial registers and RAM **before** any recorded DMA/IRQ boundary events.
Each step's aligned PC and mode must match the preceding CPU or IRQ state.
It exports distinct CPU bus accesses at ROM PCs as `mem_range`, not DMA.
Its `edge` records do not distinguish ABI calls from jumps; they are emitted
as `indirect_jump`. It does not replace the mGBA bus/IRQ replay driver.

## Win64 / Proton (Frida)

`win64_frida.js` is a template for a known module in an x86-64 Frida session
(including a Win64 game such as GeometryDash.exe under Proton, where the PE
module must be visible to Frida). Attach using Frida's host bindings, load the
script, then call its RPC `start(config)` and `stop()` before detaching. Pass the
PE file's host-computed SHA-1, the module's actual name when it is not the main
module, and a live guest thread ID. `output` is a **target-side** file; use a
new path since Frida opens it for writing.

```js
// Host-side configuration values come from the selected image and session.
const config = {
  module: moduleName, imageSha1, threadId, output: outputPath,
  sites: [callRva, jumpRva],                  // '0x…', decoded indirect instructions
  entry: entryRva, snapshotId: 'entry',      // optional first entry snapshot
  memory: [{ reg: 'rcx', size: 256 }]         // optional non-image range
};
```

The Stalker callback at the next block records the executed destination, not a
prediction from a static table. At the source it attempts to read `*(u64*)rcx`
and includes its RVA only inside the selected module. Only one selected thread
is traced. The snapshot captures GPRs, the return slot/nearby stack and requested
non-image bytes; Frida's portable context does not provide complete flags or
SIMD state for arbitrary replay. This template does not enable any external
module tracing or guess indirect sites from names.

## Check a hypothesis independently

```sh
custom-ir overlay import-trace --index "$INDEX" --trace run.ndjson --overlay overlay.json
```
`--base` controls trace RVA normalization; `--overlay-base` binds the overlay
to a static placement. With `--index` or a guest image the two bases are
inferred separately. SHA-only imports require an explicit `--overlay-base`,
which must match any existing placement. For PIE, use the same value as
`--base`. For GBA use `--base 08000000 --overlay-base 0`.


Read `observed-hypothesis` entries from `overlay.json`. Resolve the recorded PC
to the corresponding L1 check terminator for that image and entry (use
`check --emit-ir` and the pseudo addresses). Submit the claim explicitly, e.g.
`check --elf "$IMAGE" --entry "$ENTRY" --assert 'bb4:rax>=1 && rax<=8'`.
Only that check's independently established proof supports promotion. `check`
does not consume overlay hypotheses as assumptions or automatically promote
an imported row.

Adapter tests: `python3 -Bm unittest tools.trace.test_adapters`.
