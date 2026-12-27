# Round 90 Exhaustive `crates/ir-cli` Module & Test Inventory

- Source files: **134** (52,177 LOC)
- Test files: **69** (38,981 LOC)
- Rule: 100% of files assigned to one owner and explicit disposition (`pending` -> updated to `replaced` / `retained in owner` / `deleted-mcp` / `retired-interface` as waves finish).
- **Cross-arm seam note:** `src/inspect/real.rs` and `src/inspect/executable.rs` feed both indexing (Arm A) and pseudocode inspection (Arm B). Arm A owns authoritative image admission (`ir-image`/`ir-index`/`ir-workbench::index_build`); Arm B consumes those projections without duplicating loader/admission code. `src/n64/learning.rs` feeds `learn/` (Arm C); Arm A owns N64 image/index admission only.

## Source Files (`crates/ir-cli/src/**`)

| File | LOC | Owner | Disposition | Target / Notes | Status |
|---|---:|---|---|---|---|
| `src/audit/mod.rs` | 152 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/audit/render.rs` | 149 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/audit/request.rs` | 251 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/audit/rom_tables.rs` | 153 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/challenge.rs` | 531 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/check/cli.rs` | 493 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/isa.rs` | 275 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/lift.rs` | 249 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/mod.rs` | 182 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/premise.rs` | 58 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/receipts.rs` | 160 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/render.rs` | 265 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/request.rs` | 240 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/seed.rs` | 88 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/solve.rs` | 86 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/check/tests.rs` | 148 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/compare.rs` | 1597 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/concolic.rs` | 238 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/concolic/args.rs` | 355 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/concolic/host.rs` | 96 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/concolic/lift.rs` | 168 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/concolic/render.rs` | 180 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/concolic/seed.rs` | 10 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/diff.rs` | 1187 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/diff/tests.rs` | 561 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/disasm.rs` | 146 | Arm B | extract (W2) | Consolidate with ir-sdk::inspect::{disasm,bytes,search} + launch_inspect.rs | pending |
| `src/emit.rs` | 249 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/eval/batch.rs` | 290 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/caller.rs` | 4 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/cli.rs` | 510 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/guest.rs` | 286 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/loader.rs` | 7 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/mod.rs` | 393 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/render.rs` | 523 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/resolver.rs` | 4 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/seed.rs` | 119 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/single.rs` | 323 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/snapshot.rs` | 45 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/standalone_eval.rs` | 188 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval/tests.rs` | 259 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/eval_lift.rs` | 7 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/export_lean.rs` | 355 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/format.rs` | 51 | Arm C | replace-launcher (W2) | Replace with thin `custom-ir` launcher (<=3k LOC, dep: ir-sdk only, no src/lib.rs) | pending |
| `src/guest.rs` | 121 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/image_bytes.rs` | 401 | Arm B | extract (W2) | Consolidate with ir-sdk::inspect::{disasm,bytes,search} + launch_inspect.rs | pending |
| `src/inspect.rs` | 1074 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/bound.rs` | 221 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/dossier.rs` | 191 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/executable.rs` | 782 | Arm A | extract (W1/W2) | Authoritative ELF/PE/GBA/ROM admission & audit -> ir-image / ir-index / ir-workbench::index_build | pending |
| `src/inspect/fixture.rs` | 174 | Arm A | extract (W1/W2) | Authoritative ELF/PE/GBA/ROM admission & audit -> ir-image / ir-index / ir-workbench::index_build | pending |
| `src/inspect/hybrid.rs` | 851 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/hybrid/structured.rs` | 276 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/index.rs` | 938 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/inspect/index/discovery.rs` | 681 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/inspect/index/discovery/auth.rs` | 590 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/inspect/index/discovery/authority.rs` | 170 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/inspect/l3_audit.rs` | 180 | Arm A | extract (W1/W2) | Authoritative ELF/PE/GBA/ROM admission & audit -> ir-image / ir-index / ir-workbench::index_build | pending |
| `src/inspect/options.rs` | 822 | Arm A | extract (W1/W2) | Authoritative ELF/PE/GBA/ROM admission & audit -> ir-image / ir-index / ir-workbench::index_build | pending |
| `src/inspect/real.rs` | 435 | Arm A | extract (W1/W2) | Authoritative ELF/PE/GBA/ROM admission & audit -> ir-image / ir-index / ir-workbench::index_build | pending |
| `src/inspect/report.rs` | 1034 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/rom.rs` | 155 | Arm A | extract (W1/W2) | Authoritative ELF/PE/GBA/ROM admission & audit -> ir-image / ir-index / ir-workbench::index_build | pending |
| `src/inspect/slice_view.rs` | 435 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/slice_view/tests.rs` | 281 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/smt_prune.rs` | 451 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/specialize_view.rs` | 264 | Arm B | extract (W1/W2) | CanonicalBody + pseudo v2 AST/zoom/JSON v2/strict -> ir-analysis / ir-report::pseudo / ir-sdk::inspect | pending |
| `src/inspect/target.rs` | 29 | Arm A | extract (W1/W2) | Authoritative ELF/PE/GBA/ROM admission & audit -> ir-image / ir-index / ir-workbench::index_build | pending |
| `src/learn.rs` | 1215 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/learn/image.rs` | 259 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/learn/scaffold.rs` | 284 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/learn/symbolic.rs` | 297 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/learn/tests.rs` | 781 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/learn/tree.rs` | 290 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/learn/wire.rs` | 161 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/lib.rs` | 491 | Arm C | replace-launcher (W2) | Replace with thin `custom-ir` launcher (<=3k LOC, dep: ir-sdk only, no src/lib.rs) | pending |
| `src/main.rs` | 3 | Arm C | replace-launcher (W2) | Replace with thin `custom-ir` launcher (<=3k LOC, dep: ir-sdk only, no src/lib.rs) | pending |
| `src/mcp/check.rs` | 379 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/compare.rs` | 56 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/evaluate.rs` | 356 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/explain.rs` | 86 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/inspect.rs` | 355 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/mod.rs` | 529 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/overlay.rs` | 437 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/patch.rs` | 687 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/query.rs` | 273 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/registry.rs` | 205 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/schema.rs` | 239 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/mcp/startup.rs` | 209 | Arm C | delete-mcp (W1) | Delete legacy MCP server/transport completely after rescuing behavioral assertions | pending |
| `src/n64.rs` | 1798 | Arm A | extract (W2) | Unify N64 admission/indexing/dossier into ir-image/ir-index/ir-workbench/ir-sdk::index | pending |
| `src/n64/dossier.rs` | 175 | Arm A | extract (W2) | Unify N64 admission/indexing/dossier into ir-image/ir-index/ir-workbench/ir-sdk::index | pending |
| `src/n64/fixture.rs` | 140 | Arm A | extract (W2) | Unify N64 admission/indexing/dossier into ir-image/ir-index/ir-workbench/ir-sdk::index | pending |
| `src/n64/learning.rs` | 124 | Arm A | extract (W2) | N64 learning glue -> coordinate with Arm C learn/ | pending |
| `src/n64/report.rs` | 302 | Arm A | extract (W2) | Unify N64 admission/indexing/dossier into ir-image/ir-index/ir-workbench/ir-sdk::index | pending |
| `src/opt.rs` | 540 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/output.rs` | 96 | Arm C | replace-launcher (W2) | Replace with thin `custom-ir` launcher (<=3k LOC, dep: ir-sdk only, no src/lib.rs) | pending |
| `src/overlay.rs` | 984 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/overlay/c_header.rs` | 506 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/overlay/dwarf.rs` | 311 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/patch.rs` | 646 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/proof.rs` | 1160 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/proof/proposal.rs` | 545 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/query.rs` | 456 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/query/tests.rs` | 241 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/runtime/gba.rs` | 1083 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/runtime/gdb.rs` | 741 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/runtime/live.rs` | 663 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/runtime/mod.rs` | 657 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/runtime/process.rs` | 17 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/runtime/render.rs` | 294 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/runtime/render/text.rs` | 458 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/scorecard.rs` | 61 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/search_image.rs` | 295 | Arm B | extract (W2) | Consolidate with ir-sdk::inspect::{disasm,bytes,search} + launch_inspect.rs | pending |
| `src/standalone.rs` | 79 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/target.rs` | 209 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/trace_audit.rs` | 557 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/trace_audit/verify.rs` | 264 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/trace_diff.rs` | 552 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/trace_import.rs` | 275 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/verify.rs` | 1803 | Arm C | extract (W1/W2) | ir-core::text / ir-passes / ir-sat / ir-workbench / ir-sdk | pending |
| `src/verify/cli.rs` | 497 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/contract.rs` | 884 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/demo.rs` | 430 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/demo/helpers.rs` | 205 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/demo/loops.rs` | 295 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/demo/tests.rs` | 375 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/evidence.rs` | 410 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/export.rs` | 174 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/load.rs` | 245 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/parametric.rs` | 763 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/proofs.rs` | 92 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/verify/scaffold.rs` | 319 | Arm C | extract (W1/W2) | ir-sat::{spec,machine} / ir-workbench::{claim,evidence} / ir-sdk::{verify,compare,check,concolic,eval,learn,live} | pending |
| `src/why.rs` | 639 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |
| `src/why/indirect.rs` | 166 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/why/text.rs` | 151 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch} | pending |
| `src/workspace.rs` | 721 | Arm A | extract (W1/W2) | ir-image / ir-index / ir-workbench::{index_build,workspace,trace} / ir-sdk::{index,workspace,patch,target} | pending |

## Test Files (`crates/ir-cli/tests/**`)

| File | LOC | Owner | Disposition | Target / Notes | Status |
|---|---:|---|---|---|---|
| `tests/adversarial_surface.rs` | 265 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/audit.rs` | 757 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/challenge.rs` | 385 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/check_queries.rs` | 685 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/cli.rs` | 674 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/concolic_benchmarks.rs` | 763 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/crc32c_compare.rs` | 754 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/emerald_gameplay.rs` | 594 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/emerald_guarded_project.rs` | 12 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/emerald_receipt.rs` | 328 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/emerald_runtime.rs` | 513 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/eval.rs` | 2245 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/gdbserver_live.rs` | 789 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/image_bytes.rs` | 169 | Arm B | ledger-migrate (W2) | Migrate invariants to ir-analysis / ir-report / ir-sdk::{pseudo,report,inspect} tests | pending |
| `tests/import_callbacks.rs` | 1971 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/inspect.rs` | 2370 | Arm B | ledger-migrate (W2) | Migrate invariants to ir-analysis / ir-report / ir-sdk::{pseudo,report,inspect} tests | pending |
| `tests/inspect_fixture.rs` | 288 | Arm B | ledger-migrate (W2) | Migrate invariants to ir-analysis / ir-report / ir-sdk::{pseudo,report,inspect} tests | pending |
| `tests/inspect_slice_specialize.rs` | 503 | Arm B | ledger-migrate (W2) | Migrate invariants to ir-analysis / ir-report / ir-sdk::{pseudo,report,inspect} tests | pending |
| `tests/isa_safety.rs` | 1135 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/link.rs` | 1461 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/mcp/check.rs` | 453 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/evaluate.rs` | 217 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/helpers.rs` | 153 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/inspection.rs` | 182 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/main.rs` | 29 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/patch.rs` | 177 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/query.rs` | 415 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/runtime_overlay.rs` | 320 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/mcp/startup.rs` | 378 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/metamorphic.rs` | 336 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/n64.rs` | 670 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/n64_exec.rs` | 535 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/n64_image.rs` | 359 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/o32_fixture.rs` | 80 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/opt.rs` | 140 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/patch_impact.rs` | 1394 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/patch_matrix.rs` | 476 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/patch_round68.rs` | 1098 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/pclmul_compare.rs` | 414 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/pe.rs` | 1008 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/qemu_patch_live.rs` | 280 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/r88_diagnostics.rs` | 199 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/receipt_boundaries.rs` | 159 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/receipt_machine_replay.rs` | 1032 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/relocated_cli_soundness.rs` | 385 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/round70_features.rs` | 337 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/round71_integrity.rs` | 739 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/round71_phase_b.rs` | 713 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/round76_prealpha.rs` | 604 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/round79_fixes.rs` | 420 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/runtime.rs` | 959 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/search_image.rs` | 698 | Arm B | ledger-migrate (W2) | Migrate invariants to ir-analysis / ir-report / ir-sdk::{pseudo,report,inspect} tests | pending |
| `tests/support/contract_matrix.rs` | 709 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/support/eval_elf.rs` | 422 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/support/guarded.rs` | 59 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/support/guest_coordinates.rs` | 253 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/support/live_gdb.rs` | 143 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/support/mcp_client.rs` | 178 | Arm C | retire-mcp-test (W1) | Rescue behavioral contract cases into SDK/owner tests, then delete MCP transport test | pending |
| `tests/support/o32_receipts.rs` | 353 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/support/ram_receipts.rs` | 610 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/support/runtime_elf.rs` | 124 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/trace.rs` | 1018 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/two_build.rs` | 344 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/verify_benchmarks.rs` | 883 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/why.rs` | 269 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/workbench.rs` | 516 | Arm A | ledger-migrate (W2) | Migrate semantic invariants to ir-image / ir-index / ir-workbench / ir-sdk::tests | pending |
| `tests/x64_avx2_fma_r73.rs` | 177 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/x64_modern_r72.rs` | 808 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |
| `tests/x86_benchmarks.rs` | 95 | Arm C | ledger-migrate (W2) | Split round/mixed files by invariant; migrate to ir-sat / ir-workbench / ir-sdk tests; retire obsolete CLI-flag assertions | pending |

## LOC Balance Summary

| Owner | Src LOC | Test LOC | Total LOC |
|---|---:|---:|---:|
| Arm A | 16,687 | 11,818 | 28,505 |
| Arm B | 5,920 | 4,028 | 9,948 |
| Arm C | 29,570 | 23,135 | 52,705 |
