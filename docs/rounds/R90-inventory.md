# Round 90 Exhaustive `crates/ir-cli` Module & Test Inventory

- Source files: **134** (52,177 LOC)
- Test files: **69** (38,981 LOC)
- Rule: 100% of files assigned to one owner and explicit final disposition (`replaced` / `retained in owner` / `deleted-mcp` / `retired interface`). All 203 rows resolved in Round 90.
- **Cross-arm seam note:** `src/inspect/real.rs` and `src/inspect/executable.rs` feed both indexing (Arm A) and pseudocode inspection (Arm B). Arm A owns authoritative image admission (`ir-image`/`ir-index`/`ir-workbench::index_build`); Arm B consumes those projections without duplicating loader/admission code. `src/n64/learning.rs` feeds `learn/` (Arm C); Arm A owns N64 image/index admission only.

## Source Files (`crates/ir-cli/src/**`)

| File | LOC | Owner | Disposition | Target / Notes | Status |
|---|---:|---|---|---|---|
| `src/audit/mod.rs` | 152 | Arm A | replaced | S::index::audit (typed dispatch, budgets and coverage) | done |
| `src/audit/render.rs` | 149 | Arm A | retired interface | typed S::index::audit reports; legacy text/JSON transport retired | done |
| `src/audit/request.rs` | 251 | Arm A | replaced | S::index::audit guard/request types, I site coordinates; flag parser retired | done |
| `src/audit/rom_tables.rs` | 153 | Arm A | replaced | S::index::audit; bounded admitted words with disclosed premise | done |
| `src/challenge.rs` | 531 | Arm C | replaced | workbench/evidence/challenge + sdk/challenge | done |
| `src/check/cli.rs` | 493 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/check/isa.rs` | 275 | Arm C | replaced | sdk/check + workbench/claim | done |
| `src/check/lift.rs` | 249 | Arm C | replaced | sdk/check::N64Selector + workbench/claim | done |
| `src/check/mod.rs` | 182 | Arm C | replaced | sdk/check | done |
| `src/check/premise.rs` | 58 | Arm C | replaced | workbench/claim/caller + sdk/check | done |
| `src/check/receipts.rs` | 160 | Arm C | retained in owner | sdk/verify + workbench/claim/receipts | done |
| `src/check/render.rs` | 265 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/check/request.rs` | 240 | Arm C | replaced | sdk/check + workbench/claim | done |
| `src/check/seed.rs` | 88 | Arm C | replaced | sdk/check::reach_seed + sdk/concolic::VerifiedSeed | done |
| `src/check/solve.rs` | 86 | Arm C | replaced | sdk/check + workbench/claim | done |
| `src/check/tests.rs` | 148 | Arm C | replaced | sdk/tests/check_queries + check_coordinates | done |
| `src/compare.rs` | 1597 | Arm C | replaced | sdk/compare + workbench/claim | done |
| `src/concolic.rs` | 238 | Arm C | replaced | sdk/concolic | done |
| `src/concolic/args.rs` | 355 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/concolic/host.rs` | 96 | Arm C | retained in owner | sdk/concolic | done |
| `src/concolic/lift.rs` | 168 | Arm C | retained in owner | sdk/concolic | done |
| `src/concolic/render.rs` | 180 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/concolic/seed.rs` | 10 | Arm C | replaced | sdk/concolic::VerifiedSeed | done |
| `src/diff.rs` | 1187 | Arm A | replaced | I::diff exposed by S::index | done |
| `src/diff/tests.rs` | 561 | Arm A | replaced | I::diff::tests | done |
| `src/disasm.rs` | 146 | Arm B | replaced | ir-sdk::inspect::disasm + ir-cli/src/launch_inspect.rs | done |
| `src/emit.rs` | 249 | Arm C | replaced | sdk/emit | done |
| `src/eval/batch.rs` | 290 | Arm C | replaced | sdk/eval/batch + sdk/eval/selector | done |
| `src/eval/caller.rs` | 4 | Arm C | retained in owner | sdk/eval/batch | done |
| `src/eval/cli.rs` | 510 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/eval/guest.rs` | 286 | Arm C | retained in owner | sdk/eval/guest | done |
| `src/eval/loader.rs` | 7 | Arm C | retained in owner | sdk/eval + image::admit | done |
| `src/eval/mod.rs` | 393 | Arm C | replaced | sdk/eval | done |
| `src/eval/render.rs` | 523 | Arm C | replaced | sdk/eval/evidence | done |
| `src/eval/resolver.rs` | 4 | Arm C | replaced | sdk/eval/selector | done |
| `src/eval/seed.rs` | 119 | Arm C | replaced | sdk/concolic + sdk/eval | done |
| `src/eval/single.rs` | 323 | Arm C | replaced | sdk/eval/guest + sdk/eval/snapshot | done |
| `src/eval/snapshot.rs` | 45 | Arm C | retained in owner | sdk/eval/snapshot | done |
| `src/eval/standalone_eval.rs` | 188 | Arm C | retained in owner | sdk/eval/standalone | done |
| `src/eval/tests.rs` | 259 | Arm C | replaced | sdk/eval + sdk/tests/eval_guests | done |
| `src/eval_lift.rs` | 7 | Arm C | replaced | sdk/eval/guest | done |
| `src/export_lean.rs` | 355 | Arm C | replaced | sdk/lean + sdk/tests/verify_compare_lean + cli/self_test | done |
| `src/format.rs` | 51 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/guest.rs` | 121 | Arm C | retained in owner | sdk/eval + image | done |
| `src/image_bytes.rs` | 401 | Arm B | replaced | ir-sdk::inspect::bytes + ir-cli/src/launch_inspect.rs | done |
| `src/inspect.rs` | 1074 | Arm B | replaced | ir-sdk::inspect::{session,session::executable,session::cartridge} | done |
| `src/inspect/bound.rs` | 221 | Arm B | replaced | ir-sdk::inspect::target | done |
| `src/inspect/dossier.rs` | 191 | Arm B | replaced | ir-sdk::inspect::dossier | done |
| `src/inspect/executable.rs` | 782 | Arm A | replaced | W::index_build::executable, M::auth and S::index::binding; Arm B inspection | done |
| `src/inspect/fixture.rs` | 174 | Arm A | replaced | M::fixture::EmbeddedFixture → W::index_build::cartridge | done |
| `src/inspect/hybrid.rs` | 851 | Arm B | replaced | ir-sdk::inspect::session::hybrid | done |
| `src/inspect/hybrid/structured.rs` | 276 | Arm B | replaced | ir-sdk::inspect::session::hybrid::structured | done |
| `src/inspect/index.rs` | 938 | Arm A | replaced | S::index::IndexBuildRequest → W::index_build::{build,publish}, I::driver | done |
| `src/inspect/index/discovery.rs` | 681 | Arm A | replaced | W::index_build::discovery scheduling / resolver composition | done |
| `src/inspect/index/discovery/auth.rs` | 590 | Arm A | replaced | M::auth::AuthenticatedExecutable (ELF/PE authentication; overlapping RELA/JMPREL/RELR writes uncertified) | done |
| `src/inspect/index/discovery/authority.rs` | 170 | Arm A | retained in owner | I::whole::registrations::authority partition control and SCC conflicts | done |
| `src/inspect/l3_audit.rs` | 180 | Arm A | replaced | S::index::why::l3 | done |
| `src/inspect/options.rs` | 822 | Arm A | replaced | S::index::IndexBuildOptions / CLI launch_index.rs; legacy multiplexer retired, inspection flags Arm B | done |
| `src/inspect/real.rs` | 435 | Arm A | replaced | M admission, W::index_build::cartridge, S::Program and S::index::binding; Arm B inspection | done |
| `src/inspect/report.rs` | 1034 | Arm B | replaced | ir-sdk::inspect::report | done |
| `src/inspect/rom.rs` | 155 | Arm A | replaced | M admission / W::index_build::cartridge (bounded GBA discovery) | done |
| `src/inspect/slice_view.rs` | 435 | Arm B | replaced | ir-sdk::inspect::slice | done |
| `src/inspect/slice_view/tests.rs` | 281 | Arm B | replaced | ir-sdk::inspect::slice::tests | done |
| `src/inspect/smt_prune.rs` | 451 | Arm B | replaced | ir-sdk::inspect::prune + ir-report::pseudo::proof | done |
| `src/inspect/specialize_view.rs` | 264 | Arm B | replaced | ir-sdk::inspect::specialize | done |
| `src/inspect/target.rs` | 29 | Arm A | replaced | S::Program, S::index::binding, W::index_build::IndexSource; Arm B inspection | done |
| `src/learn.rs` | 1215 | Arm C | replaced | sdk/learn + sat/machine/learning + workbench/evidence/learn | done |
| `src/learn/image.rs` | 259 | Arm C | replaced | sdk/learn/image + workbench/evidence/learn/n64 | done |
| `src/learn/scaffold.rs` | 284 | Arm C | replaced | workbench/evidence/learn/scaffold | done |
| `src/learn/symbolic.rs` | 297 | Arm C | replaced | sat/machine/learning/symbolic | done |
| `src/learn/tests.rs` | 781 | Arm C | replaced | sdk/learn/tests + sat/machine/learning + sdk/tests/learn_images | done |
| `src/learn/tree.rs` | 290 | Arm C | replaced | sat/machine/learning/tree | done |
| `src/learn/wire.rs` | 161 | Arm C | replaced | workbench/evidence/learn/wire | done |
| `src/lib.rs` | 491 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/main.rs` | 3 | Arm C | replaced | cli/main + cli/self_test | done |
| `src/mcp/check.rs` | 379 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/compare.rs` | 56 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/evaluate.rs` | 356 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/explain.rs` | 86 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/inspect.rs` | 355 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/mod.rs` | 529 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/overlay.rs` | 437 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/patch.rs` | 687 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/query.rs` | 273 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/registry.rs` | 205 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/schema.rs` | 239 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/mcp/startup.rs` | 209 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `src/n64.rs` | 1798 | Arm A | replaced | M::n64, W::index_build::cartridge, S::index::{IndexBuildRequest,n64}; separate command retired | done |
| `src/n64/dossier.rs` | 175 | Arm A | replaced | S::index::n64::dossier | done |
| `src/n64/fixture.rs` | 140 | Arm A | replaced | M::fixture::n64 / W::index_build::cartridge | done |
| `src/n64/learning.rs` | 124 | Arm A | retained in owner (C) | Arm C learning adapter, not an index ingress; no second builder | done |
| `src/n64/report.rs` | 302 | Arm A | replaced | S::index::n64::report | done |
| `src/opt.rs` | 540 | Arm C | replaced | sdk/opt | done |
| `src/output.rs` | 96 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/overlay.rs` | 984 | Arm A | replaced | S::index::overlay and S::workspace; W::workspace::tx / I::overlay; proposals not premises | done |
| `src/overlay/c_header.rs` | 506 | Arm A | replaced | S::index::overlay::c_header (ABI-checked, untrusted proposals) | done |
| `src/overlay/dwarf.rs` | 311 | Arm A | replaced | M::dwarf::decode + S::index::overlay::dwarf (bounded, untrusted proposals) | done |
| `src/patch.rs` | 646 | Arm A | replaced | S::patch persistent edits, export, impact; W::workspace::patches and M patches | done |
| `src/proof.rs` | 1160 | Arm C | replaced | workbench/evidence/proof + sdk/verify/evidence | done |
| `src/proof/proposal.rs` | 545 | Arm C | replaced | workbench/evidence/proof/proposal + sdk/tests/receipt_proposal | done |
| `src/query.rs` | 456 | Arm A | replaced | S::index::query::{execute,batch,search_image_report}, I::WorkspaceSession, offline profile subset in launch_index.rs | done |
| `src/query/tests.rs` | 241 | Arm A | replaced | S integration batch coverage | done |
| `src/runtime/gba.rs` | 1083 | Arm C | replaced | sdk/live/{mgba,observe} | done |
| `src/runtime/gdb.rs` | 741 | Arm C | retained in owner | sdk/live/gdb | done |
| `src/runtime/live.rs` | 663 | Arm C | replaced | sdk/live/{session,observe} | done |
| `src/runtime/mod.rs` | 657 | Arm C | replaced | sdk/live | done |
| `src/runtime/process.rs` | 17 | Arm C | retained in owner | sdk/live/{process,linux} | done |
| `src/runtime/render.rs` | 294 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/runtime/render/text.rs` | 458 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/scorecard.rs` | 61 | Arm A | retained in owner | I::scorecard, S::index::{index_scorecard,index_function_scorecard}; standalone command retired | done |
| `src/search_image.rs` | 295 | Arm B | replaced | ir-sdk::inspect::search + ir-cli/src/launch_inspect.rs | done |
| `src/standalone.rs` | 79 | Arm C | replaced | sdk/standalone + core/text | done |
| `src/target.rs` | 209 | Arm A | replaced | S::index::binding and W::workspace::{Identity,Binding} | done |
| `src/trace_audit.rs` | 557 | Arm A | replaced | I::trace::audit and W::trace, S::index::trace::trace_audit; launch_index.rs | done |
| `src/trace_audit/verify.rs` | 264 | Arm A | retained in owner | I::trace::audit::verify | done |
| `src/trace_diff.rs` | 552 | Arm A | replaced | I::trace::diff, W::trace and S::index::trace::trace_diff | done |
| `src/trace_import.rs` | 275 | Arm A | replaced | W::trace, S::index::trace::{trace_import,import_file,import_jsonl}, I::trace | done |
| `src/verify.rs` | 1803 | Arm C | replaced | sdk/verify/subject + sdk/verify/tests | done |
| `src/verify/cli.rs` | 497 | Arm C | retired interface | CLI-only syntax, output dispatch or presentation | done |
| `src/verify/contract.rs` | 884 | Arm C | replaced | sdk/verify/contract | done |
| `src/verify/demo.rs` | 430 | Arm C | replaced | sdk/verify/demo | done |
| `src/verify/demo/helpers.rs` | 205 | Arm C | replaced | sdk/verify/demo/helpers | done |
| `src/verify/demo/loops.rs` | 295 | Arm C | replaced | sdk/verify/demo/loops | done |
| `src/verify/demo/tests.rs` | 375 | Arm C | replaced | sdk/verify/demo/tests | done |
| `src/verify/evidence.rs` | 410 | Arm C | replaced | sdk/verify/evidence + workbench/claim/receipts/bindings | done |
| `src/verify/export.rs` | 174 | Arm C | retained in owner | sdk/verify + workbench/claim/publication | done |
| `src/verify/load.rs` | 245 | Arm C | replaced | sdk/verify/load | done |
| `src/verify/parametric.rs` | 763 | Arm C | retained in owner | sat/spec/parametric + workbench/claim/publication | done |
| `src/verify/proofs.rs` | 92 | Arm C | retained in owner | sdk/verify::{describe_certificate,retire_package_dirs,publish_checked} + workbench/claim/publication | done |
| `src/verify/scaffold.rs` | 319 | Arm C | replaced | sdk/verify/scaffold | done |
| `src/why.rs` | 639 | Arm A | replaced | S::index::why; receipt bindings converge on Arm C at join | done |
| `src/why/indirect.rs` | 166 | Arm A | replaced | S::index::why::indirect | done |
| `src/why/text.rs` | 151 | Arm A | replaced | S::index::why::text | done |
| `src/workspace.rs` | 721 | Arm A | replaced | S::workspace, W::workspace::{generation,refresh,tx,project_semantic_digest}; generation preview/commit, typed accept/revoke, stale caches | done |

## Test Files (`crates/ir-cli/tests/**`)

| File | LOC | Owner | Disposition | Target / Notes | Status |
|---|---:|---|---|---|---|
| `tests/adversarial_surface.rs` | 265 | Arm C | replaced | check_integrity check_coordinates [A:overlay/patch] | done |
| `tests/audit.rs` | 757 | Arm A | replaced | tests: `audit_contracts` | done |
| `tests/challenge.rs` | 385 | Arm C | replaced | challenge_phase [A:why/import] | done |
| `tests/check_queries.rs` | 685 | Arm C | replaced | check_queries check_names check_coordinates emerald_checks | done |
| `tests/cli.rs` | 674 | Arm C | replaced | verify_benchmarks verify_w1_receipts check_queries opt_pipeline learn_images eval_guests verify_compare_lean [A:index/scorecard, B:inspection, launcher:help/exit] | done |
| `tests/concolic_benchmarks.rs` | 763 | Arm C | replaced | concolic_benchmarks eval_concolic | done |
| `tests/crc32c_compare.rs` | 754 | Arm C | replaced | compare_crc32c | done |
| `tests/emerald_gameplay.rs` | 594 | Arm C | replaced | emerald_gameplay | done |
| `tests/emerald_guarded_project.rs` | 12 | Arm A | replaced | tests: `why_emerald_guarded_project` | done |
| `tests/emerald_receipt.rs` | 328 | Arm C | replaced | emerald_receipt | done |
| `tests/emerald_runtime.rs` | 513 | Arm C | replaced | emerald_runtime | done |
| `tests/eval.rs` | 2245 | Arm C | replaced | eval_guests eval_concolic eval_support/boundaries [B:residual/specialization, A:indices] | done |
| `tests/gdbserver_live.rs` | 789 | Arm C | replaced | gdbserver_live | done |
| `tests/image_bytes.rs` | 169 | Arm B | replaced | ir-sdk/tests/image_bytes_round90.rs | done |
| `tests/import_callbacks.rs` | 1971 | Arm A | replaced | tests: `index_import_callbacks` | done |
| `tests/inspect.rs` | 2370 | Arm B | replaced | ir-sdk/tests/inspect_round90.rs (+ receipt_projects, emerald_receipt) | done |
| `tests/inspect_fixture.rs` | 288 | Arm B | replaced | ir-sdk/tests/inspect_fixture.rs | done |
| `tests/inspect_slice_specialize.rs` | 503 | Arm B | replaced | ir-sdk/tests/inspect_slice_specialize.rs | done |
| `tests/isa_safety.rs` | 1135 | Arm C | replaced | isa_safety | done |
| `tests/link.rs` | 1461 | Arm A | replaced | tests: `link_authority` | done |
| `tests/mcp/check.rs` | 453 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/evaluate.rs` | 217 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/helpers.rs` | 153 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/inspection.rs` | 182 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/main.rs` | 29 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/patch.rs` | 177 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/query.rs` | 415 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/runtime_overlay.rs` | 320 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/mcp/startup.rs` | 378 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/metamorphic.rs` | 336 | Arm C | replaced | metamorphic_semantics | done |
| `tests/n64.rs` | 670 | Arm A | replaced | tests: `n64_fixture` | done |
| `tests/n64_exec.rs` | 535 | Arm C | replaced | eval_n64_exec | done |
| `tests/n64_image.rs` | 359 | Arm A | replaced | tests: `image::n64_image`, `n64_image`, `n64_receipts` | done |
| `tests/o32_fixture.rs` | 80 | Arm A | replaced | tests: `image::o32_fixture` | done |
| `tests/opt.rs` | 140 | Arm C | replaced | opt_pipeline | done |
| `tests/patch_impact.rs` | 1394 | Arm A | replaced | tests: `patch_impact` | done |
| `tests/patch_matrix.rs` | 476 | Arm A | replaced | tests: `patch_matrix` | done |
| `tests/patch_round68.rs` | 1098 | Arm A | replaced | tests: `patch_round68` | done |
| `tests/pclmul_compare.rs` | 414 | Arm C | replaced | compare_pclmul | done |
| `tests/pe.rs` | 1008 | Arm A | replaced | tests: `pe_authority` | done |
| `tests/qemu_patch_live.rs` | 280 | Arm C | replaced | qemu_patch_live | done |
| `tests/r88_diagnostics.rs` | 199 | Arm C | replaced | r88_authority check_coordinates check_queries [B:query diagnostics] | done |
| `tests/receipt_boundaries.rs` | 159 | Arm C | replaced | receipt_boundaries | done |
| `tests/receipt_machine_replay.rs` | 1032 | Arm C | replaced | receipt_machine_replay | done |
| `tests/relocated_cli_soundness.rs` | 385 | Arm A | replaced | tests: `overlay_soundness` | done |
| `tests/round70_features.rs` | 337 | Arm C | replaced | compare_ram_integrity eval_concolic [A:patch/overlay, B:disasm/around] | done |
| `tests/round71_integrity.rs` | 739 | Arm C | replaced | runtime_linux_integrity check_integrity verify_w1_receipts [A:scorecard/staging, B:export] | done |
| `tests/round71_phase_b.rs` | 713 | Arm C | replaced | challenge_phase live_sessions live_gdb_revision [A:workspace, B:around] | done |
| `tests/round76_prealpha.rs` | 604 | Arm C | replaced | compare_ram_integrity verify_compare_lean check_integrity [A:patch/staging, B:disasm] | done |
| `tests/round79_fixes.rs` | 420 | Arm C | replaced | compare_ram_integrity check_integrity [A:index staging, B:D14 ELF explicit selection] | done |
| `tests/runtime.rs` | 959 | Arm C | replaced | runtime_linux runtime_linux_integrity live_sessions | done |
| `tests/search_image.rs` | 698 | Arm B | replaced | ir-sdk/tests/search_image_round90.rs | done |
| `tests/support/contract_matrix.rs` | 709 | Arm C | replaced | eval_guests check_coordinates compare_loaded_images [A:boot/ELF/PE numeric admission matrix; B:pseudo] | done |
| `tests/support/eval_elf.rs` | 422 | Arm C | replaced | eval_support/elf | done |
| `tests/support/guarded.rs` | 59 | Arm C | replaced | emerald_receipt receipt_projects | done |
| `tests/support/guest_coordinates.rs` | 253 | Arm C | replaced | eval_guests check_coordinates learn_images eval_support/boundaries [A:archive coordinates, B:mode] | done |
| `tests/support/live_gdb.rs` | 143 | Arm C | replaced | runtime_support/live_gdb | done |
| `tests/support/mcp_client.rs` | 178 | Arm C | deleted-mcp | MCP removed W1 (annex) | done |
| `tests/support/o32_receipts.rs` | 353 | Arm C | replaced | receipt_o32 | done |
| `tests/support/ram_receipts.rs` | 610 | Arm C | replaced | receipt_ram | done |
| `tests/support/runtime_elf.rs` | 124 | Arm C | replaced | runtime_support/elf | done |
| `tests/trace.rs` | 1018 | Arm A | replaced | tests: `trace_semantics`, `index_trace` | done |
| `tests/two_build.rs` | 344 | Arm A | replaced | tests: `diff_two_build` | done |
| `tests/verify_benchmarks.rs` | 883 | Arm C | replaced | verify_benchmarks | done |
| `tests/why.rs` | 269 | Arm A | replaced | tests: `why_machine` | done |
| `tests/workbench.rs` | 516 | Arm A | replaced | tests: `workbench_cartridge` | done |
| `tests/x64_avx2_fma_r73.rs` | 177 | Arm C | replaced | eval_x64_modern | done |
| `tests/x64_modern_r72.rs` | 808 | Arm C | replaced | eval_x64_modern | done |
| `tests/x86_benchmarks.rs` | 95 | Arm C | replaced | isa_x86_benchmarks | done |

## LOC Balance Summary

| Owner | Src LOC | Test LOC | Total LOC |
|---|---:|---:|---:|
| Arm A | 16,687 | 11,818 | 28,505 |
| Arm B | 5,920 | 4,028 | 9,948 |
| Arm C | 29,570 | 23,135 | 52,705 |
