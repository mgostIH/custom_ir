# Round 49 Open-Site Causal Census & Budget-Rescue Ablation

Controlled, read-only study run across 7 corpora (`GeometryDash.linked`,
`GeometryDash.linked+optin`, `fmod.alone`, `sqlite3.alone`, `emerald`,
`sm64-default`, `rust_hard`) using `tools/r49_open_census.py` and the opt-in
multi-pass `IR_FLOW_CENSUS_OUT` sidecar in
`crates/ir-index/src/whole/codeptr/flow.rs` (zero default V29 schema or
behavior changes).

## 1. Index-level `--open-breakdown --by-loss`

| Corpus | Open | Top blockers | Budget caps | Shapes |
| --- | ---: | --- | --- | --- |
| `GeometryDash.linked` | 24,877 | `intervening_call_clobber`=5845, `budget_exhausted`=5531, `unresolved_receiver`=3771, `missing_caller_binding`=2143, `unresolved_parent_identity`=1851, `external_boundary`=1734 | `register_queue`=3066, `member_tables`=1071, `join_work`=501, `operand_depth`=432, `work`=245, `field_depth`=210, `providers`=5, `slice_fuel`=1 | `vptr_slot`=22638, `native_return_encoding`=1836, `computed_call`=229, `import_coordinate`=92, `indirect_jump`=82 |
| `GeometryDash.linked+optin` | 23,488 | `budget_exhausted`=5535, `intervening_call_clobber`=4267, `unresolved_receiver`=3771, `missing_caller_binding`=2143, `unknown_stack_extent`=1854, `unresolved_parent_identity`=1851 | `register_queue`=3070, `member_tables`=1071, `join_work`=501, `operand_depth`=432, `work`=245, `field_depth`=210, `providers`=5, `slice_fuel`=1 | `vptr_slot`=21249, `native_return_encoding`=1836, `computed_call`=229, `import_coordinate`=92, `indirect_jump`=82 |
| `fmod.alone` | 1,475 | `unresolved_receiver`=709, `budget_exhausted`=267, `unknown_stack_extent`=212, `missing_caller_binding`=102, `unresolved_parent_identity`=50, `incompatible_branch_alternatives`=47 | `member_tables`=139, `operand_depth`=113, `register_queue`=11, `field_depth`=4 | `vptr_slot`=652, `native_return_encoding`=570, `computed_call`=219, `indirect_jump`=31, `trampoline_call`=3 |
| `sqlite3.alone` | 737 | `budget_exhausted`=248, `unresolved_receiver`=224, `unknown_stack_extent`=106, `mutable_registration_lookup`=64, `unresolved_parent_identity`=49, `missing_caller_binding`=23 | `operand_depth`=189, `field_depth`=52, `forwarding_depth`=3, `register_queue`=3, `work`=1 | `vptr_slot`=400, `native_return_encoding`=183, `computed_call`=145, `indirect_jump`=9 |
| `emerald` | 765 | `unresolved_receiver`=742, `mutable_registration_lookup`=16, `missing_caller_binding`=6, `budget_exhausted`=1 | `join_work`=1 | `native_return_encoding`=475, `trampoline_call`=151, `indirect_jump`=139 |
| `sm64-default` | 319 | `unresolved_receiver`=233, `unvalidated_table_prefix`=82, `mutable_registration_lookup`=3, `missing_caller_binding`=1 | — | `native_return_encoding`=211, `indirect_jump`=82, `computed_call`=26 |
| `rust_hard` | 119 | `unresolved_receiver`=73, `unknown_stack_extent`=15, `missing_caller_binding`=10, `mutable_registration_lookup`=10, `intervening_call_clobber`=5, `incompatible_branch_alternatives`=3 | `operand_depth`=2 | `native_return_encoding`=72, `computed_call`=36, `vptr_slot`=8, `indirect_jump`=3 |

## 2. Multi-pass `FlowCensus` sidecar (exact site accounting)

Every open site on all 6 little-endian corpora is accounted for (`Flow open == Open`, `0` dropped by the `1,024`/function frontier cap). `sm64-default` exits `flow::resolve` before the per-site loop (`word_format` big-endian guard) so it produces no sidecar row.

| Corpus | Flow open | Corrob | Per-fn cap drops | Query rejections | Budget → structural (`work.stop`) | Structural blockers | Table/Cap |
| --- | ---: | ---: | ---: | --- | --- | --- | --- |
| `GeometryDash.linked` | 24,877 | 5,838 | 0 | `no_block_target`=5133, `no_site`=1916, `target_not_load`=121, `origin_shape_mismatch`=94 | `member_tables::none`=816, `register_queue::none`=336, `work::InterveningCallClobber`=152, `member_tables::UnresolvedParentIdentity`=148, `field_depth::none`=115, `operand_depth::none`=66 | `InterveningCallClobber`=5806, `MissingCallerBinding`=2065, `UnresolvedParentIdentity`=1851, `ExternalBoundary`=1734, `UnresolvedReceiver`=1532, `UnknownStackExtent`=1215 | `unvalidated_table_prefix`=53 |
| `GeometryDash.linked+optin` | 23,488 | 7,227 | 0 | `no_block_target`=5133, `no_site`=1916, `target_not_load`=121, `origin_shape_mismatch`=94 | `member_tables::none`=816, `register_queue::none`=340, `work::InterveningCallClobber`=152, `member_tables::UnresolvedParentIdentity`=148, `field_depth::none`=115, `operand_depth::none`=66 | `InterveningCallClobber`=4228, `MissingCallerBinding`=2065, `UnresolvedParentIdentity`=1851, `ExternalBoundary`=1734, `UnresolvedReceiver`=1532, `UnknownStackExtent`=1381 | `unvalidated_table_prefix`=53 |
| `fmod.alone` | 1,475 | 8 | 0 | `no_site`=581, `no_block_target`=385, `origin_shape_mismatch`=35, `target_not_load`=32, `invalid_slot_offset`=14, `wrong_transfer_or_ext`=3 | `member_tables::none`=122, `member_tables::InterveningCallClobber`=14, `operand_depth::none`=7, `operand_depth::InterveningCallClobber`=4, `operand_depth::UnknownAddressStore`=3, `field_depth::none`=2 | `MissingCallerBinding`=98, `UnresolvedParentIdentity`=50, `UnknownStackExtent`=40, `InterveningCallClobber`=39, `UnknownAddressStore`=20, `ExternalBoundary`=5 | `unvalidated_table_prefix`=3 |
| `sqlite3.alone` | 737 | 1,655 | 0 | `no_block_target`=206, `no_site`=188, `origin_shape_mismatch`=67, `target_not_load`=6 | `operand_depth::none`=52, `operand_depth::UnknownAddressStore`=27, `field_depth::UnknownStackExtent`=23, `field_depth::none`=23, `operand_depth::UnknownStackExtent`=7, `operand_depth::UnresolvedParentIdentity`=7 | `UnresolvedParentIdentity`=49, `UnknownStackExtent`=29, `MissingCallerBinding`=19, `UnresolvedReceiver`=14, `ExternalBoundary`=4, `UnknownAddressStore`=4 | — |
| `emerald` | 765 | 1 | 0 | `no_site`=614, `wrong_transfer_or_ext`=151 | — | — | — |
| `rust_hard` | 119 | 1 | 0 | `no_site`=72, `no_block_target`=17, `origin_shape_mismatch`=10, `target_not_load`=1 | `operand_depth::none`=2 | `MissingCallerBinding`=9, `InterveningCallClobber`=5, `UnknownStackExtent`=2, `ExternalBoundary`=1 | — |

Key observation: `no_block_target` (`5,133` on `GeometryDash.linked`, `385` on `fmod.alone`, `206` on `sqlite3.alone`, `17` on `rust_hard`) accounts for **20.6%** of GeometryDash's open sites — previously collapsed under generic `UnresolvedReceiver` or `register_queue`/`operand_depth` budget noise.

## 3. Native-return rejection breakdown (`native_return_encoding` = 3,347 total)

| Corpus | Total native returns | Top rejection reasons |
| --- | ---: | --- |
| `GeometryDash.linked` | 1,836 | `pointer_store_before_load`=715, `call_argument`=446, `argument_conflict`=384, `branch_condition_before_load`=94, `stack_unknown`=86 |
| `fmod.alone` | 570 | `pointer_store_before_load`=296, `call_argument`=152, `stack_unknown`=59, `sp_lost`=27, `non_entry_canary`=17 |
| `emerald` | 475 | `pointer_store_before_load`=123, `stack_unknown`=103, `branch_condition_before_load`=101, `call_argument`=80, `sp_lost`=6 |
| `sm64-default` | 211 | `unknown_borrower`=150, `pointer_store_before_load`=30, `borrower_live`=13, `stack_unknown`=8, `branch_condition_before_load`=4 |
| `sqlite3.alone` | 183 | `pointer_store_before_load`=135, `stack_unknown`=22, `call_argument`=12, `argument_conflict`=4 |
| `rust_hard` | 72 | `stack_unknown`=34, `pointer_store_before_load`=27, `call_argument`=10, `branch_condition_before_load`=1 |

## 4. Controlled one-cap-at-a-time budget-rescue ablations

Run in a detached worktree at R48 (`101841d`) with `jobs = 12` and one constant relaxed per build:

| Ablation | Change | `rust_hard` (`119`) | `sqlite3.alone` (`737`) | `fmod.alone` (`1,475`) | `GeometryDash.linked` (`24,877`) | `sm64-default` (`319`) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `baseline` | default caps | `0` (`7.39s`) | `0` (`15.56s`) | `0` (`22.94s`) | `0` (`44.92s`) | `0` (`4.07s`) |
| `register_queue_8x` | `MAX_TRACE_STEPS: 128 → 1024` | `0` (`7.66s`) | `+1/-1` (`16.14s`) | `0` (`23.79s`) | `+330/-26` (`+304` net, `45.26s`) | — |
| `member_tables_4x` | `members` cap `16 → 64` | `0` (`7.07s`) | `0` (`15.28s`) | `0` (`22.54s`) | `0` (`43.85s`) | — |
| `operand_depth_4x` | `24/32 → 96/128` | `0` (`7.52s`) | `0` (`15.66s`) | `0` (`22.86s`) | `0` (`44.71s`) | — |
| `field_depth_2x` | `fields: 3 → 6` | `0` (`7.49s`) | `0` (`15.13s`) | `0` (`23.62s`) | `0` (`44.25s`) | — |
| `site_work_8x` | `MAX_SITE_WORK: 4096 → 32768` | `0` (`7.65s`) | `0` (`15.59s`) | `0` (`22.96s`) | `+12` (`44.69s`) | — |
| `big_endian_query_only` | lift `flow.rs:1445` endian check | — | — | — | — | `0` (`4.07s`) |

**Net rescue across all 5 cap ablations combined on `27,208` open sites: `316` net corroborated (`1.16%`), `0` newly exhaustive.**

Note: `MAX_CALLS` (`5`), `MAX_ALTERNATIVES` (`16` providers), and `MAX_IMAGE_WORK` (`1<<26`) barely registered in `--open-breakdown --by-loss` (`providers = 5` on `GeometryDash.linked`, `call_depth = 0`, `image_work = 0`).

## 5. Big-endian N64 check (`sm64-default`)

Lifting `access.endian != Endian::Little` alone at `flow.rs:1445` rescues **`0` sites** (`4.07s`). Approximately 30 downstream `Endian::Little` guards span `flow.rs`, `pairs.rs`, `registry.rs`, `writers.rs`, `heap.rs`, and `installed.rs`, plus `big_endian: false` flags — so big-endian flow support requires an intentional end-to-end refactor rather than a single-line tweak.

## 6. Actionable Round 50 Decision Summary

| Class | Share / Key evidence | Recommendation for Round 50 |
| --- | --- | --- |
| **(A) Budget-starved** | **`1.16%`** (`+304` `register_queue_8x`, `+12` `site_work_8x`, **`0`** on `member_tables_4x`, `operand_depth_4x`, `field_depth_2x`) | **Do not tune budgets.** Optionally consider `MAX_TRACE_STEPS = 1024` only as a minor cleanup (`+0.34s` on GD for `+304` net), not as a primary track. |
| **(B) Missing general static provenance relations** | `intervening_call_clobber` (`5,845` GD linked / `4,267` opt-in; `-1,578` from `--observed-vptr-stability` alone — **~5×** all budget ablations combined); `native_return_encoding` (`3,347` total: `pointer_store_before_load`=1,326, `unknown_borrower`=150 on SM64); `missing_caller_binding` (`2,143` GD); `unresolved_parent_identity` (`1,851` GD); `unknown_stack_extent` (`1,688` GD, `212` fmod, `106` sqlite3) | **Primary Round 50 focus:** (1) compositional callee non-clobber / vptr-preservation summaries (instead of adding ad-hoc backward rules in `flow.rs`), and (2) tighter return-slot non-aliasing proofs (`pointer_store_before_load` and SM64 `unknown_borrower`). |
| **(C) Fundamentally dynamic / external** | `external_boundary` (`1,734` GD), `mutable_registration_lookup` (`95` GD, `64` sqlite3, `16` emerald, `13` fmod, `10` rust_hard, `3` sm64), `emerald` `trampoline_call` (`151`), `sm64-default` `unvalidated_table_prefix` (`82`) | Leave `Open` statically; witness via `ir-runtime` (`ir-linux-adapter` / `ir-mgba-adapter`) and keep results strictly labeled `observed-trace`. |
