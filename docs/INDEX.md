# Documentation Index

## Active Docs

- [`README.md`](../README.md) — project overview, quick start, and workspace layout.
- [`crates/ir-sdk/API.md`](../crates/ir-sdk/API.md) — public typed `ir-sdk` API reference.
- [`docs/rounds/R107.md`](rounds/R107.md) — Round 107 completion report & **Campaign 3 Shipping Gate** (`sat_solver` `47ee5437`, `custom_ir` `f52609fb`), frozen 96-task W7 eval (`42/48` negative twins robustly refuted, `0` false eq/diff), `REQUIRE_ALL=1 ./examples/run_all.sh` (`15/15`), `21/21` V34 parity, portable tarball smoke OK, live `ir-mgba-adapter` restored, and `5,234/5,235` workspace tests (`1` `.max_blocks(32)` replay-cap failure flagged).
- [`docs/rounds/R107-ablation.md`](rounds/R107-ablation.md) — Round 107 frozen 96-task × 10-arm W7 blind evaluation, partition/family breakdowns, 9 paired edges, factorial interaction, and `R101→R107` telemetry attribution.
- [`docs/rounds/R106.md`](rounds/R106.md) — Round 106 completion report (`sat_solver` `47ee5437`, `custom_ir` `f52609fb`), autonomous blind discovery driver (`ir-sdk::blind`), `custom-ir blind-equiv`, composable `blind_engines`, W7 verifier wiring, `24/24` dev+cal negative twins refuted (`0` false eq/diff), and `21/21` V34 parity.
- [`docs/rounds/R105.md`](rounds/R105.md) — Round 105 completion report (`sat_solver` `47ee5437`, `custom_ir` `b96b32fe`), scoped online `DPLL(T)` + `O4` ledger, full symbolic `v3r3` `export_v2` & compact watched RUP, standalone `ir-cert-check` crown gates (`rle_roundtrip` `2.02 s` replay vs. `~21 s` live), and `21/21` V34 parity.
- [`docs/rounds/R104.md`](rounds/R104.md) — Round 104 completion report (`sat_solver` `03cdc3c7`, `custom_ir` `66d2d022`), `B1+` & `O1` `sat-cdcl::theory`, `v3r3` `M2`/`M3`/`V1` (`ProductGraph`/`StreamMonitor`/`RawDischarge`), `H3`/`H4` frame lemmas & premise slicing, crown `11` `-16.0%` (`47.20 s`), and `21/21` V34 parity.
- [`docs/rounds/R103.md`](rounds/R103.md) — Round 103 completion report (`sat_solver` `2cc70425`, `custom_ir` `23cfaee5`), `C1` normative CNF parity, `H1`/`H2` solver hygiene & embedded substitution, `M1`/`A1` symbolic `Array` RAM & Path 1 array bridge (`v3r2`), `W2` `DisjointIoDomain` & 3-fill falsifier, and `21/21` V34 parity.
- [`docs/rounds/R102.md`](rounds/R102.md) — Round 102 completion report (`sat_solver` `f0fdef39`, `custom_ir` `0b331bf1`), `T1`/`T2` telemetry, `ProofOrigin::RawTerms` & raw proof spine, `SLR1` `LratProfile::{RupOnly, RupRat}`, symbolic `theorem_v3`, W7 uniform contract v2, stripped-ELF admission, and `21/21` V34 parity.
- [`docs/rounds/R101.md`](rounds/R101.md) — Round 101 completion report (`sat_solver` `9b28d49c`, `custom_ir` `0d700500`), `W6-A..F` (89+5 originals, 28/28 mutants), `W7` 12-family stripped-ELF blind corpus & honest 10-arm runner (`1,920/1,920` indexed, `0` false equivalences), and `21/21` V34 parity.
- [`docs/rounds/R101-ablation.md`](rounds/R101-ablation.md) — Round 101 `W7` blind evaluation, 12-family proof/mutant matrix, and `§5.24` non-negotiable release criteria report.
- [`docs/rounds/R100.md`](rounds/R100.md) — Round 100 completion report (`sat_solver` `9b28d49c`, `custom_ir` `3d0a72dd`), `15_simd_utf8_equivalence` (unbounded scalar ≡ SSSE3 UTF-8 + 100 finite `cert-v2` instances + 10/10 mutants), `W2-D1` differential discovery portfolio & scheduler, `W7 B0` blind stripped-binary harness, and `21/21` V34 parity.
- [`docs/rounds/R99.md`](rounds/R99.md) — Round 99 completion report (`sat_solver` `9b28d49c`, `custom_ir` `889848a0`), standalone `custom-ir-theorem-cert-v2` checker, SSSE3 UTF-8 continuations & vector lemmas, relational ICE Stages 1–3 & Frozen-DFA coordinator, and `21/21` V34 parity.
- [`docs/rounds/R98.md`](rounds/R98.md) — Round 98 completion report (`sat_solver` `9b28d49c`, `custom_ir` `b4259ba8`), standalone array/circuit/LRAT checker (`ir-cert-check`), `sat-proof-elab`, transition slicer, residual `L*`, `C7–C11` end-to-end verification, and `21/21` V34 parity.
- [`docs/rounds/R97H.md`](rounds/R97H.md) — Round 97H completion report (`sat_solver` `e6d6673a`, `custom_ir` `b16bdfb6`), structural hardening, `B1` scaling (`14`: `14.63 s → 8.75 s`, `11+12+14`: `86.99 s → 76.37 s`), `ReadMap` trigger classification, and `21/21` V34 parity.
- [`docs/rounds/R97T.md`](rounds/R97T.md) — Round 97T checkpoint (`sat_solver` `169802ed`, `custom_ir` `dea57add`), `B1` relational bounds + `B2`/`B3` linear bridge, `-10.2%` CRC32C SAT gates, `21/21` V34 parity, and `R97H` handoff notes.
- [`docs/rounds/R97P.md`](rounds/R97P.md) — Round 97P completion report (`sat_solver` `4ceee4d4`, `custom_ir` `674b230c`), engine retirement, contiguous span containment, symbolic `bvsub`, selective forwarding, and `4.21×` slow-example speedup (`355.19 s → 84.38 s`).
- [`docs/rounds/R97.md`](rounds/R97.md) — Round 97 completion report (Campaign 1 done), linked RLE/CRC32C/`memmove` proofs, standalone algebraic `ir-cert-check`, ergonomics checkpoint, and `< 1 s` performance diagnosis.
- [`docs/rounds/R96.md`](rounds/R96.md) — Round 96 completion report, contracts/witnesses/lemmas/`StreamSpec`, `sat_solver` algebraic evidence (`eb214283`), and per-arm review-funnel scorecard.
- [`docs/rounds/R95H.md`](rounds/R95H.md) — Round 95H pre-R96 type-level and invariant hardening (`sat_solver` `c634ca84`, `custom_ir` `89cc1d33`), and upgraded review funnel telemetry.
- [`docs/rounds/R95.md`](rounds/R95.md) — Round 95 completion report, thin semantic spine, solver proof-origin (`sat_solver` `ee2f587a`), and standalone `ir-cert-check`.
- [`docs/rounds/R94.md`](rounds/R94.md) — Round 94 completion report, bounded packed GF(2) classifier (`sat_solver` `36870fe1`), `Barrett = M` closure, `Solver::stats()`, and monolith splits.
- [`docs/rounds/R93.md`](rounds/R93.md) — Round 93 completion report, native proof kernel, `verify::script`, dynamic `D4`/IRPB v9, and crown-jewel proofs.
- [`docs/rounds/R92.md`](rounds/R92.md) — Round 92 completion report, visual review polish, `D3a`/`D3b`, and `k:1` CRC32C proofs.
- [`docs/rounds/R91.md`](rounds/R91.md) — Round 91 completion report, certification evidence, and `sat_solver` `fa1e61ef` integration.
- [`docs/rounds/R90.md`](rounds/R90.md) — Round 90 completion report, certification evidence, and post-R90 debt roadmap.
- [`docs/rounds/R90-contracts.md`](rounds/R90-contracts.md) — frozen Round 90 shared contracts and arm ownership.
- [`docs/rounds/R90-inventory.md`](rounds/R90-inventory.md) — exhaustive Round 90 `crates/ir-cli` module and test inventory.

## Archived Historical Docs

Moved verbatim (without rewriting internal relative links) into [`docs/archive/`](archive/):

- [`REPORT.md`](archive/REPORT.md)
- [`PROFILE.md`](archive/PROFILE.md)
- [`HISTORY.md`](archive/HISTORY.md)
- [`round78_project_state.md`](archive/round78_project_state.md)
- [`r49_open_census.md`](archive/r49_open_census.md)
- [`r63_v33_plan.md`](archive/r63_v33_plan.md)

## Static Local Wiki

- [`docs/wiki/`](wiki/) — local pre-Round-90 HTML wiki (not regenerated in Round 90 W1; links to archived docs and retired Demo 06 remain pending a later wiki pass).
