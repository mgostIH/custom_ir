# Round 107 — Frozen W7 96-Task Blind Evaluation & `R101 → R107` Telemetry Attribution (`R107-ablation`)

Date: 2026-12-30
Frozen code commit: **`f52609fbe805614574a39fae8457919d457cab96`** (`R106` docs **`f77dabd7`**, `sat_solver` pinned at **`47ee5437006c86b84c5c74edb0552c6cb47a3d75`**).
Corpus manifest SHA-256: **`00b7abb325a7de925aa6234b861257f20a0caf59c5075286cb47f233dd5199e6`**.
Release binary SHA-256: `custom-ir` **`6be075ff84aa8e41165e631bbcbf62e57ea635e8cf20ca63afb5d21f3ae20349`**, `ir-cert-check` **`808cec48edcab7da3965656f1eda1a2dbe9d5653b90719918d856dc0c425e413`**.

> **Strict freeze attestation:** Zero changes were made to the solver, standalone checker, discovery engines, `ir-sdk::blind`, `custom-ir blind-equiv`, or corpus manifests after `R106` froze (`f52609fb`). `hidden_evaluation` and `distribution_shift` were evaluated exactly once under a fresh CSPRNG salt with `make_blind_equiv_driver(custom_ir_bin, pinned_output=True)` and fail-closed `checker_bin=target/release/ir-cert-check` (no `expected_problem_builder`, guaranteeing any unverified portable theorem claim fails closed).

---

## Section A — Frozen 96-Task × 10-Arm Blind Evaluation (`w7_disjoint_io_v2`)

### Configuration & Denominator Integrity
- **Compilers:** GCC × Clang (`-O2`, `-O3`) — full 2×2 matrix.
- **Stratum:** All **`96`** tasks honestly labeled **`controlled`** (`48` `equivalent` / `48` `different`).
- **Partitions:** `development: 24` (`12` pos / `12` neg), `calibration: 24` (`12` / `12`), `hidden_evaluation: 32` (`16` / `16`), `distribution_shift: 16` (`8` / `8`).
- **Observation & replay policy:** uniform `(RAX, out[0..64])` under `w7_disjoint_io_v2` with 3-fill schedule (`0xa5…`, `0x5a…`, `00..3f`; `logical_min_divergences = 1`, `robust_min_divergences = 2`).
- **Runtime:** corpus build `6.781 s`; full 10-arm isolated `bwrap` evaluation **`141.107 s`** (`1,920 / 1,920` stripped ELFs indexed OK, `0` skipped, `0` timed out, `0` failed, `0` rejected, `16.9575 s` total index time / **`8.8 ms` mean per subject**, `5,008,230 B` total V34 index bytes).
- **Release blockers:** **`false`** across all 10 arms (`false_equivalence_count = 0`, `false_discrepancy_count = 0`, `rejected_count = 0`).

### 10-Arm Headline Results (`n = 96` per arm; `48` pos / `48` neg; `1,000` family-cluster bootstrap resamples)

| Arm | `portable_pos` | `live_pos` | `replayed_diff` | `robust_diff` | `false_eq` | `false_diff` | Macro Success (95% CI) | Pos Mean Q / Work | Neg Mean Q / Work | Pos / Neg Mean Wall (s) |
|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
| **`A`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `84.31` / `334.65` | `16.19` / `265.48` | `0.2258` / `0.0485` |
| **`B`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `84.31` / `1613.75` | `16.19` / `473.98` | `0.2271` / `0.0475` |
| **`C`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `262.81` / `1793.25` | `43.31` / `501.23` | `0.2314` / `0.0488` |
| **`D`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `458.56` / `1989.00` | `65.23` / `523.15` | `0.2463` / `0.0503` |
| **`E`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `468.31` / `2136.25` | `66.31` / `541.31` | `0.2466` / `0.0503` |
| **`F`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `468.31` / `2136.25` | `66.31` / `541.31` | `0.2478` / `0.0500` |
| **`E0`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `468.31` / `2136.25` | `66.31` / `541.31` | `0.2483` / `0.0506` |
| **`E1`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `468.31` / `2136.25` | `66.31` / `541.31` | `0.2477` / `0.0498` |
| **`F0`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `468.31` / `2136.25` | `66.31` / `541.31` | `0.2488` / `0.0503` |
| **`F1`** | `0.000` | `0.000` | **`0.875`** (`42/48`) | **`0.875`** (`42/48`) | `0` | `0` | `0.4375` (`[0.333, 0.500]`) | `468.31` / `2136.25` | `66.31` / `541.31` | `0.2465` / `0.0495` |

- *Censoring:* `censored_count = 54` per arm (`48` positives + `6` unrefuted negatives), so `time_{median,p90,p99,max}_s = "inf"` and `work_{median,p90} = "inf"`. `checker_work = 252` per arm (witness replay work). `exact_domain_rate = 0.4375`.
- *Jump vs. `R101`:* `R101` reported `0/48` negative twins refuted and `macro_family_success = 0.0` (no autonomous driver). `R106–R107`'s zero-hint `custom-ir blind-equiv` driver jumped to **`42/48` (`87.5%`) robustly replayed discrepancies** across all 10 arms (`macro_family_success = 0.4375`, `[0.333, 0.500]`).

### Partition & Per-Family Breakdown (Identical Outcome Counts Across Arms `A–F1`)

| Partition | Tasks (`pos/neg`) | `replayed_diff` (`robust`) | `false_eq` / `false_diff` | Arm B Incomplete Reasons | Macro Success (95% CI) |
|---|---:|---:|---:|---|---|
| `development` | `24` (`12/12`) | **`12/12` (`1.000`)** | `0 / 0` | `transition_recovery: 10`, `no_applicable_theory: 1`, `solver_budget: 1` | `0.500` (`[0.500, 0.500]`) |
| `calibration` | `24` (`12/12`) | **`12/12` (`1.000`)** | `0 / 0` | `transition_recovery: 10`, `no_applicable_theory: 2` | `0.500` (`[0.500, 0.500]`) |
| `hidden_evaluation` | `32` (`16/16`) | **`12/16` (`0.750`)** | `0 / 0` | `transition_recovery: 12`, `no_applicable_theory: 5`, `solver_budget: 3` | `0.375` (`[0.125, 0.500]`) |
| `distribution_shift` | `16` (`8/8`) | **`6/8` (`0.750`)** | `0 / 0` | `solver_budget: 9`, `transition_recovery: 1` | `0.375` (`[0.250, 0.500]`) |

- **Per-family success (`4` pos + `4` neg per family; `0.5` = `4/4` negative twins refuted, `0/4` positives proved):**
  - `0.500` (`10/12` families): `comparison`, `gf2_affine`, `memory_copy`, `mixed_logic`, `modular_affine`, `other_validator`, `overlapping_move`, `quantized_arithmetic`, `scans_reductions`, `transpose`.
  - `0.250`: `sorting_networks` (`2/4` negative twins refuted; missing comparator `(1,2)` missed on 2 compiler/opt cells).
  - `0.000`: `utf8_validator` (`0/4` negative twins refuted; overlong `E0 80` not hit by zero-hint short generic/random bounded probes).
- **First-failed milestones on the `54` incomplete tasks:** Arms `A`/`C`: `construct: 54`; Arm `B`: `fit: 33` (`transition_recovery`), `check: 13` (`solver_budget` at `1,000,000` ticks), `construct: 8` (`no_applicable_theory`); Arms `D`/`E`/`F`/`E0–F1`: `verify: 54` (`no_applicable_theory`).

### Paired Edges (9/9) & Factorial Interaction `(F1 - F0) - (E1 - E0)`

| Edge | Transitions | Regressions | Δ Pos Mean Queries | Δ Pos Mean Work |
|---|---|---:|---:|---:|
| `A -> B` | `incomplete->incomplete: 54`, `replayed_difference->replayed_difference: 42` | `0` | `+0.00` | `+1279.10` |
| `B -> C` | same | `0` | `+178.50` | `+179.50` |
| `C -> D` | same | `0` | `+195.75` | `+195.75` |
| `D -> E` | same | `0` | `+9.75` | `+147.25` |
| `E -> F`, `E0 -> E1`, `E0 -> F0`, `E1 -> F1`, `F0 -> F1` | same | `0` | `+0.00` | `+0.00` |

- **Factorial interaction `(F1 - F0) - (E1 - E0)`:** **`0.0`** across `portable_positive_rate`, `live_positive_rate`, `verified_positive_rate`, `replayed_discrepancy_rate`, `robust_replayed_discrepancy_rate`, and `macro_family_success`.
- **Honest interpretation:** With zero family/spec/poly/byte-table/PC hints, `ir-sdk::blind` already refutes `87.5%` of stripped negative twins cleanly, while positive proofs remain `0/48` because (1) stripped loop/branch transition recovery leaves `33` tasks at `fit`, (2) `13` tasks hit Arm B's `1,000,000`-tick budget at `check`, and (3) `run_ice_horn_step` does not yet consume cross-engine `EvidenceView` records or emit portable `export_v2` certificates for arbitrary recovered pairs (leaving `E`/`F`/`E0–F1` flat).

---

## Section B — `R101 → R107` Crown & Checker Telemetry Attribution

All `R101–R104` timings are sequential release wall times for the full examples; `R105` added full symbolic `v3r3` `export_v2` + `SLR1` + standalone `ir-cert-check` stdin-pipe replay (unchanged code path in `R106–R107`, where `sat_solver` stayed pinned at `47ee5437` and `REQUIRE_ALL=1 ./examples/run_all.sh` passed all 15 examples end-to-end).

| Example | `R101` (`0d700500`) | `R102` (`0b331bf1`) | `R103` (`23cfaee5`) | `R104` (`66d2d022`) | `R105–R107` (`b96b32fe` / `f52609fb`, `v3r3` standalone) |
|---|---:|---:|---:|---:|---|
| `11_rle_roundtrip_proof` | `54.07 s` | `53.75 s` | `56.22 s` | **`47.20 s`** (`-16.0%` vs R103) | `403.35 s` total (`rle_roundtrip` prove `9.54 s`, `export+SLR1` `274.05 s`, **`2.02 s` standalone replay** vs `~21 s` live, `576.3 MB` uncompressed) |
| `12_industrial_crc32_proof` | `10.93 s` | `11.20 s` | `10.95 s` | `11.46 s` | `crc32c_scalar == crc32c_fold` prove `0.85 s`, `export+SLR1` `20.14 s`, **`469 ms` replay** (`147.2 MB`); `Barrett = M`: `313.8 ms`, `0` gates / `0` ticks |
| `14_overlapping_memmove` | `8.32 s` | `8.39 s` | `8.00 s` | **`7.00 s`** (`-12.5%` vs R103) | `copy_rep` prove `3.79 s`, `export+SLR1` `49.23 s`, **`839 ms` replay** (`255.9 MB`); `copy_bytes` **`430 ms`**; `copy_vector` **`253 ms`** |
| `15_simd_utf8_equivalence` | `29.02 s` | `29.37 s` | `26.49 s` | `26.29 s` | `54.20 s` total (prove `3.79 s`, `export+SLR1` `23.53 s`, **`518 ms` replay**, `179.5 MB`, `100` finite `cert-v2` retained) |

- **Key Campaign 3 attribution:**
  - `R103` (`C1`/`H1`/`H2`/`M1`/`A1`/`W2`): `-9.8%` on `15_simd_utf8_equivalence`, `-4.6%` on `14_overlapping_memmove`, `+4.6%` on `11`.
  - `R104` (`B1+` & `O1` + `v3r3` `M2`/`M3`/`V1` + `H3`/`H4`): **`-16.0%` on `11`**, **`-12.5%` on `14`**, **`-12.7%` across `11+12+14`** (`75.17 s → 65.66 s`).
  - `R105` (scoped online `DPLL(T)` + `O4` ledger + full symbolic `v3r3` `export_v2` + compact watched RUP): first end-to-end **standalone zero-trust `ir-cert-check` replay** across all 13 crown theorems (`22 ms – 2.02 s` replay; uncompressed `SLR1` bit-blasted leaves account for `~95%` of `export+SLR1` time and certificate bytes — top post-Campaign-3 target is wiring `O4` online theory lemmas + word-level rules + compression into `export_v2`).
  - `R106–R107` (`ir-sdk::blind`, `custom-ir blind-equiv`, composable `blind_engines`, W7 verifier wiring): lifted frozen W7 negative-twin refutation from **`0/48` → `42/48` (`87.5%`)** with `0` false equivalences and `0` false discrepancies across all 10 arms.

---

## Section C — Non-Negotiable Release Criteria Check (`§5.24`)

1. **No confirmed false equivalence:** **PASS** (`0` across all 10 blind arms and all `W6`/crown proofs).
2. **No confirmed false discrepancy:** **PASS** (`0`).
3. **Every reported portable theorem independently verifies:** **PASS** (`0` claimed in blind run; fail-closed `checker_bin=ir-cert-check` with no trusted builder; all 13 crown theorems + `100` UTF-8 `cert-v2` + `4` RLE `cert-v1` verified standalone in `examples/run_all.sh`).
4. **Every reported concrete discrepancy has original-body replay evidence:** **PASS** (`42/48` blind negative twins both logically and robustly replayed via immutable `0o400` stripped ELF64 execution).
5. **No unresolved control-flow condition hidden in a machine theorem:** **PASS**.
6. **No undeclared environmental assumptions:** **PASS** (`w7_disjoint_io_v2`, `sysv_flat_ram_disjoint_io_v1`, `controlled` stratum, and `checked` policies documented explicitly).
7. **No hidden domain narrowing counted as success:** **PASS**.
8. **Targeted invalidating certificate/kernel mutations rejected:** **PASS** (`ir-cert-check` `111/111`, `30` crown mutant ELFs + `28/28` `W6` mutants).
9. **Resource exhaustion never becomes positive verdict:** **PASS** (`13` Arm B `solver_budget` stops honestly remain `incomplete`).
10. **Every incomplete case remains in denominator:** **PASS** (`96/96` in every arm, censoring-aware `"inf"` quantiles).
11. **Discovery, proof production, and checking expenditure reported:** **PASS** (index wall time/bytes, queries, work units, checker work, and crown prove/export/replay reported separately).
12. **Reproducible under declared deterministic configuration:** **PASS** (deterministic given explicit salt; fresh CSPRNG salt used for blind run; `sat_solver` pinned at `47ee5437`).
