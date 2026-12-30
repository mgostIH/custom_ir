# Round 101 — W7 Blind Stripped-Binary Evaluation & 12-Family Coverage Report (`R101-ablation`)

Date: 2026-12-30
Frozen code commit: **`0d700500937ea70c866ee3fd3f9662cc5489fc82`** (`sat_solver` pinned at **`9b28d49c2374b1747482859b07d0e5cc9f49bfcd`**).
Corpus manifest SHA-256: **`4ff94f9cd1c404faef4c41c6ee99a60992eb824194e2eb0a5d0eeeaff94b84eb`**.

> **Honesty notice:** `custom-ir` currently exposes `index`, `trace-audit`, `pseudo`, and `self-test`, **not** an autonomous stripped-ELF → `ir-sat::discovery` → `custom-ir-theorem-cert-v2` CLI driver. Per `§5.24`, Section A reports **real** stripped-ELF admission/indexing telemetry and exact `INCOMPLETE` denominators across all 10 arms (`A–F`, `E0/E1/F0/F1`) with **zero fabricated equivalence verdicts or fake ablation gains**. Section B separately lists the real kernel-checked proof and `ir-eval` mutant matrix across all `W6-A..F` and Campaign 2 workloads.

---

## Section A — Blind Stripped-Binary Harness Evaluation (`tools/blind_eval/`)

### Frozen Configuration
- **Compilers:** GCC `16.2.1` (`-O2`, `-O3`) and Clang `23.1.8` (`-O2`, `-O3`) — full 2×2 matrix.
- **Stratum:** All 96 tasks honestly labeled **`controlled`** (synthetic freestanding single-function C11 kernels under uniform ABI `uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out)` with explicit disjoint-IO policy `sysv_flat_ram_disjoint_io_v1` / `flat_byte_ram_disjoint_io_v1`).
- **Blindness & isolation:**
  - `strip_nonsemantic` removes symbols, debug tables, and `.comment` (`--no-merge-notes`, `objcopy`), preserving exact `Ehdr`/`Phdr`/`SHF_ALLOC` mappings verified via direct `struct` ELF64 parsing.
  - Per-run CSPRNG salt produces label-independent `task-<hex>` IDs, opaque `spec-<hex>` / `obs-<hex>` names, and shuffled materialization order; `run_blind_eval` iterates strictly in opaque `task_id` order.
  - Positive pairs and negative discrepancy witnesses are both verified by executing **immutable `0o400` hash-verified snapshots of the stripped public ELF64 images** via a private `PT_LOAD` loader at `-Wl,-Ttext-segment=0x20000000`, comparing only the declared observation slice (`FamilySpec::observed_out_len`).
  - Every `(arm, task_id)` starts with a fresh isolated cache directory (`cache_manifest.json` only), pre-creation ancestor ownership checks (`overflow_uid` fail-closed), and exclusive `0o700` staging outside the shared cache root.
  - Strict RFC-8259 JSON report (`allow_nan=False`, censoring-aware non-finite quantiles serialized as `"inf"`).

### 12 Corpus Families Across 4 Disjoint Partitions (`§4d.10.5`, `§4d.10.8`)

| Partition | Families | Tasks (`4 cells × pos/neg`) | Negative Twin Defect |
|---|---|---:|---|
| `development` | `gf2_affine`, `modular_affine`, `memory_copy` | 24 | Wrong polynomial LSB, multiplier `31` vs `33`, off-by-one trailing byte |
| `calibration` | `other_validator`, `overlapping_move`, `mixed_logic` | 24 | Invalid accepting state, forward overlap clobber, wrong table entry `[7]` |
| `hidden_evaluation` | `utf8_validator`, `comparison`, `scans_reductions`, `transpose` | 32 | Overlong `E0 80`, signed `char` compare, wrong intermediate prefix emit (final unchanged), duplicated lane `(0,1)` |
| `distribution_shift` | `sorting_networks`, `quantized_arithmetic` | 16 | Missing comparator `(1,2)`, truncation vs round-half-away |
| **Total** | **12 families** | **96** (`48` pos / `48` neg) | **48/48 stripped negative witnesses verified** |

*(Scope note: `scans_reductions` in `tools/blind_eval/families.py` covers a scalar prefix XOR scan returning the final XOR reduction; standalone SIMD reductions and blocked `2×2×4` quantized GEMM are covered directly by Section B's `W6-B` and `W6-F` proofs.)*

### 10-Arm Evaluation Results (`A, B, C, D, E, F, E0, E1, F0, F1`)

| Metric | Value (Each Arm, `n = 96`: `48` pos / `48` neg) |
|---|---:|
| `portable_positive_rate` | `0.0` (`0/48`) |
| `live_positive_rate` | `0.0` (`0/48`) |
| `replayed_discrepancy_rate` | `0.0` (`0/48`) |
| **`false_equivalence_count`** | **`0`** (`release_blocker: false`) |
| **`false_discrepancy_rate`** | **`0.0`** |
| `outcome_counts` | `{"incomplete": 96}` (`no_applicable_theory`, milestone `autonomous_discovery_cli_missing`) |
| `censored_count` | `96` (`time_{median,p90,p99,max}_s = "inf"`, `work_{median,p90} = "inf"`) |
| `work_units` | `0` (`.index` output bytes reported separately, never conflated with solver work) |
| `macro_family_success` (`95%` cluster bootstrap CI) | `0.0` (`[0.0, 0.0]`) |
| `rejected_count` | `0` |

- **Stripped-ELF indexing telemetry (across all 10 arms):** **`1,920 / 1,920`** subjects indexed cleanly (`0` failed, `0` skipped, `0` timed out, `0` rejected), `13.0055 s` total indexing time (**`6.8 ms` mean per attempted subject**), `5,008,230 B` total V34 index bytes (`observed_profile_keys`: `driver`, `global_counts`, `global_synthesis_us`, `run`, `serialization_us`).
- **Paired edges computed (9/9):** `A→B`, `B→C`, `C→D`, `D→E`, `E→F`, `E0→E1`, `E0→F0`, `E1→F1`, `F0→F1` — all currently `incomplete→incomplete: 96`, `regressions: []`.

---

## Section B — Real Controlled-Kernel Proof & Mutant Matrix (`R100–R101`)

| Family / Track | Suite / Workload | Originals Proved | Obligations / Queries | Mutants Refuted & Replayed | Honest Scope |
|---|---|---:|---:|---:|---|
| `W6-A` `memcmp` | `ir-sat --test w6_sequence` | 64 ELF proofs | 4,368 obligations | **3/3** (`cmp_high` same-sign `-3→-3` & `2→5`, `cmp_signed`, `cmp_short`) | Fixed placements, lengths `0..=31`, exact unsigned byte diff |
| `W6-B` SIMD reductions | `ir-sat --test w6_sequence` | 7 ELF proofs + 3 associativity lemmas | 70 obligations | **4/4** (`sum_missing`, `xor_seed`, `sat_mixed` pairs & total; guarded `Saturating8PairsFit` proved) | 8 dwords or 4 bytes, fixed placements |
| `W6-C` Prefix scans | `ir-sat --test w6_sequence` | 18 ELF proofs | 780 obligations, 72 `Emit` checks | **3/3** (`prefix_wrong` matching `EAX`, `prefix_extra` OOB store, `prefix_overwrite` `q[0]`) | Fixed placements, lengths `0..=8`, lockstep `EAX` accumulator |
| `W6-D` Transpose / permute | `ir-sat --test w6_structure` | 2 (`4×4` SSSE3 shuffle, `3×3` strided) | 14 SMT queries | **5/5** (`perm_duplicate`, `perm_checksum` sum=120/xor=0 collision, `transpose_alias`, `transpose_wrap`, `transpose_tail`) | Bijective lane map + `u128` widened non-wrapping injective `RowMajor` |
| `W6-E` Sorting networks | `ir-sat --test w6_structure` | 2 (`sort4` unsigned, `sort6` signed) | 101 SMT queries | **5/5** (`sort_missing`, `sort_reversed`, `sort_signed`, `sort_duplicate` ordered/unconserved, `sort_permutation` conserved/unsorted) | Local pair conservation + 2-bit sign-threshold quotient (zero `2^n` enumeration) |
| `W6-F` Quantized GEMM | `ir-sat --test w6_structure` | 1 (`2×2×4` two `K=2` panels) | 24 SMT queries | **8/8** (`extension`, `missing`, `duplicate`, `lane`, `zero`, `round`, `saturate`, `edge` unmapped read) | Bounded `BilinearForm` (`MAX_TILE_PRODUCTS=4096`, symbolic `K` refused) |
| Campaign 1–2 workloads | Examples `11`, `12`, `14`, `15` | RLE, 4-way CRC32C, `memmove`, scalar ≡ SSSE3 UTF-8 | See `R101.md` | `10`+`12`+`10`+`10` | Unbounded kernel theorems; `100` finite `cert-v2` UTF-8 instances |

---

## Section C — Non-Negotiable Release Criteria Check (`§5.24`)

1. **No confirmed false equivalence:** **PASS** (`0` across all 10 blind arms & all `W6` proofs).
2. **No confirmed false discrepancy:** **PASS** (`0`).
3. **Every reported portable theorem independently verifies:** **PASS** (`0` claimed in blind run; `100` UTF-8 `cert-v2` + `4` RLE `cert-v1` + `cert_algebra`/`cert_boolean`/`cert_v2` verified standalone by `std`-only `ir-cert-check`).
4. **Every reported concrete discrepancy has original-body replay evidence:** **PASS** (`0` claimed in blind run; `28/28` `W6` mutants replayed via `ir-eval`, `48/48` corpus negative twins verified via immutable `0o400` stripped ELF64 execution).
5. **No unresolved control-flow condition hidden in a machine theorem:** **PASS**.
6. **No undeclared environmental assumptions:** **PASS** (`sysv_flat_ram_disjoint_io_v1`, fixed placements, `RETURN_PC`, and `inline asm` pinning documented explicitly).
7. **No hidden domain narrowing counted as success:** **PASS**.
8. **Targeted invalidating certificate/kernel mutations rejected:** **PASS** (`ir-cert-check` `68/68`, `W6` `28/28` mutants).
9. **Resource exhaustion never becomes positive verdict:** **PASS** (incl. `W6-A/C` retained-byte checks and `W6-B/E` expression-node metering).
10. **Every incomplete case remains in denominator:** **PASS** (`96/96` in every arm, censoring-aware `"inf"` quantiles).
11. **Discovery, proof production, and checking expenditure reported:** **PASS** (index wall time/bytes separated from `work_units=0`; proof obligations/queries reported per track).
12. **Reproducible under declared deterministic configuration:** **PASS** (deterministic given explicit `salt`; fresh CSPRNG `salt` used for blind runs; `sat_solver` pinned at `9b28d49c`).

## Remaining Gap for Post-Campaign-2 Work
- Wire an autonomous stripped-ELF → transition recovery → `ir-sat::discovery` → `custom-ir-theorem-cert-v2` CLI driver so the frozen 10-arm harness produces non-zero automated `A→F` / `E0–F1` comparisons (alongside `DPLL(T)`/`EUF` and `sat_solver` roadmap items in `post_campaign2_sat_solver_roadmap.md`).
