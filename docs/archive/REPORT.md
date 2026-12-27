# Report: current state and verification

The executable pipeline is L0 lift/replay → L1 canonicalization and equality
saturation → additive L2 evidence → opt-in L3 contract-bound summaries (see the
[README](README.md) for the levels, crates and glossary). `cargo test` invokes
no Python, assembler, guest compiler, emulator, external solver or prover (SAT
and SMT run in-process on the sibling `sat_solver` crates), and no ROM or
third-party executable is bundled. The per-milestone record, earlier metrics and
reproduction commands are preserved in [`docs/HISTORY.md`](docs/HISTORY.md);
whole-ROM performance is in [`PROFILE.md`](PROFILE.md).

## Post-alpha Waves 1–4 (`R80–R84`) milestone summary

Frozen Rust commit on `master`: `1fc71d28` (`1fc71d286aae7902f950a61aab032ba9007984b0`; `51` files changed, `+15,548 / -585` vs. Wave 1 `4ebab95b`), with `../sat_solver` pinned and clean at `efe94012608a8ae23565ca161cc480d25723339d`. Across `4ebab95b..1fc71d28`, `Cargo.lock`, all `Cargo.toml` manifests, `versions.toml`, and `sat_solver.rev` have **zero diff** (all `25` workspace crates and wire formats unchanged).

- **Wave 1 (`R80`, `4ebab95b`):** bumped the `sat_solver` pin to `efe9401`, centralized target-owned pointer and coordinate authority while preserving the `Flat32` out-of-domain span error contract (`e630e3f4`, `aaa88e9c`), and added the CRC32C compare test.
- **Wave 2 (`R81A || R81B`, `c8c1fdc2`):**
  - `81A` (`54079d17..5a8335d5`): added shared pure-byte ELF64/PE32+ geometry in `crates/ir-analysis/src/geometry.rs` (4096-segment / 1 GiB caps, canonical spans, `PT_GNU_RELRO`/`relro_full_pages`, `PN_XNUM` / `e_shstrndx` / `SHN_XINDEX` parity, pure-BSS bounds, invalid `SHF_ALLOC` placement refusal).
  - `81B` (`f4c36e6e..743578fd`): added phased `[2, 1]` and `[1, 2]` relational RAM loop induction with equality coupling, structured predicates, `ExitAlign`/`ParityPeel`, and `Proof::PhasedLockstep` (`Proof::Lockstep` preserved for `[1, 1]`).
- **Wave 3 (`R82A || R82B`, `2b0c4fbc`):**
  - `82A` (`d112d9e4..d368c0cb`): added opt-in `--index-import-callbacks` discovery requiring bound RELRO ELF slots / read-only PE IAT slots, concrete argument proofs, unverified-PLT refusal, and authority-conflict rebuilding.
  - `82B` (`9251781f..bb380cb3`): allowed checked exact scalar-callee projection in comparison with cofinite `Demand` liveness, `Rc`-shared liveness summaries, `MAX_SPEC_WIDTH = 512`, and RPO unary/Cartesian fanout accounting.
- **Wave 4 (`R83A || R83B`, `d1226074`, test-fix `fed57fb8`):**
  - `83A` (`f7323cb0..3670b11c`): added opt-in `--isa-safety` CPUID/XGETBV feature-guard checker (non-vacuous guard reachability, leaf-1 premise, privileged/UMIP denylist, full-width witness replay).
  - `83B` (`9061a6b9..38b5ff14`): lifted `PCLMULQDQ` and legacy/VEX.128/VEX.256 `(V)PMADDUBSW` semantics (VEX.128 gated on AVX).
  - `fed57fb8`: classified `--index-import-callbacks` and `--isa-safety` in `crates/ir-cli/tests/support/schema_coverage.rs`.
- **Round 84 consolidation (`R84A || R84B`, `1fc71d28`):**
  - `84A` (`2f969eea`, `19a4c717`, `ba6db761`): split `crates/ir-sat/src/equiv/ram/relational.rs` into `relational.rs` (`665`), `relational/predicates.rs` (`309`), and `relational/align.rs` (`210`); restored the `1:1`-only 32-round uncoupled Houdini fallback after `16` coupled rebuilds; routed fallback-local construction caps via typed `AlignFailure`/`ScheduleFailure` (`allow_phased: bool`) and shared `is_solver_limit`, while requiring `!e.s.over_limit()` so genuine term-store overflow stays hard; added `cascading_shift_1to1_loop_falls_back_to_uncoupled_houdini` and `uncoupled_1to1_fallback_budget_error_still_tries_phased`.
  - `84B` (`86922a26`, `7b359846`): exposed single-source-of-truth `PublishedSummary::evidence_dependencies` in `crates/ir-index/src/lib.rs` (reused in `session/snapshot.rs` and `discovery/authority.rs`); split `crates/ir-cli/src/inspect/index/discovery.rs` into `discovery.rs` (`681`), `discovery/auth.rs` (`590`), and `discovery/authority.rs` (`170`); audited and clarified `MAX_AUTHORITY_REBUILDS = 4` (only an exclusion-free build publishes rows); added PE32+ (`--pe`), `--entry`, and `--emit-ir` smoke with valid Win64 `UWOP_PUSH_NONVOL(RBX)` unwind codes and renamed `refuse_unmodeled_pclmulqdq` to `valid_guarded_pclmulqdq` in `crates/ir-cli/tests/isa_safety.rs`.
- **Round 84 verification on exact `1fc71d28` (all 3 review tiers `Helium High` → `Sol Max` → fresh blind `Astra High` `APPROVED` on both arms):**
  - Release `custom-ir` (`1fc71d28`, built with `MGBA_BUILD_DIR`): SHA-256 `12dcced41d6a4eb3df3879687201e321ff4f0189cc4a6cb075e92c85dcce9551`.
  - `tools/check_solver_pin.sh` PASS; `tools/check_workspace_policy.py` PASS; `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; dual `clippy --locked --offline --workspace --all-targets -- -D warnings` PASS (only 4 pre-existing `sat_solver` manifest lint warnings).
  - Unfiltered `cargo test --locked --offline --workspace --no-fail-fast` (`CUSTOM_IR_REQUIRE_LIVE=1`, live mGBA, `POKEEMERALD_DIR`): **`3,807` passed, `0` failed, `35` ignored** across **`248`** suites.
  - `tools/cert_round.py --jobs 12 --skip-b1 --skip-cold-warm` vs. `r75-a3f31c3c` (`e342f6bda74a9ccf9117fe0dd9c6be2b1ab8078d7ecdb2dbf384fb8fdf5a24ee`): **`21/21` exact byte-for-byte V34 parity** (`0` lost exhaustive, `0` lost returns, `0` deltas), **`4/4` live `trace-audit v2` clean** (`0` ambiguous, `0` discrepancies), Emerald **QIDX v15** `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a`.
  - `REQUIRE_ALL=1 ./examples/run_all.sh`: **`9/9` PASSED** (including Lean 4 kernel non-vacuous execution proof and wrong-result rejection).
  - Python `tools` unittest (`test_*.py`): **`85/85` OK** (`2.915s`).

## Round 74 freeze and merge (merged to `master` first)

Frozen commit on `master`: `c4f76bf4` (`c4f76bf4edc285b008714869e2ae473c5a0b75d1`; `7` files changed, `+2,002 / -32` — **zero delta in `versions.toml`, `Cargo.lock`, or `sat_solver.rev`**), implementing **Alpha Distribution Engineering**:
- **`tools/cert_round.py --audit-lifter-expansion` + `tools/test_cert_round.py`:** opt-in ISA-expansion audit mode matching pure IR block-ID shifts semantically while failing hard on lost `exhaustive` sites, target changes, `open`/`corroborated → exhaustive` promotions, shared-block source transitions (`by_block()`), residual unmatched `source=None ↔ source!=None` transitions (`residual_by_ok`), multiplicity contractions/expansions, non-x86 byte-parity changes, new failures/truncations, and missing-field pre-R74 cache shortcuts (refusing candidate cache publication on any hard failure).
- **`tools/release_package.py` + `tools/release_smoke.py` + `tools/test_release_tools.py`:** two-repo source-layout & canonical-solver enforcement, portable `cargo build --message-format=json-render-diagnostics` artifact selection (`MGBA_BUILD_DIR=""`), ELF64 LE x86-64 checks, end-anchored greedy `readelf -d` parsing (preserving paths containing `]`), resolve-before-`normpath` system-lib & `$ORIGIN` & `ldd` portability gates (rejecting empty/bare-relative entries), deterministic tarball/manifest/checksums with fixed `LICENSE` naming (no invented `LICENSE`), link-free extraction, mandatory binary/manifest SHA-256 & byte-size reconciliation, strict MCP `2025-11-25` handshake + exact distinct-SSA `opt_ir` dataflow regex, ACK-enforcing detached mock GDB RSP (`vCont;c` only), and honest mGBA `stub_honest` (`--rom dummy.gba` diagnostic check) / `live_linkage_only` reporting.
- **`crates/ir-mgba-adapter/build.rs`:** explicit `MGBA_BUILD_DIR=""` opt-out, canonicalized `is_safe_bounded_watch_dir` (bounded existing dir/ancestor disjoint from `/`, `/tmp`, `$HOME`, `CARGO_MANIFEST_DIR`, and `OUT_DIR`; explicit nonexistent `MGBA_BUILD_DIR` tracked directly so stubs never go stale), and `-Xlinker -rpath -Xlinker <dir>` comma-safe linking.
- **`.github/workflows/release.yml`:** pinned `sat_solver` checkout, policy check after locked fetch, single bounded ASCII archive name reused across package, smoke, and exact-file artifact upload.
- **Reviews & verification:** blind `Gemini Helium (High)` (`f5bb5e48`: 1 P1, 5 P2, 5 P3 fixed) → `r74-sol-a` (`openai-codex/gpt-6.2-sol:max`, Turns 1–2: 27 findings fixed) → fresh blind `r74-astra` (`openai-codex/gpt-6.3-astra:high`, Turns 1–5 → **`Approved`**). Python `tools`: **`83/83` OK**; `check_solver_pin.sh` PASS; `check_workspace_policy.py` PASS; `0` `/home/dennis` matches; dual `clippy` clean; `mgba_conformance` **`10/10`** (`0.06s`); `MGBA_BUILD_DIR=""` stub settles in `0.04s`; live `RUNPATH` verified via `readelf -d`.

## Round 73 freeze and live certification

Frozen Rust commit on `round73` (rebased cleanly onto Round 74 `c4f76bf4`): `85e0cf01` (production Rust frozen at `98e463a5`; test-only `inspect.rs` stale-opcode fix in `85e0cf01`), implementing **Split `ymm0h..15h` Bank & Unified VEX.128/VEX.256 AVX/AVX2/FMA3** (**all `versions.toml` formats 100% frozen — `0` lines changed vs. `005a075d`**; **`0` lines changed in `Cargo.lock`**; `../sat_solver` pin untouched at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`).

Release binaries built from `98e463a5` (identical production code to `85e0cf01`):
- `custom-ir`: `21acf1df31fa0a8b3434bc243accd8ef6c026f7cbc2dcf87f265b5c20f08b4f6`
- `ir-linux-adapter`: `72996bf600e87a52921c89a78ac248bc101c5666a65a0a1ac7be3764171db86a`
- `ir-gdb-adapter`: `882794fdd2c6b5ad45b3c939373474a0699479e9d43670983df11512397ab172`
- `ir-mgba-adapter` (live dev build): `1bdfe0413d063d9554e473b6313e8678e2864f00903ebad731079e90e3a3a739`
- `ir-mgba-adapter` (portable `MGBA_BUILD_DIR=""` stub packaged in alpha tarball): `767ceeb6edf877c9ddb56cbc8cb2e6cc144656afa0fac16105f61624bcd2b063`
- Portable release archive: `custom-ir-alpha-r73-linux-x86_64.tar.gz` (`37,236,812` B, SHA-256 `926f754f03d3ff12b677594510c31aa045a31a753266cb629fbfd70b912a12fa`; clean-room `release_smoke.py` **`status: passed`**, `mcp: {opt_ir_ok: true, tools_count: 39}`, `ir-linux-adapter: ExactMatch (27 steps, 4352 B)`, `ir-gdb-adapter: Returned / return_boundary_only`, `ir-mgba-adapter: stub_honest`)
- Emerald **QIDX v15**: `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R72)

Key Round 73 deliverables:
- **Split physical `ymm0h..15h` (`RegId(48..=63)`):** companion-aware ABI liveness, frame-escape checks (`frame.rs`), `AbiScalars.code_pointer` cache key (`l3/inputs.rs`), backward return slices (`slice_view.rs`, `dossier/query.rs`, `inspect/report.rs`), `whole/record.rs`, `pseudo/mechanics.rs`, `eval/guest.rs`, and `arch-x86` vector/float/packed/simd updates.
- **Unified VEX.128/VEX.256 AVX/AVX2/FMA3 lifter (`crates/lifters/arch-x86/src/vex.rs`):** exact `iced_x86::Code` allowlists covering `vzeroupper`/`vzeroall`, moves/streaming/broadcasts, scalar & packed FP (all 32 cmp predicates, `Per128` horizontal ops, `vround*`, `vblend*`, `vcvt*` incl. narrowing 256→128), genuinely fused FMA3 (`FpKind::Fma`, `negate_non_nan`, Intel SDM `0*inf+qNaN` IE suppression, `denormal_source3`), `vptest`/`vtestps`/`vtestpd`, `vpmovmskb`/`vmovmsk*`, `vpinsr*`/`vpextr*`, `vextract*`/`vinsert*`/`vperm2*`/`vpermq`/`vpermd`/`vpermps`/`vpermil*`, integer ALU/sat/shifts (incl. AVX2 variable shifts & overshift semantics), `vpmovzx*`/`vpmovsx*`, `aligned_mem` rules, VEX.128 `ZeroUpper` vs legacy SSE `Preserve`, and selected-half reads (`read_ymm_halves` / `lift_vex256_imm_blend`) across `vextract*128`, `vinsert*128`, `vperm2*128`, `vpermq`/`vpermpd`, `vpblendd`, and `vblendps`/`vblendpd`.
- **Live runtime & CLI:** Linux `NT_X86_XSTATE` (`0x202`) dynamic buffer growth + short-write check + `XSTATE_XCR0_OFF = 464` YMM gate + `xcomp_bv` compacted rejection + `ENODEV`/`EINVAL`/`EIO`/`ENOSYS` fallback + preserving valid `MXCSR=0` + `LegacyFp(Box<Fp>)`; GDB XML `ymm0h..15h` exact-width checks across `from_xml`/`decode_slots`/`encode_single*` + duplicate `gdb_regnum`/IR-reg rejection + leading-zero rejection; `live.rs` full `(48..64)` bank probe with `UnknownRegister`/`MissingRegister`/`UnsupportedCapability` fallback (lockstep IRPB v8 — pre-R73 mixed-version peers fail closed without reusing a closed transport); `parse_write_regs` 128-bit hex + alias-conflict rejection (`r48` vs `ymm0h`); `BarrierReason::Fence` allowance in `sandbox.rs`; `--reg rflags` reserved-bit/duplicate/conflict validation.
- **Reviews & blind QA (all approved):** Checkpoint A blind `Gemini Helium (High)` (`0816ff77`) + `r73-sol-a` Turn 1 (fixed) → Checkpoint B blind `Gemini Helium (High)` (`5910f593`: 0 P1, 2 P2, 6 P3 fixed) → warm `r73-sol-a` Turns 2–3 (`openai-codex/gpt-6.2-sol:max`: 5 P2, 2 P3 fixed incl. FMA `0*inf+qNaN` IE flag & empirical `NT_X86_XSTATE` offset 464 `XCR0`) → fresh blind `r73-astra` (`openai-codex/gpt-6.3-astra:high`, Turns 1–3: 0 P1, 4 P2, 2 P3 fixed → **`Approved`**). Blind `Gemini Helium (High)` headless RE QA (`5c5256b8`): **0 P1**, **400/414 YMM functions clean (96.6%)** in `fmod.dll`, exact `ExactMatch` Linux ptrace `diff-exec` on `ymm0h/1h`, 8-lane AVX2+FMA3 FFT butterfly (`0x180009570`) evaluated cleanly in `11,847` steps, FMA3 Cody-Waite `π/2` (`0x180136fe0`) matching `math.pi/2` to `1.665e-16`; non-blocking follow-ups logged below (`ymm*h = 0x0` `pseudo` clutter after `vzeroupper`/scalar VEX.128, unlabeled return tuples, unmodeled mnemonic/query filter, `rm(mxcsr)` CSE under `--assume-default-mxcsr`, and 50 remaining `fmod.dll` unmodeled sites: 10 `rcpps`, 14 `*mxcsr`, 6 `v*gather*`, 6 `int 29h`, 3 `cpuid`, 3 `pcmpistri`, 2 `vdpps`, 2 `vmaskmovps`, 2 `*addsubps`, 1 `fxsave`, 1 AVX-512 `vpbroadcastq zmm`).
- **Verification & 21-target Tier 2 expansion-audit cert (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py`; `0` lines changed in `versions.toml`/`Cargo.lock`/`sat_solver.rev`; `0` `/home/dennis` matches; dual `clippy --workspace --all-targets -- -D warnings` clean; unfiltered `cargo test --locked --offline --workspace --no-fail-fast` (`CUSTOM_IR_REQUIRE_LIVE=1`, `POKEEMERALD_DIR`) **`3,723` passed, `0` failed, `35` ignored** (`240` result lines, incl. `72` doctests across `24` crate doc targets); Python `tools` **`83/83`**, `contracts/runtime` **`11/11`**, `tools/trace` **`17/17`**; `REQUIRE_ALL=1 ./examples/run_all.sh` **`7/7`** (`MCP tools=59`); extended suites: `native_differential -- --ignored` PASS (`441,336` legacy + `5,438+` AVX/AVX2/FMA3 + `7×` 32B `#GP` incl. AVX2-gated `vmovntdqa`, `0` mismatches), `ir-fuzz --test oracles` **`44/44`** (`2` ignored), `ir-lean -- --ignored` **`17/17`**, `x86_benchmarks -- --ignored` **`3/3`**, `gdbserver_live` **`4/4`**, `emerald_runtime` **`3/3`**, `runtime` **`25/25`**, `x64_modern_r72` **`4/4`**, `x64_avx2_fma_r73` **`3/3`**. Quiet-host `tools/cert_round.py --jobs 12 --audit-lifter-expansion` vs. R72 `48b6384a` (`13m24s` incl. stub build + package + smoke; `b1_wall_seconds=368.518s`): **`21/21` `j1/j4 == j12`**, **`21/21` `cold == warm` (`0` misses)**, **`4/4` live `trace-audit v2`**, **`13/21` exact byte-for-byte R72→R73 parity**, **`0` lost `exhaustive`, `0` target changes, `0` shifted `exhaustive`, `0` ambiguous, `0` lost return PCs, `0` new failures/truncations**; `fmod.alone` `unmodeled_here` **`73 → 43` (-41.1%, -70% since R71)**, `+4` `exhaustive`, `+74` `machine_returns`, `-1` `delegation_truncated`; `GeometryDash.linked/+optin` `unmodeled_here` **`26 → 19`**, `+8` `machine_returns`. Candidate cache saved at `/home/dennis/.cache/custom_ir-cert-baseline/r73-85e0cf01`. Evidence archive: `/home/dennis/.cache/custom_ir-round73-85e0cf01-evidence.tar.gz` (`16,766` B, SHA-256 `39c551e2b0f50a9f0a1271c62bc6b73908b5ee01274074d74c593e19bc56f41a`; `5/5` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §75](PROFILE.md#75--round-74--round-73) for full tables.

## Round 72 freeze and live certification

Frozen Rust commit on `master`: `48b6384a` (`48b6384a6b77703714d542b568ea59bbf16af6c6`; `15` files changed, `+3,326 / -357` vs. `475edc6c`), implementing **"Unified x86-64 SIMD/VEX Pipeline & Tier 1 Modern x86-64"** (**all `versions.toml` formats 100% frozen — `0` lines changed vs. `be2c796e`**; **`0` lines changed in `Cargo.lock`**; `../sat_solver` pin untouched at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`).

Release binaries built from `48b6384a`:
- `custom-ir`: `8aaa0bbb4a920f4af18e56d523172d620c9b6b31a6939c63b59acd53ed2184d0`
- `ir-linux-adapter`: `11f1f8b3c01dd081cdbd34399cec0795cc5b159d8f5eb0d97b83d67900296c65` (byte-identical to R71)
- `ir-mgba-adapter`: `3cda03fc303e0e9362a3fc758c8f4a6b648f0b0fa063c5450a4d5305bb9c5029` (byte-identical to R71)
- `ir-gdb-adapter`: `71f21887bc9208351f6a2545f6b8af3ee1b2e46a5e4249dcb011a0e6aac0823b` (byte-identical to R71)
- Emerald **QIDX v15**: `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R71)

Key Round 72 deliverables:
- **Unified x86-64 SIMD/VEX pipeline & Tier 1 modern x86-64:** unified `vector.rs` (`VectorDesc` / chunk-offset helpers) supporting SSE2–SSE4.2 packed integer and FP (`float.rs`, `packed.rs`, `simd.rs`), BMI1/BMI2 (`bmi.rs`), `movntps` + `sfence`/`lfence`/`mfence` barriers, `ptest`, `lock cmpxchg16b`, `repne scasb` (deferred zero-count reads), CPUID-gated `lahf`/`sahf`, and `popfq` NT/reserved-bit guards (`stack.rs`, `strings.rs`, `integer.rs`, `scalar.rs`, `build.rs`).
- **RFLAGS profile soundness (`48b6384a`):** `validate_x86_rflags_profile` in `ir-runtime/src/ir_eval_machine.rs` enforces `(flags & !0x0cd5) == 0x0202` at both `IrEvalMachine::new` and `IrEvalMachine::apply`, ensuring lifted `PUSHFQ`/`POPFQ` never silently drop or retain stale aggregate bits (`TF`, `NT`, `AC`, `ID`, or `IF = 0`).
- **Differential & real-binary coverage:** expanded `arch-x86/tests/native_differential.rs` to **`441,336` matched model runs** (`446,832` native cases, `4,345` stubs, **`0` mismatches**, `0` unavailable CPU features across 10 CPUID-gated families: `base`, `bmi1`, `bmi2`, `cx16`, `lahf_lm`, `sse2`, `sse3`, `sse4_1`, `sse4_2`, `ssse3`) and added `crates/ir-cli/tests/x64_modern_r72.rs` (`4/4` release).
- **Reviews & blind QA (all approved):** blind `Gemini Helium (High)` review (`e4d04650`: 0 P1, 4 P2 fixed in `c057a6de`) → `r72-sol-a` (`openai-codex/gpt-6.2-sol:max`, Turns 1–3 → **`Approved`**, plus non-blocking P3 fixed in `04485edc`) → fresh blind `r72-astra` (`openai-codex/gpt-6.3-astra:high`, Turn 1 `Changes Requested` with 1 P1 + 2 P2 + 1 P3 fixed in `c1843472` + `48b6384a` → Turn 2 **`Approved`**). Blind `Gemini Helium (High)` headless RE QA (`857895b7`): **`0` P1 correctness bugs**, 3 P2 + 2 P3 non-blocking R73 follow-ups (standalone `eval` halting at `barrier[fence]`, `ResolverStopped(Unsupported)` after `Op::Barrier`, conditional `popfq` trap classifying function unmodeled, verbose `crc32`/`pdep`/`pext` pseudocode, `--reg rflags`).
- **Certification on exact frozen `48b6384a` (all suites PASS; `docs/wiki/` intentionally deferred per user preference):** `check_solver_pin.sh`; `check_workspace_policy.py`; `0` lines changed in `versions.toml` and `Cargo.lock` vs. `be2c796e`; `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; dual `clippy --workspace --all-targets -- -D warnings` (with and without `MGBA_BUILD_DIR`, `0` workspace warnings); unfiltered `cargo test --locked --offline --workspace` (`CUSTOM_IR_REQUIRE_LIVE=1`, `MGBA_BUILD_DIR`, `POKEEMERALD_DIR`) **`3,716` passed, `0` failed, `35` ignored** (`239` suites, incl. doctests **`72/72`**, `31` suites); Python `tools` **`73/73`** (`2.835s`), `contracts/runtime` **`11/11`** (`33.056s`), `tools/trace` **`17/17`** (`0.429s`); `REQUIRE_ALL=1 ./examples/run_all.sh` **`7/7`** (`MCP tools=59`); extended release suites: `ir-fuzz --test oracles` **`44/44`** (`2` ignored), `ir-lean -- --ignored` **`17/17`** (`7` suites), `x86_benchmarks -- --ignored` **`3/3`**, `native_differential -- --ignored` **`441,336` matched / `0` mismatches** (`4.25s`), `x64_modern_r72` **`4/4`**, `gdbserver_live` **`4/4`**, `round71_integrity` **`6/6`**, `round71_phase_b` **`5/5`**, `runtime` **`25/25`**, `mcp` **`122/122`**, `emerald_runtime` **`3/3`**.
- **21-target Tier 2 V34 certification & lifter-expansion audit:** `tools/cert_round.py` (strict parity gate, left unmodified) passed **`21/21` B.1 `j1/j4 == j12`** (`363.818s`) and exited `1` at B.2 `fmod.alone` strictly due to expected x86-64 lifter expansion (IR block-ID shifts on 4 `exhaustive` jumps and 2 `machine_return` sites exposed after lifting `mulps`/`addps` and `movntps`/`sfence`). Supplemental audit completed all **`21/21` `cold == warm`** (`0` misses) and **`4/4` live `trace-audit v2`** (`0` ambiguous, `0` discrepancies), verified **`12/21` exact byte-for-byte R71→R72 SHA-256 parity** (incl. `emerald`, `sm64-default`, `zlib1.alone`, and 8/9 ELFs), **`0` true lost `exhaustive` sites across all 21 targets** (**`+8` net new**: `+3` `fmod.alone`, `+5` `GeometryDash.linked/+optin`), and traced **all 4 `lost_machine_return_sites`** to 3 instructions R71 previously failed to lift (`mulps`/`addps`, `movntps`/`sfence`, `ptest`). Real-world PE `unmodeled_here` reductions: `fmod.alone` **`143 → 70` (-51.0%, compressed `5.51 → 4.22 MB`, `unmodeled` `2,478 → 2,360`)**, `libcocos2d.alone` **`21 → 13`**, `libExtensions.alone` **`5 → 4`**, `GeometryDash.linked` **`28 → 19`**. Audited R72 baseline cache saved at `/home/dennis/.cache/custom_ir-cert-baseline/r72-48b6384a`. Evidence archive: `/home/dennis/.cache/custom_ir-round72-48b6384a-evidence.tar.gz` (`116,869` B, SHA-256 `94c05037e07e1a730ebdb0c8fd2426cb9a0579c707c8a8d8ed23eb28c2d8d3fe`; `16/16` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §74](PROFILE.md#74--round-72) for full tables.

## Round 71 freeze and live certification

Frozen Rust commit on `master`: `e3b8298d` (main Round 71 Rust commit `8082d287`, `56` files changed, `+5,798 / -757` vs. `be2c796e`, plus test-only `cli.rs` phrasing update `e3b8298d`, `+5 / -1`), implementing **"Pre-v1.0 Integrity Hardening & Truthful Runtime"** (**all `versions.toml` formats 100% frozen — `0` lines changed**; **`0` lines changed in `Cargo.lock`**; `../sat_solver` pin untouched at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`).

Release binaries built from `8082d287`:
- `custom-ir`: `8a8cef748db4acdf57f7b566de9225e1c14d5bfc6ac7fc6b029ab9eb593771ac`
- `ir-linux-adapter`: `11f1f8b3c01dd081cdbd34399cec0795cc5b159d8f5eb0d97b83d67900296c65`
- `ir-mgba-adapter`: `3cda03fc303e0e9362a3fc758c8f4a6b648f0b0fa063c5450a4d5305bb9c5029`
- `ir-gdb-adapter`: `71f21887bc9208351f6a2545f0b8af3ee1b2e46a5e4249dcb011a0e6aac0823b`
- Baseline R70 (`db0a848c`): `d45f3fd8488376a0ff7232ace4194b1a3eba04634346dd5ad6bfd0a6515c040c` (`3m39s` via `tools/build_baseline.sh`)
- Emerald **QIDX v15**: `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R70)

Key Round 71 deliverables:
- **Core file, admission & worker integrity (`71.1`):** unified `ir_core::io::PinnedOutput` / `prepare_outputs` pinning parent directory FDs first, rejecting input/output aliasing (including symlinks, hard links, and post-binding `project.linked_libraries`), and staging privately (`0o700` on Linux `x86_64`/`x86`/`aarch64`) with inode verification; fixed `compare --private-stack` matrix; routed `--elf`/`--pe`/GBA reads through bounded regular-file admission with two-pass ELF `p_memsz <= 1 GiB` and checked synthetic import-slot advancement, plus uniform `<= 32 MiB` GBA ROM caps; centralized 8 MiB worker-thread stacks across `ir-index` and routed `Snapshot::validate_bytes` through full `validate_exports` admission.
- **Linux ptrace adapter integrity (`71.2`):** decoded full software-breakpoint instruction spans through the original-byte overlay, required established instruction boundaries and ref-counted overlaps; refused `MAP_SHARED` writes and poisoned on partial write; upgraded `RunUntil::Return` pending signals to `IRPB v8` `StopReason::SignalStop` with exact GDB signal numbering (incl. `SIGRTMAX=64 -> 78`), deterministic `clone`/`fork`/`exec` task reaping, and `EventQueue`-atomic `pending_refreshes` with occurrence-wide `ObjectId` deduplication and `VptrSample.receiver_addr` DSO attribution checks (`diverge.rs` event-order object inventory).
- **mGBA & live GBA correctness (`71.3`):** strictly read-only `--save` input copied into a memory-backed `VFile` (1 MiB cap accommodating 128 KiB Flash1M + 16-byte mGBA RTC trailer), savedata included in checkpoints with poisoning on partial restore; privilege-mode-keyed two-step Thumb `BL` causal state machine with cycle-based pre/post-instruction IRQ timing (`MGBA_STEP_IRQ` vs `MGBA_STEP_POST_IRQ`) and full pre-IRQ `MgbaCpuState` snapshots; chunk-independent execution (immediate frame key transitions, atomic exec-probe batch rollback, keyed return goals invalidated on mode change or `apply`, RAM writes before CPU pipeline refill); conservative DMA `WatchHit` IRPB v8 encoding and 256-ring overflow reporting via `Recording::with_attestation` + `events_truncated`; constant-scope GPIO `[0xC4, 0xCA)` (`VerifiedAtStop`) vs ROM-byte/AGBPrint (`Diverged`) attestation and GBA ROM/ELF/index identity verification.
- **Static ELF `SHT_RELA`, N64 CIC matrix, workspace coherence & CLI/MCP polish (`71.4`):** static ELF `SHT_RELA` `R_X86_64_IRELATIVE` holes with `O(N log N)` sorted overlap & 1M entry budget checks; N64 CIC-6102/6103/6105/6106 IPL3 fingerprinting across `.z64`/`.v64`/`.n64`; shared-read `challenge --overlay` transaction and single-snapshot `workspace refresh` staging; `--version`/`-V`, flexible `--help` (respecting `--`, `verify --bogus` exit `2`, clean `verify`/`check --format json --help`), magic-byte format hints (narrowed `MZ`+`PE\0\0` check for GBA), `ir-linux-adapter --help/--version`, and R70 deferred UX fixes (0 stdout on failed `--around-pc`, inner/outer MCP `truncated` alignment, `patch_list`/`patch_export` `name` synchronization, `patch_inspect` `short_id`). Added `crates/ir-cli/tests/round71_integrity.rs` and `crates/ir-cli/tests/round71_phase_b.rs`.
- **Reviews & blind QA (all approved):** Checkpoint A blind `Gemini Helium (High)` + `Sol Max` (`r71-sol-a`); Checkpoint B blind `Gemini Helium (High)` → warm `r71-sol-a` (Turns 2–6 → **`Approved`**) → fresh blind **`r71-astra`** (`openai-codex/gpt-6.3-astra:high`, Turns 1–4 → **`Approved`**, confidence `0.98`). Blind `Gemini Helium (High)` headless RE QA validated ELF, overlay/patch/workspace, `challenge`, MCP, and live Linux workflows end-to-end; all 3 QA P2 ergonomics items (`transfer:` help text, `ir-linux-adapter --help/--version`, GBA `--save`/magic preflight) fixed before freeze.
- **Certification on exact frozen `8082d287`/`e3b8298d` (all PASS; `docs/wiki/` intentionally deferred per user preference):** `check_solver_pin.sh`; `check_workspace_policy.py`; `0` lines changed in `versions.toml` and `Cargo.lock`; `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; dual `clippy --workspace --all-targets -- -D warnings` (with and without `MGBA_BUILD_DIR`, `0` warnings); unfiltered `cargo test --locked --offline --workspace` **`3,711` passed, `0` failed, `35` ignored** (`238` suites); doctests **`72/72`** (`31` suites); Python `tools` **`73/73`**, `contracts/runtime` **`11/11`**, `tools/trace` **`17/17`**; release live suites (`CUSTOM_IR_REQUIRE_LIVE=1`): `emerald_runtime` **`3/3`**, `gdbserver_live` **`4/4`**, `mcp` **`122/122`**, `round71_integrity` **`6/6`**, `round71_phase_b` **`5/5`**, `runtime` **`25/25`**; `REQUIRE_ALL=1 ./examples/run_all.sh` **`7/7`** (`MCP tools=59`); quiet-host Tier 1 **`tools/cert_round.py --jobs 12 --skip-b1 --skip-cold-warm`** (`5m49s` cert wall time after `3m39s` R70 baseline build): **`21/21` exact byte-for-byte R70→R71 V34 SHA-256 parity (`0` diffs, `0` soundness deltas)**, **`4/4` live `trace-audit v2` clean**, baseline cache saved at `/home/dennis/.cache/custom_ir-cert-baseline/r71-8082d287`. Evidence archive: `/home/dennis/.cache/custom_ir-round71-e3b8298d-evidence.tar.gz` (`103,156` B, SHA-256 `faafe96c9a1016b7cee5ad980fd5c03b7ba487e72a77067e870d4e31297b18c2`; `7/7` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §73](PROFILE.md#73--round-71) for full tables.

## Round 70 freeze and live certification

Frozen Rust commit on `master`: `db0a848c` (`db0a848cb2e48262509f393e5690cc0a0a54713b`:
main Round 70 commit `24f543e4`, `72` files changed, `+5,469 / -735` vs. `605ff913`, plus
test-only `ETXTBSY` retry `db0a848c`, `+22 / -10`), implementing **"Live GDB Safety,
Stop Truthfulness, Patch Continuity & Zero-Crate Disassembly"** plus user-approved
Tier 1/2/3 certification caching in `tools/cert_round.py` (**`[irpb] version = 7 → 8`**
in `versions.toml`; Schema **V34**, QIDX **v15**, and all 11 other formats 100% frozen;
**`0` lines changed in `Cargo.lock`**; `../sat_solver` pin untouched).

Release binaries built from `db0a848c` (`3m27s`, exact pre- and post-certification `sha256sum -c` match):
- `custom-ir`: `4aaf067a5f0295b0d14a0c9973e715741c25d1d83d44a3080c3543998f99bdbf`
- `ir-gdb-adapter`: `6e4578d5a6aff56e5a6b2f203d765fbf364b7b91c57a4c318c473425bf72501f`
- `ir-linux-adapter`: `3fa0cf39f4f91f7e964c1bfe92170cc2db19ea4faab3e987cf789460f7627bc2`
- `ir-mgba-adapter`: `e85a5036e178086366b8392e3b0ed65583baee794860ae4be6dc3b54d6fc2a77`
- Baseline R69 (`977d812a`): `b56573e10f1e8565c46965c72becb5675e44f501db8228e69a7f3efd2afc1f59` (`3m48s` via `tools/build_baseline.sh`)
- Emerald **QIDX v15**: `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R69)

Key Round 70 deliverables:
- **Live GNU `gdbserver` safety & stop truthfulness (`IRPB v8`):** fixed `rsp.rs` handshake/RLE & PE `revision_id` offset lookup (`605ff913`), unhandled continuation traps reporting `SignalStop(5)` instead of terminal `Fault`, single absolute `run_deadline` across streamed probes/continuations restoring `(prev_dl, prev_read, prev_write)` on every exit and `interrupted == true`, `return_watch` preserved across inner errors for cleanup, failed transmitted `G` fallback unconditionally aborting + latching `Diverged`, `last_handled_probe` recorded before fallible `Hit` enqueue, duplicate source-side `Transfer` `emit_extra_projections` removed, `xx`-slot refusal without poisoning, truncated slot-aligned `G` fallback without literal `xx`, post-abort `shutdown_report()` `Err`, and 256-thread pagination termination (`mock_stub` + new live `crates/ir-cli/tests/gdbserver_live.rs` with `ETXTBSY` retry in `db0a848c`).
- **Patch continuity, runtime divergence & MCP safety:** tracked `raw_code_mutations` by mapping exec segments to runtime and intersecting `[rt_start, rt_end)` (avoiding false overflow on heap `< runtime_base`), rebased PE relocations from `pe.base()` and excluded zero-fill `DIR64`, ELF `relocation_spans`, `overlaps_unverified_bytes`, and GBA GPIO/RTC hole (`0x0800_00c0..0x0800_0100`); `apply_revision` refuses overflow for both `from_observed` modes, batches by 64 KiB `MAX_MEM_READ_BYTES`, transitions metadata on equivalent-byte distinct revisions (`no_op: false`, `status: "metadata_transition"`), and latches `Diverged` on first mismatch; `diff_live` prioritizes `raw_code_mutations` and detects `reverted_active_patch`; atomic no-clobber exclusive save (`hard_link` + unlink when `!overwrite`) and `DataSymbol.size` in `patches.rs`; `gdb_eligibility` enforces `.z64` and file-backed spans (incl. `"base"`) + `target_bounds`/`overlay_body_coverage`; `trim_value_to_cap` reserves trailing `\n` and fails cleanly if cap cannot fit `{"truncated":true}\n`; added MCP `disasm_around_pc`, `patch_load`, and `patch_export` (**`67` total** registered MCP tools: `62` `tool!` + `5` `check_tool!`; Demo 06 sees `59`).
- **Zero-crate disassembly & pseudocode hull fix:** added `crates/ir-cli/src/disasm.rs` (`iced-x86` `intel` feature, `0` new deps) with N64 KSEG0 canonicalization via `ir_index::GuestDataAddr::resolve`, ELF restricted to `elf.mappings()` (`p_filesz`), PE synthetic IAT and raw GBA header excluded, bounded x86 sweep (`65_536`) with hole check, nearest contiguous predecessor suffix under tight `--max-bytes`, Thumb `BL` suffix non-overlap + `--after` resumption at `owner + 4`, and MIPS `delay_slot`; removed `min_pc..max_end` hull snap in `ir-report/src/pseudo/render.rs` (only exact entry `bb0` or PC strictly inside surviving instruction bytes); kept base index join on empty `--patch` in `search_image.rs`; added `crates/ir-cli/tests/round70_features.rs` and shared `crates/ir-cli/tests/support/live_gdb.rs`.
- **Tier 1/2/3 certification caching (`tools/cert_round.py`):** added `--skip-cold-warm`, `--baseline-cache`, and `--save-candidate-cache` (immutable-generation `cert_round_cache_v1` layout with atomic `os.replace` manifest, SHA-256 `soundness()` short-circuit, and B.1 `j12` reuse as B.2 `candidate`), keeping `cold`/`warm` ON by default for Tier 2 and deferring Tier 3 (`--full-serial`, clean-room double-checkout, slow `--ignored` benches) to milestone rounds.
- **Reviews & blind QA (all approved):** Checkpoint A blind `Gemini Helium (High)` + `Sol Max` (`r70-sol-a`, 5 turns) → **`Approved`**; Checkpoint B blind `Gemini Helium (High)` (1 P1, 3 P2, 5 actionable P3s fixed) → warm `r70-sol-a` (turns 6–9) → **`Approved`** → fresh blind `r70-astra` (`openai-codex/gpt-6.3-astra:high`, turns 1–4: `7/10` → `8/10` → `8.5/10` → **`9.5/10 Approved`**). Blind `Gemini Helium (High)` headless RE QA passed ELF, PE (`libcocos2d.dll`), GBA (`pokeemerald.gba`), `disasm`, pseudo windowing, CLI+MCP patch continuity, and live GNU `gdbserver` workflows; top QA bugs fixed in `24f543e4` (tight `--max-bytes` contiguous predecessor suffix, Thumb `BL` `--after` at `owner + 4`, CLI `read-bytes --patch`/`search-image --patch` emitting `revision_id` + `patched: true`, GBA header & `install_watch` wording). Deferred R71 UX follow-ups: `inspect --around-pc` on L1-folded interior ALU PCs (e.g., `0x401037` in `c_sys_easy.elf`) refuses cleanly without pre-fold instruction metadata (preserving hull-removal soundness) and leaks stdout headers on error; `runtime_session_start` inner `truncated: true` vs outer `truncated: false` at `--max-output-bytes 256`; `slice_function`/`specialize_function` duplicate field error wording; `Trace(...)` Debug wrapper in overlap watchpoint error; PE leaf exports unanchored; `disasm --include-l0` raw reg IDs; redundant pseudo window summary lines & unnamed omitted block; `patch_list` missing workspace patch `name` & `patch_inspect` rejecting `short_id`; duplicated MCP `options`; decimal vs hex consistency across `read-bytes`/`search-image`/`runtime_session_inspect` vs `disasm`.
- **Certification on exact frozen `db0a848c` (all PASS; `docs/wiki/` intentionally deferred per user preference):** `check_solver_pin.sh`; `check_workspace_policy.py`; `versions.toml` ONLY `[irpb] 7 → 8`; `0` lines changed in `Cargo.lock`; `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; `clippy --locked --offline --workspace --all-targets -- -D warnings` PASS both without `MGBA_BUILD_DIR` (`7.10s`) and with `MGBA_BUILD_DIR` (`0.70s`; 1 pre-existing `sat-types` manifest warning); unfiltered `cargo test --locked --offline --workspace` **`3,690` passed, `0` failed, `35` ignored** (`236` suites; incl. doctests **`72/72`**, `31` result lines across `24` crates); Python `tools` **`73/73`** (`2.842s`), `contracts/runtime` **`11/11`** (`22.843s`), `tools/trace` **`17/17`** (`0.478s`); release extended suites (`CUSTOM_IR_REQUIRE_LIVE=1`): `ir-gdb-adapter` `mock_stub` **`7/7`** (`10.96s`) + `qemu_live` **`3/3`** (`0.11s`), `ir-mgba-adapter` `mgba_conformance` **`5/5`** (`0.06s`), `ir-cli` `emerald_runtime` **`3/3`** (`1.12s`), `mcp` **`122/122`** (`0.59s`), `patch_round68` **`7/7`** (`0.36s`), `qemu_patch_live` **`1/1`** (`0.36s`), `round70_features` **`4/4`** (`0.01s`), `gdbserver_live` **`4/4`** (`2.07s`); Tier 1 **`tools/cert_round.py --jobs 12 --skip-b1 --skip-cold-warm`** + post-cert hash check + Emerald QIDX v15 + `REQUIRE_ALL=1 ./examples/run_all.sh` (**`7/7`**, `0` skipped, `MCP tools=59`) in **`5m51s`** total (vs. R69's `15m32s` for `cert_round.py` alone, cold baseline cache): **`21/21` explicit byte-for-byte R69↔R70 V34 SHA-256 parity (`0` diffs, `0` soundness deltas)**, **`4/4` live `trace-audit v2` clean** (`0` ambiguous, `0` discrepancies); baseline caches populated at `/home/dennis/.cache/custom_ir-cert-baseline/{r69-977d812a,r70-db0a848c}` for warm R71+ runs. Evidence archive: `/home/dennis/.cache/custom_ir-round70-db0a848c-evidence.tar.gz` (`105,724` B, SHA-256 `32211e730ffc567da6c880221041b2077383fadd2df410e80d21bd547926962d`; `19/19` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §72](PROFILE.md#72--round-70) for full tables.

## Round 69 freeze and live certification

Frozen Rust commit on `master`: `977d812a` (`977d812ac3922f4b1e4e4f6d9b62024e35e51868`,
`30` files changed, `+3,549 / -155` vs. `efe44e3f`: Phases `69.1`–`69.4` `e6b8fa57`,
Checkpoint B Tier-1 fixes `a31ee5b3`, Tier-2 fixes `adf392d1` / `c5a11a3f` / `9f63dbf5`,
Tier-3 Astra fixes `977d812a`), implementing **"Frozen-Format Consolidation, Live Headless
Runtime & Patch Reliability Matrix"** (**all 12 `versions.toml` entries 100% frozen** —
`0` lines changed in `versions.toml` and `Cargo.lock`; `../sat_solver` pin untouched at
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`).

Release binaries built from `977d812a` (exact pre- and post-certification `sha256sum -c` match):
- `custom-ir`: `8f167a60b068d6d7e06b93ea66c58f80f01f9ebd668b2784f2b0f3391401060f`
- `ir-linux-adapter`: `b996f11671c467ac0b0874fbe067dce6793e144d4353a390d3d93a51d0b665d2`
- `ir-mgba-adapter`: `9715696fb3223d51caf53b5c2c0e39e4bbb762682a296b48c7c28956903ba0dd`
- `ir-gdb-adapter`: `e6e062367d28a3994109633fc760ef87d22848b4864476dd879fa7da66fda014`
- Baseline R68 (`a8b7a050`): `e027811c0f8861a9e5ce4a2a2fdde74cc5f1ac16f77d2bc4e6e868583d7f0990`
- Emerald **QIDX v15**: `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (repeated-build verified, bit-identical to R64–R68)

Key Round 69 deliverables:
- **Phase `69.1` — Consolidation & soundness-preserving fixes:** updated stale `POKEEMERALD_DIR`-gated `check_queries::real_bios_div_lifts_swi_as_arch_barrier` to keep `barrier[6]` and open-CFG `UNKNOWN` (exit `2`) soundness intact while adding `closed_cfg_with_barrier_and_zero_trap_sinks_exits_zero` (exit `0`); added case-insensitive GBA `"cpsr"` flag-register hint (`n, z, c, v, t`); added sticky `diverged_or_mutated_code` latch + `is_patched_or_diverged` suppressing base-index `metadata` across `runtime_session_{start,inspect,control,close,extract_observations}` (incl. initial handshake before trimming, `terminate`/`drain`, `WriteMemory`/`WriteRegs`, and `apply_revision`); included `revision_id` in MCP `Decompile`/`Export` structs with explicit `Slice`/`Specialize` rejection and exact error parity; removed synthesized `OverlayProvenance::Agent` on commentless dirty functions (`inspect.rs` renders `overlay_dirty` selectors cleanly); added optional `--check-callee-saved` on `compare --base-vs-patch` and MCP `proof_compare` (`sysv`, `win64`, `aapcs`; rejects `o32`/others, `--axioms`, property/standalone/base-only; preserves first ABI result alongside `--register`); propagated `open_regular_nofollow(path, label)` OS errors without leaking `/proc/self/fd/...`; and shared `patch::affected_symbols` between CLI `patch verify --format json` and MCP `patch_*`.
- **Phase `69.2` — Live headless runtime regression matrix:** upgraded `crates/ir-gdb-adapter/tests/qemu_live.rs` with `/proc/<pid>/fd` socket-inode listener ownership checks and immediate `ChildGuard` wrapping across live `qemu-x86_64`, `qemu-mips` (`FR=1`), and new `qemu-arm` ARM→Thumb fixtures; added `crates/ir-cli/tests/qemu_patch_live.rs` (real end-to-end Stage A↔B `qemu-x86_64` `apply_revision`/readback/revert/exit-1/data-only-mutation test); expanded `crates/ir-mgba-adapter/tests/mgba_conformance.rs` with deterministic multi-frame boot + scheduled joypad + WRAM mutate/restore + ROM read-only + watchpoint test; added env-gated `crates/ir-cli/tests/emerald_runtime.rs` (`VerifiedInterval` `EventJournal` Trace v2 mutation refusal, `ReadKeys`/`Random`/`SeedRng` oracles, CLI `diverge` bounded `Inconclusive`/`step_limit` + `Divergence`, and `diff-exec` `ExactMatch`); and enforced `CUSTOM_IR_REQUIRE_LIVE=1` strictness across all 4 live suites (failing on missing tools/assets/stub adapter rather than passing vacuously).
- **Phase `69.3` — Patch matrix, MCP coverage & adversarial hardening:** added `crates/ir-cli/tests/mcp/patch.rs` (`patch_apply_inline`, `patch_list` + `MAX_REVISIONS` 16 limit/recovery, `patch_drop`, `patch_inspect`, `revision_id` diagnostics, full normalized CLI↔MCP `eval`/`decompile`/`affected_symbols` parity, `proof_compare` `check_callee_saved`); added `crates/ir-cli/tests/patch_matrix.rs` (4-format synthetic ELF/PE/GBA/N64 incl. N64 stale-index `Unavailable` + O32 refusal + real `c_sys_easy.elf`, `sqlite3.dll`, `GeometryDash.exe` `open_cfg` exit `2`, matched `pokeemerald`, and `SM64` bounded `eval`); expanded `crates/ir-cli/tests/adversarial_surface.rs` with scrubbed-path stderr checks and pre-validated single-byte UTF-8 corruptions for `PatchSet` and isolated `Overlay v2` files; and added XML/RSP parser stress unit tests (`xi:include` cycles, leading `'*'`, fragmented reads, NAK retry limit, `O` console packet cap, malformed `T`/`W`/`X`).
- **Phase `69.4` — Showcase Demo 07, doc drift & clean-room rehearsal:** added MIT-licensed `examples/07_patch_revision_loop/` and `REQUIRE_ALL=1` / `--require-all` zero-skip enforcement in `examples/run_all.sh` with nested `try/finally` QEMU/MCP cleanup and byte-identical ELF assertion; fixed doc drift in `examples/05_gdb_remote_loop/README.md`, `examples/06_mcp_agent_loop/README.md`, `docs/wiki/crates.html`, and `README.md` (removed stale R26 tail); and verified a fresh offline two-checkout clean-room release build on exact frozen `977d812a` + pinned `sat_solver` `654294b` (`3m47s`, zero game files, `REQUIRE_ALL=1 ./examples/run_all.sh` **7/7**, `0` skipped; note 4 pre-existing `cfg(not(has_mgba))` warnings in `ir-mgba-adapter/src/ffi.rs` when `MGBA_BUILD_DIR` is unset).
- **Reviews & blind QA (all approved):** Checkpoint A `Helium High` (6 fixes) → `Sol Max` (`r69-sol-a` Turns 1–3: 0 P0 / 0 P1 / 3 P2 fixed); Checkpoint B `Helium High` (1 P1 vacuous `overlay show` + 2 P2s fixed) → `Sol Max` (`r69-sol-a` Turns 4–7 → **`Approved`**) → fresh blind Tier 3 **Astra High** (`r69-astra-b` Turns 1–2: 1 P1 silent live skips + 4 P2 coverage gaps fixed → **`approve`**, 0 P0/P1/P2). Blind `Gemini Helium (High)` RE QA against `9f63dbf5` release binaries across all 4 formats + 13 adversarial probes: **`0 BLOCKERs, 0 regressions`**, all 6 tested binaries byte-identical. Noted non-blocking items for R70: consolidate duplicated QEMU/MCP test helpers and bound blocking MCP reads/waits (`Astra`), optional `--mem-abs` symbol resolution, `effective_sha1` vs. exported file SHA-1 help note, symlink `ELOOP` wording, `barrier[6]` in `check` output, `0600` export mode note, and `StepLimit` exit code (QA's empty `.stage.*` dirs under `/tmp/r69-qa/` reflect the intentional R68 `parent_trusted` guard skipping pathname `rmdir` in non-sticky `0o777` dirs created under sandbox `umask 0000`).
- **Certification on exact frozen `977d812a` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py` (25 crates, `unsafe_code = "forbid"` in all 22 ordinary crates, 9/9 `cargo tree --locked --offline --all-features -e normal,build` isolation checks); `0` lines changed in `versions.toml` and `Cargo.lock` (**`184`** external tuples); `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; `clippy --workspace --all-targets -- -D warnings` with `MGBA_BUILD_DIR` (`0` workspace warnings; 4 pre-existing `sat_solver` manifest lint warnings); unfiltered workspace tests **`3,679` passed, `0` failed, `35` ignored** (`234` suites, **both** default without `POKEEMERALD_DIR` **and** live with `CUSTOM_IR_REQUIRE_LIVE=1` + all 4 real-binary env vars; incl. doctests **`72/72`**, `31` suites); Python `tools` **72/72**, `contracts/runtime` **11/11**, `tools/trace` **17/17**; `REQUIRE_ALL=1 ./examples/run_all.sh` (**7/7**, `0` skipped, `MCP tools=56`); release extended suites (all `CUSTOM_IR_REQUIRE_LIVE=1`): `mcp` (**122/122**, `0.56s`), `ir-fuzz --test oracles` (**44/44**, `2` ignored — `z3` not in `PATH`, `0.32s`), `ir-gdb-adapter` (**18/18** across 5 suites incl. 3 live QEMU), `ir-linux-adapter --test attestation` (**1/1**, `0.01s`), `ir-mgba-adapter --test mgba_conformance` (**5/5**, live `libmgba.so.0.11`, `0.06s`), `ir-cli --test o32_fixture` (**3/3**, `0.19s`), `ir-cli --test qemu_patch_live` (**1/1**, `0.36s`), `ir-cli --test emerald_runtime` (**3/3**, `1.07s`), `ir-cli --test patch_matrix` (**2/2**, `1.15s`), `ir-lean -- --ignored` (**17/17**, 7 suites), release `emerald_receipt -- --ignored` (**3/3**, `16.34s`), release `x86_benchmarks -- --ignored` (**3/3**, `0.33s`); exact-SHA clean-room rehearsal (`3m47s`, `7/7` demos); quiet-host **`tools/cert_round.py --jobs 12`** (`15m32s`, B.1 wall `351.982 s`, vs. R68 `a8b7a050`): **`21/21` `j1/j4 == j12` bit-identical V34 archives**, **explicit `21/21` byte-for-byte R68↔R69 V34 SHA-256 parity (`0` diffs, `0` soundness deltas)**, **`21/21` `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit v2` clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round69-977d812a-evidence.tar.gz` (`204,792` B, SHA-256 `744e9a52b4e764ae2bec4da5be36fe2a71db93edf7bd23cb429f102cbbb2b9de`; `43/43` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §71](PROFILE.md#71--round-69) for full tables.

## Round 68 freeze and live certification

Frozen Rust commit on `master`: `a8b7a050` (`a8b7a050d307736d4136e2a929a7dd948bf7a54e`,
`44` files changed, `+7,047 / -265` vs. `e7c51ecb`: Checkpoint A `3872fd23`, Checkpoint B
`3b7a1c81`, blind-QA polish `a8b7a050`), implementing **"First-Class Binary Patching
(`ImageRevision`) & Sub-Second Local Re-Analysis"** (adds **`[patch_set] version = 1`** in
`versions.toml`; Schema **V34**, QIDX **v15**, Receipt **v5**, IRPB **v7**, Overlay **v2**,
and all other 10 formats 100% frozen; **`0` lines changed in `Cargo.lock`**).

Release binaries built from `a8b7a050`:
- `custom-ir`: `69eefb6daa667cf7ea004191834680cde2e6c38b28959b440de7e69f166b2016`
- `ir-linux-adapter`: `b996f11671c467ac0b0874fbe067dce6793e144d4353a390d3d93a51d0b665d2`
- `ir-mgba-adapter`: `23d5e499d80e4e180f74ca3dc37bdd9fd136ef76e1019eb61c3cec4996d03755`
- `ir-gdb-adapter`: `e6e062367d28a3994109633fc760ef87d22848b4864476dd879fa7da66fda014`
- Baseline R67 (`5a9fca8c`): `715530e98414d16ae617723502075b8c6d888bff9932f23fad1954ac3ad5fe67`
- Emerald **QIDX v15**: `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R67)

Key Round 68 deliverables:
- **Phases `68.1`–`68.2` (`3872fd23` — `ir-image` & `ir-workbench`):** canonical sorted, non-overlapping fixed-length `PatchEdit`/`PatchSet` with deterministic `RevisionId` and domain-separated `effective_sha1`; `AdmittedImage::with_patch_set` validating mapped spans, concrete `original` bytes, synthetic-import refusal, and structural loader/MMIO rejection across ELF (incl. mapped section headers, non-allocated `SHT_SYMTAB`/`SHT_STRTAB`/`SHT_SYMTAB_SHNDX`, and bounded/unbounded `DT_SYMTAB` fallback), PE (headers/IAT/load-config/pdata/reloc), GBA (`0x0800_0000..0x0800_0100`), and N64 boot headers/aliases while preserving `StaticDispatchView` vs. `NumericView` separation and matched GBA `(ROM, ELF)` authentication ordering. Versioned `<workspace>/patches/<name>.json` store (`[patch_set] version = 1`) with symlink-safe `pin_dir_chain`, private `0o700` random-named staging dirs, `proc_uid`/`proc_gid` trusted-parent cleanup guards, exclusive `hard_link` publish (`write_new_file_safe`), shared `.patches.lock` pinned `PatchFileLock`, non-patch replacement refusal, and read-only `Overlay v2` anchor re-binding with dirty-site markers (`overlay.json` untouched on disk).
- **Phases `68.3`–`68.5` (`3b7a1c81` — CLI, MCP, GDB bridge & 10-scenario suite):** `custom-ir patch init|add|remove|list|show|verify|export`; `--patch PATH` on `inspect`/`elf`/`pe`/`n64`/`eval`/`check`/`compare` (incl. `compare --base-vs-patch`, explicit `Unavailable` stale-index disclosure, `emit::export_exclusive` on patched exports, `emit::same_file` input/ROM/ELF overwrite protection, explicit ARM/Thumb mode preservation, non-image refusal, and patched reach-seed refusal). Five startup-capability-gated MCP tools (`patch_create`, `patch_apply_inline`, `patch_list`, `patch_inspect`, `patch_drop`; `59 → 64` total tools), optional `revision_id` across inspection/eval/check/compare/runtime tools with base-index `metadata` suppressed on patched, failed-transition, parse-error, and close paths. Stage A↔B GDB integration: `--patch-static-base` / `PatchBases` in `ir-gdb-adapter`, PIE & PE `--base` placement preservation, `apply_revision` union preflight and bounded read/write batching (`256` per batch) with `Diverged` downgrade on preflight mismatch, partial-failure journaling, monotonic `CodeGeneration` uniqueness across data-only + exec writes, no-op active-ID reporting, merged `interrupt` attestation, and `evidence_image` coordination (with explicit refusal for initially patched PIE/rebased PE observation extraction where `effective_digest_for_revision` binds `static_base`). Added `crates/ir-cli/tests/patch_round68.rs` (`6/6` covering all 10 handoff scenarios).
- **Reviews (all approved):** Checkpoint A Helium High (10 fixes) → Sol Max (`5` turns); Checkpoint B Helium High (9 fixes) → Sol Max (`r68-sol-a` Turns 6–11: P1/P2 fixes incl. exclusive staging, `PatchBases`, union preflight, batching, `PatchFileLock`, N64 contract guards, `emit::export_exclusive`, trusted-parent `rmdir`) → fresh blind Tier 3 **Astra High** (`r68-astra-b` Turns 1–3: 3 P1 + 4 P2 → 1 P1 + 3 P2 → **`Approved`**).
- **Blind RE QA (`Gemini Helium (High)`, pure `custom-ir` across ELF, real `sqlite3.dll`, matched `pokeemerald`, `Overlay v2`, and MCP + live Python GDB stub) & fixes (`a8b7a050`):** `0` `BLOCKER`s, all original binaries and `overlay.json` byte-identical. Debug-build patched latencies: ELF `inspect --format pseudo` `~0.00s` / `dossier` `0.07s`, `sqlite3.dll` `pseudo` `0.03s` / `compare` `0.42s`, `pokeemerald` `pseudo` `0.34s` / `compare` `0.51s`, MCP `decompile_pseudo` `5.7ms` / `eval_function` `1.3ms` / `apply_revision` `164.8ms`. Refined `parent_trusted` to clean up staging dirs on Ubuntu `0775` UPG directories (`uid == proc_uid && gid == proc_gid && other_w == 0`) while keeping non-sticky `0777` dirs guarded; clarified `patch_create`/`patch_apply_inline` (`name` persists & requires writable flags; regex `pattern`), `proof_compare`, `patch list`, `--writable-patches`, and `compare --base-vs-patch` callee-saved note; emitted `# image_revision:` alongside `# index_joins:`. Left noted for Round 69: `compare --base-vs-patch` optional `--check-callee-saved`, synthesized `[overlay:agent]` badge on commentless dirty functions, serde unknown-field listing of `revision_id`, `runtime_session_close` metadata policy on `diverged` sessions, and pre-existing `POKEEMERALD_DIR`-gated `check_queries::real_bios_div_lifts_swi_as_arch_barrier` (`bx lr` after `barrier[6]` lifts to `indirect_jump`, verified identical exit `2` on R67 `5a9fca8c`).
- **Certification on exact frozen `a8b7a050` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py` (25 crates, `unsafe_code = "forbid"` in all 22 ordinary crates, 9/9 `cargo tree --locked --offline --all-features -e normal,build` isolation checks); `Cargo.lock` `0` lines changed (**`184`** external tuples); `versions.toml` diff ONLY `[patch_set] version = 1`; `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; `clippy --workspace --all-targets -- -D warnings` (`0` workspace warnings; 4 pre-existing `sat_solver` manifest lint warnings); unfiltered workspace tests (`231` suites: **`3,662` passed + `1` pre-existing `POKEEMERALD_DIR`-gated failure identical on R67**, `35` ignored; `check_queries` without `POKEEMERALD_DIR` **`27/27`**, i.e., **`3,663` passed / `0` failed** non-Emerald) and `--doc` (**`72` passed, `0` failed**, `31` suites); Python `tools` **72/72**, `contracts/runtime` **11/11**, `tools/trace` **17/17**; `./examples/run_all.sh` (**6/6**, `MCP tools=56`); release `mcp` (**121/121**); release `ir-fuzz --test oracles` (**44/44**, `2` ignored); release `ir-gdb-adapter` (**13/13**, 5 unit + 6 `mock_stub` + 2 live QEMU); release `ir-linux-adapter --test attestation` (**1/1**); release `ir-mgba-adapter --test mgba_conformance` (**4/4**, live `libmgba.so.0.11`); release `ir-cli --test o32_fixture` (**3/3**); `ir-lean -- --ignored` (**17/17**); release `emerald_receipt -- --ignored` (**3/3**, `16.50s`); release `x86_benchmarks -- --ignored` (**3/3**, `0.34s`); quiet-host **`tools/cert_round.py --jobs 12`** (`15m28s`, B.1 wall `352.138 s`, vs. R67 `5a9fca8c`): **`21/21` `j1/j4 == j12` bit-identical V34 archives**, **`21/21` exact byte-for-byte R67↔R68 V34 parity (`0` diffs, `0` soundness deltas)**, **`21/21` `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit v2` clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round68-a8b7a050-evidence.tar.gz` (`113,724` B, SHA-256 `7bb5fae074874114502934d8b7eb45ac663946ec2a0bcd534832e2f39ea79d47`; `27/27` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §70](PROFILE.md#70--round-68) for full tables.

## Round 67 freeze and live certification

Frozen Rust commit on `master`: `5a9fca8c` (`5a9fca8ca557f8044ac9a85118a7f42a6cb460ab`,
`50` files changed, `+4,941 / -489` vs. `0270afa8`: Checkpoint A `956c9dfd`, Checkpoint B
`0db84ff5`, blind-QA fixes `5a9fca8c`), implementing **"Runtime Evidence Honesty, Mutation
Isolation & Real-World GDB Co-op"** (**IRPB v6 → v7**; **Schema V34**, **QIDX v15**, and
all other 10 formats in `versions.toml` 100% frozen; **`0` lines changed in `Cargo.lock`**).

Release binaries built from `5a9fca8c`:
- `custom-ir`: `aa44993bc6b6ca80fc89a1010c4333244567cebd48c6875ce2c33fa064f3ebc8`
- `ir-linux-adapter`: `b996f11671c467ac0b0874fbe067dce6793e144d4353a390d3d93a51d0b665d2`
- `ir-mgba-adapter`: `23d5e499d80e4e180f74ca3dc37bdd9fd136ef76e1019eb61c3cec4996d03755`
- `ir-gdb-adapter`: `8f2cf9ee5e001f0272aa9883cc859891fb7f3a295f53283d5e54c47745460c19`
- Baseline R66 (`2104cd90`): `4bceff59268c23f3886b80d93dad7b99f3c239cd9f982c45668e5d94413e204d`
- Emerald **QIDX v15**: `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64/R65/R66)

Key Round 67 deliverables:
- **Phases `67.1`–`67.2` (IRPB v7 & evidence honesty):** 5-tier monotonic `EvidenceLevel` (`Diverged < Unverified < Sampled < VerifiedAtStop < VerifiedInterval`), `CodeGeneration`, `AttestationReport` (`verified_at_stop` / `verified_interval`), `ThreadInfo`, `Capability::{AsyncInterrupt, Threads}`, `StopReason::Interrupted`, and IRPB v7 messages `0x0b..0x0e`. `EventJournal`, `trace_export`, and `propose_attributed` reject `Unverified`/`Sampled`/`Diverged`, `CodeGeneration > 0`, and `BranchCause::Mutation` ancestry; `IrEvalMachine` tracks coalesced `modified_spans` across checkpoints and rejects loading/entering or redirecting onto lifted units overlapping modified spans; `TransportMachine` refreshes (or fails closed) after both successful and failed `run()`/`interrupt()` dispatches and `install()`. `LinuxPtraceMachine` adds `PTRACE_O_TRACEEXIT` + boundary reverification and honestly advertises `VerifiedAtStop` (not `VerifiedInterval`). `ir-mgba-adapter` keeps `VerifiedInterval`. `ir-gdb-adapter` enforces `RspClient::desynced` + `abort_close()`, distinguishes `Sampled` vs `VerifiedAtStop`, clips PE `DIR64` relocations inside partially backed slots, skips GBA GPIO holes (`0x080000c0..0x08000100`), reports `unverified`/`bound_base_image` in ordinary CLI probe JSON/text, and surfaces adapter `stderr` mismatch tails on startup failure without leaking forwarders in MCP.
- **Phases `67.3`–`67.4` (GDB co-op, watchpoints, threads & MCP):** hardware watchpoints (`Z2`/`Z3`/`Z4`, multi-match dispatch prioritizing `target_probe` then `ProbeMode::Break`, strict `awatch` matching), `Z0 → Z1` breakpoint fallback, breakpoint-safe `apply()` with partial-progress reporting and unconditional abort on committed partial register writes, async `\x03` interrupt (with `GDB_INTERRUPT_CUSHION_MS = 3_000`), bounded `qfThreadInfo`/`qsThreadInfo` + strict RSP thread-ID validation (returning `[]` when unknown, `current: false` when unmatched, requiring positive thread identity for `ReturnGoal` and synthetic return traps), `--pe`/`--n64` GDB startup in MCP (`--allow-live-runtime`, `image_bytes.rs` retaining N64 source path), `allow_unverified: bool`, and MCP `ControlAction::{WriteMemory, WriteRegs, ListThreads, SelectThread, Interrupt}` plus `r|w|rw` `InstallWatch` and guaranteed-small `runtime_session_start` truncation (trimming `objects` or rolling back session creation).
- **Reviews (all approved):** Checkpoint A Helium High (13 fixes) → Sol Max (`r67-sol-a` Turns 1–6, fixed → `956c9dfd`); Checkpoint B Helium High (7 fixes) → Sol Max (`r67-sol-a` Turns 7–10, 28 findings fixed) → fresh blind Tier 3 **Astra High** (`r67-astra` Turns 1–3: 4 P1 + 6 P2 → 1 P1 + 2 P2 → **`approve`**; Stage B `ImageRevision` checkpoint identity note deferred cleanly to Round 68).
- **Blind RE QA (`Gemini Helium (High)`, live Linux + QEMU x86-64 + mock RSP + static spot-checks) & fixes (`5a9fca8c`):** `0` `BLOCKER`s. Fixed **HIGH #1** (x86-64 `rflags > 0xffff_ffff` and oversized register-slot writes now fail closed in `ir-gdb-adapter/src/regs.rs`), **MEDIUM #4** (`continue_to_pc` reuses an existing probe at the same `Coord` via `RunUntil::Trigger`), and **LOW #5** (`--help` updates for `--watch`, `--allow-unverified`, `--gdb`, `--pe`, `--n64`, and GDB `W`/`X` exit downgrade). Documented honest intentional contracts: **HIGH #2** (GDB run-to-exit `W`/`X` downgrades to `unverified`/`bound_base_image` because RSP cannot re-read memory after termination; use `--max-events` / live break probe for Trace v2, verified in Demo 05), **MEDIUM #3** (`StopReason::StepLimit` with active probes conservatively classifies as `event_limit` on Linux/GDB under IRPB v7), and debug `ir-mgba-adapter` lacking rpath (release binary links `libmgba.so.0.11` cleanly).
- **Certification on exact frozen `5a9fca8c` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py` (25 crates, `unsafe_code = "forbid"` in all 22 ordinary crates, `ir-gdb-adapter` direct dep only `ir-protocol`); all **9** `cargo tree --locked --offline --all-features -e normal,build` checks; `Cargo.lock` `0` lines changed (**`184`** external tuples); `versions.toml` diff ONLY `[irpb] version = 6 → 7`; `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; `clippy --workspace --all-targets -- -D warnings` (`0` workspace warnings; 4 pre-existing `sat_solver` manifest lint warnings); unfiltered workspace tests (**`3,653` passed, `0` failed, `35` ignored**, `230` suites) and `--doc` (**`72` passed, `0` failed**, `31` suites); Python `tools` **72/72**, `contracts/runtime` **11/11**, `tools/trace` **17/17**; `./examples/run_all.sh` (**6/6**; Demo 05 updated to assert `exit=unverified` and live-stop `trace_v2=verified_at_stop`); release `mcp` (**121/121**); release `ir-fuzz --test oracles` (**44/44**, `2` ignored); release `ir-gdb-adapter` (**13/13**, 5 unit + 6 `mock_stub` + 2 live QEMU); release `ir-linux-adapter --test attestation` (**1/1**); release `ir-mgba-adapter --test mgba_conformance` (**4/4**, live `libmgba.so.0.11`); release `ir-cli --test o32_fixture` (**3/3**); `ir-lean -- --ignored` (**17/17**); release `emerald_receipt -- --ignored` (**3/3**, `16.55s`); release `x86_benchmarks -- --ignored` (**3/3**, `0.34s`); quiet-host **`tools/cert_round.py --jobs 12`** (`15m29s`, B.1 wall `352.387 s`, vs. R66 `2104cd90`): **`21/21` `j1/j4 == j12` bit-identical V34 archives**, **`21/21` exact byte-for-byte R66↔R67 V34 parity (`0` diffs, `0` soundness deltas)**, **`21/21` `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit v2` clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round67-5a9fca8c-evidence.tar.gz` (`115,417` B, SHA-256 `2060aa662d0f26bef3c43544ce2cdbf948b77bdc0ffe586a9164673bbcf3c876`; `29/29` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §69](PROFILE.md#69--round-67) for full tables.

## Round 66 freeze and live certification

Frozen Rust commit on `master`: `2104cd90` (`2104cd90f19d27b66a9bc1240107079a3f564394`,
`44` files changed, `+5,071 / -580` vs. `00fe4b0d`: Checkpoint A `edb47d14`, `66.3` `8c26bc21`,
`66.4` `e6379f2a`, `66.5` `b4825b5c`, `66.6` `540c1264`, `66.7` `7fdf895d`, Checkpoint B tests
`d5975878`, Helium fixes `bddaeedb`, Sol Max fixes `37496cc7`, blind-QA + Ninja mGBA `build.rs`
fixes `d7de1e75`, `admitted_windows` inclusive-end fix `2104cd90`), implementing **"Static RE
Presentation, Pseudocode Token Compression & Bounded Report Resilience"** (**Schema V34**,
**QIDX v15**, and all other 10 formats in `versions.toml` 100% frozen — **`0` lines changed in
`versions.toml` and `Cargo.lock`**).

Release binaries built from `2104cd90`:
- `custom-ir`: `fcca3f321c860a0502730386754f6f679bf98b4db00e3a011827345be068b278`
- `ir-linux-adapter`: `84dd4d678116690f886745b57846b2a927f3a5ff44b0098707c49bb519550c7c`
- `ir-mgba-adapter`: `286eb9a35895730a2c113bc8f536f8bfbe421465208c5a5c3270e58eb2122825`
- `ir-gdb-adapter`: `d7b49ee8a261a9793a5f150757859403e45af4d7d3aac5117819e013e9ada461`
- Baseline R65 (`e087a87f`): `733022fa5e93d7c08f847bd45d2d10fdcc77f6b2dedcccf7950e6dc0b1dfd65f`
- Emerald **QIDX v15**: `99,365,225` B, repeated-build SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64/R65; `0`-byte diff Archive == QIDX == MCP across `--stats` `4,147` B, `--function Random` compact `1,344` B, `--function Random --verbose` `1,306` B, `--function Random --format json` `6,702` B, `--open-breakdown` `2,828` B, and `--field-search +0x4 --limit 5` `1,482` B)

Key Round 66 deliverables & acceptance gates (`tools/pseudo_scorecard.py`, vs. R65 `e087a87f`):
- **Phases `66.1`–`66.3` (presentation, interning & exact FP/insert expressions):** hoisted uniform FP policy tuples (`FP0`, `fp_policy_brackets: 0` across all lanes), aggregated proved alignment guards, contextual SSA/register width elision, function-relative `@+0x...` PCs, shared hex presentation helpers, opt-in target-endian `read-bytes --words u64|u32` (CLI + MCP), exact call-set/annotation interning (`post = demanded post-call register values`, `in`, `[O,A,S,U,Us]`), compact default `--function` through the shared query path (with `--verbose` parity and `[P0]` exact byte-break-even premise hoisting), model-recognized `sse_status`/`sse_complete` (`sticky_concat6: 0` across all lanes), `insert_low8`/`insert_low32`, and `MXCSR sticky writes: X elided, Y retained` counts.
- **Phases `66.4`–`66.7` (windows, resilience, proofs & lookup):** flat CFG pseudo windows (`--around-pc`, `--blocks`, `--radius-blocks`, `--limit-blocks`, incl. N64 CLI & MCP parity) and slice-to-pseudo projection (`--slice-to`/`--slice-from --format pseudo`, preserving may-dependence disclaimer, link-bit & SMT branch proofs, and raw L1 fallbacks); typed `region_type_budget` report fallback (`analyze_for_report`, retaining lifted IR and effects with explicit partial-type notice, scoped to `fallbacks && omit_local_fields && guard.is_none()`); `--use-index-assumptions` & explicit `MXCSR policy:` clarity; masked SSA-join FP demand worklist + `control_origin` rounding canonicalization + visible `push_return`/`commit` retained-state summaries (`SummaryKind::RetainedState`); batched 4-tier ranked reverse slot/pointer → RTTI lookup (`--indirect-tables` and `search-image --pointer --index`, validating decoded code pointers against admitted executable extents); and opt-in bounded `--field-search --include-local-displacements --function TARGET`.
- **Quantitative acceptance gates (all beaten):**
  - `PlayLayer` (`0x140512390`) indexed checked `pseudo`: `138,580 B → 103,237 B` (`-25.5%`, gate `≤ 109 KB`); lexical tokens `32,440 → 22,258` (`-31.4%`, gate `≤ 26,000`); `FPPol 0`, `Cct6 0`, `RepLHS 2`, `RetPush 1`.
  - `--function 0x140470d30` compact default text: `27,814 B → 12,299 B` (`-55.8%`, gate `≤ 14 KB`); `QIDX == MCP` exact for compact, `--verbose`, and R65-identical JSON (`169,570` B).
  - Standard 9-target: `4,480 → 3,992` tokens (`-10.9%`), `37,250 → 33,790 B`, `FPPol 3→0`, `Cct6 1→0`, **`9/9` Strict OK**; FP targets: `1,927 → 1,289` tokens (`-33.1%`), `10,426 → 8,366 B`, `FPPol 23→0`, **`2/2` Strict OK**; GD stress lane: `4/4` **Strict OK** (`0x140512390` standalone `109,990→79,801 B`, indexed assumed-default `129,046→95,488 B`).
  - Standalone `pe GeometryDash.exe --entry 0x140512390 --root-only --format pseudo --assume-default-mxcsr`: succeeds (`105,193 B`) with explicit partial-type notice (`188` functions in partial regions).
  - Focused `PlayLayer` window (`--around-pc 0x140512659 --radius-blocks 2`): `7,672 B` (`11/469` blocks); pseudo-slice (`--slice-to site:bb10:0 --limit-blocks 24`): `7,498 B` (`6/469` blocks, `6/6` retained slice blocks shown).
  - `0x1407d5e30` reverse lookup: Tier 3 with `--pe` (`PlayLayer [RTTI] +0x478, slot 143; exact immutable image word; table extent not retained/proved`), Tier 4 unproved without `--pe`; `--field-search +0x3348 --include-local-displacements --function 0x140512390` surfaces `0x140512659/ctx0 (%509->+0x3348, 8b write)`.
- **Blind RE QA (`Gemini Helium (High)`, pure `custom-ir` across all 4 targets) & pre-freeze fixes (`d7de1e75`, `2104cd90`):** `0` `BLOCKER`s, `0` crashes/panics, `0` soundness misrepresentations. Fixed **`H1`** (`n64` / `inspect --n64` CLI windowing flags sharing `inspect/options.rs` parsers), **`M1`** (`call=none` vs `call=<omitted>` + singular `1 reg` in compact `--function`), **`M3`** (non-strict `sub_<pc>` naming for MIPS `"vr4300"` placeholders so `--pseudo-strict` stays bit-identical), **`M4`** (exclude admitted code windows from `/* readonly: ... */` previews — caught and fixed `admitted_windows` inclusive-end bound in `2104cd90` so `.rdata` strings and all 4 GD `--pseudo-strict` hashes stay exact), and added Ninja `build.ninja` flag parsing in `crates/ir-mgba-adapter/build.rs` (restoring live `has_mgba` builds and `0`-warning workspace clippy on Ninja-built mGBA). Deferred honestly for a future schema round: **`M2`** (raw Rust `Debug` structs, bare integer diagnostic `publication_diagnostics[16]`, positional `flow_losses` array, and decimal offsets in frozen V34/JSON output).
- **Reviews (all approved):** Checkpoint A Helium High → Sol Max (`approve`); `66.3` & `66.6` Astra High (`approve`); Checkpoint B Helium High Pass 1+2 (`approve`) → Sol Max (`r66-sol-a` Turns 6–9, fixed 2 P1 + 11 P2 + 2 P3 + 7 follow-up P2s + 3 P3s → **`approve`**).
- **Certification on exact frozen `2104cd90` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py` (incl. 9 `cargo tree --all-features` checks); `0` lines changed in `versions.toml` and `Cargo.lock` (**`184`** external tuples); `0` `/home/dennis` matches in `crates/ tools/ examples/ docs/ README.md`; `clippy --workspace --all-targets -- -D warnings` (**`0` workspace warnings**; 4 pre-existing `sat_solver` manifest lint warnings); unfiltered workspace + doctests on `d7de1e75` (`3,718` passed, `0` failed, `35` ignored, `261` suites) plus `ir-report --test pseudo` (`212/212`) and `ir-report` clippy on `2104cd90` (only `render.rs` 2-line fix between `d7de1e75` and `2104cd90`); Python `tools` **72/72** (`test_pseudo_scorecard` **9/9**), `contracts/runtime` **11/11**, `tools/trace` **17/17**; `./examples/run_all.sh` (**6/6**); release `mcp` (**120/120**); release `ir-fuzz --test oracles` (**44/44**, 2 Z3-gated ignored); `ir-gdb-adapter` (**9/9** incl. live QEMU); `ir-linux-adapter attestation` (**1/1**); `ir-mgba-adapter mgba_conformance` (**4/4**, live Ninja `libmgba.so.0.11`); `o32_fixture` (**3/3**); `ir-lean -- --ignored` (**17/17**); `emerald_receipt -- --ignored` (**3/3**, `99.68s`); `x86_benchmarks -- --ignored` (**3/3**, `2.79s`); quiet-host **`tools/cert_round.py --jobs 12`** (`15m31s`, B.1 wall `352.554 s`, vs. R65 `e087a87f`): **`21/21` `j1/j4 == j12` bit-identical V34 archives**, **`21/21` exact byte-for-byte R65↔R66 V34 parity (`0` diffs, `0` soundness deltas)**, **`21/21` `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round66-2104cd90-evidence.tar.gz` (`63,445` B, SHA-256 `6ba4a8c4145a40d1ed32b185792318a1f65424f0d84ed9af5835c27df7a8fff6`; `9/9` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §68](PROFILE.md#68--round-66) for full tables.

## Round 65 freeze and live certification

Frozen Rust commit on `master`: `e087a87f` (`e087a87f2376df1c44439e7e1fe217d1dcd0c816`,
`80` files changed, `+7,333 / -529` vs. `52c207a8`: Track A `e8bafbce`, Track B1 `554be84e`,
Track B2 `90bba8de`, blind-QA polish `e087a87f`), implementing **"Agent-Ready Navigation &
Internal Analysis Hygiene"** (**Schema V34**, **QIDX v15**, and all other 10 formats in
`versions.toml` 100% frozen — **`0` lines changed in `versions.toml` and `Cargo.lock`**).

Release binaries built from `e087a87f`:
- `custom-ir`: `8bd71b1e0a9ba0ae2647bd53aca2d68dfa8c93506627844ef86c2e47f291bdaf`
- `ir-linux-adapter`: `84dd4d678116690f886745b57846b2a927f3a5ff44b0098707c49bb519550c7c`
- `ir-mgba-adapter`: `286eb9a35895730a2c113bc8f536f8bfbe421465208c5a5c3270e58eb2122825`
- `ir-gdb-adapter`: `d7b49ee8a261a9793a5f150757859403e45af4d7d3aac5117819e013e9ada461`
- Baseline R64 (`b7501fca`): `7e0aa39d6747145c0ba3d006e3ddea4486de589c0f50d44bea9b1b32b47f5f81`
- Emerald **QIDX v15**: `99,365,225` B, repeated-build SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64; 0-byte diff Archive == QIDX == MCP on `--stats`, `--function Random`, `--open-breakdown`, and `--field-search +0x4 --limit 5`)

Key Round 65 deliverables:
- **Track A (`e8bafbce`) — `ir-analysis` hygiene & `arch-x86` decoupling:** preserved verified CFG/dominators (`VerifiedBodyRef<'a>`/`VerifiedCfg`), replaced stringly-typed refusal reasons with typed enums (`frame::ReturnRejection`, `value::ValueError`), consolidated shared `memory::mask` & `append_relations` helpers, and decoupled `arch-x86` from `ir-analysis` production dependencies (enforced in `tools/check_workspace_policy.py` and verified across 9 `cargo tree --all-features` roots).
- **Track B1 (`554be84e`) — Navigation & UX over existing V34 facts:** `--indirect-sites` (`--slot`, `--vptr`, `--limit`, `--result-offset`, wide-address JSON), `--table-entries` & `--xrefs` `function_slot_nav` (exact-base labels escaped via `display::text_token`, separate `writer_conditions`/`site_conditions`), whole-index `--field-search` (separate Lane A `param_fields` vs. Lane B `shapes`, never synthesizing sites), checked `--xrefs` `StrideGeometry` + `--exact-only`, compact pseudocode diagnostics, unified architectural register selectors (`:rcx`, `:rdi`, `:a0`, `:r0`), and typed `--index` contract-mismatch diagnostics (`binding.rs`).
- **Track B2 (`90bba8de`) — Unified byte decoder, span scanner, previews & search:** pure byte decoder in `crates/ir-eval/src/bytes.rs` (re-exported via `ir-passes`), `AdmittedImage::mapped_spans(SpanScope)` & `concrete_prefix` excluding synthetic eager IAT slots and unverified ranges (`ConcreteReadonly ⊆ InitialMapped`), `search-image` CLI / MCP `search_image` (27 CLI commands, 59 MCP tools) and `query --literals` (including outer-CLI-bound `--batch --batch-format jsonl`) with single-pass `LiteralJoinIndex` and read-only `XrefEnricher`, `overlay search` (all 7 provenance variants, Unicode case-folding, bidi escaping), grouped `eval --eval-call-sites` (`grouped_results`), and `Archive::Independent` isolation (MCP never accepts disk paths or mixes startup image bytes into independent archives).
- **Phase `65.4` blind RE QA (`Gemini Helium (High)`, pure `custom-ir` across all 4 targets) & polish (`e087a87f`):** `0` crashes, `0` authority leaks, exact CLI-vs-MCP JSON parity. Surfaced `PlayLayer` (`0x1407d59b8`) having `0` `slot_inventory` words in both standalone and linked `GeometryDash.exe` (only 6 corroborated single-word `FieldWriter` witnesses across `+0x1c8`, `+0x408`, `+0x430`, `+0x480`), now surfaced honestly in a separate, independently paged `unretained_placements` lane in `--table-entries` (`total_entries` stays `0`); fixed `write_table_coord` to always print bare/linked coordinates plus escaped exact-base labels (never falling back to covering symbols or substring matching); improved `--batch`/`--literals` error/help wording, `--exact-only` wording, `eval --write-overlay` no-op warning, and non-printable/invalid text-hit flagging. Deferred honestly for R66: `PlayLayer` `slot_inventory` retention in `GeometryDash`, `--root-only` hint on `TypeConstraintNode`, and `eval` text tuple formatting.
- **Reviews (all approved):** Track A verified clean by Sol Max (`r65-sol-a`); Track B1 Helium High (6 fixes) → Sol Max (`approve`); Track B2 Helium High (11 fixes → `approve`) → Astra High (`r65-astra-b`, 3 turns → `approve`) → Sol Max (`r65-sol-a`, 4 turns → `approve`); QA polish Sol Max (`r65-sol-a`, Turns 9–10 caught covering-symbol substring match, unretained pagination, clone-before-limit, and `--exact-only` wording → Turn 11 `approve`).
- **Certification on exact frozen `e087a87f` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py`; `0` lines changed in `versions.toml` and `Cargo.lock` (**`184`** external tuples); all **9** `cargo tree --locked --offline --all-features -e normal,build` isolation checks (incl. `ir-image` and `ir-analysis` free of `arch-x86`); `clippy --workspace --all-targets -- -D warnings` (0 workspace warnings; 4 pre-existing `sat_solver` manifest lint warnings); unfiltered workspace tests (**`3,636` passed, `0` failed, `35` ignored**, `230` suites) and doctests (**`72` passed, `0` failed**, `31` suites); Python `tools` **70/70**, `contracts/runtime` **11/11**, `tools/trace` **17/17** (`node` not installed, so `test_win64_frida.js` skipped); `./examples/run_all.sh` (**6/6**); release `mcp` (**120/120**); release `ir-fuzz --test oracles` (**44/44**, 2 Z3-gated ignored because `z3` is not in `PATH`; `uv` is installed at `/usr/bin/uv`); `ir-gdb-adapter` (**9/9** incl. live QEMU); `ir-linux-adapter attestation` (**1/1**); `ir-mgba-adapter mgba_conformance` (**4/4**); `o32_fixture` (**3/3**); `ir-lean -- --ignored` (**17/17**); `emerald_receipt -- --ignored` (**3/3**); `x86_benchmarks -- --ignored` (**3/3**); quiet-host **`tools/cert_round.py --jobs 12`** (`15m56s`, B.1 wall `365.085 s`, vs. R64 `b7501fca`): **`21/21` `j1/j4 == j12` bit-identical V34 archives**, **`21/21` exact byte-for-byte R64↔R65 V34 parity (`0` diffs, `0` soundness deltas)**, **`21/21` `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round65-e087a87f-evidence.tar.gz` (`19,110` B, SHA-256 `158f4b98051c2a5605adca326f1ab07701f12236d155f0c9aaef6b38241110e4`; `11/11` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §67](PROFILE.md#67--round-65) for full tables.

## Round 64 freeze and live certification

Frozen Rust commit on `master`: `b7501fca` (`b7501fca66ede74608c62973ec06ac19a7cc80cd`,
24 files, `+1,611 / -264`), implementing **"Fight For Its Existence": Schema V34 corpus
activation & pre-release consolidation** (**Schema V33 → V34**; **QIDX v15** and all other
10 formats in `versions.toml` frozen) from `0a078a93` (R63 docs/wiki freeze; frozen R63 Rust `8eda135e`).

Release binaries built from `b7501fca`:
- `custom-ir`: `f28a2d10a7def3382407bf241c49de2c01119babbe615c3e1e4d49d492d1ec2c`
- `ir-linux-adapter`: `94002a7d71ec075aae23629805ea159969b98caabba74729a07e677b5eff9ac0`
- `ir-gdb-adapter`: `d7b49ee8a261a9793a5f150757859403e45af4d7d3aac5117819e013e9ada461`
- `ir-mgba-adapter`: `286eb9a35895730a2c113bc8f536f8bfbe421465208c5a5c3270e58eb2122825`
- Baseline R63 (`8eda135e`): `ab2fefe4ce346d2ef3730a605a4edd570a1abbeecfec8ddd29630bf5f364b0c8`
- Emerald **QIDX v15**: `99,365,225` B, repeated-build SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (`--stats`, `--function Random`, `--open-breakdown` JSON parity: 0-byte diff)

Key Round 64 deliverables:
- **Track `64.1` (`CapturedCrossing::LinkedImport` + `linked_captured_helpers`):** extends `CapturedCrossing` with replay-bound `LinkedImport { block, target, entry }` backed by `SemanticContract::linked_captured_helpers` (sorted, unique, strict PE/ELF import provenance + bound `LinkedLibrary` placement geometry, modeled non-retiring `ExportSummary` without `observed_vptr_stability`). **Real corpus activation:** **`363` `CapturedTarget` sites** promoted `Open -> Corroborated` in `GeometryDash.linked` (default, without `--observed-vptr-stability`), ALL `363` crossing bound `linked_import`, **`0` setting `observed_vptr_stability`**, and all `363` upgrading cleanly to `live_epoch` under `+optin`; `linked_captured_helpers`: `244` (`GeometryDash.linked*`), `152` (`libExtensions.linked*`), `1` (`libcocos2d.linked`).
- **Track `64.2` (negative-`vptr` `secondary_rtti` corpus activation, dead positive-`vptr` branch pruned):** supports secondary-subobject dispatch (`slot.vptr == Some(-disp)` reading `pair.primary_table`), replaces artificial post-install bans with bounded `reaching_vptr_clean` + spill-reload fallback + `seen_prefix`/`seen_full` loop-backedge handling + physical-address conflict validation, prunes the `0`-hit positive-`vptr` branch, and keeps `secondary_rtti` strictly non-excluding `Corroborated` (`0` positive-`vptr` violations, `0` non-`Corroborated` violations, `0` `Scope::Family`/`ReceiverScan::Scoped`/`trace-audit` leakage). **Real corpus activation:** **`19` distinct real-world sites (`69` witnesses)** promoted `Open -> Corroborated` — `libcocos2d.{alone,linked}` `1` site (`8` witnesses, `0x18006b2b0`), `libExtensions.{alone,linked,linked+optin}` `14` sites (`54` witnesses), and `GeometryDash.{linked,linked+optin}` `4` sites (`7` witnesses, incl. `0x14003fd10` with both `0x14003fd70` and `0x140144a40`). Honest note: `libcocos2d.linked` `0x1800528ad` stayed `open` (ctor `0x180050920` recorded `rec_stores=1, sec_stores=0` after soundness tightening).
- **Track `64.3` (consolidation):** fixed `ir-linux-adapter/src/sys.rs` `POLLHUP` race (`20/20` stress pass on `syscall_single_step_and_truncated_header_have_distinct_outcomes`); upgraded Demo 03 (`examples/run_all.sh`) to real compositional receipt elimination (`double_plus_one` `PROVED`, `caller` `PROVED` with `eliminated=2 sites=2`) + `ReceiptSession::site_notes_canonical` bound to canonicalized `program.machine_original()` and admitted image spans; scrubbed the last hardcoded `/home/dennis` paths in `o32_receipts.rs` and `docs/HISTORY.md` (`0` matches across `crates/ tools/ examples/ docs/ README.md`); synced `docs/wiki/` and `README.md` to Schema V34.
- **Reviews (all approved):** Helium High Pass 1 & 2 (Pass 2 `approve`) → Astra High (`r64-astra`, 2 P1 + 3 P2 → 3 P2 → **`approve for sol/cert`**) → Sol Max (`r64-sol`, Turns 1–6 caught `this`-base binding, V34 cutover tests, strict PE/ELF provenance, collision checks, `site_notes_canonical` canonical IR & image span binding, GBA matched-cartridge `ExecutableRom::readonly()`, `reaching_vptr_clean` loop-backedge → Turn 7 **`approve`**).
- **Certification on exact frozen `b7501fca` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py`; `Cargo.lock` 0 lines changed; `cargo tree --locked --offline --all-features` clean across 7 roots; `clippy --all-targets -- -D warnings` (0 workspace warnings; 4 pre-existing `sat_solver` manifest lint warnings); workspace + doc tests (**`3,690` passed, `0` failed, `35` ignored**, `259` suites); `20×` runtime stress OK; Python `contracts/runtime` **11/11**, `tools` **70/70** (`cert_round` **14/14** incl. V33→V34 additive-corroboration + mixed-`None` regression tests), `tools/trace` **17/17**; `./examples/run_all.sh` (**6/6**); release `ir-fuzz --test oracles` (**44/44**, 2 ignored); release `ir-cli --test mcp` (**120/120**); `ir-gdb-adapter` (**9/9** incl. live QEMU); `ir-linux-adapter attestation` (**1/1**); `ir-mgba-adapter mgba_conformance` (**4/4**); `o32_fixture` (**3/3**); `ir-lean -- --ignored` (**17/17**); `emerald_receipt -- --ignored` (**3/3**, `17.20s`); `x86_benchmarks -- --ignored` (**3/3**, `0.36s`); quiet-host **`tools/cert_round.py --jobs 12 --baseline-version 33`** (B.1 wall `360.086 s`, B.2+B.3 wall `9m44s` vs. R63 `8eda135e`): **`21/21` `j1/j4 == j12` bit-identical V34 archives**, **`21/21` V33→V34 additive-corroboration soundness (`0` regressions, `0` unexpected diffs)**, **`21/21` `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round64-b7501fca-evidence.tar.gz` (`17,660` B, SHA-256 `b1e98b7daac0fd533ecc3e068b419ef7e37092304ac3107464e85eb504f304d8`; `7/7` `sha256sum -c` OK, `0` forbidden files). See [PROFILE §66](PROFILE.md#66--round-64) for full tables.

## Round 63 freeze and live certification

Frozen Rust commit on `master`: `8eda135e` (`8eda135e5b30c1d310190794b4063c6ca6dcef20`;
`tools/cert_round.py` V32→V33 `LiveEpoch` normalizer `c507f9c8`), implementing
[`docs/r63_v33_plan.md`](docs/r63_v33_plan.md) (**Schema V32 → V33**; **QIDX v15**
and all other 10 formats in `versions.toml` frozen) from `330f5ca5` (R62 docs freeze;
frozen R62 Rust `ff7ce2e5`).

Release binaries built from `8eda135e`:
- `custom-ir`: `5efc27a1e1f3a950e7b7878f198cd36cbbdc3d4110b63e6d07334f0e4561d258`
- `ir-linux-adapter`: `94002a7d71ec075aae23629805ea159969b98caabba74729a07e677b5eff9ac0` (unchanged from R62)
- `ir-gdb-adapter`: `d7b49ee8a261a9793a5f150757859403e45af4d7d3aac5117819e013e9ada461` (unchanged from R62)
- Baseline R62 (`ff7ce2e5`): `5345bb4c645c3f526cabbc4aa07bd1b27254f2b3704ec5c0da2eb28e39a5a631`
- Emerald **QIDX v15**: `99,365,225` B, SHA-256 `d9b3b4dcd6a9f1c46c84460dcbb3df1c4ecc8805f96ff9830ee359962bd09022` (exact same size; new SHA reflects embedded V33 index header)

Key Round 63 deliverables:
- **Track `63.1` (`InstalledMode::CapturedTarget`):** split `InstalledLoad` into mutually exclusive tagged `LiveEpoch { crossings }` and `CapturedTarget { slot_load, transfer, path, crossings }` with distinct `IndirectReason::InstalledTargetCaptured`, never setting `observed_vptr_stability`. Uses `Work::fork_attempt`/`reclaim_crossings`/`merge_failure`, emits `captured_reads` (with independent consumer-side `conditions`) post-join via `captured_read_witness`, keeps SCC reuse pre-join only, shares phase-stable `PublishedSummary::pre_capture_helper_eligible()` between `flow::resolve` and `validate_installations`, declines guarded-tail residual mismatches and ineligible consumers (`failure`/`declared`/`unmodeled_here`/`proved_receipt`), preserves pre- and post-capture direct callees in `ownership/proof.rs` for QIDX v15 lazy decoding, and gives `CapturedTarget` its own `"captured-target"` legend and relay wording.
- **Track `63.2` (additive non-excluding `secondary_receiver_stores` / RTTI corroboration):** collects positive word-aligned receiver stores in `ir-analysis::codeptr`; validates sorting/alignment/disjointness/table-store consistency in `whole/codeptr.rs`; requires MSVC rev-1 COL/PMD agreement (`constructor_offset == 0`, 8-byte-aligned non-zero/non-base `type_descriptor`, zero-disp self PMD, distinct non-self base with `pdisp == -1` and `mdisp == COL.offset == disp > 0`), bounded coexisting install epoch (no intervening call, clobber, `unresolved_tail`, or aliasing write; preserves `body.frame_conditions`), consuming-site decoding (including exact `*load` alignment), skips `DispatchReceiver::Store(_)` sites, records canonical `receiver_stores` via per-constructor `BTreeMap` and independent `secondary_tables` prefixes chained into `slot_claims`, and bounds pair/walk/match work. Hard invariant preserved: `family_bases` rejects `!next.primary`; zero leakage into `Scope::Family`, `ReceiverScan::Scoped`, completeness promotion, or negative `trace-audit`.
- **Track `63.3` (`pseudo-json` + replay corpus):** additive v1-compatible `"op_detail"` and dense O(1) `Vec<Vec<Value>>` receipt lookup in `pseudo/json.rs`; `receipt_replay_regression_corpus` in `ir-sat/src/spec/native.rs` (which caught and fixed silent duplicate `ChoiceKey` overwriting via shared `decode_unique_choices`).
- **Reviews:** Helium High Pass 1 (13 findings) → fixed → Helium High Pass 2 (7 findings) → fixed → Sol Max (`r62-sol-ir`, 11 findings, terminated with non-retryable `cyber_policy` after streaming all 11) → fixed → Astra High (`r62-astra-623`, 7.5/10 pre-fix, 6 findings → 4 delta findings → **`approve for cert`** on Turn 5).
- **Honest corpus measurement & R64 funnel signal:** across all 21 certified V33 targets, `CapturedTarget = 0` and `secondary_rtti = 0`. A read-only funnel check on `GeometryDash.linked` found **934** corroborated `vptr > 0` `table_run` sites passed the site filter (`130` skipped as `installed`), so `0` hits stem from **0 constructor pairs** satisfying the strict no-intervening-call same-constructor epoch rule (plus `585` `open` `vptr > 0` sites are outside v1 scope); `22,130 / 24,877` open sites (`89%`) remain `no_table_stored_at_the_vptr_offset_reaches_the_slot` (`21,940` at `vptr == 0`), and all `1,264` `installed` sites are `live_epoch`.
- **Certification on exact frozen `8eda135e` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py`; workspace `clippy --all-targets -- -D warnings`; workspace + doc tests (**3,615 / 3,616** on first pass; `1` transient `syscall_single_step_and_truncated_header_have_distinct_outcomes` flake under parallel load — passed solo and **25/25** in `ir-cli --test runtime`, logged for R64); Python `unittest` (`tools` **69/69**, `contracts/runtime` **11/11**, `tools/trace` **17/17**); `./examples/run_all.sh` (**6/6**); release `ir-fuzz --test oracles` (**44/44**, 2 ignored); release `ir-cli --test mcp` (**120/120**); `ir-gdb-adapter` (**5** unit + **2** mock + **2** live QEMU); release `o32_fixture` (**3/3**); `ir-lean -- --ignored` (**17/17 Lean 4 proofs**, 29.64 s); release `emerald_receipt -- --ignored` (**3/3**, 16.94 s); release `x86_benchmarks -- --ignored` (**3/3**, 0.35 s); quiet-host **`tools/cert_round.py --jobs 12 --baseline-version 32`** (`15m38s`, B.1 wall `355.266 s`, vs. R62 `ff7ce2e5`): **`21/21` `j1/j4 == j12` bit-identical V33 archives**, **`21/21` exact soundness & `LiveEpoch`-normalized site parity**, **`21/21` `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round63-8eda135e-evidence.tar.gz` (`12,703` B, SHA-256 `d0c84b95ca1d3206ea1d5427cb627bb32fede932bd0fb37d33cec1b2e251e84b`). Note: `ir-mgba-adapter` was not rebuilt in R63 (unchanged from R62). See [PROFILE §65](PROFILE.md#65--round-63) for full tables.
- **Offline encyclopedia:** built and validated 14-page Wikipedia-style HTML reference at [`docs/wiki/index.html`](docs/wiki/index.html) covering both `custom_ir` and sibling `sat_solver` (zero external URLs, zero broken links, zero forbidden paths/names).

## Round 62 freeze and live certification

Frozen Rust commit on `master`: `ff7ce2e5` (`ff7ce2e5374f98e50ffbcff5fab1e8134dba37f3`;
test/scorecard commit `ce8376ac`; preceded by `e95fbc6c` Astra High pre-freeze fixes,
`c132b9a8` blind Helium High QA fixes, `f738b846` Checkpoint B Sol Max 46-finding
hardening, `3e3731c1` Checkpoint B Pass 2 fixes, `f7477358` Checkpoint B Pass 1 fixes,
`db320eae` `62.5` demos/adversarial audit/SetEnum serde fix, `79796159` `62.4`
`ir-gdb-adapter`, `6e739dcc` Checkpoint A Sol Max + Astra High fixes, `268769fd`
Checkpoint A Pass 2, `16856160` Checkpoint A Pass 1, and `e41f7a04` `62.1`–`62.3`),
completing **"Universal GDB Runtime, Open Extensibility, Verified Static Upgrades &
Launch Showcase"** from `d0efc834` (R61 docs freeze; frozen R61 Rust `2f8a44b2`).

Release binaries built from `ff7ce2e5`:
- `custom-ir`: `5345bb4c645c3f526cabbc4aa07bd1b27254f2b3704ec5c0da2eb28e39a5a631`
- `ir-linux-adapter`: `94002a7d71ec075aae23629805ea159969b98caabba74729a07e677b5eff9ac0`
- `ir-mgba-adapter`: `286eb9a35895730a2c113bc8f536f8bfbe421465208c5a5c3270e58eb2122825`
- `ir-gdb-adapter`: `d7b49ee8a261a9793a5f150757859403e45af4d7d3aac5117819e013e9ada461`
- Baseline R61 (`2f8a44b2`, isolated `/tmp/custom_ir-baseline-target` via `tools/build_baseline.sh`): `e23173d2093f89d1f6c2f509e1d897881ba5a8a192a1c2244f5ef48779f44599`

Key Round 62 deliverables:
- **25th workspace crate `ir-gdb-adapter` (`#![forbid(unsafe_code)]`, zero new external crates):** pure-Rust GDB Remote Serial Protocol (RSP) client bridging TCP targets (`qemu-x86_64`, `qemu-mips`, hardware stubs) to `IRPB v6` with mandatory pre-`Hello` executable-byte attestation over the exact SHA-1-checked in-memory image buffer, RLE `*` decoding, `O<hex>` console-output draining, async `%...#xx` notification skipping, `qOffsets` `Text=`/`TextSeg=` handling, `target.xml` + `xi:include` + multi-segment/section `libraries.xml`, unavailable `xx` register-slot preservation, XML-less MIPS32/MIPS64 width detection, `vCont;s:<tid>` single-thread stepping, frame-checked `return_bp`, atomic `apply` preflight, and loopback-only MCP `backend: "gdb"`.
- **Format & dependency hygiene:** all 11 existing formats frozen (Schema V32, QIDX v15, Receipt v5, IRPB v6, Trace v2, `propose-v2`, Overlay v2, `hypotheses`/`assumptions`/`workspace_build`/`accepted_premises` v1); added `[pseudo_json] = 1` in `versions.toml` and `tools/check_workspace_policy.py`; `Cargo.lock` diff is strictly the 7-line `ir-gdb-adapter` entry (`0` new external crates); `AUDITED_CRATES` stays at 3.
- **Launch showcase & ergonomics:** 6 zero-copyright MIT demos in `examples/` (`examples/run_all.sh`, all 6 passing including live `ir-linux-adapter` + `trace-audit` and live `qemu-x86_64 -g` + `ir-gdb-adapter` asserting `Hit` + `complete=true` + `Exited`); `adversarial_surface` tests; `tools/pseudo_scorecard.py` hardcoded path scrub; `Format::is_pseudo_family()`; `deserialize_u64_key_map` `MapAccess` visitor for duplicate-rejecting `SetEnum`; bare `#define <GUARD>` include-guard skipping in `c_header.rs`; `drop(cmd)` instant-EOF fix in `AdapterProcess::start_command` (cutting immediate adapter failures from `5s+` timeout to `0.004s`) and clean `RuntimeError::Display`.
- **Deferred cleanly to Round 63 (Schema V33) per Astra High:** unconditional `CapturedTarget` installed-load witness and additive non-excluding `secondary_receiver_stores` RTTI corroboration (documented in [`docs/r63_v33_plan.md`](docs/r63_v33_plan.md)).
- **Reviews & QA:** Checkpoint A (`Helium High` ×2 → `gpt-6.2-sol` + `gpt-6.1-sol` + `gpt-6.3-astra`), Checkpoint B (`Helium High` ×2 → `gpt-6.2-sol` 46 findings, zero policy hits → all fixed), Blind `Helium High` stranger RE QA (zero blockers/panics; instant-EOF + CLI/help polish fixed), and `gpt-6.3-astra` `high` final rating (**8.0/10** overall; 9.0 static/index, 9.0 MCP loopback boundary, 8.7 receipts/verification, 8.4 pseudo/pseudo-json; all 7 V32-compatible pre-freeze findings fixed).
- **Certification on exact frozen `ff7ce2e5`/`ce8376ac` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py`; workspace `clippy --all-targets -- -D warnings`; unfiltered `cargo test --locked --offline --workspace --no-fail-fast` (after aligning 3 test expectations in `ce8376ac`: `inspect` 58/58, `mcp` 120/120 debug & release); `--doc` doctests; Python `unittest` (`tools` 68/68, `contracts/runtime` 11/11, `tools/trace` 17/17); release `ir-fuzz --test oracles` (44/44, 2 ignored); `arch-x86 native_differential`; `arch-mips qemu_differential` (2/2, 1 ignored); `emerald_receipt -- --ignored` (3/3, 98.94s); `x86_benchmarks -- --ignored` (3/3, 2.82s); `o32_fixture` (3/3); `emerald-save --test damage_alignment -- --ignored` (1/1, 8.77s); `ir-lean -- --ignored` (**17/17 Lean 4 proofs**, 34s); `ir-linux-adapter`; `ir-gdb-adapter` (5 unit + 2 mock + 2 live QEMU); `./examples/run_all.sh` (6/6); quiet-host **`tools/cert_round.py --jobs 12`** (`15m30s`, B.1 wall `353.382 s`, vs. R61 `2f8a44b2`): **`21/21` `j1/j4 == j12` bit-identical V32 archives**, **`21/21` exact byte-for-byte R61↔R62 parity**, **`21/21` `cold == warm` (`0` warm misses)**, **`0` soundness deltas**, **`4/4` live `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies). Evidence archive: `/home/dennis/.cache/custom_ir-round62-ff7ce2e5-evidence.tar.gz` (`11,674` B, SHA-256 `bb5c43dc2899021dc11f74a1f8825a11bcba8838974f5360c4c176642e8fa49e`). See [PROFILE §64](PROFILE.md#64--round-62) for full tables.

## Round 61 freeze and live certification

Frozen Rust commit on `master`: `2f8a44b2` (`2f8a44b21424e4572287c604620cd5726b3db9fd`;
preceded by `01523fe7` `61.6` tests, `13eaec9d` Sol Max Checkpoint B fixes, `2c47002d`
Helium pass-2 fixes, `10948f5f` Helium pass-1 fixes, `48ff9616` `61.5`, `a0eaea99` `61.4`,
`ab0f4059`/`17f47dfd`/`c724d765` Checkpoint A fixes, `edf03349` `61.3`, `bd64bed0` `61.2`,
and `7795e9d8` `61.1`), completing **"Cross-Layer Bridges & Atomic Workspace Refresh"** from
`aa80925e` (R60 docs freeze; frozen R60 Rust `9aba5e77`).
Release binaries built from `2f8a44b2`:
- `custom-ir`: `03ba4fc7d5b46c218b3bb4225a837e631c2fd8978dd9a9e304f7c73827285b85`
- `ir-linux-adapter`: `37820ea158a17b2dc732ba48e4ccfe786ab6ac0c188cd612d223bc1e268269f1`
- `ir-mgba-adapter`: `fcd6e055075c50c60b1141828852198ae973cadc29d7bcc4b3f44a3334522a68`
- Baseline R60 (`9aba5e77`, isolated `/tmp/custom_ir-baseline-target` via `tools/build_baseline.sh`): `71997e5e3eb87c9886c8d1478381c4a2fc55d986972bec2f4e7eacdcd2fd40bb`

Sibling `../sat_solver` pin (`sat_solver.rev`): `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`
(`tools/check_solver_pin.sh` exit `0`, untouched). Workspace crate count: **24**.
`Cargo.lock` diff vs. `aa80925e`: **`0` lines changed** (**`184/184` external tuples identical**).
`versions.toml`: **`[workspace_build] = 1`** and **`[accepted_premises] = 1`** registered and
enforced by `tools/check_workspace_policy.py` (alongside `ir_index::QIDX_VERSION = 15`); all 9
existing persisted/wire formats (**Schema V32**, **QIDX v15** `IRQIDX\x0f\0`, **Receipt v5**,
**IRPB v6**, **Trace v2**, `custom-ir-proof-propose-v2`, **Overlay v2**, `hypotheses.jsonl` v1,
and `assumptions.jsonl` v1) remain **100% frozen**. Audited `unsafe_code`: `forbid` in all
**21** ordinary crates. All 5 query-only roots (`ir-index`, `ir-report`, `ir-protocol`,
`ir-linux-adapter`, `ir-mgba-adapter`) remain free of `ir-sat`, `sat-smt`, `sat-cdcl`, and
`ir-cranelift` under `--all-features`, and `ir-sat --all-features` is enforced free of
`ir-workbench`.

Verified non-PE/non-ROM/non-ELF/non-index/non-qidx evidence archive:
`/home/dennis/.cache/custom_ir-round61-2f8a44b2-evidence.tar.gz` (`98,898` B; SHA-256
`1d831e3a2c57b5c63ddb38ad093fb8c08d135b8366d8448569d0307ee7dc8c52`; fresh extraction passed
`sha256sum -c SHA256SUMS` **`14/14` OK**, `0` forbidden files).

Summary of Round 61 outcomes (`aa80925e..2f8a44b2`, `38` files, `+4,178 / -204`):
- **`61.1` (`7795e9d8`, Checkpoint A fixes `c724d765`/`17f47dfd`/`ab0f4059`) — Replay & tx hardening, enum hints, `workspace_reload`:** `replay_with_choices(&[])` is strictly explicit (fails closed on dead reads); `Host.allow_dead_undef` / `machine_side` enables dead-only defaults and final preserved registers on `compare_mode` right side while recording consumed choice tapes across `differential`, `exact.rs`, and `exact/inductive.rs`. `tx.rs` rejects duplicate `stage_name` in `recover_locked`, uses non-mutating `try_lock_existing_readonly` + `with_consistent_read_lock` (with `O_NOFOLLOW | O_NONBLOCK` on Linux x86/x86_64) and `try_exists`, validates `overlay_name()` before missing-parent early return, and validates restored overlays on undo. Added MCP `workspace_reload` bound to immutable `startup_sha1`/`startup_base` (rejecting unmapped overlays, disappearance after rev > 0, and revision regression), reconstructed single-expression machine-return enum comments, balanced-brace C `enum` skipping, and `stderr` warning routing on `import-c --dry-run`.
- **`61.2` (`bd64bed0`, fixes `c724d765`/`17f47dfd`/`ab0f4059`) — Bounded transitive display propagation:** added `crates/ir-report/src/pseudo/display_types.rs` (`MAX_HOPS = 4`, `MAX_STEPS = 2048`, cycle-safe monotonic `Slot` lattice, exact-width load propagation, strict `phi` agreement, strided struct-array notes for `Native` and MIPS O32 `SignExtended`), excluding `ArrayPtr` from scalar load promotion, validating strict positive 1D array extents, guarding O32 `bv32` storage-width loads + `Op::SExt(bv64)` in both strided and plain `base_op` paths, exact-over-unbound case-insensitive `body_id` matching in `abi_local_type`, `Op::Const` global pointer seeding, and full `--pseudo-strict` suppression.
- **`61.3` (`edf03349`, fixes `c724d765`/`17f47dfd`/`ab0f4059`) — Site-keyed receipt telemetry & annotation bridge:** added `site_refusals`, `site_original_activations`, `caller_ir_key`, `run_count`, and `last_outcome` on `EliminationTelemetry` (isolating internal retries with `run_count = 0`, saturating counters, multi-run merge suppression), cleaned non-Debug formatters and added `site_receipt_annotations_from_telemetry` with conservative `guard_status` folding and allowlist, and emitted structured site-keyed `eliminated_sites` rows from `verify.rs::telemetry_json` (cleared on any non-proved/error verdict; `recheck_telemetry` passes `None`).
- **`61.4` (`a0eaea99`, fixes `10948f5f`/`2c47002d`/`13eaec9d`) — Derived live-observation owner attribution & GBA scope:** added `OwnerSource::{AdapterSupplied, StaticallyAttributed}`, `attribute_owner`, and `propose_attributed` in `ir-workbench/src/evidence.rs` (keeping strict `propose` unchanged and raw `EventJournal` unmutated; memoized by `Coord`, full `lifted.len` extent check, original `raw_owner` preserved on excluded rows, order-independent `CallSample` conflict detection, N64 `boot.entry` overlap check). Wired `propose_attributed` in `runtime/session.rs` and added typed `GbaScope` on `runtime_session_start` (omitted when it would exceed `--max-output-bytes`, preserving `session_id`), while restoring **100% pure frozen `custom-ir-proof-propose-v2`** (zero extra keys on `Dispatch` or `ProposeRequest`). Updated `persistent_session_extracts_untrusted_evidence_after_exit` from `missing_owner` to `ambiguous_owner` (nested `dispatch` inside `_start` in `runtime_elf.rs`).
- **`61.5` (`48ff9616`, fixes `10948f5f`/`2c47002d`/`13eaec9d`) — Content-bound workspace refresh & typed premise lifecycle:** added `crates/ir-workbench/src/workspace/refresh.rs` (`WORKSPACE_BUILD_VERSION = 1`, `ACCEPTED_PREMISES_VERSION = 1`, `AcceptedPremise::DefaultMxcsr`, `BuildProvenance`, `SemanticInputs`, `plan_refresh_snapshot`, `stage_and_publish_archive`), `crates/ir-cli/src/workspace.rs` (`custom-ir workspace status|plan|premise list|accept|revoke`, `manifest.json` + `facts/*.jsonl` + `receipt_package` + `linked_libraries` strict component-by-component no-symlink digest), and MCP `workspace_refresh`, `workspace_premise_accept`, `workspace_premise_revoke`. Hardened with shared reserved filenames across `tx.rs`/`refresh.rs`, fixed lock order (`presentation shared -> build exclusive`) with `with_assumptions_checked_shared` and `startup_sha1`/`startup_base` binding, idempotent `changed` reporting, `.workspace.build.commit.json` torn-publish marker, stale-premise publish refusal, `BuildProvenance::validate()` before staging, lexical `..` alias rejection + post-stage canonical distinctness, `O_NOFOLLOW | O_NONBLOCK` (`open_regular_nofollow`) on Linux x86/x86_64, `0o600` private staging with mode preservation, backup retention on post-rename fsync failure, and honest `"unverified"` MCP `workspace_refresh` status when archive/QIDX/project/placement paths are unbound.
- **`61.6` (`01523fe7`, final `2f8a44b2`) — Acceptance tests, reviews & blind RE QA:** used the 3-tier sequential review funnel (**Helium High pass 1 → fix → Helium High pass 2 → fix → Sol Max → fix**; Astra High on Checkpoint A). Sol Max (`r61-sol-ckptb`, 13m) caught the frozen `v2` `deny_unknown_fields` break, lock/tx ordering & crash-marker gaps, shared reserved namespace, pass-2 `target_key` `..` regression, and GBA `start` 256-byte cap — all fixed in `13eaec9d`. Added cross-layer tests in `evidence/tests.rs`, `refresh.rs`, and `tests/mcp/runtime_overlay.rs`. Blind `Gemini Helium (High)` RE QA (`f1bb220e`) returned **0 BLOCKER / 0 HIGH / 0 MEDIUM / 2 LOW** (both fixed in `2f8a44b2`: `custom-ir help workspace` and `presentation_changed` on missing provenance).
- **Certification on exact frozen `2f8a44b2` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py`; workspace `clippy --all-targets -- -D warnings`; unfiltered `cargo test --locked --offline --workspace` **`3,599/3,599`** (`35` ignored, `222` suites) + **`72/72` doctests** (`30` suites); Python `unittest discover -s tools` **`68/68`** (`2.924s`); release `ir-cli --test mcp` **`120/120`** (`0.54s`); `emerald_receipt -- --ignored` **`3/3`** (`17.20s`); `x86_benchmarks -- --ignored` **`3/3`** (`0.43s`); `o32_fixture` **`3/3`** (`0.19s`); release `ir-fuzz --test oracles` **`44/44`** (`2` ignored, `0.28s`); `ir-lean` (`3/3` + `1/1`, `17` ignored); `ir-linux-adapter attestation` **`1/1`**; `ir-mgba-adapter mgba_conformance` **`4/4`**; quiet-host **`tools/cert_round.py --jobs 12`** (`15m55s`, B.1 wall `363.441 s`, vs. R60 `9aba5e77`): **`21/21` `j1 == j12` (`j4 == j12` on giants) bit-identical V32 archives**, **`21/21` byte-for-byte V32 parity vs. R60 `9aba5e77`**, **`21/21` `cold == warm` (`0` warm misses)**, **`0` soundness deltas**, **`4/4` live `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies). Emerald **QIDX v15** bit-identical to R57–R60 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B). See [PROFILE §63](PROFILE.md#63--round-61) for full tables.
- **Explicitly deferred items for Round 62:** (1) wiring `driver.rs` / `custom-ir index` to consume `accepted_premises.json` and emit `workspace.build.json` via `stage_and_publish_archive` (currently `custom-ir workspace` manages provenance/planning/premises without coupling isolated `ir-index` to `ir-workbench`); (2) persisted CLI `--axioms --replay` concrete-only callee replay; (3) proof-backed live `inspect`/`MCP` receipt-note rendering (`attach_receipt_annotations` remains `#[cfg(test)]`; `verify --json` emits structured `eliminated_sites`); (4) binding `mgba_shim.c` ROM open to a single immutable fd/buffer and retaining checked GBA function extents from `mcp/startup.rs` into `runtime/session.rs`; (5) `display_types.rs` end-to-end `MAX_STEPS` work bound and `Foo**` direct-label grammar; (6) QA UX paper cuts (authoring CLI/MCP command for `assumptions.jsonl`, canonical `/ctx0` entry formatting in assumptions errors, `import-c` `#ifndef`/`#include` and prototype warnings, `--format json` on `workspace premise accept|revoke`).

## Round 60 freeze and live certification

Frozen Rust commit on `master`: `9aba5e77` (`9aba5e7775c9dc67dbfad6b06e4fcb454ed466dc`;
preceded by `c7fa405a` `60.6`, `69a07b5b` `60.5`, `49ac12a5` Checkpoint A fixes, `c79edc04`
`60.4`, `8e3ece1e` `60.3`, `4f6e90a2` `60.2`, and `8e1ec933` `60.1`), completing **"Durable
Editable Presentation (`Overlay v2`, Locked Edit Transactions, & RE Ergonomics)"** from
`4a647963` (R59 docs freeze; frozen R59 Rust `d22487de`).
Release binaries built from `9aba5e77`:
- `custom-ir`: `8997335185f7daf7871aade27bab0fdbee24081ae8a49fd2eb9eda40cf6f8f42`
- `ir-linux-adapter`: `37820ea158a17b2dc732ba48e4ccfe786ab6ac0c188cd612d223bc1e268269f1`
- `ir-mgba-adapter`: `fcd6e055075c50c60b1141828852198ae973cadc29d7bcc4b3f44a3334522a68`
- Baseline R59 (`d22487de`, isolated `/tmp/custom_ir-baseline-target` via `tools/build_baseline.sh`): `0cc0403598dba6cb9faa76093446570df4859b78b9f7fecb1fb21d2bcc0745d3`

Sibling `../sat_solver` pin (`sat_solver.rev`): `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`
(`tools/check_solver_pin.sh` exit `0`, untouched). Workspace crate count: **24**.
`Cargo.lock` diff vs. `4a647963`: **`0` lines changed** (**`184/184` external tuples identical**).
`versions.toml`: **`[overlay] = 2`**, **`[hypotheses] = 1`**, **`[assumptions] = 1`**
registered and strictly required/enforced by `tools/check_workspace_policy.py`; **Schema V32**,
**QIDX v15** (`IRQIDX\x0f\0`), **Receipt v5**, **IRPB v6**, **Trace v2**, and
`custom-ir-proof-propose-v2` all remain **100% frozen**. Audited `unsafe_code`: `forbid` in all
**21** ordinary crates. All 5 query-only roots (`ir-index`, `ir-report`, `ir-protocol`,
`ir-linux-adapter`, `ir-mgba-adapter`) remain free of `ir-sat`, `sat-smt`, `sat-cdcl`, and
`ir-cranelift` under `--all-features`, and `ir-sat --all-features` is enforced free of
`ir-workbench`.

Verified non-PE/non-ROM/non-ELF/non-index/non-qidx evidence archive:
`/home/dennis/.cache/custom_ir-round60-9aba5e77-evidence.tar.gz` (`105,582` B; SHA-256
`c5d69ccb887d5483dd490e173f1920f6dfc978df754f798579df7e5b7b2ec8ed`; fresh extraction passed
`sha256sum -c SHA256SUMS` **`14/14` OK**, `0` forbidden files).

Summary of Round 60 outcomes (`4a647963..9aba5e77`, `48` files, `+4,844 / -552`):
- **`60.1` (`8e1ec933`) — Ownership, MCP path surface & policy:** removed `OpenOptions::index_header`; introduced `IndependentIndex` and `PinnedIndex::with_session`; split MCP `Archive::{Bound, Independent, PieRuntime}`; closed the MCP `proof_compare` request-supplied path leak (`BoundSideRequest`/`BoundOptionsRequest`/`BoundCompareRequest`, `compare::run_bound`, zero request-supplied filesystem paths, positive parity + 10 negative `-32602` tests); added `ir-sat --all-features` isolation check to `check_query_only_graphs`; added isolated `tools/build_baseline.sh`.
- **`60.2` (`4f6e90a2`) — `Overlay v2` & orthogonal stores (`MEDIUM-2`):** cut over `ir-index/src/overlay.rs` to `OVERLAY_VERSION = 2` with durable monotonic `revision: u64`, `DISPLAY_PRECEDENCE`, per-property `Stamped<T>` provenance, `OverlayProvenance::Imported`, exact-width `EnumDef::format_value` (preserving residual bits), strict rejection of v1 on direct load, and zero writable authority/hypothesis fields; added `hypotheses.jsonl` v1 (stable IDs, untrusted legacy status), `assumptions.jsonl` v1 (no implicit acceptance or premise IDs), typed persistent anchors (`anchors.rs`: exact `BodyId` → unique active-body display remap → orphan cleanly), deterministic idempotent `v1 -> v2` migration, and cleaned the raw Debug overlay footer (`inspect.rs`).
- **`60.3` (`8e3ece1e`) + `60.4` (`c79edc04`, fixes `49ac12a5`) — Locked edit transaction engine & all-6-writer cutover:** built solver-neutral `ir_workbench::workspace::tx` with bounded `.presentation.lock`, read-only `preview`/`status` (`lock_readonly`), deterministic conflict modes (`fail`/`skip`/`merge`/`replace`), staged nonce writes + single recoverable commit point (`.presentation.commit.json` with parent-dir fsync, legacy+nonce stage compatibility, strict target pairing/disjointness, overlay-removal refusal, `0600` journal mode, `fchmod` mode preservation), atomic `tx::migrate_v1_to_v2`, and conflict-aware multi-step `undo` (pre-publish hypotheses validation, guarded predecessor re-anchoring preserving external edits, cross-overlay ownership refusal). Migrated all 6 writers (`overlay` CLI incl. `delete-*`/`set-site-note`/`delete-site-note`/`--revision`/`--frame-local`/`--abi-local`, MCP incl. `workspace_status`/`workspace_undo` & same-lock `commit_returning_state`/`undo_returning_state`, `c_header.rs`, `dwarf.rs`, `import-trace`, `eval --write-overlay`); `0` direct writer calls remain in `crates/ir-cli/src/`.
- **`60.5` (`69a07b5b`) — `PseudoPlan` presentation rendering:** deleted the legacy width-0 `struct_access` fallback; added graded Retypd conflict reporting (`strong_conflict` vs `mixed_evidence` vs `weak_conflict`) reusing `ir_analysis::Strength`; rendered overlay return-lane hints, anchored local hints (signed hex `ir_index::display::Offset`), and exact-width enum/bitflag hints (including `return-enum` on constant returns in `9aba5e77`, preserving unknown residual bits, never annotating address labels, and suppressed under `--pseudo-strict`).
- **`60.6` (`c7fa405a`, final `9aba5e77`) — Adversarial tests & `MEDIUM-1`:** added state-transition tests (`ir-workbench` `53/53`: partial-rename recovery, corrupt/conflicting manifests, fresh `init`, cross-overlay rejection, external-edit undo guard, atomic `SetSiteNote` merge, invalid-enum preview, concurrent-writer contention). Fixed `MEDIUM-1` dead `read_input[0, bv16]` replay with `dead_undef_flag_sites` (zero uses only, never under explicit witness tapes, callee dead-only defaulting, restored `interpret()` for `host.check_return` & block-entry fuel) + 3-case contract test `dead_live_and_explicit_undef_flag_replay_contract`.
- **Reviews & blind RE QA (all prior to final certification):** Checkpoint A (`Astra high` + `Sol max` + `Helium high`) caught & resolved the crash-recovery BLOCKER, `overlay init` no-op, cross-overlay undo, multi-step undo external-edit guard, `SetSiteNote` atomic merge, migration conflict/duplicate-JSON-key checks, `anchors.rs` active-body filter, MCP `workspace_undo`/project-hypothesis/schema fixes. Blind `Gemini Helium (High)` end-to-end RE QA returned **0 BLOCKER / 0 HIGH** across all 8 CLI + MCP workflows (1 MEDIUM `return-enum` on constant returns + LOW CLI wording fixed in `9aba5e77`). Checkpoint B (`Astra high` + `Sol max`) caught & resolved the `interpret()` return-authentication regression, callee dead-only defaulting, manifest overlay protection, undo preflight, and index-only unmapped base rejection.
- **Certification on exact frozen `9aba5e77` (all PASS):** `check_solver_pin.sh`; `check_workspace_policy.py`; workspace `clippy --all-targets -- -D warnings`; unfiltered `cargo test --locked --offline --workspace` **`3,590/3,590`** (`35` ignored) + **`72/72` doctests**; Python suites (`discover -s tools` **`68/68`**); release `ir-cli --test mcp` **`119/119`** (`0.55s`); `emerald_receipt -- --ignored` **`3/3`** (`100.09s`); `x86_benchmarks -- --ignored` **`3/3`** (`2.81s`); `o32_fixture` **`3/3`** (`2.09s`); release `ir-fuzz --test oracles` **`44/44`** (`2` ignored, `0.30s`); `ir-lean` (`3/3` + `1/1`, `17` ignored); `ir-linux-adapter attestation` **`1/1`**; `ir-mgba-adapter mgba_conformance` **`4/4`**; quiet-host **`tools/cert_round.py --jobs 12`** (`15m47s`, B.1 wall `359.382 s`, vs. R59 `d22487de`): **`21/21` `j1 == j12` (`j4 == j12` on giants) bit-identical V32 archives**, **`21/21` byte-for-byte V32 parity vs. R59 `d22487de`**, **`21/21` `cold == warm` (`0` warm misses)**, **`0` soundness deltas**, **`4/4` live `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies). Emerald **QIDX v15** bit-identical to R59 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B). See [PROFILE §62](PROFILE.md#62--round-60) for full tables.
- **Carryover items for Round 61:** (1) pre-existing alternate axiom/compare replay callee defaulting (`crates/ir-sat/src/spec/native.rs:791,811,879`); (2) `tx.rs` duplicate `stage_name` check in `recover_locked` and first-writer `lock_readonly` race when `.presentation.lock` does not yet exist; (3) reconstructed machine-return enum annotations (`crates/ir-report/src/pseudo/render.rs`), explicit empty-tape distinction for `replay_with_choices(&[])`, optional MCP `workspace_reload`, `import-c` warning for skipped C `enum` declarations, and planned R61 items (transitive display-hint propagation, live `SiteReceiptAnnotation` projection, live observation owner attribution, formal premise accept/revoke, atomic `workspace refresh`).

## Round 59 freeze and live certification

Frozen Rust commit on `master`: `d22487de` (`d22487de75887b284235cb0a112bbc6121ddf8e9`;
preceded by `3a55c817` Checkpoint B fixes, `21230171` `59.6` polish, `89d1c612` warm-cache
Astra follow-up, `95b937aa` `59.5` blind review fixes, `2cf0a686` `59.5`, `e417f87a`
Checkpoint A fixes, `e15b9ffa` `59.4`, `55448bd8` `59.3`, `7e25102c` `59.2`, and
`da595e5b` `59.1`), completing **"Authority & Workspace Foundations + Multi-Call
Elimination"** from `5db68f36` (R58 docs freeze; frozen R58 Rust `b4608b8d`).
Release binaries built from `d22487de` (clean workspace release rebuild):
- `custom-ir`: `09b759b9261128f4060740d340d36ce3c86a34a8afde65e94210bfefea867e96`
- `ir-linux-adapter`: `9015eae726dc35691a7ace42a0c094155925de40c144bd43ca3b8bc89ede7cee`
- `ir-mgba-adapter`: untouched since R58 (`0` files changed under `crates/ir-mgba-adapter`)

Sibling `../sat_solver` pin (`sat_solver.rev`): `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`
(`tools/check_solver_pin.sh` exit `0`, untouched). Workspace crate count: **24**.
`Cargo.lock` diff vs. `b4608b8d`: **1 line deleted** (`- "ir-sat",` under `ir-index`;
**`184/184` external tuples identical**). `versions.toml` diff vs. `5db68f36`: **`0` lines
changed** (**Schema V32**, **QIDX v15** `IRQIDX\x0f\0`, **Receipt v5**, **IRPB v6**,
**Trace v2**, `custom-ir-proof-propose-v2`, and **Overlay v1** all frozen). `checked-frames`
matches across `crates/` and `tools/`: **`0`**. Audited `unsafe_code`: `forbid` in all
**21** ordinary crates (only the **3** existing audited exceptions remain). All 5
query-only roots (`ir-index`, `ir-report`, `ir-protocol`, `ir-linux-adapter`,
`ir-mgba-adapter`) are free of `ir-sat`, `sat-smt`, `sat-cdcl`, and `ir-cranelift` under
`--all-features`; `ir-sat` is free of `ir-workbench` across normal/build edges (policy
gate covers normal/build edges, not dev-only or `--all-features`, though `ir-sat` currently
declares no features or optional dependencies).

Verified non-PE/non-ROM/non-ELF/non-index/non-qidx evidence archive:
`/home/dennis/.cache/custom_ir-round59-d22487de-evidence.tar.gz` (`123,640` B; SHA-256
`0cb841a1aeb2e303a7cb577f330a08b3a46f9fa9fba4be8c74a743cabb819602`; fresh extraction passed
`sha256sum -c SHA256SUMS` **`13/13` OK**, `0` forbidden files).

Summary of Round 59 outcomes (`5db68f36..d22487de`, `81` files, `+3,660 / -1,174`):
- **`59.1` (`da595e5b`) + `59.2` (`7e25102c`) + `59.3` (`55448bd8`) + `59.4` (`e15b9ffa`) + Sol Max Checkpoint A (`e417f87a`):** deleted `ir-index/checked-frames` and moved frame-crossing orchestration to `ir-workbench::frames`; unified admission and added `ir-workbench::workspace` (`Identity`, `Binding`, `Capabilities`, `WorkspaceGeneration`, `GenerationId`, `Sessions`, `Project::load_with`); preserved `all_image_roots_allowed` and added `static_project()` decoupling `receipt_package` from V32 builds while keeping `ir-index/src/driver.rs::header_preflight` fail-closed; unified `Premise::DefaultMxcsr`, `CheckedConclusion`/`ConclusionScope`, `reject_overlay_hypothesis_authority`, and `CheckedApplicationProjection`.
- **`59.5` Helium-implemented flip test (`2cf0a686`, `95b937aa`, `89d1c612`):** backward may-read-before-write interprocedural demand summaries keyed by `Address` (`(reads, exit_pass, fault_pass)`) in `crates/ir-sat/src/spec/exact/live.rs` with `Op::Trap(_)`/`Term::TrapExit(_)` narrowed and `is_full_width_write` preserved; persistent `reg_states`/`val_states` and unified backedge call meets in `producer.rs`; `may_omit_projected` in `inductive.rs`; `ram.rs:328` safe `regs.get(r)`. Real lifted x86-64 two-call regression (`receipt_machine_replay.rs`) proves `ProvedEquivalent` (**A: `2` orig / `0` elim → B: `0` orig / `2` elim / `2` proj / `{}` refusals**). On `proof_medium.elf::issue_challenge_pair`: A (`--force-original`) `2` orig / `0` proj / `1,487` terms vs. B (default) `0` orig / `2` proj / `841` terms (**`-43.4%`**; both `inconclusive` at `999,999,255` tick limit, `eliminated: 0` on non-proved verdict per `exact.rs:270`). Emerald `GetItemHoldEffect` honestly refuses with `ineligible_producer: 1` (`proved_equivalent`). Flip-test `omp` cost: Astra `high` review **`$2.770`** (Turn 1 + warm Turn 2, ~4.4m) + Sol `max` review **`$0.670`** (~8.3m) vs. Astra `high` implementing `59.2` (**`$7.703`**, 52 steps).
- **`59.6` polish + Checkpoint B (`21230171`, `3a55c817`):** consistent `gba::BANK` string register names in `scaffold.rs`; `Identity::load_static_project` (`ReceiptAccess::Ignore`) for `index_out.is_some()`; `eliminated_note_for_site(records, unrecorded_originals)`; non-swappable `PinnedIndex<'a>` wrapper on `Sessions.index`; updated `README.md` V30→V32 / QIDX v13→v15 / Receipt v3→v5.
- **Blind Read-Only `Gemini Helium (High)` RE QA + Astra `high` R59→R60 Roadmap Review + Pre-Freeze Fixes (`d22487de`):**
  - Blind QA passed A.1/A.2/A.5/A.6 and reversed `obf_medium.elf` (`init_masked_table`, `dispatch_masked_table`, `cff_checksum_transform`) bit-for-bit, but caught **HIGH-1**: targeted MCP `proof_frame` still accepted request-supplied `elf`/`pe`/`receipts_dir` paths off disk.
  - Astra `high` R59→R60 review (`r59-astra-roadmap-turn-0001.md`, 5m26s; 12/12 load-bearing citations independently verified) blocked freezing `3a55c817` on HIGH-1 and recommended fixing stale PE-only `proof frame --help` and automating the reverse `ir-sat -> ir-workbench` policy check.
  - `d22487de` (`7` files, `+10 / -17`) disabled/removed MCP `proof_frame` (standalone CLI `custom-ir proof frame` intact; negative `-32602 "unknown tool"` tests in both untargeted `registry.rs` and targeted `--elf` `tests/mcp/check.rs`), fixed `proof.rs` `USAGE` to name PE32+ and SysV ELF64, and added `"ir-sat": frozenset({"ir-workbench"})` to `FORBIDDEN_NORMAL_TRANSITIVE` in `tools/check_workspace_policy.py` (+ unit test). Fresh Astra `high` fixcheck (`r59-astra-fixcheck-turn-0001.md`, 43s) returned **PASS** (note: `r59-astra-roadmap` had already exited cleanly, so fixcheck ran fresh; `omp-bridge` was subsequently updated to persist `session_id`/`session_file` and support `resume`/auto-resume).
- **Certification:**
  - Full workspace baseline on `3a55c817` (all PASS): `check_solver_pin.sh`; `check_workspace_policy.py`; workspace `clippy --all-targets -- -D warnings` (`0` workspace warnings); unfiltered `cargo test --locked --workspace --no-fail-fast` **`3,582/3,582`** (`35` ignored) + **`72/72` doctests**; Python suites (`test_cert_round.py`, `test_pseudo_scorecard.py`, `tools.test_workspace_policy` `48/48`, `test_make_project.py` `11/11`, `test_adapters.py` `17/17`); extended/ignored `ir-lean --ignored`, `arch-x86 native_differential`, `arch-mips qemu_differential`, Z3 `ir-core smt` `3/3` & `arch-mips control` `1/1`, `real_emerald_regions` `1/1`, `emerald_receipt` debug `3/3` & release `3/3`, `x86_benchmarks` `3/3`, `emerald-save --ignored`, `o32_fixture` `3/3`, `ir-linux-adapter attestation` `1/1`, `ir-mgba-adapter mgba_conformance` `4/4`; release `ir-fuzz --test oracles` `44/44` + `2/2` deep Z3/Lean; release `ir-cli --test mcp` `119/119`.
  - Re-certification on exact frozen `d22487de` (all PASS): `check_workspace_policy.py`; `tools.test_workspace_policy` **`48/48`**; `ir-cli --lib` **`213/213`**; `ir-cli --test mcp` debug **`119/119`** & release **`119/119`**; `ir-cli --all-targets` `clippy -D warnings` (`0` workspace warnings); release `ir-fuzz --test oracles` **`44/44`**; release `emerald_receipt -- --ignored` **`3/3`** (`17.24s`); **`tools/cert_round.py --jobs 12`** (`16m07s` incl. `emerald_receipt`, B.1 wall `360.248 s`, vs. R58 `b4608b8d`): **`21/21` `j1 == j12` (`j4 == j12` on giants) bit-identical V32 archives**, **`21/21` byte-for-byte V32 parity to R58 `b4608b8d`**, **`21/21` `cold == warm` (`0` warm misses)**, **`0` lost exhaustive / `0` open → exhaustive / `0` lost return PCs / `0` lost returns**, **`4/4` live `trace-audit` v2 clean** (`c_sys_easy` 10 closed, `c_sys_medium` 18 corr, `cpp_hard` 8 newly observed open, `rust_hard` 239 corr + 2 newly observed open; `0` ambiguous, `0` discrepancies). Emerald QIDX v15 bit-identical to R58 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B). See [PROFILE §61](PROFILE.md#61--round-59) for full tables.
- **Deferred items for Round 60 / pre-release:** (1) `60.1` ownership & invariants (bound vs. independent query-only archive handles; immutable semantic generation + durable presentation revision; baseline-separate `--target-dir` in cert scripts so R58/R59 release artifacts never collide); (2) `60.2` Overlay v2 + separate hypotheses/assumption proposals (property-level provenance, stable hypothesis IDs replacing ordinal selection in `challenge.rs`, typed anchors using `BodyId`/`provenance`/`FrameContract`, explicit legacy import keeping V32 `facts/annotations.jsonl` as read-only baseline = **MEDIUM-2**); (3) `60.3–60.4` single transaction engine (lock/recheck, durable commit point, inverse journal, undo) migrating CLI, MCP, C, DWARF, trace import, and `eval --write-overlay`; (4) `60.5` rendering (typed local/stack/SSA/ABI names, graded Retypd conflicts, exact-width enum/bitflag hints, clean overlay footer replacing raw Debug `comment=Some(...)`, **MEDIUM-3** only where selector-to-case mapping is exact); (5) `MEDIUM-1` (`cff_checksum_transform` dead `read_input[0, bv16]` replay check without blanket-defaulting missing choices) and pre-existing MCP `proof_compare` request-supplied path surface alignment (`README.md:403-404`).

## Round 58 freeze and live certification

Frozen Rust commit on `master`: `b4608b8d` (`b4608b8da9b578d450fc4de06579211e4ad7f32c`;
preceded by `8396bcda` Checkpoint B fixes, `50a67a28` `58.4`, `7645c8bf` `58.3`, and
`8fa3aa3b` `58.1+58.2` + Checkpoint A fixes), completing **"Crisp Polish + Holistic Formal
Non-C Pseudocode (`PseudoPlan`)"** from `344b71f5` (R57 docs freeze; frozen R57 Rust
`9e241d32`).
Release binaries built from `b4608b8d`:
- `custom-ir`: `b1f28fd6502f44c68b1d52fa2867fca878891bc4c3a306b489bdeb0c00162e3f`
- `ir-linux-adapter`: `37820ea158a17b2dc732ba48e4ccfe786ab6ac0c188cd612d223bc1e268269f1`
- `ir-mgba-adapter`: `fcd6e055075c50c60b1141828852198ae973cadc29d7bcc4b3f44a3334522a68`

Sibling `../sat_solver` pin (`sat_solver.rev`): `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`
(`tools/check_solver_pin.sh` exit `0`, untouched). Workspace crate count: **24**. External
`Cargo.lock` diff vs. `9e241d32`: **`0` lines changed** (`184/184` external tuples identical).
`versions.toml` diff vs. `9e241d32`: **`0` lines changed** (**Schema V32**, **QIDX v15**
`IRQIDX\x0f\0`, **Receipt v5**, **IRPB v6**, **Trace v2**, and `custom-ir-proof-propose-v2`
all frozen). Audited `unsafe_code`: `forbid` in all **21** ordinary crates (only the **3**
existing audited exceptions remain). **`ir-report`** remains 100% free of `ir-sat`,
`sat-smt`, `sat-cdcl`, and `ir-cranelift`.

Verified non-PE/non-ROM/non-ELF/non-index/non-qidx evidence archive:
`/home/dennis/.cache/custom_ir-round58-b4608b8d-evidence.tar.gz` (`107,848` B; SHA-256
`bf8b3e7c30767af393035e046c5019083beeaa5d5a173483f9853c855791d4be`; fresh extraction passed
`sha256sum -c SHA256SUMS` **`18/18` OK**, `0` PE/ROM/ELF/index/qidx files).

Summary of Round 58 outcomes (`344b71f5..b4608b8d`):
- **`58.1 + 58.2` + Sol Max Checkpoint A (`8fa3aa3b`, Helium High pre-flight 3 P1 + 2 P2 fixed, Sol Max 2 P1 + 9 P2 fixed):** unlocked GBA live runtime in MCP (`--allow-live-runtime --rom|--real`, startup-pinned SHA-1/len re-verified before spawn); eliminated raw `{:?}` leaks across Linux & GBA runtime text/JSON; extended `verify --scaffold-contract` to `--pe` (Win64) and `--n64` (O32) and modernized GBA to `machine_return`; enabled ABI register names in `JsonContract` (rejecting synthetic `"rflags"` with individual-flags hint); required unconditional (`Closed`) proofs for `--require exact-total` (exit `2` on `Conditional`) and added `--require exact-total-conditional`; enriched `diagnose_unsat_entry`; GBA `runtime diff-exec` exit codes `0`/`1`/`2` with `start_hex`/`addr_hex` and `--mem-abs` hint; `elf`/`pe`/`n64` exit `2`, `n64` unknown-flag reporting & dropped duplicate `driver::USAGE` tail; multi-return `check --reach return`; `challenge` x86-64 32-bit subregister hints; `--max-ops N` hint; `cert_round.py --baseline-version`; MCP `check_sink` with CLI == MCP parity; clear `"missing required field 'query'"` on all 5 `check_*` tools; typed `proof_compare` schema; documented `--assume-default-mxcsr` startup policy.
- **`58.3` (`7645c8bf`, Astra `high` + Helium High pre-flight 2 P1 + 2 P2 fixed):** extracted borrowed `PseudoPlan<'a>` (`crates/ir-report/src/pseudo/plan.rs`) with explicit `PlanDisposition` and `verify_accounting` run on every plan build; shrank `render.rs` by ~1,606 lines into a stateless emitter over explicit `&mut RenderState` (zero `RefCell` mutation during printing); added generic ISA-parametric `StatusRegisterModel` (`status.rs`) unifying x86 `MXCSR` and MIPS `$fcsr` plus dominance-based control-guard elision (`forward::dominated_guards`).
- **`58.4` (`50a67a28`, Helium High pre-flight 2 P1 + 4 P2 fixed):** added open Retypd capability headers (`render_capabilities`, full disjointness conflict lattice, direct self-cycle check, open `...` remainder, honest non-nominal/non-must disclaimer), width/endian-aware `AccessView<'a>` with explicit byte-stride syntax (`Native` vs `SignExtended`, inclusive `index_bound=[lo..=hi]`, L1 `Access` endian/align kept authoritative, gated on `!strict`), and dependency-free `SiteReceiptAnnotation` (injection-safe quoting, wired across all 3 call emission paths, zero `ir-sat` import into `ir-report`).
- **Real-binary demo & `producer.rs` SSA propagation fix (`50a67a28`):** fixed `crates/ir-sat/src/spec/exact/producer.rs` resetting SSA `vals` per basic block, which had caused x86-64 `ret` canonical-address guard splits (`bb18 -> bb20 -> bb22`) to drop `EntrySp` tracking and turn every x86-64 function into `ineligible_producer`. On `proof_medium.elf::issue_challenge_pair` calling `draw_nonce` twice (`draw_nonce` proved `exact-total Closed`, `681` gates, `695,833` ticks), `issue_b` shifted from `ineligible_producer: 2` → `live_clobber: 2`, isolating the next real-binary elimination blocker at `crates/ir-sat/src/spec/exact/live.rs:57/75` (canonical-address `trap_exit` blocks taint `demand` with `&all`). On `pokeemerald::GetItemHoldEffect` → `SanitizeItemId` (with 3-byte GBA aligned-down stack slack), `hold_mr_b` proved `exact-total Closed` (`131,756` gates) and shifted from `ineligible_producer: 1` → `false_guard: 1`, isolating the Thumb callee-private `push {lr}` `pending` write blocker at `crates/ir-sat/src/spec/exact/eliminate.rs:234`.
- **Sol Max Checkpoint B (`8396bcda`, 0 P0, 4 P1 + 2 P2 — all fixed):** credited proved trap arms absorbed by folded return joins (`plan.rs`); met skipped reachable backedge predecessors before forwarding callee bounds (`producer.rs`); preserved labeled single-return witnesses alongside unclassified indirect exits (`reach.rs`); rejected non-regular ROM paths (e.g. FIFOs) before `File::open` (`mcp/startup.rs`, `runtime/session.rs`); decoupled `site_receipts` authority from function-wide `is_verified_sat()` (`plan.rs`/`render.rs`); encoded backend-specific `timeout_ms` schema limits (`linux <= 10000`, `gba <= 60000` in `mcp/schema.rs`).
- **Blind Read-Only `Gemini Helium (High)` RE QA Pass & P2 polish (`b4608b8d`):** **`12/12` PASS**, **`0` P0 / `0` P1**, **`0` panics**, **`0` raw `{:?}` leaks** across `obf_hard.elf`, `dyn_medium.elf`, `proof_easy.elf`, `libcocos2d.dll`, `pokeemerald`, and SM64. Fixed 3 crisp P2s (`runtime/gba.rs` `transfer:SELECTOR[:call|jump|direct]` modifier stripping, `pseudo/render.rs` dangling pre-propagation `%N` IDs in `byte-stride` comments, `claim/parse.rs` `rflags` individual-flags hint) and updated stale `check_queries.rs:133-141` multi-return assertion. Deferred 3 P2s cleanly to R59: unnamed N64 `vr4300` fallback naming (preserves frozen V32 parity), noisy Retypd `data_ptr+int` tag conflict (needs tag-propagation analysis), and mixed numeric/string IDs in GBA scaffold.
- **Pseudocode scorecard (`R57 9e241d32 → R58 b4608b8d`):**
  - Standard 9-target scorecard: **`423 → 418` lines**, **`4,700 → 4,480` tokens (`-4.7%`)**, `abi_hard::caller_mixed_abis`: **`71 → 66` lines / `1,190 → 970` tokens (`-18.5%`)**, **`9/9` strict SHA-256 identical**.
  - FP targets (`--root-only`, `--assume-default-mxcsr` on PE): `clampf` **`46 → 30` lines (`-34.8%`)**, `CCAffineTransformInvert` **`96 → 84` lines (`-12.5%`)**, `SM64::0x802a3634` **`51 → 38` lines (`-25.5%`)** — **`3/3` strict SHA-256 identical**.
- **Certification on `b4608b8d` (all PASS):** `check_solver_pin.sh` PASS; `check_workspace_policy.py` PASS; workspace `clippy --all-targets -- -D warnings` `0` workspace warnings; unfiltered workspace tests **`3,533/3,533`** (after updating `check_queries.rs:133-141`; `3,532/3,533` on `8396bcda` + `check_queries 27/27`) + **`72/72` doctests**; Python suites **`95/95`** (`tools/test_*.py` `67/67`, `contracts/runtime` `11/11`, `tools/trace` `17/17`); `ir-lean --ignored` **`17/17`**; `arch-x86 native_differential` **`1/1`**; `arch-mips qemu_differential` **`1/1`**; Z3 `ir-core smt` **`3/3`** & `arch-mips control` **`1/1`**; release `ir-fuzz --test oracles` **`46/46`** (`44/44` + `2/2` deep Z3/Lean); release `ir-cli --test mcp` **`117/117`**; `emerald_receipt` debug **`3/3`** + release **`3/3`**; `real_emerald_regions` **`1/1`**; `x86_benchmarks` **`3/3`**; `emerald-save --ignored` **`2/2`**; `o32_fixture` **`3/3`**; `ir-linux-adapter attestation` **`1/1`**; `ir-mgba-adapter mgba_conformance` **`4/4`**.
- **Corpus parity & determinism (`tools/cert_round.py --jobs 12`, `16m23s`, B.1 wall `375.927 s`, `b4608b8d` vs. rebuilt R57 `9e241d32`):** **`21/21` `j1 == j12` (`j4 == j12` on giants) bit-identical V32 archives**, **`21/21` byte-for-byte identical V32 parity to R57 `9e241d32`**, **`21/21` `cold == warm` (`0` warm misses)**, **`0` lost exhaustive / `0` open → exhaustive / `0` lost return PCs**, **`4/4` live `trace-audit` v2 clean** (`c_sys_easy` 10 closed, `c_sys_medium` 18 corr, `cpp_hard` 8 newly observed open, `rust_hard` 239 corr + 2 newly observed open; `0` ambiguous, `0` discrepancies). Emerald QIDX v15 bit-identical to R57 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B, magic `IRQIDX\x0f\0`), `archive == qidx` exact match on all 5 queries (`--stats`, `--stats --format json`, `--list-functions --format json`, `--function Task_MysteryGift --format json`, `--failures --format json`). See [PROFILE §60](PROFILE.md#60--round-58) for full tables.
- **Open items for Round 59:** (1) `live.rs:57/75` canonical-address `trap_exit` `&all` demand taint + `eliminate.rs:234` dead callee-private stack frame writes (`push {lr}`), plus real-binary multi-call elimination tests asserting `eliminated_callee_activations > 0` across ELF64/PE32+/Thumb/O32; (2) RE overlay ergonomics (local/stack-slot renaming, enums/bitflags, one-pass `type_hint` propagation across loads, return-type hints, CLI editing helpers); (3) deferred R58 QA P2s (unnamed N64 `vr4300` naming, noisy Retypd `data_ptr+int`, mixed numeric/string GBA scaffold IDs).

## Round 57 freeze and live certification

Frozen Rust commit on `master`: `9e241d32` (preceded by `1d4368f6` Checkpoint C fixes,
`5ea1f1fb` `57.5`, `f4ec4adc` Checkpoint B fixes, `003d4ecd` `57.4`, `2ca0b66d` `57.3`,
`f96ca41c` Checkpoint A fixes, `8ca46ef0` `57.2`, `82ecb484` `57.1`), completing
**"One Machine Subject, One Decision"** from `51c9cacd` (R56 docs freeze; frozen R56 Rust
`5919d713`).
Release binaries built from `9e241d32`:
- `custom-ir`: `f5966e8e1df3f98a5b4d3bbdfee8f871d95031297070ca86bf3811d6c4632ef3`
- `ir-linux-adapter`: `37820ea158a17b2dc732ba48e4ccfe786ab6ac0c188cd612d223bc1e268269f1`
- `ir-mgba-adapter`: `fcd6e055075c50c60b1141828852198ae973cadc29d7bcc4b3f44a3334522a68`

Sibling `../sat_solver` pin (`sat_solver.rev`): `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`
(`tools/check_solver_pin.sh` exit `0`, untouched). Workspace crate count: **24**. External
`Cargo.lock` tuple set `(name, version, source, checksum)`: **`184/184` identical** to
`5919d713`. Audited `unsafe_code`: `forbid` in all **21** ordinary crates (only the **3**
existing audited exceptions remain). Clean format cutovers (`versions.toml`):
- **Receipt v4 → v5** (`custom-ir-receipts-v5`, `custom-ir-proof-dag-v5`, `custom-ir-verify-v5`, `wire_version = 5`; `abi_context_digest` untouched),
- **IRPB v5 → v6** (`FaultKind::Signal(u32)` at wire tag `9`, distinct from `TrapReason::Arch`),
- **Schema V31 → V32 + QIDX v14 → v15** (`IRQIDX\x0f\0`).
**Trace v2** and **`custom-ir-proof-propose-v2`** remain frozen.

Verified non-PE/non-ROM/non-ELF/non-index/non-qidx evidence archive:
`/home/dennis/.cache/custom_ir-round57-9e241d32-evidence.tar.gz` (`9,662,905` B; SHA-256
`4dd4776d736b7b86bdb8c9a1c37622e8b96470f184e8ad5072e1c5d2bef63939`; fresh extraction passed
`sha256sum -c SHA256SUMS` **`93/93` OK**, `0` PE/ROM/ELF/index/qidx files).

Summary of Round 57 outcomes (`51c9cacd..9e241d32`):
- **`57.1` (`82ecb484`, Helium High pre-flight) — Unified executable-subject planner & multi-span PE/ELF/reopening:** Receipt v4→v5 cutover; `pe.rs` `owner_of`/`range_of`/`executable_backing_slice`; unified `x86_program` with `mxcsr` parameter, per-window `file_body`, chained `.pdata` multi-span `restrict_code`, `.pdata`-less leaf decoded scopes, foreign tail-jump refusal, `decode_admitted` import-slot guard; removed divergent PE `--entry` `image.extent` preflight; N64 `prepare_n64` parity; split-ELF `.text.unlikely` round-trip (`split_caller`).
- **`57.2` (`8ca46ef0`, Astra `high` + Helium High pre-flight) — Architectural traps, IRPB v6 Signal split, & bound MXCSR:** `Op::Trap(Arch)` ordered notification vs `Term::TrapExit(Arch)` preserving prior committed writes; synthetic traps (`Unimplemented`, `FpSubnormal`, `FpRoundingMode`) always fail closed; canonical-input vs exception-inclusive modes; lossless `proof_lifter` (`Op::Trap(GP)`) re-enabled on `x86_program`/`pe_program`; IRPB v5→v6 `FaultKind::Signal(u32)` tag `9`; `X86LiftPolicy` bound into Receipt v5 identity with bottom-up conditional MXCSR premise propagation.
- **Sol Max Checkpoint A (`f96ca41c`, 4 findings fixed):** `coupled_draws` generalized to `K: Ord + Copy` (`TrapNotifications` couples `Reply::Input` by `(ordinal, width)`); `canonical_ret_guard` exact `sext64(extract(ret_pc, 0, 48)) == ret_pc` check; shared `ir_workbench::claim::receipts::{x86_program, pe_program}` in `proof.rs`; MCP `--assume-default-mxcsr` startup flag binding `Session::bind` policy.
- **`57.3` (`2ca0b66d`, Helium High pre-flight) — Single verdict, full-width evidence, V32/QIDX v15, & CLI help:** deleted divergent `stack_return::run`; reporting flags never change verifier selection and `Verdict::Counterexample` always exits `1`; full-width `Bits` hex serialization (`as_biguint()` for `>64`-bit); `JsonContract.requires` parsed/validated/serialized; ELF entry context validation; `"outcome"` in `obligation_trace`; readable `Refusal::Display`; phase-labeled `Verify`/`Recheck` telemetry; concise unquoted text-mode `--callee-summary`; Schema V31→V32 & QIDX v14→v15 typed `FunctionOutcome` (`Analyzed`/`SkippedByBudget`/`Unsupported`/`Failed`) with bounded JSON-capable `query --failures`; help/hint drift fixes across `inspect`, `compare`, `verify`, `check`, and `sinks.rs`.
- **`57.4` (`003d4ecd`, Helium High pre-flight) — Checked post-inline continuation discharge, GBA multi-byte footprints, & default multiplicative division:** checked `discharge_return_guards` gated on `private_stack` with exact forward constant & saved-`lr` private-frame slot tracking; GBA `len > 1` aligned-down conservative covering interval in `producer.rs` (preserving Mutant #8); default real `__udivsi3`/`__divsi3` inductive proofs to `Style::Multiplicative`.
- **Sol Max Checkpoint B (`f4ec4adc`, 4 findings fixed):** `discharge_return_guards` bounded by recovered `AbiPrivateLocals` max negative frame offset (capped at `4096`) + alignment + `bv32`-wrap regression; `Op::Trap(_)` invalidates tracked regs/slots/`sp_regs`; fixed-point pre-pass in `producer.rs` meeting direct call-site facts (poisoning on indirect/non-convergence); `"canonical function exceeds block limit"` classified as `FunctionOutcome::SkippedByBudget`.
- **`57.5` (`5ea1f1fb`, Helium High pre-flight, 9 findings fixed) — Four pseudocode & provenance foundations:** replay-preserving `ChoiceCrosswalkEntry` / `choice_crosswalk` (`SiteOrigin::Derived` vs `Original`, `call_path`, `body_id`); width- and endian-aware `PresentationOverlay::struct_access` (`i128` interval arithmetic, zero-width containment, L1 `Access` endianness, explicit byte view + non-authoritative alternatives, dispatch-folding guard); immutable post-solve `ApplicationRecord` (private fields, getters, zero `Elimination<'a>` exposure); strict `FunctionProofs` binding (`subject_entry`, `BodyId` via `BodyTable::body_id`, orthogonal `ProofAuthority`, conditional/partial suffix on `constants` and `branches`).
- **Sol Max Checkpoint C (`1d4368f6`, 7 findings fixed) & final test fix (`9e241d32`):** aligned `EventPolicy::HiddenHost` with `TrapNotifications` (`draws_by_ordinal` in both `paired.rs` and `transition/run.rs`, keeping `OrderedHost` on `draws_by_source`); full acyclic x86 `RET` guard chain (`rsp`, `rsp + 7`, `ret_pc`) in `preservation.rs` (`leaf()` + `generation()`, fixed eager `then_some` panic in `9e241d32`); required two present matching `BodyId`s in `render.rs`; propagated `MxcsrAssumption` premise into `smt_prune::prepare`; reachability-gated worklist in `producer.rs`; `StatsSummary` & `lookup::tags` driven by `FunctionOutcome`; `EliminationTelemetry::applications` published strictly on `ProvedEquivalent`/`ProvedPartial` with matching `inductive.rs` gating.
- **Mandatory R57 deletion gates:** `0` production matches for v4 receipt tags, `stack_return::run`, `TrapReason::Arch(signal`, `"v3 call bindings"`, `"Recheck a v3 package"`; remaining `.low_u64()` calls in `verify.rs` / `comparison.rs` execute only when `as_biguint()` is `None` (`<= 64`-bit inline `Bits`).
- **Real-binary proofs verified on `9e241d32` (zero guest source reads):**
  - `verify --demo __udivsi3 --real ... --inductive`: **`PROVED EQUIVALENT`** (`326/326` sat-smt UNSAT, termination proved, `31,554,902` ticks, `12,916` terms, `49,112` gates, full domain incl. `r1 = 0`).
  - `verify --demo __divsi3 --real ... --inductive`: **`PROVED EQUIVALENT`** (`326/326` sat-smt UNSAT, termination proved, `88,736,547` ticks, `12,926` terms, `48,092` gates, full domain incl. `r1 = 0` and `MIN / -1`).
  - `check --real ... --symbol GetItemHoldEffect --inline-depth 1 --private-stack --sink indirect`: **`5 blocks`, `sink indirect: 0 sites`** (inlined `SanitizeItemId`).
  - `emerald_receipt` (release): **`3/3` PASS** (`16.88s`, `custom-ir-receipts-v5 / custom-ir-proof-dag-v5`, `Verify`/`Recheck` telemetry, `305/305` sat-smt UNSAT, termination proved).
- **Verification on `9e241d32`:** `check_solver_pin.sh` PASS; `check_workspace_policy.py` PASS; workspace `clippy --all-targets -- -D warnings` `0` workspace warnings; full workspace tests + all doctests PASS (after fixing `preservation.rs:152`, `inline/tests.rs:212`, `check_queries.rs:290`, and `mcp/runtime_overlay.rs:291` which correctly caught an 8-bit read of a 32-bit `kind` field as non-authoritative); Python suites **`95/95`** (`tools/test_*.py` `67/67`, `contracts/runtime` `11/11`, `tools/trace` `17/17`); `ir-core smt` (Z3) `3/3`; `arch-mips control` (Z3) `1/1`; `arch-x86 native_differential` `1/1` (`9.59s`); `arch-mips qemu_differential` `1/1`; `ir-analysis real_emerald_regions` + ignored `region::tests` `2/2`; `emerald-save` ignored `2/2`; `emerald_receipt` debug `3/3` (`108.57s`) + release `3/3` (`17.16s`); release `mcp` `115/115`; `x86_benchmarks` `3/3`; `ir-lean` `17/17`; release `ir-fuzz --test oracles` **`46/46`** (`44/44` default + `2/2` deep Z3 4.15.3 + Lean 4: `58.19s`); `o32_fixture` PASS; `ir-linux-adapter attestation` `1/1`; `ir-mgba-adapter mgba_conformance` `4/4`.
- **Full-serial corpus parity & determinism (`9e241d32` V32 vs. rebuilt R56 `5919d713` V31, quiet host):** **`21/21` `j1 == j12` bit-identical V32 archives** (B.1 wall `1270.722 s`), **`21/21` exact canonical inventory parity R56 V31 ↔ R57 V32** (`0` lost/changed Exhaustive, `0` open→exhaustive, `0` lost MachineReturn PCs/counts, identical function/failed/truncated/indirect sets), **`21/21` `cold == warm` bit-identical (`0` warm misses)**, **`4/4` live `trace-audit` v2** (`c_sys_easy` 10 closed, `c_sys_medium` 18 corr, `cpp_hard` 8 newly observed open, `rust_hard` 239 corr + 2 newly observed open; `0` ambiguous, `0` discrepancies). Emerald exact anchors: `15,889` fns, `0` failed, `0` `skipped_by_budget`, `0` unsupported, `0` unmodeled, `721` open, `319` corr, `754` exh, `15,306` MR. Repeated QIDX v15 builds bit-identical (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B, magic `IRQIDX\x0f\0`), `archive == qidx` exact match on `--stats`, `--stats --format json`, `--list-functions --format json`, `--function Task_MysteryGift --format json`, and `--failures --format json`; V31 archive cleanly rejected (`unsupported index version 31 (expected 32)`). See [PROFILE §59](PROFILE.md#59--round-57) for full tables.
- **Blind Read-Only `Gemini Helium (High)` RE QA & Ergonomics Pass (CLI + MCP, `9e241d32`):** All core R57 features passed blind across `obf_hard.elf`, `libcocos2d.dll` (`.pdata`-less `clampf` + `getAnchorPoint`, chained `CCFileUtils`/`CCFileUtilsWin32`, `CCAffineTransformInvert`, `--assume-default-mxcsr` strictly `Conditional`), Emerald (`GetItemHoldEffect --inline-depth 1`, `__udivsi3`, `__divsi3`), and SM64 (`0x80246000`). **Round observations & items deferred to Round 58 (frozen `9e241d32` left undisturbed so all certification suites remain valid on the exact final SHA):**
  1. **MCP startup `--assume-default-mxcsr`** binds the `BoundImage`/Receipt v5 reopening policy but does not default per-call tools (`check_bounds`, `decompile_pseudo`, `explain_why`, `proof_compare`) — deferred as a policy decision (silently relaxing per-call defaults could weaken checks when a client only meant to open a v5 session; clarify in `mcp --help` or unify explicitly in R58).
  2. **`pe`/`elf` exit code `1` instead of `2`** on missing/ambiguous symbols (unlike `check`/`verify`/`compare`).
  3. **`n64` unknown option handling:** exits `1` and dumps full usage without naming the offending flag.
  4. **`n64 --help` verbatim tail:** still appends 54 trailing lines of `inspect --help` (`driver::USAGE`) and duplicates `--project DIR`.
  5. **MCP lacks `check_sink` tool** (design-level addition for R58).
  6. **`--require exact-total` with `--assume-default-mxcsr`** exits `0` on `Conditional` + `Total` proofs (policy clarification for R58; also note `getAnchorPoint` has no SSE ops yet is conservatively stamped `Conditional` when `--assume-default-mxcsr` is passed).
  7. **Ergonomic notes:** `proof_compare` MCP `inputSchema` declares bare `{"type": "object"}` for `left`/`right`/`options`; `check_*` schemas repeat 17 `allOf: [{not: ...}]` clauses; `CCAffineTransformInvert` hits default `--max-ops 512` (suggest mentioning `--max-ops` in the `UNKNOWN (op limit)` hint); `check --inline-depth` is on `check`, not `inspect`; POSIX shell docs should remind users to quote MSVC `$$` symbols; `tools/cert_round.py` asserts `INDEX_VERSION` identically on both `baseline` and `candidate` (worth adding a `--baseline-version` flag for future schema-cutover rounds).

## Round 56 freeze and live certification

Frozen Rust commit on `master`: `5919d713` (branch head after `3a3d0302` `56.7` test fixes,
`6b18c652` `56.6`, `59b06d33` `56.5`, `3fe7c967` `56.4`, `533ec13c` `56.3`, `2e6564fa` `56.2`,
`9ce58d84` `56.1`, `314e3009` `56.0`), completing **Seam Hardening + Real-World Compositional
Proofs (Option A)** from `fb7301d0` (R55 docs freeze; frozen R55 Rust `19ab514a`).
Release binaries built from `5919d713`:
- `custom-ir`: `ee194354f1a3f1c12310d71f26de885b056b879d6a4681ae9a7a75301e6c8f90`
- `ir-linux-adapter`: `84ac19f607e6eb077e964579ff90959f618cacdc47f18a030a6d384f570292df`

Sibling `../sat_solver` pin (`sat_solver.rev`): `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`
(`tools/check_solver_pin.sh` exit `0`, untouched). Workspace crate count: **24**. External
`Cargo.lock` tuple set `(name, version, source, checksum)`: **`184/184` identical** to
`fb7301d0`. Audited `unsafe_code`: `forbid` in all **21** ordinary crates (only the **3**
existing audited exceptions remain). Clean format cutover: **Receipt v3 → v4**
(`custom-ir-receipts-v4`, `custom-ir-proof-dag-v4`, `custom-ir-verify-v4`, `VERSION.memory = 2`,
`VERSION.receipt = 4`); **Schema V31**, **QIDX v14**, **IRPB v5**, **Trace v2**,
**`custom-ir-proof-propose-v2`**, and V31 `abi_context_digest` stay frozen.

Verified non-PE/non-ROM/non-ELF/non-index/non-qidx evidence archive:
`/home/dennis/.cache/custom_ir-round56-5919d713-evidence.tar.gz`
(`158,821` B; SHA-256 `81b52af0e8a4db8ef79e795ebfd421045b657aefdc057269cc6cc3f7eb860f62`;
fresh extraction passed `sha256sum -c SHA256SUMS` **`44/44` OK**, `0` PE/ROM/ELF/index/qidx files).

Summary of Round 56 outcomes (`fb7301d0..5919d713`):
- **`56.0` (`17068e1c`, Sol fixes `314e3009`) — Track 0 seam hardening:** `versions.toml` single source of truth, feature-matrix policy, `tools/cert_r56.sh`, `OriginRecord::{Inst, Term}`, `CanonicalBodies<'a>`, typed tactic outcomes, lossless `LossReceiver`, perturbation tests, populated 26-query parity, 12-case `pipeline.rs`.
- **`56.1` (`0ca2a4f4`, Sol fixes `9ce58d84`) — Nonsemantic telemetry & baseline A:** `EliminationTelemetry`, `ExactLimits::force_original` / `--force-original`, DRAT `clauses`/`ticks`, inductive telemetry.
- **`56.2` (`3a19cd23`, Sol fixes `94dcd665`, Helium High fixes `2e6564fa`) — Receipt v4 cutover:** clean v3→v4 cutover, frozen V31 `abi_context_digest`, wide `WordInit` & `Bits`, pure entry `Contract.requires`, `Region::absolute_base()` / `validate()`.
- **`56.3` (`1d8f6d0e`, Helium High `c976ced8`, Sol Max `533ec13c`) — O32 host & neutral PE/N64 builders:** O32 host, extracted `pe_program`/`n64_program` + `verify --pe`/`--n64`, coherent concrete `PhysicalMemory`, frozen entry-relative spans, `ChoiceKey` per-call-site occurrence counts.
- **`56.4` (`3fe7c967`, Astra `high` + Helium High + Sol Max 12/12 + Helium High follow-up) — Unified symbolic physical RAM & live `MachineReturn`:** removed `has_overlaps()` refusal, x86 SP-relative bijective rebasing, GBA aligned-down committed-byte validation, live `BinaryExit::MachineReturn` (SysV/Win64 home space & alignment, GBA ARM/Thumb interwork + same-mode `MOV pc, lr`, O32 `$ra` + sign-ext + delay slot), removed x86 stack rewrite, inductive cut-state byte-witness preservation, O32 operand width preservation in `ir-eval`.
- **`56.5` (`59b06d33`, Astra `high` + Helium High + Sol Max 4/4) — Checked continuation-aware elimination:** deleted `transition::residual`, `prologue_len`, `proof_read`; private non-serializable `Elimination<'a>`, backwards continuation liveness, direct acyclic multi-block pure-spec projection via ITE + certified guard-complement `bad_plan` + pending dead-scratch `U(x)`, scoped `equiv::ram` elimination, genuine `eliminated_callee_activations`.
- **`56.6` (`6b18c652`, Helium High review) — Real-binary proofs & Mutants #6/#8:** extended `producer_bounds` with acyclic forward `Const` + `EntryReg` propagation (SM64 L0 `lui`+`sb`), added `mutant_06_caller_modifying_masked_byte_before_call_rechecks_guard` and `mutant_08_gba_unaligned_word_store_touches_preceding_protected_byte`. Verified real-binary proofs (zero guest source inspection):
  - **Emerald:** `emerald_receipt --ignored` **`3/3` PASS** (`101s`); real `__udivsi3` (`--inductive --invariant multiplicative --entry-range r1=1:0xffffffff`) **`PROVED EQUIVALENT`** (`ExactInductive Total Closed proof=a23145c3...`, `326/326` UNSAT, termination proved, ~4s); `r1=10` parametric in SP+LR (`proof=f5c8e046...`).
  - **`obf_hard.elf`:** `op_add_mba` (`0x5555555551f0`, `7,224` gates, `1,229` terms) & `op_xor_mba` (`0x555555555220`) **`PROVED EQUIVALENT`** (`ExactSmtUnsat Total Closed`) across two `VmState*` placements (`[0x100000, 0x200000]`, `[0x500000, 0x600000]`); adjacent stack proved; return-slot alias (Mutant #9) rejected (`INCONCLUSIVE`); `sp=3` produced a replayed `COUNTEREXAMPLE`.
  - **Win64 PE32+ (`libcocos2d.dll`):** `?CCAffineTransformInvert@cocos2d@@YA?AUCCAffineTransform@1@AEBU21@@Z` (`0x1800062b0`, 16 IEEE-754 SSE ops + preserved 128-bit `xmm6` + `MXCSR=0x7f80` RTZ + `.rdata` constants + Win64 home space) **`PROVED EQUIVALENT`** (`ExactSmtUnsat Total Closed`, `115,174` gates, `2,837` terms, `40` array stores); Mutant #12 (`MXCSR=0x9fc0` FTZ/DAZ) rejected (`unhandled trap fp_control_state`).
  - **SM64 O32 (`Super Mario 64 (USA).n64`):** `f32` leaf `0xffffffff802a3634` **`PROVED EQUIVALENT`** (`ExactSmtUnsat Total Closed`, `552` gates); paired A vs. B JAL chain `0xffffffff80292a20 -> 0xffffffff8029ab94` (`proof=aec552e7...`, re-verified on `5919d713` with `--proof-dir`):
    - **A (`--force-original`):** `telemetry` (`original=1, eliminated=0, refusals={"force_original": 1}, terms=168`) and `recheck_telemetry` (`force_original=true, original=1, eliminated=0, refusals={"force_original": 1}, terms=233, gates=188, clauses=1436, solver_ticks=506211`).
    - **B (checked elimination):** `telemetry` (`original=0, eliminated=1, projected=1, refusals={}, terms=164`) and `recheck_telemetry` (`force_original=false, original=0, eliminated=1, projected=1, refusals={}, terms=229, gates=188, clauses=1436, solver_ticks=506211`).
- **`56.7` (`3a3d0302`, `5919d713`) — Final blind Sol Max cross-phase audit & certification:** `r56-final-sol-rev` audited `fb7301d0..6b18c652` and found **0 P0, 1 P1, 6 P2** — all 7 fixed and committed at `5919d713`: unconditional `AddressRule::X86Canonical48` for x86-64 regardless of exit mode (`contract.rs`), `Term::Call` unknown-fact merge + IR-width-wrapping `Track::Const(u64, Width)` (`producer.rs`), persisted `ChoiceEntry` tape on `Counterexample` + `verify_spec-counterexample-v1` + `replay_with_choices` (`spec.rs`, `native.rs`, `exact.rs`, `verify/contract.rs`), `symbolic_undefined_flags` machine-kind binding (`stack.rs`), width-aware O32 `bv32` span resolution (`replay/environment.rs`), and `force_original` threading + `recheck_telemetry` (`admit.rs`, `obligation.rs`, `verify/proofs.rs`, `verify.rs`). Note: switching `pe_program` to lossless `Op::Trap(GP)` was reverted because `compare --left-pe`'s RAM equivalence does not yet model `Op::Trap` (open item for R57; `AddressRule::X86Canonical48` still enforces canonicality unconditionally at every host/contract layer).
- **Verification on `5919d713` (and noted earlier `6b18c652` runs):**
  - On `5919d713`: `check_solver_pin.sh` PASS; `check_workspace_policy.py` PASS; workspace `clippy --all-targets -- -D warnings` `0` workspace warnings; `ir-sat`: `lib` `94/94`, `receipts` `71/71`, `spec_exact` `28/28`, `spec_inductive` `17/17`, `spec_native` `6/6`, `telemetry` `2/2` (plus `receipt_replay`/`receipt_semantics` compiled green); `ir-cli`: `cli` `18/18`, `o32_fixture` `3/3`, `pe` `13/13`, `receipt_machine_replay` `19/19`, `two_build` `2/2`; real-binary re-verification of SM64 A/B `--proof-dir`, `CCAffineTransformInvert`, and `obf_hard` `op_add_mba` PASS.
  - On `3a3d0302` / `6b18c652` (unchanged by `5919d713` outside `ir-sat`/`ir-cli` verify paths): unfiltered workspace test sweep (`6b18c652`: `3,528` passed, `2` failed fixed in `3a3d0302`, `35` ignored); Python suites **`95/95`** (`py_trace` `17/17`, `py_contracts` `11/11`, `py_tools` `67/67`); `ir-lean` **`17/17`** (`6+8+1+1+1`); `arch-x86` `native_differential` **`1/1`** (`248,200` native cases, `239,344` matched, `0` mismatches); `arch-mips` `qemu_differential` **`1/1`** (`706` cases, `0` mismatches); `ir-core` `smt` (Z3) **`3/3`**; `arch-mips` `control` (Z3) **`1/1`**; `ir-cli` `x86_benchmarks` **`3/3`**; `ir-analysis` `real_emerald_regions` **`1/1`**; `emerald-save` ignored **`2/2`**; release `ir-cli --test mcp` **`115/115`**; release `ir-fuzz --test oracles` **`46/46`** (`44/44` default + `2/2` deep Z3 4.15.3 + Lean 4: `128` cases, `384` runs, `100%` agreement).
- **Full-serial corpus parity & determinism (`cert_round.py --full-serial --jobs 12`, `33m39s`, B.1 wall `1411.623 s`, `5919d713` vs. R55 `19ab514a`):** **`21/21` `j1 == j12` bit-identical V31 archives**, **`21/21` byte-identical R55 ↔ R56 V31 archives** (`0` lost/changed Exhaustive, `0` open→exhaustive, `0` lost MachineReturn PCs/counts), **`21/21` `cold == warm` bit-identical (`0` warm misses)**, **`4/4` live `trace-audit` v2** (`c_sys_easy` 10 closed, `c_sys_medium` 18 corr, `cpp_hard` 8 newly observed open, `rust_hard` 239 corr + 2 newly observed open; `0` ambiguous, `0` discrepancies). Emerald exact anchors: `15,889` fns, `0` failed, `0` unmodeled, `721` open, `319` corr, `754` exh, `15,306` MR. Repeated QIDX v14 builds on `emerald` bit-identical to R55 (`b18fa95c60d6314ad71abc04ef9e340a0b18a234a88986d010ea1787fc257159`, `99,365,187` B, magic `IRQIDX\x0e\0`), `archive == qidx` exact match on `--stats`, `--stats --format json`, `--list-functions --format json`, and `--function Task_MysteryGift --format json`. See [PROFILE §58](PROFILE.md#58--round-56) for full tables.
- **Open items carried into Round 57:** (1) RAM equivalence `Op::Trap` modeling to unify `pe_program` and `compare --left-pe` on the lossless x86-64 lift; (2) Win64 PE32+ `.pdata`-less tiny leaf extents (`CCPoint::dot`, `clampf`, `CCPoint::operator-`); (3) Emerald `__divsi3` `bb64 case 0x1` tick limit (`200/201` proved in ~60ms); (4) `producer_bounds` GBA `len > 1` / nested helper pointers + multi-call real-binary proof package (`CalculateMonStats` / `CalculateBaseDamage` / `SetMonData`); (5) stale `"v3 call bindings"` line in `custom-ir inspect --help` and clearer diagnostics for faulting return-slot paths (plus findings from the blind `Gemini Helium (High)` RE QA review).

## Round 55 freeze and live certification

Frozen Rust commit on `master`: `19ab514aa01a5171d54ccd7f547c612b7d38a10e`
(`"fix(r55): narrow module observation guard to replay layouts; fresh discovery in win64 test"`),
completing **Structural Integrity, Provenance Identity, & Typed Vertical Cutovers**
across Tracks `55.1`–`55.5` (`56a3595d` `55.1`, `505a8523` `55.2`, `270d8561` `55.3`,
`1e3a5880` `55.4`, `2be50c11` `55.5`, `f5dd2e01` blind dual final review fixes, `19ab514a`
module replay-layout guard refinement & `win64` fixture fix), plus `59eaf5e1` bumping
`contracts/runtime/make_project.py` `INDEX_VERSION` to `31`.
Release binaries built from `19ab514a`:
- `custom-ir`: `0511daa3eba96402edeeda4f8ccb2e0ab28e1faff03a8fd622542c3bb9e3cd2a`
- `ir-linux-adapter`: `6a01701b8610483ca9f68d0b0f8b67bea70d34f6d92f47793b035dbe9fa5b9c5`
- `ir-mgba-adapter`: `6d53f956feddd2c6a3e988f6c20ffad431869a0f7b79af2fb2e8bfe0562f1c16`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). Workspace crate count: **24**. External `Cargo.lock` tuple set
`(name, version, source, checksum)`: **`184/184` identical** to R54. Audited
`unsafe_code`: `forbid` in all **21** ordinary crates; only the **3** existing audited
exceptions remain (`ir-cranelift/src/lib.rs`, `ir-linux-adapter/src/sys.rs`,
`ir-mgba-adapter/src/ffi.rs`). Clean format cutovers with zero legacy shims:
**Schema V30 → V31** and **QIDX v13 → v14** (`IRQIDX\x0e\0`, typed `StatsSummary`);
**IRPB v5**, **Receipt v3**, **Trace v2**, and **`custom-ir-proof-propose-v2`** stay frozen.

Verified non-PE/non-ROM/non-ELF/non-index/non-qidx evidence archive:
`/home/dennis/.cache/custom_ir-round55-19ab514-evidence.tar.gz`
(106K; SHA-256 `d44bc967e146d4728a561370f554d5e30f9f3bdbca5ec676492471ac12123b0f`).
Fresh extraction passed `sha256sum -c SHA256SUMS` 100%, `0` PE/ROM/ELF/index/qidx files.

Summary of Round 55 outcomes (`50abc826..19ab514a`):
- **`55.1` (`56a3595d`) — Explicit machine origins, owned `CanonicalBody`, verified transforms, & bound `ValueAnalysis`:** replaced semantic `Bundle::as_ptr()` across discovery/spool/reports/MIPS delay slots/Thumb fused calls; bound `ValueAnalysis` to CFG/dominators; verified via Sol Max blind review (`r55-1-sol-rev`, 2 P1 + 5 P2 fixed).
- **`55.2` (`505a8523`) — SHA-256 `BodyId`/`SccRecord`, fail-closed `BodyStore`, sticky `IntegrityError`, & Schema V31:** exact SHA-256 semantic `BodyId` (excluding `function.name`) and `SccRecord`, closed reload bypasses with sticky integrity errors, Schema V30→V31 cutover; verified via Sol Max blind review (`r55-2-sol-rev`, 2 P1 + 4 P2 fixed).
- **`55.3` (`270d8561`) — Typed guards/tactics/comparisons & prose-free V31 index classification:** typed `GuardDischarge`, `TacticStep`/`TacticGoal`/`TacticCost`, `CompareVerdict`/`Comparison`, and V31 `discovery_unsupported`/`local_blockers`/`return_encodings`; deleted `blocked(&str)`, `"UnsupportedInstruction at "` checks, and prose return-encoding parsing; verified via Sol Max blind review (`r55-3-sol-rev`, 1 P1 + 4 P2 + 1 P3 fixed).
- **`55.4` (`1e3a5880`) — `ir-image::dwarf`, QIDX v14 typed `StatsSummary`, & closed `QueryRequest`:** extracted neutral bounded ELF64 DWARF reader into `ir-image::dwarf` (`StructFieldNote.offset: i64`), bumped QIDX v13→v14 (`IRQIDX\x0e\0`, typed `StatsSummary` with `header` bound into `query_digest`), replaced `QueryFormat`/`QueryRequest::Filtered` with closed 26-variant `QueryRequest` and private-field `ValidatedQuery` (`E0451` compile-fail doctest), routed MCP queries through `WorkspaceSession::execute_bound`; verified via Sol Max blind review (`r55-4-sol-rev`, all P2/P3 fixed).
- **`55.5` (`2be50c11`) — Unified `Caller` stack, `ReadPolicy::Total` admission, branch-aware `trace_export`, & `checked-frames` isolation:** unified `Caller::Ir(Box<Frame<'a>>)` / `Caller::Native` stack (clearing on `apply()` PC/mode redirect), rejected `ReadPolicy::Total` on `IrEvalMachine`, added `to_ir_trace_v2_branch_with_report` and `branches_flattened` disclosure, isolated `ir-index`'s transient `ir-sat` crossing check behind default-off `checked-frames` feature (enabled only by `ir-cli`), enforced via isolated `cargo tree` checks in `tools/check_workspace_policy.py`; verified via Sol Max blind review (`r55-5-sol-rev`, 0 P1, 2 P2 + 4 P3 fixed).
- **Blind dual final review (`f5dd2e01`, `19ab514a`):** independent Astra `high` (`r55-final-astra`) + Sol Max (`r55-final-sol`) audits across `50abc826..2be50c11`; resolved replay-layout observation guard in `module.rs` (`require_no_replay_layout` on prepared/report views, exact canonical check on `analyze_body_region`), duplicate overwrite rejection in `Discovery::insert_standalone`, `static_only_reads` preservation in `prepare_module` + `whole/catalog.rs`, `ExitRole`-on-`Site::Inst` rejection in `CanonicalBody::assemble`, typed `DiagnosticKind::ValueBudgetExceeded`, distinct `(owner, source)` `legacy_sites`, emission-site `contributing_branches` in `trace_export.rs`, nonempty `is_query_value`, and default `ir-index` graph check in `check_workspace_policy.py`.
- **Quiet-host certification (all PASS on `19ab514a`, RAM builds in `/tmp/r55-{target,build,tmp}`):** `check_solver_pin.sh` exit `0`; `check_workspace_policy.py` PASS; `clippy --locked --workspace --all-targets -- -D warnings` `0` workspace warnings; all `55.1`–`55.5` + R54 deletion gates PASS; `cargo tree` isolation CLEAN for `ir-index --no-default-features`, default `ir-index`, and `ir-report`; unfiltered `cargo test --locked --workspace --no-fail-fast` + `--doc`: **`3,545` passed, `0` failed, `35` ignored**; Python suites **`95/95`** (`tools/trace` `17/17`, `contracts/runtime` `11/11`, `tools` `67/67`); `ir-lean -- --ignored` PASS; `arch-x86 native_differential` **`1/1`**; `ir-mgba-adapter mgba_conformance` **`4/4`** (real `libmgba.so.0.11`); `ir-linux-adapter attestation` **`1/1`**; `o32_fixture` PASS; `x86_benchmarks` **`3/3`**; `real_emerald_regions` **`1/1`**; `emerald_receipt` debug **`3/3`** & release **`3/3`**; release `ir-fuzz --test oracles` **`46/46`** (`44/44` non-ignored + **`2/2` ignored** via `IR_FUZZ_Z3` pointing to cached `z3` 4.15.3 in `~/.cache/uv/` and Lean 4); release `ir-cli --test mcp` **`115/115`**.
- **Full-serial corpus parity & determinism (`cert_round.py --full-serial --jobs 12`, `31m45s`, B.1 wall `1319.484 s`):** **`21/21` `j1 == j12` bit-identical V31 archives**, **`21/21` R54 V30 ↔ R55 V31 exact canonical inventory equality** (`0` lost/changed Exhaustive, `0` open→exhaustive, `0` lost MachineReturn PCs/counts), **`21/21` `cold == warm` bit-identical (`0` warm misses)**, **`4/4` live `trace-audit` v2** (`c_sys_easy` 10 closed, `c_sys_medium` 18 corr, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corr + 2 newly witnessed open; `0` ambiguous, `0` discrepancies). Emerald exact anchors: `15,889` fns, `0` failed, `0` unmodeled, `721` open, `319` corr, `754` exh, `15,306` MR, `Task_MysteryGift` `37` targets (`5` at second site; exact match to R54). Repeated QIDX v14 builds on `emerald` bit-identical (`b18fa95c60d6314ad71abc04ef9e340a0b18a234a88986d010ea1787fc257159`, magic `IRQIDX\x0e\0`, schema `31`), `archive == qidx` exact match on `--stats`, `--stats --format json`, `--list-functions --format json`, and `--function Task_MysteryGift --format json`; both Schema V30 and QIDX v13 rejected outright. See [PROFILE §57](PROFILE.md#57--round-55) for full tables.
- **Deep `z3` + Lean 4 oracle run (`IR_FUZZ_Z3` → cached `z3` 4.15.3, `60.60s`):** `deep_solver_controls_are_killed` **`2/2`** (`z3` and `sat-smt` concrete constant, Lean later-input call exit); `deep_five_oracle_differential` (`seed=0xdee95eed`, `128` cases, `384` concrete runs) **`100%` agreement**: `ir-eval` `384/384`, `cranelift` `384/384`, `cranelift-fast` `384/384`, `sat-exact` `215/215`, `sat-fp-completion` `33/33`, `sat-ram-tv` `18/18`, `sat-smt-concrete` `78/78`, `sat-smt-tv` `65/65`, `z3-concrete` `78/78`, `z3-tv` `65/65`, `lean` `318/318` (`106` cases, `366` exits or faults).

## Round 54 freeze and live certification

Frozen Rust commit on `master`: `ed6e94c0305818305df8c1e34f1134aa40f114a5`
(`"chore(r54.10): clear workspace clippy lints and wire provenance into check_discovered"`),
completing **Architectural Consolidation (Foundational Boundaries & Invariants)**
across Phases `54.0`–`54.10` (`f1cdff0e` `54.0`, `bcf65684` `54.1`, `354fe61b` `54.2`,
`0fea446d` `54.3`, `5b1426a0` `54.4`, `67808495` `54.5`, `50b8b36d` mid-round dual review fixes,
`6ca83725` `54.6`, `0da9bcd4` `54.7`, `8c3ee3a2` `54.8`, `68230b60` `54.9`, `ed6e94c0` `54.10`).
Release binaries built from `ed6e94c0`:
- `custom-ir`: `8edb02d4886dfa3dc80dcf9c2ac4c76edd199a4d21ccf8969adaed5ee2d38116`
- `ir-linux-adapter`: `7ed1622c6215f800e40c5aeedf4c62cb3691265b6c711c0f9a81b024b80193b1`
- `ir-mgba-adapter`: `b70ea18d5efddf74893c184d6269c428067a13dd19a5c7224cb2055b5a05aabc`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). Workspace crate count: **24** (added exactly `ir-protocol`, `ir-image`,
and `ir-workbench`). External `Cargo.lock` tuple set `(name, version, source, checksum)`:
**`184/184` identical** (zero new external Cargo packages). Audited `unsafe_code`:
`forbid` in all **21** ordinary crates; only the **3** existing audited exceptions remain
(`ir-cranelift/src/lib.rs`, `ir-linux-adapter/src/sys.rs`, `ir-mgba-adapter/src/ffi.rs`).
Clean format cutovers with zero legacy shims: **Schema V29 → V30**, **QIDX v12 → v13**
(`IRQIDX\x0d\0`), **IRPB v4 → v5**, and **`custom-ir-proof-propose-v2`** (Receipt v3
and Trace v2 unchanged). Net delta vs. R53 `5b53b15` (`5b53b15..ed6e94c0`):
`554 files changed, 25094 insertions(+), 14952 deletions(-)`.

Verified non-PE/non-ROM/non-ELF/non-index evidence archive:
`/home/dennis/.cache/custom_ir-round54-ed6e94c-evidence.tar.gz`
(187,629 bytes; SHA-256
`33af5fd13ca8ec553206b0f1c51d484c31ce1708cff4d436d99b98a80a802b80`).
Fresh extraction passed `sha256sum -c SHA256SUMS` `72/72` OK, `0` PE/ROM/ELF/index/qidx files.

Summary of Round 54 outcomes (`5b53b15..ed6e94c0`):
- **`54.0` (`f1cdff0e`) — Transitive dependency-allowlist policy:** added `cargo metadata`-backed `check_dependency_allowlist` to `tools/check_workspace_policy.py` (`test_workspace_policy.py` `48/48`).
- **`54.1` (`bcf65684`) — `arch-common` single authority:** unified `MachineTarget`, `AbiId`, `ReturnBoundary`, `LiftFacts`, and register bank; fixed MIPS FR0/FR1 link-token handling (never sign-extending return tokens by magnitude); deleted `ArchitecturePolicy`, `ir_sat::machine::{ReturnAddress, StackReturn}`, and CLI `Target`.
- **`54.2` (`354fe61b`) — `ir-protocol` extraction & IRPB v5:** extracted `ir-protocol` (depending only on `arch-common` and `ir-core`), isolated `ir-linux-adapter` and `ir-mgba-adapter` closures (`cargo tree` pure), moved index/trace bridges out of `ir-runtime`.
- **`54.3` (`0fea446d`) — `ir-core::observation` & `Op::Observe`:** added validated `ObservationContract` and explicit `Op::Observe(ObservationOp)` with disjoint replay state; deleted magic `RegId`s, `Width::B1` barrier hacks, and `ir-analysis::view::Observation`.
- **`54.4` (`5b1426a0`) — `ir-image` extraction (24th crate):** extracted ELF/PE/N64/GBA byte loaders and admission behind sealed `StaticDispatchView` vs. `NumericView`, `VerifiedBootRanges`, and sealed `pe.rs::import_table`.
- **`54.5` (`67808495`, `50b8b36d`) — `ir-workbench::claim`:** sealed `MachineSubject`, `ProvedOnLiftedCfg`, `ProvedOnMachine`, `ConditionalClaim`, `Decision`, and sole verdict downgrade table; resolved all 12 blind mid-round dual-review findings (`r54-mid-astra` + `r54-mid-sol`).
- **`54.6` (`6ca83725`) — `ir-index::summary` phase split:** deleted `FunctionSummary` everywhere; split immutable `ComponentSummary` (with `ReadAuthority` derived from `ComponentResult`) and `PublishedSummary`; eradicated diagnostic-string authority; fixed 5 invariants flagged by Sol Max review `r54-6-sol-rev` (joined authority check on `Deserialize`, conservative failure flags, crate-private `WireComponent`/`WireComponentRef`, `is_reserved_token` rejection in `validate.rs`, truncation notes yield to record cap).
- **`54.7` (`0da9bcd4`) — Schema V30, QIDX v13, & exact SCC replay:** cut over to Schema V30 (`deny_unknown_fields` wire DTOs), QIDX v13 (`IRQIDX\x0d\0`, source-derived `SourceAuthority`, rejecting v12 outright), exact `ReadAuthority` replay verification; fixed 4 findings from Sol Max review `r54-7-sol-rev` (V29/V30 failure+truncation parity in `tools/cert_round.py`, raw `component.call_facts()` validation, `has_unprojected_calls()` on `Evidence::Shared`, stripping optional notes before dropping evidence).
- **`54.8` (`8c3ee3a2`) — Lossless `EventJournal` & `custom-ir-proof-propose-v2`:** upgraded `ir-runtime::journal::EventJournal` with branch/cursor/snapshot lineage, added `ir-workbench::evidence` and `custom-ir-proof-propose-v2` (rejecting forged `trust`/`claim_closed`), deleted misleading fresh-run MCP wrappers `runtime_session_{diff_exec,diverge}`; resolved all 7 Sol Max findings (`r54-8-sol-rev`) plus `from_recording` initial-object inventory fix.
- **`54.9` (`68230b60`) — Deletion gates, final blind review, & doctests:** passed all **`25/25` §7.1–§7.3 deletion gates** (`0` matches, `rg` exit `1`); resolved all 9 findings (5 P1 + 4 P2) from `r54-final-astra` (`r54-final-sol` tripped a false-positive OpenAI `cyber_policy` filter after 431 tool calls); neutral Sol Max re-review `r54-final-fix-sol` passed 7/9 and caught 2 regressions, fixed directly (`state.regs.clear()` on query-less probe `MemSlice` snapshots in `ir-runtime/src/ir_eval_machine.rs`, `sync_pending()` before `checkpoint()`/`restore()` in `ir-protocol/src/transport/mod.rs`); added remaining §5.3 compile-fail doctests.
- **`54.10` (`ed6e94c0`) — Clippy & unfiltered test fixes:** cleared all workspace `clippy --workspace --all-targets -- -D warnings` lints; fixed `ValidateLinked` provenance wiring in `ir-analysis/src/discover.rs` / `ir-workbench/src/eval_status.rs`, V30 deserialization rejection test in `ir-cli/tests/eval.rs`, authenticated symbol scope union for GBA receipt `body.extents` in `ir-workbench/src/claim/receipts.rs`, and obsolete post-`fixture_failure` component resets in `ir-cli/tests/inspect.rs`.
- **Quiet-host certification (all PASS on `ed6e94c0`):** `check_solver_pin.sh` exit `0`; `check_workspace_policy.py` PASS; `clippy --locked --workspace --all-targets -- -D warnings` `0` workspace warnings; `25/25` deletion gates PASS; `doctests.txt` **`54 passed, 0 failed`** (`12` positive + `42` compile-fail across 9 crates); `workspace_test.txt` on `68230b60` recorded `3,441 passed, 7 failed, 35 ignored` (all 7 resolved in `ed6e94c0` and re-verified across `ed6e94c0_reverified_cli.txt`: `challenge 11/11`, `eval 86/86`, `inspect 56/56`, `runtime 25/25`, `workbench 17/17`, plus `doctests.txt 54/54`); `ir-linux-adapter --test attestation` **`1/1`**; `ir-mgba-adapter --test mgba_conformance` **`4/4`** (real `libmgba.so.0.11`, 0 skips); `ir-lean -- --ignored` **`17/17`** (`6+8+1+1+1`); `arch-x86 native_differential` **`1/1`**; `ir-fuzz` release (`256`, `0xdee95eed`) **`2+44` passed, `2` ignored**; 3-seed release `ir-index` (`0x1`, `0x5eed2121`, `0xdee95eed`) **`581` lib / `75` whole / `4` spec / `1` immut / `1+5` doc each**; `emerald_receipt` debug **`3/3`** (`97.91s`) and release **`3/3`** (`16.78s`); `x86_benchmarks` **`3/3`** (`2.79s`); `o32_fixture` **`3/3`** (`2.10s`); `real_emerald_regions` **`1/1`** (`2.85s`); `ir-cli --test mcp` release **`115/115`** (`0.53s`); Python suites **`95/95`** (`tools/trace` `17/17`, `contracts/runtime` `11/11`, `test_cert_round.py` `12/12`, `test_pseudo_scorecard.py` `7/7`, `test_workspace_policy.py` `48/48`).
- **Full-serial corpus parity & determinism (`cert_round.py --full-serial --jobs 12`, `23m31s`, B.1 wall `950.071 s`):** **`21/21` `j1 == j12` bit-identical V30 archives**, **`21/21` R53 V29 ↔ R54 V30 exact canonical inventory equality** (`0` lost/changed Exhaustive, `0` open→exhaustive, `0` lost MachineReturn PCs/counts, `0` changed failed/truncation), **`21/21` `cold == warm` bit-identical (`0` warm misses)**, **`4/4` `dyn_*` exact R53↔R54 parity + `j1 == j12` + `cold == warm` (`0` warm misses)**, **`4/4` live `trace-audit` v2 exact R53 match** (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open; `0` ambiguous, `0` discrepancies). Emerald exact anchors: `15,889` fns, `0` failed, `0` unmodeled, `721` open, `319` corr, `754` exh, `15,306` MR, `Task_MysteryGift` `37` targets (`5` at `bb133`). Repeated QIDX v13 builds on `emerald` bit-identical (`3bef95073b4db7e2...`, `99,329,670` B, magic `49 52 51 49 44 58 0d 00` / `IRQIDX\x0d\0`), `archive == qidx` JSON exact match on `--stats` and `--function Task_MysteryGift`, and both QIDX v12 and V29 archives rejected outright. See [PROFILE §56](PROFILE.md#56--round-54) for full tables.
- **Live IRPB v5 runtime & proof exercises (release binaries, zero guest source reads):**
  - Linux `ir-linux-adapter`: `dyn_medium` `probe` (`14` events, `complete: true`), `trace-audit` (`4` newly witnessed open, `0` ambiguous/discrepancies), `diverge` (`NoDivergence`, `14`/`14`), `dyn_{easy,medium,hard}` `diff-exec` clean boundary stops.
  - GBA `ir-mgba-adapter` (`libmgba.so.0.11`): Emerald `probe` + `trace-audit` (`ProcessDma3Requests+0x264 -> VBlankIntr+0x58`, `0` ambiguous/discrepancies), `diverge` positive (`keys_a=0, keys_b=1` → `WriteDelta` at `ReadKeys+0x16`) and negative (`0` vs `0`, `Inconclusive` at `StepLimit`), `diff-exec --force-entry` **`ExactMatch`** on both `Random` (`306` IR / `13` native steps, `328` B) and `SeedRng` (`56` IR / `8` native steps, `325` B).
  - Proof exercises: `proof_easy`, `proof_medium`, `proof_hard` `j1 == j12` bit-identical V30 archives; Challenge 3 (`proof_hard.elf`) live IRPB v5 `probe` + `trace-audit` (`normal`: `0x401606 -> [0x401310, 0x401330, 0x401350]`, `0x401695 -> [0x4014f0, 0x401500]`; `faulty`: detects `0x401606 -> 0x401370` & `0x4014c8 -> 0x401410`); `custom-ir-proof-propose-v2` rejects forged `trust`/`claim_closed` fields; Challenge 2 `proof lemma` reproduces `shared_channel_nonce_replay_matches` (`ExactSmtUnsat`, `Conditional`, exact `premise_id` `67ab3ed3cf5b11ef81d2a507c0a7cd5e9fd342dc8c887f44d7bfeb4ac27e8b81`) and `independent_draws_not_equal` (`AbstractCountermodel`, `Entropy`). Note: the original R53 `/tmp/r53-t1/` spec/contract JSONs were not retained on disk, so Challenges 1/2 binary `verify`/`compare` runs were not replayed verbatim beyond the `proof_easy`/`proof_medium` index/scaffold checks and `proof lemma` entropy exercises.

## Round 53 freeze and live certification

Frozen Rust commit on `master`: `5b53b15` (full SHA verified in `rust_head.txt` inside the evidence archive;
`"fix(r53-t3): require non-empty readonly image ranges in disjoint_from_rom"`),
completing **R52 Exam & Code-Quality Cleanups + Sound Emerald Breakthroughs (`SWI`, `agbcc` `bl` Switches, & Return-Token Audit)**
across Tracks 1–4 (`e67d652` Track 1 + Sol Max `r53-t1-rev` fixes, `112bca1` Track 2 `SWI` arch barrier,
`4ecae6b` Track 3 + Sol Max `r53-t3-rev` fixes, `63539c9` workspace clippy cleanup,
`9c91612` `real_bios_div_lifts_swi_as_arch_barrier` test update, `ed05f7c` / `7b68b60` / `5b53b15` non-GBA `evaluation.rs` parity fixes).
Release binaries built from `5b53b15`:
- `target/release/custom-ir`: `34ef7edc47eef3968da3d32961e0a98656330e989affd6a398c6cf8ff22a501d`
- `target/release/ir-linux-adapter`: `4aaf094ca858d22d7b1748f9c05d7ae84e0d76ed0e9f9f6235524d089c6df265`
- `target/release/ir-mgba-adapter`: `17f5ded712294f9842659989e7ab9fa8a99ba4de3a6d11b6e289eb1f9a8bb9e5`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). **Schema V29**, **QIDX v12**, and **IRPB v4** stayed strictly frozen:
all **`20/20` non-GBA baseline targets** and all **`4/4` non-reusable `dyn_*` targets**
remained **bit-for-bit identical** to R52 `de8bfcb` (and R51/R50). Zero new external
Cargo crates (`Cargo.lock` diff vs. R52 `de8bfcb`: **`0` lines**). Audited
`unsafe_code`: `forbid` in all 18 ordinary crates (`tools/check_workspace_policy.py` PASS).
Net delta vs. R52 `de8bfcb` (`de8bfcb..5b53b15`):
`38 files changed, 1712 insertions(+), 238 deletions(-)`.

Verified non-PE/non-ROM/non-ELF evidence archive:
`/home/dennis/.cache/custom_ir-round53-5b53b15-evidence.tar.gz`
(164,434 bytes; SHA-256
`703856a6a3b669a23b6feb16bc2a3f29ff14c62ec7dd4a736a487a5d42c0e77c`).
Fresh extraction passed `sha256sum -c SHA256SUMS` `44/44` OK, `0` PE/ROM/ELF/index files:
`cert_b_summary.{md,json}`, `dyn_summary.json`, `emerald_byte_audit.txt`,
`emerald_switches_audit.txt`, `release_sha256.txt`, `solver_pin.txt`,
`workspace_policy.txt`, `cargo_lock_diff.txt`, all certification logs, and Track 1
challenge JSONs under `challenges/`.

Summary of Round 53 outcomes (`de8bfcb..5b53b15`):
- **Track 1 — R52 exam seams & typed `ConditionalDispatch` (`e67d652`):**
  - Refused `target_w < lr_w` in `equiv/ram.rs::root_interwork` instead of truncating, added `Engine::new_with_residue` (`sp % align == residue` computed at 64 bits), and fixed the `room` wrap check (`entry + 7` matching `relational.rs:62`).
  - Replaced overloaded `Axiom::Pure` encoding for conditional dispatch with first-class `DispatchRestriction` and `Axiom::ConditionalDispatch` (wire tag `3`, full `Address` with `ContextId`, canonical sorted non-empty targets; rejected by pure equation `proof lemma`).
  - Added callee-body concrete replay (`replay_with_callees`, scoped `default_undef_flags` for axiom callees when `symbolic_undefined_flags` is true), `--ram ADDR:BYTES`, `--init-reg REG:HEX`, and `--private-stack REG:BYTES:ALIGN[:RESIDUE]`, plus threaded `undef_flags` into `inductive.rs` (`mod_bucket --houdini`).
  - Allowed authenticated intra-image executable cold-split extents (`.text.unlikely`, e.g. `validate_and_apply.cold` at `0x401040`) in `verify/export.rs::x86_program` with `.restrict_code(ranges)`.
  - Fixed 6 P1 + 5 P2 findings from Sol Max review `r53-t1-rev` (deferred P2: `--axioms` + `--replay` in `verify/cli.rs:307-308`, requiring undefined-flag replay values in counterexample JSON).
  - Final release-binary Track 1 exam results (archived under `challenges/`): `validate_and_apply` **`proved_equivalent`** (4-deep compositional v3 receipt proof); `validate_and_apply_buggy` **`counterexample`** (`ReplayedOriginalBodies`); `mod_bucket --houdini` **`inconclusive`** (honest `Postcondition from bb23` failure with full replay); `route_policy_v1 == route_policy_v2` **`Equivalent`** (composing `obf_score` v3 receipt + `--private-stack rsp:256:16:8`); `route_policy_v2_buggy` **`Divergent`** (`original_body_replay`); `check_session_access_buggy` **`Divergent`** (`ReplayedOriginalBodies`); `issue_challenge_pair` `SharedChannel` **`Equivalent`** (`premise_ids: ["67ab3ed3..."]`) and `Independent` **`Unknown`** (`reasons: ["Entropy"]`).
- **Track 2 — Emerald `SWI`/`SVC` lifting (`112bca1`, `9c91612`):** lifted ARM/Thumb `unarm::Ins::Svc { imm, .. }` in `arch-gba` as `Op::Barrier(BarrierReason::Arch(imm))` continuing to `pc + len` (preserving ARM predicates and leaving Thumb `0xde00` UDF unimplemented). Reduced Emerald unmodeled instructions from **`17` (`4,081` transitive callers) → `0` (`0` callers)**. Updated `check_queries::real_bios_div_has_a_reachable_trap` → `real_bios_div_lifts_swi_as_arch_barrier`.
- **Track 3 — Emerald CFG & switch closure (`4ecae6b`, `ed05f7c`, `7b68b60`, `5b53b15`):**
  - **Track 3.1 (`discover.rs`, `inspect*.rs`):** added optional authenticated-symbol-extent predicate `Tails::same_function` (wired only from ELF symbol extents, never raw ROMs). Bounded BFS `probe_interior_branch` (`MAX_INTERIOR_PROBE_WINDOWS = 32`) rewrites intra-function Thumb `bl` long-branches only when **every** path avoids reading incoming `lr`, follows `call.resume` after nested `bl`s (never stopping at arbitrary `mov lr, r3`), and reaches `pop {rN}; bx rN` epilogues that all prove `MachineReturn` on the grown graph; unverified rewrites trigger a clean `RecoverOutcome::RetryWithoutInterior` rebuild with zero orphan windows. Resolved all 3 findings (2 P1, 1 P2) from Sol Max review `r53-t3-rev`.
  - **Track 3.2 (`discover/targets/evaluation.rs`):** skipped evaluating load-address arithmetic when `ValueAnalysis` proves the address interval is disjoint from every range in a non-empty `ReadOnlyImage` (with overflow fail-closed `.all(...)` and `!self.image.ranges().is_empty()`), eliminating the `256 × 256` Cartesian-product budget exhaustion on `Task_MysteryGift`'s RAM struct-array load (`0x3005e10 + 40 * taskId`) while keeping all `20/20` non-GBA targets (including `c_sys_easy` and `sm64-default`) bit-for-bit identical to R52.
- **Track 4 — Conservative Emerald `frame/token.rs` audit (no unsound relaxations):**
  - `pointer_store_before_load` (`123` open sites, e.g. `ProcessDma3Requests` `0x8000ce8`): genuine `sp` escape to `REG_DMA3SAD` (`0x040000d4`) — kept rejected.
  - `branch_condition_before_load` (`101` open sites): **not** a `ReadMem` taint bug — every sampled site (`DoRecv` `0x800bc02`, `AnimateUnionRoomPlayerSpawn` `0x8019c72`, `AssembleGroup` `0x801a0aa`) is ARMv4T's unaligned `ldrh`/`ldrsh` `addr & 1` rotation/byte-select under `abi_entry_sp_alignment_seeded: false` (`DoRecv` immediately proves `MachineReturn` under `--assume-aligned-loads`) — kept rejected pending any explicit entry-SP alignment contract.
  - `conditional_link_bit` (`61` open sites, e.g. `GameCubeMultiBoot_Hash` `0x82ded82`): honest ARMv4T non-interworking `pop {r4, pc}` contract — kept `Open(ConditionalLinkBit)`.
- **Emerald R52 `de8bfcb` → R53 `5b53b15` delta & 100% machine-byte audit:**
  - Unmodeled functions: `17` (`4,081` callers) → **`0` (`0` callers)**.
  - Closed (`Exhaustive`) indirect sites: `708` → **`754`** (**`+46`**, including `Task_MysteryGift` 37 targets, `Task_TryBecomeLinkLeader` 25, `AbilityBattleEffects` 20+8+8+4, `Task_RunUnionRoom` 56, `DoTradeAnim_Cable` 57, `DoTradeAnim_Wireless` 59, `Task_DoAppeals` 59, `BattleTv_SetDataBasedOnString` 64, and eight `Set*MonData` 51-case switches).
  - Open indirect sites: `765` → **`721`** (**`-44`**); `Corroborated`: `318` → **`319`** (`+1`).
  - `MachineReturn`: `15,282` → **`15,306`** (**`+24`**).
  - Function set: `15,913` → `15,889` (`28` bogus interior `sub_1_*` orphans eliminated, `4` interior entries newly surfaced inside newly opened switch arms exceeding the `32`-window probe cap).
  - Strict monotonicity: **`0` lost `Exhaustive`, `0` changed `Exhaustive`, `0` lost `MachineReturn` PCs, `0` lost `MachineReturn` counts**.
  - 100% machine-byte audit: **`24/24` gained `MachineReturn`s `[OK]`** (all `pop {r0/r1}; bx r0/r1`), **`46/46` newly `Exhaustive` switches `[OK]`** (all `[4687] mov pc, r0`).
- **Quiet-host certification (all PASS on `5b53b15`):** `check_solver_pin.sh` exit `0`; `check_workspace_policy.py` PASS; `clippy --locked --workspace --all-targets -- -D warnings` `0` workspace warnings; `fast_gate.sh` PASS; `cargo test --locked --workspace --no-fail-fast`: **`3,344 passed, 0 failed, 35 ignored`** (after updating `check_queries::real_bios_div_lifts_swi_as_arch_barrier`, passing `1/1` in `0.37s`); `ir-sat --doc` **`16/16` + `1/1`**; `ir-lean -- --ignored` **`17/17`**; `arch-x86 native_differential` **`1/1`**; `ir-fuzz` release (`256`, `0xdee95eed`) **`44 passed, 2 ignored`**; 3-seed `ir-index` (`0x1`, `0x5eed2121`, `0xdee95eed`) **`226/226` each**; `emerald_receipt` debug **`3/3`** (`99.11s`) and release **`3/3`** (`16.85s`); `x86_benchmarks` **`3/3`** (`2.80s`, `IR_BENCHMARKS_DIR=/home/dennis/Desktop/Coding/ir_benchmarks`); `real_emerald_regions` **`1/1`**; `o32_fixture` **`3/3`** (`2.08s`); `ir-cli --test mcp` release **`113/113`** (`0.53s`); Python suites: `tools/trace` **`17/17`**, `tools/test_*.py` **`57/57`**. Note: `damage_alignment` from the handoff checklist remains absent from `crates/` and `tools/`. `run_cert_round.py` (`16m09s`, B.1 wall **`350.013 s`**): **`21/21` `j1/j4 == j12` deterministic**, **`20/20` non-GBA baseline targets byte-identical to R52 `de8bfcb`**, **`0` warm misses across `21/21`**, **`4/4` `trace-audit` v2 clean** (`0` ambiguous, `0` discrepancies), **`4/4` non-reusable `dyn_*` byte-identical to R52/R51/R50** (`cold == warm`). See [PROFILE §55](PROFILE.md#55--round-53) for full tables.
- **Deferred / Round 54 candidates:** (1) `--axioms` + `--replay` in `crates/ir-cli/src/verify/cli.rs:307-308` (needs undefined-flag replay values in counterexample JSON). (2) Separate explicit entry-SP alignment contract (distinct from `--assume-aligned-loads`) to cleanly resolve the `101` ARMv4T `ldrh`/`ldrsh` `addr & 1` `branch_condition_before_load` rejections without weakening `abi_entry_sp_alignment_seeded: false`. (3) Raising or making adaptive `MAX_INTERIOR_PROBE_WINDOWS` for the handful of giant `agbcc` functions (`HandleTurnActionSelectionState`, `DoBattlerEndTurnEffects`, `BattleStringExpandPlaceholders`, `ItemBattleEffects`, `PokemonUseItemEffects`).

## Round 52 freeze and live certification

Frozen Rust commit on `master`: `de8bfcb0ab598c6a235ad5edaf30be9314e740aa`
(`"fix(ir-sat): enforce ConditionalDispatch target-set guard on symbolic paths"`),
completing **Closing the 4 Exam Seams & Passing All 4 Black-Box Proof Challenges End-to-End**
across Tracks 1–5 (`14dee1f` Tracks 1–4, `361d818` 13 Sol Max review fixes [9 P1, 4 P2],
`1ce3ff9` GBA `root_interwork` bitwidth widening, `3369689` workspace clippy cleanup,
`de8bfcb` `ConditionalDispatch` symbolic target-set guard fix + regression test).
Release binaries built from `de8bfcb`:
- `target/release/custom-ir`: `41544a39f2c8b942dfc728f99d697559cdec0bffb68a00b6f1935207548d6cfa`
- `target/release/ir-linux-adapter`: `9058fc3aabc5baabb7a23e3cbc913eb21f2c06fcfa4cb5bf2030ce9c11f6ba23`
- `target/release/ir-mgba-adapter`: `560fe8c672646d3cd236f2ede1f9f9510e9b2c886ea6ae821751e1b2efdcbaa5`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). **Schema V29**, **QIDX v12**, and **IRPB v4** stayed strictly frozen
(byte-identical to R51 `9cc7045` and R50 `a65ab79` on all 21 baseline targets and all 4
non-reusable `dyn_*` targets). Zero new external Cargo crates (`Cargo.lock`
diff vs. R51 `9cc7045`: **`0` lines**). Audited `unsafe_code`: `forbid` in all
18 ordinary crates (`tools/check_workspace_policy.py` PASS).
Net delta vs. R51 `9cc7045` (`9cc7045..de8bfcb`):
`31 files changed, 2298 insertions(+), 255 deletions(-)`.

Verified non-PE/non-ROM/non-ELF evidence archive:
`/home/dennis/.cache/custom_ir-round52-de8bfcb-evidence.tar.gz`
(165,730 bytes; SHA-256
`007ed1d70a6f03d66cdec540ab2691a2182117db12804a8322bca3949d6b51cd`).
Fresh extraction passed `sha256sum -c SHA256SUMS` `62/62` OK, `0` PE/ROM/ELF files:
`cert_b_summary.{md,json}`, `dyn_summary.json`, `release_sha256.txt`, `solver_pin.txt`,
`workspace_policy.txt`, `cargo_lock_diff.txt`, all certification logs, and Track 5
challenge JSONs under `challenges/`.

Summary of Round 52 outcomes (`9cc7045..de8bfcb`):
- **Track 1 — x86-64 ELF64 `verify` (`spec/exact.rs`, `native.rs`, `native/host.rs`, `inductive.rs`, `stack.rs`):** added sound symbolic handling of `arch_x86::UNDEFINED_FLAGS` (`Op::ReadInput(0, Width::B16)`) gated behind explicit `Contract::symbolic_undefined_flags: bool` (enabled only for `X86SysVElf64 | X86Win64Pe32Plus`), unlocking `contract.loops` and `--guarded-return` postconditions on GCC-compiled x86-64 ELF64 functions; inductive verification fails closed when undefined-flag replay values are unavailable.
- **Track 2 — GBA `agbcc` `pop {r1}; bx r1` epilogue (`receipt/bind/ram.rs`, `equiv/ram.rs`):** widened `gba_return_encoding` to admit Thumb `bx r0..r7` (excluding `bx r8..r13` and `bx pc` `0x4778`) and enforced `RamPlan::root_interwork` LR/mode/SP checks (with 64-bit vs. 32-bit `expected_pc` widening in `1ce3ff9`), while leaving `arch_gba::is_return_encoding` untouched so V29 `emerald` index bytes stay unchanged.
- **Track 3 — ELF64 `elf_basis` for `proof frame` (`ir-analysis/src/elf.rs`, `ir-sat/src/receipt/frame/preservation.rs`, `ir-cli/src/elf.rs`, `ir-cli/src/proof.rs`):** added zero-dependency ELF64 LE x86-64 `PT_LOAD`/`PT_GNU_RELRO`/`PT_DYNAMIC` validation (`writable` left empty whenever `elf.has_dynamic` is true), switched `proof.rs::run_frame` and `verify/export.rs::x86_program` to `admitted_elf_decode`, and extended `proof frame` + MCP schema to accept `pe` or `elf`.
- **Track 4 — Binary call-site `Axiom` / `ConditionalDispatch` + single-snapshot `inspect --receipts` (`spec/axioms.rs`, `spec/exact.rs`, `ir-cli/src/proof.rs`, `compare.rs`, `inspect/`):** added `SiteAxiomPlan`, `SiteAxiom::{Pure, Entropy, ConditionalDispatch}`, and `AxiomVerdict` (strictly separated from `Verdict` so conditional proofs cannot masquerade as `Closed`), wired `--axioms` / `--left-axioms` / `--right-axioms` into `verify`, `compare`, and MCP schemas, and refactored `inspect --receipts` to reuse the already-loaded image snapshot.
- **Sol Max review (`r52-rev-sol`, `361d818`) + live audit fix (`de8bfcb`):** resolved all 13 review findings (`9` P1, `4` P2): `DispatchReturn` return context/PC/SP/stack-token checks, `site_addr.pc == declared_dispatch_site` + `LiftedCall::resume`, fresh unconstrained high bits on narrow `Pure`/`Entropy` results, `Stream`-keyed entropy ordinals with `SharedChannel` width checks, sealing `contract.calls.premises()`, canonical 48-bit return token `0x409000` in `compare_with_axioms_cli`, `root_interwork`, `admitted_elf_decode` + `PT_DYNAMIC` guard, `Contract::symbolic_undefined_flags`, pre-output `postcondition` validation, inductive fail-closed guard, explicit `compare_mode: bool`, and preallocated nullary `Pure` constants. Follow-up live testing on `proof_hard.elf` then caught and fixed a real P1 defect in `ConditionalDispatch`: asserting `state.path => (target ∈ targets)` via `Engine::dispatch_guards` (`de8bfcb`) so symbolic vtable/hook tables are properly restricted instead of failing with `unsupported symbolic path under axioms` (with new regression test `conditional_dispatch_restricts_symbolic_target_and_catches_faulty`).
- **Track 5 — Black-box exam results (zero guest source reads):**
  - **Challenge 1 (`proof_easy.elf` + `.stripped.elf`):** `clamp_id` (unstripped + stripped) `proved_equivalent` (`ExactSatDrat`, `Total`); `mod_bucket` `proved_equivalent` (`ExactSmtUnsat`, `Total`, exact `urem` over `m ∈ [4,16], x ∈ [0,1030]`); `update_stats` `proved_equivalent` (`ExactSmtUnsat`, `Total`, header preservation).
  - **Challenge 2 (`proof_medium.elf`):** `obf_score` `proved_equivalent` (`ExactSatDrat`, `Total`); `check_session_access` self-`compare` with pure UF `mix_sha256_block` `Equivalent` (`Conditional`, `premise_ids: ["eb9d4e58f037be973465140f941dc3f3ae14058529c1115cf9d50d291915e5c3"]`); `check_session_access` vs. `check_session_access_buggy` surfaced exact backdoor `rcx = 0x80000003, rdx = 0x0` (`AbstractCountermodel`, `OpaqueExternal`); `issue_challenge_pair` (`Independent`) returned `AbstractCountermodel` (`reasons: ["Entropy"]`).
  - **Challenge 3 (`proof_hard.elf`):** `record_telemetry`, `ClampHandler::step`, `RotateHandler::step`, `ToggleHandler::step`, `hook_clamp`, and `hook_xor` all `proved_equivalent` (`ExactSmtUnsat`, `Total`); `FaultyHandler::step` caught as `counterexample` (`rdx = 0xb16b`, `*arena_magic: 1 -> 0`). Composing `record_telemetry`'s v3 receipt with `ConditionalDispatch` over **symbolic** tables proved `run_step` (`handlers_ok`: `proved_equivalent`, `Conditional`, `ExactSmtUnsat`, `Total`, `premise_ids: ["f5079256..."]`) and `run_masked_hook` (`hooks_ok`: `proved_equivalent`, `Conditional`, `ExactSmtUnsat`, `Total`, `premise_ids: ["32442ffd..."]`, inverting XOR mask automatically), while `run_step` with `handlers_faulty` caught `FaultyHandler::step` (`dispatched_target: "0x401370"`, `r2: "0xb16b"`, `r7: "0x3"`, `witness_provenance: "Abstract"`).
  - **Challenge 4 (Emerald `agbcc` vs. GCC 15 `emerald_modern`):** `SanitizeItemId` `agbcc` v3 receipt (`proved_equivalent`, `ExactSmtUnsat`, `Total`), `inspect --receipts` single-snapshot output, and cross-compiler `compare` **`Equivalent`**; **`GetItemHoldEffect`** `agbcc` v3 receipt (composing `SanitizeItemId`: `proved_equivalent`, `ExactSmtUnsat`, `Total`) and cross-compiler `compare` (**`Equivalent`**, verified with `root_interwork` active).
- **Quiet-host certification (all PASS on `de8bfcb`):** `check_solver_pin.sh` exit `0`; `check_workspace_policy.py` PASS (`43/43`); `clippy --locked --workspace --all-targets -- -D warnings` `0` workspace warnings; `fast_gate.sh` PASS; `cargo test --locked --workspace --no-fail-fast`: **`3,336 passed, 0 failed, 35 ignored`** (`+7` vs. R51); `ir-sat --doc` **`16/16`**; `ir-lean -- --ignored` **`17/17`** (`6+8+1+1+1`); `arch-x86 native_differential` **`1/1`**; `ir-fuzz` release (`256`, `0xdee95eed`) **`44 passed, 2 ignored`**; 3-seed `ir-index` (`0x1`, `0x5eed2121`, `0xdee95eed`) **`226/226` each** (`0.08s`); `emerald_receipt` debug **`3/3`** (`99.10s`) and release **`3/3`** (`16.61s`); `x86_benchmarks` **`3/3`** (`3.08s`); `real_emerald_regions` **`1/1`** (`2.91s`); `o32_fixture` **`3/3`** (`2.04s`); `ir-cli --test mcp` release **`113/113`** (`0.53s`); Python suites: `contracts/runtime` `10/10`, `test_cert_round.py` `7/7`, `test_pseudo_scorecard.py` `7/7`, `test_workspace_policy.py` `43/43`, `tools/trace` `17/17`. `cert_round.py --jobs 12` fast mode (`15m18s`, B.1 wall `354.867 s`): **`21/21` baseline targets byte-identical to R51 `9cc7045` (and R50 `a65ab79`)**, `0` warm misses, `0` soundness deltas, **`4/4` `trace-audit` v2 clean**; **`4/4` non-reusable `dyn_*` byte-identical to R51/R50** (`dyn_easy` `2e6ddc2e4e40`, `dyn_medium` `aa3304f5fbbf`, `dyn_hard` `f7d399f2c116`, `dyn_medium.stripped` `75df57275209`; reusable `cold == warm` internal parity). See [PROFILE §54](PROFILE.md#54--round-52) for full tables.
- **Honest limits / Round 53 candidates:** (1) `validate_and_apply` (`0x4012b0`) jumps to GCC cold block `validate_and_apply.cold` (`0x401040` in `.text.unlikely`), outside `image.extent(at)` (`unmapped machine window`). (2) `compare_with_axioms_cli` does not yet attach real callee bodies for concrete `ReplayedCounterexample` replay, map pointer RAM regions for `SharedChannel`, or handle SysV `entry_rsp % 16 == 8` alignment under `--private-stack rsp:64:8`. (3) Inductive `--houdini` verification on `mod_bucket` fails closed with `undefined-flag replay values unavailable`. (4) Minor cleanups flagged during R52 audit: refuse (instead of truncate) `target_w < lr_w` in `equiv/ram.rs` `root_interwork`, and give `ConditionalDispatch` its own typed premise variant rather than reusing `Axiom::Pure`.

## Round 51 freeze and live certification

Frozen Rust commit on `master`: `9cc70459ac82d511a7ce2c1788a8c5495f932c61`
(`"r51 track 0 fix: bounded-retry flock with explicit Drop unlock (passes mutation_21 and concurrency test)"`),
completing **Agentic Proof Workbench (Z3a), Interactive Dynamic Loop (Z1) & Black-Box Compositional Proof Challenges**
across Tracks 0–3 (`a845196` Track 0, `08b23cf` Track 1, `b06243c` Track 2,
`b545e3c` Track 1 Sol Max review fixes, `9833a36` Track 2 Sol Max review fixes,
`31baabd` workspace clippy cleanup, `9cc7045` Track 0 bounded-retry `flock` fix).
Release binaries built from `9cc7045`:
- `target/release/custom-ir`: `7b98bf028cbeccdfeeced40bcd33fb724f0117a7fa430fa38f6fd201c0cdd0ed`
- `target/release/ir-linux-adapter`: `44398d5ae13a884c4770a937399f778bd9fd9836ccb71fc28afff3dd11688d35`
- `target/release/ir-mgba-adapter`: `1ecffbfb01dd3c05984e209a0e0d3a5146ef4002c6c6cef835504e537f2f5e7c`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). **Schema V29** (`CURRENT_SCHEMA_VERSION = 29`), **QIDX v12**
(`IRQIDX\x0c\0`), and **IRPB v4** (`VERSION = 4`) stayed strictly frozen
(byte-identical to R50 `a65ab79` on all 21 baseline targets and all 4
non-reusable `dyn_*` targets). Zero new external Cargo crates (`Cargo.lock`
diff vs. R50 `a65ab79`: **`0` lines**). Audited `unsafe_code`: `forbid` in all
18 ordinary crates (`tools/check_workspace_policy.py` PASS).
Net delta vs. R50 docs freeze (`1695e3f..9cc7045`, same diff as `a65ab79..9cc7045` on code):
`28 files changed, 2,987 insertions(+), 118 deletions(-)` (vs. `a65ab79`).

Verified non-PE/non-ROM/non-ELF evidence archive:
`/home/dennis/.cache/custom_ir-round51-9cc7045-evidence.tar.gz`
(138,168 bytes; SHA-256
`64603a4fb9dd3bd1159f9f27b1205e55df734cf60f572b2c6699e6c517de425c`).
37 tar entries (34 checksummed files plus directory entries and `sha256sums.txt`;
fresh extraction passed `sha256sum -c sha256sums.txt` `34/34` OK, `0` PE/ROM/ELF
files): `cert_b_summary.md`, `release_sha256.txt`, `r50_baseline_sha256.txt`,
`solver_pin.txt`, `workspace_policy.txt`, all certification logs, and 9 Track 3
challenge output artifacts under `challenges/`.

Summary of Round 51 outcomes (`1695e3f..9cc7045`):
- **Track 0 — Receipt store locking (`ir-sat/src/receipt/admit.rs`):** replaced blocking `lock()`/`lock_shared()` with bounded-retry `try_lock()`/`try_lock_shared()` (2 s budget, 1–5 ms backoff) and wrapped the lock file in `LockGuard(File)` with explicit `unlock()` on `Drop` so early `Store::open` errors and scope exits release the OFD immediately without hanging same-thread lock tests. Eliminated the R50 `WouldBlock` flake (`store_unlocks_explicitly_and_handles_concurrent_readers_and_subprocesses` and `mutation_21_untrusted_io` both green; `0` failures in workspace suite).
- **Track 1 — Agentic Proof Workbench (Z3a) + Sol Max review (`r51-rev1-sol`, `b545e3c`):** added `custom-ir proof <lemma|frame|propose|compare>` and thin MCP shims (`proof_lemma`, `proof_frame`, `proof_propose`, `proof_compare`); x86-64 ELF64 `verify --scaffold-contract` / `--entry` / `--callee-summary` / `--proof-dir` / `--guarded-return` with ABI-driven contract routing; GBA paired ELF/ROM `compare` (`--{left,right}-{gba-elf,gba-rom,mode}`) with honest `ReplayedCounterexample` vs. `AbstractCountermodel` provenance; and opt-in `inspect --receipts DIR` (refuses `--pseudo-strict`, `--index-out`, `--export-ir`). Sol Max review (`0` P0, `5` P1, `9` P2) caught and drove fixes for SHA-256 `conditional_dispatch` premise-ID binding, `AdditionalAxiom::Injective` descriptor indexing, independent node relifting in `proof frame`, PC-grouped `observed_targets` in `proof propose`, exit code `2` preservation in `proof compare`, `gba_return_encoding` mirror in `ir-sat/src/receipt/bind/ram.rs`, early-failure `LockGuard`, removing generic `Unknown -> AbstractCountermodel` tagging, and canonical `mxcsr=false` receipt notes.
- **Track 2 — Persistent interactive MCP runtime sessions (Z1) + Sol Max review (`r51-rev2-sol`, `9833a36`):** added `crates/ir-cli/src/runtime/session.rs` (`SessionManager`, `MAX_SESSIONS = 4`) over unchanged **IRPB v4** with MCP tools `runtime_session_{start,inspect,control,diff_exec,diverge,close,extract_observations}` bridging runtime observations directly to `UntrustedProposal`. Sol Max review (`1` P0, `8` P1, `5` P2) caught and drove fixes for `#[serde(flatten)]` + `deny_unknown_fields` on `ControlRequest` (replaced with `control_json`), per-operation `DeadlineIo` refresh via `TransportMachine::streams_mut`, real `AdapterProcess::close_and_reap` reporting, fatal-error reaping while retaining observation history, `cap >= 256` validation, removing request-supplied `adapter`/`savestate` paths, `install_transfer_probe` preserving `(kind, context, addr)`, non-Unix stub, `pub fn Arch::register_width`, ISA-validated register IDs, and Thumb/ARM bit-0 normalization for GBA `sentinel_lr`.
- **Track 3 — Strict black-box challenges (zero source reads):**
  - **Challenge 1 (`proof_easy.elf` + `.stripped.elf`):** `j1 == j12 == warm` byte-identical (unstripped + stripped); `scaffold-contract` and `pseudo` surfaced `validate_and_apply_buggy` overflow (`mod_bucket(c, nbuckets) + ((c + 1) >> 10)` -> `16` at `id = 0x3ff, nbuckets = 16`); `--pseudo-strict --receipts` cleanly refused.
  - **Challenge 2 (`proof_medium.elf`):** `j1 == j12 == warm` byte-identical; `pseudo` surfaced `check_session_access_buggy` backdoor (`ecx == 0x80000003 && rdx == 0 -> 3`), `obf_score` MBA, and `route_policy_v2_buggy` off-by-one. `proof lemma` proved `session_token_deterministic` and `shared_channel_nonce_replay_matches` (`ExactSmtUnsat`, `Conditional`), and refuted `independent_draws_not_equal` as `AbstractCountermodel` (`reasons: ["Entropy"]`, `witness_provenance: "Abstract"`, `{"v0": "1", "v1": "0"}`).
  - **Challenge 3 (`proof_hard.elf`):** `j1 == j12 == warm` byte-identical; static `--indirect-sites` surfaced `0x401606` (`Corroborated`) and `0x401695` (`Open`). Live persistent MCP session (`install_transfer_probe`, `continue_to_exit`, `extract_observations`, `close` with `closed: true`, `reaped: true`) observed `0x401606 -> [0x401310, 0x401330, 0x401350]` (normal) and `+ 0x401370` (`--faulty`), plus `0x401695 -> [0x4014f0, 0x401500]`; `UntrustedProposal` fed into `proof lemma` proved `normal_run_safe_dispatch_closure` as `Conditional` / `ExactSmtUnsat` with both SHA-256 `bound_id` `conditional_dispatch` premises preserved.
  - **Challenge 4 (Emerald `agbcc` vs. GCC 15 `emerald_modern`):** cross-compiler `compare --left-gba-elf agbcc --right-gba-elf gcc15` **proved `SanitizeItemId` `Equivalent` (`complete_paths`)**; `verify --demo SanitizeItemId --real pokeemerald` proved `proved_equivalent` (`Total`, `Closed`, `ExactSmtUnsat`, `root=4652be209a6451cf73b39a040d86e74ba7e3764146c9d1a5a062f8f703614f70`); `inspect --receipts` emitted `// 0x80d745c/ctx1 [Proved (Closed)] root=4652be209a6451cf73b39a040d86e74ba7e3764146c9d1a5a062f8f703614f70`; `emerald_modern` caught the caller-saved register convention delta as `ReplayedOriginalBodies`; `GetItemHoldEffect` honestly refused with `OpenControl`.
- **Quiet-host certification (all PASS on `9cc7045`):** `check_solver_pin.sh` exit `0`; `check_workspace_policy.py` PASS; `clippy --locked --workspace --all-targets -- -D warnings` `0` warnings; `fast_gate.sh` PASS; `cargo test --locked --workspace --no-fail-fast`: **`3,329 passed, 0 failed, 35 ignored`** (includes `damage_alignment` and `o32_fixture`); `ir-sat --doc` **`16/16` compile-fail + `1/1` positive**; `ir-lean -- --ignored` **`17/17`** (`6+8+1+1+1`); `arch-x86 native_differential` **`1/1`** (`9.18s`); `ir-fuzz` release (`256`, `0xdee95eed`) **`46/46`** (`2` ignored, `9.14s`); 3-seed `ir-index` (`0x1`, `0x5eed2121`, `0xdee95eed`) **`226/226` each** (`0.08s`); `emerald_receipt` debug **`3/3`** (`99.47s`) and release **`3/3`** (`16.68s`); `x86_benchmarks` **`3/3`** (`2.75s`); `real_emerald_regions` **`1/1`** (`2.90s`); `ir-cli --test mcp` release **`113/113`** (`0.51s`); Python suites: `contracts/runtime` `10/10`, `test_cert_round.py` `7/7`, `test_pseudo_scorecard.py` `7/7`, `test_workspace_policy.py` `43/43`, `tools/trace` `17/17`. `cert_round.py --jobs 12` fast mode (`15m35s`, B.1 wall `361.248 s`): **`21/21` baseline targets byte-identical to R50 `a65ab79`**, `0` warm misses, `0` soundness deltas, **`4/4` `trace-audit` v2 clean**; **`4/4` non-reusable `dyn_*` byte-identical to R50 `a65ab79`** (`dyn_easy` `2e6ddc2e4e40`, `dyn_medium` `aa3304f5fbbf`, `dyn_hard` `f7d399f2c116`, `dyn_medium.stripped` `75df57275209`; reusable `dyn_*` are `j1 == j12 == warm` internally, with revision digest in metadata). See [PROFILE §53](PROFILE.md#53--round-51) for full tables.
- **Honest limits / Round 52 candidates:** (1) `stack_obligation` does not yet prune strictly dead `abi.status_input` (`read_input[0, bv16]`) emitted by x86-64 `xor eax, eax` / `test`, so `spec::exact` replay refuses GCC-compiled x86-64 leaves with `unconfigured input 0`. (2) `gba_return_encoding` covers `bx lr` / `mov pc, lr` / `pop {..., pc}`, not `agbcc`'s `pop {r1}; bx r1` epilogue (`0x4708`) seen in `GetItemHoldEffect` (honestly refused with `OpenControl`). (3) `proof frame` currently supports Win64 PE32+ only (`pe_basis`), not ELF64. (4) `inspect --receipts` re-reads the image path after `pseudo` rendering (notes canonical `mxcsr=false` lift explicitly); unifying to a single snapshot read is a small cleanup.

## Round 50 freeze and live certification

Frozen Rust commit on `master`: `a65ab794e0fd0b04b4ad8f68d9f42215403393e5`
(`"r50 phase 8 fix: resolve all 15 checkpoint #2 dual-review findings"`),
completing **Track Y — Unified Compositional Executable-Receipt Calculus** across
Phases 0–8 (`e3e6fea` P0, `d733293` P1, `3ac3386` P2, `ebb6259` P3, `5d0b043`
P4, `8d953ea` P5, `b285693` P5 dual-review fixes, `727f718` P6, `7b88986` P7,
`880f3f9` P8 deletion gate, `a65ab79` P8 dual-review fixes).
Release binaries built from `a65ab79`:
- `target/release/custom-ir`: `bedaedeac422ecb983cf4388c7d211f36cdae97b8487611e81f3b48db842b43a`
- `target/release/ir-linux-adapter`: `dc8122af1e3c950dea34738330077741e2dd8fd2f872bf934b256f1bbbb66095`
- `target/release/ir-mgba-adapter`: `40525f17e97f229288478a3cd4d22abb3f685cd51bea2efb6c856eb54a4fc988`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). **Schema V29** (`CURRENT_SCHEMA_VERSION = 29`), **QIDX v12**
(`IRQIDX\x0c\0`), and **IRPB v4** (`VERSION = 4`) stayed strictly frozen
(byte-identical to R49 `364a40f` on all 25 certified targets). New receipt
formats shipped with a clean cutover and zero legacy shims:
`custom-ir-receipts-v3`, `custom-ir-proof-dag-v3`, `custom-ir-verify-v3`.
`Cargo.lock` retains **184/184 identical external packages** (only the
permitted internal edge `ir-index -> ir-sat` was added, plus `sat-testkit`
promoted to normal dep in `ir-sat`). Audited `unsafe_code`: `forbid` in all 18
ordinary crates (`tools/check_workspace_policy.py` PASS).
Net delta vs. R49 docs freeze (`f4750bf..a65ab79`):
`216 files changed, 23,829 insertions(+), 11,645 deletions(-)` (Phase 8 alone
deleted **`5,730` lines** across 92 files: **`-5,151` net LOC**).

Verified non-PE/non-ROM/non-ELF evidence archive:
`/home/dennis/.cache/custom_ir-round50-a65ab79-evidence.tar.gz`
(9,303,277 bytes; SHA-256
`2f3ab97521bc941a101978e7eecf1613982f81ba50aec01e43f2d8a73c0c0065`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
35 files (15 non-PE `j1` V29 indexes — 11 baseline + `dyn_{easy,medium,hard,medium.stripped}.index` —
`cert_b_summary.{md,json}`, `deletion_inventory.txt`, all 15 certification
`.log`/`.txt` files under `logs/`, and `sha256sums.txt`; `0` PE files, ROMs, or
ELF binaries).

Summary of Round 50 outcomes (`f4750bf..a65ab79`):
- **Single checked authority (`ir_sat::receipt`) replacing all six legacy summary mechanisms:** unforgeable `Key<K>`, `Checked<K, T>`, `Evidence<T>`, `Declared`, `Application`, `Preservation`, `ReplayedRun`, `ReplayedCounterexample`, and sealed `Host` (zero public constructors, zero `Deserialize`, zero `Default`; `16/16` `ir-sat` compile-fail doctests including all `14/14` Track Y receipt compile-fails). Three independent axes preserved (judgment / proof method / use); mixed-method DAGs retain every leaf method; `Sample` can never promote to proof; `AbstractCountermodel` cannot convert to `ReplayedCounterexample`.
- **Phases 0–3 — Oracles, v3 package, nested replay, shared-RAM transitions & frames:** extracted streaming SHA-256 to `arch-common/src/sha256.rs`; added `arch-common::call`, `ir-analysis::receipt::{subject,effect,predicate,encode,wire,replay}`, `ir-analysis/src/pe.rs`, and `ir-sat::receipt::{admit,evidence,host,obligation,replay,transition,frame,bind,environment,interface,stack}`. Reader-side proof reconstruction verified across all 4 exact methods (`ExactSatDrat`, `ExactSmtUnsat`, `ExactExhaustive`, `ExactInductive`) and 22 adversarial mutations. Nested `ir_eval::Machine` original-body replay enforces x86-64/GBA/MIPS O32 boundaries and ordered replies. Shared byte-addressed RAM passed `26/26` §7.4 memory/aliasing cases, killed `9/9` deliberate mutants, and passed `16/16` §7.5 guard/nesting/control cases.
- **Phases 4–5 — `verify`, `check`, `path`, `dep`, `why`, `mcp` cutovers:** deleted `Composition`, `compose`, `call_windows`, `Source::write`/`write_guarded`, `spec/guarded.rs`, `GuardedCalls`, `ValidatedSummaries`, `ReceiptUse`, `project_receipts`, synthetic divisor seeding, and receipt-specific ignored-`Havoc`. Unified `verify` onto `custom-ir-receipts-v3`/`proof-dag-v3`/`verify-v3`, `check`/`path`/`dep`/`why`/`mcp` onto `receipt::PathPlan`, and surfaced typed `Refusal`, `Conditional` premises, proof-DAG leaf methods, and witness provenance cleanly across CLI and MCP (exact CLI == MCP JSON parity).
- **Phase 6 — `equiv::ram`, relational `compare`, and `theorem`:** deleted `calls: None` in relational comparison, `CallContract`/`OpaqueCalls`, and old theorem abstraction declarations; added side-specific checked plans (`--left-receipts`/`--right-receipts`, including PE), typed environmental axioms (`PureSymbol`, `EntropySource`, `ExternalTransition`, manual-only conditional `Injective`), dynamic entropy occurrence ordinals, coupled channels, and transitive cut-state write freshening.
- **Phase 7 — Narrow static `codeptr` frame consumer:** added `ir-index -> ir-sat`, `CheckedFrames`, `flow/preservation.rs`, opaque authenticated PE `SeparationBasis`, and verified factory/provider return boundaries. Paired §7.8 installed-return oracle passed `18/18` targeted cases (all 12 adversarial variants, `0` oracle counterexamples). Live PE32+ Win64 bounded-writer crossing (`0x401000` call `0x401012->0x401100` resume `0x401017`, dispatch `0x401021->0x4011a0`) discharged `InterveningCallClobber -> Corroborated` with `observed_vptr_stability = false`; 1-byte overlap rejected with `Overlap`, SysV rejected with `AbiMismatch`, and `PersistV29` explicitly refused.
- **Phase 8 — Deletion gate & two blind dual reviews (`Astra high` + `Sol Max`):** `logs/deletion_inventory.log` confirms **`0` matches** across the entire workspace for `VerifiedSummary`, `BoundSummaries`, `BoundSummary`, `ValidatedSummaries`, `GuardedCalls`, `GuardedReturnBound`, `receipt_projection`, `assumed_guarded_calls`, `write_guarded`, `struct Composition`, `fn call_windows`, `fn project_receipts`, and `enum ReceiptUse`. Project v1 accepts typed v3 package references and rejects legacy `facts/summaries.jsonl`. Checkpoint #1 (`r50-rev5-astra` + `r50-rev5-sol-b`) caught **24 verified findings** (all fixed in `b285693`); Checkpoint #2 (`r50-rev8-astra` + `r50-rev8-sol-b`) caught **15 verified findings** (all fixed in `a65ab79`, with representable unconditional V29 body replacement conservatively rejected).
- **Quiet-host certification & multi-ISA demonstrations (§7.9 A–E):** `check_solver_pin.sh` exit `0`; `check_workspace_policy.py` PASS; `clippy --locked --workspace --all-targets -- -D warnings` `0` errors / `0` workspace warnings; `fast_gate.sh` PASS; Python suites (`contracts/runtime` `10/10`, `test_cert_round.py` `7/7`, `test_pseudo_scorecard.py` `7/7`, `test_workspace_policy.py` `43/43`, `tools/trace` `17/17`); `ir-lean -- --ignored` `17/17`; `arch-x86 native_differential` `1/1` (`9.28s`); `ir-fuzz` release (`256`, `0xdee95eed`) `46/46` (`2` z3-ignored, `9.22s`); 3-seed `codeptr`/`slot_join` `156/156`; `emerald_receipt` debug `3/3` (`100.25s`, §7.9 A+B) and release `3/3` (`16.52s`); `x86_benchmarks` `3/3` (`2.77s`); `real_emerald_regions` `1/1` (`2.91s`); `damage_alignment` `1/1`; `ir-cli --test mcp` release `113/113`; `ir-sat --doc` `16/16` compile-fail + `1` positive. Workspace tests (`logs/workspace_tests.log`): `3,320 passed, 1 failed, 35 ignored` — `win64_bounded_writer_crossing` hit a transient `WouldBlock` `try_lock` race under parallel test load and passed `13/13` immediately on rerun (`logs/pe_rerun.log`). Live N64 (§7.9 E, normalized SHA-1 `9bef1128717f958171a4afac3ed78ee2bb4e86ce`, ctx `0`): caller `0xffffffff80292a20` (`44 B`), JAL `0xffffffff80292a2c`, helper `0xffffffff8029ab94` (`20 B`), resume `0xffffffff80292a34`, byte `9` at `0xffffffff8033c5a0`, plus `0x802471a4`/`0x8033b06c` dependence regressions green. `cert_round.py --jobs 12` fast mode (`913 s`, B.1 wall `353.722 s`, `logs/cert_round_fast.log`) passed `21/21` baseline + `4/4` `dyn_*` (`logs/dyn_cert.log`): **exact same V29 bytes & SHA-256 as R49 `364a40f` on all 25 targets**, `0` warm misses, `0` soundness deltas, `4/4` `trace-audit` v2 clean. See [PROFILE §52](PROFILE.md#52--round-50) for full tables.
- **Honest limits / follow-ups:** (1) Pure-`std` `admit.rs` checks canonical parent paths and Unix `(dev, ino)` identities without `openat`, so a theoretical swap-and-restore race remains outside `unsafe_code = "forbid"`. (2) `admit.rs` uses `try_lock`/`try_lock_shared`, which caused one transient `WouldBlock` under parallel `cargo test --workspace` (`pe` `13/13` on rerun); switching to retry/blocking lock removes that flake. (3) Representable unconditional V29 body replacement via checked issuance is conservatively rejected because `PersistV29` remains forbidden and original provenance is unavailable on the declaration path. (4) Device replay requires a trusted executable adapter; synthetic poststates remain `AbstractCountermodel`.

## Round 49 freeze and live certification

Frozen Rust commit on `master`: `364a40f03f8bc3e122f2ccee7132102438b444bc`
(`"Round 49: Boundary::Interrupt & IRPB v4, mGBA irqh hooks, open-site causal census, determinism tests & fast cert"`).
Release binaries built from `364a40f`:
- `target/release/custom-ir`: `c32edd86f0d37e79a4f850780b57f2e15c440155523137cc9022ab6beb350069`
- `target/release/ir-linux-adapter`: `21b3c26559ce3f2718c9e7b1c3e8f3c18ed8db791cee44f157b643f47dc4f418`
- `target/release/ir-mgba-adapter`: `73562bcd92ac8894695137ddd4acc38b8915ccf1cf36ca8d1181c7d874710078`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). **Schema V29** (`CURRENT_SCHEMA_VERSION = 29`) and **QIDX v12**
(`IRQIDX\x0c\0`) stayed strictly frozen (byte-identical to R48 `1562ba8` on all
25 certified targets); **IRPB** bumped cleanly to **v4** (`VERSION = 4`, zero
legacy shims, `README.md` updated to `IRPB\x04`). Zero new external Cargo
crates (`--locked` throughout). Audited `unsafe_code`: `forbid` root; localized
`#[allow(unsafe_code)]` strictly in `ir-cranelift/src/lib.rs`,
`ir-linux-adapter/src/sys.rs`, and `ir-mgba-adapter/src/ffi.rs`.
Net delta vs. R48 docs freeze (`101841d..364a40f`): `25 files changed, 1154 insertions(+), 141 deletions(-)` (`+1,013` net LOC).

Verified non-PE/non-ROM evidence archive:
`/home/dennis/.cache/custom_ir-round49-364a40f-evidence.tar.gz`
(9,318,237 bytes; SHA-256
`c3ee12317fc5912ed05e750f49623b9327edee6d572942e8115ab6ff08f70b9b`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
37 files (15 non-PE `j1` V29 indexes — 11 baseline + `dyn_{easy,medium,hard,medium.stripped}.index` —
`cert_fast_summary.{md,json}`, `cert_full_summary.{md,json}`,
`merged_census.{md,json}`, `ablation_summary.json`,
`emerald_rel_callbacks.trace.json`, `dyn_medium.trace.json`, all 12
certification `.log`/`.txt` files under `logs/`, and `sha256sums.txt`; `0` PE
files, ROMs, or ELF binaries).

Summary of Round 49 outcomes (`101841d..364a40f`):
- **Track 1 — Runtime boundary unification, mGBA `irqh` hooks, GBA `diff-exec` & renderer:** added `Boundary::Interrupt(TargetAddr)` (`ir-runtime/src/error.rs`), `BoundaryKind::Interrupt(TargetAddr)` (`diff_exec.rs`), and IRPB v4 tag `4` (`transport/protocol.rs`, `interrupt_boundary_round_trips_in_v4`); stopped Linux `RunUntil::Return` at `Boundary::Interrupt` on pending signal without invoking guest handlers (`ordinary_guest_signal_reaches_its_handler` still passes); hooked `cpu->irqh.{processEvents,swi16,swi32,hitIllegal}` in `mgba_shim.{h,c}` (`MGBA_STEP_IRQ`/`MGBA_STEP_SWI`, `suppress_swi`), routed IO writes in `mgba_shim_write_mem` through `orig_mem` with aligned `store32`/`store16`/`store8` (never dropped under watch hooks, preserving `REG_IF` write-1-to-clear atomicity), drained the C watch ring before interrupt stops, reported `after_loc` on `Stop.location`, widened `LinkRegister` return checks to accept `TransferKind::IndirectJump` (Thumb `pop {r0}; bx r0`), and replaced the hardcoded mGBA build path in `build.rs` with `CARGO_MANIFEST_DIR/../../../Github/mgba/build` (`MGBA_BUILD_DIR` override); wired `--force-entry` to clear `IME` (`0x0400_0208`) and default sentinel `LR = 0x1000_0000 | entry.context`; deleted duplicated `write_gba_diff` in favor of shared `render::write_diff_with`; added `thumb_pop_r0_bx_r0_counts_as_link_register_return` and `hardware_irq_during_return_stops_at_interrupt_boundary` (`6/6` `mgba_conformance`).
- **Track 2 — Open-site causal census & budget-rescue ablations ([`docs/r49_open_census.md`](docs/r49_open_census.md), `tools/r49_open_census.py`):** added `QueryRejection` + `Query::diagnose_from_site` and opt-in multi-pass `FlowCensus` (`IR_FLOW_CENSUS_OUT`) in `flow.rs` with zero V29 delta (`Flow open == Open` on all 6 little-endian corpora, `0` per-fn cap drops). Uncovered `no_block_target` = `5,133` on `GeometryDash.linked` (`20.6%` of open sites). Controlled one-cap-at-a-time ablations in a detached R48 worktree (`101841d`) proved relaxing all 5 major caps by 2×–8× rescued only **`316` net sites out of `27,208` (`1.16%`)** and **`0` newly exhaustive** (`register_queue_8x`: `+304` net GD, `+1/-1` sqlite3; `site_work_8x`: `+12` GD; `member_tables_4x`, `operand_depth_4x`, `field_depth_2x`: `0` everywhere; `big_endian_query_only` on `sm64-default`: `0`). Clear Round 50 direction: do not tune budgets; focus on compositional callee non-clobber / vptr-preservation summaries and return-slot non-aliasing proofs (`pointer_store_before_load`, SM64 `unknown_borrower`).
- **Track 3 — Determinism audit, tests & fast `cert_round.py`:** audited all 6 `std::thread::scope` sites (clean). Caught and fixed a real bug in `crates/ir-analysis/src/codeptr.rs` (`Evaluations::target` now checks `self.trampolines.get(&at)?` before debiting budget). Added `trampoline_evaluation_budget_boundaries_duplicate_and_distinct`, `ordered_map_matches_serial_at_chunk_thresholds`, and `synthetic_diamond_recursive_scc_and_failure_match_across_jobs_and_reuse` (`MAIN` admitted under `max_blocks_per_function: 5`, oversized 6-block member fails, `j1 == j4 == j12 == warm`, `reanalyzed_sccs == 1`, `unavailable == 1`). Added default fast mode to `tools/cert_round.py` (dependency-ordered parallel B.1 waves, `j4==j12` on giants, strictly serial B.2 timings) plus `--full-serial` (`test_cert_round.py` `7/7`).
- **Blind `sol-max` review (`openai-codex/gpt-6.2-sol`, `thinking="max"`):** `0` P0s; all `12` verified P1/P2 findings and `3` minor notes fixed before freezing `364a40f`.
- **Quiet-host certification & live checks:** `check_solver_pin.sh` exit `0`; `check_workspace_policy.py` PASS (`43/43`); `clippy --locked --workspace --all-targets -- -D warnings` `0` errors / `0` workspace warnings; `fast_gate.sh` PASS; workspace tests **`3,217 passed, 0 failed, 34 ignored`** (`+7` vs R48, `logs/workspace_tests.log`); `ir-lean -- --ignored` `17/17` (`0` escapes); `arch-x86 native_differential -- --ignored` `1/1` (`3.32s`); `ir-fuzz` release (`256`, `0xdee95eed`) `46/46` (`2` z3-ignored, `9.37s`); 3-seed `codeptr`/`slot_join` `225/225 × 3` (`0.45s` each); `emerald_receipt` debug `3/3` (`25.07s`) and release `3/3` (`4.01s`); `x86_benchmarks` `3/3` (`0.31s`); `real_emerald_regions` `1/1` (`0.34s`); `damage_alignment` `1/1` (`1.23s`); `ir-cli --test mcp` release `113/113` (`0.54s`); Python suites (`contracts/runtime` `10/10`, `test_cert_round.py` `7/7`, `test_pseudo_scorecard.py` `7/7`, `test_workspace_policy.py` `43/43`, `tools/trace` `17/17`). Both `cert_round.py` **fast** (`957s`, B.1 wall `369.811s`, `logs/cert_round_fast.log`) and **`--full-serial`** (`1880s`, B.1 wall `1298.232s`, `logs/cert_round_full.log`) passed `21/21` baseline targets, plus `4/4` `dyn_*` (`logs/dyn_cert.log`): `j1 == j4 == j12`, `cold == warm` (`0` misses), **exact same V29 bytes & SHA-256 as R48 `1562ba8` on all 25 targets**, `0` soundness deltas, `4/4` `trace-audit` v2 (`0` ambiguous, `0` discrepancies).
- **Live RE checks (`logs/live_re.log`):** Linux `dyn_medium` emitted `4` `ObjectMapped` entries, `trace-audit` (`matched_corroborated=16 newly_witnessed_open=5 ambiguous=0 unmatched_site=0 discrepancies=0`), `diverge` neg (`No divergence (53 events vs 53)`) and pos (`0x40276c` `OscNode::step` vs `ClampNode::step`), `diff-exec` `Exact match` on `dyn_easy::process_packet`, `dyn_medium::_Z12as_auditableP4Node --mem-span rdi+0:32`, and `dyn_hard::chase_pure --chase-depth 12`. Emerald release: `--force-entry` `Random` (boot 200 & 199, `328 B`, `13` live / `306` IR steps) and `SeedRng` (boot 200, `--reg r0=0x1234`, `332 B`, `8` live / `56` IR steps) all `Exact match`; natural `Random` `Exact match` and `ReadKeys` stopped cleanly at `HostOp` (`1:0x80005e8 <ReadKeys+0x4>`); `probe` + `trace-audit` (`newly_witnessed_open=3 ambiguous=0 unmatched_site=0 discrepancies=0`); single-checkpoint `gMain` watch `diverge` neg (`No divergence within 600000 steps`) and pos (`Divergence [WriteDelta] at event #20 (1:0x80005fa (ReadKeys+0x16)) ep_a=Some(22) ep_b=Some(54)`). See [PROFILE §51](PROFILE.md#51--round-49) for full tables.
- **Note / honest limits:** Big-endian N64 flow support (`sm64-default`) requires lifting ~30 downstream `Endian::Little` guards across `flow.rs`, `pairs.rs`, `registry.rs`, `writers.rs`, `heap.rs`, and `installed.rs`, not just `flow.rs:1445`. Routine future rounds can use the `15m56s` default `cert_round.py` fast mode (`3.51×` faster B.1 than `--full-serial`'s `1298.232s`).

## Round 48 freeze and live certification

Frozen Rust commit on `master`: `1562ba835387f3dc84e9668235d3d720d7708efe`
(`"Round 48: ir-mgba-adapter, IRPB v3 inputs, closed Abi enums, Linux image.rs & determinism fixes"`).
Release binaries built from `1562ba8`:
- `target/release/custom-ir`: `7d728c821bc0cabdd52a23b0932fd8d367dd7db8950f58ae3e34b53ee4b0cd0b`
- `target/release/ir-linux-adapter`: `b7393b8029e2aec45b58a2484ebba19292384b12f9127be3db8115c9aab980f5`
- `target/release/ir-mgba-adapter`: `4a252dd5e8f6d56f8286eb1d354542211779081c7cdb30ea867f35363981cd1d`

Sibling `../sat_solver` pin (`sat_solver.rev`):
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched). **Schema V29** (`CURRENT_SCHEMA_VERSION = 29`) and **QIDX v12**
(`IRQIDX\x0c\0`) stayed strictly frozen; **IRPB** bumped cleanly to **v3**
(`VERSION = 3`). Zero new external Cargo crates (`Cargo.lock` only added the
local `ir-mgba-adapter` package stanza). Audited `unsafe_code`: `forbid` in
ordinary crates; `deny` in `ir-cranelift`, `ir-linux-adapter`, and
`ir-mgba-adapter` (`#[allow(unsafe_code)]` confined to their isolated FFI/OS
modules).
Net delta vs. R47 docs freeze (`38d9503..1562ba8`): `65 files changed, 4472 insertions(+), 309 deletions(-)` (`+4,163` net LOC; vs. R47 code commit `74e923f..1562ba8`: `68 files changed, 4548 insertions(+), 312 deletions(-)`).

Verified non-PE/non-ROM evidence archive:
`/home/dennis/.cache/custom_ir-round48-1562ba8-evidence.tar.gz`
(9,281,885 bytes; SHA-256
`dc92594df757359a7887ec557c717b7bce2edba7e8fe05722f8e59ef68597c4b`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
27 files (15 non-PE `j1` V29 indexes — 11 baseline + `dyn_{easy,medium,hard,medium.stripped}.index` —
`cert_b_summary.{md,json}`, `emerald_rel_callbacks.trace.json`, all 8
certification `.log`/`.txt` files under `logs/`, and `sha256sums.txt`; `0` PE
files, ROMs, or ELF binaries).

Summary of Round 48 outcomes (`38d9503..1562ba8`):
- **Track 1 — R47 warts closed:** fixed Linux `image.rs` glibc shared-page `.text`/RELRO `PT_LOAD` bias ranking (`p_flags` + exact/raw checks), `verification_candidates` fallback across readable non-writable mappings, `dlclose` eviction (`file_maps_match_existing`), and monotonic span-expansion `ObjectMapped` publishing (`ReconcileState` + `ir-runtime::contract::insert_loaded_object`); replaced `Abi` raw `fn` pointers with closed `CodePointerKind`/`LiteralPoolKind` enums (removing `CODE_POINTER_PROBES` and CGU-fragile probe helpers); restored `O(log n)` `BinaryHeap<Reverse<usize>>` for production `QueueOrder::Ascending` in `whole/schedule.rs` (keeping `Descending`/`Seeded` `#[cfg(test)]` only) with `schedule_permutation_produces_identical_merged_output`; registered `ir-mgba-adapter` and added `check_determinism_policy` in `tools/check_workspace_policy.py` with strict `is_cfg_test_attr`, `r#` stripping, exact atomic-type checks, and `.inc` scanning (`43/43` policy tests). Optional `pseudo/render.rs` cleanup was skipped to keep churn minimal.
- **Track 2 — `ir-runtime` deterministic inputs & IRPB v3:** added `PRIMARY_INPUT_PORT` and `StateDelta.inputs: BTreeMap<u32, u64>`, `RuntimeError::UnsupportedInputPort(u32)` (`WireError` tag `33`), `VERSION = 3` codec enforcing strictly ascending unique port IDs and `MAX_ELEMENTS`, and pre-mutation rejection in `ir_eval_machine.rs` and `ir-linux-adapter/src/machine.rs` (`state_delta_inputs_round_trip_and_reject_unsorted_ports`).
- **Track 3 — Reversible mGBA backend (`crates/ir-mgba-adapter/`):** pure-std `build.rs` reading `flags.make` (strips `-flto`, degrades to runtime `Unavailable` if `MGBA_BUILD_DIR` is missing), silent C shim (`mgba_shim.{h,c}`) with `IDLE_LOOP_IGNORE`, `loadROM`/`loadSave`/`mCoreLoadStateNamed`, `ThumbWritePC`/`ARMWritePC`, `rawRead8`/`rawWrite8` overflow checks, `load8/16/32/loadMultiple` + `store8/16/32/storeMultiple` watch hooks, `mgba_shim_is_halted`, cartridge savedata clone/restore, and `free(core)` on failed `init`; safe Rust `MgbaMachine` (`ObservableMachine`/`MutableMachine`/`ReversibleMachine`) with 8-byte-aligned `Vec<u64>` savestates + savedata inside `GbaCheckpoint`, `EventQueueFull` on watch overflow, exact-span `WatchHit` vs. sub-span `MemAccess`, `T`-before-`PC` force-entry alignment, live `key_schedule`, halted-tick probe suppression, ARM/Thumb `BL` `DirectCall` decoding, narrowed stack `LDR`/`LDM` returns, `valid_return` gating for `LinkRegister`, and direct + `IRPB v3` stdio conformance tests.
- **Track 4 — CLI wiring (`crates/ir-cli/src/runtime/{gba,mod,process}.rs`) & `schema_coverage.rs`:** wired `--rom`/`--real`/`--save`/`--state`/`--boot-frames`/`--keys`/`--keys-a`/`--keys-b`/`--force-entry`/`--arm`/`--thumb`/`--reg`/`--max-steps` into `runtime {probe,diverge,diff-exec}`, gated `process`/`gba` on `#[cfg(unix)]`, `create_new(true)` on `--trace-out`, 4-byte Thumb `BL` pair lifting, separate code/data symbol resolution (skipping `.gcc2_compiled.`), distinct `"status": "Inconclusive"` JSON on truncated `diverge`, and classified new CLI-only flags as `private` in `schema_coverage.rs`.
- **Blind `sol-max` reviews (`openai-codex/gpt-6.2-sol`, `thinking="max"`):** `0` P0s across both; `r48-rev-core-linux` (2 P1, 6 P2, 2 minor notes) and `r48-rev-mgba-ffi` (5 P1, 11 P2, 1 minor note) — all verified defects fixed before freezing `1562ba8`.
- **Quiet-host certification & live checks:** Clippy `--locked --workspace --all-targets -- -D warnings` `0` errors / `0` workspace warnings; `check_workspace_policy.py` PASS (`43/43`); workspace tests **`3,210 passed, 0 failed, 34 ignored`** (`logs/workspace_tests.log`); `ir-lean -- --ignored` `17/17`; `arch-x86 native_differential -- --ignored` `1/1` (`3.19s`); `ir-fuzz` release `46/46` (`2` z3-ignored, `9.55s`); 3-seed `codeptr`/`slot_join` `224/224 × 3`; `emerald_receipt` debug `3/3` (`26.13s`) and release `3/3` (`4.12s`); `x86_benchmarks -- --ignored` `3/3` (`0.32s`, re-run with `IR_BENCHMARKS_DIR` in `logs/ignored_tests_part2.log` after missing-env failure in `part1`); `real_emerald_regions -- --ignored` `1/1` (`0.35s`); `damage_alignment -- --ignored` `1/1` (`1.24s`); `ir-cli --test mcp` release `113/113` (`0.56s`); Python suites (`contracts/runtime` `10/10`, `test_cert_round.py` `4/4`, `test_pseudo_scorecard.py` `7/7`, `tools/trace` `17/17`). `cert_round.py --jobs 12` (`1562ba8` vs rebuilt R47 `74e923f`, `logs/cert_round.log`): `21/21` baseline + `4/4` `dyn_*` (`logs/dyn_cert.log`) `j1 == j12`, `cold == warm` (`0` misses), **exact same V29 bytes as R47 on all 25 targets**, `0` soundness deltas, `4/4` `trace-audit` v2 (`0` ambiguous, `0` discrepancies).
- **Live RE checks (`logs/live_re.log`):** Linux `dyn_medium` emitted **`4` `ObjectMapped` entries** (down from `7`, one per DSO: `libgcc_s`, `libc.so.6`, `libm.so.6`, `libstdc++.so.6`), `diverge` neg (`No divergence (53 events vs 53)`) and pos (`--seed 1` vs `--seed 2`: `Divergence at event 1 (0x40276c <_Z9run_scenej+0x5c>): control target` — `OscNode::step` vs `ClampNode::step`), `diff-exec` `Exact match` on `dyn_easy::process_packet` (`4352 B` / `5966` IR), `dyn_medium::_Z12as_auditableP4Node` (`4384 B` / `204` IR), and `dyn_hard::chase_pure --chase-depth 12` (`4480 B` / `228` IR). Emerald release: `probe` (`18` events, `500000` steps) + `trace-audit` witnessing `VBlankCB_MainMenu`, `CB2_MainMenu`, and `Task_HandleMainMenuInput` (`newly_witnessed_open=3 ambiguous=0 unmatched_site=0 discrepancies=0`); single-checkpoint `gMain` watch `diverge` neg (`No divergence within 300000 steps`) and pos (`None` vs `Start`: `Divergence [WriteDelta] at event #4 (1:0x80005fa (ReadKeys+0x16)) ep_a=Some(6) ep_b=Some(74)`); `diff-exec` `Random` **`Exact match on 1:0x806f5cc (Random): 20 regs, 328 B RAM, 13 live steps / 306 IR steps`**. See [PROFILE §50](PROFILE.md#50--round-48) for full tables.
- **Honest limits / future follow-ups:** Emerald `diff-exec ReadKeys` stopped with `StoppedAtBoundary (Live) on 1:0x80005e4 (ReadKeys): StepLimit` after adding `is_lr_return` gating (previously it exited earlier on a bare `LR` PC match and hit `HostOp` on the IR side). In `cert_round.py`, B.1 runs single-threaded `j1` indexes sequentially; parallelizing independent B.1 `j1` targets (keeping B.2 timings isolated) would cut certification wall time substantially.

## Round 47 freeze and live certification

Frozen Rust commit on `master`: `74e923f021d9dd1ce3415cb7158969b61b675618`
(`36a3595` Track 4, `b992b40` Track 2, `27e3e80` Schema V29/QIDX v12, `647d328`
Track 3, `6e3169b` verified `sol-max` review fixes + IRPB v2, `5ced103`
behavioral ABI callback probes replacing CGU-fragile `fn_addr_eq`, `74e923f`
live-mapped-bytes verification for Btrfs/overlayfs DSO discovery).
Release `target/release/custom-ir` SHA-256:
`8e8d4c2ccc9574334b1164ec5f41015845ef075b08784cddff0fd86cdf188c46`.
Release `target/release/ir-linux-adapter` SHA-256:
`dbfe29012b229e6977fbac6045c8bd0471246114630de8457b51a7c93a00b266`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched).
**Schema V29** (`CURRENT_SCHEMA_VERSION = 29`), **QIDX v12** (`IRQIDX\x0c\0`),
and **IRPB v2** (`VERSION = 2`) clean cutover with zero V28/v11/v1 shims, zero
new external crates (`Cargo.lock` untouched), and audited `unsafe_code` strictly
unchanged (`ir-cranelift` and `ir-linux-adapter`).
Net delta vs. R46 (`2ae01ee..74e923f`): `85 files changed, 3390 insertions(+), 1722 deletions(-)` (`+1,668` net LOC; Track 2 alone was `-295` net LOC).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round47-74e923f-evidence.tar.gz`
(9,163,355 bytes; SHA-256
`311f935060e7b975cee6b2aeb767435610062ef8140b9d44ae1c0bf2cdf09dff`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
19 files (14 non-PE `j1` V29 indexes — 11 baseline + `dyn_{easy,medium,hard}.index` —
`cert_b_summary.{md,json}`, `dyn_medium{,.stripped}.trace.json`, and
`sha256sums.txt`; `0` PE files, ROMs, or ELF binaries).

Summary of Round 47 outcomes (`2ae01ee..74e923f`):
- **Track 4 (`36a3595` + `6e3169b`):** always render `observed-trace` as `Observed` (never `Corroborated` in `--pseudo-strict`) and suppress entry header note only when an in-range body site holds the entry; separate `skipped_count` from capped `skipped` in `audit`; readable hex `Open frontier:` lines with nested frontier details (`at_block`/`instruction`, `receiver`, `field`, `callee`/`store`, `budget`); recognized-suffix `split_probe_modifiers` preserving `::` and literal selectors like `exec:foo:bar`; split `BlockOrigin` (`entry`/`term`) in `merge_jumps`/`correspondence`; `cargo metadata`-backed `tools/check_workspace_policy.py` with raw manifest target symlink checks (`40/40` tests); sealed `ReplayedWitness` (private `validate_observations`), `TheoremCountermodel`, and genuine instantiation test in `ir-sat`.
- **Track 2 (`b992b40` + `6e3169b` + `5ced103`):** streaming `Sha1` in `arch-common`; `Hash`-based `BodyId`/`AnalysisContext` with behavioral callback probes (replacing CGU-fragile `fn_addr_eq` in `receipts.rs` and `body.rs`, fixing release-only `emerald_receipt` `2/3` failure); deleted dead `pseudo/ir.rs`, unused `strided.rs`, and `Bodies::Legacy`; restored zero-clone borrowed `Bodies` in `module.rs` using `VerifiedFunction::verify`; borrowed `OverlayKey<'a>` and `CalleeView<'i, 'a>`.
- **Track 1 (`27e3e80` + `6e3169b`):** Schema V29 + QIDX v12 — pure structured `PortType`/`PortScalar`/`Shape`/`ShapeFieldGroup`/`ShapeRegion` (deleted duplicated `display`/`is_pointer`/`is_code`/`plain_shape` and redundant `Overlap.{start,end}`, deriving bounds from `fields`); canonical `Tag` ordering for `PortScalar::Conflict`; strict `validate.rs` checks (`width == 0`, fixed widths, singleton conflict, `local_transfers` vs `transfer_uses`, sorted `reads`/`writes`); `indirect_analysis_limits: Vec<Pc>` canonicalized at source; `LayoutError::BudgetExceeded`; `FunctionSummary.linkage_stub` skipping `.plt`/`.plt.sec`/`.plt.got` stubs in `runtime/plan.rs`; zero-allocation `&f.shapes` walk in `open_breakdown.rs`.
- **Track 3 (`647d328` + `6e3169b` + `74e923f`):** `ObjectId`/`ObjectOffset`/`LoadedObject` + `EventPayload::ObjectMapped` + IRPB v2 `HelloResponse.objects`; `validate_loaded_objects`/`insert_loaded_object` enforcing bounded count, unique IDs, and non-overlapping spans; atomic multi-page `drain_events` and rollback-safe `discover_for`/`commit_refresh` on Linux; Btrfs/overlayfs-safe `/proc/<pid>/maps` parser (whitespace/octal escapes/deleted flag, inode + live-mapped-bytes check, streaming bounded SHA-1, ELF `PT_LOAD` bias, active object retirement); raw witness indices (`raw_index_a`/`raw_index_b`) and completed ASLR normalization (`Stop::Returned`, `VptrSample.receiver_addr`, `find_branch_divergence`); capability-ordered session-scoped lease checks (`Restore`/`ReleaseCheckpoint`) + shared `SessionLeases` guard; shared `reversible_conformance.rs` suite run against `IrEvalMachine` and `TransportMachine`.
- **Quiet-host certification & live checks:** Clippy `--all-targets -- -D warnings` `0` warnings; `check_workspace_policy.py` PASS (`40/40`); `ir-cli --test mcp` release `113/113`; `ir-lean -- --ignored` `17/17`; `arch-x86 native_differential -- --ignored` `1/1`; `ir-fuzz` release `46/46`; 3-seed `codeptr`/`slot_join` `224/224 × 3`; `emerald_receipt` release `3/3`; `x86_benchmarks` `3/3`; `real_emerald_regions` `1/1`; `damage_alignment` `1/1`; `ir-runtime --lib` `96/96`; `ir-sat --lib` `76/76`; `ir-cli --test runtime` `25/25`; `ir-linux-adapter` `3/3`; Python suites (`trace` `17`, `runtime` `10`, `cert_round` `4`, `pseudo_scorecard` `7`) all OK. `cert_round.py --jobs 12` (`5ced103` vs rebuilt R46 `2ae01ee`): `21/21` baseline + `4/4` `dyn_*` `j1 == j12` and `cold == warm` (`0` misses), `0` soundness deltas, `4/4` `trace-audit` v2 (`0` discrepancies). Live RE checks: `dyn_medium` normal + stripped `probe --plan-all` + `trace-audit` (`unmatched_site=0`, `discrepancies=0`, hex `Open frontier:`), `dyn_medium diverge --plan-open` (`No divergence`, 14 vs 14) and `--plan-all` (`No divergence`, 56 vs 56 across ASLR `libgcc_s`/`libc.so.6`/`libm.so.6`/`libstdc++.so.6`), `diff-exec` `Exact match` on `dyn_easy`/`dyn_medium`/`dyn_hard`, `tick_controller --pseudo-strict` labeled `Observed (observed-trace)` (attached to the first `@0x402910` inst), `audit --divisions-only --max-results 10` (`rust_hard` `skipped: 30 (showing 10)`, `emerald` `skipped: 154 (showing 10)`). See [PROFILE §49](PROFILE.md#49--round-47) for full tables.
- **Note / honest limits:** `pub const Abi` still duplicates private callback symbols across CGUs in release, so behavioral probes (`body.rs`/`receipts.rs`) are used instead of `fn_addr_eq`. `dyn_medium` still emits two `ObjectMapped` entries per DSO when segments split under `infer_load_bias` before `existing` covers them (non-overlapping across distinct IDs, worth simplifying in R48 alongside a schedule-permutation test in `whole::worklist` and a `HashMap`/`Instant` policy lint on worker modules).

## Round 46 freeze and live certification

Frozen Rust commit on `master`: `2ae01ee9151835a429ef834680fb902f99d2d348`
(Phases 0–16 `ca9f4c2..e6f60f7` plus post-review hardening Fix Passes A `b00b531`
and B `2ae01ee`).
Release `target/release/custom-ir` SHA-256:
`57fc30cb5c19bbd1a1d16f0c690a0581f30e4d875bfe81fe1556b4ae470ef32c`.
Release `target/release/ir-linux-adapter` SHA-256:
`6029c642f11345fdc852c6293269b3b0f5e3a2e342db07428c54abf27b82e4df`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`,
untouched).
**Schema V28** (`CURRENT_SCHEMA_VERSION = 28`) and **QIDX v11** (`IRQIDX\x0b\0`)
clean cutover with zero V27/v10 shims, zero new external crates (`Cargo.lock`
untouched), and audited `unsafe_code` strictly confined to
`crates/ir-cranelift/src/lib.rs` (1 `unsafe {` block) and
`crates/ir-linux-adapter/src/sys.rs` (17 `unsafe {` blocks + 1 `unsafe fn`).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round46-2ae01ee-evidence.tar.gz`
(9,350,961 bytes; SHA-256
`58041d36a6729f8b8d1d00934b9335a952e8dfbcd4c71f3aca5877daf7bad2ff`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
37 files (14 non-PE `j1` V28 indexes — 11 baseline + `dyn_{easy,medium,hard}.index` —
quiet-host certification logs, `cert_b_summary.{md,json}`, `dyn_summary.json`,
and `sha256sums.txt`; `0` PE files, ROMs, or ELF binaries).

Summary of Round 46 outcomes (`91d38af..2ae01ee`):
- **Phases 0–16 + Fix Passes A/B:** `tools/check_workspace_policy.py` & `fast_gate.sh`; `VerifiedFunction<'f>`/`ResumeState<'e, 'f>`; typed coordinates & `TargetProfile`; non-executable `MachineAnnotation::DivisionCheck` + `SiteMap` (deleted `AUDIT_DIV0_*`/`mark_div_zero_guards`); `BodyId`/`AnalyzedBody`; typed `AnalysisBudget`/`AnalysisError` (deleted English-string budget checks); `ReturnVerdict` & owner-bound `Prescan`/`CallMasks` (exact `Arc<Function>` + ABI layout binding); `StridedLayout`; Schema V28 + QIDX v11 (`collect_unique_map`, deleted `rsplit_once(" -> S")` and `arithmetic == "native"`); `ComponentDirectory` (removed `whole/` fail-open `unwrap_or(false)`); typed `codeptr` pipeline & stage-then-commit `PublicationBudget`; unified `QueryRequest`, `BoundTrace` (explicit ISA + non-RVA + endpoint validation), `OverlayKey`, and `CalleeView`; `EffectAvailability` & structured `PseudoIR`; `BoundTarget`/`ExecutionTarget`; single-source MCP registry (`mcp/registry.rs`), modular `audit/`, and modular `tests/mcp/`; `ProjectionRequest`/`CheckedAnswer`/`ReplayedWitness`; SMT-backed `ProvedLemma`/`Abstraction` & unified `VerificationResult`; `serve_reversible`, budgeted `CheckpointStore`, unwind-safe `CheckpointGuard::finish_with`, and completeness-preserving `EventJournal` + epoch-monotonic `drain_events`.
- **Quiet-host gates (`2ae01ee`):** Clippy `--all-targets -- -D warnings` `0` warnings; `fast_gate.sh` PASS (`113/113` MCP); workspace tests `3,202 passed, 0 failed, 34 ignored` (193 test binaries, `7` compile-fail doctests); `ir-lean -- --ignored` `17/17`; `arch-x86 native_differential -- --ignored` `1/1`; `ir-fuzz` release `46/46`; 3-seed `codeptr`/`slot_join` `223/223` (`0x1`, `0x5eed2121`, `0xdee95eed`); `emerald_receipt` `3/3`; `x86_benchmarks` `3/3`; `real_emerald_regions` `1/1`; `damage_alignment` `1/1`; Python suites (`trace` `17`, `runtime` `10`, `cert_round` `4`, `pseudo_scorecard` `7`) all OK.
- **Corpus certification (`e6f60f7` vs rebuilt R45 `7009c23`, plus 6/6 byte-identical V28 parity on `2ae01ee`):** `21/21` baseline + `3/3` `dyn_*` `j1 == j12` byte-identical, `24/24` cold == warm SCC replay (`0` misses), `21/21` exact per-site soundness parity vs R45 (`0` lost `Exhaustive`, `0` `Open -> Exhaustive`, `0` lost return PCs, `0` lost `MachineReturn`), `4/4` live `trace-audit` v2 (`0` ambiguous, `0` discrepancies), `dyn_{easy,medium,hard}` live `probe --plan-all` + `trace-audit` clean, `ExactMatch` on `dyn_easy::process_packet` and `dyn_hard::chase_pure --chase-depth 12`, MCP `runtime_plan_probes` matches CLI `runtime plan`.
- **Deferred to Round 47:** migrate remaining production callers onto `body.rs`, `strided.rs`, `pseudo/ir.rs`, `correspondence.rs`, `OverlayKey`, and `CalleeView` (and delete parallel old paths); adapter-supplied loaded-object table `(object_digest, rva)` for cross-run ASLR `diverge`; keep `ReplayedWitness` minting `pub(crate)` inside `ir-sat` over pure `ir-eval` replay; full GBA save-states + session-scoped checkpoint leases + shared `ReversibleMachine` conformance test; trim `tools/check_workspace_policy.py` via `cargo metadata`; measure V28 field sizes (`sqlite3.alone` +16.1%); clear last 2 string budget checks (`layout.rs:1008`, `query/open_breakdown.rs:200-205`); `correspondence.rs` `entry_origin` vs `term_origin` and cross-function overlapping-PC division witness deferral.

## Round 45 freeze and live certification

Frozen Rust commit on `master`: `7009c23cf84568214d1d11c85aa2282df38f2476`.
Release `custom-ir` SHA-256:
`8465271627f9b5fc51a8a71beb7a086ad158fcd845eecb3a67541063591946bf`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
**Schema V27** (`CURRENT_SCHEMA_VERSION = 27`) and **QIDX v10** (`IRQIDX\x0a\0`)
strictly frozen (zero wire-format churn, **21/21 V27 indexes 100% bit-for-bit
identical** to Round 44 `3f72459`, zero new external crates, zero new Rust `unsafe`).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round45-7009c23-evidence.tar.gz`
(9,196,494 bytes; SHA-256
`2b1c1e9ee6b68dd2171535c74675122a3ac72bc5d1451c49d3a6a5b807f55699`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
20 files (all 14 approved non-PE `j1` indexes — 11 baseline + `dyn_{easy,medium,hard}.index` —
quiet-host certification logs `block_{a,b,c}.log`, `cert_b_summary.{md,json}`,
and `sha256sums.txt`), 0 commercial PE indexes, and 0 guest binaries. See
[PROFILE §47](PROFILE.md#47--round-45) for full measurement tables.

### Implementation summary (Structural Consolidation & Typed Dynamic Execution Engine `ir-runtime`)

- **Track 1 — Behavior-Preserving Structural Consolidation (`ir-index/src/whole/codeptr/join/*`, `ir-index/src/whole/{catalog,planning,worklist,analysis,build,publication}.rs`, `ir-cli/src/mcp/*`, `ir-cli/src/learn.rs`):**
  - Refactored `codeptr.rs::join` (`1,963 → 601` LOC) into a typed `JoinContext` and cohesive resolver submodules (`arguments`, `callbacks`, `fields`, `slots`, `slots/scan`, `publication`), split `whole.rs` (`3,326 → 776` LOC) into catalog, planning, SCC worklist/replay, analysis, build, and publication modules, modularized `mcp.rs` (`1,693 → 0` LOC) into 12 domain modules under `crates/ir-cli/src/mcp/`, and fixed `learn` CLI flag handling (`--scaffold` in any flag position, single-dash and `--`-escaped contract paths, path-bearing read errors).
  - Live result: **21/21 V27 indexes 100% bit-for-bit identical** to Round 44 `3f72459` (`j1 == j12 == R44`), `0` warm SCC reuse misses across `61,500+` SCCs, and `0` per-site soundness regressions.
- **Track 2 — Pure Safe Rust `crates/ir-runtime/`, `IRPB\x01` Binary Transport, C11 Linux Observation Adapter & `custom-ir runtime` CLI/MCP (`crates/ir-runtime/src/*`, `tools/runtime/linux_ptrace_adapter.c`, `crates/ir-cli/src/runtime/*`, `crates/ir-cli/src/mcp/runtime.rs`, `crates/lifters/arch-common/src/lib.rs`):**
  - Built `#![forbid(unsafe_code)]` workspace crate `crates/ir-runtime` with typed `ImageContract`/`Placement`, tagged `ObservedLocation` (module vs. external), `PartialState` interval memory (never zero-filled), monotonic `Epoch`, `Recording` aggregate carrying `(contract, events, stop, completeness)`, distinct `EventPayload::MemAccess` (exact decoded IR ops) vs. `EventPayload::WatchHit` (hardware watch traps with explicit optional `WriteDelta`), composable `ObservableMachine` / `MutableMachine` / `ReversibleMachine` traits, in-process `IrEvalMachine`, lossless `ir-trace v2` export propagating `truncated`, generic `diff_exec` / `find_divergence` / `plan_probes` engines, and versioned 12-byte-header `IRPB\x01` binary framed `TransportMachine`.
  - Added exhaustive `Lifted::remap_blocks` in `arch-common` (fixing `eval_status::guard` fallthrough preservation by construction), self-contained C11 `tools/runtime/linux_ptrace_adapter.c` (`gcc -std=c11 -O2 -Wall -Wextra -Werror` `0` warnings; `PF_X`-only `INT3` breakpoints, stepped `CallBoundary`, `DR0..DR3`/`DR7` hardware watchpoints, preflighted fail-closed `Apply`, persistent `RunUntil::Return` + `ret $imm`, bounded null-stopping `PointerChase`, `PTRACE_O_EXITKILL` + `PR_SET_CHILD_SUBREAPER`), `custom-ir runtime {probe,diff-exec,diverge}`, and startup-bound MCP tools (`runtime_plan_probes` + opt-in `--allow-live-runtime`).
  - Live result: **3,037 workspace tests passed** (`+91` vs. R44), `71` `ir-runtime` unit tests, `14` live native integration tests, `111` release MCP tests, `4/4` live `trace-audit` v2 (`0` discrepancies), and **10/10** live `dyn_{easy,medium,hard}.elf` scenarios passed on the frozen release binary with zero orphan processes (`dyn_easy` S1–S3, `dyn_medium` S1–S3, `dyn_hard` S1–S4 across PIE ASLR bases, reused heap slot epochs, bounded pointer chasing, and `.bss` LUT differential execution).

## Round 44 freeze and live certification

Frozen Rust commit on `master`: `3f7245941eddcbb1c47bd6eb48d339f80e271d2d`.
Release `custom-ir` SHA-256:
`0203c97da837e979b45a507b46b0cb6e8e16f81fca15b5fc5f941f717eefe86f`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
**Schema V27** (`CURRENT_SCHEMA_VERSION = 27`) and **QIDX v10** (`IRQIDX\x0a\0`)
strictly frozen (zero wire-format churn, **21/21 V27 indexes 100% bit-for-bit
identical** to Round 43 `80aaf90`, zero new external crates, zero new `unsafe`).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round44-3f72459-evidence.tar.gz`
(8,801,046 bytes; SHA-256
`62d61e82e18d3684475ae201d68a16cf0ea982e259039ac2e47e6900c8cab49d`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
17 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, `cert_b_summary.{md,json}`, and non-PE `pseudo_scorecard.{md,json}`), 0
commercial PE indexes, and 0 guest binaries. See [PROFILE §46](PROFILE.md#46--round-44)
for full measurement tables.

### Implementation summary (Compile-Time Enum/Address Hardening, Whole-Binary `audit` & Multi-Cell `learn`, and Sound `pseudo` Cleanliness)

- **Track 1 — Closed Diagnostic/Budget Enums, Typed Loader/Table Address Newtypes & Unified `--real DIR` Ergonomics (`ir-index/src/{indirect_reason,lib,validate,whole/codeptr/*,query/tables}.rs`, `ir-analysis/src/codeptr/flow/{diagnostic,fresh,call,parameters,stack}.rs`, `ir-cli/src/{audit,check,compare,diff,elf,eval,guest,image_bytes,inspect/options,learn,mcp,pe,verify}.rs`):**
  - Replaced all stringly-typed diagnostic, rejection, budget, and table-guard tags across `ir-index`, `ir-analysis`, and `ir-cli` with closed enums (`IndirectReason`, `BudgetKind`, `FlowRejection`, `RomTableGuard`) with exact V27 wire-string parity, wrapped raw `u64` loader/table address spaces in `pe.rs`/`elf.rs`/`query/tables.rs` with typed newtypes (`Rva`, `VAddr`, `FileOffset`, `TableBase`, `SlotAddress`), and unified `--real DIR` (plus `--real --checkout DIR` / `--left-real DIR` / `--right-real DIR`) across all 8 CLI subcommands (`inspect`, `check`, `eval`, `audit`, `compare`, `diff`, `verify`, `learn`) while preserving target-neutral help text.
  - Live result: **21/21 V27 indexes 100% bit-for-bit identical** to Round 43 `80aaf90` (`j1 == j12 == R43`), `0` warm SCC reuse misses across `61,500+` SCCs, and unified `--real DIR` verified across all 8 subcommands.
- **Track 2 — Whole-Binary `audit` Usability, Multi-Cell Tuple & Mealy `learn`, Index-Assisted `--scaffold` & CLI↔MCP Parity (`ir-cli/src/{audit,learn,scaffold,mcp}.rs`, `ir-sat/src/{machine,prune}.rs`):**
  - Added per-function SAT tick sub-budgets (`--per-function-ticks`, default `200,000`), alignment/fault trap-guard skipping (opt-in `--include-trap-guards`), division-bearing candidate prioritization + `--divisions-only` filter, and scaled `max_calls` in `audit --arithmetic-anomalies` so large binaries no longer stall on the first complex function.
  - Extended `ir-sat::machine` and `custom-ir learn` with 1..4-cell state tuples (`states` / `initial` array), Mealy observable outputs (`observe`), index-assisted contract scaffolding (`learn --scaffold --index ...` and MCP `scaffold_machine`), and full CLI↔MCP parity.
  - Live result: `SM64` (`--max-functions 128`) expands from `10 -> 128` visited functions (`0` budget exhaustion, `35` skipped trap guards, `99` dead edges, `4` conditional edges); `SM64 --divisions-only` visits `39` division-bearing functions and surfaces **`2` division-by-zero witnesses** in `0.73s` (`CLI == MCP` exact); `GeometryDash` (`--max-functions 64`) visits `64/64` functions with `budget_exhausted: false`; `c_sys_easy` 2-cell TLV Mealy learn proves **`130` states / `139` transitions** (finite) and **`259` states / `516` transitions** across all 5 TLV modes `[0..4]` (symbolic `byte: 0..255`, exact 64 KiB MCP cap prefix match); `g_st_*` Mealy learn proves all **`5` states / `63` transitions** with `21` distinct `rax:32` return codes (`CLI == MCP` exact); index-assisted `--scaffold` auto-discovers all 4 TLV struct cells + 5 handlers (`CLI == MCP` exact).
- **Track 3 — Six Sound Presentation-Only `pseudo` Clean-View Rewrites & Automated Scorecard (`ir-report/src/pseudo/{expr,render,render/forward,render/region,calls,facts,predicate}.rs`, `tools/pseudo_scorecard.py`):**
  - Implemented 6 sound clean-view rewrites (`sbb` branchless idiom, signed zero-comparison & shift-mask idioms, loop-invariant & constant block-parameter forwarding, guarded same-block local store→load forwarding with shared `adrift_frame_blocks` safety, and loop structuring) plus automated `tools/pseudo_scorecard.py` (`4/4` unit tests).
  - Live result: across the 9-function cross-ISA scorecard, lines drop **`445 -> 423` (`-4.9%`)**, tokens drop **`5,055 -> 4,700` (`-7.0%`)**, `SBB` **`2 -> 0`**, `Sign` **`3 -> 0`**, `Mask` **`2 -> 0`**, block params **`31 -> 16` (`-48.4%`)**, `Goto` **`44 -> 42`**, and **`9/9` `--pseudo-strict` outputs are SHA-256 byte-identical** to Round 43 (`CLI == MCP` exact).

## Round 43 freeze and live certification

Frozen Rust commit on `master`: `80aaf904af63dcab1bd2a0cfbd67837dbe165f01`
(atop `40e964b` Round 43 four-track merge + `9f99f4b` strict move-only split of
`validate.rs`, `codeptr/tests.rs`, and `pseudo/render/region.rs` + `80aaf90`
Phase 1/2 `scan_incomplete` admission and PE competing-table soundness fix).
Release `custom-ir` SHA-256:
`c0594bc630dec3a8332c44738c0e93f0ec4300d52a9310b6e1178cead74805c6`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
Clean single-version cutover to **Schema V27** (`CURRENT_SCHEMA_VERSION = 27`;
zero legacy V26 shims) with **QIDX v10** (`IRQIDX\x0a\0`) unchanged (zero new
external crates, zero new `unsafe`).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round43-80aaf90-evidence.tar.gz`
(8,863,325 bytes; SHA-256
`82f417b6fa843a7308c8f8dade38e25e06d4bbe65cb01686c240672fce64747f`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
17 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, and `cert_b_summary.{md,json}`), 0 commercial PE indexes, and 0 guest
binaries. See [PROFILE §45](PROFILE.md#45--round-43) for full measurement
tables.

### Implementation summary (Compile-Time Shell Hardening, Cross-ISA Return-Token Proofs, V27 Evidence Completeness & Monolithic Split)

- **Track 1 — Typed `GuestDataAddr` / `GuestCodePc`, Canonical `--xrefs` & Unified `NumericAdmission` (`ir-cli/src/{guest,check,eval,image_bytes,audit,n64,mcp,inspect/*}.rs`, `ir-index/src/{query/references,query/lookup,semantic,session/snapshot}.rs`):**
  - Replaced raw `u64` guest addresses across `ir-cli` and `ir-index` with compile-time newtypes (`GuestDataAddr` / `GuestCodePc`), unified `NumericAdmission` (fixing `check.rs` default N64 boot admission without touching boot RAM immutability), and canonicalized `--xrefs` / `--depends-on` / `eval --mem` / `slice-to` / `read-bytes` across 32-bit and sign-extended 64-bit MIPS KSEG0 spellings while rejecting invalid `/ctx1` selectors and non-canonical gap addresses.
  - Added the permanent N64 KSEG0 metamorphic suite (`crates/ir-cli/tests/support/guest_coordinates.rs`) and `contract_matrix.rs` DefaultN64 tests.
  - Live result: `check --n64 SM64 --entry 0x802471a4 --ram --depends-on bb0:%8:mem:0x8033b06c:4` and `0xffffffff8033b06c` both return **`VALUE DEPENDENT`** (exit `1`, exact witnesses); `eval --mem` and `query --xrefs 0x8032d93c` (`162` references) are exact across both spellings; `audit --arithmetic-anomalies --function 0x8027a718` reports `numeric_admitted: true`.
- **Track 2 — CLI/MCP Parity (`eval` memory, `pseudo` `mem2reg`/`aligned`, `stats` JSON), Option Diagnostics & Automated Schema-Coverage Gate (`ir-cli/src/{mcp,inspect/options,n64,eval,check}.rs`, `ir-index/src/{query,session/snapshot}.rs`, `crates/ir-cli/tests/support/schema_coverage.rs`):**
  - Closed all 6 CLI↔MCP gaps (`eval_function` `memory`, `decompile_pseudo` `mem2reg` / `assume_aligned_loads`, `index_stats` JSON format, truthful `check --index`, and unified option diagnostics across `n64`/`inspect`/`mcp`) and added a permanent parser-probed CLI↔MCP schema-coverage test (`schema_coverage.rs`).
  - Live result: exact CLI == MCP parity verified on `rust_hard --stats --format json`, `abi_hard::caller_mixed_abis` `decompile_pseudo` (`view=clean`, `mem2reg=true`, `root_only=true`), and `emerald::Random` `eval_function` (`memory=["0x03005d80=01020304"]`).
- **Track 3 — Cross-ISA Return-Token Noninterference, Affine `LinkLoans`, Causal Diagnostics & Concrete Frame Oracle (`ir-analysis/src/frame/{mod,token,loans,returns,oracle_tests}.rs`, `ir-index/src/{whole,query/open_breakdown/by_loss}.rs`):**
  - Decoupled return-token noninterference (`frame/token.rs`) from whole-frame privatization, generalized `LinkLoans` (`frame/loans.rs`) to bounded affine byte intervals and non-capturing callees, replaced opaque `link_not_restored` diagnostics with causal first-rejection reasons (`by_loss.rs`), and added concrete executable `ir_eval` counterexample tests (`frame/oracle_tests.rs`).
  - Live result: **`+184` newly recovered `MachineReturn` sites** across all 7 corpora (`rust_hard` `+9`, `zlib1` `+2`, `sqlite3` `+41`, `fmod` `+53`, `libcocos2d` `+13`, `libExtensions` `+5`, `GeometryDash` `+46`, `emerald` `+14`, `sm64-default` `+1`) with **100% (`184/184`) machine-byte verified** (`0` lost `MachineReturn`, `0` lost `Exhaustive`, and all 6 Emerald/SM64 negative sentinels verified unpromoted).
- **Track 4 + Code Quality Refactorings — Schema V27 Dispatch Completeness, Sound `pseudo` Cleanup, `tools/cert_round.py`, Monotone Placement/Refusal & Move-Only Splits (`ir-index/src/{lib,validate,whole/codeptr/*,query/tables}.rs`, `ir-report/src/pseudo/{render,render/region,expr}.rs`, `tools/cert_round.py`):**
  - Split `IndirectEvidence::writers_truncated` cleanly into 4 orthogonal V27 completeness fields (`installation_witnesses_coalesced`, `placement_witnesses_omitted`, `scan_incomplete`, `target_set_incomplete`), unified monotone `PlacementCollector` / `RefusalState` across `codeptr` (fixing multi-table singleton collapse, PE competing-table `omitted_members`, and Phase 1/2 `scan_incomplete` admission), compacted sound presentation-only `pseudo` trap/affine-stack/SP-liveness output (`SM64::0x80254f44` `284 -> 110` lines, `CCDirector::sharedDirector` affine stack fold, **`4/4` `--pseudo-strict` SHA-256 byte-identical** vs. R42), and shipped reusable `tools/cert_round.py` (`4/4` unit tests).
  - Extracted 3 strictly move-only modules (`ir-index/src/validate.rs` `1,219` LOC, `ir-index/src/whole/codeptr/tests.rs` `912` LOC, `ir-report/src/pseudo/render/region.rs` `712` LOC; `-2,828` LOC out of the 3 largest files with zero logic changes).
  - Live result: `cpp_hard --indirect-tables` reports `0` omitted/incomplete/unattributed sites (`14` coalesced installation sites), `libcocos2d.alone` reduces `unattributed_site_targets` **`-25.7%`** (`56,570 -> 42,018`), and post-certification audit caught and closed a Phase 1/2 `scan_incomplete` interaction bug before freeze (restoring `442` `GeometryDash.linked` corroborated sites while keeping `64` genuine budget-frontier & PE competing-table soundness tightenings).

## Round 42 freeze and live certification

Frozen Rust commit on `master`: `169926e7eff7dbc5b67b8d9243bc372903263904`.
Release `custom-ir` SHA-256:
`a8b7dfe8dbaaa485208c61803dcea8f702a163534145320e8cac6c2cd1675fc4`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
Clean single-version cutover to **Schema V26** (`CURRENT_SCHEMA_VERSION = 26`;
zero legacy V25 shims) with **QIDX v10** (`IRQIDX\x0a\0`) unchanged (zero new
external crates, zero new `unsafe`, zero changes to `frame.rs`).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round42-169926e-evidence.tar.gz`
(8,839,614 bytes; SHA-256
`21118b9ca3b833ebf4ae6e93a4178cb2b95d653e73ca41c67d29c84a7a3c0dea`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
18 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, and `cert_b_summary.json`), 0 commercial PE indexes, and 0 guest
binaries. See [PROFILE §44](PROFILE.md#44--round-42) for full measurement
tables.

### Implementation summary (Permanent Architectural Fixes — PE Dual-View Admission V26, Relational `compare` Lazy-ROM Interning, Vtable/Alias Completeness & Site-Sensitive `pseudo` / CLI Parity)

- **Track 1 — Typed `ReadonlyPurpose` & Sound Dual-View PE Numeric Admission (`Schema V26`, `ir-index/src/{semantic,lib,whole,audit,numeric}.rs`, `ir-cli/src/{check,elf,pe,image_bytes,inspect/*}.rs`, `ir-analysis/src/discover.rs`):**
  - Generalized split-view admission (`static_readonly_sha256` / `eval_readonly_sha256` + `ReadonlyPurpose::{StaticDispatch, EvalNumeric}`) uniformly across ELF and PE without duplicating `static_only_reads` taint onto linked PE exports, and added `OpaqueExternal` PE numeric barriers so IAT-backed call/tail-jump wrappers never leak synthetic import addresses into `CallerRanges` / `return_range` while preserving exact PE dispatch and `--index-exports` link flow.
  - Added `rom-table-targets` explicit admission disclosure (`numeric_admitted` / `numeric_rejection`), expanded `contract_matrix.rs` to `{ELF, N64, PE}` with live PE `CallerRanges` + tamper tests, and added synthetic PE import non-leak tests.
  - Live result: `sqlite3.dll`, `libExtensions.dll`, and `libcocos2d.dll` all report `numeric_admitted: true` across `audit --arithmetic-anomalies`, `audit --rom-table-targets`, and `check --use-caller-ranges` (`verdict: holds`); `libcocos2d::0x180089e40` false synthetic `glew32.dll` `CallerRanges` cleaned (`None`), `libcocos2d.alone` drops `31` false synthetic-IAT caller ranges (`617 -> 586`), `libExtensions.linked` shrinks **`-74.8%`** (`2,416,331 -> 609,084` B; `-90.4%` uncompressed export bytes), and `GeometryDash.linked` speeds up **`-17.1%`** (`49.41s -> 40.94s`, `j1` `-25.1%` `388.42s -> 290.86s`) with **`+103`** real `caller_ranges` and **`-2` open / `+2` corroborated** (`0` lost `Exhaustive`, `0` lost `MachineReturn`).
- **Track 2 — `compare` Immutable-Image Interning & Lazy-ROM Accounting (`crates/ir-sat/src/{compare,equiv/ram,equiv/relational}.rs`, `tests/compare.rs`):**
  - Replaced upfront immutable-image byte expansion with lifetime-scoped content-hashed interning (`ImmutableOverlay`) and per-span lazy ROM byte budgeting (separate 64 MiB retained-ROM cap, per-byte overlap/write-precedence guards, and symbolic-slice accounting).
  - Live result: previously `table work budget exhausted` real-binary comparisons now complete in `< 0.1s` — `libcocos2d.dll` `CCNode::getPositionX` vs `getPositionY` returns **`Divergent`** (`0.082s`), `sqlite3_libversion` vs `sqlite3_libversion` returns **`Equivalent`** (`0.031s`), and `rust_hard::frame_dummy` vs `frame_dummy` returns **`Equivalent`** (`0.094s`); `ir-sat` test suite passes `311/311` (`22/22` `compare.rs`).
- **Track 3 — Honest `--indirect-tables` + Lightweight Export Names, Linker Eligibility & Unified Alias Lookup (`ir-index/src/{query/tables,query/lookup,lib,session/snapshot}.rs`, `ir-cli/src/{inspect/link,eval,mcp}.rs`):**
  - Split `--indirect-tables` cleanly into static table locations vs. `corroborated_dispatch` slot/witness groups (exact slot/call/jump/unattributed accounting, CLI == MCP exact including 64 KiB cap), and persisted lightweight symbol/alias export names in default V26 indexes without requiring `--index-exports` (`--link` explicitly rejects names-only indexes with actionable `--index-exports` guidance).
  - Unified ELF/PE symbol/alias resolution across `query`, `eval`, `inspect`, and `mcp` with exact decorated-name priority before coordinate parsing.
  - Live result: default PE index size overhead is minimal (`libcocos2d` `+46,265 B` / `+1.6%` for `5,917` exports, `sqlite3` `+5,839 B`, `libExtensions` `-6,802 B`); `cpp_hard --indirect-tables` reports `10` groups / `10` distinct slots / `14` calls / `0` unattributed (CLI == MCP exact); `libcocos2d --indirect-tables` reports `3,862` groups / `3,855` slots / `1,926` calls / `215` jumps / `56,570` unattributed (CLI == MCP 64 KiB cap exact); `cpp_hard` ELF alias lookup CLI == MCP exact (`1,606 B`).
- **Track 4 — `eval --mem`, CLI/MCP Parity & Strictly Sound `pseudo` C1/C2 Precision + `fast_gate` Hardening (`ir-cli/src/{eval,check,rom,mcp}.rs`, `ir-report/src/pseudo/{facts,calls,mechanics,predicate,render}.rs`, `tools/fast_gate.sh`):**
  - Added `eval --mem ADDR=HEX` (strict bounds, hex validation, and overlap rejection), `check --real DIR` directory parity, clean raw-ROM diagnostic guidance, and MCP `decompile_pseudo` `{view, root_only}` parity (`6/6` exact across `canonical`/`guided`/`clean` × `root_only`).
  - Added site-sensitive backward dataflow precision for `pseudo` C1 (flag-only dead inputs elided on `obf_medium::read_input` `[0, bv16]`) and C2 (return-side `sp`/`pc` dead elision across direct, tail-jump, and resident wrapper boundaries on `SM64::jal_80254f44` and `abi_hard::caller_mixed_abis` `rip` writes `10 -> 3`), preserving **`6/6`** `--pseudo-strict` SHA-256 byte-identity vs. R41 and all trap-edge/terminating-fault invariants.
  - Hardened `tools/fast_gate.sh` to include `ir-sat`, `eval`, `link`, and `compare` suites (`1,133` Rust + `10` Python tests in ~15s).

## Round 41 freeze and live certification

Frozen Rust commit on `master`: `67534d469d6e1ac54af93780dd06ace2b825f28e`.
Release `custom-ir` SHA-256:
`f74a6d9ce6a56cbbe8387a2da1285969affad745f7ed64eaadc31877f78e0a20`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
**Schema V25** (`CURRENT_SCHEMA_VERSION = 25`) and **QIDX v10** (`IRQIDX\x0a\0`)
strictly frozen (zero wire-format churn, zero new external crates, zero new `unsafe`,
zero changes to `pe.rs`, `codeptr/flow.rs`, or `installed.rs`).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round41-67534d4-evidence.tar.gz`
(8,844,627 bytes; SHA-256
`2bfcdd4e21673b0b14b78cc9a571ed52baa3de7683ac8395343e03c9e2d2f905`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
16 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, and `cert_b_summary.json`), 0 commercial PE indexes, and 0 guest
binaries. See [PROFILE §43](PROFILE.md#43--round-41) for full measurement
tables.

### Implementation summary (Option A Consolidation — Typed Consumer Contracts, Scale Fixes & Invariant Gates)

- **Track 1A — Typed `ObservationDecision` & Candidate-Only Host Witness Separation (`ir-report/src/pseudo/facts.rs`, `calls.rs`, `ir-report/src/brief/indexed.rs`):**
  - Replaced scattered host-observer booleans with an explicit `ObservationDecision` (`None` / `Abi` / `Conservative` / `Host`) gated on `AdmissionCapabilities::observer` (matching contract, view, and frame policy). Separated `witnessed_host_functions` + `direct_callers` from speculative indirect-call candidates so candidate-only barrier evidence preserves host visibility and write retention without promoting unwitnessed direct outputs to `Witnessed`.
  - Live result: `sqlite3_value_dup` (`--view clean --index`) spurious `host observes state` drops **`204 -> 0`** (`10 -> 0` on `--max-functions 1`); 4-way `(canonical|clean) × (unindexed|indexed)` matrix verified clean on `sqlite3_value_dup`, `Emerald::Task_ContinueTaskAfterMessagePrints`, and `SM64::jal_8024a85c`.
- **Track 1B — Shared `arch_common::Abi` Flag & SP-Congruence Policy (`lifters/arch-common`, `lifters/arch-{x86,gba,mips}`, `ir-analysis/src/frame.rs`, `ir-analysis/src/value/inputs.rs`, `ir-report/src/pseudo/*`):**
  - Centralized `Abi::open_call_flags` (x86 RFLAGS, ARM/Thumb CPSR `nf/zf/cf/vf`, MIPS `[]`) and `Abi::entry_stack` (`StackCongruence { modulus, residue }`, distinguishing ELF `_start` `0 mod 16` from called-function `8 mod 16`) across `frame.rs`, `value/inputs.rs`, and `pseudo`.
  - Live result: `Emerald::Task_ContinueTaskAfterMessagePrints` dead CPSR flag writes before ABI-open calls drop **`7 -> 0`** across all 4 `(canonical|clean) × (unindexed|indexed)` cells.
- **Track 1C — Truthful Compact ELF Readonly Header (`ir-cli/src/inspect/executable.rs`, `ir-report/src/dossier.rs`, `ir-report/src/pseudo/render.rs`):**
  - Added typed readonly admission disclosure so compact `pseudo` and `--specialize` report `eval immutable mappings only; no synthetic import bytes` whenever `eval_readonly` diverges from static `readonly` (`obf_hard::op_add_mba`), while `--pseudo-strict` stays 100% byte-identical (`4/4` SHA-256 matches vs. R40).
- **Track 2A — Typed `AdmissionCapabilities` (`ir-index/src/semantic.rs`, `ir-cli/src/check.rs`, `ir-report/src/brief/indexed.rs`):**
  - Consolidated numeric, register-transfer, and host-observer admission checks behind `AdmissionCapabilities` with explicit `AdmissionRejection` reasons (zero wire-format changes).
- **Track 2B — Typed `FieldCoordinate` & `MatchKind` with `SignExtended` Preservation (`ir-index/src/query/dependencies.rs`, `objects.rs`, `globals.rs`):**
  - Replaced untyped stride/offset arithmetic with `FieldCoordinate` + `MatchKind` (`Exact`, `Bounded`, `PossibleUnbounded`), preserving `SignExtended` O32 addressing and guarding `--hops 0` and `outer_offset`.
  - Live result: `Emerald::gBattleMons --offset +0x28 --field-deps` cleanly separates **`8`** exact/bounded hops from **`7`** `possible_unbounded` modular matches (CLI == MCP byte-identical).
- **Track 2C — Region-Partitioned `audit --blast-radius` Scale Fix & `WriteOutcome` Partition (`ir-index/src/audit.rs`, `ir-cli/src/audit.rs`, `ir-cli/src/mcp.rs`):**
  - Replaced quadratic per-write layout scanning with a region-partitioned interval index + cached overlap geometry, explicit `WriteOutcome` accounting (`complete + unbounded + unsupported + unmapped + budget_interrupted + not_attempted == writes_considered`), and `(layout_kind, layout_id, provenance)` row disambiguation (eliminating duplicate `gBattlescriptCurrInstr` rows and refusing false `coverage_complete=true` when incomplete/unlisted writes exist).
  - Live result: `Emerald::Cmd_subattackerhpbydmg` moves from **`[work cap reached]` (`0` bounded, `0` overlaps)** to **`2/2` complete writes, `0` budget-interrupted, `71` exact overlaps (`2,113` readers), `0` duplicate rows** (CLI == MCP exact: text `21,996 B`, JSON 64 KiB cap prefix of `151,141 B`); `--site 0x8056e94/ctx1` returns `1/1` complete write / `22` overlaps (CLI == MCP exact).
- **Track 2D & 2E — Shared `PcSelector`, CLI Ergonomics & Hardened Gates (`ir-index/src/query/selector_evidence.rs`, `ir-cli/src/{audit,check,challenge,eval,inspect,n64,why}.rs`, `tools/fast_gate.sh`):**
  - Unified 5 divergent PC/context parsers into `PcSelector` (supporting `0x.../ctxN` across `audit --site`, `why --site`, `query`, `eval`, `mcp`), added positional `custom-ir n64 PATH`, unified duplicate-flag rejection (`custom-ir n64: specify --n64 only once`), and added flat-memory leaf-`ret` `--private-stack` guidance in `challenge` (`c_sys_easy::g_st_idle@0x4011e8`).
  - Hardened `tools/fast_gate.sh` to include full `ir-cli` `mcp` + `link` + `n64` + `audit` tests alongside `ir-analysis`, `ir-report`, `ir-index`, and Python contract tests.
- **Quiet-Host Certification (`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`):**
  - Solver pin exit `0`; `cargo clippy --locked --workspace --all-targets -- -D warnings` `0` warnings; hardened `tools/fast_gate.sh` green; full workspace **`2,807 passed, 0 failed, 34 ignored`** (`+32` vs. R40); Lean 4 `17/17` (`0` escapes); native x86 diff `1/1`; release `ir-fuzz` `46/46`; extended `codeptr` (`18/18 × 3`) & `slot_join` ×3 seeds; live `emerald_receipt` `3/3` & `x86_benchmarks` `3/3`; Python `tools/trace` `17/17` & `contracts/runtime` `10/10`; **`21/21` `j1 == j12` determinism** (all 21 indexes bit-for-bit identical to R40); **`8/8` warm SCC reuse (`0` misses)**; `4/4` live `trace-audit` v2 (`0` discrepancies, `0` ambiguous); `4/4` `--pseudo-strict` SHA-256 parity; all Track 2E CLI == MCP parity checks green.

## Round 40 freeze and live certification

Frozen Rust commit on `master`: `bcf36a0ac302f49596d9b95c433c08d0bfbf8f4d`.
Release `custom-ir` SHA-256:
`5132ff1602a2fa71def8c199940187e9cca6b6a7b13ca480de94c94c04eb137d`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
**Schema V25** (`CURRENT_SCHEMA_VERSION = 25`) and **QIDX v10** (`IRQIDX\x0a\0`)
strictly frozen (zero wire-format churn, zero new external crates, zero new `unsafe`).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round40-bcf36a0-evidence.tar.gz`
(8,820,483 bytes; SHA-256
`447e8af631d34b6661e693e453bae4cc9a20382dc89dafb11b55f9db68a0e491`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
16 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, and `cert_b_summary.json`), 0 commercial PE indexes, and 0 guest
binaries. See [PROFILE §42](PROFILE.md#42--round-40) for full measurement
tables.

### Implementation summary (Track 1: Four Surgical Static-Analysis Unlocks & Track 2: Five CLI/Presentation Fixes)

- **Track 1A — Hoisted ELF External GOT Constant Propagation (`ir-passes/src/readonly.rs`, `ir-analysis/src/codeptr.rs`, `ir-index/src/whole/codeptr.rs`):**
  - Extends static-only ELF external GOT admission through callee-saved register hoists and spills while keeping `static_only_reads` taint intact and strictly capping results at `Corroborated` (never `Exhaustive`).
  - Live result: `rust_hard` **`open 154 -> 126` (`-28`, `-18.2%`)**, `corroborated 1,633 -> 1,661` (`+28`), `0` `trace-audit` discrepancies (`objdump` spot-checked `0x55555556dd41` `call r14` in `BTreeMap::insert`).
- **Track 1B — Transparent PE Load Config CFG Dispatch Forwarding (`ir-cli/src/pe.rs`, `ir-analysis/src/codeptr.rs`, `ir-index/src/whole.rs`):**
  - Verifies PE32+ Load Config `GuardFlags & 0x100` (`GuardCFDispatchFunctionPointer`) and initial `ff e0` (`jmp *%rax`) stub, treating `call [guard_dispatch]` / `jmp [guard_dispatch]` transparently as indirect transfers through `rax` under disclosed loader-preservation premise (corroboration only; L0 stays 100% machine-faithful).
  - Live results: `fmod.alone` moves **`62/62`** CFG sites off `W0` (`0x180144488` `62 -> 0`, `2` corroborated + `60` re-attributed to their real `rax` frontier, `objdump` verified `0x1801205a4`), `sqlite3.alone` moves **`3/3`** CFG sites off `0x1800d0380` (`3 -> 0`), plus bonus CFG corroborations on `zlib1.alone` (`-1`), `libcocos2d.alone`/`.linked` (`-3`), and `libExtensions.alone`/`.linked` (`-3`).
- **Track 1C — `.text` IAT Jump-Thunk Initializers in Mutable Callback Tables (`ir-cli/src/inspect/executable.rs`, `ir-index/src/whole/codeptr/flow/writers.rs`):**
  - Recognizes verified RIP-relative `.text` IAT jump thunks (`ff 25 <disp32>`) stored in mutable callback global tables and resolves them cleanly to their bound import targets (corroborated, never `Exhaustive`).
  - Live result: `sqlite3.alone` **`open 908 -> 772` (`-136`, `-15.0%`)**, `corroborated 1,569 -> 1,705` (`+136`, `135` `.text` IAT thunks + `1` CFG site; `objdump` verified `0x18000355d` / `0x180003573`).
- **Track 1D — Opt-In Positive-Slot / Cross-Receiver Installed Virtual Crossings, R39 P2 R5 Closures & Oracle 1A (`installed.rs`, `whole/codeptr/flow/installed.rs`, `heap.rs`, `oracle/returns.rs`):**
  - Admits non-cleanup positive-slot and cross-receiver live virtual calls strictly under `--observed-vptr-stability` while closing all 3 R39 P2 R5 soundness items (formal-register constructor barrier tracking, `(table, slot)` exact virtual crossing validation, linked may-write projection through local wrappers) and adding 2 concrete `ir_eval::Executable` Oracle 1A tests + 3 mutant kills.
  - Live results: `GeometryDash.linked+optin` **`open 23,677 -> 23,470` (`-207`)**, `corroborated 10,803 -> 11,010` (`+207`), `installed 2,445 -> 2,653` (`+208` newly corroborated cross-receiver/positive-slot sites minus `1` sound R39 P2 R5 tightening at `0x1403e9ab0 @ 0x1403e9ad7`; `objdump` verified `0x14004d32c`). On `libExtensions.linked+optin`, `+3` CFG wins offset `8` sound R39 P2 R5 tightenings (`inst 8 -> 0`, intervening call clobbers).
- **Track 2 — Five Confirmed CLI & Presentation Bug Fixes (`why/*`, `query/*`, `display.rs`, `brief/*`, `pseudo/calls.rs`, `mcp.rs`):**
  - `B1/B2`: Unified `--entry` / `--function` / `--symbol` and `--site` coordinate resolution (`0x`/`0X`, optional `/ctxN`, strict validation rejecting malformed coordinates like `0x1000/ctx+1`) across CLI and MCP (`explain_why` regex parity).
  - `B3`: Rendered all `Pc` values as hex (`0x...[/ctxN]`) in `why --format text` (zero raw decimal PCs).
  - `B4`: Reported accurate `native_return_encoding` guidance on unmodeled native returns (zero misleading `trace-diff` guidance).
  - `B5`: Formatted linked-DLL targets cleanly as `dll+0xRVA (0xNativeVA)` across `query --callers`, `--function`, `--open-breakdown`, `--format brief`, and `--format pseudo` (including edge-only fallback in archive and QIDX sessions; `--pseudo-strict` body parity preserved).
- **Quiet-Host Certification (`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`):**
  - Solver pin exit `0`; `cargo clippy --locked --workspace --all-targets -- -D warnings` `0` warnings; `tools/fast_gate.sh` green; full workspace `2,775 passed, 0 failed, 34 ignored` (strict zero-failure including all `87/87` `mcp.rs` and `13/13` `link.rs` tests); Lean 4 `17/17` (`0` escapes); native x86 diff `1/1`; release `ir-fuzz` `46/46`; extended `codeptr`/`slot_join` ×3 seeds; live `emerald_receipt` `3/3` & `x86_benchmarks` `3/3`; Python `tools/trace` `17/17` & `contracts/runtime` `10/10`; `21/21` `j1 == j12` determinism; `8/8` warm reuse (`0` misses); `4/4` live `trace-audit` v2 (`0` discrepancies, `0` ambiguous); `5/5` CLI == MCP parity.

## Round 39 freeze and live certification

Frozen Rust commit on `master`: `aea0e313346cdcfb5ff0b6fa36270ca77a1ad239`.
Release `custom-ir` SHA-256:
`2d817e3e878858425d92adc1bdab18be0ec5e0635dff0d178436f04d7d2635ce`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
Clean single-version cutover to **Schema V25** (`CURRENT_SCHEMA_VERSION = 25`)
and **QIDX v10** (zero legacy V24 / v9 shims).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round39-aea0e31-evidence.tar.gz`
(8,750,423 bytes; SHA-256
`6fa4663bd9b162d3301cab012d4cc3e40f38535606d5e0675967048e2fc857b9`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
16 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, and `cert_b_summary.json`), 0 commercial PE indexes, and 0 guest
binaries. See [PROFILE §41](PROFILE.md#41--round-39) for full measurement
tables.

### Implementation summary (3 pillars: V25 Consolidation, Witnessed Installed-Table Returns & Cross-Binary Unlocks)

- **Pillar 1 — Clean Schema V25 + QIDX v10 Consolidation (`-2,796` net LOC at P1 before P2/P3 additions, `0` recall regressions):**
  - Retired the zero-witness R37 opt-in L3 `vptr` lifetime interpreter (`immutable.rs` + `lifetime.rs` + `VptrCheck` / `FactoryCheck` / `counter_stores`) after empirical verification confirmed `0` unique live witnesses across all 8 corpora.
  - Extracted shared stack/span coordinate helpers (`ir-analysis/src/memory.rs`) without conflating alias policies, replaced the manual `reuse.rs` allowlist/blacklist with compile-time exhaustive `component_fields!` typed pre-join partitioning, unified export placement/prefix & compact V25 diagnostics, and tightened Oracle 1A (`12/12` true prover-boundary mutant kills across `ir-analysis` + `ir-index`).
- **Pillar 2 — Witnessed Installed-Table Return Summaries & Expanded Concrete Oracle 1A (`crates/ir-index/src/installed.rs`, `whole/codeptr/flow/installed.rs`, `ir-analysis/src/codeptr/flow/arms.rs`, `oracle/returns.rs`):**
  - **2A (Producers & Prefix Audit):** Models non-null return arms across multi-level wrappers, constructors, lazy singletons, and secondary subobjects (`214` `libcocos2d` exported producers, `21` `libExtensions` exported producers, `142` local `GeometryDash` producers), plus prefix-export fixes (`MAX_WORDS` raised `128 -> 512`, non-`.pdata` leaf admission for `0x1800c3780`, exact `bind_prefix` sealing).
  - **2B (Strictly Separated Consumer Tiers):**
    - *Default Ordinary Tier (zero new premises):* Consumes witnessed installed-table returns across straight zero-crossing paths (`GeometryDash.linked` **`+1,069` `Open -> Corroborated`**, `1,264` installed sites, **`+61` `Exhaustive`**; while honestly reopening `867` pre-existing ordinary local sites that crossed unresolved calls for strict soundness; net `-221` open).
    - *Opt-in `--observed-vptr-stability` Tier (separately labeled & disclosed across CLI, MCP, `query`, `why`, `pseudo`, `diff`, `trace-audit`):* Permits witnessed import/virtual call crossings with ordered predecessor-chain verification (`GeometryDash.linked+optin` **`+2,234` `Open -> Corroborated`**, `2,445` installed sites, `1,181` opt-in conditional sites, **`-1,402` net open**; `libExtensions.linked+optin` **`+8` `Open -> Corroborated`**).
  - Expanded Concrete Oracle 1A (`oracle/returns.rs`, real `ir_eval::Executable` L1 execution) with compositional multi-formal aliasing, 3-way constructor/forwarding/ordinary-fallback matrix, and `5/5` non-vacuous mutant kills plus repaired-seal V25 + QIDX v10 archive tamper tests.
- **Pillar 3 — Cross-Binary Unlocks Across x86-64, MIPS O32 & ARM/Thumb (`frame/loans.rs`, `whole/codeptr/flow/writers.rs`, `whole/codeptr/flow.rs`):**
  - **3A (Return-Word & Link Recovery, guarded by Oracle 1B):** Admitted non-overlapping Win64/SysV `pointer_store` home writes, MIPS O32 trap-guarded multi-block prologue spills, and ARM/Thumb link-register loans (**`+81`** unique verified `MachineReturn` recoveries across all 3 ISAs: `GD +50`, `fmod +9`, `sqlite3 +5`, `rust_hard +5`, `emerald +5`, `sm64 +3`, `libcocos2d +2`, `libExtensions +2`; **81/81 exact machine instruction bytes verified**: `73/73` `0xC3` on x86-64, `3/3` `03e00008` on MIPS O32, `5/5` `1eff2fe1`/`7047` on ARM/Thumb).
  - **3B (SM64 Diagnostics & C/Embedded Callback/Trampoline Unlocks):** Eliminated SM64 `no_diagnostic` completely (`323 -> 0`, 100% open-site visibility across `320` remaining sites via `diagnose_unmapped`), added parameter-backed wide `bv128` static-table copy witnesses (`sqlite3.alone` **`open 1,584 -> 908` (`-676`, `-42.7%`)**, `corroborated 896 -> 1,569` (`+673`), `exhaustive 91 -> 93`), and ROM-backed embedded trampoline provenance (`emerald` `+1` corroborated `_call_via_rN` site at `1:0x8122024` with 6 targets; `fmod` `-6` open; `rust_hard` `-4` open).
- **Quiet-Host Certification (`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`):**
  - Solver pin exit `0`; `cargo clippy --locked --workspace --all-targets -- -D warnings` `0` warnings; `tools/fast_gate.sh` green; full workspace `2,670 passed, 0 failed, 34 ignored`; Lean 4 `17/17` (`0` escapes); native x86 diff `1/1`; release `ir-fuzz` `46/46`; extended `codeptr`/`slot_join` ×3 seeds `600/600`; live `emerald_receipt` `3/3` & `x86_benchmarks` `3/3`; Python `tools/trace` `17/17` & `contracts/runtime` `10/10`.
  - Determinism: `20/20` `j1 == j12` byte-identical across all 11 non-PE, 7 PE, and 2 Opt-in targets; `8/8` warm SCC reuse byte-identical with `0` misses (`45,592` reused SCCs); CLI == MCP `--open-breakdown --by-loss` `5/5` exact parity; live `trace-audit` v2 `0` discrepancies / `0` ambiguous across all 4 ELFs (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open).
  - Hygiene: `0` new external crate deps (`Cargo.toml`/`Cargo.lock` untouched), `0` new `unsafe` outside `crates/ir-cranelift/`, `git diff --check` clean, `0` lost `Exhaustive` or `MachineReturn` sites across all 13 corpora.

## Round 38 freeze and live certification

Frozen Rust commit on `master`: `04c427030be5af8e1c54847dfb241738c2f51fb4`.
Release `custom-ir` SHA-256:
`03439cccce4f2397aa2e49422d9f8c1720aace143caa04868062bb827a8e6fbe`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
**Schema V24** (`CURRENT_SCHEMA_VERSION = 24`) and **QIDX v9** remain
strictly frozen (zero schema or wire-format churn).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round38-04c4270-evidence.tar.gz`
(8,773,369 bytes; SHA-256
`e6ed6190237c70a6fe04e38d9cf596a0a233f0448d3e29735f37f9cc95a939cd`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
17 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, and `cert_b_summary.json`), 0 commercial PE indexes, and 0 guest
binaries. See [PROFILE §40](PROFILE.md#40--round-38) for full measurement
tables.

### Implementation summary (4 pillars: Oracles, Observability, Root-Cause Fixes & Simplification Audit)

- **Pillar 1 — Concrete L1 Differential Oracles 1A & 1B (`0.37s` debug runtime, `12/12` mutant kills):**
  - Built **Oracle 1A** (`crates/ir-index/src/whole/codeptr/flow/tests/oracle.rs`, `7` tests, `0.24s`) driving real `ir_eval::Executable` L1 execution across the `7×7×2×2` Cartesian aliasing matrix (`immutable.rs`, `writers.rs`, `disjoint_local`) plus `160+` seeded concrete-heap/FP/frame/overflow/escape programs with `8` non-tautological proof-boundary mutant kills.
  - Built **Oracle 1B** (`crates/ir-analysis/src/frame/oracle_tests.rs`, `4` tests, `0.13s`) executing concrete return-slot / stack-frame programs across `WIN64` & `SYSV` × `AbiPrivateLocals` / `StrictFlatMemory` covering late canaries, indexed loads vs. writes, private pointer spills, outgoing stack arguments, and indirect tail pointers, with `4` proof-boundary mutant kills.
- **Pillar 2 — First-Rejection Observability (V24 Frozen) & Live Epistemic Check:**
  - Added `--open-breakdown --by-loss` across CLI and MCP (`query/open_breakdown/by_loss.rs`, byte-identical JSON & text parity), exact `budget_exhausted` sub-tags (`0` null tags across all 5,435+ sites), compact first-rejection diagnostics (`return-site-encoding`, `stack-reject`, `factory-reject`) surfaced in `why` and evicted before archive evidence on row-size limits, and distinct site vs. image work attribution.
  - **Live `(A)` epistemic findings (5 binaries + `cocos-w64-l3`):**
    1. Proved `effects.host_observer = true` on `CCNode`/`CCSprite`/`CCLabelBMFont` constructors is **100% real** (`CCNode::CCNode` at `0x180002680` has 3 virtual calls at `0x1800027a0`, `0x1800027bb`, `0x1800027dc`) and `CCNode::create` / `CCSprite::createWithSpriteFrame` already stop earlier at `positive_home_spill` (`bb1:3`). Triggered managerial circuit breaker: left `host_observer` and factory exports untouched.
    2. Proved GD's `budget_exhausted` (`5,100` sites, `0` null tags) was split into `register_queue = 2,840` (`251` fns), **`slice_fuel = 1,370` across just `29` large functions** (whole-body drop from one shared `1 << 19` counter), `operand_depth = 426`, and `work = 312`.
    3. Measured `return-site-encoding` (`3,467`: `pointer_store 1,294`, `non_entry_canary 787`, `argument_conflict 636` [verified genuine loop-carried stack pointer on `0x140005660`], `stack_unknown 459`) and `stack-reject` (`4,560`: **`no_sp_base 2,765`**, `exposed 1,758`).
- **Pillar 3 — Sound Root-Cause Fixes Guarded by Oracles 1A/1B:**
  - **3A (`frame.rs`):** Separated read-only `Fact::StackUnknown` loads from writes (clearing `scoped`/`save_reads`/`restore_writes` and keeping slots `Escaping` so dead-store elimination is never enabled), generalized prologue canary dominance & reachability beyond `BlockId(0)`, and admitted exact negative-local pointer spills under `AbiPrivateLocals` strictly when no unknown writes, loans, reachable calls, or tail transfers exist.
  - **3B (`codeptr/flow.rs`, `flow/stack.rs`):** Generic affine register coordinate tracking (`SP` + callee-saved FP bases with zero hardcoded arch register IDs), point-sensitive may-escape taint (exposing on `RegisterEffect::Clobber`), and full `open_call_preservation` premise propagation across calls into reloads, static returns, cursor checks, and `fresh.rs`.
  - **3C (`codeptr/flow.rs`, earned by 2C):** Per-query isolated fuel pools (`Slice::query`) keeping exhausted store addresses conservatively unknown (`address = None`) without abandoning entire function bodies, plus consistent `SliceFailure::Budget(_)` veto across `flow.rs` and `writers.rs`.
  - **Live cross-architecture A/B vs. R37 (`--jobs 12`):** `-790` net `open_indirect`, `+482` net `partial_indirect`, `+1` `closed_indirect` (`rust_hard` RIP-rel jump verified in `objdump`), and **`+321` newly recovered `MachineReturn` sites across all 3 architectures** (`GeometryDash.linked` `-650` open / `+488` partial / `+173` MR; `libcocos2d` `-61` open / `+61` MR; `emerald` ARM/Thumb `-61` open / `+61` MR; `libExtensions.linked` `-6` open / `+6` MR; `rust_hard` `-5` open / `+1` closed / `+6` MR; `sm64-default` MIPS O32 `-5` open / `+5` MR; `c_sys_medium` `-2` open / `+2` MR; `fmod` `-1` open / `+2` MR; `sqlite3` `+5` MR and `-6` partial from sound budget-exhausted store veto). All **255/255** newly recovered x86-64 `MachineReturn` PCs independently verified as byte `0xC3`; `0` lost `Exhaustive`, `0` `Open → Exhaustive`, `0` lost `MachineReturn`. Sub-bucket kills: `non_entry_canary` `787 → 75` (`-90.5%`), `no_sp_base` `2,765 → 73` (`-97.4%`), `slice_fuel` `1,378 → 2` (`-99.9%`).
- **Pillar 4 — Independent Architectural Health & Simplification Audit (Astra + Sol Memos):**
  - Measured `10,760 LOC` across the core frame/flow/ownership cluster (`3,774 LOC` in factory/freshness/immutable/link/ownership alone). Both independent memos converged on Round 39's top consolidations: (1) unify the 3 parallel stack-coordinate/may-taint solvers (`~180–250 LOC`), (2) unify local slice traversal & typed budget accounting (`~100–230 LOC`) with per-block memoization targeting `register_queue`, (3) share `Span`/rebasing coordinate algebra without merging alias policy (`~100–160 LOC`), (4) freeze or retire the opt-in L3 vptr lifetime interpreter (`1,134–1,484 LOC`), and (5) replace parallel `reuse.rs` allowlist/blacklist with a typed pre-join payload (`~50–80 LOC`).

### Certification gates (quiet host, `MemoryMax=32G`, `MemorySwapMax=0`, exit 0)

- `../sat_solver`: untouched at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`; `tools/check_solver_pin.sh` exit `0`.
- `custom_ir`: Locked Clippy (`--all-targets -- -D warnings`): `0` workspace diagnostics; `tools/fast_gate.sh`: `952 Rust + 9 Python` passed; Concrete Oracles: `4 + 7` passed in `0.37s` total, `12/12` mutant kills passing; full unfiltered `cargo test --locked --workspace --no-fail-fast`: **2,729 passed, 0 failed, 34 ignored** (`+37` vs. R37).
- Lean 4 proofs (`ir-lean -- --ignored`): **17/17 passed**, `lean_escapes = 0`.
- Native x86 differential (`native_differential -- --ignored`): **1/1 passed** (`9.33s`).
- Release fuzz & mutants (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`): **46/46 passed, 0 failed**.
- Extended `codeptr` & `slot_join` `--include-ignored` ×3 seeds (`0x1`, `0x5eed2121`, `0xdee95eed`): **185/185 passed ×3 (`555/555`), 0 failed**.
- Live & Python suites: `emerald_receipt` (`3/3`), `x86_benchmarks` (`3/3`), `tools/trace` (`17/17`), `contracts/runtime` (`9/9`): all passed.
- Determinism & reuse: **15/15** `j1 == j12` byte-identical (`11` non-PE + `4` PE); **7/7** cold/warm SCC reuse byte-identical with **`0` warm misses** (`45,289` reused SCCs total).
- Pillar 2 CLI == MCP `--open-breakdown --by-loss` parity: **3/3** byte-identical JSON & text (`rust_hard`, `libcocos2d.alone`, `c_sys_medium`).
- Dynamic-ELF numeric admission: **5/5** `numeric_admitted: true`; live Linux `trace-audit` v2 (`--call-samples`): `0` discrepancies, `0` ambiguous across all 4 ELFs.
- Hygiene: `0` Lean escapes, `0` new `unsafe` outside `crates/ir-cranelift/`, `0` new external crate dependencies (`Cargo.toml` / `Cargo.lock` untouched), `0` production target/game/benchmark/symbol literals.

## Round 37 freeze and live certification

Frozen Rust commit on `master`: `6a18f3e3d6691c20d37649097def0d62115caa33`.
Release `custom-ir` SHA-256:
`b0d173411ec55f34672e9ed86ae3c0f77264eb60990ab358669bab06b2b6a79e`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
Clean single-version cutover to **Schema V24** (`CURRENT_SCHEMA_VERSION = 24`)
and **QIDX v9** (zero legacy V23 / v8 shims).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round37-6a18f3e-evidence.tar.gz`
(8,739,070 bytes; SHA-256
`3f3f7bf1a28ef91a42b2e7f2c7cf6f04ebdcefbd037ca82ddaf3e7c9f8df3587`).
Fresh extraction passed `sha256sum -c sha256sums.txt` (exit 0):
20 regular files (all 11 approved non-PE `j1` indexes, quiet-host certification
logs, non-PE before/after `pseudo` + Kuna reference, and `stress_qidx.json`),
0 commercial PE indexes, and 0 guest binaries. See
[PROFILE §39](PROFILE.md#39--round-37) for full measurement tables.

### Implementation summary (4 architectural pillars + unified V24 / QIDX v9)

- **Pillar 1 — Real-binary indirect-call & object-flow recall, opt-in L3 `vptr_immutable_post_ctor` & Schema V24 / QIDX v9:**
  - Added coordinate-keyed parameter/struct callback writer accounting (`whole/codeptr/flow/writers.rs`, no raw-offset merging), initializer/container escape & exclusive-freshness proofs (`flow/fresh.rs`), opt-in L3 `--vptr-immutable-post-ctor` with multi-block constructor preservation and bounded lifetime-counter/guard verification (`flow/immutable.rs`, `flow/immutable/lifetime.rs`, `ownership/proof.rs`), live per-kind query caps (`query/objects/live.rs`), and full archive + QIDX validation parity (`contracts/runtime/make_project.py` updated to V24).
  - **Live results & 20-site manual disassembly audit:** Default sound tier reduces `open_indirect` with `0` lost `Exhaustive` and `0` unsound `Open → Exhaustive` promotions: `sqlite3.alone` `1,595 → 1,583` (`-12`, `flow_sites 841 → 853`, cumulative `-853` / `-35.0%` vs. R35), `libcocos2d.alone` `739 → 732` (`-7`, `flow_sites 0 → 7`), `fmod.alone` `1,540 → 1,534` (`-6`, `flow_sites 3 → 9`), and under `win64.jsonl` `libExtensions.linked` `365 → 357` (`-8`, `flow_sites 157 → 165`) and `GeometryDash.linked` `25,981 → 25,725` (`-256`, `flow_sites 4,955 → 5,211`). On `--vptr-immutable-post-ctor` (L3), rejecting unproved opaque external allocators during soundness review preserved 100% soundness (`0` false positives; Cocos2d's statically linked `operator new` wrapper around `malloc` + `_callnewh` needs loop-carried allocator freshness in Round 38 to unlock linked Cocos factories). All 20 manually disassembled sites across `GeometryDash`, `libExtensions`, `libcocos2d`, `fmod`, and `sqlite3` matched `objdump` 100%.
- **Pillar 2 — Sound dynamic-ELF numeric admission (`readonly` vs. `eval_readonly`) & cross-pillar taint isolation:**
  - Separated static dispatch bytes (`readonly`) from concrete loader-immutable bytes (`eval_readonly`, excluding synthetic `.got.plt` / lazy-binding slots and `[DT_PLTGOT, DT_PLTGOT + 24)` on stripped sectionless ELFs) via `eval_readonly_sha256` + `elf_views_sha256` in `ImageAdmission` (V24) and transitive `static_only_reads` taint propagation.
  - Closed cross-pillar soundness boundaries: synthetic-GOT-dependent calls cannot promote to `Exhaustive` (`rust_hard` `closed 1,634 → 163, partial 162 → 1,633, open 163 → 163`; `cpp_hard` `closed 25 → 0, partial 14 → 39, open 9 → 9`), cannot leak into `CallEdge.args` / `trace-audit` / `pseudo` transfer proofs, linked exported scalar returns, failed-caller `Direct` edges, conditional L3 proofs, or `callers_closed=true` archive proofs. Also fixed N64 `audit --arithmetic-anomalies` / `--dead-branches` to validate actual ROM slices via `VerifiedBoot` and aligned CLI/MCP `pseudo` admission gates.
  - **Live results:** All 5 dynamic Linux ELFs (`c_sys_easy`, `c_sys_medium`, `c_sys_hard`, `cpp_hard`, `rust_hard`) flip from `numeric_admitted: false` → **`true`** (`rust_hard` unlocks `7` range inspections + `2` return ranges; `c_sys_easy` and `c_sys_medium` unlock return ranges and live `check --private-stack --use-caller-ranges --bounds return:rax`: `g_st_idle` `[0, 10]`, `g_st_hdr` `[20, 99]`).
- **Pillar 3 — Warm-build speed & archive-size recovery, `tools/fast_gate.sh` & partition roundtrip tests:**
  - Coalesced adjacent exact `GlobalFootprint` ranges, deduplicated component/function reuse serialization, parallelized gzip/index read-write and warm SCC replay (`whole/reuse/archive.rs`), and added `tools/fast_gate.sh` (`~11s` warm, including all 163 pseudo tests + 9 Python contract tests) plus primary + structural-leaf partition composition roundtrip tests.
  - **Live results (quiet-host paired A/B vs. R36 `2ac436e`, `--jobs 12`):** Warm builds dropped **34–63%** across every major target (`libcocos2d.alone` `6.40s → 2.35s` `-63.3%`, `emerald` `7.67s → 3.61s` `-52.9%`, `sqlite3.alone` `2.41s → 1.29s` `-46.5%`, `fmod.alone` `5.41s → 3.04s` `-43.8%`, `sm64-default` `1.46s → 0.93s` `-36.3%`, `GeometryDash.linked` `19.29s → 12.72s` `-34.1%`); reusable archives shrank **28–48%** (`libcocos2d` `25.9M → 16.0M`, `fmod` `14.1M → 7.4M`, `sqlite3` `6.5M → 3.6M`, `emerald` `21.5M → 13.6M`, `GD.linked` `27.4M → 19.6M`); plain archives shrank across every corpus (`emerald` `9.67M → 7.26M`, `GD.linked` `11.65M → 10.25M`); `41,667` reused SCCs with **`0` warm misses** and `reuse_fallback: false`.
- **Pillar 4 — Region-structured `--format pseudo` & compact presentation (with strict 1:1 parity):**
  - Added pure presentation-layer CFG structuring (`switch` on proved jump tables, diamond merge-to-return folding, clean `if`/`else`), single-use vtable dispatch folding (`entry_rcx->vtable->slot_460`), width-redundant cast elision, compact unindexed contract legends (`[open-call]`, `[ABI]`), and L3 `vptr` badges — leaving L0/L1 IR untouched.
  - **Live results:** **6/6** `--pseudo-strict` outputs are **100% SHA-256 byte-identical** to R36 (`sqlite3_bind_double`, `sqlite3_sleep`, `CCNode::update`, `GD::0x140046310`, `c_sys_easy::step_global_fsm`, `rust_hard::Vm::run`), CLI == MCP `decompile_pseudo` is **byte-identical** (`3,184 B`, SHA-256 `523bc6081302`), and compact `pseudo` shrinks every benchmark cleanly (`sqlite3_bind_double` `37 → 34` lines with direct `return`, `GD::0x140046310` `22 → 19` lines, `step_global_fsm` renders a 5-arm `switch`, `rust_hard::Vm::run` `9,563 → 8,341 B`).

### Certification gates (quiet host, `MemoryMax=32G`, `MemorySwapMax=0`, exit 0)

- `../sat_solver`: untouched at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`; `tools/check_solver_pin.sh` exit `0`.
- `custom_ir`: Locked Clippy (`--all-targets -- -D warnings`): `0` diagnostics; `tools/fast_gate.sh`: green; full unfiltered `cargo test --locked --workspace --no-fail-fast`: **2,692 passed, 0 failed, 34 ignored** (`+54` vs. R36).
- Lean 4 proofs (`ir-lean -- --ignored`): **17/17 passed**, `lean_escapes = 0`.
- Native x86 differential: **1/1 passed** (`0` mismatches).
- Release fuzz & mutants (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`): **46/46 passed, 0 failed**.
- Extended `codeptr` & `slot_join` `--include-ignored` ×3 seeds (`0x1`, `0x5eed2121`, `0xdee95eed`): **427/427 passed ×3, 0 failed**.
- Live & Python suites: `emerald_receipt` (`3/3`), `x86_benchmarks` (`3/3`), `tools/trace` (`17/17`), `contracts/runtime` (`9/9`): all passed.
- Live Linux `trace-audit` v2 (`--call-samples`): `0` discrepancies and `0` ambiguous across all 4 ELFs (`c_sys_easy` `10` closed, `c_sys_medium` `18` corroborated, `cpp_hard` `8` newly witnessed open, `rust_hard` `239` corroborated + `2` newly witnessed open).
- Hygiene: `0` Lean escapes, `0` new `unsafe` outside `crates/ir-cranelift/`, `0` new external crate dependencies (`Cargo.toml` / `Cargo.lock` untouched), `0` production target/game/benchmark/symbol literals.
- Scaling determinism: **39/39** `j1 == j4 == j12` byte-identical; synthetics: **7/7** `j1 == j12` byte-identical (`14/14` zero failures); cold/warm SCC reuse: **8/8** byte-identical, **0 warm misses**, `reuse_fallback: false` (`41,667` reused SCCs total).
- Targeted QIDX v9 query latency (`GeometryDash.linked`, `0x140046310`): `507.3 ms` uncached → **`198.8 / 200.9 ms`** cached (`2.55×` speedup; `1038.5 ms` sidecar build, `112.5 MiB`).

## Round 36 freeze and live certification

Frozen Rust commit on `master`: `eb9bd4cac0c1bbeb989bfd087e889b09bc87769f`.
Release `custom-ir` SHA-256:
`164eaaa2e2f2b7f68c93bff6927c37da06c8db454b3f806ff5b1afdffc188357`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
Clean single-version cutover to **Schema V23** (`CURRENT_SCHEMA_VERSION = 23`)
and **QIDX v8** (zero legacy V22 / v7 shims).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round36-eb9bd4c-evidence.tar.gz`
(11,252,753 bytes; SHA-256
`82eb2ba6a56d19e34f4c85406175ef583f606a3852714e8af056f5f0af7abe42`).
Fresh extraction passed `sha256sum --quiet -c contents.sha256` (exit 0):
14 regular files (all 11 approved non-PE `j1` indexes, `cert_summary.md`,
`r36_evaluation_summary.md`, and `contents.sha256`), 0 forbidden members,
0 commercial PE indexes, and 0 guest magic headers. See
[PROFILE §38](PROFILE.md#38--round-36) for full measurement tables.

### Implementation summary (4 architectural pillars + 6 reusable invariant harnesses, V23 + QIDX v8)

- **Pillar 1 — x86-64 `.rodata` jump tables, opt-in N64 boot-rodata, region-clipped `GlobalFootprint` & Schema V23 / QIDX v8 (`fb9d27d..10b7265`):**
  - Added x86-64 absolute `.rodata` jump-table recognition with unified section-split immutable read boundaries across discovery, SAT fallback, whole-index analysis, and check/audit (plus rolling cross-section pointer-exposure scanning), opt-in N64 `--immutable-boot-rodata START..END`, region-clipped `GlobalFootprint` (`may_read`/`may_write`) with shared archive + QIDX transitive closure admission, and Round 35 lab ergonomics fixes (signed offsets, ABI register names, `.plt` starvation fix).
  - **Live results:** `c_sys_easy::step_global_fsm` resolves **5/5** proved handler targets; `rust_hard` folds **17** open jumps (`open_indirect 180 → 163`, `-9.4%`); `libcocos2d.alone` resolves **24** open jumps (`763 → 739`, `-3.1%`); `SM64` stays sound by default (`328` open) while opt-in `--immutable-boot-rodata 80335b60..803399c4` resolves **82** switch tables (`audit --rom-table-targets` checks all `82` tables / `5,204` OOB entries); `emerald::ReadKeys --blast-radius` tightens from `61` noisy overlaps (R35) to **`5` IWRAM-only globals** (`11/11` bounded writes, `0` `gSprites` bleed); `cpp_hard --arithmetic-anomalies` has `0` `.plt` starvation.
- **Pillar 2 — Confined escape, mutable callback writers, secondary-base vtables & separated fat pointers (`53b3c1e`, `652670f`):**
  - Added `FreshExceptEscapedTo(RegionSet)` + field-scoped preservation, whole-image mutable callback writer sets with explicit `writer_accounting` (`ClosedImageObserved` / `OpaqueOrExternal`), opt-in `--vptr-immutable-post-ctor` (L3), secondary-base vtable installations (`this + off`), and separated `(data_ptr, vtable_ptr)` fat-pointer dispatches.
  - **Live results & 22-site audit:** `sqlite3.alone` corroborates **841** mutable callback sites (`open_indirect 2,436 → 1,595`, **`-34.5%`**, `flow_sites 0 → 841`, `861` `writer_accounting` sites, `0` `open→exhaustive`, `0` lost `exhaustive`; under `win64.jsonl`, `declared` CRT stubs conservatively abstain); `rust_hard` recovers **7** separated fat-pointer call sites + `1` mutable callback writer (`1` sound `exhaustive → open` downgrade on `rust_eh_personality` from ELF section tightening); `cpp_hard` recovers all **3** secondary-base `+24` vtable installations; `GeometryDash.linked` gains **2** new `open → corroborated` sites (`0x1403dcd50@0x1403ddacd`, `0x1404f31d0@0x1404f3290`). Empirically, Cocos2d `create()` factories yield `0/260` (`libcocos2d`) and `0/25` (`libExtensions`) under static-cell confined escape because `CCAutoreleasePool::addObject` appends into a dynamic heap array and virtual `init()` runs before `autorelease()`, and `--vptr-immutable-post-ctor` adds `0` extra corroborations on `GeometryDash.alone` (`25,668 → 25,668`).
- **Pillar 3 — Interprocedural `ReturnRange` & `CallerRanges` + whole-image `--field-deps` (`97d7e62`, `825387e`):**
  - Added bottom-up `ReturnRange` and top-down `CallerRanges` (with certified `callers_closed` & `EntryCoverage` and sparse QIDX incoming-caller witness cones) wired into `audit` and opt-in `check --use-caller-ranges`, plus whole-image multi-hop `query --field-deps` with directional mutation qualifiers, arithmetic/stride preservation, multi-hop forwarded dispatcher guards, and full CLI == MCP parity.
  - **Live results:** `emerald --rom-table-targets` attaches `CallerBound` annotations (`0x82ec818` `r0 <= 255`, `0x860efac` `r1 <= 127`); `emerald --arithmetic-anomalies --max-functions 64` inspects `5` functions with caller ranges and proves **`1` conditional branch exclusion** (`0x8001140/ctx1 bb0 -> bb2`); `query --field-deps` recovers multi-hop direct, 4-hop `via-dispatcher` (`GetBoxMonData2`), and strided array (`Array(2020630)` `stride 44`) chains on `emerald` (`gMain`, `gSprites`) and `GeometryDash.linked` (`0x1407037a8`, `0.25s` cold-process QIDX v8 wall time).
- **Pillar 4 — Dynamic feedback loop & surgical non-structural `pseudo` call-site polish (`fabc3ee..f9a3b05`):**
  - Added `trace-diff` (`--include`/`--exclude`/`--index`, CLI == MCP parity with strict sandboxed trace dir / inline payloads and MCP budget enforcement), `why --indirect-site --trace --verify` (`CorroboratedWithPremise` / `BlockedBy` / `StaticConflict` with independent per-target static derivations), `query --layout --trace` (selector-qualified live instances, ranges, and layout-only supplemental snapshots), and compact non-strict `pseudo` inline corroborated target PCs + header-deduplicated contract legends (`--pseudo-strict` unchanged).
  - **Live results:** `trace-audit` v2 reports `0` discrepancies on `c_sys_medium` (`matched_corroborated=18`), `cpp_hard` (`newly_witnessed_open=79`), and `obf_medium` (`matched_closed=12, newly_witnessed_open=6`); `trace-diff --index` isolates `xor_read`/`buf_read`/`buf_digest`/`xor_digest` with joined `--field-deps` (CLI == MCP byte-identical); `GeometryDash.linked::0x140046310` compact `pseudo` renders in **29 lines / 3,723 bytes** with all 3 inline corroborated target PCs (`0x14067129e`, `0x14003f5c0`, `0x140046360`) while `--pseudo-strict` stays **100% byte-identical** (`82` lines / `5,167 B`, SHA-256 `a45c35b4c6c30b0f804a9ca93c5bbe0a13006d976b867ef99c19d606121fe88a`).
- **Reusable invariant test harnesses (`555a9ed`, `3d95ac9`, `42d2b98..eb9bd4c`):**
  - Added 6 fast (`1.03s` combined debug wall time) permanent harnesses (`bounded_domain`, `contract_matrix`, `abstention`, `semantic_matrix`, `reuse_cone`, `concrete_oracle`) that surfaced and closed 4 QIDX vs. archive validation parity gaps pre-freeze while enforcing sparse QIDX decoding (`full.is_none()`, `0–4` decoded rows).

### Certification gates (quiet host, `MemoryMax=32G`, `MemorySwapMax=0`, exit 0)

- `../sat_solver`: untouched at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`; `tools/check_solver_pin.sh` exit `0`.
- `custom_ir`: Locked Clippy (`--all-targets -- -D warnings`): `0` diagnostics; full unfiltered `cargo test --locked --workspace --no-fail-fast`: **2,638 passed, 0 failed, 34 ignored** (`186` suites).
- Lean 4 proofs (`ir-lean -- --ignored`): **17/17 passed**, `lean_escapes = 0`.
- Native x86 differential: **1/1 passed** (`0` mismatches).
- Release fuzz & mutants (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`): **46/46 passed, 0 failed**.
- Extended `codeptr` & `slot_join` ×3 seeds (`0x1`, `0x5eed2121`, `0xdee95eed`): **411/411 passed, 0 failed**.
- Live & Python suites: `emerald_receipt` (`3/3`), `x86_benchmarks` (`3/3`), `tools/trace` (`17/17`), `contracts/runtime` (`8/8`): all passed.
- Hygiene: `0` Lean escapes, `0` new `unsafe` outside `crates/ir-cranelift/`, `0` new external crate dependencies (`Cargo.lock` untouched; `Cargo.toml` only `[profile.dev] debug = 0`), `0` production target/game/benchmark/symbol literals.
- Scaling determinism: **39/39** `j1 == j4 == j12` byte-identical; synthetics: **7/7** `j1 == j12` byte-identical (`14/14` zero failures); cold/warm SCC reuse: **8/8** byte-identical, **0 warm misses**, `reuse_fallback: false` (`41,618` reused SCCs total).
- 7-binary `--open-breakdown` census: **`29,692`** open sites (**`-884`** net vs. R35's `30,576`: `sqlite3.alone -841`, `libcocos2d.alone -24`, `rust_hard -17`, `GeometryDash.linked -2`).
- Paired quiet-host A/B vs. R35 (`46a619d`, `--jobs 12`): `sqlite3.alone` cold `-1.7%` (`15.88s → 15.61s`), `rust_hard` cold `-0.4%` (`7.82s → 7.79s`), `GeometryDash.linked` cold `+3.0%` (`46.52s → 47.91s`), `GeometryDash.linked + win64.jsonl` cold `-0.9%` (`69.59s → 68.96s`).

## Round 35 freeze and live certification

Frozen Rust commit on `master`: `46a619df1d78b8c8bf4fda38b284f2b877e98f0d`.
Release `custom-ir` SHA-256:
`b6d77116db503aeb3848565e19714a3ccde35b3a7b5a70f557032ecfc909eae4`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`, untouched).
Clean single-version cutover to **Schema V22** (`CURRENT_SCHEMA_VERSION = 22`)
and **QIDX v7** (zero legacy V21 shims).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round35-46a619d-evidence.tar.gz`
(6,322,072 bytes; SHA-256
`40ca6c0e74ea1990ff499dd2a50eb847edb00d5c1a5d29690add01b5ef945dd5`).
Fresh extraction passed `sha256sum --quiet -c contents.sha256` (exit 0):
14 regular files (all 11 approved non-PE `j1` indexes, `cert_summary.md`,
`r35_evaluation_summary.md`, and `contents.sha256`), 0 forbidden members,
0 commercial PE indexes, and 0 guest magic headers. See
[PROFILE §37](PROFILE.md#37--round-35) for full measurement tables.

### Implementation summary (4 architectural pillars, V22 + QIDX v7)

- **Pillar 1 — Sound allocator / factory freshness certificates, linked transport & Schema V22 / QIDX v7 (`815da57`, `9b88d7e`, `13c436b`, `a58e343`, `cd714c7`, `0fc7f43`, `9943f11`):**
  - Implemented sound non-escaping allocation freshness certificates with explicit `allocator.exclusive: true` opt-in isolation contracts in `contracts/runtime/win64.jsonl` / `sysv.jsonl`, symbolic size-forwarding proofs across retry loops, loader-placed `STT_FUNC` (non-`IFUNC`) validation in `contracts/runtime/make_project.py`, cross-DLL linked freshness transport, and strict single-version **Schema V22 + QIDX v7** validation.
  - **Empirical PE finding:** All 3 live MSVC static `operator new` retry wrappers (`0x140673710`, `0x1800e4b60`, `0x18001f040`) prove symbolic size forwarding, while `260/261` (`libcocos2d.dll`) and `25/25` (`libExtensions.dll`) exported `create()` factories (and `18/18` manually audited factory/caller pairs covering `3,203` external-boundary sites) genuinely publish `this` into a global autorelease pool (`0x1800a1340`) before returning; sound non-escape analysis therefore abstains (`0` false-fresh certificates).
  - **Baseline R34 bug fixed:** Passing `win64.jsonl` previously suppressed PE relocation-checked leaf-vtable discovery. Fixing this unlocked `flow_sites` **`0 → 4,918`** (`open_indirect` `30,866 → 25,903`, `-4,963`; `partial_indirect` `3,648 → 8,614`, `+4,966`; `+270` discovered leaf functions; peak cold RSS `-1.9%`; `0` warm misses `15,931/0`) on `GeometryDash.linked + win64.jsonl`, and `flow_sites` **`0 → 156`** (`open_indirect` `560 → 366`, `-194`; `+178` leaf functions) on `libExtensions.linked + win64.jsonl`.
- **Pillar 2 — Whole-image static field index, multi-landmark triangulation & observed layout view (`787e64f`, `fac6a32`, `6a44de8`, `7c34b5a`, `b48b520`, `d4defbd`, `13526e7`, `d0cd059`, `46a619d`):**
  - Added indexed `query --field-accesses` / `--field-writers` (`direct` vs. `via-dispatcher` constant-argument routing), multi-landmark `query --touches [--hops N] [--trace FILE]`, and upgraded `query --layout` (installations, methods, Retypd capabilities, observed fields) with full CLI == MCP parity and QIDX v7 acceleration.
  - Tightened specialized-variant delegation relabeling (`Effects::relabel_leaf_sites`) to certify `leaf.field` against generic summaries, remap sliced delegation hops/terminals to canonical blocks, and drop specialization-folded indirect hops, while retaining validated failed SCC records for zero-miss warm reuse.
  - **Live results:** Pokémon Emerald `--touches 0x04000130 --touches 0x030022e8` isolates `2` candidates (`ReadKeys@0x80005e4/ctx1` at `0` hops and `AgbMain@0x80003a4/ctx1`); `GeometryDash.linked --layout 0x1407037a8` recovers `9` observed fields + installations/methods/Retypd view (`< 2 ms` retained-session, `635 ms` cold-process QIDX open + query); `sqlite3.alone --field-accesses sqlite3_step` reports observed field accesses with exact provenance.
- **Pillar 3 — Round 34 live-lab fixes & whole-binary `custom-ir audit` (`6eb0a6e`, `6277735`, `eec03aa`, `c73425a`, `fa1faf6`, `a5f26cb`, `a86a4db`, `7f3796b`):**
  - **3.1 Live-lab fixes:** Exact `RomTable` modeling in `ir-sat::compare` proves 1,024-byte table-driven CRC-32 (`crc_step`, GCC `-O0`/`-O1` vs. Clang `-O2`) `PROVED EQUIVALENT` (single-byte mutated table `DIVERGENT`); non-strict `--specialize --format pseudo` dead-flag/undefined-flag elision collapses `obf_easy::mba_add` to a **1-line return body** (`18` lines w/ header) and `obf_medium::cff_checksum_transform` to `299` body lines (`328` w/ header, vs. `1,141` in R34); private-frame-safe `--inline-leaves` (with `--closed-image`) inlines `obf_hard::vm_exec` leaf handlers with `eval --ir` parity; 32-bit GBA/MIPS `--specialize --closed-image` works end-to-end (`emerald::ReadKeys` `118` lines w/ header).
  - **3.2 Whole-binary semantic audit (`custom-ir audit`, full sandboxed CLI == MCP parity):**
    - `--outlier-callers`: `sqlite3.alone` `59` outliers across `40` majority groups (`9,356` direct sites); `emerald` `843` outliers across `547` groups (`53,133` direct sites).
    - `--arithmetic-anomalies`: bounded SAT dead-edge (`UNSAT`) + lifter-guard-aware reachable `div0` (`SAT` verified by `ir-eval` replay, cleanly separating x86 `#DE` quotient overflow and MIPS `MIN/-1`).
    - `--rom-table-targets`: scans bounded read-only dispatch tables over out-of-range indices; on live `emerald`, checks `86` bounded tables (`5,504` OOB entries) and flags `35` OOB entries landing in writable EWRAM/IWRAM.
    - `--blast-radius`: intersects stride-preserving bounded global writes against the indexed RAM map (failing closed on unbounded writes) and reports overlapped globals + downstream readers (`emerald --function ReadKeys`: `11` writes, `2` bounded, `61` overlapped global spans).
- **Pillar 4 — Static ↔ dynamic unification foundation (`f834fe1`, `c8ead1a`, `7c34b5a`, `b48b520`, `d4defbd`):**
  - Upgraded `ir-trace` to v2 (`tools/trace/linux_trace.py`, `tools/trace/mgba_trace.lua`, `15/15` Python tests), wired `--trace` into `why --indirect-site` and `query --touches`, enforced strict existential `W ⊆ T ⊆ U` semantics in `trace-audit` v2 (separating `newly_witnessed_open` inventory gaps from true `discrepancies`), and added `check --reach --emit-seed` → `eval --seed` (including sandboxed inline MCP seed replay).
  - **Live `trace-audit` v2 results:** `c_sys_medium` (`matched_corroborated=8, newly_witnessed_open=4, discrepancies=0`), `cpp_hard` (`newly_witnessed_open=11, discrepancies=0` — cleanly surfacing 3 multiple-inheritance secondary-base destructor vtables at `this+24`), `obf_medium` (`newly_witnessed_open=1, discrepancies=0`).

### Certification gates (quiet host, `MemoryMax=32G`, `MemorySwapMax=0`, exit 0)

- `../sat_solver`: untouched at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`; `tools/check_solver_pin.sh` exit `0`.
- `custom_ir`: Locked Clippy (`--all-targets -- -D warnings`): `0` diagnostics; full unfiltered `cargo test --locked --workspace`: **2,514 passed, 0 failed**.
- Lean 4 proofs (`ir-lean -- --ignored`): **17/17 passed**, `lean_escapes = 0`.
- Native x86 differential: **1/1 passed** (`0` mismatches).
- Release fuzz & mutants (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`): **46 passed, 0 failed**.
- Extended `codeptr` & `slot_join` ×3 seeds (`0x1`, `0x5eed2121`, `0xdee95eed`): **342 passed, 0 failed**.
- Targeted live & integration suites (`emerald_receipt` 3/3, `x86_benchmarks` 3/3, targeted `ir-cli` + `ir-sat` 253/253, `tools/trace` 15/15, `contracts/runtime` 7/7): all passed.
- Hygiene: `0` Lean escapes, `0` new `unsafe` outside `crates/ir-cranelift/`, `0` new external crate dependencies (`Cargo.lock` untouched), `0` production target/game/benchmark/symbol literals.
- Scaling determinism: **39/39** `j1 == j4 == j12` byte-identical; synthetics: **7/7** `j1 == j12` byte-identical (`14/14` zero failures); cold/warm SCC reuse: **8/8** byte-identical, **0 warm misses**, `reuse_fallback: false` (`41,627` reused SCCs total).
- Paired quiet-host A/B vs. R34 (`b4a4876`, `--jobs 12`): `GeometryDash.linked` cold `+0.0%` (`43.51s → 43.52s`), warm `+1.7%` (`15.17s → 15.43s`); `sqlite3.alone` cold `-1.3%` / warm `-4.7%` (`-20.8%` warm RSS); `rust_hard` cold `-0.1%` (`-11.3%` cold RSS).

## Round 34 freeze and live certification

Frozen Rust commit on `master`: `b4a48761ef7334c942d5d760afb19f70818ffdec`.
Release `custom-ir` SHA-256:
`4e9dea58a7ee7dcfdda5e83299b6c39904dc3069a8cdeb5b11d8f10d481af74b`.
Sibling `../sat_solver` commit on `main`:
`654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`sat_solver.rev` pinned;
`tools/check_solver_pin.sh` exit `0`).
Clean single-version cutover to **Schema V21** (`CURRENT_SCHEMA_VERSION = 21`)
and **QIDX v6** (zero legacy V20 shims).

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round34-b4a48761ef-evidence.tar.gz`
(5,332,078 bytes; SHA-256
`b824c6590662518309f5827d562ba36fdb5c7ab95724b07abf666d2294034b5c`).
Fresh extraction passed `sha256sum --quiet -c contents.sha256` (exit 0):
14 regular files (all 11 approved non-PE indexes, `cert_summary.md`,
`r34_evaluation_summary.md`, and `contents.sha256`), 0 forbidden members,
0 commercial PE indexes, and 0 guest magic headers. See
[PROFILE §36](PROFILE.md#36--round-34) for full measurement tables.

### Implementation summary (4 architectural pillars, V21 + QIDX v6)

- **Pillar 1 — Demand-driven `../sat_solver` (`sat-smt`) co-design (`ee0e68e..654294b`, `f01ead3`, `af7905f`, `dc69b25`):**
  - Added bounded word-level modular $\mathbb{Z}/2^w\mathbb{Z}$ ring/affine equality reasoning (`sat-smt/src/affine.rs`) handling carries, complementary masks, low-slice shifts, distributive products, and 2-adic divisibility contradictions before bit-blasting, strictly separated from eager DRAT CNF generation.
  - Added prepared incremental assertion families (`Solver::begin_family()` / `end_family()`), caching prepared roots, substitutions, post-cancellation affine anchors, and blasted base CDCL literals; wired into `ir-sat/src/symabs.rs`.
  - Hardened backend soundness and budgets: excluded internal array extensionality, recovery, and FP NaN backing choices from public `Model::assigned()`, public `Term` traversal, and public `Program` evaluator inputs; made array blasting transactional with sticky lifetime gate exhaustion; included engine init/retirement ticks and sibling new-gate budgeting; enforced cumulative `max_ticks` in DRAT mode before publishing verdicts.
  - **Measured 12-workload release-IR benchmark (median of 11):** `8/12 → 12/12` solved; 4 previously tick-limited 64-bit MBA/offset/product queries dropped from `429–997 µs (Unknown)` to `7.1–13.7 µs`; guarded `symabs` bounds improved `874 → 459 µs` (`1.9×`); on `ir-fuzz` 128-bit `sdiv` (`case=51`), `symabs::tighten` solved completely in `74.3M` ticks vs. Round 33's `200M` timeout (`2.7×` faster).
- **Pillar 2 — Symbolic stack specialization & sound Probe-then-Prove (`eb415cd`, `6c56a64`, `c0a5967`, `43a909c`, `b1c89c2`, `9bd42e2`):**
  - Implemented symbolic `entry_rsp + const` private-stack byte forwarding, zero-argument automatic state/VPC discovery, trap-preserving immutable `.rodata` (`eval_readonly()`) load pruning, opt-in verified leaf-handler inlining with blanket forward may-opaque taint safety, `PreciseFaults` observation preservation across lifting modes, and typed diagnostic PC round-tripping in text residuals.
  - Implemented budgeted 64-point Probe-then-Prove algebraic/MBA simplifier (`crates/ir-sat/src/probe.rs`), strictly gated on formal `sat-smt` UNSAT proofs while preserving live register writes and x86 undefined-status validity.
  - **Live results:** `obf_easy` `mba_add` (`76 → 55`, 1 UNSAT 4.2 ms), `mba_sub` (`125 → 63`, 1 UNSAT 4.1 ms), `mba_xor` (`46 → 32`), nested masked address → `base - 8` (3 UNSAT 4.6 ms), sparse point triggers cleanly rejected (`2` & `4` SAT counterexamples, 0 false rewrites); `obf_medium::cff_checksum_transform` zero-arg (`6 → 4` branches, `5,578 → 1,375` steps, 14 immutable reads pruned); `obf_hard::vm_exec` ptr+len only under sound partial-RELRO mutability (`12,216 → 5,203` / `4,960` explicit `rsp` for len 35; `18,915 → 8,122` / `7,879` explicit `rsp` for len 55); `63/63` native vs. `eval --ir` matches including 9 faults, `40/40` CLI == MCP byte parity.
- **Pillar 3 — Cross-pillar composition & Round 33 lab ergonomics (`159a40e`, `6c56a64`):**
  - Composed bounded specialization inside `custom-ir compare` with explicit `--zero-extend` entry premises enforced in both SAT and concrete replay: GCC `-O0` rolled vs. Clang `-O2` unrolled 8-iteration `crc_step` proved `Equivalent` (19 residual blocks), while without `--zero-extend rsi:8` replay soundly caught Clang's 32-bit read divergence at `rdi=0x100, rsi=0x100`; mutated `crc_step` proved `Divergent` with readable hex witnesses (`rdi = 0xb8832100, rsi = 0x80` → `rax = 0xed000001` vs. `0xed000000`).
  - Pure semantic multi-return `check --bounds return:REG` (zero literal `return:` label fallback): `sqlite3_strnicmp` and `c_sys_medium::buf_digest` both proved `[0, 0xffffffff]` with SAT-backed `--require-reachable` witnesses in 1 SAT call each.
  - Sound `pseudo` readability polish (`- 0x8`, `bv64 *entry_rdi = ...`, `--pseudo-strict` byte-identical, `149` pseudo tests) and unified MCP schemas (`isError: true` on `Outcome::Refuted`, flat/grouped mutual-exclusion constraints, 100% CLI == MCP parity).
- **Pillar 4 — Schema V21 / QIDX v6, cross-DLL value-flow, bounded extents & singleton registries (`2e80628`, `64e403a`, `c0a5967`, `479b5f2`, `43a909c`, `b1c89c2`, `9bd42e2`):**
  - Implemented bounded callee pointer-access extent summaries (`ir-analysis/src/codeptr/flow/extent.rs`), cross-DLL `--link` dispatch-stamp transport with relocation-checked prefix validation and explicit alias/nested-writer vetoes, whole-image singleton global write accounting with fail-closed abstention and runtime-override disclosure, strict QIDX row & in-memory SCC ABI/width validation, and evidence-backed observed object-layout views in `query` / `why` (CLI == MCP).
  - **Honest live census after full soundness auditing:** `GeometryDash.linked` cold `-1.9%` wall (`50.69s → 49.75s`), `-4.2%` RSS (`3.56 → 3.41 GiB`), `flow_sites` `5,197 → 5,209` (`+12` net verified cross-DLL singletons with explicit `open_call_preservation` + `linked_library` disclosure, `0` Exhaustive changes). Whole-image singleton write accounting honestly reopened `846` previously-corroborated ordinary field joins (`841` in `sqlite3.alone`, `3` in `fmod.alone`, `1` in `libcocos2d.alone`, `1` in `rust_hard`) where runtime writes lacked complete accounting, and empirically identified **allocator/factory freshness certificates** as the exact Round 35 primitive needed to soundly unlock the remaining `~4,100` cross-DLL factory sites across intervening calls (`96.45%` of caller-vetoed sites) and nested writers (`1,006` exporter-vetoed sites).

### Certification gates (quiet host, `MemoryMax=32G`, `MemorySwapMax=0`, exit 0, total `1,435.39 s`)

- `../sat_solver`: Clippy (`-D warnings`) clean; workspace tests (incl. DRAT): **412 passed, 0 failed, 7 ignored**; `tools/check_solver_pin.sh`: exit `0`.
- `custom_ir`: Locked Clippy (`--all-targets -- -D warnings`): `0` diagnostics; full unfiltered `cargo test --locked --workspace`: **2,434 passed, 0 failed, 34 ignored**.
- Lean 4 proofs (`ir-lean -- --ignored`): **17/17 passed**, `lean_escapes = 0`.
- Native x86 differential: **1/1 passed** (`0` mismatches).
- Release fuzz (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`): **44 passed, 0 failed, 2 ignored**.
- Extended `codeptr` (100/100 × 3 seeds) and `slot_join` (1/1 × 3 seeds `0x1`, `0x5eed2121`, `0xdee95eed`): all passed.
- Targeted suites (`emerald_receipt` 3/3, `x86_benchmarks` 3/3, targeted `ir-cli` 126/126, targeted `ir-sat` 33/33, `trace_adapters` unittest OK): all passed.
- Hygiene: `0` Lean escapes, `0` new `unsafe` outside `crates/ir-cranelift/`, `0` new external crate dependencies.
- Scaling determinism: **39/39** `j1 == j4 == j12` byte-identical; synthetics: **7/7** `j1 == j12` byte-identical (`14/14` zero failures); cold/warm SCC reuse: **8/8** byte-identical, **0 warm misses**, `reuse_fallback: false` (`41,679` reused SCCs).
- Trace audits: `c_sys_medium` (`matched_corroborated=6, discrepancies=0`), `cpp_hard` (`newly_witnessed_open=4, discrepancies=0`).

## Round 33 freeze and live certification

Frozen Rust commit on `master`: `0f5e5b29d327c10cdc104e78773c6a12118e6d58`.
Release `custom-ir` SHA-256:
`d859eae00fa321133e09ef6d049b76c66269a7014de06a4d97796f305689080c`.
Sibling `../sat_solver` commit: `ee0e68e03ec70070d096230c3e85eced8e608267` (clean, untouched).
Schema V20 (`CURRENT_SCHEMA_VERSION = 20`) and QIDX v5 remain unchanged.

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round33-0f5e5b29d3-evidence.tar.gz`
(5,905,962 bytes; SHA-256
`a7e34b0c8016f34965274d7ac2b39e0fd79491c321633a4e61ace425e24091a5`).
Fresh extraction passed `sha256sum --quiet -c contents.sha256` (exit 0):
14 regular files (all 11 approved non-PE indexes, `cert_summary.md`,
`r33_evaluation_summary.md`, and `contents.sha256`), 0 forbidden members,
0 commercial PE indexes, and 0 guest magic headers. See
[PROFILE §35](PROFILE.md#35--round-33) for full measurement tables.

### Implementation summary (4 architectural pillars, V20 + QIDX v5, zero format churn)

- **Pillar 1 — Shared memory/region/multiplicity model, object-lifetime heap flow & actionable `why --indirect-site`:**
  - Added `crates/ir-analysis/src/memory.rs`, `crates/ir-index/src/whole/codeptr/flow/{stack,parameters,constructor}.rs`, `crates/ir-index/src/flow_loss.rs`, and `crates/ir-cli/src/why/indirect.rs` (with sandboxed MCP parity).
  - Replaced function-wide stack-escape vetoes with exact native-coordinate private stack forwarding (`stack_escape_veto` dropped `9,940 → 0` on `GeometryDash.linked`, `170 → 0` on `fmod.alone`, `103 → 0` on `sqlite3.alone`) and two-tier `ProbeMode::{Strict, Conditional}` preservation.
  - **Live census (0 existing `Open → Exhaustive` transitions, 0 lost `Exhaustive` sites):**
    - `GeometryDash.linked`: `flow_sites` rose `3,723 → 5,197` (**+1,474; +39.6%** over R32; 99.5% singletons, `p50/p90/max = 1/1/10`), `open_indirect` dropped `27,217 → 25,743`, discovering `+65` functions (`15,918 → 15,983`), at **+0.7% cold wall** (`39.17s → 39.45s`) and **+1.0% warm RSS** (`1,457,588 → 1,471,708 KiB`).
    - `libExtensions.linked`: `flow_sites` rose `47 → 164` (**+117; 3.5×**), `+24` functions (`1,000 → 1,024`).
    - `fmod.alone`: `flow_sites` `2 → 3` (**+1**), `open_indirect` `1,538 → 1,537`, `+7` functions (`3,873 → 3,880`).
    - Dual frozen 100-site anchored holdouts (over R32-remaining open anchored slots): `7/100` original, `6/100` blind (all singletons; honestly reported below `10/100`). Manual disassembly witness audit verified 14 corroborated sites + 1 widest (cardinality 10) + 2 honestly reverted to Open + 3 controls + 1 `why` site.
- **Pillar 2 — Goal-directed tactic engine & recurrence loop-invariant synthesis (`ir-sat`):**
  - Added `crates/ir-sat/src/check/tactic.rs` (`Goal`/`Tactic`/`Premise`/private verifier-gated `CheckedClaim` + deterministic JSONL `--tactic-telemetry`), upgraded `check/{induction,replay}.rs` and `houdini.rs`, and enforced CFG-closure gating across universal machine claims in `check.rs`, `why.rs`, and `mcp.rs`.
  - Automatically discovered and proved loop assertions and scalar bounds with zero hand-written invariants across `emerald` (`StringCopyN` `[0,254]`, non-vacuous `--ram --private-stack --require-reachable`, CLI == MCP 3,728 B), `sqlite3.dll` (`sqlite3_stricmp` read address `[0x1800d4f10, 0x1800d5010)`), `fmod.dll` (`0x180042d57` modular alignment & `0x1800491d0`), and `c_sys_{easy,medium,hard}`.
- **Pillar 3 — General polyvariant binding-time partial evaluation (`ir-passes::specialize`):**
  - Upgraded `crates/ir-passes/src/specialize.rs` + `specialize/{control,facts,leaf}.rs` with static-control polyvariant cloning, loop memoization/widening, concrete byte-RAM forwarding, and verified leaf transfer under explicit `--closed-image`; hardened `crates/ir-cli/src/eval_status.rs` with exact per-SSA-value dynamic `bv1` x86 status validity instrumentation and scoped inline root `--input` bindings to the inline root frame in `crates/ir-eval/src/sandbox.rs`.
  - Unfolded `obf_medium::cff_checksum_transform` (`4,319 → 254` steps, `-94.1%`, `memo_hits=3, widened=21`) and specialized `obf_hard::vm_exec` (`vm_verify_token`: `17 → 0` conditional branches, `19,113 → 2,862` steps [`15.0%`]; `vm_mix_pair`: `17 → 0` branches, `12,414 → 1,855` steps [`14.9%`]), with 14/14 differential eval matches (incl. fault PCs), 3/3 acyclic `opt --validate` passes, and CLI == MCP parity.
- **Pillar 4 — Cross-build relational behavioral equivalence (`custom-ir compare`) + metamorphic suite:**
  - Added `crates/ir-sat/src/compare.rs`, `crates/ir-sat/src/equiv/ram/relational.rs`, `crates/ir-cli/src/compare.rs`, inline-only sandboxed MCP `compare_functions`, `crates/ir-sat/tests/compare.rs` (11 tests), `crates/ir-cli/tests/metamorphic.rs` (6 suites), and `crates/ir-index/src/whole/codeptr/flow/tests/metamorphic.rs` (60-case P1 layout/width/history matrix).
  - Verified live on frozen release `0f5e5b2` (`0.37s`): GCC `-O0` switch vs `-O2` table (`tariff`) `Equivalent`; GCC vs Clang loop (`checksum`, lockstep induction, 84 equalities) `Equivalent`; original vs Pillar 3 residual `Equivalent`; mutated `tariff` (`count > 100` vs `> 99`) `Divergent` with shared input `(7, 100)` and independent `ir-eval` replays (`RAX 129` vs `130`); Stage 1 `Agreement` and `RightFailed`; full CLI == MCP byte parity.

### Certification gates (quiet host, `MemoryMax=32G`, `MemorySwapMax=0`, exit 0)

- Locked Clippy (`--all-targets -- -D warnings`): `0` diagnostics.
- Full unfiltered `cargo test --locked --workspace`: **2,379 passed, 0 failed, 34 ignored**.
- Lean 4 proofs (`ir-lean -- --ignored`): **17/17 passed**, `lean_escapes = 0`.
- Native x86 differential: **1/1 passed** (`0` mismatches).
- Release fuzz (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`): **46 passed, 0 failed, 2 ignored** (all 13 core mutants killed).
- Extended `codeptr` (91/91 × 3 seeds) and `slot_join` (4/4 mutants killed × 3 seeds `0x1`, `0x5eed2121`, `0xdee95eed`): all passed.
- Targeted suites (`emerald_receipt` 3/3, `x86_benchmarks` 3/3, `link` 11/11, `mcp` 58/58, `challenge` 10/10, `trace` 4/4, `trace_adapters` unittest ok, `synthesis` 12/12, `compare` 11/11, `metamorphic` 6/6, `inspect_slice_specialize` 15/15, `workbench` 16/16): all passed.
- Scaling determinism: **39/39** `j1 == j4 == j12` byte-identical; synthetics: **7/7** `j1 == j12` byte-identical (`14/14` zero failures); cold/warm SCC reuse: **8/8** byte-identical, **0 warm misses**, `reuse_fallback: false`.

## Round 32 freeze and live certification

Frozen Rust commit on `master`: `99f271b39a82cbb9353b3ffcfce8da40cc4aa183`.
Release `custom-ir` SHA-256:
`2506811d1663da8d637bad6c6d7a041e1a4e13b3eaa6df7b58a7b544ace6f62a`.
Schema V20 (`CURRENT_SCHEMA_VERSION = 20`) and QIDX v5 remain unchanged.

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round32-99f271b39a-evidence.tar.gz`
(5,264,572 bytes; SHA-256
`cfcd3bc4d177f11fb37121721ef22e3284416650c510b1638f6b92d58f8531a0`).
Fresh extraction passed `sha256sum --quiet -c contents.sha256` (exit 0):
14 regular files (all 11 approved non-PE indexes, `cert_summary.md`,
`r32_evaluation_summary.md`, and `contents.sha256`), 0 forbidden members,
0 commercial PE indexes, and 0 guest magic headers. See
[PROFILE §34](PROFILE.md#34--round-32) for full measurement tables.

### Implementation summary

- **Unified intra-image value-flow & receiver-stamp engine (V20 + QIDX v5, zero format churn).**
  - Added transient canonical-L1 pointer slicing in
    `crates/ir-analysis/src/codeptr/flow.rs` (+482 LOC), extracting per-function
    register/stack origins, field writes, return values, and call arguments in a
    single pass using lightweight BFS entry-relative `Stack::recover` with
    non-escape checks and Win64 outgoing-home exclusion (`[entry_rsp+0..32)`),
    avoiding redundant `frame::recover_verified()` and `value::analyze_registers()`
    reruns.
  - Added a bounded, deterministic backward demand solver in
    `crates/ir-index/src/whole/codeptr/flow.rs` (+964 LOC) and weak
    heap/container/signed-offset matching in
    `crates/ir-index/src/whole/codeptr/flow/heap.rs` (+296 LOC), backed by 36
    adversarial regression tests (`flow/tests.rs`, +1,204 LOC).
  - Resolves open indirect calls/jumps strictly as `Completeness::Corroborated`
    (never `Exhaustive`) across constructor/factory returns
    (`returned_stamp_assuming_fields_unchanged`), virtual-method `this` bindings
    (`member_stamp_assuming_vptr_unchanged`), local/caller stamps, parent→child
    fields (`child_stamp_assuming_fields_unchanged`), finite-stride `[*]`
    element writes, cursor writebacks, and immutable initialized-word chains,
    with competing-root alias conflict checking, point-sensitive observation
    guards, transitive modeled-wrapper global-write rejection, and 32-bit
    wraparound guards.
  - **Live census (0 existing `Open → Exhaustive` transitions, 0 lost `Exhaustive` sites):**
    - `GeometryDash.linked`: **3,723** newly corroborated open sites (`100%`
      tight `<= 4`, `p50=1`, `p90=1`, `max=4`; `3,588` returned, `102` member,
      `26` local, `5` child, `1` caller, `1` value-flow), discovering `+4`
      previously unreached functions (`15,914 → 15,918`).
    - `libExtensions.linked`: **47** newly corroborated open sites (`46` tight
      `<= 4`, `p50=1`, `p90=1`, `max=6`).
    - `fmod.alone`: **2** newly corroborated open sites (`p50=3`, `p90=3`, `max=3`).
    - `sqlite3.alone`, `libcocos2d.alone`, `libcocos2d.linked`, `rust_hard`,
      `c_sys_medium`, `cpp_hard`, `emerald`: **0** (all mutable/opaque sites
      honestly preserved open).
  - **Dual frozen holdouts (100 sites each):**
    - Original anchored holdout (`SHA-256 f898caa95751fba0a2c25140ce5b4743e6c798c3322f5c3d6dfb261d8a291fab`): **1 / 100** tight (`1` anchored, `0` unanchored) — did not clear the `>= 10 / 100` gate; function-wide stack-escape vetoes (`#3`/`#10`), mutable linked-list callbacks (`#20` in `sqlite3`), and loop-carried captured-owner containers (`#7`) remain honestly open.
    - Disjoint 50/50 stratified holdout (`SHA-256 b84f718e448fffb803cd2de793de10472aec0bd680dc645f98f5e929041e1453`): **12 / 100** tight (`0 / 50` anchored, `12 / 50` unanchored).
  - **Post-Round-32 verdict:** Stay on Schema V20 + QIDX v5 and do not add
    cross-`--link` container export yet. Highest-leverage next work is
    intra-image per-slot non-escaped stack interval analysis (replacing the
    function-wide stack-escape veto) and bounded loop-carried iterator tracking.

### Certification matrix and limits

| Gate | Recorded result |
| --- | --- |
| Core commands | All required gates exited 0; Clippy emitted 0 lint diagnostics |
| Workspace tests | 2,281 passed, 0 failed, 34 ignored |
| Lean and native x86 differential | Lean 17/17 with zero proof escapes (`lean_escapes=0`); native differential 1/1 with zero mismatches |
| Fuzz controls | Release (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`) 44 passed, 0 failed; `codeptr` (69/69) and `slot_join` (4/4 mutants killed) passed across `0x1` (`16384`), `0x5eed2121` (`16384`), and `0xdee95eed` (`4096`) |
| Targeted gates | `emerald_receipt` 3/3, `x86_benchmarks` 3/3, `link` 11/11, `mcp` 45/45, `challenge` 10/10, `trace` 4/4 |
| Scaling | 39/39 byte-identical pairwise comparisons over 13 targets at j1/j4/j12 |
| Synthetics | 7/7 byte-identical (`j1 == j12`); 14/14 zero-failure scorecards |
| Cold/warm reuse | 8/8 byte-identical; 0 warm misses and 0 fallbacks (`GeometryDash.linked` 15,895/0, `libcocos2d.alone` 5,352/0, `emerald` 15,903/0) |
| Paired A/B vs R31 `c27275ac9f` (`--jobs 12`, serial) | 5/6 scorecards unchanged (`libcocos2d.alone` +1.1%, `sqlite3.alone` -0.7%, `rust_hard` -3.3%, `cpp_hard` 0.0%, `emerald` +1.0%); `GeometryDash.linked` 39.28 s → 41.21 s (+4.9%, RSS +8.7%), `open_indirect` -3,723 (`30,940→27,217`), `corroborated_slots` +3,723 (`3,688→7,411`), +4 discovered functions |
| Trace audits | `c_sys_medium` 0 discrepancies (6 matched corroborated, 0 newly witnessed open); `cpp_hard` 0 discrepancies (4 newly witnessed open) |
| Hygiene | Schema V20 / QIDX v5 untouched; `Cargo.toml`/`Cargo.lock`/`../sat_solver` untouched; 0 new `unsafe` outside `ir-cranelift`; 0 Lean escapes; 0 production target literals added |

## Round 31 freeze and live certification

Frozen Rust commit on `master`: `c27275ac9fa8dbebee248ca76209c4b20308f7f4`.
Release `custom-ir` SHA-256:
`ab84b0ed089976ef2a63652feccadd4667f2676ad14ce00e5fe6655671cfce54`.
Schema V20 (`CURRENT_SCHEMA_VERSION = 20`) and QIDX v5 remain unchanged.

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round31-c27275ac9f-evidence.tar.gz`
(5,283,816 bytes; SHA-256
`c2b700baa5021bf9baad705e79386cdaa148ca4033b6e1ab05426466a2550a44`).
Fresh extraction passed `sha256sum --quiet -c contents.sha256` (exit 0):
14 regular files (all 11 approved non-PE indexes, `round32_feasibility_dossier.md`,
`cert_summary.md`, and `contents.sha256`), 0 forbidden members, 0 commercial PE
indexes, and 0 guest magic headers. See [PROFILE §33](PROFILE.md#33--round-31)
for full measurement tables.

### Implementation tracks

- **Track 1 — MCP ergonomics, inline-IR metadata fix, and CLI surface consistency.**
  - Fixed inline-IR metadata leakage across all four MCP `check_*` tools
    (`check_reach`, `check_bounds`, `check_assert`, `check_depends_on`): inline
    standalone IR returns `metadata: null` (4/4 verified with an active `--index`),
    matching `opt_ir` and `eval_ir`.
  - Replaced repeated ~2.5 KB `metadata.contracts` prose on every MCP response
    with compact per-call metadata (`2,497 B → 201 B` metadata object; `find_symbols`
    wire hit `2,896 B → 592 B`; missing-function error `2,775 B → 471 B`). Full
    contract prose is exposed via `initialize`, `index_stats`, and opt-in
    `include_contracts: true`.
  - Added `custom-ir query INDEX --list-functions` (text/JSON, overlay-aware,
    exposed in MCP), fixed unknown-flag diagnostics (`unknown option --search`),
    and ranked ABI parameter candidates ahead of callee-saved pass-throughs under
    `known-caller arguments`.
  - Standardized N64 selection on `--n64 PATH` across all subcommands, unified
    standalone IR parameter selectors (`p0` / `%0` / named param, preserving `regN`
    as register selector) across `eval --ir` and `check --ir`, added `<u`/`<=u`/
    `>u`/`>=u` unsigned comparison aliases (requiring trailing whitespace for
    identifier disambiguation), and generalized remaining production GBA target
    literals in `inspect/real.rs` and the top-level `--help` footer.
- **Track 2 — Last-mile `pseudo` polish and code-health hardening.**
  - Added proved spill-only callee-saved filtering for corroborated candidates
    (requiring closed input evidence and preservation proofs; candidate evidence
    confirmed non-leaf `CCNode::update`/`Vm::run` candidates carry unproved/open
    calls, so strict soundness retains those lanes honestly while `--pseudo-strict`
    stays 5/5 byte-identical).
  - Separated MXCSR control bits (`15:6`) from sticky status flags (`5:0`) in
    `pseudo` liveness, elided disclosed ABI-dead flags before incomplete direct
    calls, folded redundant post-call result captures safely across continuations,
    and enabled infix arithmetic in `opt --format pseudo` without ABI elisions.
    `SceneRegistry::eval_all --assume-default-mxcsr` dropped **170 → 135 lines**
    (`12,391 → 10,657 B`; without index: `158 → 123 lines`), `caller_mixed_abis --assume-default-mxcsr`
    dropped **56 → 54 lines**, and `Vm::run` dropped **158 → 157 lines**.
  - Replaced English-string matching in `opt.rs` with typed `EquivError` in
    `ir-sat`, and split `crates/ir-analysis/src/discover/targets.rs` cleanly into
    `targets/{evaluation,partition,covers,tests}.rs`. Two reviewer counterexamples
    proved that any fixed slice-cover cutoff regresses either fitting exact products
    (`MAX_WORK / 2`) or low-fuel slice covers (`MAX_WORK`), so the split preserves
    the exact remaining-fuel guard (`product_work() > self.budget`) with regression
    tests covering both cases and zero scorecard drift.
- **Track 3A — Bounded leaf-prefix virtual-tail thunk validation (V20).**
  - Validated straight-line Win64 receiver-vptr virtual-tail forwarding stubs
    (rejecting `0x66`-prefixed ambiguous jumps, stack/nonvolatile mutations, and
    overlapping `.pdata` ranges) as bounded PE leaf-vtable prefix entries,
    keeping entry-receiver leaf rows strictly non-excluding and reaching-store
    leaves scoped to their pinned table.
  - On `GeometryDash.linked`, `0x140046310` now validates `+0x438` (`0x140046350..0x14004635a`)
    as a bounded leaf prefix and corroborates `+0x440` (`0x140046360`) and `+0x460`
    (`0x14003f5c0`) under the unchanged-vptr premise (`+3` leaf roots, `+2`
    corroborated slots, `0` false closures, `0` retained row regressions, `0` warm
    misses).
- **Track 3B — Open-site taxonomy (`--open-breakdown`) and Round 32 Feasibility Dossier.**
  - Implemented `custom-ir query INDEX --open-breakdown [--format text|json]`
    (archive, QIDX v5, and MCP parity with `--witness-limit`/`--all-witnesses`),
    partitioning all `Completeness::Open` records into 7 mutually exclusive
    evidence buckets matching `scorecard.totals.open_indirect` exactly.
  - **Round 32 Go/No-Go Verdict (full report in `round32_feasibility_dossier.md`
    inside the evidence archive):** **GO for a gated, intra-image Step 1 prototype;
    NO-GO for a full 3-step rollout or upfront Schema V21 / cross-DLL export.**
    - Across 35,030 frozen open records on 7 binaries, V20 retains dispatch slots
      (`27,060` on `GeometryDash.linked`) but omits receiver/provider paths, so
      conservative archival triage abstains to `O` (11/25 = 44% exact agreement
      against manual trace, with #15 now corroborated by Track 3A).
    - The 25-site manual trace identified 6 straight Step 1 constructor/registration
      paths, 1 Step 2 pool-reuse path (`end-8`), 2 Step 3 parent-field precision
      probes (`+0x178` vs `+0x180`), and only 1/9 cross-DLL path (`CCArray::objectAtIndex`).
    - Targeted V20 planning ceilings: `8.73%` GD (2,701 leads), `5.20%` SQLite (83),
      `7.40%` FMOD (114), gated on clearing `>=10` tightly corroborated targets per
      100 anchored holdout sites before considering V21 or cross-DLL export.
    - Unsupported x86 ISA census across 5 binaries found **0** `popcnt`/`tzcnt`/
      `lzcnt`/BMI1/2 traps and only **7** AVX-adjacent open sites (all graph-adjacent
      unsupported traps touch only 1.04% GD / 0.31% SQLite / 4.16% FMOD / 0.92%
      libcocos2d / 0.00% `rust_hard`), confirming modern x86 ISA coverage is not a
      prerequisite for Round 32.

### Certification matrix and limits

| Gate | Recorded result |
| --- | --- |
| Core commands | All required gates exited 0; Clippy emitted 0 lint diagnostics (only pre-existing dependency-manifest warnings) |
| Workspace tests | 2,245 passed, 0 failed, 34 ignored |
| Lean and native x86 differential | Lean 17/17 with zero proof escapes; native differential 1/1 with zero mismatches |
| Fuzz controls | Release (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`) 44 passed, 13/13 core mutants killed; extended `codeptr` (33/33) and `slot_join` (4/4 mutants killed) passed across `0x1`, `0x5eed2121`, and `0xdee95eed`. Optional ignored Z3 tier skipped (`z3` binary absent) |
| Targeted gates | `emerald_receipt` 3/3, `x86_benchmarks` 3/3, `link` 11/11, `mcp` 45/45, `challenge` 10/10, `trace-adapters` 10/10, `make-project` 3/3 |
| Scaling | 39/39 byte-identical pairwise comparisons over 13 targets at j1/j4/j12 |
| Synthetics | 7/7 byte-identical (`j1 == j12`); 14/14 zero-failure scorecards |
| Cold/warm reuse | 8/8 byte-identical; 0 warm misses and 0 fallbacks (`GeometryDash.linked` 15,891/0, `libcocos2d.alone` 5,352/0) |
| Paired A/B vs R30 `da2ae524c4` (`--jobs 12`) | 5/6 scorecards unchanged; `GeometryDash.linked` 40.10 s → 39.96 s (`1.004×`), `+2` corroborated slots (`+0x440`, `+0x460`), `+3` leaf roots, `0` retained row regressions |
| Live CLI == MCP parity | 41/41 byte-identical across 24 read-only tools; inline-IR `check_*` `metadata: null` 4/4 |
| Hygiene | Schema V20 / QIDX v5 untouched; `Cargo.toml`/`Cargo.lock`/`../sat_solver` untouched; 0 new `unsafe` outside `ir-cranelift`; 0 Lean escapes; 0 production target literals added |

## Round 30 freeze and live certification

Frozen Rust commit on `master`: `da2ae524c4ed3f3368b312b03dd1fd9ae5461178`.
Release `custom-ir` SHA-256:
`030d9a35117b5f7806c5756475d803bb9361209fe53f3926508a882497b9a180`.

Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round30-da2ae524c4-evidence.tar.gz`
(18,759,482 bytes; SHA-256
`cd3ed82a55b7975fe3cfc8c48d7b6cdc8a234a8cb330b4bb284af27c90cc0c4d`).
The extracted checksum check exited 0; the archive had 965 entries,
954 regular files, all 11 approved non-PE indexes, and no forbidden members.
See [PROFILE §32](PROFILE.md#32--round-30) for the measurement tables.

### Implementation tracks

- **1 — Index contracts and SCC replay.** Schema V20 and QIDX v5 separate
  typed `SemanticContract` premises from presentation prose. The seven
  `ReuseStats` miss reasons are `body_changed`, `contract_changed`,
  `declaration_changed`, `callee_summary_changed`,
  `specialization_demand_changed`, `global_evidence_changed`, and
  `unavailable`. All eight warm builds matched their cold indexes byte for
  byte, with no fallback or reanalyzed SCCs. Warm reused/reanalyzed counts
  were 15,888/0 for `GeometryDash.linked` and 5,352/0 for `libcocos2d.alone`.
- **2 — Compact pseudocode.** `--format pseudo` uses matched indexed call
  facts and observer causes to compact ABI boundaries under the disclosed
  contract. `--pseudo-strict` remains the verbatim L1 view. R29 → R30 compact
  line counts: `CCNode::update` 97 → 48, `sqlite3_bind_double` 90 → 44,
  `Vm::run` 243 → 158, `GeometryDash` at `0x140046310` 28 → 24,
  `ipa_caller_keeps_scratch` 23 → 20, and
  `caller_mixed_abis --assume-default-mxcsr` 62 → 56.
- **3A — Check evidence.** `check` reports the proof verdict separately
  from site reachability. With `--require-reachable`, an unreachable site
  can still have verdict `proved` but fails the reachability requirement.
  `dep` distinguishes a value difference on jointly reaching runs from
  execution dependence (whether the observation site is reached).
- **3B — Proof subjects and optimization.** `GuardedCalls` receipts bind
  to the discovery origin; `Proofs::apply` binds pruning to the proof's
  provenance and return contract. `opt --validate` reports per-pass
  translation validation under ordered host-event semantics. The workbench
  demo validated every pass and reached saturation's fixed point; the cyclic
  demo reported `simplify` validation as unsupported.
- **3C — Challenge and why.** `challenge` checks a pre-effect register
  observation and replays counterexamples. The closed phase demo proved
  `rax=7` and refuted `rax=9` before the overwrite; the open-CFG demo was
  unknown. `why` reports guarded facts, their scope, and refusals: the
  recorded lifted CFG discharged the guard for `GetNatureFromPersonality`
  with outer unsigned range `[0,24]`, but not for `ScrCmd_random`.
- **3D — MCP.** Sandboxed analysis binds resources at startup and accepts
  zero request-supplied filesystem paths. All 21 nonempty CLI/MCP outputs
  matched byte for byte with their expected dispositions. The parity row
  labeled `challenge-proved` actually records unknown on open control flow.
- **4A–4C — Target recovery, specialization, and replay.** Target discovery
  recovers correlated `(context, PC)` pairs by partitioning on shared
  conditions, incoming CFG edges, and bounded SSA values. Branchless
  `Select` specialization retains variants that refine a projected field,
  memory footprint, or retained call, without dropping eager effects.
  `linux_trace.py` captured entry data with bounded depth-2 pointer chasing;
  offline replay of `SceneRegistry::eval_all` returned after 4,270 steps
  with `rax=0x134`, matching the native return.

### Certification matrix and limits

| Gate | Recorded result |
| --- | --- |
| Core commands | 21/21 exited 0; Clippy emitted only dependency-manifest warnings |
| Workspace tests | 2,210 passed, 0 failed, 34 ignored |
| Lean and native x86 differential | Lean 17/17 with zero proof escapes; native differential zero mismatches |
| Fuzz controls | Release 13/13 mutants killed; `slot_join` and `codeptr` each killed 4/4 at `0x1`, `0x5eed2121`, and `0xdee95eed` (16,384, 16,384, and 4,096 cases) |
| Targeted gates | Make-project 3/3, link 11/11, MCP 42/42, trace adapters 10/10, challenge 10/10; the live receipt and x86 benchmark gates each passed 3/3 |
| Scaling | 39/39 byte-identical pairwise comparisons over 13 targets at j1/j4/j12 |
| Synthetics | 7/7 byte-identical comparisons; 14/14 scorecards with zero failures |
| Cold/warm reuse | 8/8 byte-identical; zero warm misses and no fallback |
| Version contract | `query` and `scorecard` rejected V19 with exit 1; `scorecard_version: 1` stayed unchanged. The version-check scorecards matched after removing only `index.schema_version` |
| Paired A/B vs R29 `7562e47` | 6/6 completed at 12 jobs with unchanged functional counters; `partial_indirect` and `partial_types` are classification shifts, not directional measures |
| Hygiene | Cargo manifest and lock diff clean; no added unsafe outside `ir-cranelift` |

The absolute changed-production-line literal audit failed: it counted the
pre-existing `pokeemerald` provenance literal on a modified line in
`crates/ir-cli/src/inspect/real.rs:178`. The word diff confirmed the literal was
unchanged. The separate `pokeemerald.gba` staging candidate is test-only.

### Track 2 / Kuna comparison

Counts are complete output lines / bytes, not a measure of equivalence.
The header-inclusive R30 compact counts are 48 rather than 45 for
`CCNode::update` and 158 rather than 150 for `Vm::run`.

| Function | R29 | R30 compact | R30 strict | Kuna |
| --- | --- | --- | --- | --- |
| `CCNode::update` | 97 / 6165 | 48 / 4683 | 253 / 12182 | 16 / 513 |
| `sqlite3_bind_double` | 90 / 5542 | 44 / 4147 | 256 / 10937 | 17 / 421 |
| `GeometryDash` `0x140046310` | 28 / 3377 | 24 / 3446 | 82 / 4989 | 7 / 170 |
| `Vm::run` | 243 / 13438 | 158 / 10413 | 438 / 19604 | 88 / 2678 |
| `SceneRegistry::eval_all` | 277 / 16803 | 259 / 16187 | 577 / 23635 | 39 / 1516 |
| `ipa_caller_keeps_scratch` | 23 / 2322 | 20 / 2417 | 94 / 5281 | 10 / 268 |
| `caller_mixed_abis` | 126 / 8991 | 121 / 8595 | 359 / 17012 | 14 / 453 |

## Round 29 freeze and live certification

Starting baseline: `68aa0d1e5e`. Final Rust freeze on `master`:
`7562e4753b26233f866ba8d30eaf57e50ea16d10`; release `custom-ir` SHA-256:
`3f4c9b8914db49bd2149aa8714196212353c787f73a460a3b588c334b83eae51`.
Schema V19 and QIDX v4 are unchanged.

Verified evidence archive:
`/home/dennis/.cache/custom_ir-round29-7562e4753b-evidence.tar.gz`
(21,151,554 bytes; 1,086 tar entries; 1,071/1,071 checksums passed;
0 forbidden members; SHA-256
`39a817abce9b5eaed1f64667502f01e114022d8b54ce28d3b0bae74b0fb80612`).
See [PROFILE §31](PROFILE.md#31-round-29-certification-scaling-reuse-ab-and-kuna-comparison)
for the certification matrix, scaling, reuse, and paired comparisons.

### Implementation tracks

- **1A — FSM learning:** ISA-agnostic `custom-ir learn` supports ELF, PE,
  GBA, and N64 images; o32, aapcs, sysv, and win64 ABIs; stack and link
  returns; and RAM and register cells. The symbolic proofs found five
  reachable states each for `c_sys_easy::step_global_fsm` (12 transition rows)
  and `tlv_feed_byte` (7), with `unsat-lifted-ir` under their declared reset
  memory contracts.
- **1B — Standalone L1 workbench:** `custom-ir opt` exposes `--simplify`,
  `--cse`, `--saturate`, and `--smt-prune`, with `ir`, `pseudo`, and
  `ir-json` output. `custom-ir eval --ir` uses a bounded, sentinel-free
  sandbox. Three MBA rules in `core.egg` have new Lean 4 bit-vector proofs:
  `Proofs.add_xor_and_mul`, `Proofs.add_xor_and_mul_commuted`, and
  `Proofs.add_xor_and_shl`. The ignored Lean suite passed 17/17 with zero
  proof escapes.
- **1C — Directional slicing:** `inspect --slice-to` (backward) and
  `--slice-from` (forward) produce text or JSON slices, apply the generic
  bus policy to console and project-MMIO images, and disclose
  `PRIVATE_STACK_CONTRACT` when used.
- **1D — Specialization:** `inspect --specialize REG=VAL` binds constant
  entry inputs, admits initial mapped data only with `--include-initial-data`,
  verifies residual L1 IR, and fails closed on budget exhaustion.
- **2 — Pseudocode:** Compact rendering uses matched canonical indexed
  leaf preservation and three-tier call-output liveness. It separates
  scalar returns from explicit `WriteReg` effects without losing data or
  flattening two-tuples. It renders wraparound subtraction, cleaner
  dereferences and `->field_0`, and names private stack slots `local_N`.
  Dead-code cleanup follows rewriting and SMT pruning. Natural `do ... while`
  loops use parallel `bind`; branches form `if / else if / else` chains.
  Balanced shrink-wrapped spills can be elided. `--pseudo-strict` remains
  the untouched verbatim L1 rendering path.
- **3A — Unchecked switch tables:** Bounds-check-free intra-function
  tables are strictly `Corroborated`, with the residual indirect jump
  retained: 6/6 targets for `c_sys_hard::eval_variant_unchecked`, unstripped
  and stripped, and 5/5 in-extent for `rust_hard::summarize_value`.
- **3B — Evaluation and value analysis:** Batch `--eval-call-sites` with
  `--write-overlay` decoded all 11 distinct strings across 17 sites, with
  zero failures or skips: six in `obf_easy::xor_decode_const`, five in
  `obf_medium::decode_rolling_string`. Static ELF analysis admits byte-wise
  `PT_GNU_RELRO` minus lazy `DT_PLTGOT[1..3]`; concrete `eval` uses full
  RELRO. With the CFG-edge-aware value-analysis work allowance, `rust_hard`
  recorded zero failures, 15 more closed indirect sites, and 18 more
  resolved calls; `sqlite3` went from 1 failure to 0 and
  `GeometryDash.linked` from 3 to 2 with 24 more closed indirect sites.

### MCP parity and strict comparison limits

Five sandboxed MCP tools (`slice_function`, `specialize_function`, `opt_ir`,
`eval_ir`, `learn_machine`) accept no request-supplied filesystem paths.
`decompile_pseudo` and `export_ir` expose `assume_default_mxcsr`. MCP tests
passed 37/37; live CLI/MCP output matched byte-for-byte in 13/13 comparisons.

All 18 core gates passed. The full certification matrix is **not passed**:
strict cross-version output was byte-identical for PE `CCNode::update` and
N64 `sm64-default`. Emerald differed only in one neutral image-contract
comment (`pokeemerald.gba` → `matched GBA cartridge ROM`). Four ELF pairs
were not comparable: index validation intentionally rejected the shared
index across the two loader contracts (two pairs in each direction). R29's
tightened ELF contract excludes lazy `DT_PLTGOT[1..3]` from static read-only
admission. These rejections also failed the all-demos-pass check.

## Round 28 freeze and live certification

Final Rust freeze on `master`: `b9ba70c513ba9c612d592c2de0eb78ae6b6379a2`
(scaling, reuse, and paired A/B sweeps captured on pre-freeze
`2bf4359dda4abe322318f696aa99c3996dd519c5`; its release `custom-ir`
SHA-256 was `a807dcdfdb531f6115a91ee54b0b1c7f8dc0c556c41118f0291ac90ac58239cc`;
the frozen release SHA-256 is
`28df65081128530a4672d2bbe94409e779ad0aec918895239a78983731555741`.
R27 baseline `980ea1cfdd` release SHA-256:
`70324e78e80b934c769d61066d22374382784994e62ebe132cfaa5d2ed76777f`.
Schema V19 (`CURRENT_SCHEMA_VERSION = 19`) and QIDX v4 are unchanged.
`ir-trace` v1 adds optional `#[serde(default)] truncated: bool`, compatible
with named and positional v1 traces. The SCC global digest salt was bumped so
R27 V19 indexes reanalyze cleanly: `0/577` stale SCCs replayed and
`reuse_fallback: false`.

Verified evidence archive:
`~/.cache/custom_ir-round28-b9ba70c513-evidence.tar.gz` (21,526,200 bytes;
SHA-256 `c6e22585ff749e6ff1db32db12b97179c4257e81ccaafaaa183534c2761a781f`;
638 tar entries and verified `contents.sha256`; only four approved non-PE
indexes — `cpp_hard`, `emerald`, `rust_hard`, `sm64-default` — and zero guest
binaries or commercial PE indexes). See [PROFILE §30](PROFILE.md#30-round-28--scaling-determinism-reuse-paired-ab-and-kuna-re-benchmark).

### Commit table

| Commit | Track / scope | Summary |
|---|---|---|
| `c90dd269ba` | Track 1 | Opaque entry-register reachability and callee-saved vptr joins. |
| `76f9599d14` | Track 3 | Trace truncation/ASLR defaults, snapshot base auto-adoption, `ir-json` block sites, and MCP selector/target parity. |
| `2bf4359dda` | Track 2 | Dataflow-first multi-return call outputs, entry-argument recovery, MXCSR/flag cleanup, frame-ready tail lowering, and natural loops. |
| `b9ba70c513` | Freeze fixes | Unresolved-jump MXCSR liveness, open-tail clobber walk, and SMT-prune transfer rebinding. |

### Certification matrix and hygiene

All bounded Rust gates used `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

| Gate | Commit | Result | Wall s |
|---|---|---|---:|
| Release `custom-ir` build (`--locked`) | `2bf4359dda` | Passed (`a807dcdf...39cc`); frozen release `b9ba70c513`: `28df6508...5741` | 101 |
| Workspace Clippy (`--locked --all-targets -- -D warnings`) | `2bf4359dda` | Passed (0 warnings) | 10 |
| Unfiltered `cargo test --locked --workspace` | `2bf4359dda` | 1,931 passed, 0 failed, 33 ignored | 151 |
| Ignored Lean suite (`-p ir-lean -- --ignored`) | `2bf4359dda` | 17 passed, 0 failed | 33 |
| Ignored native x86 differential | `2bf4359dda` | 1 passed | 9 |
| Release fuzz oracles (`IR_FUZZ_CASES=256`, seed `0xdee95eed`) | `2bf4359dda` | 44 passed, 0 failed, 2 ignored | 79 |
| Extended `slot_join` / `codeptr` seeds | `2bf4359dda` | All six runs passed (1 + 75 tests per seed) | 32 |
| Opt-in x86 benchmarks / Emerald receipt / link / MCP | `2bf4359dda` | 2/2, 3/3, 11/11, 21/21 passed | 37 |
| Python runtime contracts / trace adapters | `2bf4359dda` | 3/3 + 5/5 passed | 1 |
| Scaling & determinism (13 targets × j1/j4/j8/j12) | `2bf4359dda` | **39/39** `cmp` byte-identical; 0.00% peak startup CPU PSI | — |
| Incremental reuse | `2bf4359dda` | **8/8** byte-identical; all `reuse_fallback: false` | — |
| Paired A/B vs R27 (12 jobs) | `2bf4359dda` | Paired outputs and scorecard recorded; 0.11% peak startup CPU PSI | — |
| Post-freeze release and freeze gates | `b9ba70c513` | Passed; frozen binary SHA-256 `28df6508...5741` | — |

- **Hygiene:** no guest binaries or commercial PE indexes in the evidence archive;
  the four approved index payloads are non-PE only.
- **Independent Sol review:** `rev-t1`, `rev-t2`, `rev-t3`, and `rev-freeze`
  each reported `0 P1, 0 P2, 0 P3`. Direct coordinator audit also covered
  `tools/trace/linux_trace.py`.

### Live Kuna re-benchmark (`gd-01eb2056`)

Unedited stdout line / byte counts; representations are not claimed equivalent.

| Function | R27 | R28 | Kuna | Observed difference |
|---|---:|---:|---:|---|
| `CCNode::update` | 41 / 3,719 | 48 / 4,389 | 16 / 513 | R28 retains register outputs and indexed dispatch evidence. |
| `sqlite3_bind_double` | 43 / 3,289 | 43 / 3,648 | 17 / 421 | R28 retains indexed callee evidence and ABI/memory model. |
| `GeometryDash` `0x140046310` | 44 / 3,270 | 22 / 2,950 | 7 / 170 | Frame-ready open tail call; first dispatch carries linked evidence. |
| `Vm::run` | 162 / 9,770 | 157 / 10,072 | 88 / 2,678 | Preserves dispatch provenance, including 21 conditional candidates at `0x55555556d6ff`. |
| `SceneRegistry::eval_all` | 206 / 12,630 | 230 / 14,058 | 39 / 1,516 | Exposes candidates, call clobbers and live MXCSR rather than assuming its default. |

Track 1B corroborated `Vm::run` at `0x55555556d6ff`: 21 candidates,
`slot=+0x28 vptr=+0x8`, classified `ABI-conditional (open-call preservation)`.
Sol's P1 soundness fixes tightened five Win64 linked GeometryDash slots by
excluding `RSP` across open calls and distinguishing parameter joins across
arms. Track 2 added dataflow-first multi-register outputs and restored
`entry_rcx` pass-through (`sqlite3_bind_double`,
`GeometryDash 0x140046310`). Frame-ready open virtual-tail lowering reduced
GeometryDash `0x140046310` from 44 to 22 lines / 9 body statements. Dead
`read_input[0, bv16]` and dead MXCSR sticky-status reads are elided; indexed
`SceneRegistry::eval_all` honestly retains MXCSR where corroborated loop
targets read it. Loop sugar is natural-only; multi-exit or parameterized loops
such as `Vm::run` and `eval_all` retain honest `goto`s.

Track 3 live verification: `linux_trace.py --max-stops 40` flushes gracefully
with `truncated=true`; default capture disables ASLR and `--keep-aslr` opts in.
`eval --snapshot` adopts the base automatically, while an indexed image-base
mismatch is rejected. `ir-json` attaches indirect-site evidence to blocks.
MCP `selector` and `target` aliases have parity.

## Round 27 freeze and live certification

Final Rust freeze on `master`: `980ea1cfdd92221491618e2228c511c891ab752f`
(quiet-host 52-build scaling, reuse, and paired A/B sweeps captured on
`aba5da63786ec523eee309ada148f52fee6364ac`; `980ea1cfdd` touched only
`crates/ir-report/src/pseudo/facts.rs` and `crates/ir-report/tests/pseudo.rs`,
and a fresh `cpp_hard` j1 index spot-check matched `aba5da6378` byte-for-byte).
Frozen `custom-ir` SHA-256:
`70324e78e80b934c769d61066d22374382784994e62ebe132cfaa5d2ed76777f`.
Baseline Round 26 CLI (`3c8635b355`) SHA-256:
`848a8764f0dc3eb5656985c55fcd6026e5e1d78aa17ab67e7cc5843df89bf6ec`.
Index schema V19 (`CURRENT_SCHEMA_VERSION = 19`) and QIDX v4 binary layout are
unchanged (optional `#[serde(default)]` component-reuse fields follow Round 26's
convention, with a bumped SCC global digest salt so stale R26 components
reanalyze cleanly).
Verified evidence archive:
`~/.cache/custom_ir-round27-980ea1cfdd-evidence.tar.gz` (28,387,888 bytes;
SHA-256 `262cf71395006d5361351f687152fc4e6b2898c528772a57ce491efc21d7b4b3`;
931/931 manifest payloads verified on extraction; exactly four approved non-PE
`j1` indexes — `cpp_hard`, `emerald`, `rust_hard`, `sm64-default` — and zero
guest binaries or commercial PE indexes). See
[PROFILE §29](PROFILE.md#29-round-27--scaling-determinism-reuse-paired-ab-and-kuna-re-benchmark).

### Commit table

| Commit | Track / scope | Summary |
|---|---|---|
| `1626c6d78a` | Track 1 (`ir-report`) | Positional ABI-bank open-call arguments (`PositionalPaired`/`Independent`/`LeadingFpPrefix`), disclosed volatile-flag/x86 undefined-flag input/balanced-spill elision, local structuring & safe single-use argument folding, lossless `--pseudo-strict` preserved. |
| `f1ebf59a15` | Track 4 (`ir-analysis`, `ir-index`) | Bounded multi-predecessor runtime-head callback join (`sqlite3_sleep` `0x18000275f → 0x18000d3b0`), conditional cross-call callee-saved receiver tracking (`GeometryDash.exe` `0x140046310`), reuse-digest salt bump. |
| `6d21d11c89` | Track 2 (`ir-cli`, `ir-sat`, `ir-report`) | Read-only MCP `check_reach`/`check_bounds`/`check_assert`/`check_depends_on` with startup-bound `--project` receipt validation, opt-in `--smt-prune` (`inspect` + MCP), and deterministic `--format ir-json` + MCP `export_ir`. |
| `af58f86639` | Track 3 (`ir-index`, `ir-eval`, `ir-report`, `ir-cli`, `tools/trace`) | `ir-trace` v1 `image_sha1`-bound sidecar format, `--trace` existential corroboration & pseudo hit/RTTI overlay, `trace-audit`, `eval --snapshot` + startup-bound MCP `eval_snapshot`, `overlay import-trace` (`"observed-hypothesis"`), and thin Linux GDB/perf, mGBA, and Win64 Frida starter shims. |
| `aba5da6378` | Freeze fixes (`ir-cli`) | Restored `block {n} does not exist` diagnostic in `check.rs` and classified unlisted targets at conditional-vptr leaf rows as `newly_witnessed_open` in `trace-audit`. |
| `980ea1cfdd` | Indexed-pseudo fix (`ir-report`) | Applied default `pseudo`'s disclosed ABI premise consistently to snapshot-only indexed callee `e.trap` flags (keeping `barrier`/`device_*`, `StrictFlatMemory`, and `--pseudo-strict` conservative), dropping indexed `CCNode::update` from 99 → 41 lines. |

### Certification matrix and hygiene

All runs bounded by `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

| Gate | Commit | Result | Wall s |
|---|---|---|---:|
| Release `custom-ir` build (`--locked`) | `980ea1cfdd` | Passed (`70324e78...777f`) | — |
| Workspace Clippy (`--locked --all-targets -- -D warnings`) | `980ea1cfdd` | Passed (0 warnings) | — |
| Unfiltered `cargo test --locked --workspace` | `980ea1cfdd` | Passed (1,863 passed, 0 failed, 33 ignored; `aba5da6378`: 1,862 passed in 130.60 s) | — |
| Ignored Lean suite (`-p ir-lean -- --ignored`) | `af58f86639` | 17 passed, 0 failed; 0 proof escapes across 17 `.lean` files | 34.81 |
| Ignored native x86 differential (`-p arch-x86`) | `af58f86639` | 1 passed; 248,200 native cases, 239,344 model runs, 0 mismatches | 9.40 |
| Release fuzz oracles (`IR_FUZZ_CASES=256 IR_FUZZ_SEED=0xdee95eed`) | `af58f86639` | 44 passed, 0 failed, 2 ignored; 13/13 planted mutants killed | 18.82 |
| `slot_join` / `codeptr` extended seeds (`0xdee95eed` @ 4,096; `0x1` & `0x5eed2121` @ 16,384) | `af58f86639` | All 6 passed (1 + 70 tests per seed) | 31.58 |
| Opt-in `x86_benchmarks`, `emerald_receipt`, `link`, `mcp` | `af58f86639` | 2/2, 3/3, 11/11, 19/19 passed | 42.40 |
| Python `contracts/runtime` & `tools/trace/test_adapters.py` | `af58f86639` | 3/3 + 3/3 passed | 0.14 |
| Scaling & determinism (13 builds × `j1/j4/j8/j12` = 52 builds) | `aba5da6378` | **39/39** `cmp` byte-identical; `cpp_hard` j1 re-checked byte-identical on `980ea1cfdd` | — |
| Incremental reuse (cold vs warm + cross-job) | `aba5da6378` | **9/9** `cmp` byte-identical; **15/15** profiles `reuse_fallback: false` | — |
| Paired uncontended A/B vs R26 (`3c8635b`, 7 builds × `j1/j12`) | `aba5da6378` | **14/14** freeze indexes matched scaling; wall ratios `0.960×–1.020×` | — |

- **Hygiene:** Zero new `unsafe` outside `crates/ir-cranelift/`; zero Lean proof escapes; zero target/game/symbol literals outside `#[cfg(test)]`; `Cargo.toml`, `Cargo.lock`, and sibling `../sat_solver` untouched; zero guest C/asm/header files read for Pokémon Emerald or SM64; all `/tmp/r27-*` scratch dirs, temporary worktrees, and temporary branches removed.
- **Independent Sol review (`openai-codex/gpt-6.2-sol:max`):** Every track (`rev-t1`, `rev-t2`, `rev-t3-rust`, `rev-t4`) and both freeze checkpoints (`rev-freeze`, `rev-freeze-final`) reached `APPROVED (0 P1, 0 P2)`. Key catches closed during review included: O32 `(float, float, int)` slot separation, SysV variadic `%al` retention, non-return `IndirectJump` and synthetic `TrapReason::{Unimplemented, FpControlState}` fail-closed gates in `--smt-prune`, ELF RWX & N64 stale-code rejection on snapshot replay, writable-span checks & allocator zeroing for opaque spills, exhaustive-discovery precedence over callback joins, and per-edge ABI scoping in `--xrefs`.

### Live Kuna re-benchmark (`gd-01eb2056`) & unedited `CCNode::update`

Fresh single-function processes with matched indexes (`--root-only --index ... --format pseudo`, `--smt-prune`, `--pseudo-strict`) on `980ea1cfdd` vs Round 26 (`3c8635b`) and Kuna `gd-01eb2056`. MCP `decompile_pseudo` matched CLI byte-for-byte in all three modes on `CCNode::update` (`3,719 B` default/SMT, `12,179 B` strict).

| Target | R26 pseudo (lines / B / s) | **R27 pseudo (lines / B / s)** | R27 `--smt-prune` | R27 `--pseudo-strict` | Kuna `gd-01eb2056` |
|---|---:|---:|---:|---:|---:|
| `CCNode::update` (`0x1800055d0`) | 105 / 5,637 / 0.48 | **41 / 3,719 / 0.47** | 41 / 3,719 / 0.45 | 253 / 12,179 / 0.46 | 16 / 513 / 0.85 |
| `sqlite3_bind_double` (`0x18001d0b0`) | 109 / 5,671 / 0.11 | **43 / 3,289 / 0.11** | 43 / 3,289 / 0.12 | 256 / 10,934 / 0.12 | 17 / 421 / 0.47 |
| `sqlite3_sleep` (`0x1800026e0`) | 161 / 8,105 / 0.11 | **76 / 5,124 / 0.12** | 76 / 5,124 / 0.12 | 377 / 17,598 / 0.11 | 32 / 609 / 0.49 |
| `PushConstOp::exec` (`rust_hard.elf`) | 104 / 5,625 / 0.03 | **62 / 4,232 / 0.02** | 62 / 4,232 / 0.02 | 201 / 9,481 / 0.02 | 38 / 1,451 / 0.14 |

Unedited `CCNode::update` output (`980ea1cfdd`, indexed default `--format pseudo`, 41 lines / 3,719 B):

```text
// x86 / win64; view=Canonical; frame=AbiPrivateLocals; memory=Normal
// Windows x86-64 PE32+ at base 0x180000000; read-only relocated image and load-bound IAT; delay IAT and loader slots mutable; assumes 48-bit canonical dynamic data spans and near control targets
// ABI-dead flags, proved returns and trap register snapshots may be elided. ABI-conforming callers/callees, aligned mapped private stack and return slots, callee-owned home space, no hidden stack arguments or aliases; synthetic PC/spills/call pushes may be elided. Dead x86 undefined-flag inputs (read_input[0, bv16]) may be elided under the x86 lifter convention. --pseudo-strict keeps all L1 effects verbatim; --verbose for contracts and callees.
// Indexed evidence: matched image, ISA and ABI; snapshot view="canonical" (report only; --verbose for assumptions)
// FunctionLimit at 0x1800055ea/ctx0 (function 0x1800055d0/ctx0, target 0x1800ba580/ctx0)
// ResidualIndirect at 0x180005601/ctx0 (function 0x1800055d0/ctx0)
// FunctionLimit at 0x180005610/ctx0 (function 0x1800055d0/ctx0, target 0x18009a1c0/ctx0)
// ResidualIndirect at 0x180005626/ctx0 (function 0x1800055d0/ctx0)
// indexed callees (snapshot evidence only): 2
fn cocos2d::CCNode::update() { // @0x1800055d0 (ctx 0)
  // ABI inputs: rcx xmm1
  // ABI-dead flags elided (assumes ABI-conforming callers)
  // proved: 16B stack alignment under win64 frame; bb0 trap bb1 @0x1800055e0 @0x1800055e0 @0x1800055e0
  // proved: 16B stack alignment under win64 frame; bb10 trap bb11 @0x180005629 @0x180005629 @0x180005629
  bb0:
    %18: bv32 = rcx->field_128 /* +0x128:bv32 (Retypd); base=%122 */; // @0x1800055d6
    if (u32(%18) != u32(0x0:bv32)) { // @0x1800055e8
      cocos2d::CCScriptEngineManager::sharedManager(); /* open call: arity unproved */ /* callee: 0x1800ba580 (ctx 0) */ /* unknown effects */ /* snapshot: unknown effects */ // @0x1800055ea
      %44: bv64 = entry_rcx:bv64;
      %46: bv32 = entry_rcx->field_128 /* +0x128:bv32 (Retypd); base=%44 */; // @0x1800055ef
      %70: bv64 = *(bv64*)(rax:bv64); // @0x1800055fb
      %97: bv64 = *(bv64*)(%70); // @0x1800055fe
      %105: bv64 = %97->field_60 /* +0x60:bv64 (Retypd); base=%97 */; // @0x180005601
      rax:bv64 = %97;
      rdx:bv64 = zext64(%46);
      r9:bv64 = %44;
      xmm2:bv128 = entry_xmm1:bv128;
      %105(rcx = %70, rdx, xmm2, r9); /* open call: arity unproved */ /* captured dispatch: %70->vtable->slot_60; vptr+0x0, slot+0x60; dispatch shape */ /* captured context=0x0:bv32, target=%105 */ /* corroborated: 21 table targets (slot=+0x60 vptr=+0x0), --verbose for list */ /* proved: rdx in [0, 4294967295] */ /* unknown effects */ // @0x180005601
    }
    %43: bv64 = entry_rcx->field_130 /* +0x130:bv64 (Retypd); base=%41 */; // @0x180005604
    if (u64(%43) != u64(0x0:bv64)) { // @0x18000560e
      cocos2d::CCComponentContainer::isEmpty(rcx = %43); /* callee: 0x18009a1c0 (ctx 0) */ /* snapshot arguments: index ABI/memory */ /* proved: rcx in [1, 18446744073709551615] */ /* unknown effects */ // @0x180005610
      if (u8(extract<0, bv8>(rax:bv64)) == u8(0x0:bv8)) { // @0x180005617
        %110: bv64 = entry_rcx->field_130 /* +0x130:bv64 (Retypd); base=%108 */; // @0x180005619
        %116: bv64 = *(bv64*)(%110); // @0x180005623
        %119: bv64 = %116->field_30 /* +0x30:bv64 (Retypd); base=%116 */; // @0x180005626
        %119(rcx = %110, xmm1 = entry_xmm1:bv128); /* open call: arity unproved */ /* captured dispatch: %110->vtable->slot_30; vptr+0x0, slot+0x30; dispatch shape */ /* captured context=0x0:bv32, target=%119 */ /* corroborated: 10 table targets (slot=+0x30 vptr=+0x0), --verbose for list */ /* unknown effects */ // @0x180005626
      }
    }
    return; // @0x180005633
}
```

### Live neuro-symbolic, dynamic trace, and static precision excerpts

- **MCP `check_bounds` on Emerald `GetNatureFromPersonality` (startup-bound `--project` with exact guarded `__umodsi3` receipt):**
  `verdict: "holds"`, `observations[0].verdict: "complete_bounds"`, `unsigned: [0, 24]`, `signed: [0, 24]`, `known_bits_zero_one: [4294967264, 0]`, 12 solver calls (13 total including discovery).
- **Opt-in `--smt-prune`:** On the synthetic `((x * (x + 1)) & 1) != 0` opaque predicate, `dead()` is eliminated with `// sat-smt pruned: branch @0x401008 -> pre-prune bb2 @0x401010 unreachable (UNSAT under Canonical, AbiPrivateLocals, admitted immutable image ranges)` in 0.00 s; on `CCNode::update`, output stays byte-identical to default in 0.45 s with 0 false prunes.
- **Live Linux `tools/trace/linux_trace.py` → `trace-audit` → `eval --snapshot` (`cpp_hard.elf`):**
  Captured 3 indirect targets across 4 transfers (`0x555555559e12 → {0x555555558240, 0x555555558280, 0x5555555584e0}` with RTTI `SpatialMixin`, `ScriptMixin`, `SceneObject`); `trace-audit` reported `discrepancies=0, newly_witnessed_open=3`; offline snapshot replay of `ScriptMixin::run_hook` returned `verdict: "Returned"`, `steps: 122`, `rax: "0x22"` matching native `0x22`. (Honest limit: capturing `SceneRegistry::eval_all` stopped at step 267 with `UnmappedRead` because `eval_all` walks heap nodes outside the bounded capture window.)
- **Live `sqlite3_sleep` `0x18000275f` callback recovery (`sqlite3.alone`):**
  ```text
  sqlite3_sleep@0x1800026e0/ctx0 bb14 0x18000275f/ctx0 ComputedCall TableRun Corroborated targets=1 ABI-conditional (open-call preservation); initial_data_section_not_exhaustive (candidate from writable initial data section) slot=+0x70 vptr=? reason=initial_data_callback_table_slot 0x18000d3b0/ctx0
    slot candidate 0x18000d3b0/ctx0 from table 0x1800ee0d0 stored by sqlite3_os_init@0x1800b26f0/ctx0 bb36.1 at 0x1800b27ab/ctx0; read at slot 0x1800ee140
  ```
  Plus all four writable `.data` VFS tables (`0x1800ee0d0`, `0x1800ee180`, `0x1800ee230`, `0x1800ee2e0`) and `--xrefs 0x18000d3b0` tagging `[indirect:initial_data]`. Across the A/B sweep, Track 4 gained +1 corroborated site on `sqlite3.alone`, +1 on `fmod.alone`, and +12 on both `GeometryDash.alone` and `GeometryDash.linked` (zero regressions on `libcocos2d.alone`, `rust_hard`, `emerald`).
- **Live `GeometryDash.exe` `0x140046310`:**
  Site #1 (`0x14004631e`, `+0x3e0`) corroborates `0x1406750ce` from `0x1407077b8` (`CCBlockLayer`). Sites #2 (`0x14004632a`, `+0x460`) and #3 (`0x14004633d`, `+0x440`) now retain conditional cross-call receiver evidence (`open_call_preservation: true, stack_frame: true`), yet honestly remain `Open` because vtable `0x1407077b8` hits an unvalidated local virtual-tail thunk at `+0x438` (`0x140046350`) before slots `+0x440`/`+0x460` (a leaf-prefix validation boundary, not receiver loss or budget cap).

### Narrowed/deferred items & Round 28 directions

- **Optional mangled-signature `// symbol-hint:` comment (Track 1 item 4):** Deferred to keep `pseudo` focused on machine-proved facts; easy additive follow-up in `ir-index::symbol`.
- **Win64/Proton Frida shim (`tools/trace/win64_frida.js`):** Syntax-checked and permission-tested, not executed against live Proton/Win64 `GeometryDash.exe`.
- **Leaf-prefix virtual-tail thunks (`GeometryDash.exe` `+0x438`):** Recognizing bounded virtual-tail forwarding stubs (`mov rax,[rcx]; jmp [rax+off]`) as valid PE leaf-vtable entries is a clean Round 28 static-precision target.
- **Snapshot capture ergonomics (`SceneRegistry::eval_all`):** Adding pointer-chasing depth-1/2 heap page capture in `tools/trace/linux_trace.py` would let deeper C++ container methods replay to completion offline.

## Round 26 freeze and live certification

Rust freeze on `master`: `3c8635b355821d5b482fae4c7eb54234eb6f568a`.
Frozen `custom-ir` SHA-256:
`848a8764f0dc3eb5656985c55fcd6026e5e1d78aa17ab67e7cc5843df89bf6ec`.
Index schema V19 and QIDX v4 are unchanged.

| Locked gate (24 GiB, no swap) | Result | Wall s |
|---|---|---:|
| Release `custom-ir` build | Passed | 108.70 |
| Workspace Clippy, all targets, `-D warnings` | Passed | 3.62 |
| Workspace tests | 1,796 passed, 0 failed, 33 ignored | 136.14 |
| Ignored Lean suite | 17 passed; no proof escapes found | 29.53 |
| Ignored native x86 differential | 1 passed; 248,200 native cases, 239,344 model runs, 0 mismatches | 9.57 |
| Release fuzz oracles | 44 passed, 0 failed, 2 ignored; 13/13 mutants killed | 11.34 |

- `libcocos2d.dll` recovered `out_writes` from 1,735 to **2,401**. `CCNode::setPosition`
  at `0x180004e80` has one computed site (`0x180004ea0`) with the same three
  corroborated candidates as Round 25's 4→3 narrowing.
- The three SQLite archives are byte-identical; warm reuse replayed 1,466
  SCCs, reanalyzed none, and reported `reuse_fallback: false`. The scorecard
  reports 91 closed, 886 partial and 1,599 open indirect sites.
- **Track 5C v2 live gate did not pass.** At `sqlite3_sleep+0x7f`
  (`0x18000275f`), the default and private-stack-value indexes both report
  `Open`, zero targets, `unclassified_origin`; neither emits `IndirectInitialData`.
  The reusable snapshot records writers for the VFS head at `0x1800f0720`
  but no initializer dispatch path for `sqlite3_sleep`. Reading the four
  writable VFS slots at `0x1800ee140`, `0x1800ee1f0`, `0x1800ee2a0`, and
  `0x1800ee350` confirms the expected `0x18000d3b0` pointer in the image.
  That is byte evidence, not a resolved call edge.
- Emerald `GetNatureFromPersonality` returned `r0=0x0`, `0x1`, and `0x14`
  for `25`, `26`, and `0xffffffff`, supplying only `r0`. The matched ELF
  provided the symbol; replay used the ROM bytes.
- Ranked xrefs show exact hits first and cap default unbounded overlaps at
  five: `sqlite3_bind_double` has 17 exact hits and 143 unbounded overlaps
  (138 omitted by default); `CCNode::update` has 1 exact, 67 other, and 54
  unbounded (49 omitted).

MCP `decompile_pseudo` and the CLI matched byte-for-byte for `CCNode::update`
in both default and strict mode. Index timings and the side-by-side
[`gd-01eb2056` Kuna measurements](PROFILE.md#28-round-26-live-index-and-pseudocode-measurements)
use the frozen binary and the installed DLLs. No prebuilt `rust_hard` was
found in the repository or baseline scratch, so it was skipped.

## Round 25: autonomous deobfuscation, P0 overlay, lossless pseudocode and core depth — freeze `6c17ae6cb5`

Rust freeze `6c17ae6cb5cb98cfeb5c82f004f47675d0caa9e1`; baseline
`167ec0e621b64ee28e7c82ef3f6da7c397f72d41` (docs `f85f4627c8`); release CLI SHA-256
`0bb6c75c3b0737f8f97cd8613bf33956d750f44a8f1889c573e31fb21b1f00f7`.
The archive `~/.cache/custom_ir-round25-6c17ae6cb5-evidence.tar.gz` contains
876 files; SHA-256 `d27a21793eaf9a70ea5c1b179d2fcecb4462da2b4d758ae1b3129786c71a92fa`.
Extraction verified 875/875 manifest payloads: exactly four approved non-PE
indexes and zero forbidden files. See [PROFILE §27](PROFILE.md#27-round-25--v19-qidx-v4-and-core-depth-scalingab).

| Track | What changed and what was checked before freeze |
| --- | --- |
| Baseline and freeze | Serial A/B, scaling and reuse; preflight and final checks verified the baseline and freeze executables. |
| Evaluator (`9ef75c6`, `3414112`) | Sandboxed IR evaluation and SMT output concretization, with CLI and MCP call-site evaluation. |
| Index and byte queries (`e43ca78`) | V19/QIDX v4, RTTI symbols, xrefs, call-site arguments, PE import fixes and initial-image byte reads. |
| Lossless pseudocode (`40130fe`) | Structured rendering retains explicit machine effects. |
| P0 overlay (`8722395`) | DWARF/C import, opt-in MCP writes and CLI/MCP pseudocode; review preserved mapped cartridge symbol aliases for selector ranking. |
| Core depth (`e770d02`, `2cfbbb5`) | Win64 callee-owned home space under `AbiPrivateLocals`, whole-index partial-type fallback, writable-data callback initializer evidence and cross-call receiver scoping. Review preserved independent exhaustive proofs. |
| Freeze review (`3bf5360`, `6c17ae6`) | Closed polish findings and final edge cases: CR splicing, the index-only overlay base and mixed linked-provenance disclosure. |

### Certification matrix and hygiene

| Gate | Exit | Passed | Failed | Ignored | Wall s | Peak RSS KiB |
| --- | --- | --- | --- | --- | --- | --- |
| clippy | 0 |  |  |  | 0.13 | 54784 |
| workspace | 0 | 1757 | 0 | 33 | 111.21 | 786188 |
| lean | 0 | 17 | 0 | 0 | 38.25 | 8518764 |
| x86-native | 0 | 1 | 0 | 0 | 9.39 | 243620 |
| fuzz | 0 | 44 | 0 | 2 | 79.33 | 968548 |
| slot-join-0xdee95eed | 0 | 1 | 0 | 0 | 33.08 | 2046308 |
| codeptr-0xdee95eed | 0 | 26 | 0 | 0 | 0.09 | 48216 |
| slot-join-0x1 | 0 | 1 | 0 | 0 | 0.17 | 48128 |
| codeptr-0x1 | 0 | 26 | 0 | 0 | 0.18 | 48056 |
| slot-join-0x5eed2121 | 0 | 1 | 0 | 0 | 0.18 | 46696 |
| codeptr-0x5eed2121 | 0 | 26 | 0 | 0 | 0.17 | 47764 |
| benchmarks-receipt | 0 | 5 | 0 | 0 | 33.20 | 1508172 |
| link | 0 | 11 | 0 | 0 | 0.90 | 600400 |
| mcp | 0 | 16 | 0 | 0 | 0.68 | 591012 |
| eval | 0 | 13 | 0 | 0 | 0.53 | 581392 |
| pseudo | 0 | 18 | 0 | 0 | 6.74 | 624608 |
| runtime-project | 0 | 3 | 0 | 0 | 0.09 | 23092 |

```text
native x86 seed=0xa6c8d331921e6f05, stubs=3742, native cases=248200, matched model runs=239344, subnormal inputs compared=33714, FpSubnormal=0, legacy subnormal guard=0, FpRoundingMode=0, unsupported=11376, mismatches=0
```

- **39/39** scaling and **7/7** incremental comparisons were byte-identical;
  **11/11** profiles reported `reuse_fallback: false`.
- Lean passed with no tracked escape matches. No added unsafe outside
  Cranelift or Cargo manifest/lock diff; target literal matches were confined
  to Rust PE tests. No guest C, assembly or headers were read.
- Fuzz: `killed 13/13`. All six extended seed gates passed. Slot join killed all four planted mutants per seed; 4,096 cases for `0xdee95eed`, 16,384 each for `0x1` and `0x5eed2121`. The encompassing codeptr filter reran that oracle for each seed.
- Live probes passed after correcting the synthetic driver; the initial
  diagnostic was retained.

### Real-binary A/B and runtime packs

Paired `sqlite3.alone` speedups were **2.630x at j1** and **1.613x at j12**.
Retypd accumulated less time, including in affine projection, and widening
retries fell from 389 to 23. `fmod.alone` and both GeometryDash builds took
longer; `rust_hard` and Emerald changed little. **14/14** freeze A/B indexes
matched the scaling indexes. Wall/RSS, index sizes and solver phases are in
[PROFILE §27](PROFILE.md#27-round-25--v19-qidx-v4-and-core-depth-scalingab).

Track 5D eliminated the pack-induced failure increase on both
`GeometryDash.exe` builds. Cells show default → pack; contracts describe
declared behavior, not verified linked runtime bytes. V18 did not persist
per-function `partial_types`.

| Build | R24 failures | R25 failures | R25 unknown_call | R25 partial_types |
| --- | --- | --- | --- | --- |
| GeometryDash.alone | 7 → 9 | 3 → 3 | 15639 → 8164 | 888 → 1339 |
| GeometryDash.linked | 7 → 9 | 3 → 3 | 15159 → 7669 | 4683 → 4694 |
| libcocos2d.alone | 0 → 0 | 0 → 0 | 3464 → 2637 | 100 → 211 |
| rust_hard | 0 → 0 | 0 → 0 | 474 → 415 | 54 → 54 |

### QIDX v4 latency

Cold = fresh process (OS caches not dropped), median of five runs. Warm = median of 50 requests after one warm-up; CLI output compared byte-for-byte.

| build | selector | cold_archive_ms | cold_qidx_ms | warm_batch_ms | qidx_build_ms | qidx_bytes | stdout_sha256 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | CCNode::update | 622.712 | 39.404 | 1.092 | 731.371 | 25185623 | fd6c432724957e0e5673b68a0dbcc561da348761496f718188fff4dd7b5e4ea7 |
| sqlite3.alone | sqlite3_open | 83.436 | 6.229 | 0.152 | 130.358 | 12522058 | 9c8928d950bb062e41c28181ed0290bed93ea3012dbb72874aca60c47868f1b5 |
| GeometryDash.linked | 0x140046310 | 240.153 | 24.638 | 0.091 | 575.376 | 73730976 | bb7d9065e72e04eaddf1551c54e25767f629b1c1ddae0927302fd2f98f0bd14b |

### Live reverse-engineering excerpts

**RTTI and PE imports.** `--find` exposes both object kinds; select a numeric
RTTI address or qualify an overloaded function before querying references or
callers. Strided may-touch reports are not definite accesses.

```text
Matches for "PlayLayer" (case-insensitive): 0 functions, 10 objects
  object 0x1407d5900 PlayLayer [RTTI]
  object 0x1407d5910 PlayLayer [RTTI]
Cross-references to "0x1407d5900" (0x1407d5900):
  0x14006d270@0x14006d270/ctx0 possible strided read (origin=0x14070e954, stride=1, index=unbounded) at 0x14006d307/ctx0
  0x140074180@0x140074180/ctx0 possible strided read (origin=0x14070ec11, stride=1, index=unbounded) [may-touch] at 0x140074263/ctx0
Matches for "CCSprite::create" (case-insensitive): 0 functions, 6 objects
  object 0x140c9d8b0 libcocos2d.dll!?createWithTexture@CCSprite@cocos2d@@SAPEAV12@PEAVCCTexture2D@2@@Z (cocos2d::CCSprite::createWithTexture) [PE]
  object 0x140c9df10 libcocos2d.dll!?create@CCSprite@cocos2d@@SAPEAV12@XZ (cocos2d::CCSprite::create) [PE]
Callers of libcocos2d.dll!?create@CCSprite@cocos2d@@SAPEAV12@XZ@0x140c9df10/ctx0
  0x1400c4e00@0x1400c4e00/ctx0 via direct external (proved target, unavailable body) at 0x1400c5797/ctx0 continuation-reads=[rax, rbp, rsi, rdi, r12, r13, r14, cf, pf, af, zf, sf, of, xmm0, xmm6]
Callers of libcocos2d.dll!?create@CCSprite@cocos2d@@SAPEAV12@PEBD@Z@0x140c9f8b0/ctx0
  0x1400400d0@0x1400400d0/ctx0 via direct external (proved target, unavailable body) at 0x140040397/ctx0 continuation-reads=[rax, rbx, rbp, rsi, rdi, r12, r13, r14, r15, xmm0, xmm6]
```

**Call-site arguments and concrete evaluation.** `--call-sites` records the
known inputs, not an exhaustive caller set. `sqlite3_libversion_number`
returned with `rax=0x2e6eba`.

```text
Known direct call sites of sqlite3_bind_double@0x18001d0b0/ctx0:
  sqlite3_bind_value@0x18001d280/ctx0 at 0x18001d360/ctx0 [direct] rcx=entry_rcx+0x0 rdx=entry_rdx+0x0 r8=entry_r8+0x0 r9=0x0
  sqlite3_bind_value@0x18001d280/ctx0 at 0x18001d375/ctx0 [direct] rcx=entry_rcx+0x0 rdx=entry_rdx+0x0 r8=entry_r8+0x0 r9=0x0
```

**Receiver narrowing.** `CCNode::setPosition` narrowed from 4 to 3 targets,
dropping `0x18007dd40/ctx0` without making the set exhaustive. The
GeometryDash standalone and linked probes retained their existing site classifications.

```text
?setPosition@CCNode@cocos2d@@UEAAXMM@Z@0x180004e80/ctx0 bb1 0x180004ea0/ctx0 ComputedCall TableRun Corroborated targets=3 ABI-conditional (stack frame) slot=+0xb8 vptr=+0x0 reason=receiver_scoped_readonly_dispatch_slot 0x180004e60/ctx0 0x18005f180/ctx0 0x18008f850/ctx0
```

**Synthetic XOR and stack string.** The call-site replay decoded `Alpha`;
`--stop-at` exposed the inline stack string. MCP used `annotate_symbol`,
`define_struct` and `add_site_note`, then rendered the refinement in strict
pseudocode. CLI replay with the same sidecar kept the annotations separate
from analysis evidence:

```text
  // Presentation overlay (not analysis evidence):
  // 0x4010c0/ctx0 [overlay:agent] name=Some("decoded_name") comment=None
  //   parameter rdi=encoded [overlay:agent]
  // 0x4010c0/ctx0@0x4010c0/ctx0 [overlay:agent] comment=None [overlay:agent] decoded=Some("café") utf16le=None bytes=None
  // struct Example [overlay:agent] size=Some(8)
```

### Brief + Mem2Reg versus pseudocode

Tokens below are whitespace-delimited words, not model tokenizer tokens. Full verbatim stdout and diagnostics are in `excerpts/`.

| Target | Brief lines | Brief bytes | Brief tokens | Pseudo lines | Pseudo bytes | Pseudo tokens |
| --- | --- | --- | --- | --- | --- | --- |
| cocos-init | 39 | 2731 | 295 | 24 | 2286 | 246 |
| cocos-update | 250 | 12749 | 1473 | 221 | 11416 | 1248 |
| emerald-nature | 48 | 2767 | 325 | 45 | 2305 | 289 |
| gd-040830 | 281 | 14447 | 1681 | 246 | 13627 | 1552 |
| gd-046310 | 90 | 5078 | 601 | 67 | 4676 | 526 |
| rust-push-const | 192 | 11172 | 1311 | 153 | 8460 | 977 |
| sqlite-bind-double | 251 | 11841 | 1479 | 211 | 9575 | 1158 |
| sqlite-sleep | 353 | 18012 | 2169 | 302 | 15540 | 1835 |

From `cocos-init-pseudo.txt` (opening excerpt):

```text
fn cocos2d::CCSprite::init() { // @0x18008eca0 (ctx 0)
  // ABI inputs: rcx
  bb0:
    %0: bv64 = read_reg<bv64>(rcx);
    %1: bv64 = *(bv64*)(%0); // @0x18008eca0
    %7: bv16 = read_input[0, bv16](); // @0x18008ecaa
    %18: bv64 = %1->field_380 /* +0x380:bv64 (Retypd); base=%1 */; // @0x18008ecac
```

### Limits and Round 26 directions

- Pseudocode achieved 1.13x–1.63x line reduction on the headline comparisons,
  short of >=3x; the full table also includes the smaller Emerald reduction.
  Register-flush trap diamonds, `MachineReturn` flag/jump rendering and
  prologue/call-push boilerplate still dominate. Compact the rendering without
  hiding those effects.
- Track 5C initializer tables passed synthetic tests, but `sqlite3.dll`
  recorded 0 initializer-only edges and 0 writable-initial-data sites. Seek a
  real-binary witness before claiming coverage gains.
- Emerald eval returned for `r0=0,24`. Sampled `r0>=25` stopped on
  uninitialized `r4` (`undefined or wrong-width register 4`), not a returned
  remainder. The separate guarded receipt reports `[0,24]`; it does not
  discharge the concrete evaluator's missing input. Investigate entry state.
- `libcocos2d.alone` slowed with richer Win64 home-space and Retypd work:
  baseline/freeze wall ratios were 0.627x at j1 and 0.629x at j12;
  default `out_writes` fell from 2400 to 1735. Profile the extra solver work
  and account for lost write evidence before claiming a net precision win.

## Round 24: guarded checks, callback evidence and banked ABI — freeze `167ec0e621`

Rust freeze `167ec0e621b64ee28e7c82ef3f6da7c397f72d41`; baseline
`3742ce84dc583bb70e47915dede1d4325e8e421b`; release CLI SHA-256
`dc4a6d1f20bda6aac6907fba0b9eea5f340e7715caceaf9c8ad71437fba40a17`.
The archive `~/.cache/custom_ir-round24-167ec0e621-evidence.tar.gz` contains
678 files; SHA-256 `8266af85198b4af11e26f53fce45ee148ce4372fcff0c81a85df5f76de35e12a`.
Every extracted SHA-256 was verified; it holds exactly four approved non-PE
indexes and no guest binaries. See [PROFILE §26](PROFILE.md#26-round-24-callback-evidence-and-retained-sessions).

| Track | What changed and what was checked before freeze |
|---|---|
| 0 — baseline and freeze | Baseline `3742ce84dc`, freeze `167ec0e621`; separate serial A/B and scaling runs, byte comparisons across jobs and reuse. No separate Track 0 Rust commit is identified in the range. |
| 1 — CLI and proofs (`1323228`, `055b973`, `c242e02`, `8cc63b2`, `4ac1f01`, `854ebe5`, `4ec14f5`, `f1e50c3`) | Demangled lookup, resilient batches, root-only reports, field-budget fallback and distinct MXCSR guards. Review fixes validate receipts independently of declarations, carry register state through joins and backedges to observed terminators, require reachability for unread-input independence, and preserve fatal errors, root diagnostics and qualified find IDs. |
| 2 — runtime contracts and allocation effects (`8f81e5f`, `437411c`, `48c84b6`, `9defa40`, `8fe1fdb`) | V18 transports bounded allocation lifetimes and conditional result fields through direct and linked calls. Review fixes distinguish open exits from declared termination, cut sink proofs at ordinary calls and trapping FP, retain potential aliases, require live sites for field disjointness and reject conflicting ELF names at one address. |
| 3 — dispatch and callbacks (`7febffa`, `80057b7`, `08fe271`, `14428f7`, `a114ffa`, `f0c7bb1`, `9489f27`, `3e00f38`) | RTTI narrows comparable receiver families and retains unknown tables. Stored values and independently read immutable copy lanes corroborate callbacks without closing sites. Review fixes bound joins and phi walks, handle overlapping ICF families, require source-width alignment and keep possible frame aliases out of receiver scopes. A merged linked tail keeps the linked condition without falsely retaining a singleton witness. |
| 4 — retained sessions (`1c50232`, `ec3d982`, `768e2eb`, `4b14718`) | Read-only bounded MCP stdio tools serve the bound archive or QIDX v3 session. Review fixes reject explicit null tool arguments, bind scorecards to the session, keep values out of flag parsing and share supported JSON option validation with the CLI. |
| 5 — banked ABI (`27810a5`, `215abc2`, `167ec0e`) | FP/vector lanes enter reuse identity without changing integer stack-return receipt digests. Review fixes distinguish may-clobbers from definite FP results, retain FP liveness across substitution and unsafe continuations, include O32 leading FP arguments and both even FP return cells, and retain linked provenance for overlapping tail targets. |

### Certification matrix and hygiene

| Gate | Exit | Passed | Failed | Ignored | Wall s | Peak RSS KiB |
| --- | --- | --- | --- | --- | --- | --- |
| clippy | 0 |  |  |  | 0.14 | 55272 |
| workspace | 0 | 1631 | 0 | 33 | 109.25 | 786284 |
| lean | 0 | 17 | 0 | 0 | 24.56 | 8370340 |
| x86-native | 0 | 1 | 0 | 0 | 9.49 | 243456 |
| fuzz | 0 | 44 | 0 | 2 | 77.69 | 951592 |
| slot-join-0xdee95eed | 0 | 1 | 0 | 0 | 31.42 | 1904068 |
| slot-join-0x1 | 0 | 1 | 0 | 0 | 0.17 | 48324 |
| slot-join-0x5eed2121 | 0 | 1 | 0 | 0 | 0.18 | 48304 |
| codeptr-0xdee95eed | 0 | 23 | 0 | 0 | 0.08 | 48492 |
| codeptr-0x1 | 0 | 23 | 0 | 0 | 0.17 | 47436 |
| codeptr-0x5eed2121 | 0 | 23 | 0 | 0 | 0.18 | 47564 |
| benchmarks-receipt | 0 | 5 | 0 | 0 | 30.5 | 1389588 |
| link | 0 | 11 | 0 | 0 | 0.85 | 584460 |
| mcp | 0 | 7 | 0 | 0 | 0.44 | 568684 |
| runtime-project | 0 | 3 | 0 | 0 | 0.08 | 24012 |

```text
native x86 seed=0xa6c8d331921e6f05, stubs=3742, native cases=248200, matched model runs=239344, subnormal inputs compared=33714, FpSubnormal=0, legacy subnormal guard=0, FpRoundingMode=0, unsupported=11376, mismatches=0
```

- **39/39** scaling comparisons and **7/7** incremental comparisons were
  byte-identical; **11/11** reuse profiles reported `reuse_fallback: false`.
- Freeze checkout and sibling `sat_solver` were clean; `Cargo.lock` was unchanged
  from `28360ce`; the release SHA-256 was verified. No added unsafe outside
  `crates/ir-cranelift/`; Lean source scan clear and rule proof axiom allowlist
  passed. Added target-specific literal matches were confined to Rust tests.
- No Clippy diagnostic; Cargo emitted baseline `sat_solver` manifest
  lint-inheritance notices. Emerald and SM64 checks used binary images and
  project metadata, not guest C, assembly or headers.

### Live reverse-engineering and real-binary observations

| A/B metric | sqlite3.alone | libcocos2d.alone | GeometryDash.alone | GeometryDash.linked | rust_hard |
| --- | --- | --- | --- | --- | --- |
| partial_indirect | 6 → 885 (879) | 2153 → 2150 (-3) | 3686 → 3737 (51) | 3684 → 3735 (51) | 135 → 141 (6) |
| open_indirect | 2479 → 1600 (-879) | 766 → 765 (-1) | 30985 → 30934 (-51) | 30968 → 30917 (-51) | 205 → 199 (-6) |
| closed_indirect | 90 → 90 (0) | 2218 → 2218 (0) | 60846 → 60846 (0) | 60823 → 60823 (0) | 1620 → 1620 (0) |
| corroborated_slots | 0 → 15 (15) | 2140 → 2136 (-4) | 3653 → 3704 (51) | 3651 → 3702 (51) | 72 → 72 (0) |
| unresolved_local | 655 → 607 (-48) | 1744 → 1393 (-351) | 5747 → 5346 (-401) | 5747 → 5346 (-401) | 305 → 302 (-3) |

**SQLite.** Corroborated callback sites rose from 6 to 885 and corroborated
candidate targets from 243 to 1166; neither implies closure. Mutex and I/O
sites, then the `sqlite3_initialize` fallback and banked ABI excerpts:

```text
sqlite3_sleep@0x1800026e0/ctx0 bb5 0x180002714/ctx0 ComputedCall Field Corroborated targets=1 from 0x1800ed0a0 reason=candidates_not_exhaustive 0x180011230/ctx0
sqlite3_sleep@0x1800026e0/ctx0 bb12 0x180002725/ctx0 ComputedCall Field Corroborated targets=1 from 0x1800ed0b0 reason=candidates_not_exhaustive 0x1800016c0/ctx0
sqlite3_sleep@0x1800026e0/ctx0 bb15 0x180002735/ctx0 ComputedCall Field Corroborated targets=1 from 0x1800ed0c0 reason=candidates_not_exhaustive 0x1800016c0/ctx0
0x1800b32d0@0x1800b32d0/ctx0 bb13 0x1800b3346/ctx0 ComputedCall TableRun Corroborated targets=1 slot=+0x28 vptr=+0x0 reason=shape_scoped_callback_table_slot 0x180005640/ctx0
0x1800b32d0@0x1800b32d0/ctx0 bb17 0x1800b33cc/ctx0 ComputedCall TableRun Corroborated targets=2 slot=+0x18 vptr=+0x0 reason=shape_scoped_callback_table_slot 0x1800046a0/ctx0 0x18000bee0/ctx0
  Notice: type-analysis budget: partial types (25 functions in partial regions, 0 widened; 0 callee summaries reduced, 0 withheld). Lifted IR and effects are retained.
  MXCSR-control guards: 115 sites in 6 functions (--assume-default-mxcsr under the default-control precondition)
  inputs [rcx, rdx, r8, r9, xmm2] {rcx: ptr -> S0; rdx: bits64; r8: unknown; r9: unknown; xmm2: bits128}
  outputs [rax, xmm0] {rax: bits64; xmm0: bits128}
  preserved [rbx, rdi, xmm6]; must-write []
  outputs [rax] {rax: bits64}
  return values (proved at every modeled return, for any caller):
    rax:bv64 = 0x2e6eba
```

**Cocos.** `CCNode::setPosition` has 4 find matches; the point overload at
`0x180004e60/ctx0` has no matching computed target site in that probe. The
float overload and `CCNode::update` retain partial candidates. The latter
exposes an FP argument and preserved vector register; `getPositionX` has an
XMM result. The following site excerpts list only the targets printed on the
first line for each site.

```text
unmodeled instructions: 24 functions; MXCSR-control guards: 5622 sites in 615 functions
Matches for "CCNode::setPosition" (case-insensitive): 4 functions, 0 objects
?setPosition@CCNode@cocos2d@@UEAAXMM@Z@0x180004e80/ctx0 bb1 0x180004ea0/ctx0 ComputedCall TableRun Corroborated targets=4 slot=+0xb8 vptr=+0x0 reason=slot_of_stored_readonly_tables 0x180004e60/ctx0 0x18005f180/ctx0 0x18007dd40/ctx0
?update@CCNode@cocos2d@@UEAAXM@Z@0x1800055d0/ctx0 bb5 0x180005601/ctx0 ComputedCall TableRun Corroborated targets=21 slot=+0x60 vptr=+0x0 reason=slot_of_readonly_tables_stored_at_the_vptr_offset 0x180001f70/ctx0 0x1800036a0/ctx0 0x1800036d0/ctx0
?update@CCNode@cocos2d@@UEAAXM@Z@0x1800055d0/ctx0 bb13 0x180005626/ctx0 ComputedCall TableRun Corroborated targets=10 slot=+0x30 vptr=+0x0 reason=slot_of_readonly_tables_stored_at_the_vptr_offset 0x180001f70/ctx0 0x1800036d0/ctx0 0x1800037b0/ctx0
  inputs [rcx, r8, r9, xmm1, xmm2] {rcx: ptr -> S0; r8: unknown; r9: unknown; xmm1: unknown; xmm2: unknown}
  inputs [rcx, rdx, r8, r9, xmm1] {rcx: ptr -> S0; rdx: bits64; r8: unknown; r9: bits64; xmm1: bits128}
  preserved [rbx, xmm6]; must-write []
  ABI inputs (rcx:ptr<Shape#0>:bv64) -> ABI results (xmm0:?:bv128)
Matches for "CCSprite::create" (case-insensitive): 7 functions, 0 objects
Matches for "CCSprite::create" (case-insensitive): 0 functions, 0 objects
```

**Rust.** `--root-only` printed the requested `PushConstOp::exec` body while
retaining indexed evidence. The dependence verdict is for a different method,
`PushConstOp::opcode`.

```text
depends-on bb0 (return):%2 (rax):rdi: INDEPENDENT (input register rdi is unread)
Matches for "PushConstOp::exec" (case-insensitive): 1 functions, 0 objects
  function _RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec@0x55555556f120/ctx0 (rust_hard::PushConstOp::exec) [analyzed, returns 1, calls 2, unresolved-indirect, unknown-call, unknown-read, unknown-write, trap, read-input]
Brief "x86-64 ELF" — canonical discovery L1; 60 analyzed / 60 discovered functions
Indexed evidence: matched image, ISA and ABI; snapshot view="canonical" (report only; --verbose for assumptions)
  ABI inputs (rcx:?:bv64, rdx:ptr<Shape#193>:bv64, rdi:ptr<Shape#3>:bv64) -> ABI results (rax:?:bv64, rdx:?:bv64, xmm0:?:bv128, xmm1:?:bv128)
```

**Classic Emerald.** `check --project` on `GetNatureFromPersonality` uses the
proved `__umodsi3` guarded postcondition without replacing the call. The
bounds verdict is `complete_bounds`.

```text
Function: GetNatureFromPersonality @ 0x0806d088 (thumb; from canonical discovery L1, 1 bound callee summaries), 2 blocks
Contracts: image: immutable bytes as ROM tables; private stack: proved private frame (AbiPrivateLocals); memory: ordinary byte RAM; callee summaries: 0 applied, 1 calls kept; guarded receipt postconditions: 1
  proved-receipt at bb0: normal-return register r0 is below the entry divisor when the divisor is at least 4; no call witness
  call to __umodsi3 at 0x0806d08c kept: guarded postcondition is not an executable result model
bounds bb1 (return):%14 (r0): unsigned [0x0, 0x18], signed [0, 24], known zero 0xffffffe0 one 0x0; complete: optimal for the projection; 12 solver calls
```

**MCP stdio (QIDX v3).** Initialization, stats and find succeeded. The two tool
replies were not truncated (`original_bytes` 4547 and 220).

```text
{"id":1,"jsonrpc":"2.0","result":{"capabilities":{"tools":{}},"protocolVersion":"2024-11-05","serverInfo":{"name":"custom-ir","version":"0.1.0"}}}
```

**Opt-in packs.** Counts below are default → pack (delta). Unknown counts are
function rows and return-register additions count per-row occurrences. The
packs declare behavior; they do not verify the linked runtime bytes. See
PROFILE for all metrics, including closed/open sites and increased failures.

| Metric | GeometryDash.alone | GeometryDash.linked | libcocos2d.alone | rust_hard |
| --- | --- | --- | --- | --- |
| unknown_call | 15626 → 8164 (-7462) | 15146 → 7669 (-7477) | 3464 → 2637 (-827) | 474 → 415 (-59) |
| unknown_read | 15668 → 8536 (-7132) | 15340 → 8208 (-7132) | 3964 → 3681 (-283) | 545 → 510 (-35) |
| unknown_write | 15673 → 8544 (-7129) | 15317 → 8188 (-7129) | 3722 → 3441 (-281) | 523 → 490 (-33) |
| failures | 7 → 9 (2) | 7 → 9 (2) | 0 → 0 (0) | 0 → 0 (0) |
| return_registers | 210077 → 312175 (102098) | 226206 → 329438 (103232) | 59462 → 79702 (20240) | 9136 → 13907 (4771) |

### Verification limits and Round 25 directions

- The real `CCSprite::create()` factory withholds the returned vptr across
  cyclic allocation retry and unclosed virtual `init()`/`autorelease()`.
  Prove the cycle, call closure and retained lifetime before publishing a vptr.
- `CCNode::setPosition(float, float)` falls back to 4 corroborated targets:
  the Win64 home-space spill at `entry_sp+0x10` is not proved private by
  `frame.rs`. Prove slot ownership and interference bounds before using it
  as intact-receiver evidence.
- Optional Track 3C did not land. Prioritize a bounded cyclic factory summary
  with lifetime and call-closure controls, then repeat the real Cocos probes.
- `--find CCSprite::create` finds no functions in either GeometryDash index
  and 7 in the Cocos DLL index. The certification transcript does not give a
  causal explanation. The result is consistent with lookup over the bound
  index's own function catalog rather than cross-library search; a zero match
  does not establish factory absence.

## Round 23: linked dispatch, scoped receipts, realigned frames & seekable queries — freeze `3742ce84dc58`

Rust freeze `3742ce84dc583bb70e47915dede1d4325e8e421b`; baseline
`6cd9ea13cac6`; release CLI SHA-256
`9e63cb278e425f034999caacf4471d23391d6f5185f222563d31278a0b5ebcb8`.
The verified evidence archive is `~/.cache/custom_ir-round23-3742ce84dc-evidence.tar.gz`
(SHA-256 `ecf002d8c9feca0f2557e1e4e645ed04da2ba75bf1e1b452ca2c991c156ca596`,
331 files verified). A/B, scaling, determinism, reuse and query latency are in
[PROFILE §25](PROFILE.md#25-round-23-exact-retypd-work-and-seekable-queries).

| Track | What changed | What it does not establish |
|---|---|---|
| 1 — index and analysis (`42c1880`, `b6c06a5`, `571ef4b`, `7ccb582`) | Adds deterministic `custom-ir scorecard`, scoped Rust v0 name lookup, and separate modules behind the value and effects analysis facades. The freeze archive schema is V17. | A scorecard measures recorded evidence, not missing coverage. Scoped lookup is not a general-purpose symbol demangler. |
| 2 — exact Retypd work (`270cdfb`) | Compacts scheme relations and sketch tags, indexes live copy transit, affine demand states and original field observations, shares imported effects, and moves cache checksums and decoding out of the spool mutex. | Does not change the projection budget, constraint order, published precision or SCC worker admission. The freeze A/B measures the whole change set, not any one optimization. |
| 3A — linked dispatch (`6bbeed5`, `fe8a26a`, `06524b1`, `3742ce8`) | V17 transports bounded immutable dispatch prefixes and explicit table relocations. Exact receiver-linked initializer writes can corroborate an indirect site while preserving the library, table and slot provenance. | A foreign table coordinate is not a machine value, and a linked candidate does not close a site. In linked `GeometryDash.exe`, initializer writes were observed but none placed; the harvested index has no linked tables, entries or slots. |
| 3B — unwind-free Win64 virtual methods (`9b4d721`, `9e65cd0`, `d43e9f6`) | Recovers strict leaf roots in stored immutable DIR64 pointer runs only with a corroborating receiver-linked store and dispatch witness. Matching entry-vptr displacement and proved receiver relays keep unrelated hierarchies out of the leaf join. Linked `GeometryDash.exe` records 185 roots and 18 leaf-backed sites. | Not a blanket relocation-based root rule or exhaustive dispatch. Ambiguous receivers and incomparable tables or relays do not authorize leaf targets; the counts do not measure missed overrides. |
| 3C — scoped receipts (`28938c2`, `0195e4b`, `ad06cd6`, `213b047`) | Proves the Emerald helper's `entry(r1) >= 4 => exit(r0) <u entry(r1)` bound, discharged only from caller facts; sharpens `GetNatureFromPersonality` from `[0, 255]` to `[0, 24]`. The x86-64 `RET+8` projection uses independently checked DRAT and a strict frame check bound to the bytes and ABI and replayed on admission. | Guarded observations are not executable L3 assumptions or canonical discovery inputs. An unproved divisor guard gives no bound; a damaged return slot or wrong exit SP gives no stack-return receipt. |
| 3D — realigned frames (`5737ed7`) | Separates entry-anchored spills, home space and return slot from locals below the dynamically aligned SP; checks alignment, restoration and ABI call floors. | Does not infer a frame when the two regions cannot be shown disjoint. Banked FP/vector ABI lanes remain out of scope: recovering stack addresses does not establish argument, result or preservation rules for a separate register bank. |
| 4 — indexed queries (`fd23290`, `398ae1d`, `06524b1`) | `WorkspaceSession` retains query state, and QIDX v2 seeks validated rows from a cache bound to the exact archive bytes and schema. Archive, cache and JSON-lines batch paths share selection and rendering. | QIDX is not a replacement archive or interchangeable across different archive bytes. The latency sweep is measured, not a bound for arbitrary queries. |

### Live reverse-engineering & real-binary observations (in the evidence archive)

* **`GeometryDash.exe`: local evidence vs linked evidence.** The linked
  scorecard records 3,651 corroborated slots; these are not linked-library
  slots. `re/GeometryDash-linked-metrics.json` records 14 initializer-write
  rows in 14 functions, none placed, and zero linked tables, entries or
  slots. The initializer at `0x140040830/ctx0` is an example of a recorded
  write, not proof of a class-wide initializer or stable vptr.
  The harvested outputs do not independently identify a derived-vptr
  overwrite or include standalone real-table probe transcripts.
* **`GeometryDash.exe`: strict leaf evidence.**
  `re/GeometryDash-leaf-vtable-root.txt` records root `0x14004beb0/ctx0`
  with table `0x140754668`, slot address `0x140754a00` and vptr store
  `0x1402089a4`. `re/GeometryDash-leaf-vtable-site.txt` shows the
  `0x140046310/ctx0` row also retains open sites; leaf corroboration is
  not closure of the function's indirect transfers.
* **Rust v0 scoped lookup (`rust_hard`).** The archived queries resolve
  `Formatter::debug_tuple_field1_finish` to `0x5555555a71d0/ctx0` and
  `PushConstOp::exec` to `0x55555556f120/ctx0`, keeping the original `_R...`
  names in the output.
* **Receipt controls.** `re/emerald-proved-ScrCmd_random.txt` and the receipt
  gate report no guarded conclusion when the divisor may be zero.
  `re/x86-ret8.txt` reports an independently checked DRAT refutation for
  normal return with an intact slot and `exit SP = entry SP + 8`; `bad_slot`
  and `bad_sp` are rejected.

### Verification, exceptions and next ideas

* Release, freeze IR/index (**180 / 180**), workspace Clippy
  (`-D warnings`, **zero Clippy warnings**), and workspace tests
  (**1,562 passed, 0 failed, 33 ignored**) passed. Sibling Cargo manifest
  warnings are not Clippy diagnostics.
* Lean: **17 / 17**; tracked Lean source scan: **zero proof escapes**.
  Native x86 differential: **248,200 native cases, zero mismatches**;
  the log separately reports unsupported cases.
* Fuzz: **44 passed, 0 failed, 2 ignored**, **13 / 13** mutant controls
  killed. Slot join: **4 / 4** mutants killed per seed over three seeds
  (4,096 cases at `0xdee95eed`, 16,384 each at `0x1` and `0x5eed2121`).
* x86 benchmarks plus Emerald receipts: **5 / 5 combined**. ELF/PE link:
  **8 / 8**. x86-64 `RET+8`: **1 / 1**.
* Determinism: **39 / 39** byte-identical across the parallel scaling
  sweep, and **7 / 7** reusable comparisons byte-identical, with no reuse
  fallback.
* Next high-signal directions:
  1. **Fresh-object and allocator contracts** under explicit
     `ValidHeapLifetime`; do not infer freshness from an observed write.
  2. **Retypd shape-indexed field points-to** to distinguish receivers and
     subobjects without merging unrelated hierarchies by vptr offset alone.
  3. **Banked FP/vector ABI lanes:** model their argument, return and
     preservation rules independently of stack-frame recovery.

## Round 22: Win64 frames & canaries, fat-pointer vtables, virtual tail jumps, projection & slot speedups — freeze `638e3a5f80`

Rust freeze `638e3a5f802f86cb2aa37971ab387352213d25c4`; the release CLI's SHA-256
is `43e0d8ca6a2d7b76fe7898fdbb6310ff58d7ee02457c0ffc8025b1fa8ed31337`. Workspace
Clippy (`--all-targets -D warnings`) passed. Unfiltered `cargo test --locked
--workspace`: **1,508 passed, 0 failed, 30 ignored**. Scaling, determinism,
uncontended A/B and reuse measurements are in
[PROFILE §24](PROFILE.md#24-round-22-win64-frame-recovery-projection-speedups-and-bounded-dispatch).
No guest C, asm or headers were read. No `unsafe` and no Lean proof escape
were added, and no target, game or symbol literal was added outside
`#[cfg(test)]`.

| Track | What changed | What it does not establish |
|---|---|---|
| Win64 / O32 frames & `/GS` canaries (`6e9a001`) | Protects ABI callee-owned parameter home space (`[+8, +40)` on Win64; `[0, +16)` on MIPS O32) across unclassified stores and sub-calls, and preserves prologue callee-saved register spills in Win64 `[+8, +40)` home space across lower-local loans (`save_reads`/`restore_writes`); protects `[0, pointer)` return slots when published arguments grow upward above the return slot; cancels `/GS` stack-cookie XORs (`(v ^ Stack(k)) ^ Stack(k)`) under `AbiPrivateLocals` while keeping the cookie slot `Escaping` so `mem2reg` never erases runtime security checks; marks frame-verified computed `IndirectJump` blocks `tail_ready`. | Functions whose stack pointer is dynamically realigned (`and rsp, -align`) without a recovered frame pointer, or that pass home-space slot addresses to callees, still treat affected slots as escaping. |
| Cyclic affine projection (`0a265fa`) | Output-isomorphic speedups in `solve.rs`: replaces per-DFS-frame heap-allocated `BTreeSet<usize>` cycle blockers with inline `Blockers` (`u128` + overflow `Vec`), uses dense `Vec` hub lookup with a hub-free fast path in `AddressGraph::next_step`, and accumulates rows in reusable `FxHashMap` scratch maps materialized into `BTreeMap`s only on `Ok`. Uncontended `sqlite3.dll` serial `affine_projection_us` dropped **140.72 s → 73.52 s** (**−47.8%**) and wall time **264.18 s → 182.19 s** (**1.45×**). | Does not skip doomed exact `Cycle::General` attempts (`widened_region_retries` on `sqlite3.dll` is 389 vs 416); see the non-monotonicity proof below. |
| Scheduler permits & dispatch window (`10693e0`) | Closes R21 open findings 1 and 2: deletes `whole.rs`'s separate `Busy` counter, unifies main worker and SCC-fallback helper threads under `schedule::Permits` (`active <= --jobs` invariant), and bounds unmerged out-of-order topological dispatch to `max(128 * jobs, 1024)` components (`GeometryDash.exe` at 12 jobs: **30.89 s**, 3,200 MiB RSS). | Bounds unmerged component count rather than exact byte footprint of finished `SccRecord`s. |
| Stack-aware `vptr`, Rust `dyn` vtables, virtual tail jumps & memoized slot joins (`76201c3`) | Closes R21 audit findings 1–2, open finding 3 and ideas 2–3: filters stack/frame-derived bases out of `displacement()` (`vptr = None` instead of negative frame offsets, keeping `0` on non-stack dynamic virtual-base sums); recognizes 3-word metadata-headed fat-pointer vtables `[drop_or_null, size, align, method_0, ...]` (stored or passed in `table_arguments`, including `vptr != Some(0)` `drop_in_place`) and stops extents at `stored_tables` starts; joins `tail_ready` `IndirectJump` slot/field sites (`IndirectProfile::tail_jumps`); memoizes `SlotAnswer` per `(vptr, slot, format)` with honest `"join_budget_capped"` attribution; clears unproved join/slot metadata on rows closed by `discovery`'s own proof. Killed 4/4 mutants across 4,096- and 16,384-case differentials. | Unexported Win64 leaf virtual methods without `.pdata` still terminate `GeometryDash.exe` vtable prefixes early (27,997 / 31,570 call slots and 502 / 564 tail slots remain open). Cross-DLL `.rdata` vtables remain invisible without a V17 table export. |
| V16 slot & type-signature diffing (`638e3a5`) | `custom-ir diff` compares V16 `evidence.slot` when both snapshots carry dispatch slots (`dispatch_slots_available` otherwise), and summarizes matched-row structural type-signature changes (`input_types`, `output_types`, `shapes`) in `diff` and `diff --summary` without altering `changed_functions`. Also fixed the two R21 doc notes (`Classic Emerald` label in `PROFILE.md` §23 and `custom-ir diff` type-signature scope). | Structural type-signature deltas are reported as image-wide counts; per-row `S0`/`S1` graph isomorphism is not computed by `diff`. |

### Live reverse-engineering & real-binary observations (in the evidence archive)

* **Rust `dyn Trait` recovery (`rust_hard`).** Corroborated call slot sites rose
  from **0 / 65** in R21 to **64 / 65** (2,339 targets, exceeding R19's 63 / 65
  while rejecting uncorroborated data words); the sole 0-target site reads the
  non-code `size` word at `slot=+0x8`. In
  `core::fmt::Formatter::debug_tuple_field1_finish`, stack-spilled fat pointers
  that R21 misclassified as `vptr=-0x40` now report `slot=+0x18 vptr=?` and
  corroborate alongside `+0x8` container sites; across `rust_hard`, negative
  `vptr`s dropped **20 → 1**, where the single remaining `-0x8` is the genuine
  reverse-cursor `*(ptr - 8)` fat-pointer walk in
  `Vec<Box<dyn OpHandler>>::drop`, which corroborates `drop_in_place` without
  pulling in `vptr=0` C++ tables. Admitting validated fat-pointer vtables from
  `table_arguments` also corroborated closures under `std::panicking::default_hook`,
  and virtual tail jumps gained **8** corroborated sites. (Ergonomic observation:
  `rust_hard` uses Rust v0 symbol mangling `_R...`, which `symbol.rs`'s scoped
  tier does not yet decode; substring and `PC/context` selectors still resolve
  every symbol.)
* **Win64 frames, `/GS` cookies & virtual tail jumps (`libcocos2d.dll`).** Most
  of R21's 1,135 open residual indirect jumps were ordinary `ret` instructions
  in functions with MSVC `/GS` `cookie ^ rsp` checks or Win64 `[rsp+0x08..0x20]`
  callee-saved home-space spills. Recovering those frames gave **474** functions
  machine returns, **1,131** functions more preserved registers, **1,962**
  functions fewer bogus callee-saved register inputs, **75** newly closed
  `unknown-write` rows (such as `CCAtlasNode`, `CCLayerColor` and `CCMenuItem`
  copy constructors and `operator=`), **107** new `return_origins` rows, and
  **662** new proved `out_writes` across 88 rows. Virtual tail-jump corroboration resolved **214**
  jump sites (cutting open residual jumps **1,135 → 347**), including
  `CCSprite::init@0x18008eca0`'s `jmp [rax+0x380]` (`slot=+0x380 vptr=+0x0`, 18
  targets including `CCSprite::initWithTexture`), while cutting serial index
  time **47.61 s → 26.40 s** (`1.80×`) and peak RSS **1,555 → 923 MiB**.
* **`GeometryDash.exe` slot join memoization & frame gains.** R21's 986 / 31,570
  slot coverage was throttled not only by missing leaf `.pdata` entries, but
  also because unmemoized `SlotQuery` scans over ~1,300 `vptr=+0x0` tables
  exhausted `MAX_FIELD_COMPARISONS` (`writer_limited: 24,003`) roughly a quarter
  of the way through the image and mislabeled budget-empty sites
  `no_table_stored_at_the_vptr_offset_reaches_the_slot`. Memoizing `SlotAnswer`
  cut `writer_limited` **24,003 → 57**, raised corroborated slot call sites
  **986 → 3,573** (`20,568` targets, **5.76 targets/site**), corroborated **62**
  virtual tail jumps, gave **1,543** functions machine returns and **1,768**
  functions more preserved registers (while **2,682** shed bogus inputs), and
  reduced `unresolved-indirect` rows by **1,027** (`6,162 → 5,135`) and open
  residual jumps **4,399 → 2,645**.
* **Cross-ISA bonus on N64 SM64 & `cpp_hard`.** Because MIPS O32 also defines a
  16-byte caller-allocated argument home space (`[sp+0..16)`), protecting ABI
  home space recovered stack-spilled callback parameters in SM64's
  `jal_80268f78` and `jal_8029a2f8` (`jal_80268f78` now corroborates
  `jal_802530a0` as `ComputedCall Param Corroborated stack-frame`). On
  `cpp_hard`, `SceneRegistry::eval_all` keeps its exact 3 virtual-base targets
  at `slot=+0x10 vptr=+0x0`, and one cold cleanup helper loses
  `unresolved-local`. Classic Emerald is byte-identical to R21, and `custom-ir
  diff --summary` against R19 now directly reports `960 matched rows (71
  input_types, 65 output_types, 936 shapes)`.

### Research literature evaluated

* **Activation records & stack cookies — *WYSINWYX* (Balakrishnan & Reps, TOPLAS
  2010) vs *Howard* (Slowinska et al., NDSS 2011):** Adopted static ABI-region
  partitioning of activation records (separating return address, callee-owned
  parameter home space and local spills, plus algebraic canary XOR cancellation)
  to keep frame recovery offline, sound under `AbiPrivateLocals` and
  deterministic; rejected *Howard*'s dynamic execution-trace excavation.
* **Vtable layouts & leaf roots — *MARX* (Pawlowski et al., NDSS 2017),
  *vfGuard* (Prakash et al., NDSS 2015), *ShrinkWrap* (Haller et al., ACSAC
  2015), *OOAnalyzer* (Schwartz et al., 2018):** Adopted ABI-structural vtable
  header validation distinguishing embedded C++ prefix vtables from Rust's
  Itanium-like 3-word fat-pointer metadata header `[drop, size, align,
  methods...]` and table-start boundary stopping; rejected unfiltered `.reloc`
  executable-address prefix admission without constructor/subobject receiver
  filtering because *ShrinkWrap* / R21's experiment show cross-hierarchy
  `vptr=+0x0` merging inflates fanout ~10× (~60 vs 5.8 targets/site).
* **Cyclic field projection — *Retypd* (Noonan, Loginov & Cok, PLDI 2016):**
  Adopted output-isomorphic data-structure acceleration of cyclic affine demand
  walks (`solve.rs`). Evaluated and rejected subgraph-monotonicity predictors
  for skipping doomed exact `Cycle::General` attempts (R21 Idea 4) via an exact
  counterexample: adding an edge into an embedded `Scheme` subgraph can allow an
  unblocked walk to cache a `Scope::Global` memo instead of `Scope::Under`,
  *decreasing* total demands below `MAX_DEMANDS`, so failure on a pruned
  subgraph does not soundly imply failure of the full exact walk.

### Verification, exceptions and next ideas

* All certification gates passed on `638e3a5f80`:
  * Workspace Clippy (`--all-targets -D warnings`) and `cargo test --locked
    --workspace` (**1,508 passed, 0 failed, 30 ignored**).
  * Lean 4 proofs: **16 / 16**.
  * Native x86 differential: **248,200 cases, 0 mismatches**.
  * Oracle fuzz (256 cases, seed `0xdee95eed`): **44 / 44 passed**, mutant
    controls **13 / 13 killed**.
  * Dispatch-slot differential (`slot_join`, now 4 mutants including malformed
    fat-pointer headers): **4 / 4 killed** at 4,096 cases (`0xdee95eed`) and
    16,384 cases (`0x1`, `0x5eed2121`).
  * `x86_benchmarks` + `emerald_receipt` (**3 / 3**) and ELF/PE `link` (**7 / 7**).
  * Whole-image determinism: **39 / 39** (`jobs 1 == 4 == 8 == 12` across 13
    builds over 10 images) and **7 / 7** reusable cold/warm and parallel
    comparisons.
* `../sat_solver` remains untouched at one docs-only commit ahead of
  `sat_solver.rev` (`ee0e68e` vs `d92dd79`, `docs/experiments/`).
* Next high-signal directions:
  1. **Receiver-filtered `.reloc` vtable root seeding** on stripped Win64 PEs:
     pair DIR64-relocated `.rdata` code words (to admit leaf virtual overrides
     without `.pdata` in `GeometryDash.exe`) with constructor/subobject shape
     clustering so `vptr=+0x0` does not merge unrelated class hierarchies.
  2. **Schema V17 cross-DLL `.rdata` vtables & guarded receipt claims:** export
     compact read-only dispatch-table summaries plus relocated library-window
     `WireOutWrite` addresses across `--link`, and support preconditioned
     proved-receipt claims (`r1 >= 4 => r0 < r1` for `agbcc` `__umodsi3`).
  3. **Rust v0 symbol demangling (`_R...`) in `ir-index/src/symbol.rs`:** extend
     the scoped lookup tier alongside MSVC, Itanium `_ZN...` and legacy Rust.

## Round 21: parallel index builds, vtable slots, receipt reuse — freeze `55576c0c18`

Rust freeze `55576c0c188ca61480d2c21a4332f05674c436d5`; the release CLI's SHA-256
is `a4dabaaca826585c0ab69cf2e948d1fe2b9ff8d234dddc5a12213a1f4eca3e89`. Workspace
Clippy (`--all-targets -D warnings`) passed. Unfiltered `cargo test --locked
--workspace`: **1,500 passed, 0 failed, 30 ignored**. Scaling, determinism and
reuse measurements are in [PROFILE §23](PROFILE.md#23-round-21-parallel-index-builds).
No guest C, asm or headers were read. No `unsafe` and no Lean proof escape
were added. The new image-specific names in `crates/*/src` sit in
`#[cfg(test)]` modules.

| Track | What changed | What it does not establish |
|---|---|---|
| 0 | `share_witnesses` pins affine edges between attached nodes, and affine endpoints on port-to-port paths. The O32 table-projection test asks for `RelatedCandidate`. The linked-library contract names structural imports; V14/V15 wordings stay readable. Lookups try literal, then scoped, then substring matches. The scoped tier does not decode unscoped Itanium templates; exact and substring matching still apply to them. | A caller can still close a cycle through copy nodes or field targets and widen there, as since R19. |
| 1 | `shape::required` takes its largest source map when it is not shared and merges the smaller ones into it. Emerald `sketch_record` is 2.31 s at the freeze; no before/after pair of this change alone was retained. | sqlite3's 416 widened retries (1.2) and warm planner persistence (1.3) are unchanged. sqlite3 at 1 job is 256 s, not < 120 s. No output-preserving way to skip a doomed exact affine attempt was found. |
| 2 | `--jobs N`, with these parts:<br>• a callee-first component scheduler that merges in serial order;<br>• type variants that live as long as their generic scheme;<br>• side-by-side alone-retries for members of a failed joint SCC;<br>• a parallel planner body scan;<br>• pipelined catalog discovery with cache artifacts encoded ahead;<br>• parallel gzip members;<br>• concurrent N64 root discovery.<br>39 of 39 indexes at 4/8/12 jobs equal the jobs 1 bytes. At 12 jobs, Emerald, sqlite3, fmod and both GeometryDash builds run 8.1–9.4× faster, and libcocos2d 6.9×. | Peak RSS generally grows with threads (not in every step), up to 5.1× the serial peak (sqlite3: 2,705 MiB). A build whose trampoline budget runs out on several threads is redone on one. |
| 3 | A slot `*(*(obj + vptr) + slot)` takes only read-only tables stored at that `vptr` displacement (at any displacement when it is unknown) whose code prefix reaches the slot, and slot words that decode to a known entry. Retained witnesses, capped per site, name a candidate's table, storing function and slot. V16 adds `evidence.slot`; `query` prints `slot=+0x60 vptr=+0x0`. A seeded differential kills three mutants: ignore the vptr offset, ignore the extent, accept writable tables. | Candidates are corroborated, never exhaustive. A pointer already adjusted to a base subobject reads at another displacement than the constructor's store, which that site then misses. Tables in a linked DLL's `.rdata` are invisible to the host. Rust `dyn` calls lose all of R19's candidates. GeometryDash.exe leaves 30,584 of 31,570 slot sites open, 29,101 of them at `vptr=+0x0` (see the ideas section). |
| 4 | An ELF `.so` link fixture: an ops table in a library, and a host calling its exports. The host takes the exports' structural parameter types, including an observed callback through the table; the library itself corroborates the slot target and proves the out-write. jobs 3 equals jobs 1, warm equals cold. The reuse fingerprint ignores receipt, declaration and link presence wordings. | The host gets no slot record or proved out-write of its own. Allocator-lifetime / plain-RAM-cell wiring (4.1) is not done: it needs a cell-aware memory model in `check` or fresh-object places in effects. The receipt improved no caller bound; see below. |

### Reverse-engineering transcripts (in the evidence archive)

* **Lookup.** R20 found nothing for `query --function "CCNode::setPosition"`
  in libcocos2d, and the substring form `setPosition@CCNode` also matched
  `offsetPosition`. The freeze resolves `CCNode::setPosition` to exactly the
  two `CCNode` overloads, `(const CCPoint&)` at `0x180004e60` and
  `(float, float)` at `0x180004e80`, and asks for a `name@PC`.
* **`CCNode::update` slots.** Before Track 3 (same tree, Track 2 only), the
  `+0x60` call had 73 candidates and the `+0x30` call 58. The freeze reports
  21 and 10. Each retained witness names a table that `CCNode`, `CCNodeRGBA`,
  `CCAtlasNode`, … store at displacement 0.
* **Whole images.** libcocos2d table-run edges went from 158,941 to 65,752 and
  ABI-candidate edges from 4,751 to 619. Table-run sites with candidates went
  from 1,460 to 1,926 of 1,934. GeometryDash.exe table-run edges went from
  18,647 to 5,410, and sites with candidates from 166 to 986 of 31,570.
  `cpp_hard` `SceneRegistry::eval_all` slot `+0x10`: R19 had 6 candidates,
  the freeze has 3.
* **Rust trait objects lose candidates.** In `rust_hard`, 63 of 65 table-run
  sites had candidates in R19 (760 in all); none do now. 64 sites report
  `no_table_stored_at_the_vptr_offset_reaches_the_slot`. One example is
  `core::fmt` calls at `slot=+0x18 vptr=+0x8`, which had 13 candidates each.
  The reason says that no table stored at that displacement yielded a
  candidate: none had a prefix reaching the slot, or its slot word decoded to
  no known entry. A likely cause, not checked table by table: a `dyn` call
  reads its vtable from the second word of a fat pointer, and the size and
  alignment words after rustc's drop glue are not code.
* **ELF link.** Alone, `host_make`, `host_height` and `host_area` have unknown
  inputs. Linked to `libshape.so`, they take `rdi: ptr -> S0`, with
  structural fields from the library's exports:
  * `host_make`: written `+0`, `+8` and `+12`;
  * `host_height`: read `+12`;
  * `host_area`: a code word read through `+0`, annotated as an observed
    linked call.

  In the library, `shape_area`'s slot `+0x0` corroborates `rect_area`, read
  from `rect_ops+0x0`. `shape_init` stores that table and has a proved
  out-write of it.
* **Receipt reuse (4.2).** A receipt build over the R19 `__umodsi3` receipt
  marks 2,460 rows `proved-receipt` and replays 9,680 of 15,903 components of
  a default reusable build, byte for byte against a cold receipt build.
  Against the default build, 44 known-caller argument items disappear
  across 44 rows, and 101 rows' indirect sites change. No caller bound
  improved. The receipt's spec reproduces the helper's non-remainder results
  for divisors 1–3, so `result < divisor` does not follow from it.
  `GetNatureFromPersonality` stays `[0, 0xff]`.

### Verification and exceptions

* Additional checks passed:
  * Lean: 16/16.
  * Native x86 differential: 248,200 cases, 0 mismatches.
  * Oracle fuzz at 256 cases (seed `0xdee95eed`): 44 passed, mutant controls 13/13.
  * Interprocedural oracles at 4,096 cases for seeds `0x1`, `0x5eed2121`,
    `0xc0ffee21` and `0x9e3779b97f4a7c15`: 33/33 each.
  * Slot-join differential: 4,096 cases (seed `0xdee95eed`) and 16,384 cases
    (two seeds), every mutant killed.
  * x86 benchmarks and the two Emerald tests (receipt and declared contract): 3/3.
  * ELF link tests: 7/7.
* Compared with the R19 baselines, R21's `custom-ir diff` reported zero changed
  rows for Emerald (15,913 rows) and SM64 (2,301) and a changed contract text.
  In R21, `diff` compared registers, effects, return and caller facts, touch
  geometry and indirect sites, not `shapes`, `input_types` or `output_types`. A
  post-freeze audit found 936, 71 and 65 Emerald rows changed in those three
  fields, and 137, 13 and 8 SM64 rows. `cpp_hard` changes 11 rows,
  all in indirect-site slot evidence and candidate sets. `rust_hard` changes
  29 rows: 28 with indirect-site changes and 2 with scope changes, one row
  having both.
* `tools/check_solver_pin.sh` fails on the sibling checkout. It sits one
  docs-only commit past the pin (`ee0e68e` vs `d92dd79`, one file under
  `docs/experiments/`). The script passes on a shared clone at the pin.
  `../sat_solver` was not modified.
* Reviews: eight code reviews, two reviews of these docs, and one bounded
  implementation subagent; the review records are in the evidence archive.
  Fixed findings are listed in the commits:
  * affine pins;
  * lookup tiers;
  * the streaming merge and worker spawn failures;
  * per-offset slot writers, width-keyed extents and charged prefix probes;
  * bounded fallback helpers;
  * the V16 version gate for records;
  * demand-driven planner failures;
  * bounded encode-ahead;
  * streaming gzip;
  * `slot_extent_not_checkable` for prefixes that cannot be checked;
  * slot witness wording.

  The final pass covered the last three commits, and `55576c0` fixed its
  findings:
  * a single large write could make a gzip batch exceed `jobs` members;
  * running discoveries could carry encoded artifacts past the 256 MiB cap;
  * the slot differential never generated negative offsets or trampolines;
  * the record version gate was tested only by calling `validate`, never
    through `Index::read`.
* Open findings:
  * The ordered merge buffers finished components' results ahead of its
    position. That buffer has no cap of its own.
  * A component may start while a helper is already inside an attempt, so
    for a moment more threads can run than `--jobs`.
  * When discovery's own proof closes a slot site, the row is `Exhaustive`
    and still shows its slot shape. The targets and the proof are
    discovery's, not the slot join's.

### Ideas worth exploring

1. GeometryDash.exe leaves 29,101 vptr-0 slot sites without candidates. The
   tables examined had prefixes running through leaf methods without
   `.pdata` that the catalog had not admitted. Which missing entries account
   for the whole shortfall is not established. A reverted experiment let
   prefixes pass any executable address. Sites with candidates went from 986
   to 4,062 of 31,570, with 245,474 edges (≈60 per site). Without receiver
   types, nothing separates a class's overrides from other hierarchies'
   words at the same slot. Admitting vtable words as catalog roots, or
   filtering by receiver type, would be the next things to try.
2. libcocos2d has 1,135 open residual indirect jumps. A random sample of 60
   (`re/residual-jumps-sample.txt`) breaks down as follows:
   * 47 are `ret` instructions the analysis left as indirect jumps;
   * 9 are `jmp [reg+disp]`;
   * 3 are `jmp rax`;
   * 1 is `jmp [rip+disp]`.

   Outside the sample, `CCSprite::init` ends in a virtual tail call,
   `jmp [rax+0x380]` (`re/ccsprite-init-disasm.txt`). Slot classification
   covers calls only.
3. Rust `dyn` vtables travel beside the data pointer, in a register or a
   fat-pointer pair. Two untested changes might restore R19's candidates
   under the new rule. One is admitting the table where the pair is built.
   The other is an extent that starts after the three header words: drop
   glue, size and alignment.
4. sqlite3's jobs 1 profile reports 134.9 s of affine projection over all
   regions, with 416 widened retries. A predictor would have to keep the
   bytes identical: try a cheaper exact attempt first only when its failure
   implies the full one fails.
5. Cross-DLL vtables need a representation for an external table target
   before a host can corroborate a slot against a library's `.rdata`.

## Round 20: review build `110c638e14` — not a certified workspace freeze

The directed field view, scoped remainder consumer and bounded structural
wire are integrated. The heap refinement is opt-in. The serial changes have
small-input measurements, **not** a demonstrated whole-image speedup.
See [PROFILE §22](PROFILE.md#22-round-20-bounded-serial-comparison).

| Review question | What the build does | What it does not establish |
|---|---|---|
| Which fields belong in a signature? | `Observed` reports own accesses and exact projections. The default `Required` follows directed uses; `RelatedCandidate` retains the undirected sketch on request. | A join of factory results does not guarantee every branch has the union of their fields. That is a fourth, must-analysis question. |
| When can a remainder eliminate a bounds-check edge? | V15 binds the normal-return result to the **pre-call** divisor; the consumer checks width, nonzero and applicable link-mode guard. Rows and diffs retain trust, evidence, transport and declaration dependency. | A linked declaration is still a declaration. A conditional result does not imply termination; a legacy unscoped pair is not sufficient. |
| What does a callback slot tell us? | `CCNode::update`'s `+0x30` slot shows an observed Win64 call at `0x180005626`: one prepared 64-bit lane and no observed result read. `+0x60` has a different witnessed use. | This is not a prototype or target-set closure. The independent Sprite and Layer probes report receiver offsets `+0x178` and `+0x169`; the factory-join control, not these unrelated functions alone, tests sibling isolation. |
| Does a DLL summary remain correlated? | Bounded V1 structural exports preserve caller-added store/load correlations. Separate instantiations get fresh nodes. Source image survives re-export. The 40-by-40 transit case retains a hub instead of 1,600 edges. | A witness digest identifies its image, not its authenticity. Withheld or oversized exports supply no structural proof. |
| Can we reload an object's discriminant after a call? | `analyze_with_plain_ram_cell` tracks one explicitly identified ordinary cell with a live storage premise. A proven branch can refine a *fresh* matching reload. Unknown/clobbering calls and possible overlaps kill the fact. Allocator contracts describe normal-return NULL, extent, retirement and address reuse. | The ordinary-RAM, lifetime and call-preservation premises are supplied by the client. No automatic whole-index heap/object-identity inference, subword forwarding, or `sizeof(T)` inference. |

The stats and symbol selectors are image-neutral. Linked effects distinguish
withheld parameter access witnesses from a genuinely empty set. Baseline
game-specific names/addresses were removed from a generic index fixture;
this is not a claim that architecture constants, application-specific
frontends or all historical test literals disappeared. No guest C, asm or
headers were used. No new `unsafe` or Lean proof escape was introduced.

### Verification and exceptions

* Scoped `--all-targets` Clippy with `-D warnings` passed for `ir-analysis`,
  `ir-index`, `ir-cli`, `ir-report` and `ir-fuzz`. After the final rendering
  change: 26 layout, 14 CLI, 6 ELF/PE link, 60 whole-index and 9 dossier
  tests passed; the release CLI printed the callback evidence above.
* The interprocedural oracle module passed all 33 tests with `IR_FUZZ_CASES=256`
  (including its generated execution test). The targeted ignored Lean closure
  proof passed. Negative controls cover zero/wrong divisor, wrong link mode,
  field/cell clobbers, NULL/reuse and corrupt structural nodes, ports and
  foreign identity. The real modern Emerald modulo helper, nature function
  and checksum probes ran; they do **not** independently demonstrate a new
  symbolic bound. The tested consumer-visible edge removal is synthetic.
* Early integration caught numeric map keys failing nested JSON decoding
  and an ELF import thunk dropping a scoped claim. The final linked tests
  exercise these paths. No memory-preservation certificate travels simply
  because a return claim crosses a thunk.
* The workspace-wide freeze suite, full ignored/external gate matrix,
  four 4,096-case fuzz seeds, full-image commercial ladder and release
  `smoke.sh` were **not** run. The two fmod budget probes still fail. Do not
  infer full freeze, lower production RSS, or a parallel scaling result.

### Ideas worth exploring

1. Make exact-cell admission consume a checkable call effect and a live
   allocation generation keyed independently of the numerical address.
   The decisive negative control is free/reallocate at the same address.
2. Persist the specialization planner's *inputs* and rejection decisions.
   Test reuse after changing one edge or external binding, not only against
   an unchanged image. For costly omissions, cache a solved fallback per SCC
   only if its peak live graph size also improves.
3. Before adding workers, replay variant eviction and trampoline credits
   in canonical order under a perturbed task schedule. Compare bytes as well
   as wall time; do not make a throughput claim from available SCC count.
4. Treat reusable records as a separate trust boundary. Fuzz nested payloads
   independently of the published export table. A content digest of build
   inputs is not an integrity proof for arbitrary cached outputs.

## Round 19: Windows x64 and PE32+, linked indexes, runtime packs, incremental builds

Rust freeze `6084c72c0774b4b76b8215b8fcef2c91f9eca405`. Full workspace Clippy passed. Unfiltered `cargo test
--locked --workspace`: **1,471 passed, 0 failed, 29 ignored**. Lean (16) and Z3
gates (including the rewrite rules and the translation cases), native x86
(239,344 compared cases of 248,200, 33,714 of them with subnormal inputs, zero
mismatches), MIPS QEMU (706), the two external `emerald-save` tests, the real
receipt, `rewrite_corpus` and the x86-64 benchmark gate passed separately. The
three ignored gates that round 17's first sweep failed (Lean, native x86, x86
benchmarks) ran first and passed. No new unsafe site or Lean proof escape, and
no line added under `crates/*/src` names a symbol or address of a measured
image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls; the interprocedural fuzzer, which now also holds the
linked-library and reuse controls, ran 4,096 cases at each of four more seeds.
The release CLI smoke gate passed **86/86**. Twenty-two indexes (the six
GBA/N64 snapshots, twelve x86-64 executables, three PE32+ indexes, two of them
linked, and a reusable Emerald index) were each built twice and were
byte-identical both times, and five builds with `--reuse-index` were
byte-identical to cold builds of the same inputs. Two cases of the sweep
stopped on errors in the gate script and ran again, corrected, at the same
commit. [PROFILE.md §21](PROFILE.md#21-round-19-frozen-whole-image-measurements)
has the gate commands, wall/RSS, the same-host A/B timing against round 18,
the PE ladder and reuse timings, query latencies and the checksum-verified
evidence archive.

The round adds the Win64 calling convention and the four baseline SSE2
packed conversions; a fail-closed PE32+ loader; export summaries that a host
index links against, with each library's addresses in a window of their own;
opt-in runtime contract packs; and incremental index builds that replay
per-component records and stay byte-identical to cold builds. It also
polishes round 18: repeated pointer links absorb only around loops, the
selector breakdown keeps ABI argument registers, and rows name up to four
sites of their own unknown causes. The index schema is V14. An independent
read-only review of tracks A to C found 11 defects and its follow-ups of the
fixes and of track D 15 more; 23 are fixed, 3 are documented (see *Review*).

### Track 0: round 18 polish

**Loop-only repeated links (0A).** A pointer chain absorbs a repeated link
(`(+0x4)+`) only where a loop widens it; two consecutive identical loads on a
straight path stay two links while the chain has room. Emerald's
`Overworld_GetMapHeaderByGroupAndId` keeps its exact two-load path and has no
unknown effect; the modern build's `FindMapsWithMon` loses the unknown read
round 18 gave it. `AllocInternal`, SM64 `0x80327d10` and `rust_medium`'s
`sum_chain` and `read_deep_entity_metric` still converge, and no GBA, N64 or
x86 row has the `load_depth_limit` cause. Rows listing a regular-path access
fall from 1,679 to 1,206 on Emerald (14,688 to 13,167 accesses): the paths
they no longer list were straight-line repeats, now exact links. No row of the
six GBA/N64 snapshots gained an unknown or may-trap flag.

**Selector breakdown (0B).** `--selector-breakdown` reads the image's ABI from
the header (AAPCS, O32, SysV, Win64) and keeps only argument registers, so a
callee-saved register holding a pointer is never a selector. Groups rank
without address-sized constants first, then not truncated to a byte or
halfword, then by the smallest share of nonconstant call sites.

**Cause sites and per-access guarded marks (0C, V14).** Each row records the
first four (site, cause) pairs per direction of its own unknown effects, by
block then position: an unplaced access, an unknown or receipt-less call, an
unresolved transfer, or a call whose callee's effects did not rebase, fit or
match the link mode (at the call). `--explain-unknown` and `--function` list
them with the instruction's address. Emerald records 29,293 sites (all with
an address), the modern build 32,148, SM64 8,999. `mode_fixed_return` has no
site: it is a property of the function. A guarded row's local access carries
the private-stack caveat only if its address may rest on an out-write reload
(a may-dependence pass over SSA values, block parameters, spill reloads and
registers passed on): on Emerald 86 of the 16,012 local accesses of the
1,649 guarded rows, in 21 rows. V13 and older snapshots keep labelling the
whole row.

### Track A: Windows x64

**Win64 and SSE2 conversions (A1).** The `x86/win64` preset passes arguments
in RCX, RDX, R8 and R9, returns RAX, reserves the 32-byte home area
(`call_stack_home`), and preserves RBX, RBP, RSI, RDI, R12 to R15, XMM6 to
XMM15 and the GS base (not the FS base). `cvtdq2ps`, `cvtps2pd`, `cvtdq2pd`
and `cvtpd2ps` follow round 18's scalar MXCSR rules per lane; the native
differential added 2,520 cases for them, all matching. Frame analysis now
lets a terminal fault guard write registers before its trap exit without
exposing the frame. The tests
cover push/pop, home-area and `movaps`/`movups` XMM spills, saves through a
copy of the entry RSP, a home-area clobber with a `call_stack_home = 0` mutant
control, XMM6 kept and XMM0 to XMM5 not across a call, and XMM6/XMM7
restored from each other's slot (preserving neither).

**PE32+ loader (A2).** `custom-ir pe PATH` (`inspect --pe`, `check --pe`)
loads an x86-64 PE32+ EXE or DLL fail-closed: sections at the preferred
image base or `--base` with DIR64 base relocations (any other kind refuses
the image), headers and non-writable sections immutable after fixups;
`.pdata` function starts with chained unwind fragments kept with their
primary; the entry, executable exports, TLS callbacks and unwind handlers as
roots; forwarded exports tagged, never decoded; and every eager import slot
bound to an address of its own named `dll!symbol` or `dll!#ordinal`, so
`call [rip+slot]` and `jmp [rip+slot]` thunks are direct external calls.
Delay-load slots, control-flow-guard pointers, the security cookie and the
TLS index stay mutable. `--assume-default-mxcsr` and
`--index-private-stack-values` behave as for ELF. A PE fixture builder backs
the loader's unit tests and CLI tests of import calls, thunks and a
byte-identical rebuild. The Geometry Dash ladder, each image alone (default
flags, `--index-exports` on the DLLs; these builds ran concurrently):

| Image | Rows | Failed | Unknown call | Unknown read | Unknown write | Wall s | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| `zlib1.dll` | 185 | 0 | 108 | 125 | 120 | 10.8 | 200 |
| `libcocos2d.dll` | 5,358 | 0 | 3,456 | 3,980 | 3,830 | 70.7 | 1,233 |
| `sqlite3.dll` | 1,611 | 34 | 1,338 | 1,462 | 1,419 | 328.4 | 633 |
| `libExtensions.dll` | 846 | 0 | 632 | 674 | 666 | 2.0 | 56 |
| `fmod.dll` | 3,857 | 43 | 2,902 | 3,306 | 3,196 | 960.8 | 1,998 |
| `GeometryDash.exe` | 15,713 | 8 | 15,443 | 15,485 | 15,490 | 347.4 | 952 |

Failed rows exceed analysis budgets, mostly type inference's inherited-layout
budget (30 of sqlite3's 34, 39 of fmod's 43). Most rows stay unknown because almost
every function calls an import (CRT, Win32, C++ runtime) that nothing
describes; tracks B and C address that.

### Track B: linking indexes

A library index built with `--index-exports` holds an export table: per
exported function its effects, interface and return values as another image
takes them (type constraints and witness sites stay behind), and the image
range they rest on, which covers the addresses its imports are bound to. A
host built with `--link NAME=INDEX` (or `linked_libraries` in its project)
analyzes its calls to bound exports as those summaries: a PE import binds in
the DLL it names, an ELF import by name in exactly one linked library. A
library's own addresses move to a window of their own,
`0x7e00_0000_0000 + k·2^36`, one per library however many paths reach it, so
its globals never alias the host's or another library's; a region, cell or
chain root that does not lie wholly in a moved range or wholly outside all of
them, or would leave its address width where it moves, becomes an unknown
access. Linking refuses a library indexed for another ISA or ABI or under
other frame, MXCSR or private-stack contracts, one that is or links the host,
a name two libraries define, and nested windows this tool does not assign.
Rows resting on a linked summary are `linked-library`; they lend no
known-caller evidence, and indirect-site evidence found through them carries
the same condition. The header names each library with its SHA-1, the imports
bound and its window, and `diff` compares them.

Synthetic ELF (`fill.c`, `host.c`, checked in with `regenerate.sh`) and PE
pairs test binding end to end; the interprocedural fuzzer's controls catch a
dropped linked write, a window collision, a callback into the host and a
contract mismatch. The Geometry Dash ladder linked (default flags):

| Host | Linked | Imports bound | Linked rows | Unknown call | Unknown read | Unknown write | Unresolved indirect | Wall s | Peak MiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `libcocos2d.dll` | zlib1 | 11 | 80 | 3,456 → 3,456 | 3,980 → 3,980 | 3,830 → 3,830 | 2,568 → 2,572 | 71.8 | 1,238 |
| `libExtensions.dll` | libcocos2d (linked), sqlite3 | 415 + 8 of 548 | 377 | 632 → 583 | 674 → 650 | 666 → 636 | 222 → 363 | 2.2 | 157 |
| `GeometryDash.exe` | libcocos2d, libExtensions, fmod | 854 + 16 + 63 = 933 of 1,147 | 6,790 | 15,443 → 14,963 | 15,485 → 15,466 | 15,490 → 15,138 | 6,161 → 7,006 | 343.3 | 1,095 |

zlib1 is linked into libcocos2d, so it reaches `GeometryDash.exe` through two
libraries and takes one window there. Unresolved indirect rows grow because
a linked summary states the library's own unresolved indirect calls, which an
opaque import call never separated from its unknown call. Unknown reads barely
move: the bound exports mostly read through pointers their callers pass, and
the remaining unbound imports (CRT, Win32) still dominate.

### Track C: runtime contract packs

`contracts/runtime/sysv.jsonl` (28 contracts) and `win64.jsonl` (23) declare
memory and string primitives, allocators and non-returning throw, abort and
terminate helpers; `make_project.py` binds a pack to an index's import labels
and writes a declared-contract project. No name is in a library crate. A
returning declared body now pops the ABI's return stack adjustment (x86-64:
8), and a replacement body is admitted only if its recovered exit SP equals
it; live inspection still refuses declared bodies where the return pops. The
packs on the x86-64 benchmarks:

| Executable | Unknown call | Unknown read | Unknown write | Unresolved indirect | Rows |
|---|---:|---:|---:|---:|---:|
| `cpp_hard` | 86 → 48 | 91 → 77 | 95 → 82 | 18 → 10 | 102 → 113 |
| `cpp_hard` stripped | 84 → 46 | 89 → 75 | 93 → 80 | 12 → 9 | 98 → 109 |
| `rust_hard` | 474 → 424 | 545 → 521 | 523 → 503 | 433 → 432 | 621 → 635 |
| `rust_hard` stripped | 473 → 423 | 544 → 520 | 522 → 502 | 430 → 430 | 618 → 632 |

The added rows are the declared imports themselves. `declared_memory` (5 and
3 rows) marks the unknown memory a pack declares, and `callee_rebase` grows
(14 to 28 reads on `cpp_hard`) where a caller now meets a declared region it
cannot place instead of an unknown call. On PE, under
`--assume-default-mxcsr`:

| Image | Unknown call | Unknown read | Unknown write | Rows |
|---|---:|---:|---:|---:|
| `zlib1.dll` | 108 → 97 | 125 → 122 | 120 → 117 | 185 → 191 |
| `libExtensions.dll` | 632 → 550 | 674 → 615 | 666 → 607 | 846 → 856 |

During development, `GeometryDash.exe` with the Win64 pack went from 15,443
to 11,055 rows with an unknown call.

### Track D: incremental index builds

`--index-reusable` adds one record per strongly connected component: its
members' rows before callers' evidence joins them, located call edges,
code-pointer facts, the caller evidence and arguments it passes on, variant
and trampoline-budget counts, and exported summaries. Each record is keyed by
a SHA-1 of what its analysis reads: members' canonical bodies and provenance,
catalog rows, edges, export, declared and proved status, the specialization
requests each member sees, which of each callee's admitted variants stay
resident while it is analyzed, linked export summaries, the digests of
callee components, and a global digest of the options, ABI data, read-only
image, entry set, trampolines and dead transfers. A fingerprint of the
executable file (path, length, modification time, device and inode) and the
header's global contracts, ISA, ABI and view scopes the table.

`--reuse-index OLD` replays the records whose digest matches and analyzes
the rest with every component they call: types and effect summaries are not
recorded, so a callee of a changed component is analyzed again too. Where
replay could change the result, the build is the cold build instead
(`reuse_fallback`): records of a build that evicted type variants replay only
into the same build (the same schedule of component digests, every record,
nothing analyzed), records of a build that ran out of trampoline evaluations
never, and a build that may exceed the variant or trampoline budget a cold
build would have spent reruns cold. The reader refuses malformed digests,
duplicate or unordered components and code-pointer locations without cells.
Tests compare reuse with cold builds under an unchanged image, a library
swap, a body edit and a declared-contract edit, with a stale-digest control;
the fuzzer's reuse control replayed 16,027 to 16,079 components per seed
across body and contract edits.

| Case | Reused / analyzed components | Fallback | Cold s | Warm s |
|---|---:|---|---:|---:|
| Emerald, unchanged | 15,903 / 0 | no | 118.6 | 16.8 |
| SM64, unchanged | 2,300 / 0 | no | 39.3 | 5.3 |
| Emerald declared, one contract edited | 0 / 15,903 | yes: the earlier build evicted type variants | 122.0 | 113.1 |
| GeometryDash, libcocos2d linked → alone | 7,408 / 8,284 | no | 391.4 | 374.0 |
| GeometryDash, libExtensions linked → alone | 10,379 / 5,313 | no | 391.7 | 303.0 |

All five warm indexes are byte-identical to their cold builds (`reuse.log`;
timings from concurrent builds, see §21). Emerald evicts type variants in
every build, so any edit there reruns cold; SM64 and the PE images do not
evict. Swapping libcocos2d reaches most of the host's call graph, and the
callees of every changed component are analyzed again, so it saves little;
swapping libExtensions reanalyzes a third of the components and saves 23%.

### Measurements

Row counts of round 18's frozen snapshots against this round's
(`metrics-gba-n64-all.tsv` in the archive):

| Index | Unknown read | Unknown write | May trap | Guarded | Range-specialized | Regular-path rows | Cause sites |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 1,558 → 1,558 | 1,512 → 1,512 | 2,205 | 0 | 466 | 307 → 305 | 8,999 |
| SM64 declared | 1,544 → 1,544 | 1,505 → 1,505 | 2,193 | 0 | 466 | 307 → 305 | |
| Emerald default | 7,660 → 7,660 | 7,460 → 7,449 | 3,602 | 1,649 | 2,727 | 1,679 → 1,206 | 29,293 |
| Emerald declared | 6,246 → 6,246 | 6,566 → 6,536 | 0 | 1,648 | 2,736 | 1,659 → 1,160 | |
| Emerald proved receipt | 7,660 → 7,660 | 7,460 → 7,449 | 3,602 | 1,649 | 2,727 | 1,680 → 1,206 | |
| Emerald, modern GCC | 7,922 → 7,921 | 8,055 → 8,053 | 3,617 | 517 | 2,789 | 1,853 → 1,314 | 32,148 |

The unknown writes that go had `callee_rebase` (Emerald 3,663 to 3,653 write
rows, declared 2,606 to 2,572) and `region_limit` causes. Out-write rows and fields,
return origins and range keys are unchanged.

The x86-64 executables against round 18 (each stripped build changes the same
way):

| Executable | Unknown read | Unknown write | Unresolved indirect | Regular-path rows |
|---|---:|---:|---:|---:|
| `rust_easy` | 5 → 5 | 4 → 4 | 2 → 2 | 0 → 0 |
| `rust_medium` | 10 → 10 | 9 → 9 | 8 → 8 | 13 → 4 |
| `rust_hard` | 551 → 545 | 529 → 523 | 441 → 433 | 22 → 26 |
| `cpp_easy` | 5 → 5 | 4 → 4 | 1 → 0 | 0 → 0 |
| `cpp_medium` | 16 → 16 | 16 → 16 | 2 → 2 | 3 → 3 |
| `cpp_hard` | 91 → 91 | 95 → 95 | 18 → 18 | 0 → 0 |

`rust_hard`'s changes are A1's: the four conversions and the trap-tail frame
rule leave 26 fewer `unresolved_transfer` rows (275 to 249).

### Review

An independent read-only review of tracks A to C found 11 defects; three
follow-up reviews of the fixes and of track D found 15 more. 23 are fixed;
three stand as documented decisions.

Linking (first review):
1. **A library could export the address of one of its import slots** as a
   constant (P1). The export range now covers the import tokens, so such a
   value moves with the library and is dropped.
2. **ELF names defined at two versions** bound to either (P1). Such a name
   stays in the export table without an entry: it binds nothing and still
   blocks binding the name in another library (the second form came from a
   follow-up).
3. **A region based inside a library but reaching past it moved wholesale**
   (P1). Regions, cells and chain roots must lie wholly in their range or
   wholly outside every range; follow-ups added the address-width checks
   where a region is and where it moves, and kept a repeated first link's
   fixed first cell.
4. **Strict-flat and ABI-private-local frame contracts could link** (P2):
   the frame contract line must match.
5. **Known-caller evidence resting on linked summaries was unmarked** (P2):
   it is withheld, and indirect-site evidence carries the condition.
6. **Nested windows were not validated** (P2): a nested window must be one
   this tool assigns, with checked bounds; a host whose import tokens reach
   the windows is refused (follow-up).
7. **The declared x86 return omits its return-slot read** (P2). Documented,
   not changed: the slot holds only what the call pushed, and modelling the
   read leaves every caller's reads unknown (13 `cpp_hard` callers in a
   trial) as an access no rebase places.

Reuse (first review and follow-ups):
8. **The specialization plan was not in the digest** (P1): callers compete
   for a callee's variants. Every request a callee sees is hashed (effect
   variants use more than the type keys, a follow-up), and so is which of a
   callee's variants stay resident while a caller is analyzed (another
   caller's plan decides when one is released).
9. **The shared trampoline evaluation budget** was spent in another order on
   replay (P2): records count their lookups; a build whose records ran out
   never replays, and a replaying build that could exceed the budget reruns
   cold.
10. **The ABI was not in the key** (P2): the fingerprint names ISA, ABI and
    view, the global digest the ABI's data. Its callbacks (code-pointer
    decoding, literal pools) are not hashable; the API documents that the
    fingerprint must name the ABI, which the CLI's does.
11. **Component records were not validated** (P2): duplicate digests,
    unordered members, cell-less code-pointer locations and node-count
    overflow are refused or saturate.
12. **Eviction carried over from another schedule** (P2, follow-ups): an
    evicting build's records replay only into the same schedule of
    component digests, failed components included.
13. **Fixed-link-mode flags** missed a dropped region (P2), and the schedule
    digest was not checked on write (P2). Both fixed.
14. **`diff` compares the new site condition across V14 snapshots** written
    before it existed (P2). Not changed: V14 is introduced in this round and
    no released V14 snapshot lacks it.

Found by the main agent: `fe54de4` shipped a Clippy wildcard (fixed in
`aa8905f`) and `aa8905f` a unit test asserting old wording (fixed in
`d1b60de`); a library reached through two linked libraries took two windows
(`738b8b2`); the first Emerald replay fell back to a cold build because the
variant guard counted every replayed node against one budget even where
nothing is analyzed; and the WIN64 tests lacked an XMM-spill mutant control
(`82fd919`).

### Deviations from the plan

- **Module identity is an address window**, not a `ModuleId` field in every
  address: windows keep single-image snapshots unchanged and need no schema
  change to `Address`.
- **Type constraints do not cross images**: an imported scheme has the
  export's interface and return values; its constraints are withheld.
- **Exports resting on declared or proved bodies are not linkable**, and
  **known-caller evidence from linked rows is withheld** rather than marked.
- **Reuse replays rows, not schemes or effect summaries**, so it analyzes
  the callees of every changed component again: a library swap reanalyzes
  more than the components that depend on the export. Records more than
  double the index (Emerald: 10.5 MB with records against 4.2 MB).
- **Reuse keys on the executable file**, not its contents (hashing the debug
  binary took 3.6 s per build).
- **WIN64 mutant controls are unit tests** in `ir-analysis/tests/win64.rs`,
  not fuzzer controls.

### Limits

- Linking binds ELF imports by name only; versioned names bind nothing.
- Index builds are single-threaded: `fmod.dll` with exports takes 961 s
  (615 s of it type inference) and 2.0 GB.
- A partial reuse build is no faster than a cold one where the change sits
  under most of the image (the libcocos2d swap); see §21.
- Reuse records are trusted like the index that holds them: the reader
  checks their structure, not that a record matches its digest.
- Runtime packs state documented behaviour for valid arguments; nothing
  checks them against the library's bytes.

## Round 18: SSE status, regular pointer paths, out-writes, range keys

Rust freeze `56267ef578f1d0d027c67534634d08b17dc08633`. Full workspace
Clippy passed. Unfiltered `cargo test --locked --workspace`: **1,438 passed,
0 failed, 29 ignored**. Lean and Z3 gates (including the rewrite rules and
the translation cases), native x86 (234,304 compared cases of 245,680, zero
mismatches), MIPS QEMU (706), the two external `emerald-save` tests, the real
receipt, `rewrite_corpus` and the x86-64 benchmark gate passed separately.
The three ignored gates that failed round 17's first sweep (Lean, native x86,
x86 benchmarks) ran first, before the sweep, and passed. No new unsafe site
or Lean proof escape, and no line added under `crates/*/src` names a symbol
or address of a measured image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls; the interprocedural fuzzer also ran 4,096 cases at each of
four more seeds. The release CLI smoke gate passed **77/77**. Eighteen
indexes (SM64 default and declared; Emerald default, declared and with the
proved receipt; the modern-GCC Emerald build; twelve x86-64 executables) were
each built twice and were byte-identical both times. Two cases of the sweep
stopped on errors in the gate script and ran again, corrected, at the same
commit.
[PROFILE.md §20](PROFILE.md#20-round-18-frozen-whole-image-measurements) has
the gate commands, wall/RSS, the same-host A/B timing against round 17, query
latencies and the checksum-verified evidence archive.

The round models the SSE denormal flag exactly and adds an opt-in view that
assumes the default MXCSR controls; keeps the x86-64 thread pointer across
calls; turns a proved receipt's clobbered registers into a may-write without
a read; ends list walks at one repeated path segment; keeps bounded sums of
bounded addresses; publishes out-write postconditions through entry
registers; summarizes callees for proved call-site ranges; and adds an
unknown-effect drilldown and a constant-selector breakdown to queries. The
index schema is V13. An independent read-only review found 6 defects, its
two follow-ups 3 more; all are fixed (see *Review*).

### x86-64: SSE status and the thread pointer

Scalar SSE arithmetic now sets the sticky denormal flag (MXCSR.DE) when a
source operand is denormal and no NaN operand, invalid operation or divide by
zero outranks it; conversions from integers and truncating conversions to
integers never set it. The guard that refused subnormal inputs as
unimplemented is gone: the native differential compared 234,304 of 245,680 cases, 33,324 of them
with subnormal inputs, with zero mismatches and no case skipped for a
subnormal input.

Each such instruction still requires the default controls (all exceptions
masked, DAZ and FTZ off, reserved bits clear) and otherwise reaches an
unmodeled trap, since a caller may run it under any MXCSR. `custom-ir elf`,
`inspect --elf` and `check --elf` take `--assume-default-mxcsr`, which assumes
those controls at every such instruction instead: rounding mode and sticky
flags stay dynamic. The index header's executable contract, live report
titles and `check` JSON record the assumption, and a snapshot built under the
other contract is refused. With it, `cpp_hard` loses all 13 rows with an
unmodeled instruction of their own (14 counting callees), 12 of its 17
may-trap rows and all 58 unsupported-instruction diagnostics; `rust_hard`
goes from 7, 18, 331 and 8 to 3, 14, 329 and 4. Unknown read and write counts
do not change: the SSE code was never what left those rows open. Without the
flag those counts are round 17's.

A call preserves the FS base (the psABI's thread pointer). The GS base is not
callee-saved: the psABI does not reserve it and Linux lets user code change
it, so a call may return with another value.

### Receipt clobbers

A proved receipt's registers that are neither preserved nor results were
written with a read of the value they might keep, which made the receipt row
read every clobbered register. They are now written on one arm of a
havoc-selected branch and left alone on the other: still a may-write and
never a definite overwrite, without the read. `__umodsi3`'s row reads
`[r0, r1]` (round 17: `r0`-`r3`, `r12` and the flags). Between Emerald default
and Emerald with the receipt, rows whose register interface changes drop from
2,102 to 65, and rows losing known-caller arguments from 961 to 44.

### Regular pointer paths

A path segment may now be *repeated*: one or more loads through the same cell
displacement, written `(+0x4)+`. Reading a pointer through the segment a chain
already ends in marks it repeated instead of growing the chain, so a
`p = p->next` walk converges to `{root, root -> (+off)+}` within the origin
limit, and a one-load path is contained in its repeated path. A caller
rebases a leading repeated segment only where one segment describes every
iteration (a bare caller root, or a congruent unbounded progression);
otherwise the access stays unplaced. Rows list these accesses of their
summary as `regular_accesses`; `--function`, `--transitive-effects`,
`--global-struct` (as paths, not fixed fields), briefs, dossiers, JSON and
`diff` show them. The oracle checks a repeated segment with a trace automaton
in which the segment starts at its predecessor or repeats itself and is never
skipped. The load limit stays three segments: a limit of four bought no
named row and cost memory.

The repeated segment is absorbed eagerly. A walk two tables deep through the
same displacement collapses to one repeated segment and loses its depth:
Emerald's `Overworld_GetMapHeaderByGroupAndId` returns
`0x8982500 -> (+0x0 step 4)+` where round 17 had a two-load path, and the
modern build's `FindMapsWithMon`, which a caller now cannot rebase, gains an
unknown read. Absorbing only at the load limit instead was worse on Emerald
(31 more unknown-read and 47 more unknown-write rows) and was not kept.

### Bounded address sums

The sum of two bounded address progressions keeps the greatest common
divisor of their steps and the exact span when that fits the bounded-span
limit without crossing the word (unsigned for a global, signed for a
displacement). Adding a bounded number to any bounded location steps by the
divisor of its step and the number's known alignment, using the narrower
signed interval when the unsigned one straddles zero. A product with a
constant scales the index's numeric range when its origin is unbounded, and
an overfull origin set tries a bounded hull over one base before widening.
Emerald's rows with a local `non_affine_address` cause drop from 4,875 to
4,832 (read) and from 2,235 to 2,163 (write); some of those accesses now meet
a region limit instead.

### Out-writes

A function whose returning writes are closed publishes up to eight fields
`[entry reg + offset]` that every modeled return leaves written, with the
stored value's bounds and/or the places the stored address may point at. A
later store that may overlap the field kills it: another base, an unplaced
address, an unsafe or unknown callee, or a store whose span a bus could round
onto the field. A field is claimed only where its address is a multiple of
its (power-of-two) size in plain RAM with one address per byte, keeping what
is written: a bus may round an unaligned store down, a mirror gives a byte a
second address, and a save chip need not keep every byte of a word. Every view
states this premise. A function that forwards its own entry register to a
callee re-exports the callee's fields.

Under `--index-private-stack-values` only, a caller that lends an ABI-private
frame slot to the first borrowing call, whose callee writes stay in the
caller's frame, reads the proved payload back from that slot. Rows using such
a reload are `guarded-effects`, export no return origins and publish no
known-caller argument places, and their local witnesses carry the
private-stack caveat. Emerald publishes 1,098 fields in 585 rows, the modern
build 1,228 in 644, SM64 76 in 28; Emerald's guarded rows grow from 1,491 to
1,649 with the reloads.

### Range-specialized callee keys

A callee may now be summarized for an unsigned interval of one entry
register, not only for a constant: at most four tight range keys per callee
within the existing key and node budgets, each built only where it prunes a
branch, selects a narrower callee summary or tightens an address or returned
register. A call site uses the narrowest variant whose interval contains what
its own analysis proves for that register, otherwise the generic summary; the
callee's own row stays the summary for any caller, and a variant that leaves
more open than the generic summary does is not used. Rows resting on a range
variant are marked `range-specialized-effects`: call-site evidence, never a
bound for all callers. Emerald marks 2,727 rows, the modern build 2,789, SM64
466. In both Emerald builds 442 rows lose their may-trap flag, all of them
through a range variant; no unknown count changed with this track alone.

### Queries

`query INDEX --explain-unknown NAME` (text or JSON) lists a row's recorded
local causes per direction, its recorded direct callees that carry an unknown
flag or a cut export (with their causes and call sites), direct call targets
with no row in the snapshot, and one shortest recorded call path to each
reachable row with a cause. It says that cause-site PCs are not stored.
`--global-struct` and `--who-touches` take `--selector-breakdown`: the scalar
constants known direct callers pass to the functions touching each field,
labeled as observed evidence, unpaired with individual accesses and not
exhaustive.

### Schema V13

V13 adds `out_writes`, the `repeated` flag on return places and place cells,
`regular_accesses`, and the `range-specialized-effects` flag. V12 and older
snapshots still read, and cannot carry the new fields. A V13 guarded row
needs the current private-stack contract text, which names out-write reloads;
rewriting an older snapshot migrates the old wording. `diff` compares V12 with
V13 and reports the new fields.

### Measurements

Row counts of round 17's frozen snapshots against this round's (`metrics-*.tsv`
in the archive):

| Index | Unknown read | Unknown write | May trap | Guarded | Range-specialized | Out-write rows / fields | Regular-path rows |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 1,564 → 1,558 | 1,518 → 1,512 | 2,205 → 2,205 | 0 | 466 | 28 / 76 | 307 |
| SM64 declared | 1,550 → 1,544 | 1,511 → 1,505 | 2,193 → 2,193 | 0 | 466 | 28 / 76 | 307 |
| Emerald default | 7,741 → 7,660 | 7,574 → 7,460 | 4,044 → 3,602 | 1,491 → 1,649 | 2,727 | 585 / 1,098 | 1,679 |
| Emerald declared | 6,387 → 6,246 | 6,716 → 6,566 | 0 → 0 | 1,490 → 1,648 | 2,736 | 632 / 1,165 | 1,659 |
| Emerald proved receipt | 7,741 → 7,660 | 7,574 → 7,460 | 4,044 → 3,602 | 1,491 → 1,649 | 2,727 | 583 / 1,094 | 1,680 |
| Emerald, modern GCC | 7,989 → 7,922 | 8,117 → 8,055 | 4,059 → 3,617 | 336 → 517 | 2,789 | 644 / 1,228 | 1,853 |

No row of these six snapshots gained an unknown flag or a may-trap flag
except one: the modern build's `FindMapsWithMon` gained an unknown read (see
*Regular pointer paths*). Emerald's local causes moved as the tracks
intended: `load_depth_limit` (6 read, 3 write rows) is gone, as on every
GBA/N64 index; `non_affine_address` fell from 4,875 to 4,832 read and 2,235 to
2,163 write rows; `callee_rebase` fell from 3,538 to 3,517 and 3,675 to
3,663; `region_limit` rose from 740 to 755 and 508 to 563, where accesses that
are now placed meet the region limit instead. Return origins grew from 1,764
to 1,769, in 1,695 rows. In the modern build 11 read and 5 write rows now
reach the origin-set limit, which no row did before.

The x86-64 executables. Each stripped build changes by the same amounts and
carries the same out-write, range and regular-path rows; `rust_hard` stripped
keeps its 3 failed rows.

| Executable | Rows | Unknown read | Unknown write | Out-write rows / fields | Range-specialized | Regular-path rows |
|---|---:|---:|---:|---:|---:|---:|
| `rust_easy` | 17 | 5 → 5 | 4 → 4 | 1 / 1 | 2 | 0 |
| `rust_medium` | 46 | 12 → 10 | 9 → 9 | 2 / 4 | 0 | 13 |
| `rust_hard` | 621 | 553 → 551 | 529 → 529 | 14 / 17 | 10 | 22 |
| `cpp_easy` | 27 | 5 → 5 | 4 → 4 | 5 / 5 | 0 | 0 |
| `cpp_medium` | 50 | 18 → 16 | 16 → 16 | 2 / 10 | 0 | 3 |
| `cpp_hard` | 102 | 91 → 91 | 95 → 95 | 1 / 3 | 0 | 0 |

Under `--assume-default-mxcsr`, against the same executables without it:

| Executable | Unmodeled here | Unmodeled with callees | May trap | Unsupported diagnostics |
|---|---:|---:|---:|---:|
| `cpp_hard` (and stripped) | 13 → 0 | 14 → 0 | 17 → 5 | 58 → 0 |
| `rust_hard` | 7 → 3 | 18 → 14 | 331 → 329 | 8 → 4 |
| `rust_hard` stripped | 5 → 1 | 11 → 7 | 328 → 326 | 26 → 22 |

### Review

An independent read-only review of the round's diff found six defects; two
follow-up reviews of the fixes found three more. All are fixed.

1. **An out-write survived a store a bus rounds onto it** (high). A byte
   store at `r0+0` and a word store at `r0+1` were disjoint, but the GBA bus
   rounds the word store down onto the byte. Kills, lending and frame-slot
   privacy now use bus-aware spans, and fields have power-of-two sizes.
2. **A V13 guarded row could state the older contract** (medium), which
   covers private spills but not out-write reloads. V13 now requires the
   current wording.
3. **Repeated paths lost the address width** (high): a pointer truncated to
   8 bits and used as an address serialized like the untruncated one. Places
   whose address (or a link's) is summed in a width other than the pointer's
   are omitted.
4. **The SysV preset kept the GS base across calls** (high). It now keeps
   only FS.
5. **Local witnesses of guarded rows were unlabeled** (high): a caller can
   dereference a pointer its callee wrote into its frame and record an
   ordinary direct access. Every local witness of a guarded row now carries
   the private-stack caveat (the first fix labeled only placed accesses; the
   second review found that the site tables record such an access unplaced).
6. **`--explain-unknown` skipped direct calls with no row** (medium). They are
   listed, with their sites, without being called causes.
7. **Alignment alone did not make an out-write hold** (high, follow-up): an
   aligned word store to the save bus writes one byte. The premise now names
   RAM that keeps what is written.
8. **Rewriting an older guarded snapshot failed** (medium, regression from
   fix 2). Writing now migrates the contract text.
9. **Mirrors** (follow-up): GBA work RAM is mirrored, so two distinct
   addresses can name one byte and a store through the other address is not
   seen by the kill proof. The premise names one address per byte. Lending
   was already sound: every callee write must fall in the caller's frame.

### Deviations from the plan

- **Receipt clobbers** are a havoc-selected branch rather than a plain havoc
  write: a plain write would be a definite overwrite, which round 17's review
  ruled out for registers a receipt may keep.
- **The GS base is not preserved** (review finding 4); the plan listed FS and
  GS.
- **Range keys do not change an unknown count.** Generic rows of the x86
  `flag_*` wrappers stay unknown, the sound answer for callers that pass any
  index; `entry_main`'s nested range variants are where the keys apply.
- **Out-write reloads apply only under the private-stack contract**, so on
  x86 (indexed without it) only callee rows change.

### Limits

- The snapshot stores causes, not the instructions that raised them.
- Guarded-row local witnesses are labeled conservatively: an access that does
  not rest on a reload is labeled too.
- Out-writes hold only under their stated RAM premise; nothing in the image
  checks it.
- Range keys cost wall time (3 to 6% on Emerald when measured alone during
  development, not on the frozen build) without changing an unknown count.

## Round 17: tail calls, canonical precision, proved receipts in the index

Rust freeze `6f38b78345ad8dc4c4d8cc492615fb008bc40b89`: the round's code
(`eab899f407`) and two corrections the freeze gates required (*Found by the
freeze gates* below). Full workspace Clippy passed. Unfiltered `cargo test
--locked --workspace`: **1,405 passed, 0 failed, 29 ignored**. Lean and Z3
gates (including the rewrite rules and the translation cases), native x86
(200,980 compared cases of 245,680, zero mismatches), MIPS QEMU (706), the
two external `emerald-save` tests, the real receipt, `rewrite_corpus` and the
x86-64 benchmark gate passed separately. No new
unsafe site or Lean proof escape, and no line added under `crates/*/src`
names a symbol or address of a measured image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls; the interprocedural fuzzer also ran 4,096 cases at each of
four more seeds. The release CLI smoke gate passed **67/67**. Eighteen
indexes (SM64 default and declared; Emerald default, declared and with the
proved receipt; the modern-GCC Emerald build; twelve x86-64 executables) were
each built twice and were byte-identical both times.
[PROFILE.md §19](PROFILE.md#19-round-17-frozen-whole-image-measurements) has
the gate commands, wall/RSS, the same-host A/B timing against round 16, query
latencies and the checksum-verified evidence archive.

This round recognizes tail calls on all three instruction sets, sharpens
canonical L1 and the edge facts of the value analysis, analyzes over-budget
recursive groups member by member, admits one exact proof receipt into the
index under its own provenance (schema V12), and imports proved trampoline
targets and corroborated dispatch slots. An independent read-only review
found 10 defects and 1 more in a follow-up; all are fixed (see *Review*).

### Tail calls

A constant transfer to another root, or to an address the decoder refuses,
made with the entry stack pointer and the return address in place under the
index's frame contract, is a call whose continuation returns. The index
header states this rule. Discovery rewrites such a jump into a call with a
returning continuation, and it judges every candidate again on the grown
graph in each round. A tail call whose function later gained code that moves
the stack pointer or the return address goes back to its original transfer,
and so does whatever was decided for it. The synthetic continuation counts
against the block cap and is refunded when its tail call is undone. A
refusal for lack of blocks is not cached, so the target is retried once a
refund frees space. The return slot counts as intact only if no call made
above the entry stack pointer could have overwritten it. Live inspection and
the index pass the same entry set to discovery, so a live brief and its index
row agree on which jumps are tail calls.

- **x86-64.** A callee proved to return with RSP advanced by exactly the
  return pop (8) keeps the caller's stack pointer across the call, so
  wrappers and tail callers keep their return values and effects. A linkage
  stub's jump through its bound, immutable slot is a tail call of the
  import's own address: an external target with no body, reported as
  `unknown_call` rather than an unresolved transfer. `run_command` in
  `rust_medium` dispatches through tail calls: round 16 saw 2 calls and
  unknown reads and writes, round 17 sees 8 calls and neither.
- **Modern-GCC Emerald.** Its interworking veneers (`____divsi3_from_thumb`,
  `____udivsi3_from_thumb`) and `__umodsi3` end in tail calls. They rooted
  3,110, 1,960 and 2,178 unknown consumers in round 16 and root none now.
  Unknown reads/writes fell from 8,741/9,225 to 7,989/8,117 and
  `unresolved-indirect` rows from 5,833 to 4,972. Functions with proved
  return values rose from 7,421 to 8,897. `DoPokedexSearch` now completes;
  `InitDomeTrainers` still exceeds the value-analysis budget. `via_call`
  witnesses grew from 32,905 to 112,569, and 106 rows now reach the
  witness cap (`via_call-truncated`). The build indexes in 102.5 s instead
  of 66.9 s.
- **Emerald (agbcc).** Few tail calls. `GameCubeMultiBoot_ExecuteProgram`
  now tail-calls `0x20000c0` in EWRAM, code the image does not hold, so it
  and the three copyright-screen functions above it record `unknown_call`.
  `unresolved-local` and `unresolved-indirect` each lost 3 rows.

### Canonical L1 and value precision

- **Value numbering.** Each cleanup iteration numbers total pure expressions
  in dominator scope and reuses a dominating equal one. Self-operand forms
  fold (`xor`/`sub` of a value with itself, equal compares, `sbb x, x, 0`
  guarded on its borrow). Canonical paths drop a `read_reg` nothing uses.
  `read_input` is never dropped: it is an ordered observable stream in the
  L0/L1 semantics. Three SM64 rows lost their `read-input` flag only
  because a guarded division's undefined-result path is now proved
  unreachable; the `read_input` operations remain in their L1.
- **Edge facts.** A branch edge refines the source of a masked, extended,
  truncated or extracted operand (known bits and bounds). It then recomputes
  the dominating pure definitions that read a refined value, and the edge's
  own arguments (a `cmov`), a few definitions deep. A contradiction closes
  the edge. `item_effective_cost` in `rust_easy` lost its unknown read;
  `rust_medium` went from 20/18 unknown reads/writes to 12/9. Emerald rows
  with proved return values went from 8,794 to 8,862 (30,035 to 32,442
  register facts).
- **Effects at loop headers.** Value numbering exposed a non-monotone step
  in the effect summaries. Merging per incoming way at a loop header could
  oscillate (a quicksort in `rust_hard` exhausted the effect budget), and in
  round 16 it could misplace a `via_call` base without any unknown flag. In
  `PutNewBattleTowerRecord`, round 16 placed the `memcpy` at
  `0x81629b8` at `gSaveBlock2Ptr`+0x824 stride 4; the correct place, now
  recorded, is +0x738. Per-way merging now skips loop headers; 65 Emerald
  rows' `via_call` touches changed. A rotated ARMv4 load is matched across
  blocks through its function-wide definition.

### Recursive groups over budget

When a mutually recursive group exceeds the analysis budget, or its bodies
together exceed the materialization cap, each member is analyzed alone. Its
peers stay opaque, and their exports are held until the group completes.
`rust_hard` failures fell from 19 to 0 (stripped: 23 to 3; the three remain
over the affine field budgets on their own).

### A proved receipt in the index (schema V12)

`__umodsi3` in the agbcc ROM now has an exact inductive receipt: 326
obligations UNSAT plus termination, proved through the generic `verify`
path against a specification that restores the ROM's own algorithm (receipt
SHA-1 `2b99c7b4ac47172a98f17fc1720456e7f6e30620`). The specification
cannot be `urem`. The ROM routine differs from the unsigned remainder on
exactly 22 inputs with a nonzero divisor:

- divisor 1 at dividends `0x28000000`, `0x30000000`, `0x38000000` and
  `k<<28` for k ∈ {5, 6, 7, 10, …, 15};
- divisor 2 at `k<<28` for k ∈ {5, 6, 7, 12, …, 15};
- divisor 3 at `0x78000000`, `0x90000000`, `0xa8000000`.

For example, `(0xc0000000, 1)` returns `0x40000000`. A zero divisor
returns 0. No dividend gives a result ≥ 24 for divisor 24. The compact
specification `select(d == 0 || fix != 0, fix, urem)` is mathematically
exact, but its SAT miter exceeded the tick limit, so no receipt exists for
it.

A project that lists an exact receipt replaces that body in the index under
the label `proved-receipt` (rows: `proved_receipt`, `proved_receipt_here`,
`proved_receipt_callers`; sites likewise). Admission requires all of:

- an exact, precondition-free proof bound to the image, the body bytes and
  the specification;
- an interworking ABI, whose proof is checked parametric in its entry link.
  A MIPS receipt is refused, because a proof under one fixed `$ra` says
  nothing about another caller;
- a Thumb exit that stays mode-fixed.

Registers the receipt does not list are may-clobber: the synthetic body
reads each one and may replace it with `havoc`, so no caller sees a
preservation or overwrite the proof did not establish. The header names the
receipt contract and one `proved receipt ENTRY: SHA-1 <40 hex>` line per
receipt; a reader rejects receipt marks without them.

On Emerald, 2,460 rows are marked and `__umodsi3` loses its
`unresolved-local`, but no row's unknown flag changes (7,741/7,574, the same
as the default index). A development build appeared to remove 22 unknown
reads and 19 unknown writes. It wrote `havoc` into the unlisted registers
(r2, r3 and r12 among them) as a definite overwrite, which lets liveness
treat values produced before the call as dead; the review caught it, and
with may-clobber modeling those rows are unknown again.
`CalculateBoxMonChecksum` keeps its local `non_affine_address`: the
restoring specification does not let the value analysis bound the
remainder below 24.

### Trampoline targets and dispatch slots

- **Proved trampoline targets.** A call through a transparent trampoline
  (`bl _call_via_r1` with a proved target set) imports its targets' effects
  in place of the trampoline's unresolved transfer. A pre-pass summarizes
  the targets first, rediscovering them uncached when the cache has no body,
  so rows do not depend on cache state. The Emerald gain is small: 94 of
  its 563 trampoline calls have proved targets, in 87 rows, and nearly all
  of those rows stay unknown through other causes (Emerald lost one unknown
  read and two unknown writes this round); `_call_via_r1` still roots
  2,461 unknown readers.
- **Dispatch slots.** A call through `*(*obj + k)` is corroborated, never
  proved, against the read-only tables stored into such objects
  (`slot_of_stored_readonly_tables`). A stride-0 parameter table is read
  once. With the PLT tail calls, `cpp_hard` went from 75 indirect sites (1
  closed / 0 partial / 74 open) to 48 (25/14/9), and `cpp_medium` from 22
  (1/0/21) to 16 (3/6/7).

### Found by the freeze gates

- **Lean certificates.** The new edge facts refined `%raw` in
  `%limit = zext %raw` past a loop header. The certificate checker replays a
  loop from its header's claims, which relate pre-loop values only through
  listed facts and relations, so it rejected two fixtures
  (`variable_bound_pentagon_and_endpoint`,
  `wide_header_with_a_narrow_counter_range`). The exporter now omits, at a
  block past a loop header, facts and relations on a pre-loop value that the
  block does not read and no later block reads. They constrain nothing
  there. All eight certificate fixtures pass again.
- **x86-64 benchmark gate.** It expected the round 16 rendering of a PLT
  stub (an unavailable indirect transfer); it now expects the tail call of
  the import.

### Not done this round

- **Entry link token at mode-fixed veneer tail calls.** Not implemented.
  Neither Emerald build has a `link_mode` consumer at the freeze; the
  interprocedural fuzz control checks the honest behavior (a caller that
  does not establish the mode records the cause).
- **Re-proving the compact `__umodsi3` specification**, and relational
  `r0 < d` facts that would let callers use the receipt.
- **A test of the exact-cap retry** with a multi-block destination (the
  review's last residual).
- **Cleanups:** an index for `label_at`, and the GBA demo names in
  `ir-cli` (pre-existing, outside the analysis crates).

### x86-64 executables

| binary | rows | failed | unknown R / W | indirect sites (closed/partial/open) | wall s | RSS MiB | top read root |
|---|---:|---:|---|---|---:|---:|---|
| `rust_easy` | 17 | 0 | 5 / 4 | 1 (1/0/0) | 0.04 | 23 | `flag_clear`: non_affine_address (3) |
| `rust_easy` stripped | 17 | 0 | 5 / 4 | 1 (1/0/0) | 0.04 | 22 | same function, unnamed (3) |
| `rust_medium` | 46 | 0 | 12 / 9 | 21 (10/4/7) | 0.23 | 30 | a `core::panicking` function: unresolved_transfer (5) |
| `rust_medium` stripped | 46 | 0 | 12 / 9 | 21 (10/4/7) | 0.23 | 29 | same function, unnamed (5) |
| `rust_hard` | 621 | 0 | 553 / 529 | 1,990 (1,616/126/248) | 32.0 | 293 | `__rdl_dealloc` shim: unknown_call (341) |
| `rust_hard` stripped | 618 | 3 | 552 / 528 | 1,895 (1,523/123/249) | 32.7 | 290 | same function, unnamed (341) |
| `cpp_easy` | 27 | 0 | 5 / 4 | 6 (2/0/4) | 0.05 | 22 | `run_filter_chain`: non_affine_address (2) |
| `cpp_easy` stripped | 24 | 0 | 4 / 3 | 5 (2/0/3) | 0.05 | 22 | same function, unnamed (2) |
| `cpp_medium` | 50 | 0 | 18 / 16 | 16 (3/6/7) | 0.05 | 20 | `_ZdlPvm@plt`: unknown_call (7) |
| `cpp_medium` stripped | 47 | 0 | 17 / 15 | 15 (3/6/6) | 0.05 | 20 | same stub (7) |
| `cpp_hard` | 102 | 0 | 91 / 95 | 48 (25/14/9) | 0.15 | 30 | `_ZdlPvm@plt`: unknown_call (36) |
| `cpp_hard` stripped | 98 | 0 | 89 / 93 | 54 (25/20/9) | 0.15 | 29 | same stub (35) |

`rust_hard`'s top roots are now the allocator shims, which call imported
functions. In `cpp_hard`, 68 rows lost `unresolved-indirect` and 70 gained
`unknown-call` as stub jumps became external calls; no matched row gained or
lost an unknown flag, and its two more unknown rows are two new unnamed
functions (102 rows, from 100).

### Before and after

| | R16 | R17 |
|---|---:|---:|
| Emerald default: unknown reads / writes | 7,742 / 7,576 | 7,741 / 7,574 |
| Emerald default: indirect sites (closed/partial/open) | 707 / 315 / 848 | 708 / 315 / 847 |
| Emerald default: functions with proved return values | 8,794 | 8,862 |
| Emerald declared: unknown reads / writes | 6,388 / 6,718 | 6,387 / 6,716 |
| Emerald proved receipt: unknown reads / writes (rows marked) | – | 7,741 / 7,574 (2,460) |
| SM64 default: unknown reads / writes | 1,565 / 1,519 | 1,564 / 1,518 |
| SM64 declared: unknown reads / writes | 1,551 / 1,512 | 1,550 / 1,511 |
| Emerald modern GCC: failed rows | 2 | 1 |
| Emerald modern GCC: unknown reads / writes | 8,741 / 9,225 | 7,989 / 8,117 |
| `rust_hard`: failed rows (stripped) | 19 (23) | 0 (3) |
| `rust_medium`: unknown reads / writes | 20 / 18 | 12 / 9 |
| Emerald / SM64 index wall (same host, mean of 2) | 85.96 / 29.66 s | 93.77 / 30.94 s |
| Emerald / SM64 index peak (same runs) | 595,910 / 400,080 KiB | 600,150 / 363,600 KiB |

### Review

The first pass found 10 defects, 5 of them high, and the re-review 1 more
high; the fixes and their tests:

- a tail call judged on a control-flow graph that a later admission changed
  (now judged again every round and undone when stale);
- tail readiness checked under the private-frame contract even when the
  index selects strict flat memory (discovery now receives the frame
  contract);
- stack-argument exposure dropped at terminal calls, which could let
  `mem2reg` delete a store a callee reads (only frame-floor accounting is
  skipped now);
- receipt `havoc` published as a definite overwrite (unlisted registers are
  may-clobber);
- MIPS receipts admitted without a link-parametric proof (refused);
- trampoline effects that depended on cache availability;
- different entry sets for live and indexed raw-ROM discovery;
- a one-block tail wrapper at a one-block cap growing past it, and a rolled
  back tail keeping its block charged, then a `BlockLimit` refusal cached
  for good;
- a recursive group rejected for joint size without trying its members;
- V12 receipt marks accepted without the receipt contract, or with an empty
  or 41-digit digest;
- (re-review) a return slot taken as intact although a call made above the
  entry stack pointer could overwrite it.

The reviewer found no issue in value numbering, the edge projections,
rotated loads, the loop-header merge rule, slot and zero-stride tables, the
x86 `+8` interface checks, or receipt binding, and no new `unsafe`, proof
escape or image literal.

Known assumptions to keep in view: a tail call's target returns to the
caller's return address (the frame contract's private return slot); a
transparent trampoline forwards its target's effects unchanged; dispatch
slot targets are corroborated, never proved; a receipt covers only its
listed registers.

## Round 16: what the analysis placed, x86-64 executables, merged regions

Rust freeze `23f3730055aae4023a4acb0afb3d4b704fbdc27f`. Full workspace
Clippy (`--locked --workspace --all-targets -- -D warnings`) passed. Unfiltered
`cargo test --locked --workspace`: **1,379 passed, 0 failed, 29 ignored**. Lean and Z3 gates
(including the rewrite rules and the translation cases), native x86
(200,980 compared cases of 245,680, zero mismatches), MIPS QEMU (706), the two
external `emerald-save` tests, the real receipt, `rewrite_corpus` and the new
x86-64 benchmark gate passed separately. No new unsafe site or Lean proof
escape, and no line added under `crates/*/src` names a symbol or address of a
measured image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls; the interprocedural fuzzer also ran 4,096 cases at each of
four more seeds. The release CLI smoke gate passed **67/67**. Seventeen indexes
(SM64 and Emerald, default and with declared contracts; the modern-GCC Emerald
build; twelve x86-64 executables) were each built twice and were
byte-identical both times. [PROFILE.md §18](PROFILE.md#18-round-16-frozen-whole-image-measurements)
has the gate commands, wall/RSS, the same-host A/B timing against round 15,
query latencies and the checksum-verified evidence archive.

This round shows analysts what the effect analysis already knew, adds a
second instruction set's executables end to end, merges regions before two
caps cut them, and corrects one misattribution in the unknown-cause report. An independent read-only review
of the whole round found 14 defects, then 6, 2 and 1 more in three follow-up
passes; all are fixed with regression tests (see *Review* below).

### What the rows now show

Each change has a regression test.

- **Placed accesses.** A local access the site tables could not place but the
  effect analysis did (through a returned pointer, at one of several places,
  at a bounded index) is now a row access, marked `placed by the effect
  analysis` and, at more than one place, `one of N places, may touch`. A place
  with no row coordinate (relative to an entry register, in the frame, through
  a chain of cells) is counted per row (`local places with no listed
  coordinate`), so a listing never implies coverage it lacks. Emerald rows
  gained 2,680 local touches on 1,279 rows; `FlagSet` now lists its
  `sSpecialFlags` and `gSaveBlock1Ptr`+0x1270 byte ranges.
- **Why a row is unknown.** `--function` names a row's local causes or says
  they come from a callee; `--transitive-effects` lists the functions of the
  subtree where each cause enters; `--unknown-causes` separates rows whose
  analysis failed from unattributed ones.
- **Briefs list the contracts they use.** A live brief lists the declared
  bodies it analyzed or called and counts the rest: the `SoftReset` brief fell
  from 48,622 to 3,025 bytes. A declared byte range is one bounded access, not
  one region per byte.
- **Callees first in live reports.** A live inspection of several functions
  summarizes callees before callers, so a caller's row uses its callee's return
  places as the index does.
- **JSON for one row.** `query INDEX --function NAME --format json` prints the
  stored row.

The index schema is V11: V10 added `Access::places` and per-row `unlisted`
counts; V11 adds `effects_mode` and the `mode_fixed_return` cause (below).

### Merged regions before a cap

A summary exports at most 128 regions per direction, and a caller keeps at
most its own regions plus 128 imported ones. Past either cap the effect used
to become unknown (`export_truncation`, `region_limit`). Now nearby regions
of one base and address width merge first into a hull: elements of the
widest member's width starting at every byte from the first member's start to
the last's, at most 64 KiB. Every member's elements are elements of the hull
at their own start and at least their width, also where a rebased address
wraps; a region of a global never wraps the address space; a recursive import
keeps the hard cap so fixpoints still terminate. A randomized test checks
byte and element coverage of merged sets, and a verdict control catches a
caller whose hull stops one word short.

On Emerald this removed `export_truncation` or `region_limit` from 1,392 rows'
cause sets (export cuts from 832 rows' writes and 332 rows' reads, region
limits from 892 and 148), but no row lost its unknown flag: each of those
rows is also unknown through a non-affine address, a callee rebase or an
unresolved transfer below it.
`MultiMove_MoveMons` lost its export cut and its read cause; its writes still
overflow (`region_limit`), because they are relative to several distinct
loaded bases, which no hull merges.

### Link modes: attribution, not precision

The handoff attributed about 2,676 blocked Emerald functions to `link_mode`
on `__div0`, `__umodsi3` and `__divsi3`. Measurement showed the effect
summaries already specialize on the link bit a call establishes: a caller
whose `bl` sets the bit a mode-fixed callee needs imports the callee's real
coverage, and a call that does not records the cause itself. Only 53 Emerald
rows record the cause locally, all of them the mode-fixed helpers. The count
came from `--unknown-causes` charging a callee's publication to every unknown
row above it.

Such a row now records `mode_fixed_return` (unknown only for a caller that
does not establish its mode) and `effects_mode`, what a call that does
establish it imports (after the export cap). `link_mode` now means only a
call that did not establish its callee's mode. `--unknown-causes` and
`--transitive-effects` never propagate `mode_fixed_return`, and walk through
a mode-fixed row with its mode's coverage. On Emerald: `link_mode` 2,676 → 0
consumers; `mode_fixed_return` 53 (the rows themselves, 44 of which import no
unknown at a matching call). The interprocedural verdicts check an activation
entered in a row's mode against `effects_mode`; a row that understates it is
caught.

### Not done this round

- **Proved `__umodsi3` receipt in the index (B2).** Not started. The receipt
  machinery binds receipts for live L3 use only; a whole-index admission needs
  the receipt's specification as a machine body labeled `proved-receipt`, and
  `__umodsi3`'s remainder loop needs its own loop invariants for an inductive
  proof. `CalculateBoxMonChecksum` keeps its unknown read in the default index.
- **Trampoline targets in effects (B1).** Not done. Of Emerald's 563
  trampoline calls, 94 have a proved target set (81 constants, 13 read-only
  tables) in 87 rows; the rest are corroborated or open. Proved targets are
  known only after the global code-pointer join, after effects are summarized,
  so importing them needs a second pass or targets proved during cataloging.
  `_call_via_r1` still roots 2,461 consumers.

### x86-64 executables

`custom-ir elf PATH` (also `inspect --elf`, `check --elf`) loads a Linux
x86-64 ELF64 executable under an explicit loader model, recorded in the index
header:

- `PT_LOAD` segments at their link addresses; a position-independent
  executable at `--base` (default `0x555555554000`).
- The dynamic relocations the loader applies, read from `PT_DYNAMIC`
  (`DT_RELA`, `DT_JMPREL`, packed `DT_RELR`); REL tables and relocation types
  the model does not know refuse the image.
- Each strong import bound to an address of its own above the image; a weak
  import, an IFUNC slot, TLS and copy relocations leave their bytes mutable;
  a lazily bound slot is taken as bound and immutable.
- Read-only segments and `PT_GNU_RELRO` immutable after relocation.
- Roots from function symbols, the entry point, init/fini arrays and the
  unwind table's function starts (stripped executables keep these);
  linkage stubs named `NAME@plt` after their slot's symbol.
- A callee the image has no bytes for (an import) is an external target of
  its caller's edges, not a failed row. This also removed SM64's 55
  `no canonical function body` rows (2,356 → 2,301 rows; its unknown counts
  fell by exactly those rows).
- An `--index` snapshot must have the live executable's load base.

The frame contract now also keeps the return address a call pushed private,
like a prologue spill, unless a call's stack floor lies above it; without it
no x86 `ret` was recognized. The header's contract line says so (it changes
the Emerald and SM64 headers too).

A lifter subagent added the instructions the twelve benchmark executables use
(SSE moves and packed integer forms, scalar FP with memory operands,
multiply/divide/bit scans/byte swap/double shifts/exchanges, `LOCK`, `REP
MOVS/STOS`, FS/GS bases, `ENDBR64`, traps). Each group passed the native
differential. Unmodeled-instruction sites in the six unstripped executables
fell from 8,353 to 67 (65 of them scalar FP kept as a policy trap, 2
`SYSCALL`).

| binary | rows | failed | unknown R / W | indirect sites (closed/partial/open) | wall s | RSS MiB | top read root |
|---|---:|---:|---|---|---:|---:|---|
| `rust_easy` | 17 | 0 | 6 / 4 | 1 (1/0/0) | 0.04 | 22 | `flag_clear`: non_affine_address (3) |
| `rust_easy` stripped | 17 | 0 | 6 / 4 | 1 (1/0/0) | 0.04 | 22 | same function, unnamed (3) |
| `rust_medium` | 46 | 0 | 20 / 18 | 21 (9/1/11) | 0.20 | 30 | a `core::panicking` function: unresolved_transfer (5) |
| `rust_medium` stripped | 46 | 0 | 20 / 18 | 21 (9/1/11) | 0.20 | 28 | same function, unnamed (5) |
| `rust_hard` | 621 | 19 | 558 / 533 | 1,939 (1,444/66/429) | 26.2 | 289 | `__rust_alloc` shim: unresolved_transfer (309) |
| `rust_hard` stripped | 618 | 23 | 557 / 532 | 1,978 (1,467/65/446) | 26.2 | 270 | same function, unnamed (309) |
| `cpp_easy` | 27 | 0 | 6 / 5 | 6 (1/0/5) | 0.03 | 21 | `run_filter_chain`: non_affine_address (2) |
| `cpp_easy` stripped | 24 | 0 | 5 / 4 | 5 (1/0/4) | 0.04 | 21 | same function, unnamed (2) |
| `cpp_medium` | 50 | 0 | 19 / 17 | 22 (1/0/21) | 0.03 | 19 | `GameActor::draw`: non_affine_address (3) |
| `cpp_medium` stripped | 47 | 0 | 18 / 16 | 21 (1/0/20) | 0.03 | 19 | same function, unnamed (3) |
| `cpp_hard` | 100 | 0 | 89 / 93 | 75 (1/0/74) | 0.13 | 29 | `_Unwind_Resume@plt`: unresolved_transfer (22) |
| `cpp_hard` stripped | 97 | 0 | 88 / 92 | 83 (1/0/82) | 0.14 | 30 | `_ZdlPvm@plt` (named from dynamic symbols): unresolved_transfer (24) |

`rust_hard`'s 19 failures are one mutually recursive SCC of `rustc_demangle`
printers and a `gimli` reader whose field closure exceeds the analysis work
budget. Most open sites are `jmp` through import slots (the import's body is
not in the image) and Rust's dynamic dispatch. Round 15 could not load these
executables.

### Emerald built with modern GCC

The same source built with `arm-none-eabi-gcc` 15.2 (16,258 functions) indexes
in 67 s / 398 MiB with 2 failed rows (`DoPokedexSearch`: effect work budget;
`InitDomeTrainers`: value-analysis budget), unknown reads/writes 8,741 /
9,225, the same row flags as round 15's index of it. Its top roots are
not `_call_via_r1` but the interworking veneers `____divsi3_from_thumb`
(3,110 consumers) and `____udivsi3_from_thumb` (1,960) and `__umodsi3`
(2,178): each ends in a direct `b` to another function, a tail call this IR
leaves unresolved. Against the agbcc build, 15,445 functions match by name.

### Before and after

| | R15 | R16 |
|---|---:|---:|
| Emerald default: unknown reads / writes | 7,742 / 7,576 | 7,742 / 7,576 |
| Emerald default: `link_mode` consumers, reads / writes | 2,676 / 2,073 | 0 / 0 (`mode_fixed_return` 53 / 53) |
| Emerald default: `region_limit` consumers, reads / writes | 1,925 / 2,117 | 1,889 / 1,242 |
| Emerald default: `export_truncation` consumers, reads / writes | 1,638 / 2,187 | 0 / 0 |
| Emerald default: local touches | – | +2,680 on 1,279 rows |
| Emerald declared: unknown reads / writes | 6,390 / 6,739 | 6,388 / 6,718 |
| SM64 default: rows / failed | 2,356 / 55 | 2,301 / 0 |
| SM64 default: unknown reads / writes | 1,620 / 1,574 | 1,565 / 1,519 |
| SM64 declared: unknown reads / writes | 1,606 / 1,567 | 1,551 / 1,512 |
| Emerald modern GCC: unknown reads / writes | 8,741 / 9,225 | 8,741 / 9,225 |
| Emerald / SM64 index wall (same host, mean of 2) | 81.4 / 28.0 s | 82.2 / 28.6 s |
| Emerald / SM64 index RSS (same runs) | 584 / 391 MiB | 586 / 391 MiB |

### Review

The first pass found 14 defects, the follow-ups 9 more (including three
regressions of earlier fixes); the fixes and their tests:

- a sparse element sequence counted as holding the bytes between its
  elements (could drop a write without an unknown flag);
- overflow on huge bounded indices and between far-apart extents;
- byte hulls that lose a wide access's bytes past the top of a wrapped
  address (hulls now keep element width);
- `link_mode` suppression that also hid real nested mismatches, and a
  matching-mode coverage recorded before the export cap (now a separate
  `mode_fixed_return` cause, V11);
- the return-address slot treated as private although a call's frame could
  cover it;
- ELF relocations read from section headers instead of `PT_DYNAMIC`, no
  `DT_RELR`, IFUNC slots bound to their resolver, COPY/TLSDESC holes too
  short, adjacent read-only segments dropped, unbounded metadata reads, lossy
  symbol names, and a RELR table that could rewrite its own unread entries;
- external targets consuming the function cap;
- snapshots of another load base accepted;
- schema fields not validated at every location, and pre-V11 `link_mode`
  snapshots relabeled on rewrite.

The reviewer found no issue in computed-call routing, divide-fault ordering,
REP iteration commits or FS/GS address formation, and no new `unsafe`, proof
escape or image literal.

Known assumptions to keep in view: the pushed return-address slot's
privacy, imports bound to distinct addresses (aliases such as
`environ`/`__environ` are not modeled), lazily bound slots treated as bound,
and hulls that over-approximate by up to one element width past their last
member.

## Round 15: one decision per rule, causes for unknowns, three loads and byte ranges

Rust freeze `960142c74f920dcab2a6d734fc1adf09415e4063`. Full workspace
Clippy (`--locked --workspace --all-targets -- -D warnings`) passed. Unfiltered
`cargo test --locked --workspace`: **1,359 passed, 0 failed, 28 ignored**. Lean and Z3 gates
(including the rewrite rules and the 17 translation cases), native x86
(87,147 compared cases), MIPS QEMU (706), the two external
`emerald-save` tests, the real receipt and `rewrite_corpus` passed separately.
No new unsafe site or Lean proof escape, and no line added under
`crates/*/src` names a symbol or address of a measured image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls; the interprocedural fuzzer also ran 4,096 cases at each of
four more seeds. The release CLI smoke gate passed **67/67**. Each of the four
indexes (SM64 and Emerald, default and with declared contracts) was built
twice and was byte-identical both times. [PROFILE.md §17](PROFILE.md#17-round-15-frozen-whole-image-measurements)
has the gate commands, wall/RSS, query latencies and the checksum-verified
evidence archive. The sibling `sat_solver` checkout these gates built against
is still one documentation-only commit past the revision in `sat_solver.rev`.

A static review of the whole tree after round 14 found one kind of defect in
several places: a rule about what may be admitted was enforced by one
consumer and missing in another. This round fixes those first. It then
replaces the input reads that declared bodies used for "any value", shows
declared bodies in live reports, records why a row's memory effects are
unknown, and extends places to three loads and to bounded ranges of bytes.

### One decision per rule

Each fix has a regression test that fails with the fix reverted.

- **A return that pops the stack.** A declared body ends in a bare IR return.
  On x86-64 SysV the machine return pops the return address, so a caller's
  continuation would be placed eight bytes low. `frame::bare_return` now
  decides whether an ABI's return can stand for a declared body, and
  `driver::declared_bodies` applies it for every consumer: index builds and
  live `inspect` and `n64` reports refuse such a project
  (`declared_bodies_are_refused_where_the_return_pops_the_stack`,
  `live_inspection_refuses_declarations_the_abi_return_cannot_model`).
- **Bus match in stateful L2.** `BoundSummary::bus_admits` is the one check
  both L3 paths use. A stateful footprint from a receipt proved on another
  bus is no longer applied; the baseline unknown effects stay
  (`a_receipt_proved_on_another_bus_keeps_baseline_effects`).
- **Finite `learn`.** The finite learner always carries the predicate's
  result register, as the symbolic learner does. It used to drop the axis
  when the handler's own blocks never read the register, which missed a
  helper executed afterwards that stores it
  (`finite_predicate_result_drives_state_through_an_executed_helper`).
- **Thunks and declared callees.** Index discovery takes the set of declared
  entries and never expands a computed-link thunk into one. A caller can no
  longer analyze the original leaf while the leaf's row describes the
  declared body (`a_declared_leaf_is_never_expanded_into_its_caller`).
- **`max` on a wide register.** A declared `max` of `u64::MAX` on a register
  wider than 64 bits was silently dropped. The bound is now kept at the
  register's width (`a_bound_on_a_wide_register_is_kept`).
- **Spool cache.** `Cache::append` seeks to the end before it writes. Reading
  an earlier record used to leave the cursor there, and the next store
  overwrote spool bytes
  (`append_after_reading_earlier_spool_record_preserves_all_records`).
- **`diff` and site conditions.** An indirect site's `stack_frame` and
  `open_call_preservation` conditions are compared and printed with
  `declared_body`, which is compared only where both snapshots' schemas
  record it (`indirect_site_abi_conditions_are_reported_as_changes`,
  `indirect_site_declared_body_requires_both_schemas_to_carry_it`).
- **Remainders.** The return scan computes the eligible entry reads once per
  function and stops when no remainder is left. The may-depend pass follows
  a divisor into the result of a callee that exports a remainder, so a
  constant that decides a branch only through that remainder is analyzed
  (`a_constant_divisor_decides_a_branch_through_a_callee_remainder`).

The synthetic entry read that register promotion adds was evaluated and left
as it is. Where only a later value analysis proves the paths that needed it
infeasible, the summary lists the register as read although no feasible path
reads it: an extra input, never a missing one. Placing the read on the
incoming edges instead would change the canonical body, and so the hash, of
every function seeded that way. `promote.rs` documents the trade-off.

### Declarations

**Havoc instead of input.** A declared body gave its unconstrained results
by reading input, which marked 5,392 Emerald rows `read-input`. The IR has a
new operation, `havoc[bvN]`: any value of that width, determined by no
execution. The value analysis treats it as unconstrained and no rewrite
merges two of them. Nothing runs it or proves through it: the interpreter
and the JIT refuse it, Lean emission rejects a function that holds one, and
the SAT path projection, the inductive check and the equivalence checkers
stop as unsupported. In the declared Emerald index `read-input` went from
5,392 rows to 0; on SM64 from 544 to the 500 the default index has.

**A callee that never returns.** A declaration may say `"noreturn": true`
(it then declares no written register and no return bound). Its body ends in
a loop, and the value analysis ends the caller's path at the call. A lifted
function also exports "never returns" when it has no return and takes no
call continuation, so a wrapper never returns only through callees that
never do. Emerald's `SoftReset` is now declared this way: the `trap` flag
left the last 14 rows, and `unmodeled-instruction` went from 86 rows to 73.
Device reads and writes were not added as declaration options: the device
operations clobber registers in a way a declared body cannot state.

**The header is checked first.** Both index writers build the final header
before the analysis and refuse a project whose header record would exceed
the limit, with the same serializer and byte limit the writer uses.

**Declared bodies in live reports.** With a project that declares callee
contracts, `inspect` and `n64` reports of a single function now analyze the
declared body wherever the index would, and label it `declared-contract`.
Round 14 showed the lifted body there and so contradicted the index.

### Why a row is unknown (schema V9)

A row now records the local reasons its memory effects have no region,
separately for reads and writes (`unknown_causes`):

| Cause | Meaning |
|---|---|
| `non_affine_address` | an address with no place form |
| `load_depth_limit` | a chain past three loads |
| `origin_set_limit` | more than four places, or too many refinements |
| `unmodeled_instruction` | an instruction the lifter does not model |
| `unknown_call` | a call with no summary |
| `unresolved_transfer` | an indirect transfer with unresolved targets |
| `declared_memory` | a declared body with unknown memory |
| `callee_rebase` | a callee's region the call site cannot place |
| `region_limit` | more regions than a summary keeps |
| `export_truncation` | the per-summary export cap |
| `stateful_receipt` | unknown effects at a call to a stateful receipt |
| `link_mode` | a summary that holds only in one link mode |

`query INDEX --unknown-causes` ranks each cause by distinct blocked
consumers: the rows flagged unknown that reach a row with that cause
through recorded direct calls, each counted once per cause. It also lists
the roots with the most consumers and the reasons indirect sites are
unresolved. This is reachability, not a per-call proof. `diff` compares the
causes where both snapshots are V9; V2 to V8 snapshots still load.

| Distinct consumers, default index | Emerald R | Emerald W | SM64 R | SM64 W |
|---|---:|---:|---:|---:|
| Rows flagged unknown | 7,742 | 7,576 | 1,620 | 1,574 |
| `non_affine_address` | 6,706 | 5,861 | 1,521 | 1,347 |
| `callee_rebase` | 5,372 | 5,480 | 1,145 | 1,133 |
| `unresolved_transfer` | 4,800 | 4,800 | 1,016 | 1,016 |
| `unknown_call` | – | – | 1,007 | 1,007 |
| `link_mode` | 2,676 | 2,073 | – | – |
| `region_limit` | 1,925 | 2,117 | 222 | 219 |
| `export_truncation` | 1,638 | 2,187 | 214 | 209 |
| `load_depth_limit` | 1,344 | 1,341 | 423 | 418 |
| `origin_set_limit` | 1 | – | – | – |

Every flagged Emerald row is attributed. On SM64, 55 are not: they are the
failed records. The largest Emerald roots are `_call_via_r1`
(`unresolved_transfer`, 2,461 consumers), `__div0`, `__umodsi3` and
`__divsi3` (`link_mode`, 1,937, 1,708 and 1,622), `RenderFont`,
`CalculateBoxMonChecksum`, `GetBoxMonData2` and `AddTextPrinter`
(`non_affine_address`, 1,528 to 1,580 each); for writes also
`AllocInternal` (`load_depth_limit`, 1,339). On SM64 the largest is
`jal_80327d10` (`load_depth_limit`, 416). Counted by the rows that record a
cause themselves, Emerald has 4,788 rows with a non-affine read, 3,452 with
a read a call site could not place, and 844 at the region limit.

### Places

**Three loads deep.** A word loaded through a pointer that was itself loaded
through a pointer is now a root, three loads from an entry register, a
constant cell or a table cell, and no deeper. Return places carry the inner
link (`ReturnPlace.inner`, V9). Two loaded roots are still never assumed
equal or apart, and the rotation check before a rotated ARM load becomes a
constant cell is unchanged. `SetSpriteSheetFrameTileNum` has no flag now.
Measured on an intermediate build with this change alone (its indexes are in
the archive under `stages/`), 424 Emerald rows lost their unknown read and
132 their unknown write; on SM64, 13 and 5.

**A bounded range of bytes.** A number with a bound and no address form,
added to or subtracted from one exact place, gives a step-one range from
that place: `base + [0, n]`, up to 64 KiB. The bound comes from the value
analysis where the address is formed and is never guessed. A sum keeps the
bound when its other side is exact, a product by a constant keeps it
(`(x + 4) * 12`), and a range subtracted from a pointer counts up from its
far end. Regions, return places (`ReturnPlace.bounds`) and call-site
rebasing carry the bound. `GetFlagPointer` now returns null, one of 6,144
bytes from `sSpecialFlags`, or one of 8,192 bytes at `+0x1270` from the word
in `gSaveBlock1Ptr`. `FlagGet`, `FlagSet`, `FlagClear` and
`GetSetPokedexFlag` have no flag. The second range is wider than the flag
array: the relation between the flag number and the branch that selects the
array is lost through the shift.

**A sum taken on each way in.** `GetFlagPointer` merges its two address
computations into one addition at a join: pointer plus index on one path,
index plus table on the other. Neither joined operand has a place. Such an
addition of a block's own parameters is now also evaluated on each feasible
way in, and the results joined. An edge the value analysis rules out, or
one that leaves a call that never returns, passes nothing.

After depth three, these two changes removed the unknown read from 312 more
Emerald rows and the unknown write from 181; on SM64, one unknown write.

The proved `__umodsi3` receipt the handoff listed as a stretch is deferred
to round 16. `CalculateBoxMonChecksum` therefore keeps its unknown read in
the default index and loses it only with the declaration.

### Whole-image counts against round 14

| Emerald | R14 default | R15 default | R14 declared | R15 declared |
|---|---:|---:|---:|---:|
| Functions with unknown reads / writes | 8,478 / 7,888 | 7,742 / 7,576 | 7,270 / 7,066 | 6,390 / 6,739 |
| Same, among functions with closed control | 3,628 / 3,038 of 11,047 | 2,892 / 2,726 of 11,047 | 2,422 / 2,218 of 11,064 | 1,542 / 1,891 of 11,065 |
| `via_call` reads / writes | 56,724 / 21,401 | 57,621 / 21,858 | 65,606 / 25,470 | 66,517 / 25,931 |
| Rows whose `via_call` witnesses were truncated | 6 | 6 | 10 | 10 |
| Rows marked `read-input` | 0 | 0 | 5,392 | 0 |
| Rows marked `trap` | 4,044 | 4,044 | 14 | 0 |
| Rows marked `unmodeled-instruction` | 4,081 | 4,081 | 86 | 73 |
| Functions with return origins / registers / places | 1,573 / 1,638 / 2,294 | 1,689 / 1,762 / 2,461 | 1,707 / 1,772 / 2,471 | 1,827 / 1,900 / 2,645 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 5,600 / 16 / 5,692 | 5,602 / 17 / 5,693 |
| Index bytes | 3,641,478 | 3,706,783 | 3,848,630 | 3,907,864 |

| SM64 (default boot project) | R14 default | R15 default | R14 declared | R15 declared |
|---|---:|---:|---:|---:|
| Functions with unknown reads / writes | 1,633 / 1,580 | 1,620 / 1,574 | 1,619 / 1,573 | 1,606 / 1,567 |
| Same, among analyzed functions with closed control | 312 / 259 of 1,018 | 299 / 253 of 1,018 | 298 / 252 of 1,030 | 285 / 246 of 1,030 |
| `via_call` reads / writes | 859 / 546 | 859 / 576 | 859 / 546 | 859 / 576 |
| Rows marked `read-input` | 500 | 500 | 544 | 500 |
| Rows marked `unmodeled-instruction` | 475 | 475 | 430 | 430 |
| Functions with return origins / registers / places | 69 / 76 / 96 | 69 / 80 / 102 | 69 / 76 / 96 | 70 / 81 / 103 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 464 / 12 / 586 | 464 / 12 / 586 |
| Index bytes | 491,269 | 501,717 | 499,068 | 509,636 |

`diff --summary` from round 14 to round 15, default indexes: 1,090 of 15,913
Emerald rows changed; 736 lost their unknown read and 313 their unknown
write. One row gained an unknown write: `MultiMove_MoveMons`, whose callees'
newly placed writes now exceed the region limit (`region_limit` and
`export_truncation` in its row). On SM64, 20 of 2,356 rows changed; 13 lost
their unknown read and 6 their unknown write, and none gained one. The
Emerald wall time and peak memory are in PROFILE §17: about 1% and 5% above
round 14 when the two executables are run alternately.

Declared indexes, round 14 to round 15: 880 Emerald rows lost their unknown
read and 332 their unknown write. Five gained an unknown write
(`DoSoftReset`, `Task_CreditsSoftReset`, `CB2_ReturnToTitleScreen`,
`DoSoftReset_`, `SoftResetInBattlePyramid`). `SoftReset` is declared to
clear 512 bytes, a declared absolute range becomes one region per byte, and
those callers then exceed the region limit. Against the round 15 default
index, the declarations add an unknown write to five rows (`ReleaseMon`,
`Task_CreditsSoftReset`, and the declared `MultiBoot`, `RegisterRamReset`
and `VBlankIntrWait`) and an unknown read to two (`MultiBoot`,
`VBlankIntrWait`). On SM64 the declared thread yield still gains both.

Six Emerald return places changed their anchor without changing the set of
addresses they name. An unbounded sequence is anchored where the analysis
first placed it, and a bounded range is anchored at its low end. Five string
functions return a stride-1 sequence anchored one byte higher than in round
14 (`StringCopyPadded` at `entry r0 + 1`, where round 14 said `entry r0`).
`GetVarPointer`'s table slot is anchored 0x10000 below the table constant,
at the lowest index the value analysis admits there; the slot of a loaded
word keeps no bound, so the low end is all that remains of the range.

### Fuzzing, controls and review

The interprocedural fuzzer adds four kinds of probe module. A leaf stores
through a chain three loads deep, from an entry register or from a constant
cell, and a chain four loads deep must stay unknown. A leaf returns and
accesses a pointer plus or minus a bounded byte index. A GBA leaf loads a
word at an unaligned address, so the rotation the lifter emits changes the
loaded word: this is the dynamic check round 14 lacked. At 256 cases at
the canonical seed the rows covered 72,367 executed accesses (52,111 in
round 14), 14,140 of them by a word loaded through a pointer, 2,159 resting
on a declared body, and 3,552 flagged unknown. The runs held 16,847
published return origins (490 of them null), 271 remainders and 587 returns
from a declared host body in 33 modules. The probes ran 128 depth-three
chains, 32 depth-four chains that stayed unknown, 64 bounded additions and
subtractions, and 32 unaligned-load modules with 512 loads whose rotation
changed the word. Each of the four further seeds covered 1.13 to 1.15
million accesses.

New controls, each caught at the leaf's return: the middle link of a
three-load chain moved to another field, a byte bound shrunk by one, and a
rotated load's root replaced by the unrotated word. A fourth runs two
concrete hosts under a declaration that leaves a register arbitrary, and a
row that claims a value for that register is caught. The admissibility
fixes have the regression tests named above; each was checked to fail with
its fix reverted.

One independent read-only reviewer made three passes; the record is in the
archive (`review.md`). The first found eight items. Seven are fixed:

- a bounded range subtracted from a pointer kept its index direction, so the
  published place excluded the real address;
- the borrow of a subtract-with-borrow was not applied to a bounded range;
- "never returns" was exported for a wrapper whose callee could leave by a
  jump of its own, which pruned a reachable store in the caller;
- live inspection admitted declarations on an ABI whose return pops the
  stack, although indexing refused them;
- the SAT path projection treated a havoc value as exact;
- a sum on each way in also tried ways the value analysis had ruled out,
  and gave up;
- the header check ran for live inspection, which writes no header.

The eighth is declined and listed below: a cause that arrives at a join
without changing any origin does not revisit the join. The second pass
confirmed the fixes and found three more, all fixed: the inductive check
still proved through a havoc value; an edge leaving a call that never
returns still fed the sums and origins at a join; and the header check
reserved space for a view name it already knew. The third pass found no
defect. One regression test was added after it, with no change to code
outside tests. The reviewer traced the code and ran no test.

### Limitations

- Declarations are assumptions, checked against nothing. A declared
  absolute range becomes one region per byte, so a wide range can push a
  caller past the region limit, as `SoftReset`'s 512 bytes do. A
  declaration cannot say that a function touches device registers.
- Origins stop at four places per value and three loads. A bounded range
  holds at most 64 KiB and steps by one byte or by a constant factor of an
  index. The slot of a word loaded from a bounded range keeps no bound. A
  relation between an index and the branch that selects its table is not
  kept, so a range can be wider than the array (`GetFlagPointer`). List
  walks have no place (`AllocInternal`).
- The anchor of an unbounded sequence is not canonical. It names the same
  addresses wherever it sits, but reports show it as the base.
- Unknown causes are explanations. A cause that reaches a join without
  changing any origin is not propagated, so a row can name fewer causes than
  reach it. Consumers are counted by reachability over recorded direct
  calls, not by proof that a given call imports the effect.
- "Never returns" requires that the function takes no call continuation at
  all. A wrapper that calls an ordinary function and then a reset is not
  recognized.
- The may-depend pass sees a remainder only through a callee's exported
  remainder. Planning of entry constants still cannot tell a register the
  call leaves from the entry value.
- Register promotion's synthetic entry read can add an input on a path that
  is infeasible; see above.
- Remainders come from `urem` only. A division routine is recognized only
  when declared, not proved from its body.
- `diff` decides what two snapshots can be compared on by schema version
  alone. The indirect-site ABI conditions arrived with V5, so a V5 snapshot
  written before them cannot be told from a later one.

## Round 14: where a pointer may be, two loads deep, and what a project declares

Rust freeze `9ea1b052af7796b8184ff6c84bbf131844942419`. Full workspace
Clippy (`--locked --workspace --all-targets -- -D warnings`) passed. Unfiltered
`cargo test --locked --workspace`: **1,329 passed, 0 failed, 28 ignored**. Lean and Z3 gates
(including the rewrite rules and the translation cases), native x86
(87,147 compared cases), MIPS QEMU (706), the two external
`emerald-save` tests, the real receipt and `rewrite_corpus` passed separately.
No new unsafe site or Lean proof escape, and no line added under
`crates/*/src` names a symbol or address of a measured image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls; the interprocedural fuzzer also ran 4,096 cases at each of
four more seeds. The release CLI smoke gate passed **64/64**. Each default
index, and each index built with the declared contracts below, was built twice
and was byte-identical both times. [PROFILE.md §16](PROFILE.md#16-round-14-frozen-whole-image-measurements)
has the gate commands, wall/RSS, query latencies and the checksum-verified
evidence archive. The sibling `sat_solver` checkout these gates built against
is still one documentation-only commit past the revision in `sat_solver.rev`.

Round 13 left four gaps. A returned pointer that may be null exported no
place. A load through a pointer that was itself loaded through an argument
had no region. Every instruction the lifter does not model made the
functions above it opaque. A remainder by a value the caller passes bounded
nothing. This round closes the first two under the generic contracts. For the
other two it adds an opt-in, labeled project declaration. Three smaller items
came first.

**A brief shows its own module.** A brief with `--project` printed every
human entry of the manifest; for the SM64 boot project that was 116,548 bytes
of stdout for one function. It now lists the project facts about the analyzed
module and names how many it leaves out (`--verbose` lists them all): 1,745
bytes for the same brief.

**`custom-ir diff --summary`.** It prints totals only: for each flag, the rows
of each snapshot that have it and the matched rows that gained or lost it; per
kind of fact (return values, origins, remainders, known-caller arguments,
local and `via_call` touches, indirect sites, failures, register interface,
scope of facts), the rows that changed and the items added or removed; the
`via_call` witness totals; and, with `--top N`, the most changed functions.
`--format json` emits `custom-ir-index-diff-summary-v1`. The full diff now
also compares effect flags. It never did before, so a row that gained
`unknown-read` was not reported as changed. The full diff also compares
return origins and remainders (format `custom-ir-index-diff-v3`), prints the
header contracts only one snapshot states, and does not compare a flag that
one snapshot's schema cannot record.

**Entry constants that decide nothing are skipped.** A requested entry
constant refines a callee summary only where its value reaches a branch
condition or a selector the callee forwards. A may-depend pass now decides
that once per function. Memory flow counts only through private spill
reloads. No constant of a register the pass rules out is analyzed. The Emerald
index is byte-identical to one built without the pass, and the
abstract-analysis phase went from 21.8 s to 17.7 s.

**A place that may be one of a few.** The effect analysis kept one location
per value; a join of two different bases gave up. A value now holds a set of
up to four places, null among them as an ordinary member. A forward join keeps
the places of its predecessors apart. A back edge, or a set that would grow
past four, joins the places of each root into one unbounded sequence, as
round 13's progressions did, or gives up. On the branch where a test proves a
value nonzero, the null member is dropped, and so is any constant the value
analysis excludes there. An access through such a value gets one region per
place. A caller rebases each place a callee returns onto what it passed.
`GetSubstruct` now returns one of null and an element of the box structure
(stride 12 from its argument).

**Two loads deep.** A word loaded through an entry register, through a word
read from a constant cell, or from a cell of a constant table is now a root of
its own (`LoadedFrom`): "what that load left", two loads deep and no deeper.
A caller moves the slot of such a root onto what it passes. If it passes a
constant object, the access becomes the existing pointer-cell form and gets a
`via_call` witness; that rebasing requires the cell to be aligned. Two details
the handoff did not anticipate were needed on GBA. An ARMv4 word load from a
register-relative address is followed by a rotation by `(address & 3) * 8`,
which the lifter emits as separate operations; the root passes through that
rotation unchanged, because it names what the load left. And a right shift of
a multiple of a power of two keeps the rest of the factor, so `(i << 16) >> 14`
still steps through a table (`Overworld_GetMapHeaderByGroupAndId` loses its
unknown read).

**Return origins and remainders in the index (schema V8).** A row now records,
per result register, the places the returned address is at every modeled
return. Each place is null, a constant address or an element of a table from
one, the function's entry value of a register, the word loaded from a cell, or
the word loaded through a cell described the same way. A load records its
width. A register that only ever returns constants keeps just its return
values, since those already say everything; round 14's first build listed
4,771 origins on Emerald, 3,133 of them booleans and small counts. A row also
records a result that is an unsigned remainder by the entry value of another
register. Any analyzed body yields this, where the result is a `urem` by an
untouched entry register. At a call whose divisor is proved nonzero, the
caller learns `[0, divisor - 1]`; `urem x, 0` is `x`, so a divisor that may be
zero bounds nothing. `query --function` shows both, `--stats` counts them, and
`diff` compares them.

**What a project declares.** Under the new manifest contract
`declared-callee-contracts`, a project declares in `facts/contracts.jsonl`
what a function does:

- the registers it reads, may write and must write (every other register,
  the stack pointer included, comes back as passed);
- the memory it may read and write: none, unknown, or up to 16 byte ranges
  relative to a register, absolute ranges, or a walk from a register;
- bounds on what it returns: `max`, or a remainder by an entry register.

The index analyzes a body generated from that declaration in place of the
lifted one; it is plain L1 that the existing analyses treat like any other.
Nothing checks a declaration against the image. Every row whose facts cross
a call to a declared body is marked `declared-contract` (`FunctionSummary`
`declared`, `declared_here` on the body's own row, `declared_callers` on
known-caller evidence observed in such rows). The marks also reach:

- summaries selected for an entry constant, since their callers still use
  the generic return values;
- indirect-call candidates joined from a store, an argument value or a table
  base that such a row produced;
- every view that prints those facts.

The header states the contract and, per declared body, its entry and the
evidence label the project gives. A snapshot with a mark but without that
contract is rejected. The default index is unaffected; a project without
the contract cannot load such a file.

Measured, with project files kept only in the evidence archive:

- **Emerald.** 15 GBA BIOS call wrappers (the SWI instruction the lifter does
  not model) are declared from the published BIOS calling convention: CpuSet,
  CpuFastSet, the four decompressors, the two affine setups, ArcTan2, Div,
  Sqrt, RegisterRamReset, MultiBoot, VBlankIntrWait, SoundGetJumpList. The
  runtime routine `__umodsi3` is declared as a remainder by `r1`. SoftReset
  (it does not return) and `RunScriptCommand` (an SWI in the middle of a
  body) are left undeclared.
- **SM64.** 12 bodies are declared from their own disassembly: seven COP0
  accessors, four cache-maintenance loops, and the thread-yield routine,
  whose memory effects are declared unknown. The dispatcher (`eret`) and four
  TLB helpers are left undeclared.

### Whole-image counts against round 13

| Emerald | R13 | R14 default | R14 declared |
|---|---:|---:|---:|
| Functions with unknown reads / writes | 9,898 / 8,953 | 8,478 / 7,888 | 7,270 / 7,066 |
| Same, among functions with closed control | 5,048 / 4,103 of 11,047 | 3,628 / 3,038 of 11,047 | 2,422 / 2,218 of 11,064 |
| `via_call` reads / writes | 36,496 / 18,655 | 56,724 / 21,401 | 65,606 / 25,470 |
| Rows whose `via_call` witnesses were truncated | 0 | 6 | 10 |
| Rows marked `unmodeled-instruction` | 4,081 | 4,081 | 86 |
| Functions with return origins / registers / places | – | 1,573 / 1,638 / 2,294 | 1,707 / 1,772 / 2,471 |
| Functions with a remainder return | – | 0 | 1 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 5,600 / 16 / 5,692 |
| Index bytes | 3,381,973 | 3,641,478 | 3,848,630 |

| SM64 (default boot project) | R13 | R14 default | R14 declared |
|---|---:|---:|---:|
| Functions with unknown reads / writes | 1,696 / 1,626 | 1,633 / 1,580 | 1,619 / 1,573 |
| Same, among analyzed functions with closed control | 375 / 305 of 1,018 | 312 / 259 of 1,018 | 298 / 252 of 1,030 |
| `via_call` reads / writes | 701 / 413 | 859 / 546 | 859 / 546 |
| Rows marked `unmodeled-instruction` | 475 | 475 | 430 |
| Functions with return origins / registers / places | – | 69 / 76 / 96 | 69 / 76 / 96 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 464 / 12 / 586 |
| Index bytes | 485,735 | 491,269 | 499,068 |

`diff --summary` from round 13 to the default index: 3,058 of 15,913 Emerald rows
changed; 1,420 lost their unknown read and 1,065 their unknown write, and none
gained either. On SM64, 63 lost their unknown read and 46 their unknown write.
Emerald `via_call` witnesses grew from 55,151 to 78,125, in 1,190 rows: a
callee access that now has a region is listed at the caller, where round 13
only flagged it. The growth was not split by kind of place. Six rows hit the
witness budget and say so (`via_call-truncated`); none did in round 13.

Individual functions, Emerald default: `CalculateBoxMonChecksum` keeps its
unknown read, and the handoff's premise for it was wrong. It does not
null-check what `GetSubstruct` returns: it walks the returned pointer by two
bytes per step. The null member therefore becomes a progression from address
zero, and the access has no region. What removes it is the remainder:
`GetSubstruct` switches on `personality % 24`. With `__umodsi3` declared as a
remainder by `r1`, the fall-through of that switch is infeasible. The summary
for the constant substructure each caller passes then returns no null; the
generic summary, for an unknown substructure, still does. In the declared
index `CalculateBoxMonChecksum` and `LoadPalette` have no flag;
`GetNatureFromPersonality` returns `[0, 24]`. `GetBoxMonData2` keeps an
unknown read for other reasons. `SetSpriteSheetFrameTileNum` reads three loads
deep (`*(*(sprite + 8) + 4i) + 4j`), past the cap. `FlagGet` keeps its unknown
read: `GetFlagPointer` returns a byte of an array indexed by `id >> 3`, an
element without a step, which no place describes. `AllocInternal` walks a heap
list.

On SM64 the declarations remove the unmodeled mark from 45 rows; 15 rows lose
an unknown read and one gains one. The 430 rows still marked reach the
dispatcher or a TLB helper. Those below the declared thread yield have the
unknown memory it was declared with.

A declaration can also add a flag. In the Emerald declared index, two rows
gain an unknown read and four an unknown write. MultiBoot, RegisterRamReset
and VBlankIntrWait are declared with unknown memory, where the lifted body
stopped at its trap. `MultiMove_MoveMons` gains an unknown write below a
declared body; that was not attributed further. On SM64 the thread yield
gains both flags, for the same reason. A declared body havocs what it may
write by reading input, so 5,392 Emerald rows and 44 SM64 rows also gain
`read-input`.

### Fuzzing, controls and review

The interprocedural fuzzer adds leaves that return null or a field address
by their scalar, a word two loads deep, or a remainder by their scalar.
Wrappers use a returned address behind a null check. Some modules hold a host
call: the indexer analyzes it as a generated contract's body while code that
keeps the contract runs. Every published return place and remainder is now
held against the run. A place is reconstructed from the row's wire form, and
a word two loads deep counts only when its first load came before the second.
At 256 cases at the canonical seed, the indexer's rows covered 52,111
executed accesses: 2,540 by a word two loads deep, 2,159 resting on a declared
body, and 2,560 flagged unknown. The runs held 10,239 published return
origins (460 of them null), 271 published remainders and 587 returns from a
declared host body in 33 modules. Mode-fixed leaves became
twice as frequent, so the canonical seed still reaches every rare check.

New controls, each catching a summary or a host that is wrong:

- a null check that kept null and dropped the field it had to keep (caught
  at the wrapper's store), and an origin list without null (caught at the
  leaf's null return);
- a store two loads deep rebased onto another slot, another field or another
  root;
- an origin set that lost one of its four places; past four, the places of
  each root join into one sequence, which the runs confirm;
- host code that breaks its declared contract: a kept register written, the
  stack pointer moved (caught at the wrapper's store below it), a global
  written, the return bound exceeded;
- the oracle itself: a word two loads deep whose "first" load came after it.

Two existing control tests asserted round 13's contract and were updated: a
store through a word loaded through the argument, and a leaf that returns
one of two places. Both are now placed rather than unknown. The new return
place oracle catches three existing mutants before the store check does. The
controls still assert the store check with the rows' origins removed.

One independent read-only review of the round found two blockers and five
further items, all fixed:

- a summary selected for an entry constant dropped the declaration mark
  although its callers use the generic return values (regression fails
  without the fix);
- briefs and `--callers` showed facts resting on a declared body without
  saying so;
- indirect-call candidates joined from declared rows carried no mark;
- return places did not record the width of a loaded root;
- the summary counted a flag an older schema cannot record as gained;
- the summary did not count changes of fact scope;
- the fuzz oracle matched nested loads out of order.

A second pass found that sites a declared row resolved itself were still
unmarked, and that sourced indirect edges dropped the site's condition. Both
are fixed. The pass also asked for per-value rather than per-register
provenance and a bound on declaration evidence; both are done. A third pass
found no blocker. It left two reporting refinements, listed below. The
reviews traced the code; they ran no test.

### Limitations

- Declarations are assumptions. The 15 BIOS contracts follow the published
  calling convention, not a BIOS image. A declaration cannot say a function
  does not return, or that it touches device registers.
- Origins stop at four places per value and two loads. Byte arrays indexed
  without a step (`FlagGet`), three-load chains and list walks have no place.
- A row's `declared-contract` mark says that some fact in it rests on a
  declaration, not which. An indirect site's condition covers all of its
  candidates even when only one came from a declared row. `diff` compares
  the site condition also against a round 13 snapshot, which cannot record it.
- The fuzzer runs GBA word loads at aligned addresses only, so the rotation
  pass-through has no dynamic check; it rests on the rule tests and on review.
- Declared bodies apply to index builds. `inspect` and `n64` reports of a
  single function analyze the lifted body and show its unmodeled instruction.
- Declaration evidence is limited to 1 KiB per declaration and a project to
  4,096 declarations. A project whose annotations already come close to the
  16 MiB record limit can still fail when the index header is written, after
  the analysis rather than before it.
- Remainders come from `urem` only. A division routine is recognized only
  when declared, not proved from its body.

## Round 13: pointers that move, constants that select, and what a call hands back

Rust freeze `95b41988557dd8a99b2304e9cf9ab059a3f65d0d`. Full workspace
Clippy (`--locked --workspace --all-targets -- -D warnings`) passed. Unfiltered
`cargo test --locked --workspace`: **1,309 passed, 0 failed, 28 ignored**. Lean and Z3 gates
(including the rewrite rules and 17 translation cases), native x86
(87,147 compared cases), MIPS QEMU (706), the two external
`emerald-save` tests, the real receipt and `rewrite_corpus` passed separately.
No new unsafe site or Lean proof escape, and no line added under
`crates/*/src` names a symbol or address of a measured image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls. The release CLI smoke gate passed **58/58**. The full
Emerald index has 15,913 functions and zero failures; a second build of each
index was byte-identical. [PROFILE.md §15](PROFILE.md#15-round-13-frozen-whole-image-measurements)
has the gate commands, wall/RSS, the query latencies and the checksum-verified
evidence archive. The sibling `sat_solver` checkout these gates built against
is still one documentation-only commit past the revision in `sat_solver.rev`.

Round 12 left three kinds of access without a region: one through a pointer a
loop advances, one a callee makes only for other callers' selectors, and one
through a pointer a callee returned. This round gives each a region where a
proof exists, and says under which contract each proof holds.

**A pointer a loop advances.** Two changes. Promotion to block parameters
used to give up on a register that a loop reads before any block has written
it, because no definition reaches the loop header from the entry. It now
reads such a register once at entry and carries the value as a block
parameter. The read is added only for a register some block observes, with a
used result, on a path that has not written it, so the function gains no
register input it did not have; a read that later cleanup leaves unused is
removed again, and above the row budget the function keeps its previous form.
The effect analysis then joins the values a register or block parameter takes
around a loop instead of discarding them. Its locations were exact
displacements from a base; they are now *progressions*: a base, a
displacement and a step, meaning every value the name can hold is
`base + displacement + k·step` for some integer `k`, in the stated address
arithmetic. Two exact displacements from one base join to the progression
through both; scaling by a constant, sums and differences with constants or
other progressions, truncation, sign extension and `select` have their own
rules; a join that changes a location more than four times at one block entry
gives it up. An access through a progression is a strided region with **no
index bound**: a statement about provenance (it touches some element of that
sequence), not about extent. Where the value analysis instead confines an
address to a short range above a constant, with whatever low bits it knows,
the access gets the elements of that range; that is how a signed or masked
selector into a table is placed without an index of its own. The thresholds
there (the range shorter than its own start and than 1/256 of the address
space) decide whether the range is worth calling an object; they are not
soundness conditions.

A callee's indexed region now composes with an element argument: the two index
terms step by their greatest common divisor, and the result keeps a bound only
when both are bounded and have the same signed step, which it keeps. These
facts rest on the contracts the generic effects already had. The lattice
operations are tested exhaustively against an enumerated model at small
widths, and those tests were checked by mutating the operations.

**A constant that selects.** A function that switches on an argument used to
give every caller the union of its arms: `GetMonData2` alone stood for 30,988
`via_call` witnesses, most of them fields a given caller never touches, and a
stale constant in an unused argument register produced witnesses at address
zero. The indexer already planned, per callee, the entry constants its known
callers pass (the type specialization of round 6 uses them). For each such
constant it now also summarizes the effects of *the part of the body that
constant reaches*, and a caller uses that summary only at a call site where
its own canonical analysis proves the register holds that constant. A branch
is removed only where the value analysis proves the constant decides it;
every other branch keeps both arms. No such summary is built for a body that
reaches an unresolved transfer, an unmodeled instruction or a call inside its
own recursive region, and at most 128 are kept per function.

There are two strengths, and the index keeps them apart:

- **Proved under the generic contracts.** The selector reaches its branch in
  registers. The summary is a fact about activations entered with that
  constant, under the same contracts as every other effect summary.
- **Conditional on the private-stack value contract.** Compilers usually
  spill a selector to the frame across the calls that precede the switch
  (`GetBoxMonData2` does). Following it there needs the assumption that a
  proved private frame slot returns what was stored in it, which is the
  opt-in `--index-private-stack-values` contract the Emerald index is already
  built under for its type evidence. A summary made this way narrows **memory
  effects only** (regions, the unknown and device flags, `via_call`
  witnesses); every register fact, the control-transfer flags and the return
  places are those of the generic summary. It is marked, the mark propagates
  to every summary that uses it, and the row carries it as
  `effects.guarded` (shown as `guarded-effects`, on each `via_call` witness
  of such a row in the global queries, and counted by `--stats`). This is
  index schema V7; a row with the mark is rejected in a snapshot whose header
  does not declare the contract. Without the option, as in the SM64 build,
  no summary is conditional.

On Emerald 6,449 such summaries are built and 1,491 of 15,913
rows are marked. `GetMonData2`'s witnesses fall to 14,867, the index is
smaller than round 12's although it describes more, and a caller such as
`ScriptGetPartyMonSpecies` lists 22 callee fields, all in the party
structure, where it listed 49 (round 12) including the string copies of
other selectors. An existing test asserted the opposite contract for the
round 6 dispatcher fixture (types may specialize, effects must not); it now
asserts that a proved selector sees the reached arm, and that an unproved or
unresolved one sees the whole callee.

**What a call hands back.** A function whose returning paths are closed, are
not fixed to a link mode, reach no unmodeled instruction, and whose every
indirect exit its own frame recognizes as a return, exports for each ABI
result register the location that register holds at every modeled return:
the join, by the rules above, over all of them, and never an address in its
own frame. A caller in a later region places it in its own state at the call,
so an access through a returned pointer has a region. A callee in the same
recursive region has no finished summary and exports nothing. These are
proofs under the generic contracts; summaries for an entry constant keep what
their part of the body proves, except the conditional ones, which keep the
generic places.

Between two builds that differ in this, 212 Emerald rows lost their unknown
read and 120 their unknown write. What it does not reach is the most common
case in Emerald: a function that
returns *null or* a pointer. `GetSubstruct` initializes its result to null and
assigns one of four element addresses in the 24 arms of a switch on
`personality % 24`; the path around the switch is infeasible only because a
remainder by 24 is below 24, which the value analysis does not know of a
library division routine. Its callers' unknown accesses
(`CalculateBoxMonChecksum`, `GetBoxMonData2`, about a thousand functions
above them) therefore remain.

**An unmodeled instruction may have moved the stack pointer.** Round 12
stopped carrying register facts across a call that reaches an instruction the
lifter does not model, but the effect summary still placed a frame-slot
access after such a call at the offset frame recovery recorded, which assumes
the stack pointer came back. The extended fuzzer (below) made that
instruction move the stack pointer, and the first run of the control caught
it. Blocks reachable past such a call no longer get a frame region from that
fallback. On Emerald this is a cost: functions that call a BIOS wrapper
(`CpuSet`, `CpuFastSet`, `LZ77UnCompWram`) and then reload saved registers
now have an unknown read. Between two builds that differ in this and in a
cutoff for registers whose constants select nothing, 167 rows gained an
unknown read and 10 an unknown write. Modeling the BIOS calls would remove
both the mark and this cost.

### Confirmed defects fixed first

- `brief` and the dossier treated any trap as an unknown register and memory
  effect. A trap that ends the modeled execution is neither; an instruction
  the lifter did not model is, and is now named. Review then found the
  converse: a trap notification the code runs on from, in another block or
  later in its own, is a handler nothing analyzed, and stays opaque.
- The N64 driver built its limits by hand and so kept a lower block limit
  than every other entry point; it now takes the defaults (4,096 blocks).
- `custom-ir diff` did not compare return values, their link mode or
  known-caller argument evidence (format `custom-ir-index-diff-v2`). It does
  not compare them against a snapshot whose schema predates them, and says
  so, instead of reporting each as added.
- Query output: singular and plural counts, a separator in the lookup line,
  hexadecimal outer offsets of sign-extended sums, and a hint when
  `--function` is given to `inspect` without an index.

### Whole-image counts against round 12

| Emerald | R12 | R13 |
|---|---:|---:|
| Functions with unknown reads / writes | 10,952 / 10,620 | 9,898 / 8,953 |
| Same, among functions with closed control | 6,098 / 5,766 of 11,043 | 5,048 / 4,103 of 11,047 |
| `via_call` reads / writes | 64,513 / 16,619 | 36,496 / 18,655 |
| `via_call` witnesses whose first callee is `GetMonData2` | 30,988 | 14,867 |
| Rows marked `guarded-effects` | – | 1,491 |
| Index bytes | 3,605,501 | 3,381,973 |

| SM64 (default boot project) | R12 | R13 |
|---|---:|---:|
| Functions with unknown reads / writes | 1,732 / 1,652 | 1,696 / 1,626 |
| Same, among analyzed functions with closed control | 394 / 314 of 1,002 | 375 / 305 of 1,018 |
| `via_call` reads / writes | 722 / 640 | 701 / 413 |
| Unresolved functions | 1,354 | 1,338 |
| Index bytes | 479,067 | 485,735 |

The SM64 build does not opt in to the private-stack contract, so none of its
rows is conditional. One reason its unknown counts move less: a loop that
walks a pointer held in a register as a sign-extended word starts from a
native 64-bit entry register and continues with a sum made in the 32-bit
word, and locations of different arithmetic do not join. Loops over a loaded
word do. Its rows also hold more code than round 12's (155,617 blocks, 7,090
proved direct calls and 328 indirect sites, against 147,444, 6,894 and 305),
with the same 55 failures: discovery runs on the promoted form and so
resolves more of it. That was not attributed further.

Individual functions, Emerald: `StringCopy`, `StringLength` and
`RequestDma3Copy` had an unknown read (the last also an unknown write) and
now have no flag. `CopyPlayerPartyMonToBattleData` lists 753 `via_call`
witnesses where it listed 1,278. `VarGet`, `FlagGet` and `VarSet` keep their
unknown access: `GetVarPointer` returns null, a pointer into the save block
or a word loaded from a table. `memcpy` is unchanged (its computed jumps are
unresolved). SM64 `0x80327d58`: the row and the live brief now agree on
`unknown-read, trap`; round 12's brief added unknown registers and writes
for the trap.

### Fuzzing, controls and review

The interprocedural fuzzer generates, besides the round 12 leaves, leaves
that walk a pointer in one or two counted loops (from the argument, a row or
a loaded pointer, by different steps, or as a wrapping cursor), leaves that
select one of three arms by a scalar (directly, or after a range check and a
round trip through a frame slot), leaves that return a field address or an
element address per arm, wrappers that access memory through what the leaf
returned, callers that set the link register (mostly to the mode a
mode-fixed return comes back in, sometimes to the other), and leaves whose
return is fixed to a link mode. An unmodeled instruction now also rewrites
bytes of the generated objects and moves the stack pointer by two pages.

Every activation is held, as before, against the module analysis's summary,
and now also against **the effect summary the indexer recorded the function's
row from**, taken from the real pipeline through an audit hook
(`whole::build_audited`), with and without the private-stack contract. That
is the oracle that sees promotion, the summaries per entry constant and the
returned places, none of which exist when four functions are summarized as
one region. An analyzed row without such a summary, or a failed row, is an
error. At 256 cases: the indexer's summaries covered 48,617 executed accesses (1,400 of
them under a conditional summary, 5,884 callee accesses by an unbounded
element) and flagged 6,873 unknown; 92 of the modules had summaries for
entry constants; 2,266 accesses of a function's own went through an entry
register it walks; 160 returns were fixed to a link mode.

Mutant controls, each a module executed against summaries computed for
another:

- a caller that passes another selector than its pruned summary was computed
  for (caught through the indexer's summary, with the argument evidence and
  return facts that would also catch it removed), for the direct and the
  spilled selector, with and without the contract; an unproved selector must
  keep both arms, and does; the spilled selector prunes only under the
  contract and marks the rows that use it;
- a walk by another step, a second store per element and a second stage,
  each against the analysis's and against the indexer's summaries;
- a returned field moved, and a second return value on one path (whose own
  summary must place nothing);
- a frame region kept across a call into an unmodeled instruction;
- a summary that denies a returning path, also above a mode-fixed return.

Three defects surfaced while extending the fuzzer and were fixed: the frame
region above; an index validation failure when a call site's place (a
returned constant) and its own value bound exclude each other, which happens
exactly at a site no run reaches; and, in the harness, the treatment of a
summary without a proved returning path above a mode-fixed return.

One independent read-only review of the whole round, then a pass by the same
reviewer over each later Rust commit. The first pass found two soundness defects, both in code of
this round and both fixed with a regression that fails without the fix:
composing two bounded *descending* strides reversed their direction, and a
returned place was exported from the returns the frame recognizes although
the closure proof can accept one more. It also found the unused entry read
that a later-decided branch leaves behind, the resumable trap, the missing
conditional label on global witness queries, the diff against an older
schema, and two weaknesses of the fuzz oracle; the second pass found the trap
followed inside its own block, the per-oracle excuse for mode-fixed returns
and the entry read surviving `optimize`. The third pass found nothing further and
accepted as documented the two items it leaves open, which are listed under
limitations (the presentation views and the rewritten older snapshot). A
last pass confirmed that the final commit changes only the help text of
`--index-private-stack-values`, which had still said the option concerns
type evidence alone. The reviews traced the code; they ran no test.

### Limitations

- A progression has no bound. Rows list the flags and the `via_call`
  witnesses; a local access placed by a progression or a returned place
  removes the unknown flag but is not itself listed as an access.
- Locations of different address arithmetic do not join (the SM64 register
  loops above), and a pointer advanced by a non-constant amount has none.
- A function that returns null or a pointer exports no place; neither does
  one in the caller's own recursive region. Loads through a pointer that was
  itself loaded through an argument are not followed further than before.
- Summaries per entry constant exist only for single-register constants the
  planner requested, where the constant removes a branch; a register whose
  first eight requested constants remove none is not tried further.
- A row's `guarded-effects` mark says that some memory effect in it is
  conditional, not which one.
- The presentation views (`--view guided|clean`) saturate an already
  canonical function without knowing which entry reads promotion added, so
  one that saturation leaves unused can remain there, and a brief or dossier
  of such a view then lists that register as read. The index and its
  summaries use canonical L1.
- Writing an index always produces the current schema, so a copy of an
  older snapshot no longer tells `diff` which facts the original could not
  hold. No command rewrites a snapshot.
- `can_return` is not aware of link modes: above a call that matches a
  mode-fixed callee the caller exports no must-write set.

## Round 12: what a call returns, what it is handed, and what follows it

Rust freeze `7ece3d0075220a86ea5df17c140e4deeecbe793f`. Full workspace
Clippy (`--locked --workspace --all-targets -- -D warnings`) passed.
Unfiltered `cargo test --locked --workspace`: **1,280 passed, 0 failed,
28 ignored**. Lean and Z3 gates (including the rewrite rules and 17
translation cases), native x86 (87,147 compared cases), MIPS QEMU (706),
the two external `emerald-save` tests, the real receipt and `rewrite_corpus`
passed separately. No new unsafe site or Lean proof escape, and no line added
under `crates/*/src` names a symbol or address of a measured image.

All three external fuzzers ran 256 cases at seed `0xdee95eed` with their
mutant controls. The release CLI smoke gate passed **51/51**. The full
Emerald index has 15,913 functions and zero failures; a second build of each
index was byte-identical. [PROFILE.md §14](PROFILE.md#14-round-12-frozen-whole-image-measurements)
has the gate commands, wall/RSS, the query latencies and the checksum-verified
evidence archive.

Summaries now move across calls in both directions. Each direction has its own
strength of claim, and the outputs keep them apart.

**Up: what a callee proves at its returns.** A function exports the value
analysis's bounds on its registers at every modeled return (`ReturnValues`),
and a caller's continuation takes them: for a register the callee may write
they replace the caller's knowledge, and for one it keeps they are met with it.
The export exists only when the callee's interface is closed: every reachable
exit is a return, a recognized machine return, a matching mode-fixed return, an
architectural trap or proved dead. An unresolved transfer, an open nested call
or an instruction the lifter did not model anywhere below withholds everything.
A summary closed only under a link-mode bit applies only at a call whose link
write establishes that bit. Guarded (specialized) bodies export nothing, the
stack pointer and program counter are never exported, and a member of a
recursive region never uses a summary that is not finished. These are facts of
the same frame and value analyses as the existing preserved-register proofs,
under the same contracts; they are not ABI assumptions.

On Emerald 8,794 functions export 30,035 register facts (43 of those functions
only under a link mode); the SM64 boot view has 860 and 6,276. `Random` returns
`r0` in `[0, 0xffff]`. A callee-bounded index now reaches the table and
code-pointer analyses, which is where the seven additional closed indirect
sites and 35 additional proved table edges on Emerald come from.

**Down: a callee's footprint, placed at what the caller passed.** A region
relative to a callee's entry register is rebased at each call onto the caller's
value in that register: an offset from the caller's own entry register, a
global address, an element of a strided global sequence, or a word loaded from
a constant cell. The last is a new symbolic base, `Loaded(cell)`: *a
pointer-width word read from this cell at some point during the activation*.
It names no address and says nothing about two loads being equal, so nothing
treats two such bases as the same or as disjoint. O32 sums made in the 32-bit
word and sign-extended keep that arithmetic through the rebase. A strided
argument composes only with an unindexed callee region; anything that does not
rebase exactly sets the unknown-read or unknown-write flag as before.

`via_call` witnesses were limited to native fields of pointer cells. They now
also carry direct global bytes, strided global elements and sign-extended word
coordinates (index schema V6), so `--who-touches` and `--global-struct` see a
callee's accesses to a global its caller named. A witness places a callee
operation at whatever the register holds at the call. It does not show that
the register is a real argument or that the operation runs for this caller.

**Sideways: what known callers hold at their call sites.** For each input
register of a function the index records how many reachable known direct call
sites were seen, the join of the value analysis's bounds there, up to 16
distinct constants and up to 8 origins of non-constant values (a loaded word, a
caller's entry register plus an offset, a distance from the caller's entry
stack pointer, an element). This is printed as *known-caller arguments (among
known direct callers only)*, with *unknown callers possible* wherever the
function has them, and it says when known call sites are left out. It is
evidence about those sites. Nothing reads it back: no callee summary, effect
flag, site completeness or caller-dead claim depends on it, and an owned test
builds the same callee with and without its callers and compares everything
proved about it. A constant at every known site does not close a computed call
in the callee.

Round 10 found the same thing at one SM64 site through the indirect-call
analysis: the dispatcher at `0x802a3e30` indexes a table its callers pass. The
general evidence now prints it for that function as for any other: seven known
call sites, each with a different constant in `$a0`, two of them `0x803303e8`
and `0x80330408`, the tables the machine contracts of rounds 10 and 11 name.

**Two queries over the stored call graph.** `query INDEX --transitive-effects
FUNC` walks proved direct calls between analyzed bodies and reports the
subtree, every transfer it did not follow (unanalyzed targets, indirect sites
by completeness, unproved candidates), where device, barrier, trap and input
effects enter, and the globals, pointer-cell pointees and tables touched by the
function itself or only below it. The function's own flags are the proved
summary; the listed accesses are recorded sites and are complete only where no
unknown flag is set. `--call-paths FROM TO` lists the shortest chains of proved
direct calls with the call sites of each hop; *no path* is stated not to be a
proof of unreachability. `--max-depth N` bounds both. Neither relifts anything:
fresh-process time on the Emerald index is 0.19 to 0.20 s (0.24 s for
`--stats`), after the index reader was changed to frame lines sequentially
under the existing limits and parse each batch on several threads.

### Whole-image counts against round 11

The middle column is this round's analysis before the correction described
below (commit `41f49f9`); it is the like-for-like comparison with round 11.

| Emerald, 15,913 functions | R11 | R12 before correction | R12 frozen |
|---|---:|---:|---:|
| Functions with unknown reads | 11,727 | 10,600 | 10,952 |
| Functions with unknown writes | 10,910 | 10,170 | 10,620 |
| Same, among 11,043 with closed control (reads / writes) | 6,871 / 6,054 | 5,746 / 5,316 | 6,098 / 5,766 |
| `via_call` witnesses (reads / writes) | 4,488 / 1,682 | 67,046 / 17,043 | 64,513 / 16,619 |
| Local observations: direct / pointer-cell / strided | 38,588 / 17,822 / 27,614 | 38,601 / 17,825 / 27,620 | 37,160 / 17,057 / 26,693 |
| Indirect sites closed / partially evidenced / open | 700 / 323 / 847 | 707 / 316 / 847 | 707 / 315 / 848 |
| Proved table edges | 65 | 100 | 100 |
| Functions exporting return values | – | 8,794 | 8,794 |

| SM64, 2,301 analyzed roots | R11 | R12 before correction | R12 frozen |
|---|---:|---:|---:|
| Functions with unknown reads / writes (55 failed rows included) | 1,941 / 1,876 | 1,717 / 1,648 | 1,732 / 1,652 |
| Same, among 1,002 with closed control | 603 / 538 | 379 / 310 | 394 / 314 |
| `via_call` witnesses (reads / writes) | 183 / 86 | 722 / 640 | 722 / 640 |
| Pointer-cell observations | 5,729 | 5,729 | 5,708 |
| Functions exporting return values | – | 860 | 860 |

Closed control means no unresolved local transfer, unresolved indirect transfer
or unknown call; about 4,870 Emerald functions have open control and stay
unknown for that reason alone. The witness counts grew mostly because one
callee operation is now placed at every caller that names its object, up to
eight direct hops away. They are capped per function and per export, no
function hit a cap, and they are witnesses, not an inventory of effects.

### Instructions the lifter does not model

The first review pass showed that the new return values could be exported over
an arm ending in `trap_exit[unimplemented]`, the lifter's placeholder for an
instruction it cannot translate. The IR stops there; the machine does not.
Following that through showed the older analyses had the same reading: a body
that is only such a placeholder, which is what the 15 GBA BIOS call wrappers
are, had no returning path, so its write set was empty and every register was
proved kept across a call to it, `r0` across `Div` included.

The frozen analysis marks a function when its body or any body it calls holds a
placeholder. A marked function exports no return values, no register is proved
kept across a call to it (the stack pointer included), its row lists no
preserved register, and a caller whose own body holds a placeholder withholds
caller-dead claims for its callees. Registers still flow through such a call as
inputs and outputs on the modeled paths. The row carries the mark, and whether
the instruction is in the body itself; the text says it is presence in analyzed
code, not a proof that it executes.

Emerald has 17 such bodies (15 BIOS wrappers, a sound BIOS call and an inline
halt) and 4,081 marked functions; SM64 has 17 (`MFC0`, `MTC0`, `CACHE`) and
471. The right-hand columns above are the cost: 352 Emerald functions that
had regained a known read set lose it again, and 1,441 direct, 768
pointer-cell and 927 strided observations go, because they rested on a
register held across a call that reaches a BIOS wrapper. Round 11's counts
included those too, so the frozen direct, pointer-cell and strided counts are
below round 11's.

What this does not change: effect flags still describe modeled instructions
only. A marked function is not flagged unknown-read or unknown-write on account
of the placeholder, as before; the mark and the `trap` flag are what say the
row is incomplete there. Floating-point trap conditions are a declared part of
the IR's semantics and are not treated as placeholders.

### Fuzzing, controls and review

`interprocedural_summaries_fuzz` generates four-function modules for AAPCS and
O32 (leaves with field, global, strided and untracked accesses and with plain,
branching, trapping, open, machine-return and unmodeled exits; wrappers that
forward, load, index or pass a frame object, spill a callee-saved register, and
recurse through themselves or a second function). Each module runs concretely
from every function as a root over eight entry states. Every activation is held
against its function's exported return values, every register fact at each
executed terminator, and its memory footprint including its callees' accesses,
resolved at the activation's own entry state. The same runs are held against
the rows the indexer publishes for the module after a round trip through the
index: return facts, and at every executed call the callee's joined argument
bound, constants and origins. Coming back from an unmodeled instruction is
modeled as a host call that rewrites every data register and leaves memory and
the stack pointer alone. 256 cases gave 6,633 continuations seeded by a
callee's return values, 1,967 callee accesses covered through a loaded word,
2,019 through a sign-extended word sum, 16,183 checks of a published return
fact and 13,666 call-site values matched to a published origin; 124 runs came
back from an unmodeled instruction. 2,048 cases at each of four other seeds
also passed. These are coverage counts, not a proof. The generator never
produces a mode-fixed return, so that path is covered only by owned tests.

The controls execute code the summaries were not computed for (an unmasked
return, an extra global write, a moved field, a different pointer, a clobbered
callee-saved register, a trap) or corrupt a summary of the unmutated code, and
each must be caught through the named fact. Summaries computed as if an
unmodeled arm trapped are caught twice: by the missing mark and, with the mark
restored, by the registers the machine brings back.

Three independent read-only review passes preceded the freeze. The first
reported 14 findings against the round as built; the second and third reviewed
the fixes and reported what those left open or introduced. Fixed as a result,
beyond the correction above: argument origins dropped the word a sum was made
in; `--stats` counted mode-fixed returns under "any caller"; a delegated
witness with no index coordinate vanished without marking the row; the
call-graph queries entered failed rows, counted a callee beyond the depth
limit once per edge, printed a saturated path count as exact, and resolved
global addresses without their width; a register-fact row could be internally
contradictory and still validate; the batched reader reported a later stream
error ahead of bytes after the trailer; the fuzz skipped a fact of the wrong
width, and tallied checks it had not made. Each has a regression test.

Left as they are, by decision:

- A V5 file whose rows spell out the new fields with their empty defaults is
  accepted. Every version gate in this reader checks carried information, not
  key presence, and such a file means the same as one without the keys.
- A trailer whose keys are not in the writer's order, followed by an
  unterminated byte on a stream that never ends, makes the batched reader wait
  where the old one failed at once. A canonical trailer stops the read.
- The fixes for the third pass's findings (commits `259d5a9` and `7ece3d0`)
  were verified by their owned tests, the fuzz and the full gates, not by a
  fourth review.

### Limitations

- Return values are bounds and known bits per register. A returned pointer has
  no symbolic origin, so `p = Alloc(); p->x` is still an unknown access, and
  pointers loaded through a pointer (`p->q->x`), carried around a loop, or
  selected among several origins do not rebase. A first-cause census of the
  remaining closed-control unknown reads on Emerald, taken before the
  correction, found about two thirds inherited from a callee and the rest
  local: nested loads, loop-carried pointers, returned pointers and strided
  accesses over a loaded base, in that order.
- `via_call` placement is path-insensitive: a register still holding an older
  value at a call counts as passed. Known-caller evidence has the same reading
  and is labelled *register contents at the call, not all are real arguments*.
- Element origins are kept only for registers the callee's types use as a
  pointer; elsewhere the same sum is index arithmetic. A frame origin gives no
  displacement and may be an address in a frame already released.
- The index grew by half (Emerald 2,385,181 to 3,605,501 bytes), almost all of
  it witnesses. Peak memory for the Emerald build rose 6.6%.
- The optional items of the plan were not done: using caller evidence to
  corroborate open indirect sites (existing table-run and parameter evidence
  already covers most of it), and regrouping fragmented pointer-cell layouts.

## Round 11: blind loop bounds and symbolic handler equivalence

Rust freeze `1137c89e0728a75047771e55678b7b65ae79625a`. Full workspace
Clippy (`--locked --workspace --all-targets -- -D warnings`) passed.
Unfiltered `cargo test --locked --workspace`: **1,246 passed, 0 failed,
28 ignored**. Lean and Z3 gates (including the rewrite rules and 17
translation cases), native x86 (87,147 compared cases), MIPS QEMU (706),
the two external `emerald-save` tests, the real receipt and `rewrite_corpus`
passed separately. No new unsafe site or Lean proof escape.

Both external fuzzers ran 256 cases at seed `0xdee95eed`, with the mutant
controls also passing. The verdict fuzzer obtained inductive outer bounds
at four selected exits and two additional loop cuts; 22 other cut queries
were not projected. The differential fuzzer matched on 768 concrete runs,
38 eligible RAM equivalence queries and 630 eligible Lean runs. These are
coverage counts, not a proof of the implementation.
The release CLI smoke gate passed **43/43**. Both full indexes matched the
R10 files byte for byte, including all 15,913 Emerald functions with zero
failures. [PROFILE.md §13](PROFILE.md#13-round-11-frozen-whole-image-measurements)
gives the exact gate and proof commands, measured wall/RSS, input contract
files and checksum-verified evidence archive.


**Loop bounds are outer bounds, not samples.** All four Emerald functions below
used `--private-stack --ram --bounds return:r0` without a guessed assertion.
Their JSON grade is `inductive_projection`, with `projection_exact: false` and
an empty `values` array. The learned relations hold at every visit to the
cutpoint. The projected interval and known bits cover normal executions; they
do not establish termination, tight endpoints, or that any model from the cut
is reachable.

| Function | Proved unsigned return interval |
|---|---|
| `GetTaskCount` | `[0,16]` |
| `CalculateChecksum` | `[0,65535]` |
| `FindTaskIdByFunc` | `[0,255]` |
| `FuncIsActiveTask` | `[0,1]` |

`GetTaskCount` needs `count <=u i`: strict order fails when both are zero.
`return:r0 <= 16` proves; `return:r0 <= 15` does not. At 65 blocks the RAM
replay reaches the return with 16; the default 64-block budget is inconclusive
on the false assertion.

**Two different equivalence claims.** `learn` retains the v1 finite evaluator
oracle for contracts using only `values`. An input with `"domain":"full"` or
an inclusive `"range":[lo,hi]` selects the v2 oracle: an UNSAT comparison
against the lifted handler's next state **and ordered calls** for every letter
in the declared domain. Each distinguishing word is replayed from `initial`
in `ir-eval` before training or publishing it. Because only the state field
persists, one proved transition relation per reachable state suffices for
arbitrary words. This is not equivalence to firmware with persistent RAM.
An open transfer, feasible trap, incomplete loop or exhausted budget is an
error, not a row, an assumption, or a switch to finite sampling.

Reset registers, reset cells, admitted immutable bytes and byte order are
part of the claim. In text and JSON the helper inventory distinguishes:

* **Proved state-disjoint leaf:** its modeled stores cannot overlap the state.
* **Contract-proved state-disjoint:** requires the declared ABI/private-frame
  contract; the state lies outside the helper's private locals.
* **Execute body:** a possible writer; model its actual operations and nested
  calls on feasible paths. A pointer read from a stack slot is not proved to
  point back into the stack.
* **Assumed state-disjoint:** the contract names the target. No non-overlap
  proof was obtained.

Even a proof of disjoint *stores* is not a return or purity proof. Abstracting
a helper stipulates normal return, ordered call emission, other memory/register
preservation, and a per-target Boolean result shared within the tick.

**SM64, no timer samples.** The four-entry `0x803303e8` contract starts in
state 3 with a full-width `bv32` timer. A call to `0x8029f514` occurs in
state 3 exactly when `timer == 1`; the Boolean result of `0x8029ff04` selects
the next state (1 if set, otherwise 3). State 1 advances to 2 at **signed**
`timer >= 118`. State 2 goes back to 1 at **signed** `timer >= 303`, a
transition outside the old finite alphabet. The 12 named abstractions are
assumptions, not disjointness discoveries. The result is three reachable
states under reset, not a claim about all four handlers on a running console.

The same learner and broad boot code envelope on `0x80330408`, starting in
state 0, find a different signed boundary: `timer >= 1` adds the call to
`0x80383cb4`, with next state 0 on both sides. Seven external helpers are
explicitly assumed; removing the list reports all seven together. Two lifted
leaves qualify under the private-frame contract. Inventorying the rest as
possible writers does not imply they ran from state 0.

The owned full-width needle fixture reaches its second state only at `0x1337`
and replays a longer word through a state-writing helper. Controls distinguish
call order even when the next state is identical, and reject open jumps and
nonreturning loops. The verdict fuzzer checks concrete values at loop exits
and repeated cut visits against both the outer interval and the known bits.

## Round 10: proving loop exits and recovering a dispatch machine

Rust freeze `e50b6ecc64eb74052c90604aaca05e059f3b25ed`. Full workspace
Clippy (`--all-targets -- -D warnings`) passed. Unfiltered
`cargo test --locked --workspace`: **1,237 passed, 0 failed, 28 ignored**.
The external gates ran separately, not as part of that count.

Lean, 140 Z3 rules, 17 translation cases, both `emerald-save` differentials,
the real receipt composition, and `rewrite_corpus` passed. Native x86 matched
87,147 compared cases out of 118,560 generated; MIPS QEMU matched 706.
Both fuzzers ran 256 cases at seed `0xdee95eed`. The differential agreed
on all 768 concrete runs, 38 eligible memory/device RAM-equivalence queries
and 630 eligible Lean runs. The new pre-barrier register mutant and both deep
solver controls were killed. The verdict/effects oracle checked all five
query kinds, including loop exits, with 90 concrete memory faults. An
inconclusive query is not counted as a proof. Release CLI smoke: 43/43.
The [whole-image measurements and evidence archive](PROFILE.md#12-round-10-frozen-whole-image-measurements)
include both byte-identical comparisons against R9.

The `check --ram` contract now covers reachability, assertions, bounds and
sinks as well as dependence. A single execution sees a byte-addressed RAM,
not independent fresh values on every load. Repeated reads, overlapping
stores, endianness and immutable image bytes matter. Without `--ram`, private
stack recovery alone does not grant that contract to unrelated loads.
Reachability witnesses and assertion counterexamples require concrete
execution; satisfiability in an overapproximation is not a witness.

**Emerald.** With private frames and `--ram`, `DestroyTask` reaches its
machine return. So does `Cmd_get_hold_effect` after applying the real
`GetItemHoldEffect` receipt at both call sites. With `--inline-depth 2`,
`AddMoney` has a usable caller `return:r0`: the money cap is an *intermediate*
bound (`bb4:%209` is 0–999,999), not the range of the restored return
register (`bb6:r0` spans the full 32-bit word). `GetItemHoldEffect
--mem2reg --slice return --slice-only` selects the two possible ABI result
writes and return control, not five status/mode writes. An individual flag
remains selectable explicitly.
The alignment gate is also path-scoped: SM64 boot `0x80246000` can be asked
about bb1 without proving an unrelated downstream load aligned. A predecessor
on any path to the query, including a backedge, is not exempted.

| Emerald query | What the cutpoint proof establishes |
|---|---|
| `FindTaskIdByFunc --assert 'return:r0 <= 15 || return:r0 == 255'` | The return is a slot or the sentinel; at bb1 the pointer advances 40 bytes per slot. |
| `CalculateChecksum --assert 'return:r0 <= 0xffff'` | At bb1, `%200 <u %198` and `%201 == %5 + 4*%200` modulo the word width. The unsigned index strictly increases on every backedge without wrap. |
| `CreateTask --assert 'bb2:r0 <= 15'` | The selected scan exit carries a valid slot index. It does not summarize subsequent calls. |

These are inductive proofs, not bounded unrollings. Initiation and preservation
are checked separately from the query. An opaque load may yield any bit
pattern; a returning opaque call may clobber registers. The checksum ranking
excludes an infinite sequence of loop iterations; it does **not** prove that
the caller supplied a mapped buffer, that `base + size` never wraps, or that
a suspended host operation completes.
Inductive discharge is implemented for `--assert` and `--reach`; it is not
a general loop summary for `--bounds`, `--sink` or two-run dependence.

**SM64.** At `0x802a3e30`, known callers pass constant `$a0` values into a
parameter-indexed call. Declaring the two action tables immutable supplies
six target witnesses, not a closed caller set. `--index-seed-parameter-tables`
also admits candidates within explicitly declared code; seeding a function
is not proof that the dispatcher calls it. Without admitted table bytes the
site stays open.

`custom-ir learn` takes an explicit finite machine contract. The state field
is the only persistent value between ticks. A possible state-writing helper
with a supplied body runs in the evaluator; a disjoint leaf may be abstracted.
Missing helpers require an explicit disjointness assumption. Abstract calls
emit ordered target labels; used results have a named per-tick Boolean axis.
The output distinguishes proved state disjointness from assumptions about
return, register preservation and other memory. The equivalence query compares
a hypothesis with the finite evaluator transition relation, **not** directly
with unrestricted firmware. Every distinguishing access word must replay.

For the four-entry table at `0x803303e8`, start at action 3; action is
`object+0x14c`, timer is `object+0x154`. The immutable sentinel table at
`[0x803303c0,0x803303e8)` is needed by action 1. Six admitted timer values
and five Boolean helper results give 192 input letters. Twelve unavailable
helpers are explicitly **assumed** disjoint. The following machine is exact
only for those inputs and the reset contract:

| From | Guard | Next | Observable calls, in order (low 32-bit PCs) |
|---:|---|---:|---|
| 3 | `ret(8029ff04) = 0 / 1` | 3 / 1 | `8029f514` only if timer = 1, then `8029ff04` |
| 1 | timer ∈ {0, 1, 2, 30} | 1 | `8029fe6c`, `8029f514` |
| 1 | timer ∈ {118, 119} | 2 | `8029fe6c` |
| 2 | any admitted letter | 2 | `802a15ac`, `8029f514`, `8029e530` |

Action 0 is not reachable **from this initial state in this model**. The
owned fixture separately exercises a state-mutating helper, a Boolean
predicate, a void output and an unreachable fifth state without commercial
image dependencies.

**Comparing builds.** `custom-ir diff A.index B.index --format json`
matches unique names before entry identities; ambiguous names are not
silently paired. It distinguishes missing site inventories from empty ones.
On the owned builds the `-O0` branch tree becomes an eight-target switch
at `-O2` and `-Os`; between optimized builds the switch remains, but its
local target PCs change. This is a structural diff, not an equivalence proof.

## Round 9: witnesses, call boundaries and whole-image evidence

Code freeze `48ed2eb4237a968c7bd455caa7e27d62a198788a`. See the
[whole-image measurements](PROFILE.md#11-round-9-frozen-whole-image-measurements)
for the release digest, image identities, budgets and open-site counts.

**Verification.** `cargo clippy --locked --workspace --all-targets -- -D warnings`
passed. `cargo test --locked --workspace` ran without a test-name or package
filter: **1,230 passed, 0 failed, 28 ignored**. The separately invoked
external gates are not included in that pass count. Cargo also printed
manifest-lint inheritance warnings from four crates in the sibling solver.

Lean ran its external suite. Z3 checked all 140 registered rules and 17
translation cases, including counterexample controls. Native x86 had zero
mismatches among 87,147 compared cases out of 118,560 generated; 8,389 were
guarded and 23,024 unsupported. QEMU agreed on 706 MIPS cases. Both real-image
`emerald-save` checks, `rewrite_corpus`, and the 43-case release CLI smoke
passed.

Both fuzz gates ran 256 cases with seed `0xdee95eed`. The differential had
768 concrete runs, 428 eligible exact-SAT returns, 69 FP-completion checks
(25 trapping), and 630 eligible Lean runs. All eligible results agreed. The
separate verdict/effects oracle checked all five query kinds against concrete
execution, including 90 faulting runs; it distinguished covered effects from
explicitly unknown calls. Mutant controls for duplicated input requests,
FP completion, verdicts and effect coverage passed, as did both deep solver
controls. Ineligible and unknown cases are not counted as proofs.

`check` observes completion **at the requested point**. A discarded load can
fault before the terminator; an indirect return after that observation cannot
invalidate a value already computed there. Reachability, assertions, bounds,
dependence and sinks share the completion check. Published witnesses must
replay, including the two concrete executions for a dependence witness.
On the paired Emerald images, `SanitizeItemId` proves `return:r0 <= 376`;
the strict inequality is refuted at bb2 by `r0=0x178`, `sp=0xfffffff8`.

RAM equivalence observes **live** RAM and registers at host events and models
register clobbers. Binding a receipt requires compatible bus semantics for
erased private accesses as well as visible reads. Standalone IR export refuses
views whose assumptions it cannot serialize. Exact memory witnesses and Lean
agree that the top byte is addressable but a multi-byte access cannot wrap.
The corpus recognizes machine returns by normalized address **and** mode.

`GetItemHoldEffect` now exports an exact receipt. The real caller regression
substitutes it at **both** direct sites in `Cmd_get_hold_effect` and proves
exact-total agreement for the stored result and command pointer. Its contract
fixes pointers and immutable bytes, varies a selector and item data, and
isolates the private stack. This is not a proof over arbitrary game RAM.

The regression evidence includes runs against pre-R9 `fef65ed452`: the
discarded faulting load yielded a reachable block, a counterexample and
spurious independence; host-event equivalence accepted differing state; a
Flat/GBA private-stack receipt crossed buses; noncanonical exports succeeded;
top-edge and return-identity controls failed. These are **retrospective
comparisons** against the old code, not a claim that every control was run red
before its fix was authored.

Returning-path register proofs are separate from may-effects. A terminal
alignment trap remains observable but does not clobber a caller that resumes;
a Thumb return scratch can be killed without being advertised as a result.
Neither exact pointer origins nor guarded pruning assume a register survived
an open call. FR=0 signature analysis distinguishes retained high bits from
consumed data without changing raw FP register semantics. An O32 `sw`/`lw`
pair does not by itself prove preservation of arbitrary upper 32 bits.

The owned `-Os` `choose` fixture now closes **8 targets** using the lifted
leaf's link-relative transfer, without compiler names; `-O2` still closes
eight and `-O0` has no such indirect site. Real callback writer PCs and SM64
parameter-table origins are useful independently of target-set completeness.
Construction budgets can withhold type imports or optional evidence; reported
partial analyses are not promoted to complete results.

## Round 8: what crosses a call

Code freeze `638365fc80e6ad9f7e3832c30b75b9eae79a59cb`; release SHA-256
`2c796b2adae281d3ca65b33d752ac904fee88e6c1f2c1590debeddc26610c080`.
The solver was unchanged. The strict pin check passed on an isolated checkout of
`d92dd79efd18ecd6e52d55f7017ea99b38a4a9cc`; the build used the sibling at
`ee0e68e03ec70070d096230c3e85eced8e608267`, whose only change from the pin is documentation.

**Register interfaces.** For known bodies, inputs and possible outputs come
from register dataflow, not an ABI parameter whitelist. They are machine lanes,
not inferred C prototypes. SP, PC, proved return tokens and save/restore
bookkeeping are not arguments. Reviews separated definite definitions from
possible writes across recursive calls, and a callee's scratch writes from its
reported results. Unknown calls did not acquire an ABI preservation proof.

**Immutable reads.** An exact receipt seals backing-image offsets for its
absolute read ranges. Binding checks image identity and mapping; the caller
proof must fix those bytes as read-only. Binding, caller discovery and
composition use the same project-clipped map. A fixture with an excluded table
and symbolic bytes produces a counterexample for the helper's direct read.
Neither syntactically pure-looking indirect loads nor read-only RAM are enough:
RAM requires a relation to caller input bytes, plus a proof that intervening
writes, calls and devices cannot change the observed region.

| Owned Thumb build | Bounded loop | ROM helper → caller | Foreign builds refused by each consumer | Switch |
|---|---|---|---|---|
| `-O0` | Exact-total | Exact helper; checked caller DRAT | 2/2 | No indirect site |
| `-O2` | Exact-total | Exact helper; checked caller DRAT | 2/2 | Exhaustive, 8 targets |
| `-Os` | Exact-total | Exact helper; checked caller DRAT | 2/2 | Thumb-1 switch thunk unresolved |

The builds reuse the same specifications but not receipts. All three distinguish
dependence on the RAM counter from independence of the separate state word.
Dispatch on this owned fixture is corroborated, not exhaustive. Two additional
O32 builds exercise the narrowed store and the unoptimized stack spill before
`jalr`; this tests lifting, not generalized target recovery. All eight artifacts
regenerated byte-for-byte. Missing, short, mirrored, incorrect and symbolic
receipt table mappings produced no caller certificate. An independent Python
serialization reproduced all three caller contract digests.

**Frozen gates and scope.** Workspace Clippy, release build, 39 CLI tests and
43/43 release exit-status checks passed on the code freeze. Including analysis,
passes, index and reporting tests on the same runtime source, 185 distinct
scoped tests passed. Additional gates: the Lean registered-rewrites proof,
Z3 rules and 17 translation cases, a four-case five-oracle differential (12 runs),
both real-image `emerald-save` checks, `rewrite_corpus`, x86 native and MIPS
QEMU differentials. The native run matched 87,147 supported cases; QEMU matched
706. The final review regressions distinguish a literal `return` label from an
unrelated tail exit, and a predicated computed jump from its fixed fallthrough
at the same PC. Both fail on the preceding freeze. These checks are **not** a
full workspace test run, full Lean run, or 256-case fuzz run. The archive has
fail-first evidence for five regressions, not for every change.

**Where the evidence stops.** On real Emerald, `GetItemHoldEffect` proved
equivalent with termination, but receipt export refused an exit not proved to
return through the entry LR. The independently certified caller is the owned
fixture, not an Emerald caller. The structured division sweep ran on one
caller, not 452. No new inventory of live writable callbacks, store witnesses,
or whole-ROM coverage claim. [PROFILE §10](PROFILE.md#10-round-8-bounded-comparisons)
gives the measured before/after population.

Evidence: `~/.cache/custom_ir-round8-evidence.tar.gz` (51,200 bytes), SHA-256
`6fd231981d3c1cc8637d300879ac407371eedee3af079a60d8f29475459d9a8d`.
It includes reproduction instructions, gate logs, owned fixture certificates and
aggregate live measurements; no commercial image is needed to replay the owned tests.

## Round 7: what a verdict actually establishes

The Rust release is `7fbf38bf9c` (SHA-256
`843aa9106b08ac2f1c659ebb2533bdb5730fd1f5ee4b3fbc6c68746bc10edc8a`).
`6eff1e17b5` changes the Python benchmark accounting only. The solver pin is
`d92dd79efd18ecd6e52d55f7017ea99b38a4a9cc`; CI checks out the pin before
building. The solver's subsequent documentation-only commit intentionally
does not match the strict HEAD check. Use a sibling checkout at the pin rather
than treating source similarity as evidence of revision identity.

Evidence archive: `~/.cache/custom_ir-round7-evidence.tar.gz`, 838,760 bytes,
SHA-256 `189b0e409b869adac812b9ddc0bbb20aa95eb4aa80d10f5148a331d7aee1270c`.
It contains frozen logs, per-formula timings, profile JSON, exact-verdict
records, owned-fixture manifests and checked refutations, not commercial ROMs.
Workspace Clippy and tests were repeated on `6eff1e17b5`; the release rebuilt
with the same hash. The external oracles and live profiles were run at the
Rust freeze before the Python-only correction. Hosted CI was not executed.

### Proof obligations and held-out workflow

`check` derives its value facts and private frame from the function it checks.
The discovery-backed path retains its immutable image and ABI. Imported
immutable reads require the same image, address mapping and compatible bus.
The caller must map the discharged reads and agree on every immutable byte.
Receipts remain trusted verification products, not signatures of an external
authority. `verify --require exact-total` distinguishes total equivalence from
a partial proof, replay or sampling; the versioned JSON records the difference.
In the fixture, the checked DRAT artifacts certify the caller miter *using*
the imported receipt. They do not retroactively convert the helper's SMT
UNSAT proof into a DRAT proof.

| Owned binary-only task | Build A | Relocated build B |
|---|---|---|
| Dispatch target vs independently read ELF entry | Matched helper; corroborated, not exhaustive | Matched helper; corroborated, not exhaustive |
| Output depends on counter / unrelated state | Dependent / independent | Dependent / independent |
| Helper spec with build-local `from_rom` contract | Exact total, receipt exported | A's `.ir` reused; exact total, new receipt |
| Caller composition | Checked DRAT miter and manifest bindings | Checked DRAT miter and manifest bindings |
| Attempt to apply A's receipt to B before reproof | — | Rejected: image SHA-1 mismatch |

Score: 5/5 primary observations on A, 6/6 on B (two dependence observations
per image); zero unexpected unknowns or observed false claims. Corroboration
is the justified limit of the dispatch answer. No manual address lookups or
source reads during the test: names, the queried return block, scalar specs,
the mapped ROM region and caller stack window were supplied by the test
author, not inferred. A bounded loop exists in the fixture; the workflow does
not prove every function in the module. Both builds also rejected a wrong
same-image body, missing immutable read mapping, and foreign proof image.

### Verification and costs

The offline Rust workspace run passed 1,145 tests with 27 ignored. Separate
gates passed: 16 Lean tests, 256 generated cases (768 concrete runs), the
Z3 controls, two real-ROM `emerald-save` tests, x86 host and MIPS QEMU
differentials, rewrite rules, `verify_equiv`, `rewrite_corpus`, and 43/43 CLI
release smoke checks. The first debug-symbol-heavy workspace build and the
first parallel Lean run hit their cgroup limits. Completed runs used compact
test artifacts and serial Lean tests; the 8 GiB limit was not raised.

At the pinned solver revision, formatting, Clippy, workspace tests and all
seven sampled BV/FP Z3 differential tests passed. Z3 did not decide every
wide-arithmetic query; there were no contrary decisions. The warm/cold
11-obligation comparison produced 7 SAT and 4 UNSAT in each of four arms.
Fingerprints identify emitted SMT-LIB bytes, not equivalent formulas or
proof certificates. See the [solver experiment](../sat_solver/docs/experiments/2026-12-06-sat-smt-round7.md)
and [live coverage tables](PROFILE.md#9-round-7-site-coverage-and-o32-pointer-cells).

| Real Emerald, seconds | R6 | R7 |
|---|---:|---:|
| `GetItemHoldEffect` exact | 0.26 | 0.276 |
| `CalculateChecksum` exact, 4,096 bytes | 18.50 | 20.078 |
| Signed/unsigned division multiplicative inductive, with R7 `r0` export | 0.50 / 0.20 | 0.577 / 0.226 |

`GetCameraCoords`, `SetCameraCoords` and `SanitizeItemId` also proved total.
Single runs under competing load, different tick caps and export work are not
a throughput comparison. The sweep selects entries by address and separates
conditional replacements from proved guard obligations. The signed remainder
receipt uses its supported quotient invariant and `r0 ≤ 0x1fffffff`, not the
extra-result contract used for division.

| 452 indexed caller entries, applied call sites | R6 | R7 | R7 guarded sites | R7 callers with unresolved guard outcomes |
|---|---:|---:|---:|---:|
| `r0` | 491 | 507 | 45 | 39 |
| Extra result | 503 | 519 | 44 | 37 |
| Nonzero divisor | 456 | 472 | 156 | 128 |

No R7 entry was refused before analysis. These are counts of replacements,
not proofs that all calls on all paths satisfy their guards. The R6 sweep used
symbol names; R7 uses exact indexed entries. Do not attribute the full
difference to improved analysis precision. The live run first exposed an
accounting error on `AdvanceReeltimeReel`: an inconclusive guard was being
counted as a refusal and hid a replacement. The corrected sweep used the same
verified receipts and the same release binary across all 452 entries.

### Review and limits

Four scoped reviews and three cross-reviews found issues that passing positive
examples missed: pre-resolution transfers lost from the inventory, pointer
storage confused with address width, unproved alignment erased from checks,
foreign receipt assumptions, and telemetry lost on SMT-LIB `reset`. Regressions
cover the main false-proof and workflow paths. Not every review correction was
demonstrated failing in isolation before its fix. The last review fixes did
not receive another complete independent review round.

`--emit-ir` bypasses type inference for text output; annotated reports still
need it, and slice/summary-only requests never fall back to dumping all bodies.
The aligned N64 check refuses a body if it cannot establish every remaining
reachable load's alignment. A proof about a canonical function is not a
certificate for DMA, overlays, an entire console, or the absence of other
callers. In Round 7, open transfers lacked store-side writer PCs, contract
digests used Rust debug rendering, and receipt applications had to be mined
from text. Round 8 introduced canonical JSON digests and structured events;
Round 9 records bounded writer witnesses without treating candidates as a closed set.

## Round 6: regression closure, RE ergonomics, MIPS `jalr` (from `2603975`)

Five milestones across `custom_ir` and `sat_solver`:
- **M1:** the two round 5 solver regressions, and an `ir-sat` reachability fix.
- **M2:** `verify` on non-demo functions (`from_rom` regions, receipts exported from contracts), DRAT-certified compositions, and division receipt coverage.
- **M3:** `check` with register operands, fixed-address RAM for `--depends-on`, trampoline sinks, and the reasons behind imprecision.
- **M4:** MIPS `jalr` as computed calls, code pointers through `lw`/`lwu`, and ELF names and register names in `query` and `inspect`.
- **M5:** a cross-milestone review, release benchmarks, the offline matrix and this report.

A scoped, neutral `reviewer` subagent reviewed each milestone. At the end, three
more reviewed the whole round: solver/exact SAT, receipts/verify/check, and
analysis/index/lifters. Each review ran at most three fix rounds.

| Repository | Commits | Milestone |
|---|---|---|
| `sat_solver` | `38ba370` | M1: a comparison of subtracted operands shares the subtraction's carry chain |
| `custom_ir` | `93b0fa8` | M1: uninitialized register reads leave reachability paths open |
| `sat_solver` | `ad6dc84` | M2: work-bounded DRAT checking (`check_drat_bounded`) |
| `custom_ir` | `2fd050c` | M2: `from_rom`, receipts from contracts, DRAT-certified compositions, division coverage |
| `custom_ir` | `8d26c67` | M3: register operands, tracked fixed-address RAM, trampoline sinks, loss diagnostics |
| `custom_ir` | `a19624d` | M4: `jalr` computed calls, code-pointer extensions, RE readability (includes the README update) |
| `sat_solver` | `5905a17` | M5 review: DRAT work bound charges input indexing and proof literals |
| `custom_ir` | `adc7855` | M5 review: proof-directory links, receipt image checks, computed-call discovery edges |

Offline gates on the frozen code (`custom_ir` `adc7855`, `sat_solver` `5905a17`):
`custom_ir` `cargo test --locked --workspace` 1,131 passed, 27 ignored;
`sat_solver` `cargo test --workspace` 397 passed, 7 ignored. Release binaries:
`custom-ir` SHA-256 `6e7c3b5b1cd7b8626743146bb44892e70c8fb950768c0c78474afb860e2206b0`,
`sat-solver` SHA-256 `4719b9a631596c28bb960e3b98a6f9d2353a3ca3b4462893c938ce055d1c9e3f`.

The offline matrix ran on the frozen code, every step exit 0:
- **Static gates.** Clippy `-D warnings` in both repositories, and `cargo fmt
  --check` in `sat_solver`. The unsafe grep finds `unsafe` only in
  `ir-cranelift/src/lib.rs`, the Lean keyword grep is empty, and `cargo
  metadata` shows no dependent of `emerald-save`.
- **`custom_ir` checks.**
  - Lean: the ignored `ir-lean` tests.
  - `ir-core` SMT, 3 tests; MIPS control Z3, 1 test.
  - Fuzzer: 256 cases; the Lean oracle agrees on 687 of 687 eligible runs.
  - `emerald-save`.
  - Tier-L differentials: x86-64 native, 1 test; MIPS QEMU, 706 cases, 0
    mismatches.
  - Tools: `verify_rules`, `verify_equiv` and `rewrite_corpus`.
- **Solver differentials.** `SAT_SMT_Z3_CASES=3000` BV differentials (5 tests,
  794 s) and FP Z3 (2 tests, 107 s): no disagreement.
- **Release smoke.** The release smoke and ergonomics checks pass.

**Interface changes.**
- `arch_common::ComputedCall` and `Lifted.computed_call`. A MIPS `jalr` that links
  `$ra` carries it unless its delay slot writes `$ra`; the L0 terminator is unchanged.
- `ir_analysis`: `codeptr::Extension` and `IndirectSite.extension`;
  `codeptr::Context.entry_pc`; computed calls get `EdgeEvidence::RomStatic`
  edges to independently discovered callees; `VerifiedSummary::validate_for` is
  public.
- `ir_index`: call-edge kind `static_call`; query output carries ELF labels and
  ABI register names.
- `ir_sat`: `check::register_at_terminator`. `reachable_call` and
  `reachable_access` return `Reach` with an optional DRAT proof. An uninitialized
  register read leaves a reachability path open.
- `sat_testkit::rup::check_drat_bounded`.
- CLI:
  - `verify`: contract `read_only` regions with `"from_rom": N`;
    `--export-summary` for `--elf/--rom/--symbol` proofs;
    `--callee-summary … --proof-dir`.
  - `check`: register operands (`bb0:r0`, `regN`); standalone `--emit-ir`.
  - `inspect --verbose`; `query --indirect-tables [SELECTOR]` with
    `--all-witnesses` and `--witness-limit`.

### M1: the round 5 solver regressions

Linking round 5 `custom_ir` against round 4 `sat-smt` brought both numbers back
(6.25 s and 38.7 s), so both regressions lay in the solver. Toggling round 5's
rewrites isolated `wide_borrow`, which also slowed the mutant search together
with `factor_ite`. It turns the top bit of `zext(x) - zext(y)` into `bvult(x, y)`,
and the blaster encoded that comparison with a chain sharing no gates with
`x - y`. The mutant query needed 449,018 conflicts instead of 29,603. Now a
`bvult` whose operands are also subtracted is blasted as that subtraction's
borrow; every other comparison keeps its chain. Both rewrites stay, because the
multiplicative proofs need them. The [round 6 experiment
note](../sat_solver/docs/experiments/2026-12-06-sat-smt-round6.md) has the
bisection and the solver tables.

`fuzz_tv_s7_154` is still the one corpus query slower than Z3 (37.8 ms against
8.2 ms). Its time goes to the exhaustive evaluator (65,536 points × 264
instructions). Bounding that search pushed another test query into a CDCL search
that does not finish, so the change was reverted and the cause is documented.
In `ir-sat`, `Engine::run` now leaves a path that reads an uninitialized register
open as a cut in `reachable_call` and `reachable_access`; before, it was dropped,
so it counted as closed.

### M2: non-demo `verify`, DRAT compositions, division receipts

- **`from_rom`.** A contract's `read_only` region may copy `N` bytes from the
  paired ELF/ROM's immutable sections: one matched span, with the cumulative
  `--max-bytes` budget checked before allocation. A raw guest IR with no ROM is
  refused. A hand-written `Random` spec proves against the real image without any
  pasted literal-pool bytes (0.03 s).
- **Receipts from contracts.** `--export-summary` now works on `--elf/--rom/--symbol`
  exact proofs. Each restriction on the entry state becomes a caller
  precondition, is shown as unread, or refuses export by name. This covers fixed
  registers the guest reads or preserves, fixed private stack bytes, results the
  guest may leave unchanged, and spec reads outside the read envelope. Writable
  regions over cartridge ROM or the save bus are refused (M5 review). Parametricity
  also requires an ABI-aligned SP, a link address outside the body, and an exit at
  the link. The output separates exportable from substitutable: a receipt with
  non-private memory effects exports, and the CLI says L3 keeps calls to it.
  `SanitizeItemId` exported from a spec and contract composes into
  `GetItemHoldEffect` (proved, 0.19 s).
- **DRAT compositions.** `verify --callee-summary --proof-dir` writes every
  obligation refutation and the miter as CNF/DRAT and checks each one with the
  bounded in-repo checker. `proof-manifest.json` is written last; it binds the
  contract, guest, spec and receipt digests and the CNF/DRAT digests. An
  exclusive lock and removal of the old manifest come before any write.
  Artifacts are fresh regular files, and the lock refuses links (M5 review).
  `GetItemHoldEffect` over `SanitizeItemId`: proved, every refutation checked, 6.69 s.
- **Division receipts.** These add nonzero-divisor `r2` variants (`r1 ≥ 1` makes
  `r2` defined), caller-side dead `r3` at continuations, and direct-call arity
  from discovered callees. The sweep is below.

`check --real --private-stack --callee-summary DIR --emit-ir` runs over all 452
direct callers of the three helpers, with projects re-exported by each round's
release binary. The cells count applied helper calls (`__udivsi3` / `__divsi3` /
`__modsi3`).

| 452-caller division sweep | Round 5 | Round 6 |
|---|---:|---:|
| `r0`-only receipts (full domain) | 488 (110 / 302 / 76) | **491** (110 / 302 / 79) |
| with the `r2` extra result | 483 (111 / 306 / 66) | **503** (111 / 314 / 78) |
| `r2` receipts guarded by a nonzero divisor (`r1 ≥ 1`) | — | 456 (104 / 271 / 81) |

Proving `r3` dead where the continuation writes it before reading it, and
taking a direct call's argument arity from its discovered callee, recover the
`r2` loss: 483 → 503. The nonzero-divisor receipts define `r2` unconditionally
but apply only where the caller's guard proves `r1 ≠ 0`. Many callers cannot,
so the full-domain receipts stay the default.

### M3: `check` ergonomics

- **Register operands.** `--bounds`, `--assert` and `--depends-on` accept
  `bbN:r0` (`regN`, or ABI names under `--real`): the value at bbN's terminator,
  taken from the block's last write or unoverwritten read, or from its single
  non-call predecessors. Anything else fails naming the register. `--emit-ir`
  runs alone and prints ABI names.
- **Trampoline sinks.** `--sink indirect` reports direct calls to pure register
  trampolines: `CallCallbacks` finds its two `_call_via_r0` sites (round 5 found
  0). With `--private-stack` both are UNKNOWN, imprecise, with a named first loss:
  "load of bytes that are not immutable image bytes at bb0[8]".
- **`--ram --depends-on`.** Each run tracks its fixed-address stores and applies
  every store with an encoded address exactly, under RAM-completion guards; this
  includes computed and private-frame stores. Only calls, device events, input
  reads and unencoded addresses clobber. On `Random` (one block, two stores),
  `bb0:r0` is INDEPENDENT of `mem:0x020249c0:4` and DEPENDENT on
  `mem:0x03005d80:4`, with a replayed two-run witness. Round 5 answered UNKNOWN
  for both. INDEPENDENT now reads "proved: value independent on jointly reaching
  runs", and UNREACHABLE is reported separately.
- **Imprecision.** `UNKNOWN (imprecise path)` names the first unmodeled site on a
  satisfying path (a call, event, mutable load, overwritten RAM, a stack-pointer
  dependence, …). A cyclic entry-to-site plan reports a loop. `--inline-depth`
  stops at 512 blocks / 8,192 instructions before copying the caller (`call
  retained: expansion budget`).

### M4: MIPS `jalr`, code pointers through extensions, readability

A `jalr` that links `$ra` is a computed call. It uses the pre-delay-slot target,
keeps the L0 transfer, and is attached as a call in the analysis view, like a
direct call. `jr` and other link registers stay jumps. If the delay slot rewrites
`$ra`, the transfer stays a jump. Discovery recovers a computed call's statically
provable targets (constants, bounded read-only tables) as independent callees
(`static_call`), not local branches. Observed callees and hints share one target
budget with them.

`codeptr` traces one `SExt`/`ZExt` of a loaded target and decodes table, field
and parameter values with that extension (`lw` sign-extends, `lwu`
zero-extends). A big-endian fixture checks the pre-delay-slot target, both
extensions and the index's cell attribution.

| SM64 `jal`-target roots (`n64 --index-all --max-functions 4096`) | Round 5 | Round 6 |
|---|---:|---:|
| Records / analyzed / failed | 2,356 / 2,301 / 55 | 2,356 / 2,301 / 55 |
| Proved direct calls (external) / machine returns | 6,885 (718) / 2,154 | 6,894 (722) / 2,155 |
| Unknown calls | 1,044 | 1,055 |
| Indirect call sites (field / unclassified) | 0 | **17** (3 / 14) |
| Indirect call edges | 0 | 0 |
| Wall / peak RSS | 8.87 s / 100,472 KiB | 8.99 s / 101,040 KiB |

Recognizing `jalr` turns 17 sites into computed calls; the linear sweep of the
payload holds 85 `jalr $ra` words, 84 of them through `$t9`. Nine `jalr` sites
with constant targets now count as proved direct calls. No site gets an edge,
which is a
negative result. The ROM file's bytes are not declared immutable RDRAM, so no
table is read-only. The three field sites load locations that receive no
constant code-pointer store, and 14 sites load `$t9` through non-fixed struct
pointers. No computed call has a statically provable target (`static_call`: 0).

On Emerald, `query --indirect-tables`, `--callers` and `--function`, and `inspect
--format brief --index`, label addresses with ELF objects (`0x30022c0
(gMain+0x0)`). Register sets use ABI names (`[r0, r1]`). Indirect tables list the
functions that own their sites and honor `--all-witnesses` and `--witness-limit`.
In the brief, indirect sites carry the index's evidence: `CallCallbacks` bb1
lists four `indirect:field (corroborated)` targets from `gMain+0x0`. Snapshot
evidence is only an annotation. `--view clean` prunes dead flag and `pc` writes
before calls only from facts of the live view, and keeps every flag that reaches
a return. Offsets are hex, the default header is a short summary (`--verbose` and
dossiers keep the full listing), and `check --sink` notes un-inlined calls when
it finds 0 local sites.

### Emerald `verify`, round 5 against round 6

Release binaries (`custom-ir-r5` = `d013fcd`), serial, one run each, 8 GiB cap;
`--max-ticks 4000000000` for the inductive runs, and 1 G ticks (the default)
unless a row says otherwise.

| Run | Round 5 | Round 6 |
|---|---|---|
| `__udivsi3 --mutant` (1 G ticks) | inconclusive, 6.48 s | **counterexample, 5.62 s** |
| `__udivsi3 --mutant`, 2 G ticks | inconclusive, 11.24 s | **counterexample, 5.64 s** |
| `__udivsi3 --inductive` | proved, 32.33 s | proved, 27.09 s |
| `__divsi3 --inductive` | proved, 51.33 s | **proved, 41.29 s** |
| `__modsi3 --inductive`, `r0 ≤ 0x1fffffff` / `r0 ≥ 0xe0000001` | proved, 33.99 / 29.24 s | proved, 30.47 / 27.13 s |
| `__udivsi3` / `__divsi3 --inductive --invariant multiplicative` | proved, 0.20 / 0.41 s | proved, 0.20 / 0.50 s |
| `__udivsi3 --inductive --houdini` (hybrid) | proved, 121.57 s | proved, 114.40 s |
| `__udivsi3 --houdini` (automatic) | not proved, 1.58 s | not proved, 1.27 s |
| `__udivsi3 --inductive --mutant` | counterexample, 0.06 s | counterexample, 0.06 s |
| `GetItemHoldEffect` / with `--proof-dir` (DRAT) | proved, 0.25 / 0.29 s | proved, 0.26 / 0.30 s |
| `CalculateChecksum` (4,096 bytes) / `--mutant` | proved, 17.78 s / counterexample, 1.09 s | proved, 18.50 s / counterexample, 1.11 s |
| Exports `__udivsi3` / `__divsi3` / `__modsi3` (inductive) | 32.11 / 50.87 / 34.11 s | 27.22 / 41.42 / 30.49 s |
| Exports with `--extra-results` (40 G ticks) `__udivsi3` / `__divsi3` | 36.72 / 53.08 s | 34.79 / 41.00 s |
| `CalculateChecksum` full-domain export (40 G ticks) | 17.80 s | 18.07 s |
| `verify --callee-summary`: `GetItemHoldEffect` / `ConvertScaleParam` / `GetTruckBoxYMovement` (bounded) | proved, 0.20 / 0.06 / 0.06 s | proved, 0.20 / 0.08 / 0.08 s |
| `GetItemHoldEffect --callee-summary --proof-dir` | refused (not DRAT-certified) | **proved, every refutation DRAT-checked, 6.69 s** |
| `Random` from a spec and a `from_rom` contract | refused (`from_rom` unknown) | **proved, 0.03 s** |
| `SanitizeItemId` `--elf/--rom` export, then composed into `GetItemHoldEffect` | refused (demo only) | **0.07 s, then proved, 0.19 s** |
| `Random --ram --depends-on bb0:r0:mem:0x020249c0:4` / `…0x03005d80:4` | refused (`r0` operand) | **INDEPENDENT / DEPENDENT, 0.03 s each** |
| `CallCallbacks --private-stack --sink indirect` | 0 sites | **2 trampoline sites** (UNKNOWN, first loss named) |

The other demo, `check --callee-summary`, `--inline-depth`, `--sink trap` and
`--depends-on` rows give the same answers in both rounds (0.03–0.09 s). Every
row with a changed answer is a round 6 feature or a fixed regression.

### Emerald index and ergonomics

The full Emerald index (`inspect --real --index-private-stack-values
--index-all`) is unchanged by round 6: 15,913 / 0 analyzed / failed, with
identical `query --stats`. Wall time is 65.8 s (round 5: 64.5 s), peak RSS
763,108 KiB (762,832), and the gzipped index is 1,947,175 bytes (the same).
GBA code has no computed calls, so M4's discovery changes do not apply, and
labels and register names are added only when queries print.

The blind ergonomics smoke runs on the final binary against that index:
- `Random` proves from a spec plus a `from_rom` contract (0.05 s).
- `Random --ram --depends-on 'bb0:r0:mem:0x020249c0:4'` is INDEPENDENT, and
  `…0x03005d80:4` is DEPENDENT.
- `CallCallbacks --sink indirect` reports 2 trampoline sites.
- `SanitizeItemId` exports from `--elf/--rom` and composes into
  `GetItemHoldEffect` (proved, 0.21 s).
- `query --indirect-tables` prints `gMain+0x0` with its owning callers.
- `inspect --format brief --index` annotates `CallCallbacks` bb1 with its four
  corroborated `gMain+0x0` targets.

The release smoke script passes 43 of 43 exit-code checks.

### Review findings, round 6

Every fix landed with a regression test that failed before it, except where
noted.

- **M1** (2 rounds). A cut path for an uninitialized read was also built for exact
  and inductive proofs (now only for binary-only queries).
- **M2** (3 rounds, 17 findings). Fixed:
  - export: unchanged results; SP alignment; link inside the body or an exit
    mismatch; spec window reads; region-end overflow; a bv65 parameter shift; null
    byte sources;
  - DRAT: partial proofs in certified mode, tombstone charging, linked artifacts;
  - proof directories: an early or missing manifest invalidation, and concurrent
    runs sharing a directory (now an exclusive lock);
  - demos: `--max-bytes` was not applied to demo regions.

  The single-input-snapshot and partial-proof fixes have no dedicated test. The
  last round's lock fix was not re-reviewed.
- **M3** (3 rounds). Fixed: private-frame stores bypassed the fixed-RAM overlay
  (P1, a false INDEPENDENT when the stack aliases a fixed address); immediates as
  register operands; the inline budget ignored return guards; an address range
  overflowed at `u64::MAX`; encoded stores lacked the RAM-completion guard. The
  trampoline-discovery gate is performance-only and has no test.
- **M4** (3 rounds). Fixed:
  - lifter and discovery: a delay slot writing `$ra` still produced a call (P1);
    computed calls lost static target recovery (P1); the index never queued
    statically recovered callees (P1);
  - caller-dead accounting at computed calls;
  - dossier and brief: dossier edges labeled local jumps; clean-view flags dropped
    at returns; snapshot proofs used for pruning;
  - candidate filtering and budgets: stored pointers filtered by the producer's
    context and before zero extension; a per-site budget not shared with hints;
    out-of-width observations.
- **M5, cross-milestone.** Solver/exact SAT (3 rounds, final verdict correct):
  the proof-directory lock followed links, and the DRAT work bound did not charge
  input indexing or proof literals. Receipts/verify/check (3 rounds): writable
  regions over matched ROM, over unmatched ROM padding and mirrors, and on the
  save bus (P1 each); receipts beyond the GBA address space made the project
  unloadable; standalone DRAT artifacts followed links. Analysis/index/lifters
  (3 rounds): call-target observations unlinked the synthetic resume; entry hints
  were missing from caller-dead accounting; observations and hints wider than the
  call's target operand were accepted. The fixes for each review's third round
  (the save bus; provenance-free resumes, now tracked explicitly) were not
  re-reviewed.
- **Open after three rounds:** `codeptr` keeps a stored code pointer only when its
  raw (zero-extended) or ABI-normalized value names an entry. A narrower
  sign-extending consumer (`sh 0x8000`, then `lh`, then `jalr`) is missed. This
  costs precision only, never a wrong edge. The review also reports that `verify`
  models a declared save-bus `ram` region as ordinary memory (not reproduced
  here); export refuses such regions.

### Limitations

- `fuzz_tv_s7_154` is still 4.6× slower than Z3 (exhaustive evaluation, not
  charged to `sat-smt`'s tick limit).
- Automatic Houdini still does not find the division helpers' Euclidean relation.
- SM64: the 17 `jalr` sites get no edges, and the 55 `jal` targets outside the
  mapped payload stay external.
- Computed calls recover static targets only from constants and read-only tables;
  the SAT/external resolvers are not consulted at calls.
- `check --depends-on` leaves outputs behind loops, calls, mutable loads and
  stack-pointer dependence unknown, and the first loss is named.
- Receipts preserve only the ABI projection; `verify --callee-summary` composes
  `--sat` proofs and replays.

## SAT/SMT round 5 (from `8d7ca89`)

Five milestones across `custom_ir` and `sat_solver`:
- **M1:** division continuation in `sat-smt`, the last four Emerald index failures, and Houdini clause work.
- **M2:** code-pointer evidence for indirect calls.
- **M3:** multi-register receipts, `verify --callee-summary`, and receipts for guests with input-dependent addresses.
- **M4:** `check --sink` and `--depends-on` (Probe B), a read-only region tree, and Probe C (reverted).
- **M5:** Tier-L lifter differentials, an expanded SM64 profile, a cross-milestone review, release benchmarks and this report.

Scoped `reviewer` subagents followed each milestone, and three more reviewed all
of them together at the end, each for at most three fix rounds.

| Repository | Commits | Milestone |
|---|---|---|
| `sat_solver` | `4d80593` | M1: fixed-bit exposure, ite base factoring, product distribution, division continuation lemmas |
| `custom_ir` | `bfc8419` | M1: 15,913 / 15,913 Emerald index, Houdini constant dedup and difference bounds, real hybrid Houdini |
| `custom_ir` | `238755d` | M2: code-pointer evidence, `Tag::CodePointer`, SAT-dead transfers |
| `custom_ir` | `6cbab6c` | M3: multi-register receipts, `verify --callee-summary` obligations, disjoint-access export |
| `custom_ir` | `5cbd8c9` | M4: `check --sink` and `--depends-on`, `RegionTree` |
| `custom_ir` | `1036b26` | M5: Tier-L native x86-64 and QEMU MIPS differentials, SM64 jal-target profile roots |
| `sat_solver` | `ebdb93d` | M5 review fix: contradictory domains answer `unsat` before interning constants |
| `custom_ir` | `d013fcd` | M5 review fixes: fail-closed composition, bounded joins and region trees, `--ram` scoped to dependence |

Offline gates on the frozen code (`custom_ir` `d013fcd`, `sat_solver` `ebdb93d`):
`custom_ir` `cargo test --locked --workspace` 1,091 passed, 27 ignored;
`sat_solver` `cargo test --workspace` 395 passed, 7 ignored. Release binaries:
`custom-ir` SHA-256 `ad854fa53e3f97f23d7078b8dd7bdea6c4cea08db14b8eb81c5802934a4278c5`,
`sat-solver` SHA-256 `28e7dcfcdab2b480633ed37744f2955de5435399f110667caa0fc110e1e7439e`.

**Interface changes.**
- `arch_common::CodePointer` and `Abi.code_pointer` (GBA interworking, MIPS O32,
  x86-64); `ir_analysis::codeptr` (indirect sites and target origins) and
  `ir_analysis::region::RegionTree` (`build` returns `Result`);
  `SliceGraph::backward_all`; `Tag::CodePointer`; receipts and L3 accept ABI
  argument registers as results.
- `ir_index`: format V4 (`CallEdge.location`; V2 and V3 still read), call-edge
  kinds `indirect:constant|table|table_run|field|param`, `IndirectProfile` in the
  run profile; `query --indirect-tables`, indirect callers and callees.
- `ir_sat`: `spec::reachable_call`, `spec::reachable_access` (both refuse DRAT
  mode), `Contract::validate_binary`, `sink::analyze`, `dep::analyze`,
  `check::Scope::ordinary_ram`.
- CLI: `verify --extra-results`, `verify --callee-summary DIR` (with `--sat` or
  `--replay`), `check --sink trap|device|indirect|block:bbN`, `check --depends-on
  BLOCK:%V:INPUT`, `check --ram` (dependence queries only).

### M1: division continuation, the full Emerald index, Houdini

`sat-smt` now exposes fixed leading and trailing bits of bounded variables,
factors a common base out of bounded ite trees, distributes products through
disjoint ORs, carry-free extensions and constant-leaf ites, and adds bounded
division continuation and residual-range lemmas (the [round 5 experiment
note](../sat_solver/docs/experiments/2026-12-06-sat-smt-round5.md) has the
solver tables). With these, round 4's multiplicative invariant proves the real
helpers:

| Real helper, `--inductive --invariant multiplicative`, 4 G ticks | Round 4 | Round 5 |
|---|---|---|
| `__udivsi3` | inconclusive (tick limit), 13.5 s | **proved, 0.20 s** |
| `__divsi3` | inconclusive (tick limit), 13.1 s | **proved, 0.41 s** |

The last four index failures (`RenderText`, `FontFunc_Braille`, `ScrCmd_givemon`,
`MEScrCmd_checkcompat`) were affine-projection budgets. A region whose exact
projection exceeds its budget now retries with widened shifting cycles before
the reduced-region fallback (12 widened regions on Emerald). Its rows are only
claimed derivable from translated steps, not equal to the exact fixpoint.
Withheld type summaries keep their known register interface.

| Emerald index (serial, release) | Round 4 binary | Round 5 | Round 5, `--index-sat-indirect` |
|---|---:|---:|---:|
| Analyzed / failed | 15,909 / 4 | **15,913 / 0** | 15,913 / 0 |
| Wall | 61.5 s | 64.5 s | 65.7 s |
| Peak RSS | 755,564 KiB | 762,832 KiB | 764,640 KiB |

Houdini gives a constant value only its `Const` clause, restores implied clauses
of dropped constants under a meter, and adds difference-bound (`DiffAtMost`,
`AtMostPlus`) and `Unshifted` clauses. Hybrid mode (`--inductive --houdini`,
only phase 3's core relation given) now runs on the real helper: `__udivsi3`
proves in 118.3 s (113 cut states, 36,914 candidates, 983 true in every run, 339
dropped by checker witnesses). Round 4 refused hybrid mode outside the fixture.
Automatic mode (`--houdini` alone) still does not prove it (1.5 s, exit 2).

### M2: code-pointer evidence for indirect calls

`ir_analysis::codeptr` finds indirect call sites (computed calls with a proved
context, and direct calls of pure register trampolines) and the origin of each
target: a constant, a read-only table, a writable field or an entry parameter. A
trampoline's target is its exit evaluated on the candidate value. The index
publishes them as call edges by kind, never as proved direct calls:

| Emerald, 563 indirect sites | Sites | Edges | Evidence |
|---|---:|---:|---|
| `indirect:constant` | 58 | 58 | proved constant code pointer |
| `indirect:table` | 6 | 65 | every entry the proved index bounds select decodes |
| `indirect:table_run` | 180 | 4,990 | read-only entries; target set incomplete |
| `indirect:field` | 65 (53 with targets) | 6,440 | code pointers stored to the loaded location |
| `indirect:param` | 1 | 11 | code pointers known callers pass |
| unclassified | 253 | — | — |

A table is exhaustive only when every selectable word decodes to a known entry.
Each function gets at most 4,096 edges, and an exhaustive set is published whole
or not at all. Every evidenced target counts as having an indirect caller, so
its caller-dead claims are withheld (2,701 → 2,639 among known callers). The
index grows from 1,880,602 to 1,947,175 bytes. `Tag::CodePointer` is required
on computed call and indirect jump targets and produced weakly on
pointer-width literals that decode to known entries. Residual transfers with an
exhaustive empty SAT target set count as resolved (none on Emerald).

### M3: multi-register receipts and `verify --callee-summary`

Receipts and L3 accept results in ABI argument registers. `verify --demo
HELPER --extra-results` exports a second result: libgcc's `r2` (the quotient's
magnitude) and the fixture's `r1` (remainder). Helper layouts are recognized
positively (the `Loop1` label or the fixture's bytes).

| Export (release, serial) | Time | Receipt |
|---|---:|---|
| `__udivsi3 --inductive --extra-results` (40 G ticks) | 36.4 s | inductive, results `r0`, `r2` |
| `__divsi3 --inductive --extra-results` (40 G ticks) | 52.0 s | inductive, results `r0`, `r2` |
| `CalculateChecksum --entry-range r1=0:4` | 0.06 s | `sat-smt` UNSAT (round 4: refused) |
| `CalculateChecksum`, full domain (`--max-blocks 100000`, 40 G ticks) | 17.2 s | `sat-smt` UNSAT |

`CalculateChecksum` exports because an exact query now proves that every
input-dependent access stays outside the receipt's private window
(`reachable_access`). Without the 40 G tick limit the `__udivsi3` export hit the
default limit on one of two runs (solver work depends on hash-map order).

The extra result did not pay off in the caller sweep. `check --callee-summary`
over all 452 direct callers of the three helpers (6 caller names select no
single ELF symbol) applies 488 calls with `r0`-only receipts and 483 with the
`r2` receipts: `__udivsi3` +1, `__divsi3` +4, `__modsi3` −9. A zero divisor
leaves `r2` at its entry value, so the `r2` receipts read `r2` as a parameter;
`r2` then becomes live before later division calls, and an earlier `__modsi3`
whose `r2` is unmodeled is kept. The rest are blocked by `r3` (libgcc's
`curbit`) and by conservative `r0`–`r3` liveness at later calls of unknown
arity. The final binary reproduces the M3 sweep exactly.

`verify --callee-summary DIR` proves the composed canonical L1 of a real ELF
function with the receipts substituted. It refuses contracts that observe what
the projection changes: free or writable folded image bytes, register outputs
outside the ABI results, callee-saved registers and SP, supplied preservation
of other registers, and erased windows outside unobserved RAM. A demo contract
is narrowed to the ABI projection and says so. Two SAT obligations come first:
no contract input reaches a guarded fallback call (`reachable_call`, with a
concretely replayed witness), and no access touches an erased callee window
(`reachable_access`).

| `verify --callee-summary` (release) | Result | Time |
|---|---|---:|
| `GetItemHoldEffect` over the exact `SanitizeItemId` receipt | proved | 0.19 s |
| `GetItemHoldEffect` over an `r0 ≤ 0x100` receipt | SUMMARY PRECONDITION MAY FAIL, witness `r0 = 0x101` (exit 2) | 0.09 s |
| `ConvertScaleParam` (`--elf`, full `r0`) over `__divsi3` | proved | 0.06 s |
| `GetTruckBoxYMovement`, full `r0`, over `__modsi3` (`r0 ≤ 0x1fffffff`) | MAY FAIL, witness `r0 = 0x1fffff88` (exit 2) | 0.06 s |
| … with `r0 ≤ 0x1fffff00` | obligations discharged, proved | 0.06 s |

### M4: sinks, dependence, regions, and Probe C

`check --sink trap|device|indirect|block:bbN` asks, per site, whether a SAT
witness reaches it (replayed in `ir-eval`) or UNSAT proves it unreachable, and
reports each operand's complete set (up to 8 values) or its unsigned extrema,
every value replayed. Machine returns count as returns only under
`--private-stack`. `check --depends-on BLOCK:%V:INPUT` (Probe B) runs two copies
of the function in one solver: UNSAT proves the value independent of the input
(a register, a bit range, a parameter or memory bytes), and a SAT witness
replays on both runs. Fixed-address bytes are shared between the runs only
under `--ram` (implied by `--private-stack`) and never past writes, input
callbacks or device effects.

| Emerald (`--real`, release) | Result | Time |
|---|---|---:|
| `Div --sink trap` | 2 sites reachable (lifter `trap[unimplemented]`) | 0.03 s |
| `SanitizeItemId --depends-on 'bb2:%136:reg0[16+16]'` | INDEPENDENT (proved) | 0.03 s |
| `SanitizeItemId --depends-on 'bb1:%9:reg0[0+16]'` | DEPENDENT, replayed | 0.03 s |
| `GetItemHoldEffect --depends-on 'bb0:%11:reg0[0+16]'` | DEPENDENT, replayed | 0.03 s |
| `CalculateChecksum --depends-on 'bb0:%21:reg1[2+14]'` | DEPENDENT, replayed | 0.03 s |

Probe B is kept: it proves non-interference where taint cannot (cancelled
values, masked bits) and gives concrete influence witnesses. It does not replace
may-dependence slicing: coupling doubles the encoded paths, and imprecise
stack-dependent paths, broad ROM windows, calls and loops leave final outputs
unknown (`CalculateChecksum`'s final checksum, `GetItemHoldEffect`'s table byte).

`RegionTree::build` gives dominators, loop nests (headers, latches, exits,
irreducibility), single-entry acyclic regions, shared exits and cross-jumped
tails, read-only over L0 or L1. It is checked against vertex-removal dominance
and mutual-reachability SCCs on 384 random CFGs, and bounded (2^22 retained
loop memberships, 2^26 dominator steps).

**Probe C (negative, reverted).** A prototype recorded a witness (rule, bindings,
replacement) for each extracted alias of 11 fact-free saturation rules, and a
144-line Lean checker validated them (warm check 119–235 ms per function, cold
about 0.8 s). On five Emerald functions it covered 4 of 45 rewritten definitions
(8.9%; 4 of 22 extraction roots), all `narrow-shift-mask`. Full pass-witness
validation would need the e-class derivations (congruence, guards, multi-step
chains) and their link to extracted SSA, not more local rule checks, so it is
not practical for round 6 in this form. The code was not committed.

### M5: lifter differentials and the SM64 profile

- **x86-64** (ignored test, native host execution of assembled stubs): 118,560
  seeded cases, 87,147 architectural snapshots compared, 0 mismatches, 2.9 s;
  23,024 cases check a write-free `Unimplemented` exit instead; only
  architecturally undefined flags are masked. No lifter bug found.
- **MIPS III** (ignored test, `qemu-mips64 -cpu R4000`, FR=1): 706 integer and
  COP1 cases, 0 residual mismatches. 88 FPR upper words and 12 stale FCSR cause
  bits are masked where QEMU's R4000 differs from the VR4300. Eight new default
  VR4300 tests cover COP1 branch snapshots, delay-slot exceptions, FPR cell
  halves, NaN classes, long conversion bounds, flush mode and cause bits.
- **SM64** ([`PROFILE.md` §7](PROFILE.md)): 2,300 linear `jal` targets in the
  mapped boot payload as project entries index 2,356 functions (2,301 analyzed,
  55 outside the payload) in 8.8 s and 100,640 KiB. 22 unsupported sites are
  `MFC0`, `MTC0` and `CACHE`; no COP1 instruction is unsupported.

### Emerald `verify`, round 4 against round 5

Release binaries, serial, one run each (`--max-ticks 4000000000` for the
inductive runs).

| Run | Round 4 | Round 5 |
|---|---|---|
| `__udivsi3 --inductive` | proved, 28.5 s | proved, 31.6 s |
| `__divsi3 --inductive` | proved, 39.8 s | proved, 49.7 s |
| `__modsi3 --inductive`, `r0 ≤ 0x1fffffff` | proved, 32.8 s | proved, 32.9 s |
| `__modsi3 --inductive`, `r0 ≥ 0xe0000001` | proved, 34.0 s | proved, 28.4 s |
| `__udivsi3 --inductive --invariant multiplicative` | inconclusive, 13.5 s | **proved, 0.20 s** |
| `__divsi3 --inductive --invariant multiplicative` | inconclusive, 13.1 s | **proved, 0.41 s** |
| `__udivsi3 --inductive --houdini` (hybrid) | refused (fixture only) | **proved, 118.3 s** |
| `__udivsi3 --houdini` (automatic) | not proved, 0.40 s | not proved, 1.53 s |
| `__udivsi3 --mutant` (1 G ticks) | inconclusive, 5.3 s | inconclusive, 5.2 s |
| `__udivsi3 --mutant`, 2 G ticks | counterexample, 5.9 s | **inconclusive, 10.4 s** |
| `__udivsi3 --mutant`, 4 G / 16 G ticks | — | inconclusive, 21.5 s / counterexample, 40.2 s |
| `__udivsi3 --inductive --mutant` | counterexample, 0.06 s | counterexample, 0.06 s |
| `GetItemHoldEffect` | proved, 0.25 s | proved, 0.25 s |
| `GetItemHoldEffect --proof-dir` (DRAT) | proved, 0.31 s | proved, 0.29 s |
| `CalculateChecksum` (4,096 bytes) | proved, 17.2 s | proved, 17.1 s |
| `CalculateChecksum --mutant` | counterexample, 1.06 s | counterexample, 1.06 s |
| Exports: `SanitizeItemId` / `__udivsi3` / `__divsi3` / `__modsi3` | 0.06 / 28.3 / 39.6 / 32.8 s | 0.06 / 31.4 / 49.8 / 32.9 s |

The `check --callee-summary` and `--inline-depth` rows of round 4 give the same
answers in both rounds (0.03–0.06 s). Two regressions are not resolved: the
`__udivsi3` mutant needs 16 G ticks instead of 2 G, and the quotient-invariant
`__divsi3` proof takes 25% longer. Neither changes an answer; neither was
bisected (`sat-smt`'s M1 rewrites change the blasted formulas, and M3 changed
the exact engine's path bookkeeping).

### Review findings, round 5

Each milestone review used scoped, neutral `reviewer` subagents on the diff.
Every fix landed with a regression test that failed before it, except where
noted.

- **M1** (3 rounds each). `sat-smt` fixed: sum cancellation rewrote inside an
  asserted anchor equality (P1; `unknown` instead of `unsat`); residual-bound
  lookups interned candidate terms and visited anchor-only comparisons; lookups
  for shared divisors are capped at 64 probes per identity. `custom_ir` fixed:
  skipped constant shift triples were unmetered (P1); restoration visited
  other-width peers; capped cut points were counted twice. Documented: widened
  projection rows are derivable, not exact; generation and restoration work
  bounds share one count.
- **M2** (3 rounds). Fixed: trampolines admitted on register dependence alone,
  a pc decoded as a stored pointer, register origins traced through host
  clobbers or a backedge into the entry block, entry registers substituted past
  the first iteration, unaligned table reads skipped in exhaustiveness proofs
  (all P1); unbounded table spans and field joins, joins blind to access size and
  byte order, wide literals classified by their low bits, unversioned edge
  fields, and a `CodePointer` requirement on SAT-dead jumps.
- **M3** (3 rounds). Fixed: erased callee windows the contract observes, folded
  image bytes that were not immutable, supplied non-ABI preservation silently
  dropped, misaligned or wrapping windows, receipts applied on a non-GBA bus
  (all P1); barriers and lowering failures that closed paths, witnesses without
  their memory, and fixture detection by elimination.
- **M4** (3 rounds). Fixed: fixed-address bytes coupled without a RAM contract
  and across input callbacks (P1, a false INDEPENDENT); return filtering that
  hid indirect sinks without `--private-stack` (P1); a per-run ROM byte budget;
  quadratic slice deduplication. Documented: `--sink trap` enumerates explicit
  trap operations only, not floating-point exception traps.
- **M5, cross-milestone** (3 reviewers, 3 rounds each). Fixed: `verify
  --callee-summary --proof-dir` claimed DRAT certification its obligations did
  not have (the reachability APIs now refuse DRAT mode); a contradiction could
  turn into `unknown` at the term limit; unwatched sites built overlap terms;
  caller-dead claims survived for indirect targets past the edge allowance;
  parameter-store values were copied unmetered (10,000 × 10,000 entries
  possible) and decoded per site; `RegionTree` was quadratic in memory and
  dominator steps; a full 64-bit index interval overflowed; `--ram` was shown
  as a memory contract for queries that ignore it (now refused there); composed
  counterexamples could not be replayed, and composed demos lifted the linked
  L0. The watch, join and slice metering fixes and the skipped L0 lift have no
  failing-before test (they change work, not answers). Documented: guarded
  specialization does not consult SAT-dead transfers before rejecting a
  surviving indirect jump (precision only; it falls back).

### Limitations

- The `r2` extra result loses 5 applications net; `r3` and conservative
  liveness at later calls block most kept helper calls.
- `__udivsi3 --mutant` needs 16 G ticks (round 4: 2 G); `__divsi3 --inductive`
  is 25% slower.
- Automatic Houdini still does not find the division helpers' Euclidean relation.
- Probe B leaves outputs behind loops, calls and broad ROM windows unknown.
- `verify --callee-summary` cannot certify with DRAT, and only composes
  `--sat` proofs and replays; receipts preserve only the ABI projection.
- SM64: no code-pointer sites were found (0), so its 1,044 unknown calls stay
  unresolved; 55 `jal` targets lie outside the mapped payload.

## SAT/SMT round 4 (from `cf69484`)

Five milestones across `custom_ir` and `sat_solver`:
- **M1:** Retypd scaling for the whole-ROM index.
- **M2:** a term limit, division/product rewrites and a propagation probe in `sat-smt`.
- **M3:** loop-invariant synthesis and per-obligation telemetry.
- **M4:** exact summary receipts composed by `check`, and an opt-in SAT closure of indirect transfers.
- **M5:** a cross-milestone review, release benchmarks and this report.

Scoped `reviewer` subagents followed each milestone, and three more reviewed all
of them together at the end. Each review stopped after at most three fix rounds;
what they left open is listed under the review findings.

| Repository | Commits | Milestone |
|---|---|---|
| `custom_ir` | `43c4b09` | M1: closure hubs, a specialization variant cache, summary fallbacks |
| `sat_solver` | `475f4ee` | M2: term limit, offset products, Euclidean uniqueness, `PropEngine` |
| `custom_ir` | `2eeeb3e` | M2: term budget in `ir-sat`, `verify --invariant multiplicative` |
| `custom_ir` | `4c16678` | M3: Houdini synthesis, obligation traces, `check` hints |
| `custom_ir` | `f6b0db1` | M4: exact receipts, `check --callee-summary`, `inspect --index-sat-indirect` |
| `sat_solver` | `67aed53` | M5 review fixes: term limit inside eager saturation, counters on early `unknown` |
| `custom_ir` | `7e1e169` `eeed62f` | M5 review fixes: planner-stable caller analysis with proven preservation, bounded requester metadata; term limit before folded obligations, metered Houdini generation, a preserved LR on export |

Offline gates on the frozen code (`custom_ir` `eeed62f`, `sat_solver` `67aed53`):
`custom_ir` `cargo test --locked --workspace` 1,018 passed, 24 ignored;
`sat_solver` `cargo test --workspace` 377 passed, 5 ignored.

**Interface changes.**
- `sat_smt::Config`: `term_limit` (default 4,000,000) with `Reason::TermLimit`;
  `gate_limit` now defaults to 5,000,000 (it was 50,000,000); `prop_steps`
  (default 64, 0 disables the probe). `sat-solver smt --prop-steps`, and `--stats`
  prints the term count.
- `ir_sat`: `Budget::Terms` ("term limit"); `spec::ExactLimits::max_terms`;
  `spec::synthesize` with `HoudiniOptions` and `HoudiniStats`;
  `LoopAnnotation::extra`; `spec::exact_traced` with `ObligationTrace`;
  `resolve::PathSatResolver::with_discovery_projection` for discovery.
- `ir_analysis`: `project::Verification::{ExactSmtUnsat, ExactExhaustive { domain_size },
  ExactInductive { queries }}` and `is_exact()`; `discover::EdgeEvidence::SatExhaustive`.
- CLI: `verify --invariant quotient|multiplicative`, `--houdini`,
  `--trace-obligations`; exact `verify … --export-summary DIR`; `check
  --callee-summary DIR`; `inspect --index-sat-indirect`.

### M1: the whole-ROM index

[`PROFILE.md` §6](PROFILE.md) has the full sweep. In short, on the frozen release
binary against round 3's:

| Emerald index | Round 3 | Round 4 |
|---|---:|---:|
| Analyzed / failed | 15,890 / 23 | **15,909 / 4** |
| Wall | 61.6 s | 63.2 s |
| Peak RSS | 601,556 KiB | 753,256 KiB |
| Retypd | 34.1 s | 33.8 s |
| Strided observations | 24,413 | 23,496 |

The target was 15,913 / 15,913. Four functions still fail on affine-projection
budgets (`RenderText`, `FontFunc_Braille`, `ScrCmd_givemon`,
`MEScrCmd_checkcompat`). The 1,000,000 live-row cap is unchanged. Memory rose
25% and strided observations fell 3.8%; `PROFILE.md` gives the causes.

### M2: `sat-smt`

The [round 4 experiment note](../sat_solver/docs/experiments/2026-12-05-sat-smt-round4.md)
has the solver tables. Answers are unchanged on the 1,096-query corpus, the 105
division/product queries and the 30 FP queries. The sequential corpus takes
1.19 s (round 3 1.25 s, Z3 11.17 s). The probe finds 24 of 32 generated models
(0.23 s → 0.02 s) and 7 of 13 FP counterexamples (`sat_div_mul_f64`: 455 ms →
0.8 ms).

The algebraic bridge did not deliver its target. With the multiplicative
invariant, `__udivsi3` and `__divsi3` stay inconclusive: at 4 G ticks per query
(13.8 s, 13.3 s) and at 20 G (61.1 s, 59.5 s, measured during M2). Round 3's
quotient invariant still proves them. `__udivsi3 --mutant` is not helped by the
probe either; it still needs a tick limit above the 1 G default (both rounds
find the counterexample at 2 G).

### M3: Houdini invariant synthesis

Concrete `ir-eval` runs from 48 sampled and edge-case entry states record each
cut point's values. Generic candidate clauses false in any run are discarded,
and the inductive checker drops clauses false at a replayed arrival until the
conjunction is inductive. Every proof is the checker's verdict on the returned
annotations. Release builds, offline fixture, hybrid mode (only the remainder
and quotient relations given):

| Fixture helper | Time | Candidates / true in all runs / kept | Inductive checks | Certificate |
|---|---:|---|---:|---|
| `__udivsi3` | 1.66 s | 12,235 / 249 / 239 | 11 | 131 queries, termination proved |
| `__divsi3` | 2.78 s | 11,157 / 344 / 316 | 14 | 164 queries, termination proved |
| `__modsi3` | 3.68 s | 11,590 / 330 / 300 | 13 | 164 queries, termination proved |

Synthesized clauses include `r1 == r1@entry`, `r1 == |r1@entry|` and
`r4 == r0@entry ^ r1@entry`. With no hand-written invariant at all, the tests
prove an accumulator loop and a framing loop. Automatic mode does not prove the
division helpers: on real `__udivsi3` it fails consecution from `bb26` after
0.39 s (2,095 clauses true in all runs, 1,027 kept), because no clause kind
expresses the Euclidean relation.
`--trace-obligations` reports each query's wall time, CDCL ticks, gates and
divider/multiplier refinements (not sampled for DRAT queries).

### M4: exact receipts and composition

An exact proof with termination (`ProvedEquivalent` with a `sat-smt` UNSAT,
exhaustive or inductive certificate; DRAT and partial proofs are not exported)
can be written as a summary receipt. A narrowed `--entry-range` becomes its
precondition, intersected with an existing one. Before writing, export runs an
abstract interpretation of the proved guest: the verify contract fixes the entry
SP and LR, so the guest must use SP only as a base for naturally aligned
accesses inside the receipt's private window, use the entry LR only to return
(or in stack slots, scratch registers and the continuation guards of its own
internal calls), and use no input-dependent non-stack address (one could alias
the window at the proof's SP only).

| Export (release, serial) | Time | Receipt |
|---|---:|---|
| `SanitizeItemId` | 0.06 s | `sat-smt` UNSAT |
| `__udivsi3 --inductive` | 28.9 s | inductive, 326 queries |
| `__divsi3 --inductive` | 40.3 s | inductive, 326 queries |
| `__modsi3 --inductive --entry-range r0=0:0x1fffffff` | 33.2 s | inductive, 326 queries; precondition `r0 ≤ 0x1fffffff` |
| `CalculateChecksum --entry-range r1=0:4` | 0.04 s | refused: input-dependent buffer address |

`check --callee-summary DIR` binds the project's receipts to the image, refuses
fuzz receipts, and substitutes the rest through the L3 machinery: a call whose
continuation reads a register the receipt does not model is kept, and a
precondition the static guard analysis cannot prove is guarded, with the
original call on the false edge. `check` then asks whether each such fallback
call is reachable. It also refuses an application that is not a same-mode call
from outside the callee's body, or that would make private a stack slot inside
the erased call's window.

| `check --private-stack` on real callers | Result | Time |
|---|---|---:|
| `GetItemHoldEffect --reach bb1` (no summary) | unknown: the call keeps the path inexact | 0.03 s |
| `GetItemHoldEffect --inline-depth 1 --reach bb1` | reachable | 0.03 s |
| `GetItemHoldEffect --callee-summary sanitize --reach bb0` | reachable; the substituted function is one block | 0.06 s |
| `SetSelectedMon --callee-summary udiv` | applied, reachable | 0.06 s |
| `ConvertScaleParam --callee-summary div` | applied, reachable | 0.06 s |
| `GetMoveTarget --callee-summary mod` | precondition proved at the call site, applied | 0.08 s |
| `GetFronterBrainSymbol --callee-summary mod` | guarded; the fallback call is unreachable (precondition holds) | 0.07 s |
| `GetTruckBoxYMovement --callee-summary mod` | guarded; MAY FAIL, witness `r0 = 0x1fffff88` (exit 2) | 0.06 s |

Over every direct caller in the index (sites; a few caller names do not select
one ELF symbol):

| Callee receipt | Callers checked | Applied | … unconditional / precondition proved statically / guarded | Kept: unmodeled register read / opaque event |
|---|---:|---:|---|---|
| `__modsi3` (`r0 ≤ 0x1fffffff`) | 134 | 65 | — / 33 / 32 (1 holds, 1 may fail, 30 unknown on imprecise paths) | 74 / 31 |
| `__udivsi3` | 122 | 103 | 103 / — / — | 63 / 27 |
| `__divsi3` | 243 | 294 | 294 / — / — | 103 / 30 |

Most kept calls are kept because the caller reads `r1`–`r3` after the call (the
remainder in `r1`, for example), which the receipts do not model.

`inspect --index-sat-indirect` closes 12 switch tables (133 targets): functions
with unresolved local transfers 734 → 722, residual sites 720 → 708, proved
direct calls 53,126 → 53,360, for +0.5 s and +4,788 KiB (PROFILE §6).

### Emerald `verify`, round 3 against round 4

Release binaries, serial, one run each (`--max-ticks 4000000000` for the
inductive runs).

| Run | Round 3 | Round 4 |
|---|---|---|
| `__udivsi3 --inductive` | proved, 28.3 s | proved, 28.8 s |
| `__divsi3 --inductive` | proved, 39.9 s | proved, 40.7 s |
| `__modsi3 --inductive`, `r0 ≤ 0x1fffffff` | proved, 32.6 s | proved, 33.4 s |
| `__modsi3 --inductive`, `r0 ≥ 0xe0000001` | proved, 33.8 s | proved, 34.7 s |
| `__udivsi3 --inductive --invariant multiplicative` | — | inconclusive (tick limit), 13.8 s |
| `__divsi3 --inductive --invariant multiplicative` | — | inconclusive (tick limit), 13.3 s |
| `__udivsi3 --mutant` (1 G ticks) | inconclusive, 6.9 s | inconclusive, 5.3 s |
| `__udivsi3 --mutant --max-ticks 2000000000` | counterexample, 5.9 s | counterexample, 6.2 s |
| `__udivsi3 --inductive --mutant` | counterexample, 0.06 s | counterexample, 0.06 s |
| `GetItemHoldEffect` | proved, 0.27 s | proved, 0.25 s |
| `GetItemHoldEffect --proof-dir` (DRAT) | proved, 0.31 s | proved, 0.29 s |
| `CalculateChecksum` (4,096 bytes) | proved, 17.6 s | proved, 17.5 s |
| `CalculateChecksum --mutant` | counterexample, 1.15 s | counterexample, 1.16 s |

### Review findings, round 4

Each milestone review used scoped, neutral `reviewer` subagents on the diff.
Every fix landed with a regression test that failed before it, except where
noted.

- **M1** (2 rounds). Fixed: a reflexive hub step; unmetered hub revisits;
  variants released before unscanned direct callers ran; an unmetered transit
  projection; selection counts for omitted instances; omission by instance
  position. Documented: callers that transform a forwarded key may miss a
  released variant (holding variants for them cost 1,115 selections and 890
  evictions for equal precision, so it was not adopted).
- **M2** (3 rounds). Fixed: term-limit leaks in preparation, the eager theory,
  certified CNFs, expansion paths, `known_zero` recursion, constant peeling and
  eager witnesses; an extract memo; a mixed-width rotation inverse in the probe.
  Documented: ROM overlay reads still lower one table read per level past the
  limit.
- **M3** (1 round). Fixed: a user's measure could be replaced and a zero round
  budget still checked (P1); measure widths, retrying either end of a failed
  step, unsampled cut points, the clause storage cap, shift semantics at
  `ctz = 0`, DRAT counters and zero-visit cut points.
- **M4** (3 rounds). Fixed: receipts proved at a fixed SP and LR applied at any
  call (the parametricity check); an erased call's stack writes hidden from the
  caller's frame (call windows); duplicate preconditions; SAT closure over a
  statically admitted unsupported target; non-stack addresses that alias the
  window at the proof's SP; misaligned stack bytes; SP offsets that wrap; stale
  dominator facts; stack-free receipts. Documented: a SAT proof that a residual
  transfer is unreachable, with no guard installed, suppresses its diagnostic,
  but the index still counts the jump unresolved (conservative).
- **M5, cross-milestone** (3 reviewers, up to 3 rounds each). Fixed: eager
  saturation for certified CNFs ran past the term limit (180,302 terms at a
  5,000 limit before the fix), in extensionality and ROM grouping too; an
  inductive proof whose obligations all folded stood past the term limit; a
  preserved LR could leave a constant equal to the proof's link; Houdini
  candidate scans were unmetered; CDCL counters were stale after an early
  `unknown`; a caller's analysis mode depended on which variants were resident or
  built; requester metadata was unbounded; and callers of planned callees
  carried callee-saved registers across calls on the ABI alone. The last fix
  costs precision (PROFILE §6). The Houdini metering and counter fixes have no
  failing-before test (they changed work, not answers). Documented: a withheld
  type summary also withholds the callee's known ABI interface (1 Emerald
  function); extensionality index sets of up to `ROM_EXTENSIONALITY_LIMIT`
  constants are built before the next term-limit check.

### Limitations

- 4 of 15,913 Emerald functions still fail indexing; peak RSS is 25% above
  round 3.
- The multiplicative invariant does not prove the real division helpers, and
  automatic Houdini mode cannot find their Euclidean relation.
- `spec::exact` does not substitute callee receipts; composition goes through
  `check` only.
- Exact export refuses guests with input-dependent non-stack addresses (all
  table and buffer readers), and receipts apply only at same-mode calls from
  outside the callee's body.
- The SAT indirect closure resolves 12 of 734 functions with unresolved local
  transfers; most residuals are return-like transfers.
- With `--max-ticks 1`, `check` can still answer from the propagation probe,
  which is bounded by its own step count (smoke check below).

## SAT/SMT round 3 (from `e8d49923ed`)

Five milestones on `sat-smt` and `ir-sat`:
- **M1:** division facts before dividers, and lazy wide products.
- **M2:** inductive loop verification.
- **M3:** clearer `check` answers.
- **M4:** QF_FP in `sat-smt`, and exact `Op::Fp` in `ir-sat`.
- **M5:** a final cross-milestone review.

Scoped `reviewer` subagents followed each milestone. The last pass found no
blocking defect under the stop rule set for it; see the review section below.

| Repository | Commits | Milestone |
|---|---|---|
| `sat_solver` | `bbc2389` `355f206` `b6664cf` `bff14ca` `5417aef` `fd95f50` | M1: division facts, lazy products, canonical products; `sat-cdcl` checks assumptions by propagation before root preprocessing; review fixes |
| `custom_ir` | `123b3ab` `8b904b2` `d661924` | M2: `spec::exact` proves loops inductively from contract annotations; `verify --inductive`, `--entry-range` |
| `sat_solver` | `ee20720` `76b10a6` `69e53e8` `bfce234` `5cdac3a` | M2 support: shared divider rows, the `\|x\|` pattern, definitions, bounded narrowing; review fixes |
| `custom_ir` | `5895c01` `2ca88d6` `a1d87bc` `fff22bb` `054ce2c` `426d9ab` `e54dd23` | M3: named unknown reasons; signed and value-to-value `--assert`; table-cap attribution |
| `sat_solver` | `c3ca377` `2f0f86a` `b2a01f5` `77de338` `7822ea5` `0a859ec` | M4: QF_FP (soft-float reference, special-value domain, circuits, SMT-LIB2); review fixes |
| `custom_ir` | `d435f03` `103b2d3` `7c6116f` | M4: `Op::Fp` lowering with flags, policies and traps in `path`, `spec::exact` and RAM-TV; FP SMT oracle in `ir-fuzz` |
| `custom_ir` | `8d34d8e` `c90e284` `dabcc28` `98deb8e` `6819a5d` `6a89bf8` `4c86169` `4a903e0` `21791b5` | M5 review fixes (FP completion guards and traps, witness input replies, trapping blocks in slices) |
| `sat_solver` | `026409d` `3e8ee7e` `87af188` `0c4c3bd` `8b03ab2` `7f64b43` `4cf9269` `02bc15c` `1a5d839` `650b443` `18e9391` `f5f43af` `9a8907b` `cd6b964` `da56828` `5f84365` `91b4246` `cd7debc` `0c09e60` | M5 review fixes: bounded rewrites, shared memos, the certified Ackermann pair search and its meter |
| `sat_solver` | `e93136e` | Found by the benchmarks: word subtraction back to round 2's encoding (below) |
| `custom_ir` | `89f9116` `baa32d2` | Invariant experiment: `__modsi3` annotations state the divisor's alignment, so its guarded ranges prove at 2 G ticks per query; the RAM-TV module doc on floating point |

Offline gates at the end: `custom_ir` `cargo test --locked --workspace` 988
passed, 24 ignored; `sat_solver` `cargo test --workspace` 359 passed, 4 ignored.

**Interface changes.**
- `sat_smt::Config`:
  - `lazy_division_width` now defaults to 8 (it was 32);
  - new `lazy_mul_width`, default 8.
  - New counters `Stats::div_axiom_lemmas`, `mul_refinements` and `mul_congruence_lemmas`.
- `sat_smt` floating point:
  - `Sort::Fp(Format)` and `Sort::RoundingMode`;
  - `Format::new` (fields private; `eb()`/`sb()` accessors; `MAX_SB = 16381`);
  - `FpOp`, `RoundingMode`, `Rounded`, and the reference evaluator `fp::soft`.
  - `sat-solver smt` reads `QF_FP`, `QF_BVFP`, `QF_ABVFP` and `QF_AUFBVFP`.
- `ir_sat::spec`:
  - `Contract::loops: Vec<LoopAnnotation { header, invariant: Predicate, variant: Option<Measure>, split: Option<Split> }>`, with `CutValue::{Entry, Register, Param, Memory, EntryMemory}` naming the state at a cut point.
  - `Certificate::Inductive(InductiveProof { cuts, termination, queries })`.
  - `Verdict::InvariantFailed` names one of the `Obligation`s: `Initiation`, `Consecution`, `Termination`, `Postcondition`, `Fault`, `SplitRange`, `UncutCycle`.
  - CLI: `verify --demo NAME --inductive`, and `--entry-range rN=LO:HI`.
- `ir_sat::path` / `check`:
  - `Budget::{Blocks, Ops, Gates, TableBytes, Calls, Ticks, Refinements}`;
  - `Unknown::{Budget, Unsupported, Imprecise, Incomplete}` inside `Verdict::Unknown` and `Answer::Unknown`;
  - `Witness::values` and `Witness::inputs` (the input replies a witness needs);
  - `Limits::default().max_ticks` raised from 50 M to 200 M.
  - `check --assert` takes `s<`, `s<=`, `s>`, `s>=`, negative and wide literals, and a value on the right.
- `Op::Fp` is exact in `path`, `spec::exact` and RAM-TV. A trap is an unsuccessful path, except in RAM-TV, which refuses a reachable trap. A block whose FP operation has a literal rounding mode of 4 or more always traps, so it never completes.

### Emerald `verify`

Release builds of the frozen commits, on the same machine, two processes at a
time:
- "Round 2" is `e8d49923ed` with `sat_solver` `f68b158d9f`;
- "Round 3" is `89f9116` with `e93136e`.

Each row is one run. "Big" means `--max-blocks 4096 --max-states 200000 --max-ticks 20000000000`.

| `custom-ir verify --demo … --real` | Round 2 | Round 3 |
|---|---|---|
| `__udivsi3`, big | inconclusive (tick limit), 72.2 s | inconclusive (tick limit), 72.0 s |
| `__divsi3`, big | inconclusive (tick limit), 75.9 s | inconclusive (tick limit), 78.9 s |
| `__modsi3`, big | counterexample, 12.7 s | counterexample, 10.9 s |
| `__udivsi3 --mutant` | counterexample, 3.6 s | **inconclusive (tick limit)**, 7.9 s; counterexample in 6.2 s with `--max-ticks 2000000000` |
| `__divsi3` / `__modsi3 --mutant` | counterexamples, 2.2 / 3.9 s | counterexamples, 2.1 / 2.1 s |
| `GetItemHoldEffect` (DRAT) | 0.30 s (0.40 s) | 0.25 s (0.30 s; `drat-trim`: VERIFIED) |
| `CalculateChecksum`, whole 4096-byte buffer, big | proved, 30.0 s | proved, 18.1 s |
| `CalculateChecksum --mutant`, big | counterexample, 1.8 s | counterexample, 1.2 s |

The round 3 rows below use `--inductive`, which round 2 lacks. Each query is
capped at `--max-ticks 4000000000` unless a row says otherwise. Each
certificate holds 326 obligation queries, all `sat-smt` UNSAT, with termination
proved.

| `custom-ir verify --demo … --real --inductive` | Round 3 |
|---|---|
| `__udivsi3` | **proved**, 28.3 s (cuts at the three loop heads) |
| `__divsi3` | **proved**, 39.7 s |
| `__modsi3 --entry-range r0=0:0x1fffffff` | **proved**, 32.7 s; at 2 G ticks per query, 32.4 s |
| `__modsi3 --entry-range r0=0xe0000001:0xffffffff` | **proved**, 34.0 s; at 2 G ticks per query, 33.5 s |
| `__modsi3 --entry-range r0=0x20000000:0x3fffffff` | counterexample, 38.3 s: r0 = 0x30000000, r1 = 1 returns 0x20000000 |
| `__modsi3 --entry-range r0=0x20000000:0x20000000` and `r0=0xe0000000:0xe0000000` | inconclusive (tick limit on obligations from bb59), 15.6 / 15.0 s; at 20 G ticks per query, 108 / 119 s |
| the three helpers `--mutant` | counterexamples, < 0.1 s each |

The loop invariants are the contract's annotations, stated per loop phase of
the libgcc routines (`ir-cli/src/verify/demo/loops.rs`); only the ELF and ROM
were read. Both counterexamples (the big `__modsi3` row finds r0 = 0x30000000,
r1 = −1) are replayed concretely in `ir-eval`. Each is the defect round 2
recorded for this image's `__modsi3`, which lacks later libgcc's
early-termination test. The two single-value checks at the edges of the bad
range stay open.

**Invariant experiment.** Six variants were measured on the three helpers: a
wider multiplicative identity with alignment facts, signed facts, grouped
phases, phase markers, an extra cut, and scaled bounds. Only the alignment facts
for `__modsi3` were kept (`89f9116`): the shift count `k = ctz(r3)` is a
multiple of 4 in phase 1, and in phases 2 and 3 `k <= 28` holds unless the
divisor before the last shift was
below n. The guarded ranges then prove at 2 G ticks per query, with largest
queries of 1.87 G and 1.82 G; before, they needed 3.24 G and 2.08 G. The facts
are checked like any annotation (initiation and consecution), so a false one
gives a counterexample or `InvariantFailed`, never a proof. No variant helped
`__udivsi3`, `__divsi3` or the two single values; the extra cut turned the bad
range's counterexample into an `InvariantFailed`, and was dropped.

**A regression the benchmarks found.** On the frozen review commit `0c09e60`,
the three mutant searches above were 2.8× to 24× slower than round 2's;
`__udivsi3 --mutant` went from a counterexample to the tick limit.

Bisected with instrumented builds, the cause is not the division facts, lazy
widths, divider rows or variable elimination. It is `ee20720`, which encoded
every word subtraction on the comparator's borrow chain. The loop proofs
needed that sharing only inside dividers. With round 2's `a + ~b + 1` restored
(`e93136e`), conflicts fell for `__divsi3 --mutant` from 34,318 to 743, and
for the big `__modsi3` from 532,579 to 101,205. Corpus, division and FP answers
are unchanged, and the inductive proofs still hold.

`__udivsi3 --mutant` still needs 1.12 G work ticks where round 2 needed
0.51 G; the default limit is 1 G. Fixture mutants move in both directions
under either encoding, so this is search variance, and no deterministic test
pins it.

### `custom-ir check`

`--reach bb1 --inline-depth 1 --private-stack` on the real ROM, for
`GetItemHoldEffect`, `GetItemHoldEffectParam`, `GetItemPrice`, `GetItemPocket`,
`GetItemType` and `GetItemImportance`: every getter is reachable with the same
witness (r0 = 0x81) as round 2, in 0.03 s each.

Round 3 changes what `check` says when it cannot answer:
- an unknown names its reason: a budget (`UNKNOWN (tick limit)`, and likewise
  block, op, gate, table byte, call or refinement limit), unsupported semantics,
  an imprecise path, or solver incompleteness;
- bounds report `partial (call limit): bounds sound`.

`--assert` compares signed values, wide or negative literals, and two values of
one width in scope.

The default tick budget rose from 50 M to 200 M; discovery and inspection keep
50 M. `inspect --real --symbol AgbMain --max-functions 1024 --format dossier`
takes 8.97 s against round 2's 9.12 s. One record's sample query count differs
(11 against 13); every result field is the same.

The whole-ROM index is byte-identical to round 2's (15,913 function records,
1,896,593 bytes) in 59.8 s, against 61.5 s.

### `sat-smt` against Z3 and round 2

All three solvers gave identical answers on the 1,096-query corpus,
regenerated at `e8d49923ed`. Times are sequential, best of three.

| | Round 2 `sat-smt` | Round 3 `sat-smt` | Z3 4.15.3 |
|---|---:|---:|---:|
| Total | 2.34 s | 1.18 s | 11.02 s |
| p50 / p99 / max | 1.0 / 16.1 / 138.7 ms | 0.9 / 2.9 / 24.7 ms | 8.9 / 27.0 / 42.8 ms |
| Slower than Z3 | 14 queries (4 above 50 ms) | 1 (24.7 ms against 9.0 ms) | — |

With 12 concurrent processes the totals are 2.74, 1.38 and 14.49 s.

**Round 2's four 67–139 ms queries** take 1.5–2.8 ms now. Their assumptions are
refuted by unit propagation before `sat-cdcl`'s one-time root preprocessing,
where they used to spend 29–56 M ticks.

**105 synthetic division and product identities,** 8 to 64 bits, 25 s timeout:

| Solver | Solved | Time |
|---|---|---|
| Round 2 | 77 | 39.67 s on the 75 that all three solve |
| Round 3 | all 105 | 0.09 s on those 75; slowest query 3.9 ms |
| Z3 | 82 | 79.89 s on those 75 |

**30 QF_FP properties** (`f32`/`f64` arithmetic, conversions, comparisons):
- Round 3 and Z3 decide the same 27 with the same answers, in 7.7 s against 38.3 s.
- Both time out on `add` commutativity at `f64` and on monotonicity of `add`.

Setup and raw rows:
[`sat_solver/docs/experiments/2026-12-05-sat-smt-round3.md`](../sat_solver/docs/experiments/2026-12-05-sat-smt-round3.md).

### Review findings, SAT/SMT round 3

Each scoped reviewer had its own worktree and a neutral brief, and reviewed
statically. Every finding below has a regression test that fails on the commit
before its fix, except where noted.

| Area | Finding | Resolution |
|---|---|---|
| M1 division facts | A Euclidean fact could cost a round it could not change; facts queued earlier still charged; product congruence was duplicated; slicing a shared DAG was exponential | Facts are checked against the candidate (`candidate_value`) and charged only when queued in that round; `extract` is memoized |
| M1 `sat-cdcl` probe | A limit reached inside the assumption probe, a root conflict it found, or a stop flag it observed was lost | The probe reports Refuted, Open or Stopped and polls limits; a root conflict marks UNSAT. A stop flag cleared between two polls has no single-thread repro |
| M2 inductive | The base join dropped values; entry-cut initiation, registers between cuts, split width and entry-range widening were unsound or too weak; a huge split allocated; spec trap replay failed | Per-cut entry states, must-defined registers, exact split widths, a subset check for entry ranges, `SpecFailed` |
| M2 solver support | Definitions resolved non-transitively, then quadratically; the one-bit rewrite recursed and repeated per path | Resolved after collection (acyclic, post-order); explicit stack and memo |
| M3 `check` | Seven rounds: assertions validated before a vacuous proof; wide constants; table-cap attribution needing coverage per address and a split between capped and uncapped losses | `width_at_terminator` dominance scope; capped loads carry their mapped-address coverage; the `Independent` rule |
| M4 QF_FP | `roundToIntegral` domain overflow in tiny formats; huge intermediate widths; public `Format` fields; `fp.*` names not reserved; `fp.neg(fp.neg x)` lost the canonical NaN; FP operands outside the slice | `MAX_SB = 16381`, private fields, reserved names, canonical NaNs; FP operands seed the path projection |
| M5 `ir-sat` FP | Stack-dependent FP completion was witnessed; selected loads skipped RAM checks; witnesses lacked input replies; unread FP results were charged in full; guaranteed traps (literal rounding mode ≥ 4) still fed slices and budgets | FP completion guards; `Witness::inputs`; completion-only lowering; `Plan::completes` cuts trapping blocks from the plan and the slice view |
| M5 `sat-smt` rewrites | Deep chains overflowed the stack (products, slices, `bv_eq` peeling, nested flattening, mask splitting, candidate values); shared conjunctions, recoveries and word programs were walked once per root | Shared descent bound (`REWRITE_DEPTH`), iterative loops, `FLATTEN_ARGS = 64`, visited sets and shared memos |
| M5 certified Ackermann | Over eleven rounds, the pair search for eager congruence lemmas (DRAT mode only) met compact inputs costing quadratic time or memory: buckets, patterns, wildcard copies, a skewed position order, unmetered lemma construction | Pairs with distinct constants at some argument are skipped. The search is charged to a work allowance of `max(gate_limit, 2^24)` units; running out is `GateLimit`, never a proof. Lemmas compare arguments without rewriting |

Rounds:
- M1: 5 fix rounds.
- M2: solver 5 rounds, inductive 3.
- M3: 7 rounds (4, 3, 2, 2, 2, 1, 0 findings).
- M4: 3 rounds (4a), 4 (4b) and 2 (4c).
- M5 `check`: findings 5, 3, 2, 1, 2, 1, 1, 1, then nothing.
- M5 inductive: 1, 1, then nothing.
- M5 solver: 18 rounds. Two findings were pushed back (precision under a zero refinement budget, below) and one was dismissed with a measurement.

The solver reviewer proposed replacing the certified pair search with a Beneš
permutation network. It was declined: a congruence refutation would have to
cover every switch setting, which risks DRAT proof size on ordinary checks.
The meter closes the class instead. The final pass was judged against a fixed
bar: soundness, metering of all superlinear work, and Unknown as the only
failure. After it, the code was frozen.

**Deviation from the brief (accepted).** M2 does not reject uncut cycles
statically. The lifter's internal-return dispatch makes syntactic cycles in
every helper that the contract makes infeasible. Each back edge that avoids
every cut becomes an `Obligation::UncutCycle`, which must be UNSAT; a
reachable one is `InvariantFailed(UncutCycle)` with a replayable step.

Not achieved or deferred:
- `__udivsi3 --mutant` needs a 2 G tick limit (above).
- The `__modsi3` checks at exactly r0 = 0x20000000 and 0xe0000000 stay
  inconclusive at 20 G ticks per query.
- Exact `__udivsi3`/`__divsi3` without loop annotations still stop at the tick limit.
- Lazy precision under `max_refinements = 0`: a lazy product's known-zero middle
  bits, and a lazy divider's fresh bits, can make an answer Unknown that eager
  encoding decides. The divider case matches round 2. With the default budget,
  one refinement round resolves both.
- Certified Ackermann: an input whose pair search exceeds the allowance answers
  Unknown (`GateLimit`), where round 2 eventually answered after quadratic work.
  Raising `gate_limit` raises the allowance. Compatible pairs within it still
  get one lemma each, as in round 2. Normalizing a premise's conjunction adds
  a logarithmic factor the meter does not count.
- FP is excluded from the Lean and SMT-LIB2 export paths of `ir-fuzz`. Its FP
  oracle is `sat-smt` against `ir-eval`.
- Lazy congruence for FP operations was not done: FP circuits are eager.

## SAT/SMT round 2 (from `d243300589`)

Four milestones on `sat-smt` and `ir-sat`. Wide division was the slow tail of
`sat-smt`, and it is now generic: lazy, cheaper and rewritten. Exact
verification and RAM translation validation (RAM-TV) merge paths that
reconverge. `custom-ir check` gains source names, private-stack store slices and
`--inline-depth`. RAM-TV checks calls against explicit callee contracts. Five
rounds of scoped `reviewer` subagents followed; the last found nothing.

| Repository | Commit | Milestone |
|---|---|---|
| `sat_solver` | `7bf602730f` | M1: lazy dividers of 32+ bits with symbolic divisors; `(q, r)` sharing; dividers on significant bits; relational constant-divisor encoding; division rewrites; read-over-write through ite arrays |
| `custom_ir` | `6a08f6d70e` | M2: `crate::frontier` (states keyed by back-edge epoch and RPO rank); merging in `spec::exact` and RAM-TV |
| `sat_solver` | `2b8a883823` `66b877b4eb` `9129b89054` `23a0303306` | Merged-state support: memoized ite-array reads; folding over ite trees of constants; `(x + c1) − (x + c2)`, also branch by branch through ites |
| `custom_ir` | `f960446c09` | Merge review fixes; M3: private-stack store slices, `text::parse_with_names`, `inline::inline_call`, `check --inline-depth` |
| `custom_ir` | `7d6d6456e3` | M4: `RamContract::calls` (callee bodies, opaque calls), replay of both |
| `sat_solver` | `92bd517a87` `7b5c62faef` `073eb0f1e8` | Review fixes (lazy-division refinement, offset folds, eager ROM reads) |
| `custom_ir` | `b3eca7f8cd` `ff69792209` `46f8e6c9e6` | Review fixes (see below) |

Offline gate at the end: `cargo test --locked --workspace` 941 passed, 24
ignored; `sat_solver` `cargo test --workspace` 279 passed.

**Interface changes.**
- `sat_smt::Config::lazy_division_width` (default 32; `certified_cnf` stays
  eager). New counters `Stats::div_refinements` and `div_congruence_lemmas`, and
  `RomTable::touching`.
- `RamContract` gains `calls: Option<CallContract>`:
  `CallContract { bodies: BTreeMap<Address, Function>, opaque: Option<OpaqueCalls> }`
  and `OpaqueCalls { arguments, preserved }`. `RamOutcome` gains `calls` and
  `RamCounterexample` gains `call_results`.
- `ir_passes::inline::{inline_call, Inlined, CalleeReturn, is_acyclic}`;
  `ir_core::text::parse_with_names`.
- `custom-ir check --ir` accepts block labels and `%names` besides `bbN`/`%N`;
  `check --real --inline-depth N`.
- `ExactLimits::max_states` and `RamLimits::max_states` count expanded (possibly
  merged) states. `max_blocks` clips each path at its own block count, even
  inside a merged state.

### Emerald `verify`

Both columns are release builds on the same machine: "before" is `d243300589`
with `sat_solver` `ba91b50090`; "after" is `46f8e6c9e6` with `073eb0f1e8`. Each
row is one serial run. Rows marked † come from a batch of 12 concurrent
processes. "Big" means `--max-blocks 4096 --max-states 200000 --max-ticks 20000000000`.

| `custom-ir verify --demo … --real` | Before | After |
|---|---|---|
| `__udivsi3` | inconclusive (path budget), 0.13 s | inconclusive (tick limit), 7.5 s |
| `__udivsi3`, big † | inconclusive (symbolic work budget), 1.0 s | inconclusive (tick limit), 80 s |
| `__divsi3`, big † | inconclusive (symbolic work budget), 1.2 s | inconclusive (tick limit), 85 s |
| `__modsi3`, big | inconclusive (path budget), 2.4 s | **counterexample**, 12.1 s |
| `__udivsi3` / `__divsi3` / `__modsi3 --mutant` | inconclusive (path budget), ≈0.1 s each | counterexamples, 2.9 / 1.9 / 3.1 s |
| the same mutants, big | inconclusive / inconclusive / counterexample, 0.9 / 1.1 / 2.6 s | counterexamples, 0.8 / 0.7 / 0.5 s |
| `GetItemHoldEffect` (DRAT) | 0.29 s (0.34 s) | 0.30 s (0.38 s) |
| `CalculateChecksum`, length bound 256 | proved, 0.14 s | proved, 0.13 s |
| `CalculateChecksum`, length bound 1024, big | proved, 1.30 s | proved, 1.26 s |
| `CalculateChecksum`, whole 4096-byte buffer, big | proved, 32.6 s | proved, 26.9 s |
| `CalculateChecksum --mutant`, big | counterexample, 1.88 s | counterexample, 1.63 s |

Merging lets the division helpers explore every path. The tick limit is now
the solver's, not a path or work budget, so `__udivsi3` and `__divsi3` remain
unproved.

The `__modsi3` counterexample is replayed concretely in `ir-eval`. With r0 =
0x60000000 and r1 = 1, the ROM routine returns 0x60000000, but the remainder is
0. An earlier run found r0 = 0x28000000 returning 0x20000000. A hand check of
the disassembly confirmed it: this image's libgcc `__modsi3` lacks the
early-termination test of later libgcc. This is a property of the ROM, not of
the lift. The bounded runs (256, and 1024 without big limits) and
`GetItemHoldEffect --mutant` ("spec replay: unmapped access") behave as before.

### `custom-ir check`

`--reach bb1` on the real ROM, for `GetItemHoldEffect`,
`GetItemHoldEffectParam`, `GetItemPrice`, `GetItemPocket`, `GetItemType` and
`GetItemImportance` (each 0.05–0.07 s; every getter behaves the same):

| Flags | Before | After |
|---|---|---|
| none | unknown (exit 2) | unknown (exit 2) |
| `--private-stack` | unknown | unknown |
| `--inline-depth 1` | — | unknown |
| `--inline-depth 1 --private-stack` | — | **reachable** (r0 = 0x81), exit 0 |

Each getter's entry block calls `SanitizeItemId`, and bb1 is the call's
continuation. Without inlining, the call makes the path inexact. With the callee
inlined, the path still crosses the getter's stack spills, which stay exact only
with `--private-stack`.

### RAM-TV with calls

Before this round, RAM-TV rejected every call. The `ram_equiv` cases (all 21
run in 1.1 s):

| Case | Contract | Result |
|---|---|---|
| mem2reg promotion of a spill across an opaque call | private frame | equivalent |
| the same | flat RAM | mismatch (the callee may overwrite the spill), replayed |
| argument register, visible RAM, clobbered register differ at the call | opaque | mismatch each, replayed |
| helper call vs inline `sdiv` | callee body supplied | equivalent; unguarded or wrong body: replayed mismatches |
| 128-byte frame on an 8-bit SP, spill at the frame's bottom | opaque, private frame | difference found; SP below the frame is an error unless no input reaches it |
| computed target equal to a supplied body | opaque | error ("a computed call target may name a callee body") |
| call without a contract, recursive body | — | rejected |

### `sat-smt` against Z3 and round 1

On the 1,096-query corpus, regenerated at `d243300589`, all three solvers gave
identical answers. Times are sequential, best of three.

| | Round 1 `sat-smt` | Round 2 `sat-smt` | Z3 4.15.3 |
|---|---:|---:|---:|
| Total | 4.74 s | 2.30 s | 11.32 s |
| p50 / p99 / max | 1.0 / 116.1 / 303.0 ms | 1.0 / 16.5 / 133.8 ms | 9.2 / 28.3 / 49.2 ms |
| Slower than Z3 | 40 queries (20 above 50 ms) | 14 (4 above 50 ms) | — |

The four queries still above 50 ms have no division work left. They are
conflict-free refutations that spend 29–56 M `sat-cdcl` work ticks. With 12
concurrent processes the totals are 6.32, 2.88 and 15.50 s. Setup, the
constant-divisor encoding comparison and raw rows:
[`sat_solver/docs/experiments/2026-12-04-sat-smt-round2-division.md`](../sat_solver/docs/experiments/2026-12-04-sat-smt-round2-division.md).

### Review findings, SAT/SMT round 2

Each scoped reviewer had its own worktree and a neutral brief covering
semantics, contracts and invariants. Three first-round reviewers (state
merging, path merging, division) stopped on the provider's content filter.
Their areas were reviewed again with narrower briefs that completed. Every row
below has a regression test that fails on the commit before its fix.

| Area | Finding | Resolution |
|---|---|---|
| merge depth | A merged state charged its longest path's block count to every path | `frontier::Depths` keeps each count with its condition and clips exactly the paths a per-path run clips |
| RAM-TV merge under a private stack | Frame assumptions are read off address terms, and a merged term does not fold like a per-path one. A phi of constant addresses looked stack-derived; `ite(c, sp, sp + 8) − sp` kept SP. A fresh merge variable with a provenance check fixed the first case only | Under a private stack, RAM-TV does not merge |
| merged dead arms | Arms only a solver rules out reached unsupported operations (errors), spent state budget, lost ROM address bounds in DRAT mode, and lowered a 65,535-bit `adc` whose carry exceeds the solver width | `unreachable_or` drops arms no input reaches and reports an inconclusive solver as inconclusive. Same-base offset folds also apply through ites. Eager ROM reads fall back to the addresses that touch the table. Carry chains at the width limit have no lowering |
| `sat-smt` ite reads | Nested ite arrays sharing a base were read once per path (exponential) | Memoized per (array, index) |
| `sat-smt` lazy division | Retiring the lazy terms of earlier checks left UF and array model entries keyed by wrong quotients. Later, a congruence lemma that simplifies to true repeated the same candidate forever after `pop`. A deep ite chain overflowed the offset fold's recursion | Every lazy term is checked, but only the current check's terms are charged. Each pair gets one lemma, else a divider is encoded. The fold has a node budget |
| RAM-TV calls | A computed target naming a body was treated as opaque. Frame bytes kept at a call were derived from the sign bit, beyond the frame. A dead call below the frame was rejected. Packing call arguments into one word overflowed the solver width | Error unless no input reaches it; depth must lie inside the frame; frame checks go through `unreachable_or`; event values are separate words |
| `inline_call` | A callee that never returns left an unreachable continuation. Value IDs overflowed, and later ran out while lower ones were free. `check` did not remap queued call sites | Unreachable blocks pruned; free IDs allocated lowest first; sites remapped |
| `check` under a private frame | Stores outside tracked cells did not narrow the path by their faults, so a store that always faults still allowed a witness after it. Unused narrow addresses ignored zero-extension | Both narrow the path by RAM validity, or the path is marked imprecise |
| `check` names | A label spelled `bbN` counted as ambiguous with no block N; `bb4294967296` failed to parse | Ambiguous only if block N exists; an unparsable number resolves as a label |

Rounds: the first area reviews found 3 (merging) and 2 (division) defects. The
follow-ups (solver, merging, calls/`check`) found 1 + 3 + 6, then 2 + 3 + 4,
then a documentation note + 0 + 1, then nothing. Checked and found consistent:
per-path clipping, fault snapshots, event ordinals, exact store resumptions,
the concrete replays, SMT-LIB2 division semantics of the lazy dividers, and the
touching-address ROM encoding (multi-byte reads, both byte orders, tables past
2⁶⁴ − 1).

Not achieved or deferred:
- `__udivsi3` and `__divsi3` stay unproved at the tick limit.
- RAM-TV does not merge under a private stack, so per-path validation is the
  route to re-enabling it.
- Arms only a solver rules out still count against the state budget of merged
  exploration.
- Opaque calls assume the callee touches no frame bytes the caller keeps
  (`[sp, entry sp)`), and that the caller has published no frame address.
  No escape analysis checks either assumption.
- Loads after a push still over-approximate their SP dependence structurally,
  as before this round.

## SAT/SMT round 1 (from `b52c4f0a1e`)

Z3 left the offline tiers. The sibling `sat_solver` checkout gained `sat-smt`,
a word-level `QF_AUFBV` solver over `sat-cdcl` with first-class ROM tables, and
`ir-sat` now runs every SMT-LIB2 suite, exact contract verification, a new RAM
translation validator, path projections and the new `custom-ir check` on it.
Z3 stays an independent cross-check in tier 2; `tools/verify_rules.py` and
`tools/verify_equiv.py` are unchanged. Two scoped review rounds followed, then
an independent audit and a blind re-review.

| Repository | Commit | Milestone |
|---|---|---|
| `sat_solver` | `89f7bf7623` | M1–M2 `sat-smt`: hash-consed terms with simplifying constructors (SMT-LIB2 total semantics, known bits and intervals, static read-over-write, ROM folding), bit-blasting into `sat-cdcl`, lazy arrays with extensionality, lazy UF, ROM-table theory, exhaustive CPU word evaluator, validated models, UNSAT certificate kinds; budgets answer `unknown` |
| `sat_solver` | `cef1d02e9d` | `sat-solver smt FILE` |
| `custom_ir` | `15d89993e8` | M3 `ir_sat::smtlib`: the `ir-core` SMT suites, the MIPS delay-slot controls and the 17 translation-validation cases offline; fuzzer oracles `sat-smt-concrete` / `sat-smt-tv` offline, Z3 in the deep tier |
| `custom_ir` | `0edc8bab13` | M4.1 budgeted SAT queries on `sat-cdcl`'s default configuration under deterministic tick limits |
| `custom_ir` | `7a72c6c8b5` | M4 `spec::exact` on `sat-smt` with certificates; `ir_sat::word` lowering; `equiv::verify_ram_equivalence` |
| `sat_solver` | `26b8aced50` `69a4c980e4` | static disequality of offset-form indices; singleton-domain folding |
| `custom_ir` | `9e3e5eb734` | M5 path projections on `sat-smt` with ROM tables; `ir_sat::check`; `custom-ir check` |
| `sat_solver` | `c89fbf6811` | M6 corpus comparison with Z3, README |
| `sat_solver` / `custom_ir` | `86776561b9` / `3b68435b93` | Review fixes (the latter also carries the README and PLAN updates) |
| `sat_solver` / `custom_ir` | `a0feeea4ba` `0464e2a27a` `55ad974a22` `ba91b50090` / `2e5cc2e4eb` `b61b25218b` `65ed7a229b` `f196e63bca` | Audit and re-review fixes (see the follow-up below) |

Offline gate at the end: `cargo test --locked --workspace` 917 passed, 24
ignored (152 suites); `sat_solver` `cargo test --workspace` 267 passed.

**Interface changes.** `spec::Verdict::ProvedEquivalent` carries a
`Certificate` (`Drat(Proof)`, `SmtUnsat` or `Exhaustive { domain_size }`)
instead of always a DRAT proof; `custom-ir verify --sat` prints it, and
`--proof-dir` selects the DRAT-certified eager encoding. `--max-conflicts` became
`--max-ticks` (deterministic `sat-cdcl` work plus four per bit-blasted gate).
`path::Limits::max_table_cells` now counts immutable image bytes per projection
(default 64 KiB), not table rows. Path projections no longer fail with a budget
when a load's address domain reaches more image bytes than the whole budget:
such a load is unmodeled, which makes the projection inexact. `symabs`
structural bits come from `sat-smt`'s word-level domains, so bit-level XOR
identities the old AIG exposed for free now take a solver call.

### Emerald results

Release builds; "before" is `b52c4f0a1e` on the same machine.

| `custom-ir verify --demo … --real` | Before | After |
|---|---:|---:|
| `GetItemHoldEffect` (the 377-entry `gItems` ROM table) | 3.58 s | 0.27 s |
| same, `--proof-dir` (DRAT) | 3.97 s | 0.36 s |
| `CalculateChecksum`, buffer length bound 256 / 1024 | 1.30 s / 42.2 s | 0.108 s / 1.27 s |
| `CalculateChecksum`, whole 4096-byte buffer (`--max-blocks 4096 --max-states 200000 --max-ticks 20000000000`) | inconclusive after 352 s (conflict limit) | proved, 30.7–35.6 s |
| `CalculateChecksum --mutant` | — | counterexample, 1.98 s |

The DRAT proofs of `GetCameraCoords`, `SetCameraCoords`, `SanitizeItemId` and
`GetItemHoldEffect` (the largest: 112,330 lemmas, 21.8 s) were checked with
`sat-testkit`'s DRUP checker. Unchanged: the division helpers stay inconclusive
on path and work budgets, and `GetItemHoldEffect --mutant` stays inconclusive
("spec replay: unmapped access") before and after.

| `inspect --real --symbol AgbMain --max-functions 1024 --format dossier` | Before | After |
|---|---:|---:|
| Wall | 8.58 s | 8.84 s |
| SAT samples complete / partial / not projected (of 654) | 212 / 32 / 410 | 291 / 178 / 185 |
| Solver calls | 1,616 | 6,606 |
| Samples tighter than value analysis | 3 | 3 |

The dossier's SAT sampler now gives each projection 4 KiB of table bytes. Every
non-SAT dossier row (12,790) is byte-identical, so discovery and its SAT
indirect-target resolution are unchanged. Before the unmodeled-load rule, 227 of
the not-projected samples stopped on image-wide loads. The whole-ROM index does
not use `ir-sat`: it is byte-identical (15,913 records), 61.5 s → 60.9 s.

`custom-ir check` on the real ROM (each about 0.03 s after loading the ELF):

| Query | Result | Exit |
|---|---|---:|
| `SanitizeItemId --reach bb1 --assert 'bb2:%136 <= 0x178'` | reachable (r0 = 0x81); proved | 0 |
| `SanitizeItemId --assert 'bb2:%136 < 0x178'` | counterexample r0 = 0x178 | 1 |
| `GetMenuCursorDimensionByFont --bounds bb0:%37` | [0, 0xaa], complete in 11 calls over the 766 table bytes the index reaches | 0 |
| `Sin --reach bb2` (odd-address halfword path) | proved unreachable | 1 |
| `GetItemHoldEffect --reach bb1` (after a call) | unknown: only the inexact part reaches it | 2 |

### `sat-smt` against Z3

On 1,096 SMT-LIB2 queries emitted by `custom_ir` (1,041 fuzzer translation
validations, the 17 equivalence cases, 38 `ir-core` suite queries), `sat-solver
smt` and Z3 4.15.3 gave identical answers (1,060 `unsat`, 36 `sat`). Process
wall time, best of three: 4.7 s against 11.2 s in total, median 1.0 ms against
9.1 ms; `sat-smt` was slower on 40 queries, all dominated by 64- and 128-bit
`bvurem`/`bvsdiv`, by up to 25×. Setup, per-query data and caveats:
[`sat_solver/docs/experiments/2026-12-04-sat-smt-custom-ir-corpus.md`](../sat_solver/docs/experiments/2026-12-04-sat-smt-custom-ir-corpus.md).
`sat-smt`'s own ignored differential test agreed with Z3 on 3,000 random
`QF_AUFBV` scripts.

### Review findings, SAT/SMT round 1

The `reviewer` subagents stopped on a provider content filter partway through
round 1; their open leads were reproduced and closed by hand, and round 2
re-ran every reproducer and the 1,096-query corpus on the fixes.

| Area | Finding | Resolution |
|---|---|---|
| path ROM tables | A load at an address narrower than the read wrapped inside `sat-smt` (a 4-byte read at a 1-bit address returned bytes 1,2,1,2): `check` printed a wrong witness value | Table reads use the zero-extended address |
| `sat-smt` `rom_in_bounds` | A read wider than the address space counted as in bounds | Never in bounds; no overflow for tables near 2⁶⁴ |
| RAM-TV | An empty private frame (`frame: 0`) excluded accesses at the entry SP, so a real difference was proved equivalent | Empty frames exclude nothing |
| `check` | 128-bit witnesses printed their low 64 bits | Witnesses are `Bits`; wide assertions allowed |
| `check --real` | Facts came from the frame-guarded analysis even without `--private-stack` | Contract-free value facts unless `--private-stack` |
| `sat-smt` exhaustive path | Constants only defining assertions mention took the interval's low end, which can violate known bits (`x` odd and `x ≥ 2` answered `unknown`) | Smallest domain member; `Domain::value` returns members only |
| `sat-smt` refinement | Lemmas found at the refinement limit were marked asserted but not added, so a later check answered `unknown` (internal) | Added before stopping |
| SMT-LIB2 front end | Macro bodies resolved names at use (dynamic scoping), self-reference overflowed the stack, redeclaration shadowed silently, a `let` variable could be applied | Bodies elaborated at definition; these are errors |

Checked and found consistent with Z3 or brute force: bit-blasted division,
remainder, shifts and comparisons at widths 3, 5 and 7; arrays with scopes and
assumptions; rotate, repeat and nested extract edge cases; 6,000 random ROM reads
(1- to 64-bit addresses, both byte orders); exact verification only proves on
UNSAT of a miter that includes clipped paths and replays every counterexample;
the indirect-target resolver publishes targets only from exact projections.

Not achieved or deferred: GPU word evaluation and `QF_FP`; wide division is the
slow tail; reachability under `--private-stack` past stores and loads the slice
omits is reported unknown; an equality of ROM-backed arrays answers `unknown`
when its tables cover more than 65,536 indices, or leave no index free in a sort
wider than 16 bits; RAM translation validation rejects calls, traps and floating
point, and is inconclusive when every difference needs an access after a branch
on SP to touch the private frame.

### Follow-up: audit and blind re-review

An independent audit reported the first three rows; blind `reviewer` runs on
each fixed tree found the rest, including defects in the first fixes. Each
row's regression test fails on the commit before its fix.

| Area | Finding | Resolution |
|---|---|---|
| `sat-smt` domains | A domain with no members (known bits contradicting the interval, as in `x & 3 = 3` with `x ∈ [0xfc, 0xfe]`) reached interval arithmetic: `y / ~x` aborted on a division by zero; `urem`, `sub` and `values` could overflow the same way | `normalize` clamps the interval to the extreme members or returns one canonical empty domain, which every transfer propagates |
| `sat-smt` concat rewrite | Merging adjacent table reads through addresses of different widths aborted | Merged only at equal widths |
| RAM-TV frame contract | Accesses that fault (misaligned or wrapping) end the run without touching memory, yet were kept out of the frame, which hid runs the contract allows | Only completed accesses are constrained |
| `sat-smt` array equalities | Wide arrays with ROM backgrounds were compared only at index terms, missing table contents elsewhere (models then failed validation: `unknown`) | Every index a table covers is instantiated, up to 65,536 per equality |
| `sat-smt` generic index | The index that stands for all unmentioned ones is shared per width, but it avoided each equality's tables separately: two true equalities covering `[0, 256)` and `[256, 512)` of a 9-bit sort answered `unsat`. Then constant index terms inside the tables were counted twice, so two tables splitting `[0, 65536)` of a 17-bit sort answered `unknown` | Avoidance is checked against every table so far, counting each index once; without room, sorts up to 16 bits instantiate every index, wider ones answer `unknown` |
| `sat-smt` full instantiation | An equality covering a whole 16-bit sort instantiated 65,536 constant reads, which the eager encoding paired up (2³¹ congruence lemmas) and the lazy engine met one per refinement through the extensionality witness | Constant pairs need no lemma; the full instantiation keeps the symbolic index terms (about 1 s for `A = ROM` over 16 bits) |
| `sat-smt` ROM reads in equalities | With a table of one-address runs (alternating 1, 2), a read at a symbolic index took one refinement per address, so a 15-bit contradiction ran into the 10,000-refinement limit | Table reads at the symbolic indices of an equality are grouped by value on their first refinement, over up to 65,536 addresses (0.4 s) |
| `sat-smt` `RomTable::contains` | A read crossing 2⁶⁴ counted as inside | Outside |
| `sat-smt` `Domain` | `count` was an upper bound, so `values` gave up on enumerable domains; `max_member` accepted a required bit above the width; the first exact count overflowed above 64 bits | Exact counts over the low 64 bits; such bits leave no member |
| RAM-TV SP choices | An address picked by a branch on SP and passed as a block argument counted as SP-independent. Two attempts to track such choices beside the terms both fell short: an `ite(guard, v, ¬v)` encoding cancelled under hash-consing (`p xor mask` folded to 0), and labels on values, registers and RAM bytes missed a register written on one arm only, a store that missed a byte and the order of host reads, while over-labelling loads gave false counterexamples | Dependence is read off the address term until a path branches on SP. Later accesses are kept out of the frame only while searching for a difference: such a difference is reported, equivalence is proved without that assumption, and a difference that needs such an access inside the frame is inconclusive |
| RAM-TV SP width | An SP register wider than 64 bits was truncated | Rejected |

The domain re-review agreed with Z3 on 1,728 random scripts (Z3 validated the
629 models), and a unit test now checks every membership query against every
1- to 4-bit domain, masks and bounds one bit wider included; the array review
agreed with brute force on 404 queries over 9- to 12-bit indices.
The provider's content filter stopped a reviewer told to hunt for crashes on its
first request, and the neutral domain brief after it reproduced the division
abort on the unfixed tree; the same brief completed on the fixed tree, as did
the table-read, RAM-TV and all later reviews.

## Round 3 (from `38c5a602fc`)

Six milestones on precision, cost and ergonomics, measured on the full Emerald
sweep ([`PROFILE.md` §5](PROFILE.md#5-round-3-copy-folding-spill-isolation-and-a-compact-closure)),
then two rounds of scoped review. No solver, closure, projection, delegation or
record budget was raised. M2 raised the indirect-target limit per exit on
purpose (discovery 64 → 128, auxiliary L3 scan 16 → 128). Every
optional-evidence path still degrades to a marker and never fails an SCC or
blocks publication.

| Commit | Milestone | Offline passed / ignored |
|---|---|---:|
| `fe71dcafd5` | M1 zero-identity copy folding; strides through aliases and proved-preserved registers | 875 / 24 |
| `c67947e5f7` | M2 prologue-spill isolation, 128 indirect targets, `ir-passes::returns` | 881 / 24 |
| `0134d338ea` | M4 `query --find/--function/--failures`, grouped `--top-globals`, typed `delegation_truncated`, brief `--summary-only` | 885 / 24 |
| `1abe47f046` | M3 compact field closure, shared projection traversals, Fx-hashed solver keys | 886 / 24 |
| `d038f9634c` | M5 exact `via_call` memoization, Lean prelude-name guard | 888 / 24 |
| `0d949232d3` | M6 re-profile and docs | 888 / 24 |
| `3c2d6c3086` `788ee18ef0` `d2e15a9544` `6ffe8bb41d` | Review round 1 fixes (M1–M4) | 891 / 24 |
| `afa5ceecb5` `4436202f7f` `61cce28688` `4724006f3f` | Review round 2 fixes (M1–M4) | 893 / 24 |
| `fae50ae06c` | Review round 3 fix (M4 reader byte budget) | 893 / 24 |

| Emerald full sweep | `38c5a602fc` | `4724006f3f` |
|---|---:|---:|
| Analyzed / failed | 15,886 / 27 | 15,890 / 23 |
| Wall, s | 72.907 | **61.103** (−16.2%) |
| Peak RSS, KiB | 774,260 | **603,332** (−22.1%) |
| Retypd / affine projection / variance closure, s | 44.792 / 14.273 / 4.422 | 34.016 / 6.808 / 4.711 |
| Functions with unresolved local transfers | 1,441 | 749 |
| Functions with an unresolved indirect effect | 9,412 | 8,259 |
| Proved machine-return sites | 14,494 | 15,184 |
| Strided observations | 22,172 | 24,413 |

What each milestone decided:

1. **M1.** `add x,0` and `add 0,x` fold as copies. `sub x,0` (the data result
   of `cmp x,#0`) and `adc x,0,0`, `adc 0,x,0`, `sbb x,0,0` fold to `x`, with
   constant-zero flags, only after the branch idioms are rewritten; an identity
   exposed by such a fold waits one more round. Stride recovery unifies identity
   aliases and traces a register read backwards over ordinary edges, and across
   a call only when the callee's imported effects prove it preserves that
   register; cycles, differing writes and unproved calls fail closed.
2. **M2.** Under `AbiPrivateLocals`, prologue spills (entry return address and
   callee-saved values, each written once) stay private when every stack
   address published to a callee is an exact ABI call argument strictly below
   the spill region and no other stack publication occurs. ABI-private index
   headers print the contract (`conforming callees do not clobber the caller's
   prologue return-address or callee-saved spill slots through an unrelated
   lower-local pointer`). `Effects::preserves` accepts a register that nothing
   below writes, or one this function proves restored; both need transfer-safe
   effects and no nested clobber of that register, and a restore proof (or a
   write classified as a restoration) counts only while no nested callee may
   clobber SP or a callee-saved register. Discovery and the auxiliary L3 scan
   close switch tables up to 128 targets. The return-address proof moved from
   the `rewrite_corpus` example to `ir-passes::returns`.
3. **M3.** Page-fault sampling put 58% of heap growth in the field closure.
   Storage became `u32` ids, interned labels, 16-byte facts and sorted
   vectors that become trees past 64 labels or 256 ids; projection shares one
   traversal per base and offset and charges each observation's rows. The
   Emerald index was byte-identical. Callee-interface trimming was measured
   (0.2% of appended scheme nodes removable) and not added.
4. **M4.** `query --find` searches function and object names; `--function`
   prints one record's signature, accesses (field coordinate and address
   displacement), transfers and failure; `--failures` groups failures by reason.
   `--top-globals` gives a pointer cell, its pointee and its directly observed
   storage one row, with the storage's own labels. Index v3 types
   `delegation_truncated` (on the row, or in the trailer when the row has no
   room for it); V2 indexes still read through the diagnostic fallback.
   `--stats` counts it. `--summary-only`, and `--slice-only` with no slice,
   keep function headers, summaries, entry-parameter notes and SAT samples and
   omit only block listings.
5. **M5.** A delegated state is skipped only when an earlier expansion was no
   deeper **and** blocked a subset of the SCC members on the current path; the
   old depth-only test lost witnesses reachable only along a second diamond
   route. `ir-lean::definition` also rejects names the prelude and semantics
   declare in `namespace CustomIR` (types, defs, private helpers, derived
   instances).

### Review findings

Round 1 reviewed each milestone commit and the docs; rounds 2 and 3 reviewed
the fixes. Round 3 found the M1–M3 fixes correct and one reader asymmetry in
M4 (rows could use the trailer's byte allowance on read), fixed in
`fae50ae06c`. Resolved:

| Area | Finding | Resolution |
|---|---|---|
| M1 | Folding `sub x,0` early hid `eq x,0` from the branch rewriter | Deferred to the late phase |
| M1 | A carry made zero by a late fold folded the next `sbb` before its signed test was rewritten; then the deferral broke idempotence | Pre-substitution eligibility, plus one more round when deferred |
| M1 | Register-read tracing rescanned block prefixes (quadratic) | Per-block access/clobber index |
| M2 | Restore proofs assume nested calls keep SP and callee-saved registers; a nested clobber (e.g. of r8) made `preserves` and restoration-only writes unsound | `nested_saved_clobber`; voided restorations become may-writes; 29 Emerald records lost 132 strided / 94 pointer-cell observations |
| M2 | Self-edge register scan and per-call flag rescan were unbudgeted | Charged; flag set on insertion |
| M3 | Sorted bucket vectors were quadratic for many labels; merges materialized copies | Trees past 64 labels; owned iterators |
| M3 | Grouped projection did uncharged per-observation row work | Charged per observation |
| M3 | Fx hashing kept shared low bits of spaced keys | MurmurHash3 finalizer |
| M4 | The typed marker could push a near-limit row over 16 MiB and block publication; field added without a version bump | Trailer marker with its own allowance; index v3 reads v2 |
| M4 | `--top-globals` folded a table starting at a cell address into cell storage and hid storage labels | Only direct storage bytes join; labelled storage line |
| M4 | `--function` hid address displacement; called annotation-only names call targets | Both shown; call-edge check |
| M4 | Empty `--slice-only` and `--summary-only` dropped summaries, parameter notes and SAT samples | Only block listings omitted |
| Docs | Limit increase undisclosed; failure transitions, RSS retention, revisions and lookup latency overstated | Corrected here and in `PROFILE.md` §5 |

Declined, with reason: an object published below the spill region but
spanning into it (a hand-written aggregate overlapping saved registers)
violates the printed `AbiPrivateLocals` contract, which the exemption relies
on by design. Discovery's machine-return recognition stays ABI-private in
strict inspections; briefs label it `proved under ABI`. The index `preserved`
field and brief "proved under index ABI" lines keep the raw frame claim,
labelled as ABI-conditional; the stride tracer uses the guarded `preserves`.

Not achieved: the 18 live-row failures in the Pokémon-construction cluster
(`CreateBoxMon`, `CalculateMonStats`, party builders) remain; `--function`
and `--find` take about 0.14 s cold, the same as every query that loads and
validates the whole index; five of six `__divsi3` sites in
`CalculateMonStats` stay retained because the continuation may read `r3`.

## Stabilization round (from `4f032b5`)

A second independent review of `4f032b5` found no IR-semantics or core-solver
soundness bugs, but defects in the newest surfaces: optional `via_call`
evidence, the `custom-ir` CLI, the five-oracle fuzzer, `emerald-save` layering,
and docs/CI. This round fixes them in five milestones. Three scoped review
rounds followed; their fixes are separate commits per milestone.

| Commit | Milestone | Offline passed / ignored |
|---|---|---:|
| `131409e9b2` | M1 optional-evidence isolation | 848 / 23 |
| `a5b0d9b7c1` | M2 CLI verdicts, Lean/report polish, Review #1 residuals | 857 / 23 |
| `f447cbabc1` | M3 fuzzer rigor | 860 / 23 |
| `b281e64970` | M4 `gba-image` / `gba-replay`, cyclic affine-projection reference | 865 / 23 |
| `150538df4b` `622777d291` `6f36859acd` `65e727bf3b` | Review round 1 fixes (M1–M4) | 868 / 23 |
| `735ec983bd` `21a78c3ec1` `d55c556a1f` `1accc71ca3` | Review round 2 fixes | 869 / 23 |
| `667c7e148e` `34e49ae10d` `7cef406d41` | Closure review fixes | 869 / 24 |
| M5 commit | Docs, CI hardening, `rust-toolchain.toml`, this report | 869 / 24 |

### Review #2 findings, closed

1. **`via_call` is optional evidence.** The delegated walk is memoized per first
   callee and runs on its own budget (`DelegationLimits`: region and per-root
   work). Exhaustion marks the function truncated with a diagnostic and never
   fails the SCC. The diagnostic names its cause: this walk's budget, or a callee
   export that was already incomplete. A function whose export is capped at 256
   witnesses says how many its callers see. Grounding runs only when a witness
   exists. Local witnesses spend nothing from the primary budget.
2. **Bounded records.** At most 4,096 delegated witnesses per function are kept,
   round-robin over fields, with an omitted count. `Index::write` fits every row
   to the 16 MiB record limit by dropping optional evidence (witnesses by depth,
   then notes down to a bare marker). The driver's census counts the rows as
   published (`Index::fitted`).
3. **Planner cache failures** rediscover the body for planning and keep the
   cached record for the region pass; if rediscovery fails, call sites keep
   generic summaries with a diagnostic.
4. **Briefs** show `delegated indexed accesses (via_call)` separately from local
   indexed accesses.
5. **CLI verdicts:** `verify` keeps running when stdout closes and exits with its
   verdict (0 proof/pass, 1 counterexample, 2 error); other stdout errors still
   fail. `help query`/`query --help` print query usage; `help n64` equals
   `n64 --help`.
6. **Lean and report:** Lean 4 command and term tokens (including
   `initialize`/`builtin_initialize`) cannot name a definition; `ir-report`'s
   `render` module is private.
7. **ABI return proof** (`rewrite_corpus`): a forward must-analysis of entry-SP
   slots that hold the entry return address. It meets block arguments that agree
   on every edge and tracks SP-derived values stored to memory and reloaded.
   O32 is handled: offsets are compared modulo 2^32, and a `sw $ra` spill returns
   only through a sign-extending reload. All four fixtures and the five Emerald
   functions still link as complete functions.
8. **Byte order:** multi-byte fields carry their byte order, so a big-endian
   store and a little-endian load at one offset no longer meet in the Retypd
   closure; 1-byte accesses stay endian-neutral.
9. **Residual tests:** a Cranelift frame above 16 KiB (2,304 live spills,
   checked prologue probe) and a GBA save-bus access rejected before any side
   effect.
10. **Fuzzer, layering, affine baseline, docs and CI:** see the sections below.

### Five-oracle differential fuzzer

`crates/ir-fuzz` generates verified functions from `(seed, case)` over nine
shapes: straight, diamond, bounded loop, memory, registers, call, trap (host
notifications and `trap_exit`), input (the deterministic `read_input` stream,
mirrored in Lean) and float (IEEE operations under random formats, policies and
rounding modes). The digest folds every 64-bit limb of every value, including
middle and partial top limbs.

Each oracle reports the runs or queries it is eligible for and the ones that
agree; agreement equal to eligibility is asserted.

| Oracle | Offline: eligible / agreeing | Deep (256 cases): eligible / agreeing | Unit |
|---|---:|---:|---|
| `ir-eval` (reference) | 324 / 324 | 768 / 768 | runs |
| Cranelift, callbacks | 324 / 324 | 768 / 768 | runs |
| Cranelift, fast window | 324 / 324 | 768 / 768 | runs |
| SAT exact (`f(x) == y`) | 61 / 61 | 438 / 438 | returning runs without FP, input or traps |
| `sat-smt` concrete (SMT-LIB2 exporter) | 78 / 78 `unsat` | 186 / 186 `unsat` | one query per event-free acyclic run |
| `sat-smt` translation validation | 48 / 48 `unsat` | 111 / 111 `unsat` | one query per acyclic function |
| Z3 concrete / translation validation | emitted, not run | 186 / 186, 111 / 111 `unsat` | the same queries, which must agree with `sat-smt` |
| Lean (`decide`, full traces) | 288 runs emitted / not run | 687 / 687 runs (229 cases, 825 exits) | every exit, calls resumed as `drive` does |

Fast window: offline 80 accesses, 68 direct; deep 193 accesses, 163 direct.
Offline runs 108 cases with one SAT input per case; the deep tier runs all
inputs. The exported SMT-LIB2 queries are solved in-process by `sat-smt`
offline; the deep tier also runs them in one `z3 -in` process (`IR_FUZZ_Z3`
overrides the executable) with strict per-query markers. Lean checks one kernel
`example` per run over its entire exit trace. FP cases are counted ineligible
for SAT, SMT and Lean rather than weakened. A failure prints seed, case, input,
SMT query kind and IR.

**Mutation checks.** `cargo-mutants` is not installed offline, so a
deterministic mutant-control table stands in for it. Each row injects one fault
and must be killed by the intended oracle with a semantic verdict: a SAT
counterexample, or a native run that completes every exit and differs. A
solver or execution error does not count as a kill.

| Fault | Oracle | Killing case |
|---|---|---:|
| wide value, middle limb (bit 64) | Cranelift | 12 |
| wide value, middle limb (bit 96) | SAT | 12 |
| signed division computed unsigned | Cranelift | 0 |
| arithmetic shift computed logical | SAT | 46 |
| fast-window write not reaching the host | Cranelift fast window | 12 |
| trap exit reason | Cranelift | 42 |
| trap notification dropped | Cranelift | 6 |
| FP rounding mode | Cranelift | 197 |
| input stream source | Cranelift | 7 |
| wrong concrete return constant | `sat-smt`: `sat` | 0 |
| function perturbed against its canonical L1 | `sat-smt`: `sat` | 3 |
| wrong concrete return constant (deep) | Z3 and `sat-smt`: `sat` | first concrete case |
| corrupted final exit of a later input's call trace (deep) | Lean: `decide` fails at that example | first call case |

Offline kill rate: 11/11; deep: 2/2. The deep controls draw their own cases from
the seed's stream (`deep_solver_controls_are_killed`), so any `IR_FUZZ_CASES`
leaves them reachable.

### Cyclic affine-projection baseline

`crates/ir-analysis/src/solve/projection_oracle.rs` is an independent reference
for affine field projection. It enumerates every backward walk with an
explicit simple path per SCC (widened after a revisit) and has its own SCCs
and transfer table. It does not use the production `Cycle` classifier, memo
scoping or zero-step shortcut. Hand-derived golden rows cover:

- copy and alignment cycles with no displacing edge;
- one-source cycles through `Exact` and `AbiWord` edges, including wrapping and
  non-canonical word offsets;
- a general two-source cycle;
- a mixed `Exact` / `Alignment` / `AbiWord` cycle with `AbiWord` and
  `Alignment` edges entering it, and an aligned demand leaving it.

The goldens check offsets, all four kinds (`Direct`, `Inherited`, `Aligned`,
`Logical`) and merged witnesses. A 600-seed comparison asserts that walks
traverse cycles of every production class at least 20 times; SCCs no affine
result reaches are excluded. Two classifier mutants fail these tests. Round 3
added 400 larger graphs: four chained 5-node cyclic clusters, mixed widths,
accesses and targets at shared offsets, so production's shared per-offset
traversal is compared with the per-observation reference walk.

### Crates (Rust lines)

| Crate | `4f032b5` | `4724006f3f` | Now (`3b68435b93`) | Workspace dependencies |
|---|---:|---:|---:|---|
| `ir-core` | 4,840 | 4,840 | 4,873 | — |
| `ir-eval` | 3,912 | 3,912 | 3,912 | `ir-core` |
| `ir-passes` | 7,633 | 8,270 | 8,287 | `arch-common`, `ir-core`, `ir-eval` |
| `ir-analysis` | 33,950 | 36,044 | 36,044 | `arch-common`, `ir-core`, `ir-passes` |
| `ir-index` | 5,685 | 6,753 | 6,765 | `arch-common`, `ir-analysis`, `ir-core`, `ir-passes` |
| `ir-report` | 4,930 | 5,117 | 5,117 | `arch-common`, `ir-analysis`, `ir-core`, `ir-index`, `ir-passes` |
| `ir-sat` | 11,562 | 11,562 | 13,394 | `arch-common`, `ir-analysis`, `ir-core`, `ir-cranelift`, `ir-eval`, `ir-passes`, `../sat_solver` (`sat-cdcl`, `sat-smt`, `sat-types`) |
| `ir-cranelift` | 5,138 | 5,218 | 5,218 | `ir-core`, `ir-eval` |
| `ir-lean` | 2,295 | 2,402 | 2,402 | `ir-analysis`, `ir-core`, `ir-passes` |
| `ir-fuzz` | 1,329 | 2,019 | 2,068 | `ir-core` (oracles as dev-dependencies) |
| `ir-cli` | 10,144 | 10,359 | 10,822 | the lifters, `gba-image`, `gba-replay`, `ir-analysis`, `ir-core`, `ir-eval`, `ir-index`, `ir-passes`, `ir-report`, `ir-sat` |
| `gba-image` | — | 363 | 363 | `arch-common`, `arch-gba`, `ir-core` |
| `gba-replay` | — | 1,344 | 1,344 | `arch-common`, `arch-gba`, `ir-analysis`, `ir-core`, `ir-cranelift`, `ir-eval`, `ir-passes` |
| `emerald-save` | 4,991 | 3,293 | 3,293 | leaf: no crate depends on it |
| `arch-common` / `arch-gba` / `arch-mips` / `arch-x86` | 188 / 4,859 / 3,140 / 2,810 | 188 / 4,917 / 3,140 / 2,810 | 188 / 4,917 / 3,152 / 2,810 | `ir-core` (`arch-gba` also `ir-eval`) |

`sat-smt` in the sibling checkout is 10,029 lines including its tests at
`073eb0f1e8` (8,463 after round 1), plus 66 for `sat-solver smt`.

`gba-image` holds cartridge parsing, verified ROM/ELF agreement, executable
ARM/Thumb ranges and `--checkout` resolution; `ir-cli` builds the report's
`ImageMapping` and the index's `ObjectName` from it. Trace replay needs the
canonicalizer, fact-guided optimization and Cranelift, so it is its own crate
rather than widening `gba-image`'s dependencies.

## Verification on the final tree

Every command ran once on the frozen tree: `custom_ir` `d013fcd` with
`sat_solver` `ebdb93d`, release binaries built from those commits (SHA-256:
`custom-ir` `ad854fa53e3f97f23d7078b8dd7bdea6c4cea08db14b8eb81c5802934a4278c5`,
`sat-solver` `28e7dcfcdab2b480633ed37744f2955de5435399f110667caa0fc110e1e7439e`).
Settings: `CARGO_NET_OFFLINE=true` where offline, the pinned Rust 1.100.0, Lean
4.35.0 (elan), Z3 4.15.3 and `POKEEMERALD_DIR=../Github/pokeemerald` for ROM
runs. Wall times are one serial run each, including any incremental build; every
heavy run was capped by a systemd memory scope. The `z3` CLI on this host is the
one shipped in the `z3-solver==4.15.3.0` wheel that `verify_rules.py` pins, put
on `PATH` for the Z3 tests. The Tier-L tests need `as`/`objcopy` for the host
(x86-64) and GNU MIPS64 binutils 2.47 with QEMU 11.1.3 user mode.

| Check | Result | Time |
|---|---|---:|
| `cargo clippy --locked --workspace --all-targets -- -D warnings` | exit 0 | — |
| `cargo test --locked --workspace --no-fail-fast` | 1,091 passed, 0 failed, 27 ignored | 126.6 s |
| `cargo test --locked -p ir-lean -- --ignored` | 16 passed | 20.6 s |
| Ignored Z3 CLI tests (`ir-core --test smt`, `arch-mips --test control`) | 3 + 1 passed | 0.6 s |
| `IR_FUZZ_CASES=256 cargo test --locked -p ir-fuzz --test oracles -- --ignored --nocapture` | 2 passed; Lean 687/687 runs, SAT 506/506 (68 with floating point), `sat-smt` and Z3 186/186 concrete and 111/111 translation validation, Cranelift 768/768 (both paths); deep controls killed | 135.2 s |
| `cargo test --locked -p emerald-save -- --ignored` (real ROM) | 2 passed | 9.6 s |
| `cargo test --locked -p arch-x86 --test native_differential -- --ignored` | 1 passed: 118,560 cases, 87,147 snapshots compared, 0 mismatches | 2.8 s |
| `cargo test --locked -p arch-mips --test qemu_differential -- --ignored` | 1 passed: 706 cases (75 integer, 631 COP1), 0 mismatches | 0.3 s |
| `uv run tools/verify_rules.py` | 140 rules proved, negative controls detected; 5 packs match `RULES`, `RulePacks::names` and `rules/*.egg` | 2.9 s |
| `uv run tools/verify_equiv.py` | all 17 translation cases as expected | 0.4 s |
| `sat_solver`: `cargo fmt --check`; `cargo clippy --workspace --all-targets -- -D warnings`; `cargo test --workspace` | exit 0; exit 0; 395 passed, 7 ignored | 39.4 s |
| `sat_solver`: `SAT_SMT_Z3_CASES=3000 cargo test --release -p sat-smt --test differential -- --ignored` | 5 passed: `QF_AUFBV`, nested `ite` products and sum anchors 3,000/3,000 each; offset products and Euclidean identities 2,367/3,000 agree (89 `sat-smt` unknowns); wide arithmetic with scopes 10,668/12,000 agree (40 `sat-smt` unknowns) | 735.6 s |
| `sat_solver`: `cargo test --release -p sat-smt --test fp_z3 -- --ignored` | 2 passed: folded FP 2,651/2,651; random `QF_FP` scripts agree (a 3,000-script rerun: 2,994 decided by both, 1,410/1,410 models accepted by Z3) | 30.1 s |
| Release `custom-ir` smoke checks (below) | 43/43 expected exit codes | 2.0 s |
| `rewrite_corpus --elf $POKEEMERALD_DIR/pokeemerald.elf` (fixtures and Emerald) | 4 fixtures and 5 Emerald functions link as complete functions | 2.4 s |
| Full Emerald index, release `custom-ir` | 15,913 analyzed / 0 failed, 1,947,175 bytes; 64.5 s wall, 762,832 KiB peak RSS ([PROFILE §7](PROFILE.md)) | 64.5 s |
| `cargo metadata` | no crate depends on `emerald-save` | 0.1 s |

### `custom-ir` smoke checks

```text
$ custom-ir help | help inspect | help query | help verify | help check | help n64     # each exit 0
$ custom-ir {inspect,query,verify,check,n64} {--help,-h}                         # each exit 0
help query == query --help; help n64 == n64 --help; help query != help inspect

$ custom-ir verify --demo GetCameraCoords --mutant | head -n 0   # exit 1 (counterexample)
$ custom-ir verify --demo GetCameraCoords --mutant | true        # exit 1
$ custom-ir verify --demo GetCameraCoords | head -n 0            # exit 0 (proof)
$ custom-ir verify --demo GetCameraCoords --replay /nonexistent.json | head -n 0   # exit 2
$ custom-ir verify --demo GetItemHoldEffect --real               # exit 0 (proof)

$ custom-ir check --ir crates/ir-cli/src/verify/data/sanitize_item_id.ir --bounds bb0:%3 --assert 'bb0:%3 <= 376'   # exit 0
bounds bb0:%3: unsigned [0x0, 0x178], signed [0, 376], known zero 0xfffffe00 one 0x0; complete: optimal for the projection; 20 solver calls; …
assert bb0: %3 <= 0x178: PROVED
$ custom-ir check --ir crates/ir-cli/src/verify/data/sanitize_item_id.ir --assert 'bb0:%3 < 376'   # exit 1
assert bb0: %3 < 0x178: COUNTEREXAMPLE %3 = 0x178; params [0x178]
$ custom-ir check --real --symbol SanitizeItemId --reach bb1 --assert 'bb2:%136 <= 0x178'   # exit 0
$ custom-ir check --real --symbol Sin --reach bb2                # exit 1 (proved unreachable)
$ custom-ir check --real --symbol GetItemHoldEffect --reach bb1  # exit 2 (unknown)
$ custom-ir check --real --symbol GetItemHoldEffect --inline-depth 1 --private-stack --reach bb1   # exit 0
reach bb1: REACHABLE; witness entry registers reg0=0x0 reg13=0xfffffff8 reg14=0x0

$ custom-ir inspect --real --symbol TakeBerryPowder --max-functions 1 --format brief --index emerald.index
    indexed callee 0x80246ac/1 "HasEnoughBerryPowder_" (snapshot evidence only):
      local indexed accesses: globals R=1 W=0; through pointer cells R=0 W=0
        global 0x3005d90:bv32 "gSaveBlock2Ptr" [ELF] R=1 W=0
      delegated indexed accesses (via_call): callee sites, not local operations; through pointer cells R=1 W=0
        pointer-cell 0x3005d90:bv32 field +0x1f4 access=bv32 "gSaveBlock2Ptr" [ELF] R=1 W=0 (witnesses 1; immediate callees 1)

$ custom-ir query emerald.index --global-struct gSaveBlock1Ptr --offset +0x490 --witness-limit 1
  field +0x490 bv32 R0 W0; via_call R20 W10

$ custom-ir query emerald.index --find Encrypt          # exit 0
Matches for "Encrypt" (case-insensitive): 8 functions, 1 objects
$ custom-ir query emerald.index --function Random       # exit 0
Function Random@0x806f5cc/ctx1 [analyzed, returns 1]
$ custom-ir query emerald.index --function NoSuchFunctionXyz   # exit 1
$ custom-ir query emerald.index --failures             # exit 0
Failed functions: 0 of 15913 in 0 reasons
$ custom-ir inspect --real --symbol VBlankIntr --max-functions 1 --format brief --summary-only --slice-only   # exit 1
custom-ir inspect: --slice-only requires --format brief and an explicit --slice

$ custom-ir verify --demo __udivsi3 --inductive                 # exit 0
PROVED EQUIVALENT: exact UNSAT for the declared contract and selected view
Certificate: inductive at cut points bb10 (131 obligation queries: 1 exhaustive evaluation of 528 inputs, 130 sat-smt UNSAT; termination proved)
$ custom-ir verify --demo __divsi3 --inductive --entry-range r0=0:0xffff   # exit 0
Certificate: inductive at cut points bb33 (164 obligation queries: 164 sat-smt UNSAT; termination proved)
$ custom-ir verify --demo __modsi3 --inductive --mutant         # exit 1 (counterexample)
$ custom-ir check --ir crates/ir-cli/src/verify/data/sanitize_item_id.ir --assert 'bb0:%3 s<= 376'   # exit 0
assert bb0: %3 s<= 0x178: PROVED
$ custom-ir check --ir crates/ir-cli/src/verify/data/sanitize_item_id.ir --assert 'bb0:%3 s< 0'      # exit 1
assert bb0: %3 s< 0x0: COUNTEREXAMPLE %3 = 0x0; params [0x0]
$ custom-ir check --real --symbol GetItemHoldEffect --inline-depth 1 --private-stack --reach bb1 --max-ticks 1   # exit 0
reach bb1: REACHABLE; witness entry registers reg0=0x0 reg13=0xfffffff8 reg14=0x0
```

Exit codes are exactly as listed (the harness takes `custom-ir`'s own status in
pipelines). In an earlier round, the closed-pipe `--mutant` run exited 0 and
`help query` printed the `inspect` usage. The last check exited 2 (`UNKNOWN
(tick limit)`) in round 3. In round 4 the propagation probe, which runs before
CDCL and is bounded by its own 64 steps rather than by ticks, finds the witness;
with round 3's expectation the script reports 42 of 43.

### Invariants

- The only `unsafe` code is `crates/ir-cranelift/src/lib.rs`
  (`#[allow(unsafe_code)]` at line 226, the block at line 253);
  `unsafe_code = "forbid"` elsewhere. `sat-smt` is `#![forbid(unsafe_code)]`.
- `crates/ir-lean/src/` contains no `sorry`, `admit`, `axiom` or `native_decide`
  outside the list of reserved identifiers it rejects.
- No Rust code in `crates/` runs Python; Z3 (ignored tests only) and Lean are
  invoked directly.
- The crate graph is acyclic; `rust-toolchain.toml` pins 1.100.0 with clippy.

## Boundaries

- **Lossless is a replay contract** against a supplied host, not a hardware
  proof. The GBA lifter models the ARM7TDMI, not a cycle-accurate console.
- **SMT and SAT equivalence.**
  - The AIG SAT equivalence (`ir-sat::equiv`) and the exported SMT-LIB2
    queries reject cyclic CFGs and floating point rather than prove weakened
    substitutes.
  - `spec::exact` proves a loop only when the contract annotates it (invariant,
    measure, split); otherwise it unrolls to its budgets.
  - `spec::exact`, `path` and RAM-TV lower floating point exactly through
    `sat-smt`'s QF_FP, with the IR's flags, NaN policies and trap conditions.
  - The fuzzer's SMT tier (`sat-smt` offline, Z3 deep) covers acyclic,
    float-free cases, and calls only through translation validation. Its exact
    SAT oracle includes floating point; Lean does not.
  - `sat-smt` handles bit-vectors up to 65,535 bits (its domains and exhaustive
    evaluator up to 64), and IEEE formats up to 30 exponent and 16,381
    significand bits, without `fp.rem` or real conversions.
  - Its UNSAT answers carry a DRAT proof only in `verify --proof-dir` mode.
    There, an Ackermann pair search beyond its work allowance answers
    inconclusive.
- **`custom-ir check`:** acyclic path projection can model immutable bytes,
  private frames and (under `--ram`) byte-addressed RAM. Loop reach, assertions
  and scalar bounds also support cutpoint induction. A proof about all states
  at a cut is not an entry witness; SAT witnesses require concrete replay.
  Unsupported slices and budgets can still be inconclusive. The acyclic
  projection models floating-point operations and stops a path where one traps.
  `--inline-depth N` first replaces
  direct calls to acyclic callees of at most 64 blocks by their bodies. Under
  `--private-stack`, every ordinary RAM access, used or not, narrows a path to
  where the access completes (aligned and not wrapping).
- **RAM translation validation** compares final RAM, returns and ordered host
  events of two functions over one flat 64-bit byte RAM.
  - **Calls** need a `CallContract`. Supplied callee bodies run in place.
    Opaque calls are ordered events that observe the target, the argument
    registers and the RAM outside the private frame. Afterwards both sides get
    the same fresh values for non-preserved registers and for all RAM except
    the frame bytes the caller keeps, `[sp, entry sp)`. SP must be at a
    constant depth inside the frame. The callee is assumed not to touch those
    bytes, and the caller is assumed not to have published a frame address;
    nothing checks either.
  - **Rejected operations.** A computed target that may name a supplied body,
    and traps (floating-point ones included), are rejected unless no input
    reaches them. Floating-point operations themselves are exact.
  - **Private-frame contract.** It assumes an aligned entry SP of at most 64
    bits, at least the frame size above zero. It keeps out of the frame
    completed accesses whose address term does not mention the entry SP. After
    a branch on SP, that assumption only serves the search for a difference, so
    a difference that needs such an access inside the frame is inconclusive.
  - **Merging.** Paths that reconverge are merged in flat RAM, and never
    under a private-frame contract.
- **L2 is evidence, not a C declaration**: a finite Retypd-style solver over
  observed labels. Shapes, clusters and witnesses do not prove alias identity,
  object bounds or source types. Delegated witnesses are capped per function and
  per export; caps and budget cuts are marked.
- **The ABI return proof** (`ir-passes::returns`, used by `rewrite_corpus`)
  assumes an ABI-private frame: stores through pointers this function did not
  derive from SP (or reload from where it stored one) do not alias its frame,
  and callees do not write the caller's return-address slot.
- **Prologue-spill isolation** holds only under `AbiPrivateLocals`: a pointer
  to a lower local is assumed not to reach the return-address and callee-saved
  spill slots above it through a conforming callee. The index prints this
  contract.
- **Differential receipts are tests, not proofs**; L3 applies only receipts
  issued for exact bytes in a byte-matched project image.
- **CI** needs the sibling `sat_solver` checkout; the workflow marks where it
  plugs in once hosted.
