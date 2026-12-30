# ir-sdk

Primary typed Rust API for `custom_ir`. `ir-sdk` wraps analysis, indexing,
lifting, property checking, relational equivalence, concolic exploration,
patching, Lean 4 export, and live runtime sessions behind `#![forbid(unsafe_code)]`.

For the complete compiler-checked API reference and runnable recipes using only
`ir_sdk::prelude::*` + `std`, see [`API.md`](API.md). For the thin `custom-ir`
launcher, see the [repository README](../../README.md).

## Prerequisites and features

- Rust 1.100.0 ([`rust-toolchain.toml`](../../rust-toolchain.toml)) and a native linker.
- A sibling checkout of `../sat_solver` at the commit pinned in
  [`sat_solver.rev`](../../sat_solver.rev) (`sh tools/check_solver_pin.sh` from
  the repository root).
- Optional tools for full example coverage:
  - `lean` on `PATH` for kernel checking in `06_lean_export`
    ([`crates/ir-lean/lean-toolchain`](../ir-lean/lean-toolchain) pins 4.35.0).
  - `ir-linux-adapter` / `ir-gdb-adapter` (built with `-p ir-linux-adapter -p ir-gdb-adapter`)
    for live checks in `08_live_patch_attestation`.
  - `MGBA_BUILD_DIR` (mGBA CMake build containing `libmgba.so`) and
    `POKEEMERALD_DIR` for live replay in `09_emerald_rtc_gameplay`.

| Feature | Default | Enables |
|---|---|---|
| `live` | on | Interactive `Session<T, Linux \| Gdb \| Mgba>` over `ptrace`, GDB RSP, and headless mGBA. |
| `lean` | on | Optional `ir-lean` dependency and `ir_sdk::lean` export/kernel helpers. |
| `gba-replay` | on | Optional `gba-replay` and `emerald-save` helpers for trace verification and Emerald button branches. |
| `cranelift` | off | Opt-in `ir-cranelift` JIT parity helpers (`eval_with_cranelift_parity`, `eval_ir_with_cranelift_parity`). |

## Five-minute quickstart

```rust
use std::path::Path;
use ir_sdk::prelude::*;

fn run(elf_path: &Path, overlay_path: &Path) -> Result<()> {
    let program = Program::<Elf64>::open_elf(elf_path)?;
    let f: FuncRef<'_, Elf64, Base> = program.function_by_name("sum_items")?;
    let g: FuncRef<'_, Elf64, Base> = program.function_by_name("sum_items_fast")?;

    let outcome = f.compare(g).run()?;
    println!("verdict: {:?}", outcome.verdict());

    program.with_workspace(WorkspaceOptions::writable_overlay(overlay_path), |ws| {
        let rev = ws.annotation_revision()?;
        let op = ws.function_annotation(
            f,
            "sum_items_renamed",
            Some("presentation note only".to_owned()),
            OverlayProvenance::Analyst,
        )?;
        let preview = ws.preview_annotations(Some(rev), ConflictPolicy::Fail, &[op])?;
        println!("pending change: {}", preview.any_change());
        Ok(())
    })?;
    Ok(())
}
```

From the repository root (drop `--offline` on a first build without a populated
Cargo cache):

```sh
sh tools/check_solver_pin.sh
cargo test --locked --offline -p ir-sdk
cargo test --locked --offline -p ir-sdk --doc
cargo run --locked --offline -p ir-sdk --example 01_inspect_and_annotate
```

## Runnable examples

Examples live under `crates/ir-sdk/examples/` and run with:

```sh
cargo run --locked --offline -p ir-sdk --example <NAME>
```

| Example | Features | What it exercises | Optional env / flags |
|---|---|---|---|
| `01_inspect_and_annotate` | default | ELF64 byte reads, string search, disassembly, lifting (IR/CFG/pseudo), indexing, and atomic presentation-only overlay preview/commit with stale-revision rejection (`host.elf`). | none |
| `02_gd_noclip_and_patch_impact` | default | Synthetic Win64 PE32+ DLL/EXE linked indexing (`build_linked_index`), empty `PatchSet` rejection, equal-length return-zero patch, and widened `PatchImpact` reporting. | `--gd-exe` / `CUSTOM_IR_GD_EXE` and `--gd-cocos` / `CUSTOM_IR_GD_COCOS` (both required together) |
| `03_checks_and_isa_safety` | default | Self-contained x86-64 property checks (`Machine`, `Conditional`, `Witnessed`) and sealed CPUID/XGETBV ISA-feature dispatch safety (`Safe`, `NoGuardedSites`, `Violation`). | none |
| `04_simd_and_crc32c_equivalence` | default | Scalar vs. AVX2 zero stores under pinned RAM, sNaN payload divergence under explicit MXCSR, GF(2) CRC32C table vs. `crc32b`, `PCLMULQDQ` parity, phased `[1, 2]` / `[2, 1]` loop induction, receipt-backed leaf projection, and `callee_saved_gprs` catching an `rbx` clobber. | none |
| `05_concolic_trap_and_patch` | default (`cranelift` optional) | Concrete AVX2/FMA evaluation (plus optional JIT parity under `--features cranelift`), concolic trap discovery with `SearchLimitation` reporting, `Base` vs. `Revision` seed binding, and trap removal via a non-empty `PatchSet`. | `CUSTOM_IR_BENCHMARKS_DIR` (expects `concolic/bin/concolic_easy.elf`) |
| `06_lean_export` | `lean` | Exports an integer-only x86-64 function with `with_semantics = true`; when `lean` is on `PATH`, checks module type-checking, concrete `runFunction` reduction to `some 0x0d`, and rejection of `some 0x0e`. Reports `SkippedMissingLean` otherwise. | `lean` on `PATH` |
| `07_n64_boot_ranges` | default | Synthetic N64 `.z64`/`.v64` normalization (matching SHA-1), FR0/FR1 context preservation, delay-slot tagging, immutable boot-range verification, and negative controls for tampered ranges/digests. | none |
| `08_live_patch_attestation` | `live` | Self-contained ELF64 live patch/revert attestation via a pure-Rust mock GDB RSP server (`Session<Elf64, Gdb>`) confirming permanent `EvidenceError::CodeGenerationMutated` after revert, plus Linux `diff_exec` when `ir-linux-adapter` is present. | `CUSTOM_IR_PTRACE_ADAPTER`, `CUSTOM_IR_GDB_ADAPTER`, `CUSTOM_IR_REQUIRE_LIVE=1` |
| `09_emerald_rtc_gameplay` | `live` | Portable GBA `RtcEpoch` bounds (`946_684_800..=4_030_862_011`), `TZ=UTC0`/`TZDIR=/dev/null` isolation, `KeysSource`, distinct `GbaSaveRamInput`/`GbaStateInput` types, and GPIO/RTC MMIO exclusion. Optional headless Emerald replay checks determinism, idle divergence, and epoch divergence. | `POKEEMERALD_DIR`, `MGBA_BUILD_DIR`, `CUSTOM_IR_MGBA_ADAPTER`, `CUSTOM_IR_REQUIRE_LIVE=1` |
| `10_dynamic_materialize` | default | End-to-end Dynamic Code D1: x86-64 ARX/XOR stream-cipher unpacker + fixup materialized into `FrozenCode<Elf64>`, lifted to IR/pseudo-C, checked and conditionally compared against a static reference, GBA Thumb / N64 RDRAM snapshot isolation, and negative control verifying self-loads remain dynamic. | none |
| `11_rle_roundtrip_proof` | default | Copy, RLE encoder/decoder, inline and two-call roundtrips. Standalone replay includes shared run-count and prefix-map witnesses. | GCC 16 (`CC`/default `gcc`) |
| `12_industrial_crc32_proof` | default | Standalone CRC32C scalar/four-lane equivalence, combine and streaming concatenation; live-checked single-bit detection and Barrett projection; `ir-eval` cross-checks. | assembler/linker (`CC`) |
| `13_live_dynamic_unpacker` | `live` | Observes RW → RX over IRPB v9, freezes code and a read-only constant in two spans, and checks conditional `RAX` equivalence against a static reference. | Linux x86-64, `ir-linux-adapter`, `CC` |
| `14_overlapping_memmove` | default | Overlapping byte and REP MOVSB loops plus a local 16-byte MOVDQU lemma. | `CC` |
| `15_simd_utf8_equivalence` | default | Scalar/SSSE3 equivalence for symbolic UTF-8 streams; separate finite cert-v2 regressions. | `CC` |

Use `--release` for 11, 12, 14 and 15. They export symbolic v3r3 proofs
and build `ir-cert-check` directly with `rustc`. Replay checks the supplied
lifted IR against the expected problem, not the correctness of the lifter.
Export (including SLR1 elaboration) and standalone replay are timed separately.

## Compile-time soundness guarantees

- **Sealed targets and registers:** `Target` is sealed to `Elf64`, `Pe64`, `Gba`,
  and `N64` (shared x86-64 APIs bound on `X86Target`), and `Register` is sealed
  to `X86Reg`, `GbaReg`, and `MipsReg`. Registers and `FuncRef` handles cannot
  be mixed across architectures.
- **Base vs. patched revisions:** `Program<T>` is `Code<T, Base>` and
  `Revision<T>` is `Code<T, Patched>`. `Patched` keeps its fields private and
  `Program::apply_patch` rejects empty `PatchSet`s, so a `Revision<T>` always
  represents at least one validated edit. `with_workspace` and base-only
  receipt sessions exist only on `Program<T>`, preventing base receipts from
  binding to patched code.
- **Sealed proof and impact tokens:** Relational verdicts (`CompareVerdict`:
  `ClosedEquivalence`, `ConditionalEquivalence`, `ReplayedDifference`), check
  verdicts (`CheckVerdict`, `IsaSafetyVerdict`), and patch-impact wrappers
  (`ExactPatchImpact`, `PatchImpact`) keep constructors/fields private so
  callers cannot forge closed, exact, or safe outcomes.
- **Backend-typed live sessions:** `Session<T, B>` binds `Target` to sealed
  `LiveBackend` (`Linux`, `Gdb`, `Mgba`). `launch_linux` exists only on
  `Session<Elf64, Linux>`, `apply_revision` exists only on `Session<T, Gdb>`,
  and `RtcEpoch`, `KeysSource`, `GbaSaveRamInput`, and `GbaStateInput` apply
  only to mGBA/GBA launches.
- **Borrow-checked observations:** `Session::observations` borrows `&mut self`
  for the lifetime of `UntrustedProposal<'_>`, preventing stepping, running, or
  patch mutation while observations are live.
- **Dynamic frozen code firewall:** `FrozenCode<T>` is a sibling type (not a
  `CodeState`), exposing no `.image()` and binding an empty immutable-data
  view. `FrozenDecision` carries `AssumesFrozenFetchWindow` on all three
  variants; `FrozenCompareVerdict::Conditional` and `Divergent` carry it
  (`Inconclusive` does not), and neither yields `ProvedOnMachine` or
  `ClosedEquivalence`.
- **Doctests:** The `no_run` positive control, compiler-checked [`API.md`](API.md)
  recipes, and 27 `compile_fail` doctests live in `crates/ir-sdk/src/lib.rs` (plus 7 in
  `crates/ir-sdk/src/verify/script/mod.rs`), running under
  `cargo test --locked --offline -p ir-sdk --doc`.

