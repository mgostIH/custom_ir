//! Example 05: concrete AVX2/FMA evaluation, optional Cranelift parity,
//! concolic trap discovery, honest search-limitation reporting, `Base` vs.
//! `Revision` seed binding, and trap removal via a non-empty [`PatchSet`].
//!
//! Uses only self-contained x86-64 machine bytes (zero host `cc` dependency)
//! and an exclusive `0o700` RAII temporary directory for atomic seed output.

use std::{
    fs, io,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ir_core::{
    ast::{Bits, Width},
    provenance::Address,
};
use ir_image::{PatchEdit, PatchSet};
use ir_sdk::{
    concolic::{SearchLimitation, SeedBindingKind},
    prelude::*,
};

const TEXT_BASE: u64 = 0x401000;
const FMA_PC: u64 = TEXT_BASE;
const CHECK_INPUT_PC: u64 = TEXT_BASE + 0x20;
const BRANCH_PC: u64 = CHECK_INPUT_PC + 6;
const TRAP_PC: u64 = CHECK_INPUT_PC + 8;
const RET_PC: u64 = CHECK_INPUT_PC + 15;
const DEREF_TRAP_PC: u64 = TEXT_BASE + 0x40;
const SCRATCH_DATA_ADDR: u64 = 0x500000;
const F32_14: u64 = 0x4160_0000;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary returned by [`run_scenario`] for automated verification under `cargo test`.
#[derive(Debug)]
pub struct ScenarioSummary {
    /// Final `rax` produced by `fma_lane0` (expected `0x4160_0000` == `14.0f32`).
    pub fma_rax: u64,
    /// True when `vzeroupper` cleared `ymm0h` to zero.
    pub fma_ymm0h_zeroed: bool,
    /// True when `fma_lane0` returned normally under `assume_default_mxcsr`.
    pub fma_returned_with_mxcsr: bool,
    /// True when Cranelift JIT parity matched (always `None` without `cranelift` feature).
    pub cranelift_parity_matched: Option<bool>,
    /// Winning `rdi` value discovered by concolic trap search on `check_input`.
    pub discovered_rdi: u64,
    /// Guest PC of the discovered trap hit (`CHECK_INPUT_PC + 8`).
    pub discovered_trap_pc: Option<u64>,
    /// Replay verification status of the winning case.
    pub winner_replay_status: ir_sdk::ReplayStatus,
    /// True when `Base`-bound seed verified on `Program<Elf64>` and failed on `Revision<Elf64>`.
    pub base_seed_binding_checked: bool,
    /// True when `Revision`-bound seed verified on `Revision<Elf64>` and failed on `Program<Elf64>`.
    pub revision_seed_binding_checked: bool,
    /// True when `deref_and_trap` reached the trap while preserving `AddressOrPayloadConcretized`.
    pub reached_with_concretization: bool,
    /// True when independent concrete replay on base trapped at `TRAP_PC`.
    pub base_replay_trapped: bool,
    /// True when independent concrete replay on patched revision returned cleanly with `rax == 0`.
    pub patched_replay_clean: bool,
    /// True when concolic `.sink_trap()` on patched revision found zero traps across
    /// all branches (never `Reached`), allowing `Unknown` only for `CoveragePruned`.
    pub patched_concolic_no_trap_found: bool,
    /// Actual outcome reported by concolic `.sink_trap()` on the patched revision.
    pub patched_concolic_outcome: String,
    /// Any limitations reported by concolic `.sink_trap()` on the patched revision.
    pub patched_concolic_incomplete: Vec<SearchLimitation>,
    /// Root branch outcomes covered on the patched revision (`covered`, `total`).
    pub patched_concolic_branches: (usize, usize),
    /// Optional count of benchmark files inspected when `CUSTOM_IR_BENCHMARKS_DIR` is set.
    pub optional_benchmark_count: Option<usize>,
}

/// Exclusive `0o700` RAII temporary directory removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> io::Result<Self> {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let path = base.join(format!(
                "custom_ir_ex05_{tag}_{}_{id}_{nanos:x}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(err),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "failed to allocate unique private temp dir",
        ))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

fn build_elf(functions: &[(u64, &str, &[u8])]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let shoff = text_file + text_size + 0x100;
    let symtab_off = shoff + 5 * 64 + 0x40;
    let strtab_off = symtab_off + 0x400;
    let shstrtab_off = strtab_off + 0x400;
    let total_len = shstrtab_off + 0x100;
    let mut image = vec![0u8; total_len];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, shoff as u64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 5, 0, 4, 0]);
    // PT_LOAD[0]: .text (PF_R | PF_X)
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);

    let mut strings = vec![0u8];
    let mut symbols = vec![0u8; 24];
    for &(pc, name, bytes) in functions {
        let off = text_file + usize::try_from(pc - TEXT_BASE).expect("code offset");
        image[off..off + bytes.len()].copy_from_slice(bytes);
        symbols.extend_from_slice(&(strings.len() as u32).to_le_bytes());
        symbols.extend_from_slice(&[0x12, 0, 1, 0]); // STB_GLOBAL | STT_FUNC, .text
        symbols.extend_from_slice(&pc.to_le_bytes());
        symbols.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    let shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    image[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
    image[strtab_off..strtab_off + strings.len()].copy_from_slice(&strings);
    image[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);

    let sections = [
        (1u32, 1u32, 6u64, TEXT_BASE, text_file as u64, text_size as u64, 0u32, 0u32, 16u64, 0u64),
        (7, 2, 0, 0, symtab_off as u64, symbols.len() as u64, 3, 1, 8, 24),
        (15, 3, 0, 0, strtab_off as u64, strings.len() as u64, 0, 0, 1, 0),
        (23, 3, 0, 0, shstrtab_off as u64, shstrtab.len() as u64, 0, 0, 1, 0),
    ];
    for (i, sec) in sections.into_iter().enumerate() {
        let at = shoff + 64 * (i + 1);
        u32_at(&mut image, at, sec.0);
        u32_at(&mut image, at + 4, sec.1);
        u64_at(&mut image, at + 8, sec.2);
        u64_at(&mut image, at + 16, sec.3);
        u64_at(&mut image, at + 24, sec.4);
        u64_at(&mut image, at + 32, sec.5);
        u32_at(&mut image, at + 40, sec.6);
        u32_at(&mut image, at + 44, sec.7);
        u64_at(&mut image, at + 48, sec.8);
        u64_at(&mut image, at + 56, sec.9);
    }
    image
}

fn ymm_f32_splat(lane0: f32, upper: f32) -> Bits {
    let w = Width::new(256).expect("256-bit width");
    let mut bytes = [0u8; 32];
    bytes[0..4].copy_from_slice(&lane0.to_le_bytes());
    for lane in 1..8 {
        bytes[lane * 4..(lane + 1) * 4].copy_from_slice(&upper.to_le_bytes());
    }
    Bits::from_le_bytes(w, &bytes)
}

/// Run the full concrete eval -> concolic trap discovery -> patch -> re-verify workflow.
pub fn run_scenario() -> Result<ScenarioSummary> {
    // 1. Portable x86-64 ELF containing AVX2/FMA, a conditional `ud2` trap,
    //    and a symbolic pointer dereference reaching `ud2` (concretization disclosure).
    let fma_bytes: &[u8] = &[
        0xc4, 0xe2, 0x75, 0xb8, 0xc2, // vfmadd231ps ymm0, ymm1, ymm2
        0xc5, 0xf9, 0x7e, 0xc0, // vmovd eax, xmm0
        0xc5, 0xf8, 0x77, // vzeroupper
        0xc3, // ret
    ];
    let check_input_bytes: &[u8] = &[
        0x81, 0xff, 0x37, 0x13, 0x00, 0x00, // cmp edi, 0x1337
        0x75, 0x02, // jne +2
        0x0f, 0x0b, // ud2 (at CHECK_INPUT_PC + 8)
        0xb8, 0x00, 0x00, 0x00, 0x00, // mov eax, 0 (no undefined flags)
        0xc3, // ret
    ];
    let deref_trap_bytes: &[u8] = &[
        0x8b, 0x07, // mov eax, [rdi]
        0x83, 0xfe, 0x07, // cmp esi, 7
        0x75, 0x02, // jne +2
        0x0f, 0x0b, // ud2
        0xc3, // ret
    ];
    let elf = build_elf(&[
        (FMA_PC, "fma_lane0", fma_bytes),
        (CHECK_INPUT_PC, "check_input", check_input_bytes),
        (DEREF_TRAP_PC, "deref_and_trap", deref_trap_bytes),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf)?;
    let rax = X86Reg::RAX;
    let rdi = X86Reg::RDI;
    let rsi = X86Reg::RSI;
    let ymm0h = X86Reg::YMM0H;

    // Step 1: Concrete AVX2/FMA evaluation (with optional Cranelift JIT parity).
    let fma_eval = program
        .function(FMA_PC)?
        .eval()
        .assume_default_mxcsr()
        .ymm(0, ymm_f32_splat(2.0, 1.0))?
        .ymm(1, ymm_f32_splat(3.0, 1.0))?
        .ymm(2, ymm_f32_splat(4.0, 1.0))?
        .run()?;
    let fma_rax = fma_eval.register(rax).map(Bits::low_u64).unwrap_or(0);
    let fma_ymm0h_zeroed = fma_eval
        .register(ymm0h)
        .is_some_and(|v| v.to_le_bytes().iter().all(|&b| b == 0));
    let fma_returned_with_mxcsr =
        fma_eval.stop.is_returned() && fma_eval.contract.assume_default_mxcsr;

    #[cfg(feature = "cranelift")]
    let cranelift_parity_matched = {
        let parity = program
            .function(FMA_PC)?
            .eval()
            .assume_default_mxcsr()
            .ymm(0, ymm_f32_splat(2.0, 1.0))?
            .ymm(1, ymm_f32_splat(3.0, 1.0))?
            .ymm(2, ymm_f32_splat(4.0, 1.0))?
            .run_with_cranelift_parity()?;
        if !parity.matched() {
            return Err(SdkError::analysis(format!(
                "Cranelift parity failed on fma_lane0: {:?}",
                parity.status
            )));
        }
        Some(true)
    };
    #[cfg(not(feature = "cranelift"))]
    let cranelift_parity_matched = None;

    // Step 2: Concolic trap discovery (verifying witness replay and trap PC),
    // plus Base-bound seed emission on the retained branch PC (`CHECK_INPUT_PC + 8`
    // is the `ud2` trap; `CHECK_INPUT_PC + 6` is the retained `jne` PC in L1).
    let tmp = TempDir::new("seed").map_err(|e| SdkError::io("seed tempdir", e))?;
    let base_seed_path = tmp.0.join("base_trap.seed.json");
    let trap_report = program
        .function(CHECK_INPUT_PC)?
        .concolic()
        .sym_reg(rdi)?
        .sink_trap()?
        .run()?;
    let base_seed_report = program
        .function(CHECK_INPUT_PC)?
        .concolic()
        .sym_reg(rdi)?
        .reach_pc(Address {
            context: arch_common::registers::x86::LONG,
            pc: BRANCH_PC,
        })?
        .emit_seed(&base_seed_path)
        .run()?;
    if trap_report.outcome != ConcolicOutcome::Reached {
        return Err(SdkError::analysis(format!(
            "expected trap discovery to reach ud2, got {:?}",
            trap_report.outcome
        )));
    }
    let winner = trap_report
        .winner()
        .ok_or_else(|| SdkError::analysis("missing winning case for reached trap"))?;
    let discovered_rdi = winner
        .inputs
        .registers
        .get(&rdi.id())
        .map(Bits::low_u64)
        .ok_or_else(|| SdkError::analysis("winning case missing rdi"))?;
    let discovered_trap_pc = winner.trap.as_ref().and_then(|t| t.pc).map(|a| a.pc);
    let winner_replay_status = winner.replay_status;
    let base_seed = base_seed_report
        .verified_seed
        .as_ref()
        .ok_or_else(|| SdkError::analysis("expected verified base seed"))?;

    // Concretization disclosure check: symbolic pointer dereference MUST disclose
    // AddressOrPayloadConcretized even when outcome is Reached.
    let deref_report = program
        .function(DEREF_TRAP_PC)?
        .concolic()
        .sym_reg(rdi)?
        .sym_reg(rsi)?
        .reg_u64(rdi, SCRATCH_DATA_ADDR)?
        .memory(SCRATCH_DATA_ADDR, [0x42u8, 0, 0, 0])
        .sink_trap()?
        .run()?;
    let reached_with_concretization = deref_report.outcome == ConcolicOutcome::Reached
        && deref_report.has_limitation(SearchLimitation::AddressOrPayloadConcretized);

    // Step 3: Independent concrete replay confirming the trap triggers on Base.
    let base_replay = program
        .function(CHECK_INPUT_PC)?
        .eval()
        .reg_u64(rdi, discovered_rdi)?
        .run()?;
    let base_replay_trapped = matches!(
        base_replay.stop,
        EvalStop::Trapped { pc: Some(pc), .. } if pc.pc == TRAP_PC
    );

    // Step 4: Patch `ud2` (0f 0b) -> `nop; nop` (90 90) into a Revision<Elf64>.
    let patch_set = PatchSet::from_edits(vec![PatchEdit::new(
        TRAP_PC,
        vec![0x0f, 0x0b],
        vec![0x90, 0x90],
        Some("replace ud2 with nop;nop".to_owned()),
    )?])?;
    let revision = program.apply_patch(patch_set)?;

    // Base seed must verify on Base and be rejected on Patched Revision.
    let base_seed_binding_checked = base_seed.binding.kind == SeedBindingKind::Base
        && base_seed.verify_on(&program, 1000).is_ok()
        && base_seed.verify_on(&revision, 1000).is_err();

    // Build a Revision-bound seed seeded from the actual discovered winning input
    // reaching RET_PC (retained after patching `ud2` to `nop; nop`) and confirm
    // it is accepted on Revision and rejected on Base.
    let rev_seed_path = tmp.0.join("rev_nop.seed.json");
    let rev_reach = revision
        .function(CHECK_INPUT_PC)?
        .concolic()
        .sym_reg(rdi)?
        .reg_u64(rdi, discovered_rdi)?
        .reach_pc(Address {
            context: arch_common::registers::x86::LONG,
            pc: RET_PC,
        })?
        .emit_seed(&rev_seed_path)
        .run()?;
    let rev_seed = rev_reach
        .verified_seed
        .as_ref()
        .ok_or_else(|| SdkError::analysis("expected verified revision seed"))?;
    let revision_seed_binding_checked = rev_seed.binding.kind == SeedBindingKind::Revision
        && rev_seed.verify_on(&revision, 1000).is_ok()
        && rev_seed.verify_on(&program, 1000).is_err();

    // Independent concrete replay confirms the trap is gone for the actual
    // discovered winning input on Revision.
    let patched_replay = revision
        .function(CHECK_INPUT_PC)?
        .eval()
        .reg_u64(rdi, discovered_rdi)?
        .run()?;
    let patched_replay_clean = patched_replay.stop.is_returned()
        && patched_replay.register(rax).map(Bits::low_u64) == Some(0);

    // Concolic re-check on Revision confirms zero traps are found across both
    // branch outcomes. When `ir-sat` prunes the reverse branch flip already seen
    // on run #1, `ir-sdk` honestly reports `Unknown([CoveragePruned])` rather
    // than hiding the limitation or upgrading to a proof.
    let patched_concolic = revision
        .function(CHECK_INPUT_PC)?
        .concolic()
        .sym_reg(rdi)?
        .sink_trap()?
        .run()?;
    let patched_concolic_no_trap_found = patched_concolic.traps.is_empty()
        && patched_concolic.branches_covered >= 2
        && matches!(
            patched_concolic.outcome,
            ConcolicOutcome::NotReached | ConcolicOutcome::Unknown
        )
        && patched_concolic
            .incomplete
            .iter()
            .all(|&lim| lim == SearchLimitation::CoveragePruned);

    // Step 5: Optional external benchmark execution (never fails if unset).
    // Executes `concolic_easy.elf::magic_and_bounds` reach + eval replay +
    // seed round-trip when `CUSTOM_IR_BENCHMARKS_DIR` points to the benchmark repo.
    let optional_benchmark_count = match std::env::var("CUSTOM_IR_BENCHMARKS_DIR") {
        Ok(dir) if !dir.is_empty() => {
            let bench_elf = PathBuf::from(dir).join("concolic/bin/concolic_easy.elf");
            if !bench_elf.is_file() {
                return Err(SdkError::invalid_argument(format!(
                    "CUSTOM_IR_BENCHMARKS_DIR is set but missing {}",
                    bench_elf.display()
                )));
            }
            let bench_prog = Program::<Elf64>::open_elf(&bench_elf)?;
                let sym = ir_sdk::inspect::elf_symbol(
                    match bench_prog.image().bytes() {
                        ir_image::ImageBytes::Elf(e) => e,
                        ir_image::ImageBytes::Pe(_)
                        | ir_image::ImageBytes::N64(_)
                        | ir_image::ImageBytes::Gba { .. } => {
                            return Err(SdkError::analysis("expected ELF benchmark"));
                        }
                    },
                    "magic_and_bounds",
                )?;
                let rdx = X86Reg::RDX;
                let reach = bench_prog
                    .function(sym.pc)?
                    .concolic()
                    .sym_reg(rdi)?
                    .sym_reg(rsi)?
                    .sym_reg(rdx)?
                    .reach_pc(Address {
                        context: arch_common::registers::x86::LONG,
                        pc: 0x4011ec,
                    })?
                    .run()?;
                if reach.outcome != ConcolicOutcome::Reached {
                    return Err(SdkError::analysis(format!(
                        "magic_and_bounds reach returned {:?}",
                        reach.outcome
                    )));
                }
                let win = reach
                    .winner()
                    .ok_or_else(|| SdkError::analysis("magic_and_bounds missing winner"))?;
                let mut eval_req = bench_prog.function(sym.pc)?.eval();
                for (&id, bits) in &win.inputs.registers {
                    if let Some(reg) = X86Reg::from_id(id) {
                        eval_req = eval_req.reg(reg, bits.clone())?;
                    }
                }
                let replayed = eval_req.run()?;
                if !replayed.stop.is_returned()
                    || replayed.register(rax).map(Bits::low_u64) != Some(0x100)
                {
                    return Err(SdkError::analysis(format!(
                        "magic_and_bounds replay stop={:?} rax={:?}, expected Returned/0x100",
                        replayed.stop,
                        replayed.register(rax).map(Bits::low_u64)
                    )));
                }
                let seed_out = tmp.0.join("easy_magic.seed.json");
                let seed_rep = bench_prog
                    .function(sym.pc)?
                    .concolic()
                    .sym_reg(rdi)?
                    .sym_reg(rsi)?
                    .sym_reg(rdx)?
                    .reach_pc(Address {
                        context: arch_common::registers::x86::LONG,
                        pc: 0x4011e3,
                    })?
                    .emit_seed(&seed_out)
                    .run()?;
                let seed = seed_rep
                    .verified_seed
                    .as_ref()
                    .ok_or_else(|| SdkError::analysis("magic_and_bounds missing verified seed"))?;
                seed.verify_on(&bench_prog, 10_000)?;
                Some(1)
        }
        _ => None,
    };

    Ok(ScenarioSummary {
        fma_rax,
        fma_ymm0h_zeroed,
        fma_returned_with_mxcsr,
        cranelift_parity_matched,
        discovered_rdi,
        discovered_trap_pc,
        winner_replay_status,
        base_seed_binding_checked,
        revision_seed_binding_checked,
        reached_with_concretization,
        base_replay_trapped,
        patched_replay_clean,
        patched_concolic_no_trap_found,
        patched_concolic_outcome: format!("{:?}", patched_concolic.outcome),
        patched_concolic_incomplete: patched_concolic.incomplete,
        patched_concolic_branches: (
            patched_concolic.branches_covered,
            patched_concolic.root_branch_outcomes,
        ),
        optional_benchmark_count,
    })
}

fn main() -> Result<()> {
    let summary = run_scenario()?;
    println!("fma_rax={:#x} ymm0h_zeroed={} mxcsr={}", summary.fma_rax, summary.fma_ymm0h_zeroed, summary.fma_returned_with_mxcsr);
    println!("cranelift_parity={:?}", summary.cranelift_parity_matched);
    println!(
        "discovered_rdi={:#x} trap_pc={:?} replay_status={:?} reached_with_concretization={}",
        summary.discovered_rdi,
        summary.discovered_trap_pc.map(|p| format!("{p:#x}")),
        summary.winner_replay_status,
        summary.reached_with_concretization
    );
    println!(
        "seed_bindings base={} revision={} base_trapped={} patched_clean={} patched_no_trap={} ({} {:?}, branches={}/{})",
        summary.base_seed_binding_checked,
        summary.revision_seed_binding_checked,
        summary.base_replay_trapped,
        summary.patched_replay_clean,
        summary.patched_concolic_no_trap_found,
        summary.patched_concolic_outcome,
        summary.patched_concolic_incomplete,
        summary.patched_concolic_branches.0,
        summary.patched_concolic_branches.1
    );
    if let Some(executed) = summary.optional_benchmark_count {
        println!("optional_benchmarks_executed={executed}");
    }
    if summary.fma_rax != F32_14
        || !summary.fma_ymm0h_zeroed
        || !summary.fma_returned_with_mxcsr
        || summary.cranelift_parity_matched == Some(false)
        || summary.discovered_rdi != 0x1337
        || summary.discovered_trap_pc != Some(TRAP_PC)
        || summary.winner_replay_status != ir_sdk::ReplayStatus::TargetVerified
        || !summary.base_seed_binding_checked
        || !summary.revision_seed_binding_checked
        || !summary.reached_with_concretization
        || !summary.base_replay_trapped
        || !summary.patched_replay_clean
        || !summary.patched_concolic_no_trap_found
        || summary.patched_concolic_branches.0 < 2
    {
        return Err(SdkError::analysis(format!(
            "example 05 scenario assertions failed: {summary:?}"
        )));
    }
    Ok(())
}
