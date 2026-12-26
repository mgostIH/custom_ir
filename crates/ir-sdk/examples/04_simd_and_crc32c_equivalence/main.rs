//! Example 04: SIMD, pinned-RAM, sNaN, CRC32C, phased loops, receipts, and callee-saved GPRs.
//!
//! Uses only self-contained, auditable x86-64 machine bytes (zero host `cc` dependency):
//! 1. Scalar 8x32-bit zero stores vs. AVX2 1x256-bit `vmovdqu` store under pinned RAM
//!    (`Conditional`, exact `require_under` contract match, `require_closed` fails),
//!    plus a 1-byte mutation (`Divergent` exit code 1 with concrete replay) and an
//!    overlapping-pointer check (never silently assumes disjoint pointers).
//! 2. x86-64 two-sNaN payload divergence (`0x7f800001` / `0x7f800003` -> `0x7fc00001`
//!    vs. `0x7fc00003`) under explicit MXCSR controls (`0x1f80`).
//! 3. Zero-gate GF(2) CRC32C lookup table equivalence against lifted `crc32b`, plus a
//!    single-bit table mutation negative control.
//! 4. Phased `[2,1]`/`[1,2]` pointer-end loop induction (`sum_bytes` 1x vs. 2x unrolled).
//! 5. SysV ELF64 receipt-backed leaf projection telemetry (`attempted`,
//!    `projected_activations`, `original_activations`).
//! 6. `observe_callee_saved_gprs()` catching a patched callee-saved `rbx` clobber.

use std::{
    collections::BTreeSet,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use arch_common::{Lifter, Window, registers::x86::LONG};
use ir_core::{
    ast::{Binary, Binding, Bits, Block, Function, Inst, Op, Operand, RegId, Term, ValueId, Width},
    provenance::Address,
};
use ir_image::{PatchEdit, PatchSet};
use ir_sat::{
    compare::{self as sat_compare, Contract, Proof, Side, Verdict as SatVerdict},
    equiv::RamLimits,
    receipt::{self, ExactMethod, Request},
    spec::{BinaryExit, Bus, Contract as SpecContract, Output, WordInit},
};
use ir_sdk::{
    compare::{CompareVerdict, ComparisonContract, RelationalProofKind},
    prelude::*,
};

const TEXT_BASE: u64 = 0x401000;
const RODATA_BASE: u64 = 0x402000;
const SCALAR_ZERO_32_PC: u64 = TEXT_BASE;
const AVX2_ZERO_32_PC: u64 = TEXT_BASE + 0x30;
const SCALAR_MUT_32_PC: u64 = TEXT_BASE + 0x50;
const COPY_FWD_PC: u64 = TEXT_BASE + 0x80;
const COPY_QWORD_PC: u64 = TEXT_BASE + 0xa0;
const SNAN_AB_PC: u64 = TEXT_BASE + 0xc0;
const SNAN_BA_PC: u64 = TEXT_BASE + 0xe0;
const SUM_1X_PC: u64 = TEXT_BASE + 0x100;
const SUM_2X_PC: u64 = TEXT_BASE + 0x120;
const LEAF_ADD_PC: u64 = TEXT_BASE + 0x160;
const CALLER_LEAF_PC: u64 = TEXT_BASE + 0x180;
const CALLER_INLINE_PC: u64 = TEXT_BASE + 0x1a0;
const CLOBBER_BASE_PC: u64 = TEXT_BASE + 0x1c0;
const CRC32C_POLY: u32 = 0x82f6_3b78;
const CRC32_R32_R8: &[u8] = &[0xf2, 0x40, 0x0f, 0x38, 0xf0, 0xc6]; // crc32 eax, sil
const REG_RAX: RegId = RegId(0);
const REG_RDI: RegId = RegId(7);
const REG_RSI: RegId = RegId(6);
const REG_MXCSR: RegId = arch_common::registers::x86::MXCSR;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary returned by [`run_scenario`] for automated assertions in `cargo test`.
#[derive(Debug)]
pub struct ScenarioSummary {
    pub simd_conditional_contract_matched: bool,
    pub simd_require_closed_rejected: bool,
    pub mutation_exit_code: u8,
    pub overlap_exit_code: u8,
    pub snan_left_rax: u64,
    pub snan_right_rax: u64,
    pub crc32c_gates: u64,
    pub crc32c_affine_reads: u64,
    pub crc32c_bad_diverged: bool,
    pub phased_strides: [usize; 2],
    pub leaf_attempted: u64,
    pub leaf_projected_activations: u64,
    pub leaf_force_original_activations: u64,
    pub callee_saved_without_flag_equiv: bool,
    pub callee_saved_with_flag_divergent: bool,
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> std::io::Result<Self> {
        let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "custom_ir_ex04_{tag}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        Ok(Self(path))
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
    let shoff = 0x1500usize;
    let symtab_off = 0x1680usize;
    let strtab_off = 0x1a00usize;
    let shstrtab_off = 0x1c00usize;
    let mut image = vec![0u8; 0x1d00usize];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64); // e_phoff
    u64_at(&mut image, 40, shoff as u64); // e_shoff
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 5, 0, 4, 0]);
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);

    let mut strings = vec![0u8];
    let mut symbols = vec![0u8; 24]; // STN_UNDEF
    for &(pc, name, bytes) in functions {
        let off = text_file + usize::try_from(pc - TEXT_BASE).expect("code offset");
        image[off..off + bytes.len()].copy_from_slice(bytes);
        symbols.extend_from_slice(&(strings.len() as u32).to_le_bytes());
        symbols.extend_from_slice(&[0x12, 0, 1, 0]); // STB_GLOBAL | STT_FUNC, .text (shndx 1)
        symbols.extend_from_slice(&pc.to_le_bytes());
        symbols.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    let shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    image[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
    image[strtab_off..strtab_off + strings.len()].copy_from_slice(&strings);
    image[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
    for (i, (name, kind, flags, addr, offset, size, link, info, align, entsize)) in [
        (1u32, 1u32, 6u64, TEXT_BASE, text_file as u64, text_size as u64, 0u32, 0u32, 16u64, 0u64),
        (7, 2, 0, 0, symtab_off as u64, symbols.len() as u64, 3, 1, 8, 24),
        (15, 3, 0, 0, strtab_off as u64, strings.len() as u64, 0, 0, 1, 0),
        (23, 3, 0, 0, shstrtab_off as u64, shstrtab.len() as u64, 0, 0, 1, 0),
    ]
    .into_iter()
    .enumerate()
    {
        let at = shoff + 64 * (i + 1);
        u32_at(&mut image, at, name);
        u32_at(&mut image, at + 4, kind);
        u64_at(&mut image, at + 8, flags);
        u64_at(&mut image, at + 16, addr);
        u64_at(&mut image, at + 24, offset);
        u64_at(&mut image, at + 32, size);
        u32_at(&mut image, at + 40, link);
        u32_at(&mut image, at + 44, info);
        u64_at(&mut image, at + 48, align);
        u64_at(&mut image, at + 56, entsize);
    }
    image
}

fn caller_leaf_bytes(caller_pc: u64, target_pc: u64) -> Vec<u8> {
    // sub rsp, 8; call rel32; add rsp, 8; ret
    let mut code = vec![0x48, 0x83, 0xec, 0x08, 0xe8];
    let next = caller_pc + 9;
    let disp = i32::try_from(target_pc as i64 - next as i64).expect("rel32 displacement");
    code.extend_from_slice(&disp.to_le_bytes());
    code.extend_from_slice(&[0x48, 0x83, 0xc4, 0x08, 0xc3]);
    code
}

fn snan_bytes(swap_operands: bool) -> Vec<u8> {
    let mut code = Vec::new();
    // mov eax, 0x7f800001; movd xmm0, eax
    code.extend_from_slice(&[0xb8, 0x01, 0x00, 0x80, 0x7f, 0x66, 0x0f, 0x6e, 0xc0]);
    // mov eax, 0x7f800003; movd xmm1, eax
    code.extend_from_slice(&[0xb8, 0x03, 0x00, 0x80, 0x7f, 0x66, 0x0f, 0x6e, 0xc8]);
    if swap_operands {
        // addss xmm1, xmm0; movd eax, xmm1; ret
        code.extend_from_slice(&[0xf3, 0x0f, 0x58, 0xc8, 0x66, 0x0f, 0x7e, 0xc8, 0xc3]);
    } else {
        // addss xmm0, xmm1; movd eax, xmm0; ret
        code.extend_from_slice(&[0xf3, 0x0f, 0x58, 0xc1, 0x66, 0x0f, 0x7e, 0xc0, 0xc3]);
    }
    code
}

fn crc_step(mut acc: u32, byte: u8, poly: u32) -> u32 {
    acc ^= u32::from(byte);
    for _ in 0..8 {
        if acc & 1 != 0 {
            acc = (acc >> 1) ^ poly;
        } else {
            acc >>= 1;
        }
    }
    acc
}

fn verify_crc32c_zero_gate() -> Result<(u64, u64, bool)> {
    let lifted = arch_x86::X86
        .lift(Window {
            address: Address { context: LONG, pc: TEXT_BASE },
            bytes: CRC32_R32_R8,
        })
        .map_err(SdkError::analysis)?;
    let mut hardware = lifted.function;
    hardware.name = "crc32b".into();
    hardware.params.clear();
    hardware.returns.clear();
    hardware.blocks[0].term = Term::Return(vec![]);
    ir_core::verify::verify(&hardware).map_err(SdkError::analysis)?;

    let lookup = ir_core::text::parse(&format!(
        "fn @lookup() -> () {{
          entry:
            %rax:bv64 = read_reg[0, bv64]
            %rsi:bv64 = read_reg[6, bv64]
            %mix:bv64 = xor %rax, %rsi
            %index:bv64 = and %mix, 255:bv64
            %offset:bv64 = shl %index, 2:bv64
            %address:bv64 = add %offset, {RODATA_BASE}:bv64
            %word:bv32 = read_mem[bv32, le, align=4] %address
            %acc:bv32 = trunc[bv32] %rax
            %high:bv32 = lshr %acc, 8:bv32
            %crc:bv32 = xor %word, %high
            %out:bv64 = zext[bv64] %crc
            write_reg[0, bv64] %out
            ret
        }}"
    ))
    .map_err(SdkError::analysis)?;

    let good_bytes: Vec<u8> = (0..=255u8)
        .flat_map(|i| crc_step(0, i, CRC32C_POLY).to_le_bytes())
        .collect();
    let mut bad_bytes = good_bytes.clone();
    bad_bytes[247 * 4 + 3] ^= 0x80;

    let good_ranges = [(RODATA_BASE, good_bytes.as_slice())];
    let good_img = ir_passes::ReadOnlyImage::new(&good_ranges)
        .map_err(SdkError::analysis)?;
    let good_contract = Contract {
        registers: BTreeSet::from([REG_RAX]),
        sides: [Side::default(), Side { image: (&good_img).into(), table: None }],
        ..Contract::default()
    };
    let limits = RamLimits { max_gates: 0, ..RamLimits::default() };
    let (verdict, stats) = sat_compare::compare_with_stats(&hardware, &lookup, &good_contract, limits);
    if !matches!(verdict, SatVerdict::Equivalent(Proof::Complete)) {
        return Err(SdkError::analysis(format!(
            "expected zero-gate CRC32C equivalence, got {verdict:?}"
        )));
    }

    let bad_ranges = [(RODATA_BASE, bad_bytes.as_slice())];
    let bad_img = ir_passes::ReadOnlyImage::new(&bad_ranges)
        .map_err(SdkError::analysis)?;
    let bad_contract = Contract {
        registers: BTreeSet::from([REG_RAX]),
        sides: [Side::default(), Side { image: (&bad_img).into(), table: None }],
        ..Contract::default()
    };
    let (bad_verdict, _) =
        sat_compare::compare_with_stats(&hardware, &lookup, &bad_contract, RamLimits::default());
    let bad_diverged = matches!(bad_verdict, SatVerdict::Divergent(_));

    // Confirm an independent GF(2) linear bit-map also matches `crc32b` cleanly.
    let mut next_val = 0u32;
    let mut insts = Vec::new();
    let mut emit = |w: Option<Width>, op: Op, args: Vec<Operand>| -> Option<Operand> {
        let results: Vec<Binding> = w
            .map(|width| {
                let id = ValueId(next_val);
                next_val += 1;
                Binding { id, width }
            })
            .into_iter()
            .collect();
        let out = results.first().map(|b| Operand::Value(b.id));
        insts.push(Inst { results, op, args });
        out
    };
    let rax = emit(Some(Width::B64), Op::ReadReg(REG_RAX, Width::B64), vec![]).expect("rax");
    let rsi = emit(Some(Width::B64), Op::ReadReg(REG_RSI, Width::B64), vec![]).expect("rsi");
    let acc_bits: Vec<_> = (0..32u16)
        .filter_map(|bit| emit(Some(Width::B1), Op::Extract { width: Width::B1, lo: bit }, vec![rax.clone()]))
        .collect();
    let src_bits: Vec<_> = (0..8u16)
        .filter_map(|bit| emit(Some(Width::B1), Op::Extract { width: Width::B1, lo: bit }, vec![rsi.clone()]))
        .collect();
    let mut out_bits = Vec::with_capacity(32);
    for out_bit in 0..32u32 {
        let mut expr: Option<Operand> = None;
        for (bit, acc_op) in acc_bits.iter().enumerate() {
            if (crc_step(1u32 << bit, 0, CRC32C_POLY) >> out_bit) & 1 != 0 {
                expr = match expr.take() {
                    None => Some(acc_op.clone()),
                    Some(prev) => emit(Some(Width::B1), Op::Binary(Binary::Xor), vec![prev, acc_op.clone()]),
                };
            }
        }
        for (bit, src_op) in src_bits.iter().enumerate() {
            if (crc_step(0, 1u8 << bit, CRC32C_POLY) >> out_bit) & 1 != 0 {
                expr = match expr.take() {
                    None => Some(src_op.clone()),
                    Some(prev) => emit(Some(Width::B1), Op::Binary(Binary::Xor), vec![prev, src_op.clone()]),
                };
            }
        }
        out_bits.push(expr.unwrap_or_else(|| Operand::Imm(Bits::from_u64(Width::B1, 0))));
    }
    let mut packed = out_bits[31].clone();
    for out_bit in (0..31).rev() {
        let w = Width::new(32 - out_bit as u16).expect("packed width");
        packed = emit(Some(w), Op::Concat, vec![packed, out_bits[out_bit].clone()]).expect("concat");
    }
    let zext = emit(Some(Width::B64), Op::ZExt(Width::B64), vec![packed]).expect("zext");
    emit(None, Op::WriteReg(REG_RAX, Width::B64), vec![zext]);
    let gf2_ref = Function {
        name: "gf2_crc32c".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block { params: vec![], insts, term: Term::Return(vec![]) }],
    };
    let gf2_contract = Contract { registers: BTreeSet::from([REG_RAX]), ..Contract::default() };
    let (gf2_verdict, _) =
        sat_compare::compare_with_stats(&hardware, &gf2_ref, &gf2_contract, RamLimits::default());
    if !matches!(gf2_verdict, SatVerdict::Equivalent(Proof::Complete)) {
        return Err(SdkError::analysis(format!(
            "expected GF(2) CRC32C equivalence, got {gf2_verdict:?}"
        )));
    }

    Ok((stats.gates, stats.affine_reads, bad_diverged))
}

fn build_leaf_receipt_dir(elf_bytes: &[u8], mxcsr: bool) -> Result<TempDir> {
    let dir = TempDir::new("leaf_receipt")
        .map_err(|e| SdkError::io("leaf_receipt tempdir", e))?;
    let exe = ir_image::elf::Executable::load(elf_bytes, None).map_err(SdkError::analysis)?;
    let leaf_addr = Address { context: LONG, pc: LEAF_ADD_PC };
    let leaf_prog = ir_workbench::claim::receipts::x86_program(
        &exe,
        elf_bytes,
        leaf_addr,
        mxcsr,
        ir_sdk::verify::DEFAULT_LIFT_BUDGET,
    )
    .map_err(|e| SdkError::analysis(e.to_string()))?;
    let spec = ir_core::text::parse(
        "fn @leaf_add(%edi: bv64) -> bv64 {
          entry:
            %lo: bv32 = trunc[bv32] %edi
            %sum: bv32 = add %lo, 7:bv32
            %out: bv64 = zext[bv64] %sum
            ret %out
        }",
    )
    .map_err(SdkError::analysis)?;
    let mut contract = SpecContract {
        registers: BTreeSet::from([REG_RDI])
            .into_iter()
            .map(|r| (r, WordInit::Full(Width::B64)))
            .collect(),
        spec_args: vec![ir_sat::spec::Source::Register(REG_RDI)],
        outputs: vec![(Output::Register(REG_RAX), Output::Return(0))],
        binary_exit: BinaryExit::MachineReturn,
        binary_bus: Bus::Flat,
        spec_bus: Bus::Flat,
        ..SpecContract::default()
    };
    receipt::bind_machine(&leaf_prog, &mut contract, 64)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    let req = Request::verification(leaf_prog, spec, contract, ExactMethod::ExactSmtUnsat)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    // Publish a real v5 receipt checked by `ir_sat::receipt`.
    let _ = receipt::publish_with_options(&dir.0, &[req], false)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    Ok(dir)
}

/// Verify that mismatched receipt-session and compare-request default-MXCSR
/// policies are rejected before projecting callees.
pub fn check_receipt_mxcsr_mismatch() -> Result<()> {
    let caller_leaf = caller_leaf_bytes(CALLER_LEAF_PC, LEAF_ADD_PC);
    let elf = build_elf(&[
        (LEAF_ADD_PC, "leaf_add", &[0x8d, 0x47, 0x07, 0xc3]),
        (CALLER_LEAF_PC, "caller_leaf", &caller_leaf),
        (CALLER_INLINE_PC, "caller_inline", &[0x8d, 0x47, 0x07, 0xc3]),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf.clone())?;
    let rsp = X86Reg::from_id(arch_common::registers::x86::RSP)
        .ok_or_else(|| SdkError::target("missing rsp"))?;
    let rax = X86Reg::from_id(REG_RAX).ok_or_else(|| SdkError::target("missing rax"))?;
    let mxcsr_receipt_dir = build_leaf_receipt_dir(&elf, true)?;
    let mxcsr_session = ReceiptSession::load_program(&mxcsr_receipt_dir.0, &program, true)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    let err_missing_flag = program
        .function(CALLER_LEAF_PC)?
        .compare(program.function(CALLER_INLINE_PC)?)
        .canonical_inputs()
        .private_stack(rsp, 256, 16, 8)
        .register(rax)
        .with_left_receipts(&mxcsr_session)
        .run()
        .err()
        .ok_or_else(|| SdkError::analysis("expected MXCSR mismatch error (session=true, compare=false)"))?;
    if !err_missing_flag.to_string().contains("MXCSR policy") {
        return Err(SdkError::analysis(format!("unexpected error: {err_missing_flag}")));
    }

    let plain_receipt_dir = build_leaf_receipt_dir(&elf, false)?;
    let plain_session = ReceiptSession::load_program(&plain_receipt_dir.0, &program, false)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    let err_extra_flag = program
        .function(CALLER_LEAF_PC)?
        .compare(program.function(CALLER_INLINE_PC)?)
        .canonical_inputs()
        .assume_default_mxcsr()
        .private_stack(rsp, 256, 16, 8)
        .register(rax)
        .with_right_receipts(&plain_session)
        .run()
        .err()
        .ok_or_else(|| SdkError::analysis("expected MXCSR mismatch error (session=false, compare=true)"))?;
    if !err_extra_flag.to_string().contains("MXCSR policy") {
        return Err(SdkError::analysis(format!("unexpected error: {err_extra_flag}")));
    }
    Ok(())
}

/// Run all six SDK equivalence scenarios.
pub fn run_scenario() -> Result<ScenarioSummary> {
    let caller_leaf = caller_leaf_bytes(CALLER_LEAF_PC, LEAF_ADD_PC);
    let snan_ab = snan_bytes(false);
    let snan_ba = snan_bytes(true);
    let elf = build_elf(&[
        // scalar_zero_32: xor eax,eax; 8x mov [rdi+4*i],eax; ret
        (
            SCALAR_ZERO_32_PC,
            "scalar_zero_32",
            &[
                0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 0x04, 0x89, 0x47, 0x08, 0x89, 0x47, 0x0c,
                0x89, 0x47, 0x10, 0x89, 0x47, 0x14, 0x89, 0x47, 0x18, 0x89, 0x47, 0x1c, 0xc3,
            ],
        ),
        // avx2_zero_32: vpxor ymm1,ymm1,ymm1; vmovdqu [rdi],ymm1; vzeroupper; ret
        (
            AVX2_ZERO_32_PC,
            "avx2_zero_32",
            &[0xc5, 0xf5, 0xef, 0xc9, 0xc5, 0xfe, 0x7f, 0x0f, 0xc5, 0xf8, 0x77, 0xc3],
        ),
        // scalar_mut_32: same 8x32-bit stores + mov byte ptr [rdi+31], 1; ret
        (
            SCALAR_MUT_32_PC,
            "scalar_mut_32",
            &[
                0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 0x04, 0x89, 0x47, 0x08, 0x89, 0x47, 0x0c,
                0x89, 0x47, 0x10, 0x89, 0x47, 0x14, 0x89, 0x47, 0x18, 0x89, 0x47, 0x1c,
                0xc6, 0x47, 0x1f, 0x01, 0xc3,
            ],
        ),
        // copy_fwd_scalar: copy 8 bytes forward from [rsi] to [rdi]; xor eax,eax; ret
        (
            COPY_FWD_PC,
            "copy_fwd_scalar",
            &[
                0x31, 0xc9, 0x8a, 0x04, 0x0e, 0x88, 0x04, 0x0f, 0xff, 0xc1, 0x83, 0xf9, 0x08,
                0x75, 0xf3, 0x31, 0xc0, 0xc3,
            ],
        ),
        // copy_qword: mov rax,[rsi]; mov [rdi],rax; xor eax,eax; ret
        (COPY_QWORD_PC, "copy_qword", &[0x48, 0x8b, 0x06, 0x48, 0x89, 0x07, 0x31, 0xc0, 0xc3]),
        (SNAN_AB_PC, "snan_ab", &snan_ab),
        (SNAN_BA_PC, "snan_ba", &snan_ba),
        // sum_1x: loop over [rdi, rsi) summing bytes into eax
        (
            SUM_1X_PC,
            "sum_1x",
            &[
                0x31, 0xc0, 0x48, 0x39, 0xf7, 0x74, 0x0a, 0x0f, 0xb6, 0x0f, 0x01, 0xc8, 0x48,
                0xff, 0xc7, 0xeb, 0xf1, 0xc3,
            ],
        ),
        // sum_2x: unrolled 2-byte loop with 1-byte tail over [rdi, rsi)
        (
            SUM_2X_PC,
            "sum_2x",
            &[
                0x31, 0xc0, 0x48, 0x39, 0xf7, 0x74, 0x1f, 0x48, 0x8d, 0x57, 0x01, 0x48, 0x39,
                0xf2, 0x74, 0x11, 0x0f, 0xb6, 0x0f, 0x01, 0xc8, 0x0f, 0xb6, 0x4f, 0x01, 0x01,
                0xc8, 0x48, 0x83, 0xc7, 0x02, 0xeb, 0xe1, 0x0f, 0xb6, 0x0f, 0x01, 0xc8, 0xc3,
            ],
        ),
        // leaf_add: lea eax, [rdi+7]; ret
        (LEAF_ADD_PC, "leaf_add", &[0x8d, 0x47, 0x07, 0xc3]),
        (CALLER_LEAF_PC, "caller_leaf", &caller_leaf),
        // caller_inline: lea eax, [rdi+7]; ret
        (CALLER_INLINE_PC, "caller_inline", &[0x8d, 0x47, 0x07, 0xc3]),
        // clobber_base: mov eax, edi; ret; nop*5 (room for patch clobbering ebx)
        (CLOBBER_BASE_PC, "clobber_base", &[0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90, 0x90]),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf.clone())?;
    let rdi = X86Reg::from_id(REG_RDI).ok_or_else(|| SdkError::target("missing rdi"))?;
    let rsi = X86Reg::from_id(REG_RSI).ok_or_else(|| SdkError::target("missing rsi"))?;
    let rsp = X86Reg::from_id(arch_common::registers::x86::RSP)
        .ok_or_else(|| SdkError::target("missing rsp"))?;
    let mxcsr = X86Reg::from_id(REG_MXCSR).ok_or_else(|| SdkError::target("missing mxcsr"))?;
    let rax = X86Reg::from_id(REG_RAX).ok_or_else(|| SdkError::target("missing rax"))?;

    // 1a. Scalar 8x32-bit stores vs AVX2 1x256-bit store under pinned RAM.
    let simd_out = program
        .function(SCALAR_ZERO_32_PC)?
        .compare(program.function(AVX2_ZERO_32_PC)?)
        .init_reg(rdi, 0x500000)
        .init_reg(mxcsr, 0x1f80)
        .ram(0x500000, 32)
        .observe_ram()
        .assume_default_mxcsr()
        .run()?;
    let simd_require_closed_rejected = matches!(
        simd_out.verdict().require_closed(),
        Err(CompareExpectationError::NotClosed { .. })
    );
    let simd_conditional_contract_matched = match simd_out.verdict() {
        CompareVerdict::Conditional(cond) => {
            let expected: ComparisonContract = cond.contract().clone();
            let wrong = ComparisonContract::closed(BTreeSet::new());
            expected.assume_default_mxcsr
                && expected.ram_spans.contains(&(0x500000, 32))
                && !expected.premises().is_empty()
                && simd_out.verdict().require_under(&expected).is_ok()
                && simd_out.verdict().require_under(&wrong).is_err()
        }
        CompareVerdict::Equivalent(_)
        | CompareVerdict::Divergent(_)
        | CompareVerdict::Inconclusive(_) => false,
    };

    // 1b. 1-byte mutation -> Divergent exit code 1 with concrete replay.
    let mut_out = program
        .function(SCALAR_ZERO_32_PC)?
        .compare(program.function(SCALAR_MUT_32_PC)?)
        .init_reg(rdi, 0x500000)
        .ram(0x500000, 32)
        .observe_ram()
        .run()?;
    let mutation_exit_code = mut_out.verdict().exit_code();

    // 1c. Overlapping src/dst pointers never assumed disjoint.
    let ov_out = program
        .function(COPY_FWD_PC)?
        .compare(program.function(COPY_QWORD_PC)?)
        .init_reg(rsi, 0x100000)
        .init_reg(rdi, 0x100004)
        .ram(0x100000, 12)
        .observe_ram()
        .run()?;
    let overlap_exit_code = ov_out.verdict().exit_code();

    // 2. Two-sNaN payload divergence under explicit MXCSR profile (0x1f80).
    let snan_out = program
        .function(SNAN_AB_PC)?
        .compare(program.function(SNAN_BA_PC)?)
        .init_reg(mxcsr, 0x1f80)
        .register(rax)
        .assume_default_mxcsr()
        .run()?;
    let (snan_left_rax, snan_right_rax) = match snan_out.verdict() {
        CompareVerdict::Divergent(diff) => (
            extract_rax_u64(diff.binary_outputs().unwrap_or("")),
            extract_rax_u64(diff.spec_outputs().unwrap_or("")),
        ),
        CompareVerdict::Equivalent(_)
        | CompareVerdict::Conditional(_)
        | CompareVerdict::Inconclusive(_) => {
            return Err(SdkError::analysis("expected two-sNaN divergence"));
        }
    };

    // 3. Zero-gate GF(2) CRC32C table vs lifted crc32b.
    let (crc32c_gates, crc32c_affine_reads, crc32c_bad_diverged) = verify_crc32c_zero_gate()?;

    // 4. Phased [2,1]/[1,2] pointer-end loop induction.
    let loop_out = program
        .function(SUM_1X_PC)?
        .compare(program.function(SUM_2X_PC)?)
        .canonical_inputs()
        .register(rax)
        .max_blocks(128)
        .run()?;
    let phased_strides = match loop_out.verdict() {
        CompareVerdict::Equivalent(proof) => match proof.proof() {
            RelationalProofKind::PhasedLockstep { strides, .. } => *strides,
            other @ (RelationalProofKind::Complete
            | RelationalProofKind::Specialized { .. }
            | RelationalProofKind::Lockstep { .. }
            | RelationalProofKind::AxiomCertificate(_)) => {
                return Err(SdkError::analysis(format!(
                    "expected PhasedLockstep proof for sum_bytes, got {other:?}"
                )));
            }
        },
        CompareVerdict::Conditional(proof) => match proof.proof() {
            RelationalProofKind::PhasedLockstep { strides, .. } => *strides,
            other @ (RelationalProofKind::Complete
            | RelationalProofKind::Specialized { .. }
            | RelationalProofKind::Lockstep { .. }
            | RelationalProofKind::AxiomCertificate(_)) => {
                return Err(SdkError::analysis(format!(
                    "expected PhasedLockstep proof for sum_bytes, got {other:?}"
                )));
            }
        },
        CompareVerdict::Divergent(_) | CompareVerdict::Inconclusive(_) => {
            return Err(SdkError::analysis(format!(
                "expected sum_bytes loop equivalence, got {:?}",
                loop_out.verdict()
            )));
        }
    };

    // 5. SysV ELF64 machine leaf projection telemetry.
    let receipt_dir = build_leaf_receipt_dir(&elf, false)?;
    let session = ReceiptSession::load_program(&receipt_dir.0, &program, false)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    let proj_out = program
        .function(CALLER_LEAF_PC)?
        .compare(program.function(CALLER_INLINE_PC)?)
        .canonical_inputs()
        .private_stack(rsp, 256, 16, 8)
        .register(rax)
        .with_left_receipts(&session)
        .run()?;
    let leaf_totals = proj_out.telemetry().totals();
    let orig_out = program
        .function(CALLER_LEAF_PC)?
        .compare(program.function(CALLER_INLINE_PC)?)
        .canonical_inputs()
        .private_stack(rsp, 256, 16, 8)
        .register(rax)
        .with_left_receipts(&session)
        .force_original()
        .run()?;
    let orig_totals = orig_out.telemetry().totals();

    // 6. observe_callee_saved_gprs() detects a patched rbx clobber.
    let base_bytes = [0x89u8, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90, 0x90];
    let clobber_bytes = [0xbbu8, 0x63, 0x00, 0x00, 0x00, 0x89, 0xf8, 0xc3];
    let patches = PatchSet::from_edits(vec![PatchEdit::new(
        CLOBBER_BASE_PC,
        base_bytes.to_vec(),
        clobber_bytes.to_vec(),
        Some("clobber rbx".to_owned()),
    )?])?;
    let patched = program.apply_patch(patches)?;
    let without_cs = program
        .function(CLOBBER_BASE_PC)?
        .compare(patched.function(CLOBBER_BASE_PC)?)
        .private_stack(rsp, 256, 16, 8)
        .run()?;
    let with_cs = program
        .function(CLOBBER_BASE_PC)?
        .compare(patched.function(CLOBBER_BASE_PC)?)
        .private_stack(rsp, 256, 16, 8)
        .observe_callee_saved_gprs()
        .run()?;

    Ok(ScenarioSummary {
        simd_conditional_contract_matched,
        simd_require_closed_rejected,
        mutation_exit_code,
        overlap_exit_code,
        snan_left_rax,
        snan_right_rax,
        crc32c_gates,
        crc32c_affine_reads,
        crc32c_bad_diverged,
        phased_strides,
        leaf_attempted: leaf_totals.attempted,
        leaf_projected_activations: leaf_totals.projected_activations,
        leaf_force_original_activations: orig_totals.original_activations,
        callee_saved_without_flag_equiv: matches!(
            without_cs.verdict(),
            CompareVerdict::Equivalent(_) | CompareVerdict::Conditional(_)
        ),
        callee_saved_with_flag_divergent: matches!(
            with_cs.verdict(),
            CompareVerdict::Divergent(_)
        ),
    })
}

fn extract_rax_u64(debug_outputs: &str) -> u64 {
    let Some((_, rest)) = debug_outputs.split_once("Inline(") else {
        return 0;
    };
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    digits.parse::<u64>().unwrap_or(0)
}

fn main() -> Result<()> {
    let s = run_scenario()?;
    println!("04_simd_and_crc32c_equivalence:");
    println!("  SIMD pinned-RAM contract match:  {}", s.simd_conditional_contract_matched);
    println!("  SIMD require_closed rejected:    {}", s.simd_require_closed_rejected);
    println!("  1-byte mutation exit code:       {}", s.mutation_exit_code);
    println!("  overlapping pointer exit code:   {}", s.overlap_exit_code);
    println!("  two-sNaN RAX:                    {:#x} vs {:#x}", s.snan_left_rax, s.snan_right_rax);
    println!(
        "  CRC32C table vs crc32b:          gates={}, affine_reads={}, bad_diverged={}",
        s.crc32c_gates, s.crc32c_affine_reads, s.crc32c_bad_diverged
    );
    println!("  phased loop strides:             {:?}", s.phased_strides);
    println!(
        "  leaf projection telemetry:       attempted={}, projected={}, force_original={}",
        s.leaf_attempted, s.leaf_projected_activations, s.leaf_force_original_activations
    );
    println!(
        "  observe_callee_saved_gprs:       without_equiv={}, with_divergent={}",
        s.callee_saved_without_flag_equiv, s.callee_saved_with_flag_divergent
    );
    Ok(())
}
