//! Example 04: SIMD, pinned-RAM, sNaN, CRC32C, PCLMULQDQ, phased loops, receipts,
//! and callee-saved GPRs.
//!
//! Uses only self-contained, auditable x86-64 machine bytes (zero host `cc` dependency):
//! 1. Scalar 8x32-bit zero stores vs. AVX2 1x256-bit `vmovdqu` store under pinned RAM
//!    (`Conditional`, independently constructed expected [`ComparisonContract`],
//!    `require_closed` fails), plus a 1-byte mutation (`Divergent` exit code 1 with
//!    concrete replay) and an overlapping-pointer check.
//! 2. x86-64 two-sNaN payload divergence (`0x7f800001` / `0x7f800003` -> `0x7fc00001`
//!    vs. `0x7fc00003`) under explicit MXCSR controls (`0x1f80`), reading structured
//!    output values directly without parsing `Debug` strings.
//! 3. Zero-gate GF(2) CRC32C lookup table equivalence against lifted `crc32b`
//!    routed through `ir_sdk::compare`, plus a single-bit table mutation negative
//!    control, and compact zero-gate `PCLMULQDQ` parity in both operand orders.
//! 4. Phased `[1, 2]` and `[2, 1]` pointer-end loop induction (`sum_bytes` 1x vs. 2x
//!    and 2x vs. 1x).
//! 5. SysV ELF64 receipt-backed leaf projection telemetry (`attempted`,
//!    `projected_activations`, `original_activations`).
//! 6. `observe_callee_saved_gprs()` catching a patched callee-saved `rbx` clobber.

use std::{
    collections::BTreeSet,
    fs,
    io,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use arch_common::{Lifter, Window, registers::x86::LONG};
use ir_core::{
    ast::{Binary, Binding, Bits, Block, Function, Inst, Op, Operand, RegId, Term, ValueId, Width},
    provenance::Address,
};
use ir_image::{AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest, admit};
use ir_sat::{
    equiv::RamLimits,
    receipt::{self, ExactMethod, Request},
    spec::{BinaryExit, Bus, Contract as SpecContract, Output, WordInit},
};
use ir_sdk::{
    compare::{
        AxiomSubject, CompareVerdict, PinnedComparisonOptions, RelationalProofKind, compare_ir,
        expected_pinned_contract,
    },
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
const CRC32_HW_PC: u64 = TEXT_BASE;
const CRC32_TBL_PC: u64 = TEXT_BASE + 0x20;
const CRC32C_POLY: u32 = 0x82f6_3b78;
const CRC32_R32_R8: &[u8] = &[0xf2, 0x40, 0x0f, 0x38, 0xf0, 0xc6]; // crc32 eax, sil
const PCLMUL_KEY_LO: u64 = 0x82f6_3b78_0000_0001;
const PCLMUL_KEY_HI: u64 = 0x0001_5444_2bd4_a5a5;
const PCLMUL_KEY_PAIR: u128 = (PCLMUL_KEY_LO as u128) | ((PCLMUL_KEY_HI as u128) << 64);
const REG_RAX: RegId = RegId(0);
const REG_RDI: RegId = RegId(7);
const REG_RSI: RegId = RegId(6);
const REG_XMM0: RegId = RegId(32);
const REG_XMM1: RegId = RegId(33);
const REG_MXCSR: RegId = arch_common::registers::x86::MXCSR;
const XMM_WIDTH: Width = Width::new(128).expect("positive XMM width");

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
    pub pclmul_both_orders_zero_gate: bool,
    pub phased_strides: [usize; 2],
    pub phased_strides_rev: [usize; 2],
    pub leaf_attempted: u64,
    pub leaf_projected_activations: u64,
    pub leaf_force_original_activations: u64,
    pub callee_saved_without_flag_equiv: bool,
    pub callee_saved_with_flag_divergent: bool,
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
                "custom_ir_ex04_{tag}_{}_{id}_{nanos:x}",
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
    build_elf_with_rodata(functions, &[])
}

fn build_elf_with_rodata(functions: &[(u64, &str, &[u8])], rodata: &[u8]) -> Vec<u8> {
    let has_rodata = !rodata.is_empty();
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let rodata_file = 0x1400usize;
    let rodata_size = if has_rodata { rodata.len().max(0x400) } else { 0 };
    let rodata_end = rodata_file + rodata_size;
    let phnum: u16 = if has_rodata { 2 } else { 1 };
    let shnum: u16 = if has_rodata { 6 } else { 5 };
    let shstr_idx: u16 = shnum - 1;
    let shoff = rodata_end.next_multiple_of(16) + 0x100;
    let symtab_off = shoff + usize::from(shnum) * 64 + 0x40;
    let strtab_off = symtab_off + 0x400;
    let shstrtab_off = strtab_off + 0x400;
    let total_len = shstrtab_off + 0x100;
    let mut image = vec![0u8; total_len];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64); // e_phoff
    u64_at(&mut image, 40, shoff as u64); // e_shoff
    image[52..64].copy_from_slice(&[
        64,
        0,
        56,
        0,
        phnum as u8,
        0,
        64,
        0,
        shnum as u8,
        0,
        shstr_idx as u8,
        0,
    ]);
    // PT_LOAD[0]: .text (PF_R | PF_X)
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);
    if has_rodata {
        // PT_LOAD[1]: .rodata (PF_R)
        let ph = 64 + 56;
        u32_at(&mut image, ph, 1);
        u32_at(&mut image, ph + 4, 4);
        u64_at(&mut image, ph + 8, rodata_file as u64);
        u64_at(&mut image, ph + 16, RODATA_BASE);
        u64_at(&mut image, ph + 24, RODATA_BASE);
        u64_at(&mut image, ph + 32, rodata.len() as u64);
        u64_at(&mut image, ph + 40, rodata.len() as u64);
        u64_at(&mut image, ph + 48, 0x100);
        image[rodata_file..rodata_file + rodata.len()].copy_from_slice(rodata);
    }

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
    let shstrtab: &[u8] = if has_rodata {
        b"\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0"
    } else {
        b"\0.text\0.symtab\0.strtab\0.shstrtab\0"
    };
    image[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
    image[strtab_off..strtab_off + strings.len()].copy_from_slice(&strings);
    image[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
    struct ElfSection {
        name: u32,
        kind: u32,
        flags: u64,
        addr: u64,
        offset: u64,
        size: u64,
        link: u32,
        info: u32,
        align: u64,
        entsize: u64,
    }
    let sections: Vec<ElfSection> = if has_rodata {
        vec![
            ElfSection { name: 1, kind: 1, flags: 6, addr: TEXT_BASE, offset: text_file as u64, size: text_size as u64, link: 0, info: 0, align: 16, entsize: 0 },
            ElfSection { name: 7, kind: 1, flags: 2, addr: RODATA_BASE, offset: rodata_file as u64, size: rodata.len() as u64, link: 0, info: 0, align: 16, entsize: 0 },
            ElfSection { name: 15, kind: 2, flags: 0, addr: 0, offset: symtab_off as u64, size: symbols.len() as u64, link: 4, info: 1, align: 8, entsize: 24 },
            ElfSection { name: 23, kind: 3, flags: 0, addr: 0, offset: strtab_off as u64, size: strings.len() as u64, link: 0, info: 0, align: 1, entsize: 0 },
            ElfSection { name: 31, kind: 3, flags: 0, addr: 0, offset: shstrtab_off as u64, size: shstrtab.len() as u64, link: 0, info: 0, align: 1, entsize: 0 },
        ]
    } else {
        vec![
            ElfSection { name: 1, kind: 1, flags: 6, addr: TEXT_BASE, offset: text_file as u64, size: text_size as u64, link: 0, info: 0, align: 16, entsize: 0 },
            ElfSection { name: 7, kind: 2, flags: 0, addr: 0, offset: symtab_off as u64, size: symbols.len() as u64, link: 3, info: 1, align: 8, entsize: 24 },
            ElfSection { name: 15, kind: 3, flags: 0, addr: 0, offset: strtab_off as u64, size: strings.len() as u64, link: 0, info: 0, align: 1, entsize: 0 },
            ElfSection { name: 23, kind: 3, flags: 0, addr: 0, offset: shstrtab_off as u64, size: shstrtab.len() as u64, link: 0, info: 0, align: 1, entsize: 0 },
        ]
    };
    for (i, sec) in sections.into_iter().enumerate() {
        let at = shoff + 64 * (i + 1);
        u32_at(&mut image, at, sec.name);
        u32_at(&mut image, at + 4, sec.kind);
        u64_at(&mut image, at + 8, sec.flags);
        u64_at(&mut image, at + 16, sec.addr);
        u64_at(&mut image, at + 24, sec.offset);
        u64_at(&mut image, at + 32, sec.size);
        u32_at(&mut image, at + 40, sec.link);
        u32_at(&mut image, at + 44, sec.info);
        u64_at(&mut image, at + 48, sec.align);
        u64_at(&mut image, at + 56, sec.entsize);
    }
    image
}

fn caller_leaf_bytes(caller_pc: u64, target_pc: u64) -> Vec<u8> {
    let mut code = vec![0x48, 0x83, 0xec, 0x08, 0xe8];
    let next = caller_pc + 9;
    let disp = i32::try_from(target_pc as i64 - next as i64).expect("rel32 displacement");
    code.extend_from_slice(&disp.to_le_bytes());
    code.extend_from_slice(&[0x48, 0x83, 0xc4, 0x08, 0xc3]);
    code
}

fn snan_bytes(swap_operands: bool) -> Vec<u8> {
    let mut code = Vec::new();
    code.extend_from_slice(&[0xb8, 0x01, 0x00, 0x80, 0x7f, 0x66, 0x0f, 0x6e, 0xc0]);
    code.extend_from_slice(&[0xb8, 0x03, 0x00, 0x80, 0x7f, 0x66, 0x0f, 0x6e, 0xc8]);
    if swap_operands {
        code.extend_from_slice(&[0xf3, 0x0f, 0x58, 0xc8, 0x66, 0x0f, 0x7e, 0xc8, 0xc3]);
    } else {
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

fn crc32_lookup_bytes() -> Vec<u8> {
    // mov ecx, eax; xor ecx, esi; movzx ecx, cl; mov edx, RODATA_BASE;
    // mov ecx, [rdx + rcx*4]; shr eax, 8; xor eax, ecx; ret
    let mut code = vec![0x89, 0xc1, 0x31, 0xf1, 0x0f, 0xb6, 0xc9, 0xba];
    code.extend_from_slice(&(RODATA_BASE as u32).to_le_bytes());
    code.extend_from_slice(&[0x8b, 0x0c, 0x8a, 0xc1, 0xe8, 0x08, 0x31, 0xc8, 0xc3]);
    code
}

fn verify_crc32c_zero_gate() -> Result<(u64, u64, bool)> {
    let mut hw_bytes = CRC32_R32_R8.to_vec();
    hw_bytes.push(0xc3); // ret
    let tbl_bytes = crc32_lookup_bytes();
    let good_bytes: Vec<u8> = (0..=255u8)
        .flat_map(|i| crc_step(0, i, CRC32C_POLY).to_le_bytes())
        .collect();
    let mut bad_bytes = good_bytes.clone();
    bad_bytes[247 * 4 + 3] ^= 0x80;

    let good_elf = build_elf_with_rodata(
        &[(CRC32_HW_PC, "crc32b", &hw_bytes), (CRC32_TBL_PC, "lookup", &tbl_bytes)],
        &good_bytes,
    );
    let bad_elf = build_elf_with_rodata(
        &[(CRC32_HW_PC, "crc32b", &hw_bytes), (CRC32_TBL_PC, "lookup", &tbl_bytes)],
        &bad_bytes,
    );
    let good_prog = Program::<Elf64>::from_elf_bytes(good_elf)?;
    let bad_prog = Program::<Elf64>::from_elf_bytes(bad_elf)?;
    let rax = X86Reg::from_id(REG_RAX).ok_or_else(|| SdkError::target("missing rax"))?;
    let rsp = X86Reg::from_id(arch_common::registers::x86::RSP)
        .ok_or_else(|| SdkError::target("missing rsp"))?;

    // Route CRC32C lookup comparison directly through `ir_sdk::compare` (machine
    // ELF with `.rodata` table AND zero-gate IR check via `compare_ir`).
    let machine_out = good_prog
        .function(CRC32_HW_PC)?
        .compare(good_prog.function(CRC32_TBL_PC)?)
        .canonical_inputs()
        .private_stack(rsp, 256, 16, 8)
        .register(rax)
        .run()?;
    if !matches!(machine_out.verdict(), CompareVerdict::Equivalent(_) | CompareVerdict::Conditional(_))
        || machine_out.stats().affine_reads != 1
    {
        return Err(SdkError::analysis(format!(
            "expected machine CRC32C equivalence with affine_reads=1 via ir_sdk::compare, got {:?} stats={:?}",
            machine_out.verdict(),
            machine_out.stats()
        )));
    }
    let machine_bad_out = bad_prog
        .function(CRC32_HW_PC)?
        .compare(bad_prog.function(CRC32_TBL_PC)?)
        .canonical_inputs()
        .private_stack(rsp, 256, 16, 8)
        .register(rax)
        .run()?;
    let bad_diverged = matches!(machine_bad_out.verdict(), CompareVerdict::Divergent(_));

    // Confirm zero-gate (0 SAT gates, 1 affine read) GF(2) CRC32C lookup equivalence via `compare_ir`.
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

    let lookup_ir = ir_core::text::parse(&format!(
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
    let good_ir_out = compare_ir(
        &hardware,
        &lookup_ir,
        BTreeSet::from([REG_RAX]),
        &[],
        &[(RODATA_BASE, good_bytes.as_slice())],
        RamLimits { max_gates: 0, ..RamLimits::default() },
    )?;
    if !matches!(good_ir_out.verdict(), CompareVerdict::Equivalent(_) | CompareVerdict::Conditional(_)) {
        return Err(SdkError::analysis(format!(
            "expected zero-gate CRC32C IR equivalence via ir_sdk::compare_ir, got {:?}",
            good_ir_out.verdict()
        )));
    }
    let stats = good_ir_out.stats();
    let bad_ir_out = compare_ir(
        &hardware,
        &lookup_ir,
        BTreeSet::from([REG_RAX]),
        &[],
        &[(RODATA_BASE, bad_bytes.as_slice())],
        RamLimits::default(),
    )?;
    let bad_diverged = bad_diverged && matches!(bad_ir_out.verdict(), CompareVerdict::Divergent(_));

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
    let rax_v = emit(Some(Width::B64), Op::ReadReg(REG_RAX, Width::B64), vec![]).expect("rax");
    let rsi_v = emit(Some(Width::B64), Op::ReadReg(REG_RSI, Width::B64), vec![]).expect("rsi");
    let acc_bits: Vec<_> = (0..32u16)
        .filter_map(|bit| emit(Some(Width::B1), Op::Extract { width: Width::B1, lo: bit }, vec![rax_v.clone()]))
        .collect();
    let src_bits: Vec<_> = (0..8u16)
        .filter_map(|bit| emit(Some(Width::B1), Op::Extract { width: Width::B1, lo: bit }, vec![rsi_v.clone()]))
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
    let gf2_out = compare_ir(
        &hardware,
        &gf2_ref,
        BTreeSet::from([REG_RAX]),
        &[],
        &[],
        RamLimits::default(),
    )?;
    if !matches!(gf2_out.verdict(), CompareVerdict::Equivalent(_)) {
        return Err(SdkError::analysis(format!(
            "expected GF(2) CRC32C equivalence, got {:?}",
            gf2_out.verdict()
        )));
    }
    Ok((stats.gates, stats.affine_reads, bad_diverged))
}

fn concat_balanced(
    emit: &mut impl FnMut(Option<Width>, Op, Vec<Operand>) -> Option<Operand>,
    bits: &[Operand],
) -> Operand {
    if bits.len() == 1 {
        return bits[0].clone();
    }
    let mid = bits.len() / 2;
    let lo = concat_balanced(emit, &bits[..mid]);
    let hi = concat_balanced(emit, &bits[mid..]);
    let w = Width::new(bits.len() as u16).expect("concat width");
    emit(Some(w), Op::Concat, vec![hi, lo]).expect("concat")
}

fn verify_pclmulqdq_zero_gate() -> Result<bool> {
    let imm = 0x00_u8;
    let limits = RamLimits { max_gates: 0, ..RamLimits::default() };
    for key_in_src1 in [false, true] {
        let mut next_val = 0u32;
        let mut l_insts = Vec::new();
        let mut emit_l = |w: Option<Width>, op: Op, args: Vec<Operand>| -> Option<Operand> {
            let results: Vec<Binding> = w
                .map(|width| {
                    let id = ValueId(next_val);
                    next_val += 1;
                    Binding { id, width }
                })
                .into_iter()
                .collect();
            let out = results.first().map(|b| Operand::Value(b.id));
            l_insts.push(Inst { results, op, args });
            out
        };
        let const_reg = if key_in_src1 { REG_XMM0 } else { REG_XMM1 };
        emit_l(
            None,
            Op::WriteReg(const_reg, XMM_WIDTH),
            vec![Operand::Imm(Bits::from_le_bytes(XMM_WIDTH, &PCLMUL_KEY_PAIR.to_le_bytes()))],
        );
        let lifted = arch_x86::X86
            .lift(Window {
                address: Address { context: LONG, pc: TEXT_BASE },
                bytes: &[0x66, 0x0f, 0x3a, 0x44, 0xc1, imm],
            })
            .map_err(SdkError::analysis)?;
        let mut remap = std::collections::HashMap::<ValueId, ValueId>::new();
        for inst in &lifted.function.blocks[0].insts {
            if let Op::WriteReg(reg, _) = inst.op
                && reg == arch_common::registers::x86::RIP
            {
                continue;
            }
            let args = inst
                .args
                .iter()
                .map(|a| match a {
                    Operand::Value(id) => Operand::Value(remap[id]),
                    Operand::Imm(bits) => Operand::Imm(bits.clone()),
                })
                .collect();
            let results: Vec<Binding> = inst
                .results
                .iter()
                .map(|b| {
                    let fresh = Binding { id: ValueId(next_val), width: b.width };
                    next_val += 1;
                    remap.insert(b.id, fresh.id);
                    fresh
                })
                .collect();
            l_insts.push(Inst { results, op: inst.op.clone(), args });
        }
        let left_fn = Function {
            name: "pclmul_hw".into(),
            params: vec![],
            returns: vec![],
            blocks: vec![Block { params: vec![], insts: l_insts, term: Term::Return(vec![]) }],
        };
        ir_core::verify::verify(&left_fn).map_err(SdkError::analysis)?;

        let mut r_val = 0u32;
        let mut r_insts = Vec::new();
        let mut emit_r = |w: Option<Width>, op: Op, args: Vec<Operand>| -> Option<Operand> {
            let results: Vec<Binding> = w
                .map(|width| {
                    let id = ValueId(r_val);
                    r_val += 1;
                    Binding { id, width }
                })
                .into_iter()
                .collect();
            let out = results.first().map(|b| Operand::Value(b.id));
            r_insts.push(Inst { results, op, args });
            out
        };
        let sym_reg = if key_in_src1 { REG_XMM1 } else { REG_XMM0 };
        let sym_vec = emit_r(Some(XMM_WIDTH), Op::ReadReg(sym_reg, XMM_WIDTH), vec![]).expect("sym");
        let sym_bits: Vec<_> = (0..64u16)
            .filter_map(|j| emit_r(Some(Width::B1), Op::Extract { lo: j, width: Width::B1 }, vec![sym_vec.clone()]))
            .collect();
        let mut out_bits = Vec::with_capacity(128);
        for k in 0..128usize {
            let mut expr: Option<Operand> = None;
            for (j, sym_bit) in sym_bits.iter().enumerate() {
                if let Some(shift) = k.checked_sub(j)
                    && shift < 64
                    && ((PCLMUL_KEY_LO >> shift) & 1) != 0
                {
                    expr = match expr.take() {
                        None => Some(sym_bit.clone()),
                        Some(prev) => emit_r(Some(Width::B1), Op::Binary(Binary::Xor), vec![prev, sym_bit.clone()]),
                    };
                }
            }
            out_bits.push(expr.unwrap_or_else(|| Operand::Imm(Bits::from_u64(Width::B1, 0))));
        }
        let packed = concat_balanced(&mut emit_r, &out_bits);
        emit_r(None, Op::WriteReg(REG_XMM0, XMM_WIDTH), vec![packed]);
        let right_fn = Function {
            name: "pclmul_xor_ref".into(),
            params: vec![],
            returns: vec![],
            blocks: vec![Block { params: vec![], insts: r_insts, term: Term::Return(vec![]) }],
        };
        ir_core::verify::verify(&right_fn).map_err(SdkError::analysis)?;

        let out = compare_ir(
            &left_fn,
            &right_fn,
            BTreeSet::from([REG_XMM0]),
            &[],
            &[],
            limits,
        )?;
        if !matches!(out.verdict(), CompareVerdict::Equivalent(_)) || out.stats().gates != 0 {
            return Err(SdkError::analysis(format!(
                "expected zero-gate PCLMULQDQ equivalence (key_in_src1={key_in_src1}), got {:?} gates={}",
                out.verdict(),
                out.stats().gates
            )));
        }
    }
    Ok(true)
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
    let _ = receipt::publish_with_options(&dir.0, &[req], false)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    Ok(dir)
}

fn phased_strides_of(outcome: &ir_sdk::compare::CompareOutcome, label: &str) -> Result<[usize; 2]> {
    let kind = match outcome.verdict() {
        CompareVerdict::Equivalent(proof) => proof.proof(),
        CompareVerdict::Conditional(proof) => proof.proof(),
        CompareVerdict::Divergent(_) | CompareVerdict::Inconclusive(_) => {
            return Err(SdkError::analysis(format!(
                "expected {label} loop equivalence, got {:?}",
                outcome.verdict()
            )));
        }
    };
    match kind {
        RelationalProofKind::PhasedLockstep { strides, .. } => Ok(*strides),
        other @ (RelationalProofKind::Complete
        | RelationalProofKind::Specialized { .. }
        | RelationalProofKind::Lockstep { .. }
        | RelationalProofKind::AxiomCertificate(_)) => Err(SdkError::analysis(format!(
            "expected PhasedLockstep proof for {label}, got {other:?}"
        ))),
    }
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

fn copy_dir_all(src: &std::path::Path, dst: &std::path::Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let target = dst.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copy_dir_all(&entry.path(), &target)?;
        } else {
            fs::copy(entry.path(), target)?;
        }
    }
    Ok(())
}

/// Verify that a project-backed [`Workspace::receipts`] borrow flows directly
/// into both [`CheckBuilder::with_receipts`] and [`CompareRequest::with_left_receipts`]
/// without constructing a separate owned [`ReceiptSession`].
pub fn check_workspace_receipts_flow() -> Result<()> {
    use ir_workbench::workspace::{Capabilities, Capability};

    let caller_leaf = caller_leaf_bytes(CALLER_LEAF_PC, LEAF_ADD_PC);
    let elf = build_elf(&[
        (LEAF_ADD_PC, "leaf_add", &[0x8d, 0x47, 0x07, 0xc3]),
        (CALLER_LEAF_PC, "caller_leaf", &caller_leaf),
        (CALLER_INLINE_PC, "caller_inline", &[0x8d, 0x47, 0x07, 0xc3]),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf.clone())?;
    let receipt_dir = build_leaf_receipt_dir(&elf, false)?;
    let proj_dir = TempDir::new("ws_proj").map_err(|e| SdkError::io("ws_proj tempdir", e))?;
    let dst_receipts = proj_dir.0.join("receipts");
    copy_dir_all(&receipt_dir.0, &dst_receipts)
        .map_err(|e| SdkError::io("copy receipt dir", e))?;
    let manifest = serde_json::json!({
        "version": 1,
        "sha1": program.digest(),
        "isa": "x86",
        "abi": "sysv",
        "load_base": 0,
        "receipt_package": {
            "format": "custom-ir-receipts-v5",
            "path": "receipts"
        }
    });
    fs::write(proj_dir.0.join("manifest.json"), manifest.to_string())
        .map_err(|e| SdkError::io("write manifest.json", e))?;

    let rsp = X86Reg::from_id(arch_common::registers::x86::RSP)
        .ok_or_else(|| SdkError::target("missing rsp"))?;
    let rax = X86Reg::from_id(REG_RAX).ok_or_else(|| SdkError::target("missing rax"))?;
    let opts = WorkspaceOptions {
        capabilities: Capabilities::default().with(Capability::Proof),
        project: Some(proj_dir.0.clone()),
        ..WorkspaceOptions::default()
    };
    let (check_status, check_debug, cmp_attempted) = program.with_workspace(opts, |ws| {
        let receipts = ws
            .receipts()
            .ok_or_else(|| SdkError::workspace("expected project-backed ws.receipts()"))?;
        let check_res = program
            .function(CALLER_LEAF_PC)?
            .check()
            .with_receipts(receipts)
            .reach("return")
            .run_one()?;
        let cmp_out = program
            .function(CALLER_LEAF_PC)?
            .compare(program.function(CALLER_INLINE_PC)?)
            .canonical_inputs()
            .private_stack(rsp, 256, 16, 8)
            .register(rax)
            .with_left_receipts(receipts)
            .run()?;
        Ok((
            check_res.decision().status(),
            check_res.detail().to_owned(),
            cmp_out.telemetry().totals().attempted,
        ))
    })?;
    if !matches!(check_status, "proved" | "conditional" | "witnessed") {
        return Err(SdkError::analysis(format!(
            "expected proved/conditional/witnessed reach check via ws.receipts(), got {check_status}: {check_debug}"
        )));
    }
    if cmp_attempted == 0 {
        return Err(SdkError::analysis(
            "expected compare via ws.receipts() to attempt receipt projection",
        ));
    }
    Ok(())
}

/// Run all SDK equivalence scenarios.
pub fn run_scenario() -> Result<ScenarioSummary> {
    let caller_leaf = caller_leaf_bytes(CALLER_LEAF_PC, LEAF_ADD_PC);
    let snan_ab = snan_bytes(false);
    let snan_ba = snan_bytes(true);
    let elf = build_elf(&[
        (
            SCALAR_ZERO_32_PC,
            "scalar_zero_32",
            &[
                0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 0x04, 0x89, 0x47, 0x08, 0x89, 0x47, 0x0c,
                0x89, 0x47, 0x10, 0x89, 0x47, 0x14, 0x89, 0x47, 0x18, 0x89, 0x47, 0x1c, 0xc3,
            ],
        ),
        (
            AVX2_ZERO_32_PC,
            "avx2_zero_32",
            &[0xc5, 0xf5, 0xef, 0xc9, 0xc5, 0xfe, 0x7f, 0x0f, 0xc5, 0xf8, 0x77, 0xc3],
        ),
        (
            SCALAR_MUT_32_PC,
            "scalar_mut_32",
            &[
                0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 0x04, 0x89, 0x47, 0x08, 0x89, 0x47, 0x0c,
                0x89, 0x47, 0x10, 0x89, 0x47, 0x14, 0x89, 0x47, 0x18, 0x89, 0x47, 0x1c,
                0xc6, 0x47, 0x1f, 0x01, 0xc3,
            ],
        ),
        (
            COPY_FWD_PC,
            "copy_fwd_scalar",
            &[
                0x31, 0xc9, 0x8a, 0x04, 0x0e, 0x88, 0x04, 0x0f, 0xff, 0xc1, 0x83, 0xf9, 0x08,
                0x75, 0xf3, 0x31, 0xc0, 0xc3,
            ],
        ),
        (COPY_QWORD_PC, "copy_qword", &[0x48, 0x8b, 0x06, 0x48, 0x89, 0x07, 0x31, 0xc0, 0xc3]),
        (SNAN_AB_PC, "snan_ab", &snan_ab),
        (SNAN_BA_PC, "snan_ba", &snan_ba),
        (
            SUM_1X_PC,
            "sum_1x",
            &[
                0x31, 0xc0, 0x48, 0x39, 0xf7, 0x74, 0x0a, 0x0f, 0xb6, 0x0f, 0x01, 0xc8, 0x48,
                0xff, 0xc7, 0xeb, 0xf1, 0xc3,
            ],
        ),
        (
            SUM_2X_PC,
            "sum_2x",
            &[
                0x31, 0xc0, 0x48, 0x39, 0xf7, 0x74, 0x1f, 0x48, 0x8d, 0x57, 0x01, 0x48, 0x39,
                0xf2, 0x74, 0x11, 0x0f, 0xb6, 0x0f, 0x01, 0xc8, 0x0f, 0xb6, 0x4f, 0x01, 0x01,
                0xc8, 0x48, 0x83, 0xc7, 0x02, 0xeb, 0xe1, 0x0f, 0xb6, 0x0f, 0x01, 0xc8, 0xc3,
            ],
        ),
        (LEAF_ADD_PC, "leaf_add", &[0x8d, 0x47, 0x07, 0xc3]),
        (CALLER_LEAF_PC, "caller_leaf", &caller_leaf),
        (CALLER_INLINE_PC, "caller_inline", &[0x8d, 0x47, 0x07, 0xc3]),
        (CLOBBER_BASE_PC, "clobber_base", &[0x89, 0xf8, 0xc3, 0x90, 0x90, 0x90, 0x90, 0x90]),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf.clone())?;
    let rdi = X86Reg::from_id(REG_RDI).ok_or_else(|| SdkError::target("missing rdi"))?;
    let rsp = X86Reg::from_id(arch_common::registers::x86::RSP)
        .ok_or_else(|| SdkError::target("missing rsp"))?;
    let rsi = X86Reg::from_id(REG_RSI).ok_or_else(|| SdkError::target("missing rsi"))?;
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
    // Construct the expected ComparisonContract independently from inputs (never cloning the verdict).
    let left_admitted = admit(
        ImageSource::Elf(&elf),
        PlacementRequest::bound(None, false, None),
        AdmissionPolicy::AllowRawCartridge,
    )?;
    let right_admitted = admit(
        ImageSource::Elf(&elf),
        PlacementRequest::bound(None, false, None),
        AdmissionPolicy::AllowRawCartridge,
    )?;
    let left_subj = AxiomSubject::elf_with_mxcsr(
        left_admitted,
        elf.clone(),
        Address { context: LONG, pc: SCALAR_ZERO_32_PC },
        true,
    )
    .map_err(SdkError::analysis)?;
    let right_subj = AxiomSubject::elf_with_mxcsr(
        right_admitted,
        elf.clone(),
        Address { context: LONG, pc: AVX2_ZERO_32_PC },
        true,
    )
    .map_err(SdkError::analysis)?;
    let independent_opts = PinnedComparisonOptions {
        observe_ram: true,
        observed_registers: BTreeSet::new(),
        init_regs: vec![(REG_RDI, 0x500000), (REG_MXCSR, 0x1f80)],
        ram_spans: vec![(0x500000, 32)],
        private_stack: None,
        assume_default_mxcsr: true,
        max_blocks: None,
        max_bytes: None,
    };
    let expected = expected_pinned_contract(&left_subj, &right_subj, None, None, &independent_opts)
        .map_err(SdkError::analysis)?;
    let mut wrong_mxcsr = expected.clone();
    wrong_mxcsr.assume_default_mxcsr = false;
    let simd_conditional_contract_matched = expected.assume_default_mxcsr
        && expected.ram_spans.contains(&(0x500000, 32))
        && !expected.premises().is_empty()
        && simd_out.verdict().require_under(&expected).is_ok()
        && simd_out.verdict().require_under(&wrong_mxcsr).is_err()
        && simd_out
            .verdict()
            .require_under(&ComparisonContract::closed(BTreeSet::new()))
            .is_err();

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
        CompareVerdict::Divergent(diff) => {
            let left = diff
                .binary_output_values()
                .and_then(|vals| vals.first())
                .map(Bits::low_u64)
                .ok_or_else(|| SdkError::analysis("two-sNaN divergence missing structured left output"))?;
            let right = diff
                .spec_output_values()
                .and_then(|vals| vals.first())
                .map(Bits::low_u64)
                .ok_or_else(|| SdkError::analysis("two-sNaN divergence missing structured right output"))?;
            (left, right)
        }
        CompareVerdict::Equivalent(_)
        | CompareVerdict::Conditional(_)
        | CompareVerdict::Inconclusive(_) => {
            return Err(SdkError::analysis("expected two-sNaN divergence"));
        }
    };

    // 3. Zero-gate GF(2) CRC32C table vs lifted crc32b + PCLMULQDQ parity.
    let (crc32c_gates, crc32c_affine_reads, crc32c_bad_diverged) = verify_crc32c_zero_gate()?;
    let pclmul_both_orders_zero_gate = verify_pclmulqdq_zero_gate()?;

    // 4. Phased [1, 2] and [2, 1] pointer-end loop induction.
    let loop_1_2 = program
        .function(SUM_1X_PC)?
        .compare(program.function(SUM_2X_PC)?)
        .canonical_inputs()
        .register(rax)
        .max_blocks(128)
        .run()?;
    let phased_strides = phased_strides_of(&loop_1_2, "sum_bytes 1x vs 2x")?;

    let loop_2_1 = program
        .function(SUM_2X_PC)?
        .compare(program.function(SUM_1X_PC)?)
        .canonical_inputs()
        .register(rax)
        .max_blocks(128)
        .run()?;
    let phased_strides_rev = phased_strides_of(&loop_2_1, "sum_bytes 2x vs 1x")?;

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
        pclmul_both_orders_zero_gate,
        phased_strides,
        phased_strides_rev,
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
    println!("  PCLMULQDQ zero-gate parity:      {}", s.pclmul_both_orders_zero_gate);
    println!(
        "  phased loop strides:             {:?} / {:?}",
        s.phased_strides, s.phased_strides_rev
    );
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
