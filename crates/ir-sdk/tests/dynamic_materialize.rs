//! Round 89 Arm 89B — Dynamic Code D1 (`Materialize & Analyze`) integration tests.
//!
//! All machine code fixtures are constructed from auditable inline byte arrays
//! (no host compiler dependency).

use ir_core::ast::{Op, Operand, RegId, Width};
use ir_sdk::{
    Program,
    error::Result,
    frozen::{
        FrozenCode, FrozenCompareVerdict, FrozenDecision, SnapshotLiftPolicy, SnapshotOriginView,
        materialize,
    },
    options::{ByteLen, GuestSpan, PseudoStyle, StackLayout},
    target::{Elf64, Gba, MipsReg, N64, Register, Target, X86Reg},
};
use ir_workbench::claim::{
    AddressGuardPolicy, CompareBlocker, ComparisonPremise, Outcome, QueryLimits,
    snapshot::{
        FrozenSubject, FrozenSubjectOptions, SnapshotCompareOptions, SnapshotCompareTarget,
        check_snapshot, compare_snapshot,
    },
};

const TEXT_BASE: u64 = 0x401000;
const RO_BASE: u64 = 0x402000;
const OUT_BASE_A: u64 = 0x500000;
const OUT_BASE_B: u64 = 0x600000;
const CIPHER_BASE: u64 = 0x550000;

fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

/// Build a minimal valid x86-64 SysV ELF64 containing named executable functions.
fn build_elf(functions: &[(u64, &str, &[u8])]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let ro_file = 0x2000usize;
    let ro_size = 0x100usize;
    let shoff = ro_file + ro_size + 0x100;
    let symtab_off = shoff + 6 * 64 + 0x40;
    let strtab_off = symtab_off + 0x400;
    let shstrtab_off = strtab_off + 0x400;
    let total_len = shstrtab_off + 0x100;
    let mut image = vec![0u8; total_len];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, shoff as u64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 2, 0, 64, 0, 6, 0, 5, 0]);

    // PT_LOAD .text (PF_R | PF_X)
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);

    // PT_LOAD .rodata (PF_R)
    let p2 = 64 + 56;
    u32_at(&mut image, p2, 1);
    u32_at(&mut image, p2 + 4, 4);
    u64_at(&mut image, p2 + 8, ro_file as u64);
    u64_at(&mut image, p2 + 16, RO_BASE);
    u64_at(&mut image, p2 + 24, RO_BASE);
    u64_at(&mut image, p2 + 32, ro_size as u64);
    u64_at(&mut image, p2 + 40, ro_size as u64);
    u64_at(&mut image, p2 + 48, 0x1000);

    let mut strtab = vec![0u8];
    let mut syms = Vec::new();
    for &(addr, name, bytes) in functions {
        let off = (addr - TEXT_BASE) as usize;
        image[text_file + off..text_file + off + bytes.len()].copy_from_slice(bytes);
        let name_off = strtab.len() as u32;
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
        syms.push((name_off, addr, bytes.len() as u64));
    }
    image[strtab_off..strtab_off + strtab.len()].copy_from_slice(&strtab);
    for (idx, &(name_off, addr, size)) in syms.iter().enumerate() {
        let base = symtab_off + (idx + 1) * 24;
        u32_at(&mut image, base, name_off);
        image[base + 4] = 0x12; // STB_GLOBAL | STT_FUNC
        image[base + 6..base + 8].copy_from_slice(&1u16.to_le_bytes());
        u64_at(&mut image, base + 8, addr);
        u64_at(&mut image, base + 16, size);
    }

    let shstr = b"\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0";
    image[shstrtab_off..shstrtab_off + shstr.len()].copy_from_slice(shstr);
    let mut sh = |idx: usize,
                  name: u32,
                  kind: u32,
                  flags: u64,
                  addr: u64,
                  off: usize,
                  size: usize,
                  link: u32,
                  info: u32,
                  entsize: u64| {
        let base = shoff + idx * 64;
        u32_at(&mut image, base, name);
        u32_at(&mut image, base + 4, kind);
        u64_at(&mut image, base + 8, flags);
        u64_at(&mut image, base + 16, addr);
        u64_at(&mut image, base + 24, off as u64);
        u64_at(&mut image, base + 32, size as u64);
        u32_at(&mut image, base + 40, link);
        u32_at(&mut image, base + 44, info);
        u64_at(&mut image, base + 48, 1);
        u64_at(&mut image, base + 56, entsize);
    };
    sh(1, 1, 1, 6, TEXT_BASE, text_file, text_size, 0, 0, 0);
    sh(2, 7, 1, 2, RO_BASE, ro_file, ro_size, 0, 0, 0);
    sh(3, 15, 2, 0, 0, symtab_off, (syms.len() + 1) * 24, 4, 1, 24);
    sh(4, 23, 3, 0, 0, strtab_off, strtab.len(), 0, 0, 0);
    sh(5, 31, 3, 0, 0, shstrtab_off, shstr.len(), 0, 0, 0);
    image
}

/// ARX/XOR stream-cipher unpacker + imm32 relocation fixup:
/// `unpack_and_fixup(rdi=dst, rsi=src, rdx=len, ecx=key_seed, r8d=fixup_imm)`
/// Key update per byte: `cl = cl.rotate_left(1).wrapping_add(0x1d)`.
/// Fixup writes `r8d` into `dst[9..13]`.
const UNPACK_AND_FIXUP: &[u8] = &[
    0x45, 0x31, 0xc9, // xor r9d, r9d
    0x49, 0x39, 0xd1, // loop: cmp r9, rdx
    0x73, 0x15, // jae done
    0x42, 0x0f, 0xb6, 0x04, 0x0e, // movzx eax, byte ptr [rsi + r9]
    0x31, 0xc8, // xor eax, ecx
    0x42, 0x88, 0x04, 0x0f, // mov byte ptr [rdi + r9], al
    0xd0, 0xc1, // rol cl, 1
    0x80, 0xc1, 0x1d, // add cl, 0x1d
    0x49, 0xff, 0xc1, // inc r9
    0xeb, 0xe6, // jmp loop
    0x44, 0x89, 0x47, 0x09, // done: mov dword ptr [rdi + 9], r8d
    0xc3, // ret
];

/// Plain copy emitter: `emit_copy(rdi=dst, rsi=src, rdx=len)`
const EMIT_COPY: &[u8] = &[
    0x45, 0x31, 0xc9, // xor r9d, r9d
    0x49, 0x39, 0xd1, // loop: cmp r9, rdx
    0x73, 0x0e, // jae done
    0x42, 0x0f, 0xb6, 0x04, 0x0e, // movzx eax, byte ptr [rsi + r9]
    0x42, 0x88, 0x04, 0x0f, // mov byte ptr [rdi + r9], al
    0x49, 0xff, 0xc1, // inc r9
    0xeb, 0xed, // jmp loop
    0xc3, // done: ret
];

/// Writes byte 0 and byte 2, leaving interior byte 1 uninitialized.
const HOLE_PRODUCER: &[u8] = &[
    0xc6, 0x07, 0x90, // mov byte ptr [rdi], 0x90
    0xc6, 0x47, 0x02, 0xc3, // mov byte ptr [rdi + 2], 0xc3
    0xc3, // ret
];

/// Non-returning infinite loop producer.
const SPIN_PRODUCER: &[u8] = &[0xeb, 0xfe];

/// Plaintext payload with zeroed relocation slot at offset 9..13:
/// `eax = ((edi * 3) ^ 0x5a) + imm32_fixup`
const PAYLOAD_TEMPLATE: &[u8] = &[
    0x89, 0xf8, // mov eax, edi
    0x8d, 0x04, 0x40, // lea eax, [rax + rax*2]
    0x83, 0xf0, 0x5a, // xor eax, 0x5a
    0x05, 0x00, 0x00, 0x00, 0x00, // add eax, imm32 (patched by fixup)
    0xc3, // ret
];

/// Reference machine function matching the fixed-up payload (`+ 7`).
const REF_COMPUTE: &[u8] = &[
    0x89, 0xf8, // mov eax, edi
    0x8d, 0x04, 0x40, // lea eax, [rax + rax*2]
    0x83, 0xf0, 0x5a, // xor eax, 0x5a
    0x05, 0x07, 0x00, 0x00, 0x00, // add eax, 7
    0xc3, // ret
];

fn encrypt_stream(plain: &[u8], seed: u8) -> Vec<u8> {
    let mut key = seed;
    plain
        .iter()
        .map(|&b| {
            let c = b ^ key;
            key = key.rotate_left(1).wrapping_add(0x1d);
            c
        })
        .collect()
}

#[test]
fn stream_cipher_unpacker_materializes_lifts_checks_and_compares() -> Result<()> {
    let elf = build_elf(&[
        (TEXT_BASE, "unpack_and_fixup", UNPACK_AND_FIXUP),
        (TEXT_BASE + 0x100, "ref_compute", REF_COMPUTE),
    ]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let unpacker = prog.function_by_name("unpack_and_fixup")?;
    let ref_fn = prog.function_by_name("ref_compute")?;

    let seed = 0xa7u8;
    let fixup_imm = 7u32;
    let cipher = encrypt_stream(PAYLOAD_TEMPLATE, seed);

    let frozen = materialize(&prog, unpacker)?
        .output_span(GuestSpan::new(
            OUT_BASE_A,
            ByteLen::new(PAYLOAD_TEMPLATE.len()),
        ))
        .memory(CIPHER_BASE, cipher)
        .reg_u64(X86Reg::RDI, OUT_BASE_A)?
        .reg_u64(X86Reg::RSI, CIPHER_BASE)?
        .reg_u64(X86Reg::RDX, PAYLOAD_TEMPLATE.len() as u64)?
        .reg_u64(X86Reg::RCX, u64::from(seed))?
        .reg_u64(X86Reg::R8, u64::from(fixup_imm))?
        .max_steps(10_000)?
        .run()?;

    // Verify SandboxEvaluated origin binds exact output_key, producer digest, and entry.
    match frozen.origin().view() {
        SnapshotOriginView::SandboxEvaluated {
            output_key,
            producer_digest,
            producer_entry,
            stop_reason,
        } => {
            assert_eq!(output_key, frozen.key());
            assert_eq!(producer_digest, prog.digest());
            assert_eq!(producer_entry.1, TEXT_BASE);
            assert_eq!(stop_reason, "returned");
        }
        SnapshotOriginView::DetachedBytes { .. } => {
            panic!("materialized snapshot must carry SandboxEvaluated origin");
        }
    }
    assert_eq!(frozen.bytes(), REF_COMPUTE);
    assert_eq!(frozen.placement().base(), OUT_BASE_A);
    assert_eq!(frozen.placement().len(), REF_COMPUTE.len());

    // Disassemble, lift to IR, render pseudo-C.
    let f = frozen.entry_function()?;
    let disasm = f.disasm()?;
    assert_eq!(disasm.instructions.len(), 5);
    assert_eq!(disasm.sync, "frozen_snapshot");

    let lifted = f.lift()?;
    assert!(lifted.ir_listing().inst_count > 0);
    let pseudo = lifted.pseudo_listing(PseudoStyle::BestEffort)?;
    assert!(!pseudo.text.trim().is_empty());

    // Compare against reference function in the static ELF: always Conditional.
    let verdict = f
        .compare_against_program(ref_fn)
        .private_stack(X86Reg::RSP, StackLayout::new(256, 16, 8))
        .register(X86Reg::RAX)
        .run()?;
    match verdict {
        FrozenCompareVerdict::Conditional(eq) => {
            assert_eq!(eq.left_premise().digest(), frozen.key());
            assert_eq!(eq.left_premise().base(), OUT_BASE_A);
            assert_eq!(eq.left_premise().len(), REF_COMPUTE.len());
            assert!(eq.right_premise().is_none());
            assert!(eq.left_origin().is_sandbox_evaluated());
        }
        other @ (FrozenCompareVerdict::Divergent(_) | FrozenCompareVerdict::Inconclusive(_)) => {
            panic!("expected Conditional equivalence, got {other:?}")
        }
    }

    // Check reachability on entry (`Witnessed`) and a universal assertion (`Conditional`, never `ProvedOnMachine`).
    let reach_chk = f.check().ordinary_ram().reach("bb0").run_one()?;
    match reach_chk.decision() {
        FrozenDecision::Witnessed(witness) => {
            assert_eq!(witness.premise().digest(), frozen.key());
            assert_eq!(witness.premise().base(), OUT_BASE_A);
            assert!(witness.origin().is_sandbox_evaluated());
            assert!(!witness.witnesses().is_empty());
        }
        other @ (FrozenDecision::Conditional(_) | FrozenDecision::Unknown(_)) => panic!(
            "expected FrozenDecision::Witnessed, got {} ({})",
            other.status(),
            reach_chk.detail()
        ),
    }
    let chk = f
        .check()
        .ordinary_ram()
        .assert("return", "reg0 < 0x100000000")
        .run_one()?;
    match chk.decision() {
        FrozenDecision::Conditional(claim) => {
            let expected_term_key = FrozenCode::<Elf64>::from_bytes_with_policy(
                OUT_BASE_A,
                frozen.bytes().to_vec(),
                frozen
                    .snapshot()
                    .policy()
                    .with_commits(ir_core::observation::CommitPoint::Terminator),
            )?
            .key();
            assert_eq!(claim.premise().digest(), expected_term_key);
            assert_ne!(claim.premise().digest(), frozen.key());
            assert_eq!(claim.premise().base(), OUT_BASE_A);
            assert_eq!(claim.premise().len(), REF_COMPUTE.len());
            assert!(claim.origin().is_sandbox_evaluated());
        }
        other @ (FrozenDecision::Witnessed(_) | FrozenDecision::Unknown(_)) => panic!(
            "expected FrozenDecision::Conditional, got {} ({})",
            other.status(),
            chk.detail()
        ),
    }
    assert_eq!(
        chk.conclusion().scope,
        ir_workbench::claim::ConclusionScope::FrozenSnapshot
    );
    Ok(())
}

#[test]
fn two_base_emitter_preserves_concrete_va_and_keys() -> Result<()> {
    // lea rax, [rip + 0]; ret
    let pc_rel_fn: &[u8] = &[0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, 0xc3];
    let elf = build_elf(&[(TEXT_BASE, "emit_copy", EMIT_COPY)]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let emitter = prog.function_by_name("emit_copy")?;

    let snap_a = materialize(&prog, emitter)?
        .output_span(GuestSpan::new(OUT_BASE_A, ByteLen::new(pc_rel_fn.len())))
        .memory(CIPHER_BASE, pc_rel_fn)
        .reg_u64(X86Reg::RDI, OUT_BASE_A)?
        .reg_u64(X86Reg::RSI, CIPHER_BASE)?
        .reg_u64(X86Reg::RDX, pc_rel_fn.len() as u64)?
        .run()?;
    let snap_b = materialize(&prog, emitter)?
        .output_span(GuestSpan::new(OUT_BASE_B, ByteLen::new(pc_rel_fn.len())))
        .memory(CIPHER_BASE, pc_rel_fn)
        .reg_u64(X86Reg::RDI, OUT_BASE_B)?
        .reg_u64(X86Reg::RSI, CIPHER_BASE)?
        .reg_u64(X86Reg::RDX, pc_rel_fn.len() as u64)?
        .run()?;

    assert_eq!(snap_a.bytes(), snap_b.bytes());
    assert_ne!(snap_a.key(), snap_b.key());

    let fa = snap_a.entry_function()?;
    let fb = snap_b.entry_function()?;
    let ir_a = fa.lift()?.ir_listing().text;
    let ir_b = fb.lift()?.ir_listing().text;
    assert!(
        ir_a.contains("0x0000000000500007"),
        "expected concrete RIP-relative address at base A: {ir_a}"
    );
    assert!(
        ir_b.contains("0x0000000000600007"),
        "expected concrete RIP-relative address at base B: {ir_b}"
    );

    let cmp = fa.compare(fb).register(X86Reg::RAX).run()?;
    match cmp {
        FrozenCompareVerdict::Divergent(div) => {
            assert_eq!(div.left_premise().digest(), snap_a.key());
            assert_eq!(
                div.right_premise().expect("right premise").digest(),
                snap_b.key()
            );
            assert!(div.left_origin().is_sandbox_evaluated());
            assert!(
                div.right_origin()
                    .expect("right origin")
                    .is_sandbox_evaluated()
            );
            assert_eq!(div.left_entry().pc, OUT_BASE_A);
            assert_eq!(div.right_entry().expect("right entry").pc, OUT_BASE_B);
            assert!(!div.difference().first().is_empty());
        }
        other @ (FrozenCompareVerdict::Conditional(_) | FrozenCompareVerdict::Inconclusive(_)) => {
            panic!("identical RIP-relative bytes at distinct VAs must diverge: {other:?}")
        }
    }
    let chk_a = fa
        .check()
        .ordinary_ram()
        .assert("return", "reg0 == 0x500007")
        .run_one()?;
    let chk_b = fb
        .check()
        .ordinary_ram()
        .assert("return", "reg0 == 0x600007")
        .run_one()?;
    assert!(
        matches!(chk_a.decision(), FrozenDecision::Conditional(_)),
        "expected Conditional proof at base A: {}",
        chk_a.detail()
    );
    assert!(
        matches!(chk_b.decision(), FrozenDecision::Conditional(_)),
        "expected Conditional proof at base B: {}",
        chk_b.detail()
    );
    Ok(())
}

#[test]
fn same_va_overlay_swap_a_b_a_shares_content_key_without_session_epoch() -> Result<()> {
    let fn_a: &[u8] = &[0x8d, 0x47, 0x01, 0xc3]; // lea eax, [rdi + 1]; ret
    let fn_b: &[u8] = &[0x8d, 0x47, 0x02, 0xc3]; // lea eax, [rdi + 2]; ret
    let elf = build_elf(&[(TEXT_BASE, "emit_copy", EMIT_COPY)]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let emitter = prog.function_by_name("emit_copy")?;

    let emit = |bytes: &[u8]| -> Result<FrozenCode<Elf64>> {
        materialize(&prog, emitter)?
            .output_span(GuestSpan::new(OUT_BASE_A, ByteLen::new(bytes.len())))
            .memory(CIPHER_BASE, bytes)
            .reg_u64(X86Reg::RDI, OUT_BASE_A)?
            .reg_u64(X86Reg::RSI, CIPHER_BASE)?
            .reg_u64(X86Reg::RDX, bytes.len() as u64)?
            .run()
    };

    let a1 = emit(fn_a)?;
    let b = emit(fn_b)?;
    let a2 = emit(fn_a)?;

    assert_eq!(a1.key(), a2.key());
    assert_ne!(a1.key(), b.key());
    let cmp_ab = a1
        .entry_function()?
        .compare(b.entry_function()?)
        .register(X86Reg::RAX)
        .run()?;
    match cmp_ab {
        FrozenCompareVerdict::Divergent(div) => {
            assert_eq!(div.left_premise().digest(), a1.key());
            assert_eq!(div.right_premise().expect("right premise").digest(), b.key());
            assert_eq!(div.left_entry().pc, OUT_BASE_A);
            assert_eq!(div.right_entry().expect("right entry").pc, OUT_BASE_A);
        }
        other @ (FrozenCompareVerdict::Conditional(_) | FrozenCompareVerdict::Inconclusive(_)) => {
            panic!("A vs B must diverge: {other:?}")
        }
    }
    assert!(matches!(
        a1.entry_function()?
            .compare(a2.entry_function()?)
            .register(X86Reg::RAX)
            .run()?,
        FrozenCompareVerdict::Conditional(_)
    ));
    Ok(())
}

#[test]
fn gba_thumb_and_arm_ram_contexts_are_preserved() -> Result<()> {
    // Thumb: add r0, #5; bx lr
    let thumb_bytes = [0x05u8, 0x30, 0x70, 0x47];
    // ARM: add r0, r0, #5; bx lr
    let arm_bytes = [0x05u8, 0x00, 0x80, 0xe2, 0x1e, 0xff, 0x2f, 0xe1];
    let gba_base = 0x0300_0000u64;

    let thumb = FrozenCode::<Gba>::from_thumb_bytes(gba_base, thumb_bytes)?;
    let arm = FrozenCode::<Gba>::from_arm_bytes(gba_base, arm_bytes)?;
    assert!(thumb.origin().is_detached());
    assert!(arm.origin().is_detached());
    assert_ne!(thumb.key(), arm.key());
    // Same raw bytes interpreted as ARM vs Thumb must produce distinct keys.
    let as_arm = FrozenCode::<Gba>::from_arm_bytes(gba_base, thumb_bytes)?;
    assert_ne!(thumb.key(), as_arm.key());
    assert!(thumb.arm_function(gba_base).is_err());
    assert!(arm.thumb_function(gba_base).is_err());

    let thumb_lift = thumb.thumb_function(gba_base)?.lift()?;
    assert!(thumb_lift.ir_listing().inst_count > 0);
    assert_eq!(
        thumb.thumb_function(gba_base)?.disasm()?.instructions.len(),
        2
    );

    let arm_lift = arm.arm_function(gba_base)?.lift()?;
    assert!(arm_lift.ir_listing().inst_count > 0);
    assert_eq!(arm.arm_function(gba_base)?.disasm()?.instructions.len(), 2);

    // 1-byte Thumb window and dangling BL prefixes (2-byte and 3-byte) must fail closed without panicking.
    let bad_thumb1 = FrozenCode::<Gba>::from_thumb_bytes(gba_base, [0x00u8])?;
    assert!(bad_thumb1.thumb_function(gba_base)?.lift().is_err());
    assert!(bad_thumb1.thumb_function(gba_base)?.disasm().is_err());
    let bad_bl = FrozenCode::<Gba>::from_thumb_bytes(gba_base, [0x00u8, 0xf0])?;
    assert!(bad_bl.thumb_function(gba_base)?.lift().is_err());
    assert!(bad_bl.thumb_function(gba_base)?.disasm().is_err());
    let bad_bl3 = FrozenCode::<Gba>::from_thumb_bytes(gba_base, [0x00u8, 0xf0, 0xaa])?;
    assert!(bad_bl3.thumb_function(gba_base)?.lift().is_err());
    assert!(bad_bl3.thumb_function(gba_base)?.disasm().is_err());
    Ok(())
}

#[test]
fn mips_rdram_preserves_fr_mode_and_delay_slots() -> Result<()> {
    let base = 0xffff_ffff_8010_0000u64;
    // addiu $v0, $a0, 9; jr $ra; addiu $v0, $v0, 1   (returns $a0 + 10)
    let delayed: Vec<u8> = [0x2482_0009u32, 0x03e0_0008, 0x2442_0001]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    // addiu $v0, $a0, 10; jr $ra; nop                 (returns $a0 + 10)
    let equivalent: Vec<u8> = [0x2482_000au32, 0x03e0_0008, 0x0000_0000]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();

    let fr0 = FrozenCode::<N64>::from_fr0_bytes(base, delayed.clone())?;
    let fr1 = FrozenCode::<N64>::from_fr1_bytes(base, delayed)?;
    let equiv = FrozenCode::<N64>::from_fr0_bytes(base, equivalent)?;
    assert_ne!(fr0.key(), fr1.key());
    assert!(fr0.fr1_function(base).is_err());
    assert!(fr1.fr0_function(base).is_err());

    let disasm = fr0.fr0_function(base)?.disasm()?;
    assert!(disasm.instructions.iter().any(|inst| inst.delay_slot));

    let cmp = fr0
        .fr0_function(base)?
        .compare(equiv.fr0_function(base)?)
        .register(MipsReg::V0)
        .run()?;
    assert!(
        matches!(cmp, FrozenCompareVerdict::Conditional(_)),
        "MIPS delay-slot function should match equivalent nop-slot form: {cmp:?}"
    );

    // Truncated MIPS jr $ra missing delay slot must fail closed on both lift and disasm.
    let truncated = FrozenCode::<N64>::from_fr0_bytes(base, 0x03e0_0008u32.to_be_bytes())?;
    assert!(truncated.fr0_function(base)?.lift().is_err());
    assert!(truncated.fr0_function(base)?.disasm().is_err());

    // Discriminating FR0 vs FR1 test: `mfc1 $v0, $f1; jr $ra; nop`.
    // FR0 reads the high word (extract lo=32) of cell $f0 (RegId 35);
    // FR1 reads the low word (extract lo=0) of cell $f1 (RegId 36).
    let mfc1_f1: Vec<u8> = [0x4402_0800u32, 0x03e0_0008, 0x0000_0000]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    let f1_fr0 = FrozenCode::<N64>::from_fr0_bytes(base, mfc1_f1.clone())?;
    let f1_fr1 = FrozenCode::<N64>::from_fr1_bytes(base, mfc1_f1)?;
    let ir_fr0 = f1_fr0.fr0_function(base)?.lift()?;
    let ir_fr1 = f1_fr1.fr1_function(base)?.lift()?;
    let insts_fr0: Vec<_> = ir_fr0
        .function()
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .collect();
    let insts_fr1: Vec<_> = ir_fr1
        .function()
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .collect();
    let reads_cell_with_extract = |insts: &[&ir_core::ast::Inst], cell: RegId, lo: u16| {
        let Some(read_id) = insts.iter().find_map(|inst| {
            matches!(inst.op, Op::ReadReg(reg, Width::B64) if reg == cell)
                .then(|| inst.results.first().map(|r| r.id))
                .flatten()
        }) else {
            return false;
        };
        insts.iter().any(|inst| {
            matches!(
                inst.op,
                Op::Extract {
                    lo: ext_lo,
                    width: Width::B32
                } if ext_lo == lo
            ) && inst.args.contains(&Operand::Value(read_id))
        })
    };
    assert!(
        reads_cell_with_extract(&insts_fr0, RegId(35), 32),
        "FR0 mfc1 $v0, $f1 must read cell 35 upper word: {}",
        ir_fr0.function()
    );
    assert!(
        !reads_cell_with_extract(&insts_fr0, RegId(36), 0),
        "FR0 mfc1 $v0, $f1 must not read cell 36 lower word: {}",
        ir_fr0.function()
    );
    assert!(
        reads_cell_with_extract(&insts_fr1, RegId(36), 0),
        "FR1 mfc1 $v0, $f1 must read cell 36 lower word: {}",
        ir_fr1.function()
    );
    assert!(
        !reads_cell_with_extract(&insts_fr1, RegId(35), 32),
        "FR1 mfc1 $v0, $f1 must not read cell 35 upper word: {}",
        ir_fr1.function()
    );
    Ok(())
}

#[test]
fn negative_controls_reject_incomplete_nonreturning_oob_and_code_folding() -> Result<()> {
    let elf = build_elf(&[
        (TEXT_BASE, "unpack_and_fixup", UNPACK_AND_FIXUP),
        (TEXT_BASE + 0x100, "hole_producer", HOLE_PRODUCER),
        (TEXT_BASE + 0x200, "spin_producer", SPIN_PRODUCER),
    ]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;

    // 1. Short output (13 bytes written into 14-byte uninitialized span).
    let short_err = materialize(&prog, prog.function_by_name("unpack_and_fixup")?)?
        .output_span(GuestSpan::new(
            OUT_BASE_A,
            ByteLen::new(PAYLOAD_TEMPLATE.len()),
        ))
        .memory(CIPHER_BASE, encrypt_stream(PAYLOAD_TEMPLATE, 0x55))
        .reg_u64(X86Reg::RDI, OUT_BASE_A)?
        .reg_u64(X86Reg::RSI, CIPHER_BASE)?
        .reg_u64(X86Reg::RDX, (PAYLOAD_TEMPLATE.len() - 1) as u64)?
        .reg_u64(X86Reg::RCX, 0x55)?
        .reg_u64(X86Reg::R8, 7)?
        .run()
        .expect_err("short output must fail");
    assert!(
        short_err.to_string().contains("uninitialized"),
        "{short_err}"
    );

    // 2. Interior 1-byte hole.
    let hole_err = materialize(&prog, prog.function_by_name("hole_producer")?)?
        .output_span(GuestSpan::new(OUT_BASE_A, ByteLen::new(3)))
        .reg_u64(X86Reg::RDI, OUT_BASE_A)?
        .run()
        .expect_err("interior hole must fail");
    assert!(
        hole_err
            .to_string()
            .contains(&format!("{:#x}", OUT_BASE_A + 1)),
        "expected interior hole address in error: {hole_err}"
    );

    // 3. Non-returning producer.
    let spin_err = materialize(&prog, prog.function_by_name("spin_producer")?)?
        .output_span(GuestSpan::new(OUT_BASE_A, ByteLen::new(4)))
        .max_steps(100)?
        .run()
        .expect_err("non-returning producer must fail");
    assert!(spin_err.to_string().contains("StepLimit"), "{spin_err}");

    // 4. Out-of-bounds fetch / truncated instruction in frozen span.
    let oob = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, [0x90u8])?;
    assert!(oob.entry_function()?.lift().is_err());
    let truncated = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, [0xb8u8, 0x01, 0x02])?;
    assert!(truncated.entry_function()?.lift().is_err());
    assert!(truncated.entry_function()?.disasm().is_err());

    // 5. Data load targeting frozen code buffer must NOT fold as immutable constant.
    // mov eax, dword ptr [rip + 1]; ret; dd 0x11223344
    let self_load_bytes = [
        0x8b, 0x05, 0x01, 0x00, 0x00, 0x00, 0xc3, 0x44, 0x33, 0x22, 0x11,
    ];
    let self_load = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, self_load_bytes)?;
    let self_load_fn = self_load.entry_function()?;
    let lifted = self_load_fn.lift()?;
    let self_insts: Vec<_> = lifted
        .function()
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .collect();
    let target_addr = OUT_BASE_A + 7;
    let has_dword_self_load = self_insts.iter().any(|inst| {
        matches!(
            inst.op,
            Op::ReadMem(access) if access.width == Width::B32
        ) && inst.args.iter().any(|arg| match arg {
            Operand::Imm(bits) => bits.low_u64() == target_addr,
            Operand::Value(id) => self_insts.iter().any(|def| {
                matches!(&def.op, Op::Const(bits) if bits.low_u64() == target_addr)
                    && def.results.iter().any(|r| r.id == *id)
            }),
        })
    });
    assert!(
        has_dword_self_load,
        "dword load targeting {target_addr:#x} was folded away: {}",
        lifted.function()
    );
    assert!(
        !self_insts.iter().any(|inst| {
            matches!(&inst.op, Op::Const(bits) if bits.low_u64() == 0x1122_3344)
                || inst.args.iter().any(|arg| {
                    matches!(arg, Operand::Imm(bits) if bits.low_u64() == 0x1122_3344)
                })
        }),
        "frozen code bytes 0x11223344 were folded as a constant"
    );

    // Check must NOT prove rax == 0x11223344 (should witness a counterexample instead).
    let chk = self_load_fn
        .check()
        .ordinary_ram()
        .assert("return", "reg0 == 0x11223344")
        .run_one()?;
    assert!(
        matches!(chk.decision(), FrozenDecision::Witnessed(_)),
        "frozen code bytes must not be assumed constant for data reads, got {}",
        chk.decision().status()
    );
    assert_eq!(chk.outcome(), Outcome::Refuted);

    // Compare against `mov eax, 0x11223344; ret` must diverge!
    let const_fn =
        FrozenCode::<Elf64>::from_bytes(OUT_BASE_B, [0xb8, 0x44, 0x33, 0x22, 0x11, 0xc3])?;
    let cmp = self_load_fn
        .compare(const_fn.entry_function()?)
        .register(X86Reg::RAX)
        .run()?;
    assert!(
        matches!(cmp, FrozenCompareVerdict::Divergent(_)),
        "data load targeting frozen code must not compare equal to frozen constant: {cmp:?}"
    );

    // 6. Detached bytes always record DetachedBytes, never SandboxEvaluated.
    assert!(self_load.origin().is_detached());
    assert!(!self_load.origin().is_sandbox_evaluated());
    assert!(matches!(
        self_load.origin().view(),
        SnapshotOriginView::DetachedBytes { .. }
    ));

    // 7. Reject empty / overflowing detached spans and wrong-policy key separation.
    assert!(FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, []).is_err());
    assert!(FrozenCode::<Elf64>::from_bytes(u64::MAX - 2, [0xc3, 0xc3, 0xc3, 0xc3]).is_err());
    let policy_lossless = SnapshotLiftPolicy::default_for(Elf64::MACHINE);
    let policy_mxcsr = policy_lossless.with_default_mxcsr(true);
    let a = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_A, [0xc3], policy_lossless)?;
    let b = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_A, [0xc3], policy_mxcsr)?;
    assert_ne!(a.key(), b.key());
    Ok(())
}

#[test]
fn output_buffer_and_prevalidation_guards_work() -> Result<()> {
    let elf = build_elf(&[(TEXT_BASE, "emit_copy", EMIT_COPY)]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let emitter = prog.function_by_name("emit_copy")?;
    let fn_a: &[u8] = &[0x8d, 0x47, 0x01, 0xc3]; // lea eax, [rdi + 1]; ret

    // Sandbox-managed uninitialized scratch buffer materialization.
    let frozen = materialize(&prog, emitter)?
        .output_buffer(X86Reg::RDI, ByteLen::new(fn_a.len()))?
        .memory(CIPHER_BASE, fn_a)
        .reg_u64(X86Reg::RSI, CIPHER_BASE)?
        .reg_u64(X86Reg::RDX, fn_a.len() as u64)?
        .run()?;
    assert!(frozen.origin().is_sandbox_evaluated());
    assert_eq!(frozen.bytes(), fn_a);
    assert_eq!(frozen.placement().base(), frozen.entry_function()?.pc());

    // Pre-validation rejects non-canonical x86 output_span before running producer.
    let bad_va = materialize(&prog, emitter)?
        .output_span(GuestSpan::new(0x0001_0000_0000_0000, ByteLen::new(4)))
        .run()
        .expect_err("non-canonical output_span must be rejected");
    assert!(bad_va.to_string().contains("canonical"), "{bad_va}");

    // Pre-validation rejects oversized output_span before allocating probe buffer.
    let huge_span = materialize(&prog, emitter)?
        .output_span(GuestSpan::new(OUT_BASE_A, ByteLen::new(1 << 40)))
        .run()
        .expect_err("oversized output_span must be rejected without allocating");
    assert!(huge_span.to_string().contains("16777216"), "{huge_span}");

    // Pre-validation rejects output_span overlapping executable ELF .text.
    let overlap = materialize(&prog, emitter)?
        .output_span(GuestSpan::new(TEXT_BASE, ByteLen::new(4)))
        .run()
        .expect_err("code-overlapping output_span must be rejected");
    assert!(overlap.to_string().contains("overlaps"), "{overlap}");

    // Enforces MAX_BUFFERS (8) across input_buffers + output_buffer.
    let mut builder = materialize(&prog, emitter)?;
    for reg in [
        X86Reg::RDI,
        X86Reg::RSI,
        X86Reg::RDX,
        X86Reg::RCX,
        X86Reg::R8,
        X86Reg::R9,
        X86Reg::R10,
        X86Reg::R11,
    ] {
        builder = builder.buffer_bytes(reg, [0u8; 4])?;
    }
    let too_many = builder
        .output_buffer(X86Reg::R12, ByteLen::new(4))?
        .run()
        .expect_err("exceeding MAX_BUFFERS across input + output buffers must fail");
    assert!(too_many.to_string().contains("scratch buffers"), "{too_many}");
    Ok(())
}

#[test]
fn sandbox_origin_cannot_be_cloned_across_snapshots() -> Result<()> {
    let elf = build_elf(&[(TEXT_BASE, "emit_copy", EMIT_COPY)]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let emitter = prog.function_by_name("emit_copy")?;
    let fn_a: &[u8] = &[0x8d, 0x47, 0x01, 0xc3];
    let fn_b: &[u8] = &[0x8d, 0x47, 0x02, 0xc3];

    let legit = materialize(&prog, emitter)?
        .output_span(GuestSpan::new(OUT_BASE_A, ByteLen::new(fn_a.len())))
        .memory(CIPHER_BASE, fn_a)
        .reg_u64(X86Reg::RDI, OUT_BASE_A)?
        .reg_u64(X86Reg::RSI, CIPHER_BASE)?
        .reg_u64(X86Reg::RDX, fn_a.len() as u64)?
        .run()?;
    let stolen_origin = legit.origin().clone();

    let other_bytes = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, fn_b)?;
    let other_va = FrozenCode::<Elf64>::from_bytes(OUT_BASE_B, fn_a)?;

    let err_bytes = FrozenSubject::from_snapshot(
        other_bytes.snapshot(),
        other_bytes.entry_function()?.address(),
        stolen_origin.clone(),
        FrozenSubjectOptions::default(),
    )
    .err()
    .expect("cloned SandboxEvaluated origin with different bytes must fail");
    assert!(err_bytes.contains("output key mismatch"), "{err_bytes}");

    let err_va = FrozenSubject::from_snapshot(
        other_va.snapshot(),
        other_va.entry_function()?.address(),
        stolen_origin,
        FrozenSubjectOptions::default(),
    )
    .err()
    .expect("cloned SandboxEvaluated origin with different VA must fail");
    assert!(err_va.contains("output key mismatch"), "{err_va}");
    Ok(())
}

#[test]
fn n64_aligned_loads_is_enforced_in_check_snapshot() -> Result<()> {
    let base = 0xffff_ffff_8010_0000u64;
    // lw $v0, 0($a0); jr $ra; nop  (dynamic load alignment is unknown)
    let lw_bytes: Vec<u8> = [0x8c82_0000u32, 0x03e0_0008, 0x0000_0000]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    let policy = SnapshotLiftPolicy::default_for(N64::MACHINE)
        .with_aligned_loads(true)
        .with_commits(ir_core::observation::CommitPoint::Terminator);
    let frozen = FrozenCode::<N64>::from_fr0_bytes_with_policy(base, lw_bytes, policy)?;
    let subj = FrozenSubject::from_snapshot(
        frozen.snapshot(),
        frozen.fr0_function(base)?.address(),
        frozen.origin().clone(),
        FrozenSubjectOptions {
            ordinary_ram: true,
            private_stack: false,
            aligned_loads: true,
            default_mxcsr: false,
        },
    )
    .expect("valid N64 aligned_loads subject");
    let query = ir_workbench::claim::CheckKind::Bounds
        .parse(Some("return"), "reg2")
        .expect("valid bounds query");
    let err = check_snapshot(&subj, &query, QueryLimits::default())
        .err()
        .expect("unproved word load alignment must fail closed");
    assert!(err.contains("load alignment"), "{err}");
    Ok(())
}

#[test]
fn compare_snapshot_rejects_policy_mismatch_and_records_matched_policies() -> Result<()> {
    let fn_x86: &[u8] = &[0x8d, 0x47, 0x01, 0xc3]; // lea eax, [rdi + 1]; ret
    let elf = build_elf(&[(TEXT_BASE, "ref_a", fn_x86)]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let ref_fn = prog.function_by_name("ref_a")?;

    let base_policy = SnapshotLiftPolicy::default_for(Elf64::MACHINE);
    let mxcsr_policy = base_policy.with_default_mxcsr(true);
    let canon_policy = base_policy.with_exceptions(false);

    let s_base = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_A, fn_x86, base_policy)?;
    let s_mxcsr = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_B, fn_x86, mxcsr_policy)?;
    let s_mxcsr2 = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_A, fn_x86, mxcsr_policy)?;
    let s_canon = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_B, fn_x86, canon_policy)?;
    let s_canon2 = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_A, fn_x86, canon_policy)?;

    // Mismatched default_mxcsr (Frozen vs Frozen) must fail.
    let err_mxcsr = s_base
        .entry_function()?
        .compare(s_mxcsr.entry_function()?)
        .register(X86Reg::RAX)
        .run()
        .expect_err("mismatched default_mxcsr must fail");
    assert!(err_mxcsr.to_string().contains("default_mxcsr"), "{err_mxcsr}");

    // Mismatched include_exceptions (Frozen vs Frozen) must fail.
    let err_exc = s_base
        .entry_function()?
        .compare(s_canon.entry_function()?)
        .register(X86Reg::RAX)
        .run()
        .expect_err("mismatched include_exceptions must fail");
    assert!(err_exc.to_string().contains("include_exceptions"), "{err_exc}");

    // Mismatched policy (Frozen vs Machine) must fail in direct compare_snapshot.
    let l_subj = FrozenSubject::from_snapshot(
        s_base.snapshot(),
        s_base.entry_function()?.address(),
        s_base.origin().clone(),
        FrozenSubjectOptions::default(),
    )
    .expect("valid subject");
    let mem = ir_workbench::claim::MachineMemory::new(prog.image(), None).expect("mem");
    let mut req = ir_workbench::claim::MachinePreparation::new(&mem, ref_fn.address());
    req.mxcsr = true;
    req.include_exceptions = true;
    let m_subj = ir_workbench::claim::prepare_machine(prog.image(), req).expect("machine");
    let err_mach = compare_snapshot(
        &l_subj,
        SnapshotCompareTarget::Machine(&m_subj),
        SnapshotCompareOptions::default(),
    )
    .expect_err("mismatched default_mxcsr against MachineSubject must fail");
    assert!(err_mach.contains("default_mxcsr"), "{err_mach}");

    // Matched default_mxcsr = true recorded accurately in FrozenConditionalEquivalence.
    let cmp_mx = s_mxcsr
        .entry_function()?
        .compare(s_mxcsr2.entry_function()?)
        .register(X86Reg::RAX)
        .run()?;
    match cmp_mx {
        FrozenCompareVerdict::Conditional(eq) => {
            assert!(eq.contract().assume_default_mxcsr);
            assert!(eq.premises().contains(&ComparisonPremise::DefaultMxcsr));
            assert_eq!(eq.left_address_guard_policy(), AddressGuardPolicy::Retained);
            assert_eq!(eq.right_address_guard_policy(), AddressGuardPolicy::Retained);
        }
        other @ (FrozenCompareVerdict::Divergent(_) | FrozenCompareVerdict::Inconclusive(_)) => {
            panic!("expected Conditional with DefaultMxcsr, got {other:?}");
        }
    }

    // Matched include_exceptions = false recorded accurately in FrozenConditionalEquivalence.
    let cmp_canon = s_canon
        .entry_function()?
        .compare(s_canon2.entry_function()?)
        .register(X86Reg::RAX)
        .run()?;
    match cmp_canon {
        FrozenCompareVerdict::Conditional(eq) => {
            assert!(eq.contract().canonical_48);
            assert!(eq.premises().contains(&ComparisonPremise::Canonical48));
            assert_eq!(
                eq.left_address_guard_policy(),
                AddressGuardPolicy::AssumeCanonicalMemoryAndControlTargets
            );
            assert_eq!(
                eq.right_address_guard_policy(),
                AddressGuardPolicy::AssumeCanonicalMemoryAndControlTargets
            );
        }
        other @ (FrozenCompareVerdict::Divergent(_) | FrozenCompareVerdict::Inconclusive(_)) => {
            panic!("expected Conditional with Canonical48, got {other:?}");
        }
    }

    // Mismatched aligned_loads on N64 must fail; matched aligned_loads = true must be recorded.
    let n64_base = 0xffff_ffff_8010_0000u64;
    let mips_fn: Vec<u8> = [0x2482_0001u32, 0x03e0_0008, 0x0000_0000]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    let mips_unaligned = SnapshotLiftPolicy::default_for(N64::MACHINE);
    let mips_aligned = mips_unaligned.with_aligned_loads(true);
    let m_u = FrozenCode::<N64>::from_fr0_bytes_with_policy(n64_base, mips_fn.clone(), mips_unaligned)?;
    let m_a1 = FrozenCode::<N64>::from_fr0_bytes_with_policy(n64_base, mips_fn.clone(), mips_aligned)?;
    let m_a2 = FrozenCode::<N64>::from_fr0_bytes_with_policy(n64_base + 0x100, mips_fn, mips_aligned)?;
    let err_align = m_u
        .fr0_function(n64_base)?
        .compare(m_a1.fr0_function(n64_base)?)
        .register(MipsReg::V0)
        .run()
        .expect_err("mismatched aligned_loads must fail");
    assert!(err_align.to_string().contains("aligned_loads"), "{err_align}");

    let cmp_align = m_a1
        .fr0_function(n64_base)?
        .compare(m_a2.fr0_function(n64_base + 0x100)?)
        .register(MipsReg::V0)
        .run()?;
    match cmp_align {
        FrozenCompareVerdict::Conditional(eq) => {
            assert!(eq.contract().aligned_loads);
            assert!(eq.premises().contains(&ComparisonPremise::AlignedLoads));
            assert_eq!(
                eq.left_address_guard_policy(),
                AddressGuardPolicy::NotApplicable
            );
        }
        other @ (FrozenCompareVerdict::Divergent(_) | FrozenCompareVerdict::Inconclusive(_)) => {
            panic!("expected Conditional with AlignedLoads, got {other:?}");
        }
    }
    Ok(())
}

#[test]
fn compare_snapshot_refuses_open_control_on_either_operand() -> Result<()> {
    // Both snapshots start with `jmp rdi` (unresolved indirect jump) followed by
    // differing unreachable code bytes; comparator must never certify equivalence.
    let open_a = [0xffu8, 0xe7, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let open_b = [0xffu8, 0xe7, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3];
    let closed = [0x31u8, 0xc0, 0xc3]; // xor eax, eax; ret

    let snap_a = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, open_a)?;
    let snap_b = FrozenCode::<Elf64>::from_bytes(OUT_BASE_B, open_b)?;
    let snap_closed = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A + 0x100, closed)?;

    let both_open = snap_a
        .entry_function()?
        .compare(snap_b.entry_function()?)
        .register(X86Reg::RAX)
        .run()?;
    assert!(
        matches!(
            both_open,
            FrozenCompareVerdict::Inconclusive(CompareBlocker::OpenControl(_))
        ),
        "open control on both frozen operands must be inconclusive: {both_open:?}"
    );

    let right_open = snap_closed
        .entry_function()?
        .compare(snap_b.entry_function()?)
        .register(X86Reg::RAX)
        .run()?;
    assert!(
        matches!(
            right_open,
            FrozenCompareVerdict::Inconclusive(CompareBlocker::OpenControl(_))
        ),
        "open control on right frozen operand must be inconclusive: {right_open:?}"
    );

    // Policy parity vs MachineSubject must run before open-control assessment.
    let elf = build_elf(&[(TEXT_BASE, "ref_a", &closed)]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let ref_fn = prog.function_by_name("ref_a")?;
    let mem = ir_workbench::claim::MachineMemory::new(prog.image(), None).expect("mem");
    let mut req = ir_workbench::claim::MachinePreparation::new(&mem, ref_fn.address());
    req.include_exceptions = false;
    let m_canon = ir_workbench::claim::prepare_machine(prog.image(), req).expect("machine");
    let left_open_subj = FrozenSubject::from_snapshot(
        snap_a.snapshot(),
        snap_a.entry_function()?.address(),
        snap_a.origin().clone(),
        FrozenSubjectOptions::default(),
    )
    .expect("valid open lossless subject");
    let err = compare_snapshot(
        &left_open_subj,
        SnapshotCompareTarget::Machine(&m_canon),
        SnapshotCompareOptions::default(),
    )
    .expect_err("include_exceptions mismatch must be rejected before open-control handling");
    assert!(err.contains("include_exceptions"), "{err}");
    Ok(())
}

#[test]
fn check_snapshot_rejects_caller_ranges() -> Result<()> {
    let frozen = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, [0x89u8, 0xf8, 0xc3])?;
    let subj = FrozenSubject::from_snapshot(
        frozen.snapshot(),
        frozen.entry_function()?.address(),
        frozen.origin().clone(),
        FrozenSubjectOptions::default(),
    )
    .expect("valid subject");
    let query = ir_workbench::claim::CheckKind::Reach.parse(None, "bb0").expect("query");
    let range = ir_analysis::value::AbsVal::top(Width::B64);
    let ranges = [(X86Reg::RDI.id(), range)];
    let limits = QueryLimits {
        ranges: &ranges,
        ..QueryLimits::default()
    };
    let err = check_snapshot(&subj, &query, limits)
        .err()
        .expect("nonempty caller ranges must be rejected");
    assert!(err.contains("caller ranges"), "{err}");
    Ok(())
}

#[test]
fn n64_output_span_requires_complete_reachable_boot_decodes() -> Result<()> {
    const BASE: u64 = 0xffff_ffff_8000_0400;
    let mut rom = vec![0u8; 0x1000];
    rom[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    rom[8..12].copy_from_slice(&(BASE as u32).to_be_bytes());
    for word in [
        0x0800_0106u32, 0, // boot: j 0x80000418; nop
        0xac80_0000, 0x03e0_0008, 0, // producer: sw $zero, 0($a0); jr $ra; nop
        0, // candidate output word, not on either decoded path
        0x03e0_0008, // reachable jr $ra with no delay slot
    ] {
        rom.extend_from_slice(&word.to_be_bytes());
    }
    let prog = Program::<N64>::from_n64_bytes(rom)?;
    let pc = N64::MACHINE.pc(arch_common::registers::mips::MIPS, BASE + 8).expect("producer");
    let producer = prog.function_at(pc)?;
    let emit = |address| {
        materialize(&prog, producer)?
            .output_span(GuestSpan::new(address, ByteLen::new(4)))
            .reg_u64(MipsReg::A0, address)?
            .run()
    };
    let err = emit(BASE + 0x14).expect_err("incomplete reachability must not authorize output");
    let detail = err.to_string();
    assert!(detail.contains("output_span") && detail.contains("0xffffffff80000418"), "{detail}");
    assert_eq!(emit(BASE + 0x40)?.bytes(), [0; 4]);
    Ok(())
}

#[test]
fn n64_dynamic_callee_overlapping_output_span_fails_closed() -> Result<()> {
    // Minimal N64 ROM:
    //   0x80000400 (file 0x1000): jalr $t0; nop; jr $ra; nop
    //   0x80000420 (file 0x1020): jr $ra; nop
    let mut rom = vec![0u8; 0x2000];
    rom[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    let producer: [u32; 4] = [0x0100_f809, 0x0000_0000, 0x03e0_0008, 0x0000_0000];
    for (i, w) in producer.iter().enumerate() {
        let off = 0x1000 + i * 4;
        rom[off..off + 4].copy_from_slice(&w.to_be_bytes());
    }
    let callee: [u32; 2] = [0x03e0_0008, 0x0000_0000];
    for (i, w) in callee.iter().enumerate() {
        let off = 0x1020 + i * 4;
        rom[off..off + 4].copy_from_slice(&w.to_be_bytes());
    }

    let prog = Program::<N64>::from_n64_bytes(rom)?;
    let entry_pc = N64::MACHINE
        .pc(arch_common::registers::mips::MIPS, 0xffff_ffff_8000_0400)
        .expect("n64 entry pc");
    let entry_fn = prog.function_at(entry_pc)?;
    let err = materialize(&prog, entry_fn)?
        .output_span(GuestSpan::new(0xffff_ffff_8000_0420, ByteLen::new(8)))
        .reg_u64(MipsReg::T0, 0xffff_ffff_8000_0420)?
        .run()
        .expect_err("computed N64 callee overlapping output_span must fail closed");
    assert!(
        err.to_string().contains("overlaps N64 executable code"),
        "{err}"
    );

    // Also verify a jump word whose trapping delay slot drops the jump from
    // linked provenance is still caught on the raw decoded instruction window.
    let mut rom_trap_slot = vec![0u8; 0x2000];
    rom_trap_slot[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    rom_trap_slot[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    for (i, w) in producer.iter().enumerate() {
        let off = 0x1000 + i * 4;
        rom_trap_slot[off..off + 4].copy_from_slice(&w.to_be_bytes());
    }
    // 0x80000420: j 0x80000440; break  (overlap only the jump word 0x80000420..0x80000424)
    let jump_trap: [u32; 2] = [0x0800_0110, 0x0000_000d];
    for (i, w) in jump_trap.iter().enumerate() {
        let off = 0x1020 + i * 4;
        rom_trap_slot[off..off + 4].copy_from_slice(&w.to_be_bytes());
    }
    let prog_trap = Program::<N64>::from_n64_bytes(rom_trap_slot)?;
    let entry_trap = prog_trap.function_at(entry_pc)?;
    let trap_err = materialize(&prog_trap, entry_trap)?
        .output_span(GuestSpan::new(0xffff_ffff_8000_0420, ByteLen::new(4)))
        .reg_u64(MipsReg::T0, 0xffff_ffff_8000_0420)?
        .run()
        .expect_err("decoded N64 jump word with trapping delay slot must fail closed");
    assert!(
        trap_err
            .to_string()
            .contains("overlaps N64 executable code at 0xffffffff80000420"),
        "{trap_err}"
    );
    Ok(())
}

#[test]
fn check_snapshot_records_distinct_entries_and_consistent_domain() -> Result<()> {
    // Two distinct functions inside one CodeSnapshot:
    //   OUT_BASE_A + 0: lea eax, [rdi + 1]; ret   (4 bytes)
    //   OUT_BASE_A + 4: lea eax, [rdi + 2]; ret   (4 bytes)
    let bytes = [0x8du8, 0x47, 0x01, 0xc3, 0x8d, 0x47, 0x02, 0xc3];
    let policy = SnapshotLiftPolicy::default_for(Elf64::MACHINE).with_default_mxcsr(true);
    let frozen = FrozenCode::<Elf64>::from_bytes_with_policy(OUT_BASE_A, bytes, policy)?;

    let pc_a = Elf64::MACHINE
        .pc(arch_common::registers::x86::LONG, OUT_BASE_A)
        .expect("pc_a");
    let pc_b = Elf64::MACHINE
        .pc(arch_common::registers::x86::LONG, OUT_BASE_A + 4)
        .expect("pc_b");
    let res_a = frozen
        .function_at(pc_a)?
        .check()
        .ordinary_ram()
        .private_stack()
        .assert("return", "reg0 < 0x100000000")
        .run_one()?;
    let res_b = frozen
        .function_at(pc_b)?
        .check()
        .ordinary_ram()
        .private_stack()
        .assert("return", "reg0 < 0x100000000")
        .run_one()?;

    assert_eq!(res_a.entry().pc, OUT_BASE_A);
    assert_eq!(res_b.entry().pc, OUT_BASE_A + 4);
    assert_ne!(res_a.entry(), res_b.entry());
    match (res_a.decision(), res_b.decision()) {
        (FrozenDecision::Conditional(ca), FrozenDecision::Conditional(cb)) => {
            assert_eq!(ca.local().statement().entry().pc, OUT_BASE_A);
            assert_eq!(cb.local().statement().entry().pc, OUT_BASE_A + 4);
        }
        (da, db) => panic!("expected Conditional proofs, got {} and {}", da.status(), db.status()),
    }
    let concl_a = res_a.conclusion();
    let rec_a = res_a.into_record();
    let rec_b = res_b.into_record();
    assert_eq!(rec_a["entry"][1], OUT_BASE_A);
    assert_eq!(rec_b["entry"][1], OUT_BASE_A + 4);
    assert_eq!(rec_a["domain"]["ordinary_ram"], true);
    assert_eq!(rec_a["domain"]["private_stack"], true);
    assert_eq!(rec_a["domain"]["default_mxcsr"], true);
    assert_eq!(
        concl_a.domain.expect("bound domain"),
        ir_workbench::claim::DomainSummary {
            ordinary_ram: true,
            private_stack: true,
            aligned_loads: false,
            default_mxcsr: true,
            address_guard_policy: AddressGuardPolicy::Retained,
        }
    );

    // Force Unknown without local_proof (max_calls = 0) and confirm typed conclusion
    // and JSON record agree on domain and premises (retaining default_mxcsr).
    let unknown_res = frozen
        .function_at(pc_a)?
        .check()
        .ordinary_ram()
        .private_stack()
        .limits(ir_sat::path::Limits {
            max_calls: 0,
            ..ir_sat::path::Limits::default()
        })
        .assert("return", "reg0 < 0x100000000")
        .run_one()?;
    match unknown_res.decision() {
        FrozenDecision::Unknown(u) => {
            assert!(u.local().is_none(), "expected Unknown without local_proof");
        }
        other @ (FrozenDecision::Conditional(_) | FrozenDecision::Witnessed(_)) => {
            panic!("expected Unknown with max_calls=0, got {}", other.status())
        }
    }
    let u_concl = unknown_res.conclusion();
    let u_rec = unknown_res.into_record();
    let u_domain = u_concl.domain.expect("Unknown must retain bound domain");
    assert!(u_domain.ordinary_ram);
    assert!(u_domain.private_stack);
    assert!(u_domain.default_mxcsr);
    assert!(
        u_concl.premises.iter().any(|p| p.kind == "default_mxcsr"),
        "typed conclusion must retain default_mxcsr premise on Unknown: {:?}",
        u_concl.premises
    );
    assert_eq!(u_rec["domain"]["ordinary_ram"], true);
    assert_eq!(u_rec["domain"]["private_stack"], true);
    assert_eq!(u_rec["domain"]["default_mxcsr"], true);
    assert!(
        u_rec["premises"]
            .as_array()
            .expect("premises array")
            .iter()
            .any(|p| p["kind"] == "default_mxcsr"),
        "JSON record must retain default_mxcsr premise on Unknown: {u_rec}"
    );

    // M3: FrozenConditionalEquivalence preserves left_entry and right_entry
    // for non-base function entries inside a multi-function snapshot.
    let cmp_b = frozen
        .function_at(pc_b)?
        .compare(frozen.function_at(pc_b)?)
        .register(X86Reg::RAX)
        .run()?;
    match cmp_b {
        FrozenCompareVerdict::Conditional(eq) => {
            assert_eq!(eq.left_entry().pc, OUT_BASE_A + 4);
            assert_eq!(eq.right_entry().expect("right entry").pc, OUT_BASE_A + 4);
        }
        other @ (FrozenCompareVerdict::Divergent(_) | FrozenCompareVerdict::Inconclusive(_)) => {
            panic!("expected Conditional equivalence for fn_b, got {other:?}");
        }
    }
    Ok(())
}

#[test]
fn n64_check_snapshot_sign_extends_mem_dep_and_validates_reg_ids() -> Result<()> {
    let base = 0xffff_ffff_8010_0000u64;
    // lui $t0, 0x8000; lbu $v0, 0($t0); jr $ra; nop
    let code: Vec<u8> = [0x3c08_8000u32, 0x9102_0000, 0x03e0_0008, 0x0000_0000]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    let frozen = FrozenCode::<N64>::from_fr0_bytes(base, code)?;
    let f = frozen.fr0_function(base)?;

    // O32 sign-extends mem:0x80000000:1 to 0xffff_ffff_8000_0000.
    let dep = f
        .check()
        .ordinary_ram()
        .depends_on_reg("return", MipsReg::V0, "mem:0x80000000:1")
        .run_one()?;
    assert!(
        matches!(dep.decision(), FrozenDecision::Witnessed(_)),
        "expected value dependence on sign-extended 0xffffffff80000000, got {} ({})",
        dep.decision().status(),
        dep.detail()
    );
    assert_eq!(dep.outcome(), Outcome::Refuted);

    // Numeric register validation is active against the frozen target's bank.
    let bad_reg = f
        .check()
        .ordinary_ram()
        .depends_on("return", "reg2", "reg999")
        .run_one()
        .err()
        .expect("unknown numeric register must be rejected");
    assert!(
        bad_reg.to_string().contains("unknown register"),
        "{bad_reg}"
    );
    Ok(())
}

#[test]
fn x86_fixed_output_at_u64_max_preflights_without_overflow() -> Result<()> {
    // mov byte ptr [rdi], 0xcc; ret
    let writer: &[u8] = &[0xc6, 0x07, 0xcc, 0xc3];
    let elf = build_elf(&[(TEXT_BASE, "write_top", writer)]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let f = prog.function_by_name("write_top")?;
    let frozen = materialize(&prog, f)?
        .output_span(GuestSpan::new(u64::MAX, ByteLen::new(1)))
        .reg_u64(X86Reg::RDI, u64::MAX)?
        .run()?;
    assert_eq!(frozen.placement().base(), u64::MAX);
    assert_eq!(frozen.bytes(), &[0xcc]);
    assert!(frozen.origin().is_sandbox_evaluated());
    Ok(())
}

#[test]
fn frozen_check_synthesize_records_tactic_telemetry() -> Result<()> {
    // xor eax, eax; loop: cmp eax, 1000; jae done; inc eax; jmp loop; done: ret
    let counted_loop: &[u8] = &[
        0x31, 0xc0, 0x3d, 0xe8, 0x03, 0x00, 0x00, 0x73, 0x04, 0xff, 0xc0, 0xeb, 0xf5, 0xc3,
    ];
    let frozen = FrozenCode::<Elf64>::from_bytes(OUT_BASE_A, counted_loop)?;
    let res = frozen
        .entry_function()?
        .check()
        .ordinary_ram()
        .synthesize()
        .assert("return", "reg0 <= 1000")
        .run_one()?;
    assert!(
        !res.telemetry().steps().is_empty(),
        "expected non-empty synthesis telemetry on counted loop ({})",
        res.detail()
    );
    let rec = res.into_record();
    assert!(
        rec["tactics"].as_array().is_some_and(|a| !a.is_empty()),
        "expected non-empty tactics JSON field: {rec}"
    );
    Ok(())
}
