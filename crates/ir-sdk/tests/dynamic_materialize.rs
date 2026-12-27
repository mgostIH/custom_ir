//! Round 89 Arm 89B — Dynamic Code D1 (`Materialize & Analyze`) integration tests.
//!
//! All machine code fixtures are constructed from auditable inline byte arrays
//! (no host compiler dependency).

use std::collections::BTreeSet;

use ir_core::ast::{ContextId, Op, RegId};
use ir_sdk::{
    Program,
    error::Result,
    frozen::{
        FrozenCode, FrozenCompareVerdict, FrozenDecision, IncompleteInitialization,
        SnapshotLiftPolicy, SnapshotOriginView, materialize,
    },
    options::{ByteLen, GuestSpan, PseudoStyle, StackLayout},
    target::{Elf64, Gba, MipsReg, N64, Target, X86Reg},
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

    // Verify sealed SandboxEvaluated origin matches producer image digest and entry.
    match frozen.origin().view() {
        SnapshotOriginView::SandboxEvaluated {
            producer_digest,
            producer_entry,
            stop_reason,
        } => {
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
    assert!(
        matches!(cmp, FrozenCompareVerdict::Divergent(_)),
        "identical RIP-relative bytes at distinct VAs must diverge: {cmp:?}"
    );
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
    assert!(matches!(
        a1.entry_function()?
            .compare(b.entry_function()?)
            .register(X86Reg::RAX)
            .run()?,
        FrozenCompareVerdict::Divergent(_)
    ));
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

    // Dangling Thumb BL prefix at end of frozen span must fail closed.
    let bad_bl = FrozenCode::<Gba>::from_thumb_bytes(gba_base, [0x00u8, 0xf0])?;
    assert!(bad_bl.thumb_function(gba_base)?.lift().is_err());
    assert!(bad_bl.thumb_function(gba_base)?.disasm().is_err());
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

    // Truncated MIPS jr $ra missing delay slot must fail closed.
    let truncated = FrozenCode::<N64>::from_fr0_bytes(base, 0x03e0_0008u32.to_be_bytes())?;
    assert!(truncated.fr0_function(base)?.lift().is_err());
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
    let has_read_mem = lifted
        .function()
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|inst| matches!(inst.op, Op::ReadMem(_)));
    assert!(
        has_read_mem,
        "data load targeting frozen code was folded away"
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

    // Confirm `IncompleteInitialization` is exported through `ir_sdk::frozen`.
    let _ = std::mem::size_of::<IncompleteInitialization>();
    let _ = BTreeSet::<RegId>::new();
    let _ = ContextId(0);
    Ok(())
}
