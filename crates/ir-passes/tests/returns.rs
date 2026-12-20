//! ABI return-address proofs on real ARM/Thumb, MIPS O32 and x86-64 encodings
//! (moved with the analysis from `examples/rewrite_corpus.rs`).
use std::collections::BTreeMap;

use arch_common::{Abi, Lifted, Lifter, Window};
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use arch_common::registers::mips::MIPS;
use arch_mips::Vr4300;
use arch_common::registers::x86::LONG;
use arch_x86::X86;
use ir_core::{ast::ContextId, provenance::Address};
use ir_passes::{canonical_body, cfg, returns::residual_register_branch};

/// Lift every instruction start (each Thumb halfword), link from `pc` and
/// canonicalize; `true` iff every register-targeted branch is a proved return.
fn proved(lifter: &dyn Lifter, abi: &Abi<'_>, context: ContextId, step: Option<usize>, pc: u64, code: &[u8]) -> Result<bool, String> {
    let mut units = BTreeMap::<Address, Lifted>::new();
    let mut offset = 0;
    while offset < code.len() {
        let address = Address { context, pc: pc + offset as u64 };
        let unit = lifter.lift(Window { address, bytes: &code[offset..] })?;
        offset += step.unwrap_or(unit.len);
        units.insert(address, unit);
    }
    let (l0, _) = cfg::link_with_origins(Address { context, pc }, &units)?;
    Ok(residual_register_branch(&canonical_body(&l0, &ir_passes::CANONICAL)?, abi, context).is_none())
}

fn thumb(halfwords: &[u16]) -> Result<bool, String> {
    let code: Vec<u8> = halfwords.iter().flat_map(|h| h.to_le_bytes()).collect();
    proved(&Gba, &arch_common::abi::AAPCS, THUMB, Some(2), 0x0800_0000, &code)
}

fn mips(words: &[u32]) -> Result<bool, String> {
    let code: Vec<u8> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
    proved(&Vr4300, &arch_common::abi::O32, MIPS, None, 0x8000_0400, &code)
}

#[test]
fn thumb_returns_need_the_entry_link_register_or_its_untouched_spill() -> Result<(), String> {
    // movs r0,#1; bx lr
    assert!(thumb(&[0x2001, 0x4770])?);
    // push {lr}; movs r0,#1; pop {r1}; bx r1: return token restored from the stack.
    assert!(thumb(&[0xb500, 0x2001, 0xbc02, 0x4708])?);
    // push {r4,lr}; cmp r0,#0; beq L; movs r0,#1; L: pop {r4}; pop {r1}; bx r1:
    // the saved LR slot holds on both paths into the return block.
    assert!(thumb(&[0xb510, 0x2800, 0xd000, 0x2001, 0xbc10, 0xbc02, 0x4708])?);
    // cmp r0,#0; beq L; push {lr}; b J; L: push {lr}; J: pop {r1}; bx r1: both arms
    // spill LR at the same entry-SP offset through distinct SP values.
    assert!(thumb(&[0x2800, 0xd001, 0xb500, 0xe000, 0xb500, 0xbc02, 0x4708])?);
    for case in [
        // mov r0,lr; adds r0,#4; bx r0: derived from the token, but not equal.
        &[0x4670, 0x3004, 0x4700][..],
        // An unlinked immediate fallthrough is not an ABI return.
        &[0x2001],
        // movs r0,#1; bx r1: a register tail call, not a return.
        &[0x2001, 0x4708][..],
        // ldr r1,[r0]; bx r1: a loaded (table) target, not a stack return slot.
        &[0x6801, 0x4708],
        // ldr r1,[sp]; bx r1: an SP-relative slot that never held LR.
        &[0x9900, 0x4708],
        // push {lr}; str r0,[sp]; pop {r1}; bx r1: the saved LR slot was overwritten.
        &[0xb500, 0x9000, 0xbc02, 0x4708],
        // push {r4,lr}; cmp r0,#0; beq L; movs r0,#1; L: pop {r1,r4}; bx r1: the saved r4 slot.
        &[0xb510, 0x2800, 0xd000, 0x2001, 0xbc12, 0x4708],
        // push {lr}; mov r1,sp; push {r1}; pop {r2}; str r0,[r2]; pop {r1}; bx r1: SP laundered
        // through memory still addresses the saved LR slot.
        &[0xb500, 0x4669, 0xb402, 0xbc04, 0x6010, 0xbc02, 0x4708],
    ] {
        assert!(!thumb(case)?, "{case:x?}");
    }
    Ok(())
}

#[test]
fn o32_link_spills_are_word_sized_returns() -> Result<(), String> {
    // addiu sp,sp,-24; sw ra,20(sp); lw ra,20(sp); jr ra; addiu sp,sp,24
    assert!(mips(&[0x27bd_ffe8, 0xafbf_0014, 0x8fbf_0014, 0x03e0_0008, 0x27bd_0018])?);
    for (case, words) in [
        ("sw zero,20(sp) before the reload", &[0x27bd_ffe8, 0xafbf_0014, 0xafa0_0014, 0x8fbf_0014, 0x03e0_0008, 0x27bd_0018][..]),
        // lui t0,0x8000; addu t1,sp,t0; addu t1,t1,t0; sw zero,20(t1): 32-bit wraparound back onto the slot.
        ("a store through sp + 2^32 (mod 2^32)", &[
            0x27bd_ffe8, 0xafbf_0014, 0x3c08_8000, 0x03a8_4821, 0x0128_4821, 0xad20_0014,
            0x8fbf_0014, 0x03e0_0008, 0x27bd_0018,
        ]),
        // lui t0,0x4000; addu t1,sp,t0 (twice); lui t2,0x8000; daddu t1,t1,t2; sw zero,20(t1):
        // mixed 32-bit and 64-bit arithmetic back onto the slot.
        ("a store through sp + 2^31 (32-bit) - 2^31 (64-bit)", &[
            0x27bd_ffe8, 0xafbf_0014, 0x3c08_4000, 0x03a8_4821, 0x0128_4821, 0x3c0a_8000, 0x012a_482d,
            0xad20_0014, 0x8fbf_0014, 0x03e0_0008, 0x27bd_0018,
        ]),
        // lwu ra,20(sp): the zero-extended low word is not the canonical return address.
        ("a zero-extending reload", &[0x27bd_ffe8, 0xafbf_0014, 0x9fbf_0014, 0x03e0_0008, 0x27bd_0018]),
    ] {
        assert!(!mips(words)?, "{case}");
    }
    Ok(())
}

#[test]
fn narrow_link_spills_are_not_returns() -> Result<(), String> {
    // sub sp,sp,#8; strb lr,[sp]; ldrb r1,[sp]; add sp,sp,#8; bx r1: only LR's low byte returns.
    let code: Vec<u8> = [0xe24d_d008u32, 0xe5cd_e000, 0xe5dd_1000, 0xe28d_d008, 0xe12f_ff11]
        .iter().flat_map(|w| w.to_le_bytes()).collect();
    assert!(!proved(&Gba, &arch_common::abi::AAPCS, ARM, None, 0x0800_0000, &code)?);
    Ok(())
}

#[test]
fn stack_return_slot_must_still_hold_the_entry_return_address() -> Result<(), String> {
    let x86 = |code: &[u8]| proved(&X86, &arch_common::abi::SYSV, LONG, None, 0x0800_0000, code);
    // ret; push rbx; pop rbx; ret: the entry return slot is untouched.
    assert!(x86(&[0xc3])?);
    assert!(x86(&[0x53, 0x5b, 0xc3])?);
    // mov [rsp], rdi; ret: the return slot was overwritten before `ret`.
    assert!(!x86(&[0x48, 0x89, 0x3c, 0x24, 0xc3])?);
    Ok(())
}

#[test]
fn fixed_mode_return_needs_the_current_context_and_unclobbered_link() -> Result<(), String> {
    for (before, mode) in [("", 1), ("barrier[fence]", 0)] {
        let ir = ir_core::text::parse(&format!("fn @exit() -> () {{
            entry: {before}
            %lr: bv64 = read_reg[31, bv64]
            indirect_jump {mode}:bv32, %lr
        }}"))?;
        assert_eq!(residual_register_branch(&ir, &arch_common::abi::O32, MIPS), Some(0));
    }
    Ok(())
}
