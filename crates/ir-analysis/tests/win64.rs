use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Abi, Lifter, Window};
use arch_common::registers::x86::{LONG, RSP};
use arch_common::abi::{SYSV, WIN64};
use arch_x86::{X86, assume_canonical_memory_and_control_targets};
use ir_analysis::{
    analyze,
    effects::summarize,
    frame::{FrameContract, SlotKind, SlotLifetime, recover_with_contract},
    mem2reg,
    view::link_calls,
};
use ir_core::{
    ast::{Bits, Function, Op, RegId, Width},
    provenance::{Address, Provenance},
    text::parse,
};
use ir_eval::{Executable, Exit, memory::Ram};

const RAX: RegId = RegId(0);
const RCX: RegId = RegId(1);
const RDX: RegId = RegId(2);
const RBX: RegId = RegId(3);
const RSI: RegId = RegId(6);
const RDI: RegId = RegId(7);
const XMM0: RegId = RegId(32);
const XMM1: RegId = RegId(33);
const XMM2: RegId = RegId(34);
const XMM4: RegId = RegId(36);
const XMM6: RegId = RegId(38);
const XMM7: RegId = RegId(39);
const XMM_WIDTH: Width = Width::new(128).expect("valid XMM width");
const CALLER: Address = at(0x1000);
const CALLEE: Address = at(0x2000);

const fn at(pc: u64) -> Address {
    Address { context: LONG, pc }
}

fn lift(lifter: impl Lifter, entry: Address, hex: &str) -> Result<Function, String> {
    let bytes = hex.split_ascii_whitespace()
        .map(|pair| u8::from_str_radix(pair, 16).map_err(|err| err.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut units = BTreeMap::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let address = at(entry.pc + offset as u64);
        let unit = lifter.lift(Window { address, bytes: &bytes[offset..] })
            .map_err(|err| format!("lifting {:#x}: {err}", address.pc))?;
        assert!((1..=bytes.len() - offset).contains(&unit.len));
        offset += unit.len;
        units.insert(address, unit);
    }
    link_calls(entry, units, &WIN64)
}

#[test]
fn positional_fp_parameters_and_results_follow_lifted_uses() -> Result<(), String> {
    let lift = |code| lift(assume_canonical_memory_and_control_targets(), CALLEE, code);
    for (code, inputs, outputs) in [
        // movss [rcx], xmm1; movss [rcx+4], xmm2; ret
        ("f3 0f 11 09 f3 0f 11 51 04 c3", &[RCX, XMM1, XMM2][..], &[][..]),
        // movss xmm0, xmm1; ret. The upper-bit self-splice is not a parameter.
        ("f3 0f 10 c1 c3", &[XMM1][..], &[XMM0][..]),
        // lea eax, [rcx+rdx]; ret
        ("8d 04 11 c3", &[RCX, RDX][..], &[RAX][..]),
    ] {
        let body = lift(code)?;
        let fs = BTreeMap::from([(CALLEE, body.clone())]);
        let a = analyze(&fs, &WIN64)?;
        let signature = &a.signatures[&CALLEE];
        assert_eq!(signature.inputs.keys().copied().collect::<Vec<_>>(), inputs, "{code}");
        assert_eq!(signature.outputs.keys().copied().collect::<Vec<_>>(), outputs, "{code}");
        let mut projected = body;
        ir_analysis::l3::cleanup_private(&mut projected, &mut Provenance::new(), &WIN64, &Default::default())?;
        for &reg in outputs {
            assert!(projected.blocks.iter().flat_map(|b| &b.insts)
                .any(|i| matches!(i.op, Op::WriteReg(r, _) if r == reg)), "{projected}");
        }
    }
    Ok(())
}

#[test]
fn positional_calls_do_not_infer_unused_fp_parameters() -> Result<(), String> {
    let view = assume_canonical_memory_and_control_targets();
    let callee = lift(view, CALLEE, "8d 04 11 c3")?; // lea eax, [rcx+rdx]; ret
    let caller = lift(view, CALLER, "0f 28 c4 e8 f8 0f 00 00 c3")?; // movaps xmm0, xmm4; call; ret
    let mut discovery = ir_analysis::discover::Discovery::default();
    for (address, function) in [(CALLER, caller), (CALLEE, callee)] {
        discovery.insert_standalone(address, function, Default::default()).expect("verified fixture");
    }
    let inputs = ir_analysis::l3::CalleeInputs::recover(&discovery, &WIN64)?;
    assert_eq!(inputs.get(&CALLEE), Some(&BTreeSet::from([RCX, RDX])));
    let known = analyze(&discovery, &WIN64)?;
    let call = known.calls.values().find(|call| call.target == Some(CALLEE)).ok_or("missing test call")?;
    assert_eq!(call.signature.inputs.keys().copied().collect::<Vec<_>>(), [RCX, RDX]);
    let sig = &known.signatures[&CALLER];
    assert!(sig.inputs.contains_key(&XMM4)); // a machine read, not a Win64 argument
    assert!(!WIN64.is_arg_register(XMM4));
    assert!(!WIN64.callee_saved.contains(&XMM4));
    assert!(WIN64.callee_saved.contains(&XMM6));

    let mut discovery = ir_analysis::discover::Discovery::default();
    discovery.insert_standalone(CALLER, lift(view, CALLER, "e8 fb 0f 00 00 c3")?, Default::default())?;
    let opaque = analyze(&discovery, &WIN64)?;
    let sig = &opaque.signatures[&CALLER];
    assert!(!sig.inputs.keys().any(|&r| WIN64.is_fp_arg(r)), "{:?}", sig.inputs);
    assert!(!sig.outputs.keys().any(|&r| WIN64.is_fp_result(r)), "{:?}", sig.outputs);
    let inputs = ir_analysis::l3::CalleeInputs::recover(&discovery, &WIN64)?;
    assert!(inputs.get(&CALLER).is_none());
    Ok(())
}

fn assert_saves(hex: &str, slots: &[(RegId, i64, Width)]) -> Result<(), String> {
    let f = lift(X86, CALLEE, hex)?;
    let fs = BTreeMap::from([(CALLEE, f)]);
    let analysis = analyze(&fs, &WIN64)?;
    let frame = &analysis.frames[&CALLEE];
    assert_eq!(frame.machine_returns.len(), 1, "{}", fs[&CALLEE]);
    assert!(!analysis.unmodeled.contains(&CALLEE));
    for &(reg, offset, width) in slots {
        let slot = &frame.slots[&(offset, width)];
        assert_eq!(slot.kind, SlotKind::Local);
        assert_eq!((slot.writes.len(), slot.reads.len()), (1, 1), "{slot:?}");
        assert_eq!(slot.lifetime, SlotLifetime::NonEscaping, "{slot:?}");
        assert!(frame.preserved_registers.contains(&reg), "{reg:?}: {frame:?}");
        assert!(analysis.preserves_at_call(CALLEE, reg), "{reg:?}: {}", fs[&CALLEE]);
    }
    Ok(())
}

#[test]
fn win64_push_pop_preserves_rbx() -> Result<(), String> {
    assert_saves(concat!(
        "53 ",          // push rbx
        "48 83 ec 20 ", // sub rsp, 0x20
        "bb 01 00 00 00 ", // mov ebx, 1
        "48 83 c4 20 ", // add rsp, 0x20
        "5b c3",       // pop rbx; ret
    ), &[(RBX, -8, Width::B64)])
}

#[test]
fn win64_home_spills_preserve_rbx_and_rsi_alongside_pushed_rdi() -> Result<(), String> {
    assert_saves(concat!(
        "48 89 5c 24 08 ", // mov [rsp+8], rbx
        "48 89 74 24 10 ", // mov [rsp+0x10], rsi
        "57 ",             // push rdi
        "48 83 ec 30 ",    // sub rsp, 0x30
        "bb 01 00 00 00 ", // mov ebx, 1
        "be 02 00 00 00 ", // mov esi, 2
        "bf 03 00 00 00 ", // mov edi, 3
        "48 8b 5c 24 40 ", // mov rbx, [rsp+0x40]
        "48 8b 74 24 48 ", // mov rsi, [rsp+0x48]
        "48 83 c4 30 ",    // add rsp, 0x30
        "5f c3",           // pop rdi; ret
    ), &[(RBX, 8, Width::B64), (RSI, 16, Width::B64), (RDI, -8, Width::B64)])
}

#[test]
fn win64_copy_constructor_keeps_home_spill_across_argument_stores() -> Result<(), String> {
    let copy = concat!(
        "48 89 5c 24 10 ", // mov [rsp+0x10], rbx
        "48 89 cb ",       // mov rbx, rcx
        "48 89 53 08 ",    // mov [rbx+8], rdx
        "48 8b 5c 24 10 ", // mov rbx, [rsp+0x10]
        "c3",
    );
    assert_saves(copy, &[(RBX, 16, Width::B64)])?;
    let body = lift(X86, CALLEE, copy)?;
    for (abi, contract) in [
        (&WIN64, FrameContract::StrictFlatMemory),
        (&SYSV, FrameContract::AbiPrivateLocals),
    ] {
        let frame = recover_with_contract(&body, abi, contract)?;
        assert_eq!(frame.slots[&(16, Width::B64)].lifetime, SlotLifetime::Escaping);
        assert!(!frame.preserved_registers.contains(&RBX));
    }
    let caller = lift(X86, CALLER, concat!(
        "53 ",                // push rbx
        "48 89 cb ",          // mov rbx, rcx
        "48 83 ec 20 ",       // sub rsp, 0x20
        "e8 f3 0f 00 00 ",    // call 0x2000
        "48 c7 43 10 07 00 00 00 ", // mov qword [rbx+16], 7
        "48 83 c4 20 5b c3", // add rsp, 0x20; pop rbx; ret
    ))?;
    let fs = BTreeMap::from([(CALLER, caller), (CALLEE, body)]);
    let effects = summarize(&fs, &analyze(&fs, &WIN64)?, &WIN64)?;
    assert!(effects[&CALLER].out_writes.iter().any(|out| out.register == RCX && out.offset == 16
        && out.value.and_then(|v| v.unsigned()) == Some((7, 7))), "{:?}", effects[&CALLER].out_writes);
    Ok(())
}

const XMM_SPILLS: &str = concat!(
    "48 83 ec 48 ",       // sub rsp, 0x48
    "0f 29 74 24 30 ",    // movaps [rsp+0x30], xmm6
    "66 0f 7f 7c 24 20 ", // movdqa [rsp+0x20], xmm7
    "66 0f ef c0 66 0f ef c9 66 0f ef d2 ", // pxor xmm0, xmm0; ... through xmm2
    "66 0f ef db 66 0f ef e4 66 0f ef ed ", // pxor xmm3, xmm3; ... through xmm5
    "66 0f ef f6 66 0f ef ff ", // pxor xmm6, xmm6; pxor xmm7, xmm7
    "0f 28 74 24 30 ",    // movaps xmm6, [rsp+0x30]
    "66 0f 6f 7c 24 20 ", // movdqa xmm7, [rsp+0x20]
    "48 83 c4 48 c3",     // add rsp, 0x48; ret
);

#[test]
fn win64_sse_spills_preserve_both_full_xmm_registers() -> Result<(), String> {
    let slots = [(XMM6, -0x18, XMM_WIDTH), (XMM7, -0x28, XMM_WIDTH)];
    assert_saves(XMM_SPILLS, &slots)?;
    assert_saves(concat!(
        "48 83 ec 48 ",       // sub rsp, 0x48
        "0f 11 74 24 30 ",    // movups [rsp+0x30], xmm6
        "f3 0f 7f 7c 24 20 ", // movdqu [rsp+0x20], xmm7
        "66 0f ef f6 66 0f ef ff ", // pxor xmm6, xmm6; pxor xmm7, xmm7
        "0f 10 74 24 30 ",    // movups xmm6, [rsp+0x30]
        "f3 0f 6f 7c 24 20 ", // movdqu xmm7, [rsp+0x20]
        "48 83 c4 48 c3",     // add rsp, 0x48; ret
    ), &slots)
}

#[test]
fn win64_swapped_xmm_restores_preserve_neither_register() -> Result<(), String> {
    // Mutant control for the spills above: each restore reads the other's slot.
    let swapped = XMM_SPILLS
        .replace("0f 28 74 24 30 ", "0f 28 74 24 20 ")
        .replace("66 0f 6f 7c 24 20 ", "66 0f 6f 7c 24 30 ");
    assert_ne!(swapped, XMM_SPILLS);
    let fs = BTreeMap::from([(CALLEE, lift(X86, CALLEE, &swapped)?)]);
    let analysis = analyze(&fs, &WIN64)?;
    for reg in [XMM6, XMM7] {
        assert!(!analysis.frames[&CALLEE].preserved_registers.contains(&reg), "{reg:?}");
        assert!(!analysis.preserves_at_call(CALLEE, reg), "{reg:?}");
    }
    Ok(())
}

#[test]
fn win64_saves_through_a_copy_of_entry_rsp() -> Result<(), String> {
    assert_saves(concat!(
        "48 89 e0 ",       // mov rax, rsp
        "48 89 58 08 ",    // mov [rax+8], rbx
        "48 83 ec 38 ",    // sub rsp, 0x38
        "0f 29 70 e8 ",    // movaps [rax-0x18], xmm6
        "bb 01 00 00 00 ", // mov ebx, 1
        "66 0f ef f6 ",    // pxor xmm6, xmm6
        "48 8b 5c 24 40 ", // mov rbx, [rsp+0x40]
        "0f 28 74 24 20 ", // movaps xmm6, [rsp+0x20]
        "48 83 c4 38 ",    // add rsp, 0x38
        "b8 00 00 00 00 ", // mov eax, 0 (do not return the frame address)
        "c3",
    ), &[(RBX, 8, Width::B64), (XMM6, -0x18, XMM_WIDTH)])
}

fn run_call(fs: &BTreeMap<Address, Function>, return_ip: u64, ram: &mut Ram) -> Result<(), String> {
    let caller = Executable::new(&fs[&CALLER])?;
    let callee = Executable::new(&fs[&CALLEE])?;
    let mut machine = caller.start(&[])?;
    assert_eq!(machine.run(ram, 256)?, Exit::Call(CALLEE));
    assert_eq!(callee.start(&[])?.run(ram, 256)?, Exit::IndirectJump(at(return_ip)));
    assert_eq!(machine.run(ram, 256)?, Exit::IndirectJump(at(0x4000)));
    Ok(())
}

fn stack_ram() -> Ram {
    let mut ram = Ram {
        base: 0x3000,
        bytes: vec![0; 0x100],
        regs: BTreeMap::from([(RSP, Bits::from_u64(Width::B64, 0x3088))]),
    };
    ram.bytes[0x88..0x90].copy_from_slice(&0x4000u64.to_le_bytes());
    ram
}

#[test]
fn win64_call_home_is_not_a_private_caller_spill() -> Result<(), String> {
    // Use the canonical-address view so that a terminal fault guard doesn't
    // independently prevent the private-stack promotion exercised below.
    let view = assume_canonical_memory_and_control_targets();
    let caller = lift(view, CALLER, concat!(
        "48 83 ec 38 ",                // sub rsp, 0x38
        "48 c7 44 24 10 11 00 00 00 ", // mov qword ptr [rsp+0x10], 0x11
        "48 c7 44 24 28 22 00 00 00 ", // mov qword ptr [rsp+0x28], 0x22
        "e8 e5 0f 00 00 ",             // call 0x2000 (next IP 0x101b)
        "48 8b 44 24 10 ",             // mov rax, [rsp+0x10]
        "48 8b 54 24 28 ",             // mov rdx, [rsp+0x28]
        "48 83 c4 38 c3",              // add rsp, 0x38; ret
    ))?;
    let callee = lift(view, CALLEE, concat!(
        "48 c7 44 24 08 33 00 00 00 ", // mov qword ptr [rsp+8], 0x33 (first home word)
        "48 c7 44 24 18 44 00 00 00 ", // mov qword ptr [rsp+0x18], 0x44 (aliases caller's +0x10)
        "c3",
    ))?;
    let fs = BTreeMap::from([(CALLER, caller), (CALLEE, callee)]);
    let no_home = Abi { call_stack_home: 0, ..WIN64 };
    for (abi, home_lifetime, home_value) in [
        (&WIN64, SlotLifetime::Escaping, 0x44),
        (&no_home, SlotLifetime::NonEscaping, 0x11),
    ] {
        let analysis = analyze(&fs, abi)?;
        assert!(analysis.calls.values().any(|call| call.target == Some(CALLEE)));
        let frame = &analysis.frames[&CALLER];
        for (offset, lifetime) in [(-0x28, home_lifetime), (-0x10, SlotLifetime::NonEscaping)] {
            let slot = &frame.slots[&(offset, Width::B64)];
            assert_eq!(slot.lifetime, lifetime, "{slot:?}");
            assert_eq!((slot.writes.len(), slot.reads.len()), (1, 1));
            assert_eq!(frame.scoped.iter().any(|web| web.offset == offset && !web.has_entry
                && web.writes == slot.writes && web.reads == slot.reads), lifetime == SlotLifetime::NonEscaping);
        }
        // Turning the def-use claim into a register value exposes the wrong
        // answer with zero home bytes: promotion reuses 0x11 across the call.
        let mut promoted = fs.clone();
        let caller = promoted.remove(&CALLER).expect("caller");
        let input = ir_passes::VerifiedBody::canonical(caller, Provenance::new())?;
        promoted.insert(CALLER, mem2reg::promote(input, abi)?.body.into_parts().0);
        let mut ram = stack_ram();
        run_call(&promoted, 0x101b, &mut ram)?;
        assert_eq!(ram.regs[&RAX].low_u64(), home_value);
        assert_eq!(ram.regs[&RDX].low_u64(), 0x22);
    }
    Ok(())
}

#[test]
fn win64_incoming_home_survives_a_call_that_clobbers_outgoing_home() -> Result<(), String> {
    let view = assume_canonical_memory_and_control_targets();
    let mut caller = lift(view, CALLER, concat!(
        "48 89 4c 24 08 ", // mov [rsp+8], rcx (own home at entry SP + 8)
        "57 ",             // push rdi (align for call)
        "48 83 ec 20 ",    // sub rsp, 32
        "48 89 0c 24 ",    // mov [rsp], rcx (outgoing home at entry SP - 40)
        "e8 ed 0f 00 00 ", // call 0x2000 (next IP 0x1013)
        "48 8b 44 24 30 ", // mov rax, [rsp+48] (own home)
        "48 8b 14 24 ",    // mov rdx, [rsp] (outgoing home)
        "48 83 c4 20 5f c3",
    ))?;
    let strict = recover_with_contract(&caller, &WIN64, FrameContract::StrictFlatMemory)?;
    let strict_home = &strict.slots[&(8, Width::B64)];
    assert_eq!((strict_home.kind, strict_home.lifetime), (SlotKind::Incoming, SlotLifetime::Escaping));

    let frame = recover_with_contract(&caller, &WIN64, FrameContract::AbiPrivateLocals)?;
    let home = &frame.slots[&(8, Width::B64)];
    assert_eq!((home.kind, home.lifetime), (SlotKind::Local, SlotLifetime::NonEscaping));
    assert!(frame.scoped.iter().any(|web| web.offset == 8 && !web.has_entry
        && web.writes == home.writes && web.reads == home.reads));
    assert_eq!(frame.slots[&(-40, Width::B64)].lifetime, SlotLifetime::Escaping);
    assert!(!frame.scoped.iter().any(|web| web.offset == -40));

    caller = mem2reg::promote(ir_passes::VerifiedBody::canonical(caller, Provenance::new())?, &WIN64)?.body.into_parts().0;
    let promoted = recover_with_contract(&caller, &WIN64, FrameContract::AbiPrivateLocals)?;
    assert!(!promoted.slots.contains_key(&(8, Width::B64)));
    let callee = lift(view, CALLEE, concat!(
        "b9 00 00 00 00 ",            // mov ecx, 0
        "48 c7 44 24 08 33 00 00 00 ", // mov qword ptr [rsp+8], 0x33
        "c3",
    ))?;
    let mut ram = stack_ram();
    ram.regs.insert(RCX, Bits::from_u64(Width::B64, 0x11));
    ram.regs.insert(RDI, Bits::from_u64(Width::B64, 0x55));
    run_call(&BTreeMap::from([(CALLER, caller), (CALLEE, callee)]), 0x1013, &mut ram)?;
    assert_eq!(ram.regs[&RAX].low_u64(), 0x11);
    assert_eq!(ram.regs[&RDX].low_u64(), 0x33);
    Ok(())
}

#[test]
fn win64_home_entry_load_is_not_replaced_by_a_later_store() -> Result<(), String> {
    let mut body = lift(assume_canonical_memory_and_control_targets(), CALLER, concat!(
        "48 8b 44 24 08 ", // mov rax, [rsp+8] (reads entry memory)
        "48 89 4c 24 08 ", // mov [rsp+8], rcx
        "48 8b 54 24 08 ", // mov rdx, [rsp+8] (reads the stored value)
        "c3",
    ))?;
    let frame = recover_with_contract(&body, &WIN64, FrameContract::AbiPrivateLocals)?;
    let home = &frame.slots[&(8, Width::B64)];
    assert_eq!(home.kind, SlotKind::Local);
    assert!(frame.scoped.iter().any(|web| web.offset == 8 && web.has_entry && web.reads == home.reads[..1]));
    assert!(frame.scoped.iter().any(|web| web.offset == 8 && !web.has_entry && web.reads == home.reads[1..]));
    body = mem2reg::promote(ir_passes::VerifiedBody::canonical(body, Provenance::new())?, &WIN64)?.body.into_parts().0;
    let mut ram = stack_ram();
    ram.bytes[0x90..0x98].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
    ram.regs.insert(RCX, Bits::from_u64(Width::B64, 0x1234));
    assert_eq!(Executable::new(&body)?.start(&[])?.run(&mut ram, 256)?, Exit::IndirectJump(at(0x4000)));
    assert_eq!(ram.regs[&RAX].low_u64(), 0x1122_3344_5566_7788);
    assert_eq!(ram.regs[&RDX].low_u64(), 0x1234);
    Ok(())
}

#[test]
fn abi_home_slot_classification_requires_the_entire_access_inside_home() -> Result<(), String> {
    for (abi, offset, expected) in [
        (&WIN64, 4, SlotKind::Incoming),
        (&WIN64, 8, SlotKind::Local),
        (&WIN64, 32, SlotKind::Local),
        (&WIN64, 36, SlotKind::Incoming),
        (&WIN64, 40, SlotKind::Incoming),
        (&SYSV, 16, SlotKind::Incoming),
    ] {
        let body = lift(assume_canonical_memory_and_control_targets(), CALLER, &format!("48 8b 44 24 {offset:02x} c3"))?;
        let frame = recover_with_contract(&body, abi, FrameContract::AbiPrivateLocals)?;
        assert_eq!(frame.slots[&(offset, Width::B64)].kind, expected);
    }
    Ok(())
}

#[test]
fn win64_home_spill_cannot_survive_published_aliases() -> Result<(), String> {
    for interference in [
        "write_mem[bv64, le, align=1] %other, %home",
        "write_mem[bv64, le, align=1] %other, %home\n\
         %reload: bv64 = read_mem[bv64, le, align=1] %other\n\
         write_mem[bv64, le, align=1] %reload, 0:bv64",
        "%unknown_home: bv64 = add %home, %other\n\
         write_mem[bv64, le, align=1] %other, %unknown_home",
        "write_reg[0, bv64] %home",
    ] {
        let mut body = parse(&format!("fn @spill() -> () {{
          entry:
            %sp: bv64 = read_reg[4, bv64]
            %home: bv64 = add %sp, 16:bv64
            %saved: bv64 = read_reg[3, bv64]
            write_mem[bv64, le, align=1] %home, %saved
            write_reg[3, bv64] 0:bv64
            %other: bv64 = read_reg[2, bv64]
            {interference}
            %restore: bv64 = read_mem[bv64, le, align=1] %home
            write_reg[3, bv64] %restore
            ret
        }}"))?;
        let frame = recover_with_contract(&body, &WIN64, FrameContract::AbiPrivateLocals)?;
        assert_eq!(frame.slots[&(16, Width::B64)].lifetime, SlotLifetime::Escaping, "{interference}");
        assert!(!frame.scoped.iter().any(|web| web.offset == 16), "{interference}");
        assert!(!frame.preserved_registers.contains(&RBX), "{interference}");
        let original = body.clone();
        body = mem2reg::promote(ir_passes::VerifiedBody::canonical(body, Provenance::new())?, &WIN64)?.body.into_parts().0;
        assert_eq!(body, original, "{interference}");
    }
    Ok(())
}

#[test]
fn ordinary_stores_preserve_home_only_under_the_win64_private_contract() -> Result<(), String> {
    for address in ["sub %rcx, 8:bv64", "read_input[1, bv64]", "read_mem[bv64, le, align=8] %rcx"] {
        let body = parse(&format!("fn @spill() -> () {{
        entry:
            %sp: bv64 = read_reg[4, bv64]
            %home: bv64 = add %sp, 32:bv64
            %saved: bv64 = read_reg[3, bv64]
            write_mem[bv64, le, align=8] %home, %saved
            write_reg[3, bv64] 0:bv64
            %rcx: bv64 = read_reg[1, bv64]
            %address: bv64 = {address}
            write_mem[bv64, le, align=1] %address, 0:bv64
            %restored: bv64 = read_mem[bv64, le, align=8] %home
            write_reg[3, bv64] %restored
            ret
        }}"))?;
        for (abi, contract, private) in [
            (&WIN64, FrameContract::AbiPrivateLocals, true),
            (&WIN64, FrameContract::StrictFlatMemory, false),
            (&SYSV, FrameContract::AbiPrivateLocals, false),
        ] {
            let frame = recover_with_contract(&body, abi, contract)?;
            assert_eq!(frame.slots[&(32, Width::B64)].lifetime,
                if private { SlotLifetime::NonEscaping } else { SlotLifetime::Escaping }, "{address}");
        }
    }
    Ok(())
}

#[test]
fn win64_call_preserves_xmm6_but_not_volatile_xmm_lanes() -> Result<(), String> {
    let caller = lift(X86, CALLER, concat!(
        "48 83 ec 28 ",    // sub rsp, 0x28
        "e8 f7 0f 00 00 ", // call 0x2000 (next IP 0x1009)
        "0f 28 c6 ",       // movaps xmm0, xmm6
        "48 83 c4 28 c3",  // add rsp, 0x28; ret
    ))?;
    let fs = BTreeMap::from([(CALLER, caller), (CALLEE, lift(X86, CALLEE, XMM_SPILLS)?)]);
    let analysis = analyze(&fs, &WIN64)?;
    assert!(analysis.calls.values().any(|call| call.target == Some(CALLEE)));
    for entry in [CALLER, CALLEE] {
        assert!(analysis.preserves_at_call(entry, XMM6), "XMM6 at {entry:?}");
        for reg in XMM0.0..XMM6.0 {
            assert!(!analysis.preserves_at_call(entry, RegId(reg)), "XMM{}", reg - XMM0.0);
        }
    }

    let mut ram = stack_ram();
    for reg in XMM0.0..=XMM7.0 {
        ram.regs.insert(RegId(reg), Bits::from_le_bytes(XMM_WIDTH, &[reg as u8; 16]));
    }
    let incoming = ram.regs[&XMM6].clone();
    run_call(&fs, 0x1009, &mut ram)?;
    assert_eq!(ram.regs[&XMM6], incoming);
    assert_eq!(ram.regs[&XMM0], incoming);
    Ok(())
}

#[test]
fn win64_home_spills_survive_subcalls_and_unrelated_lower_local_loans() -> Result<(), String> {
    let view = assume_canonical_memory_and_control_targets();
    // Non-leaf function saving rbx in Win64 home space (+0x10), pushing rdi (-0x08),
    // passing a lower local (-0x28) to a call, and returning.
    let f = lift(view, CALLER, concat!(
        "48 89 5c 24 10 ",    // mov [rsp+0x10], rbx      (entry_sp + 0x10)
        "57 ",                // push rdi                 (entry_sp - 0x08)
        "48 83 ec 40 ",       // sub rsp, 0x40            (rsp = entry_sp - 0x48)
        "48 8d 4c 24 20 ",    // lea rcx, [rsp+0x20]      (entry_sp - 0x28, lower local)
        "bb 09 00 00 00 ",    // mov ebx, 9
        "bf 0b 00 00 00 ",    // mov edi, 11
        "e8 e2 0f 00 00 ",    // call 0x2000
        "48 8b 5c 24 58 ",    // mov rbx, [rsp+0x58]      (entry_sp + 0x10)
        "48 83 c4 40 ",       // add rsp, 0x40
        "5f c3",              // pop rdi; ret
    ))?;
    let leaf = lift(view, CALLEE, "c3")?;
    let fs = BTreeMap::from([(CALLER, f), (CALLEE, leaf)]);
    let analysis = analyze(&fs, &WIN64)?;
    let frame = &analysis.frames[&CALLER];
    assert_eq!(frame.machine_returns.len(), 1);
    assert!(frame.preserved_registers.contains(&RBX) && frame.preserved_registers.contains(&RDI), "{frame:?}");
    let effects = &summarize(&fs, &analysis, &WIN64)?[&CALLER];
    assert!(!effects.register_inputs.contains(&RBX) && !effects.register_inputs.contains(&RDI),
        "home-space callee-saved save must not appear as a function input: {:?}", effects.register_inputs);

    // A home pointer exposes the spill, including when it names a preceding
    // home word rather than the spill itself. An unbounded pointer does too.
    for (address, return_intact) in [
        ("48 8d 4c 24 30", true), // lea rcx, [rsp+0x30] (entry SP + 8)
        ("48 8d 4c 24 38", true), // lea rcx, [rsp+0x38] (entry SP + 16)
        ("48 8d 4c 14 38", false), // lea rcx, [rsp+rdx+0x38]
    ] {
        let home_arg = lift(view, CALLER, &format!(concat!(
            "48 89 5c 24 10 ", // mov [rsp+0x10], rbx
            "57 ",             // push rdi
            "48 83 ec 20 ",    // sub rsp, 0x20 (rsp = entry SP - 0x28)
            "{} ",
            "e8 ec 0f 00 00 ", // call 0x2000
            "48 8b 5c 24 38 ", // mov rbx, [rsp+0x38]
            "48 83 c4 20 ",    // add rsp, 0x20
            "5f c3",           // pop rdi; ret
        ), address))?;
        let home_frame = recover_with_contract(&home_arg, &WIN64, FrameContract::AbiPrivateLocals)?;
        assert_eq!(home_frame.machine_returns.len(), usize::from(return_intact));
        assert_eq!(home_frame.preserved_registers.contains(&RDI), return_intact);
        assert_eq!(home_frame.slots[&(16, Width::B64)].lifetime, SlotLifetime::Escaping);
        assert!(!home_frame.scoped.iter().any(|web| web.offset == 16));
        assert!(!home_frame.preserved_registers.contains(&RBX));
    }
    Ok(())
}

#[test]
fn win64_gs_stack_canary_xor_cancels_and_rejects_unsound_mutants() -> Result<(), String> {
    let view = assume_canonical_memory_and_control_targets();
    // Prologue: rax = [rdx]; rax ^= rsp; [rsp+0x30] = rax; Body: call(&[rsp+0x20]);
    // Epilogue: rcx = [rsp+0x30]; rcx ^= rsp; call __security_check_cookie; ret.
    let gs = concat!(
        "48 89 5c 24 10 ",    // mov [rsp+0x10], rbx         (home spill +0x10)
        "57 ",                // push rdi                    (local spill -0x08)
        "48 83 ec 40 ",       // sub rsp, 0x40               (rsp = entry_sp - 0x48)
        "48 8b 02 ",          // mov rax, [rdx]              (non-stack cookie)
        "48 33 c4 ",          // xor rax, rsp                (cookie ^ (entry_sp - 0x48))
        "48 89 44 24 30 ",    // mov [rsp+0x30], rax         (canary at entry_sp - 0x18)
        "48 8d 4c 24 20 ",    // lea rcx, [rsp+0x20]         (lower local at entry_sp - 0x28 < -0x18)
        "e8 d5 0f 00 00 ",    // call 0x2000
        "48 8b 4c 24 30 ",    // mov rcx, [rsp+0x30]         (reload canary)
        "48 33 cc ",          // xor rcx, rsp                (cancel stack address)
        "e8 c8 0f 00 00 ",    // call 0x2000                 (__security_check_cookie)
        "48 8b 5c 24 58 ",    // mov rbx, [rsp+0x58]
        "48 83 c4 40 ",       // add rsp, 0x40
        "5f c3",              // pop rdi; ret
    );
    let f = lift(view, CALLER, gs)?;
    let frame = recover_with_contract(&f, &WIN64, FrameContract::AbiPrivateLocals)?;
    assert_eq!(frame.machine_returns.len(), 1, "{frame:?}");
    assert!(frame.preserved_registers.contains(&RBX) && frame.preserved_registers.contains(&RDI));
    // Canary slot itself must remain Escaping so mem2reg never folds away the cookie check.
    assert_eq!(frame.slots[&(-0x18, Width::B64)].lifetime, SlotLifetime::Escaping);

    // Mutant 1:StrictFlatMemory must reject canary isolation.
    let strict = recover_with_contract(&f, &WIN64, FrameContract::StrictFlatMemory)?;
    assert!(strict.machine_returns.is_empty());

    // Mutant 2: epilogue omits `xor rcx, rsp` (90 90 90 = nop; nop; nop), leaking `cookie ^ rsp` to call.
    let raw_leak = lift(view, CALLER, &gs.replace("48 33 cc ", "90 90 90 "))?;
    assert!(recover_with_contract(&raw_leak, &WIN64, FrameContract::AbiPrivateLocals)?.machine_returns.is_empty());

    // Mutant 3: epilogue XORs with a shifted SP (`lea rax, [rsp+8]; xor rcx, rax`), failing cancellation.
    let wrong_key = lift(view, CALLER, &gs.replace("48 33 cc ", "48 8d 44 24 08 48 33 c8 "))?;
    assert!(recover_with_contract(&wrong_key, &WIN64, FrameContract::AbiPrivateLocals)?.machine_returns.is_empty());

    // Mutant 4: body passes `&[rsp+0x30]` (the canary slot itself) to the first call.
    let aliased_canary = lift(view, CALLER, &gs.replace("48 8d 4c 24 20 ", "48 8d 4c 24 30 "))?;
    assert!(recover_with_contract(&aliased_canary, &WIN64, FrameContract::AbiPrivateLocals)?.machine_returns.is_empty());

    // A lower loan cannot isolate a canary interleaved with ordinary locals.
    let interleaved = lift(view, CALLER, &gs.replace("48 8d 4c 24 20 ", concat!(
        "48 c7 44 24 38 07 00 00 00 ", // mov qword ptr [rsp+0x38], 7 (local at -0x10)
        "48 8d 4c 24 20 ",
    )))?;
    assert!(recover_with_contract(&interleaved, &WIN64, FrameContract::AbiPrivateLocals)?.machine_returns.is_empty());
    Ok(())
}

#[test]
fn win64_gs_accepts_a_late_xmm_spill_only_if_every_path_keeps_the_entry_value() -> Result<(), String> {
    let view = assume_canonical_memory_and_control_targets();
    let gs = concat!(
        "57 ",                 // push rdi
        "48 83 ec 60 ",        // sub rsp, 0x60 (rsp = entry_sp - 0x68)
        "48 8b 02 48 33 c4 ",  // mov rax, [rdx]; xor rax, rsp
        "48 89 44 24 40 ",     // mov [rsp+0x40], rax (canary at -0x28)
        "e8 00 10 00 00 ",     // opaque call preserves xmm6 under Win64
        "45 85 c0 74 17 ",     // test r8d, r8d; jz past the conditional spill
        "45 85 c9 74 04 ",     // test r9d, r9d; jz the movaps save
        "90 90 90 90 ",        // mutant clobbers xmm6 on only this predecessor
        "0f 29 74 24 50 ",     // movaps [rsp+0x50], xmm6 (late spill at -0x18)
        "66 0f ef f6 ",        // pxor xmm6, xmm6
        "0f 28 74 24 50 ",     // movaps xmm6, [rsp+0x50]
        "48 8d 4c 24 30 ",     // lea rcx, [rsp+0x30] (lower local at -0x38)
        "e8 00 10 00 00 ",     // opaque call borrows the lower local
        "48 8b 4c 24 40 ",     // mov rcx, [rsp+0x40]
        "48 33 cc ",           // xor rcx, rsp
        "e8 00 10 00 00 ",     // security check
        "48 83 c4 60 5f c3",   // add rsp, 0x60; pop rdi; ret
    );
    let f = lift(view, CALLER, gs)?;
    let frame = recover_with_contract(&f, &WIN64, FrameContract::AbiPrivateLocals)?;
    assert_eq!(frame.machine_returns.len(), 1, "{frame:?}");
    // The late spill only certifies the frame layout; it gets no private web.
    assert_eq!(frame.slots[&(-0x18, XMM_WIDTH)].lifetime, SlotLifetime::Escaping);
    let clobbered = lift(view, CALLER, &gs.replace("90 90 90 90 ", "66 0f ef f6 "))?;
    assert!(recover_with_contract(&clobbered, &WIN64, FrameContract::AbiPrivateLocals)?.machine_returns.is_empty());
    Ok(())
}

#[test]
fn canary_reload_requires_a_prior_store_with_the_same_byte_order() -> Result<(), String> {
    let read = "%c: bv64 = read_mem[bv64, le, align=8] %slot";
    let swapped_read = read.replace(", le,", ", be,");
    let mix = "%x: bv64 = xor %c, %sp";
    let store = "write_mem[bv64, le, align=8] %slot, %encoded";
    for (name, body, lifetime) in [
        ("self-feeding pre-store read",
            format!("{read}\n{mix}\nwrite_mem[bv64, le, align=8] %slot, %x"),
            SlotLifetime::Escaping),
        ("pre-store read with an independent cookie",
            format!("{read}\n{store}\n{mix}"),
            SlotLifetime::Escaping),
        ("opposite-endian reload",
            format!("{store}\n{swapped_read}\n{mix}"),
            SlotLifetime::Escaping),
        ("opposite-endian raw escape",
            format!("{store}\n{}", swapped_read.replace("%c:", "%x:")),
            SlotLifetime::Escaping),
        ("matching reload",
            format!("{store}\n{read}\n{mix}"),
            SlotLifetime::NonEscaping),
    ] {
        let f = parse(&format!("fn @cookie(%cookie: bv64) -> () {{
            entry:
                %sp: bv64 = read_reg[4, bv64]
                %local: bv64 = sub %sp, 40:bv64
                %slot: bv64 = sub %sp, 24:bv64
                write_mem[bv64, le, align=8] %local, 7:bv64
                %encoded: bv64 = xor %cookie, %sp
                {body}
                write_reg[1, bv64] %x
                call 0:bv32, 0x2000:bv64, done
            done:
                ret
        }}"))?;
        let frame = recover_with_contract(&f, &WIN64, FrameContract::AbiPrivateLocals)?;
        assert_eq!(frame.slots[&(-40, Width::B64)].lifetime, lifetime, "{name}");
    }
    Ok(())
}

const REALIGNED_START: &str = "55 48 89 e5 ";
const REALIGNED_ALLOC: &str = "48 83 e4 e0 48 83 ec 40 ";
const REALIGNED_BODY: &str = concat!(
    "48 89 5c 24 30 ",        // save rbx at aligned SP - 16
    "bb 01 00 00 00 ",       // clobber rbx
    "48 c7 44 24 38 2a 00 00 00 ", // local at aligned SP - 8
    "48 8b 44 24 38 ",        // read local into rax
    "48 8b 5c 24 30 ",        // restore rbx
);
const REALIGNED_EXIT: &str = "48 89 ec 5d c3";
const RBP: RegId = RegId(5);

#[test]
fn x86_realigned_locals_and_entry_spills_stay_disjoint() -> Result<(), String> {
    use ir_analysis::effects::{RegionBase, Stride};
    use ir_analysis::frame::RealignedAnchor;
    for (abi, exit, home) in [
        (&WIN64, REALIGNED_EXIT, "48 89 75 10 be 01 00 00 00 48 8b 75 10 "),
        (&arch_common::abi::SYSV, "c9 c3", ""), // leave; ret
    ] {
        // Aligned SSE store/load occupy their own 16-byte slot at aligned SP - 32.
        let hex = format!("{REALIGNED_START}{home}{REALIGNED_ALLOC}0f 29 44 24 20 0f 28 44 24 20 {REALIGNED_BODY}{exit}");
        let f = lift(assume_canonical_memory_and_control_targets(), CALLEE, &hex)?;
        let fs = BTreeMap::from([(CALLEE, f)]);
        let analysis = analyze(&fs, abi)?;
        let frame = &analysis.frames[&CALLEE];
        let anchor = RealignedAnchor { entry_offset: -8, alignment: 32 };
        assert_eq!(frame.realigned_anchor(), Some(anchor), "{}: {}", abi.name, fs[&CALLEE]);
        assert_eq!(frame.machine_returns.len(), 1);
        let key = (-8, Width::B64);
        assert_eq!(frame.slots[&key].lifetime, SlotLifetime::NonEscaping);
        assert_eq!(frame.realigned_slots[&key].lifetime, SlotLifetime::NonEscaping);
        assert_eq!(frame.realigned_slots[&(-32, XMM_WIDTH)].lifetime, SlotLifetime::NonEscaping);
        assert!(frame.scoped.iter().any(|web| web.offset == key.0 && web.realigned == Some(anchor)
            && !web.has_entry && web.reads.len() == 1 && web.writes.len() == 1));
        let effects = summarize(&fs, &analysis, abi)?;
        let effects = &effects[&CALLEE];
        for reg in [RBP, RBX].into_iter().chain((abi.call_stack_home != 0).then_some(RSI)) {
            assert!(analysis.preserves_at_call(CALLEE, reg), "{reg:?}: {}", fs[&CALLEE]);
            assert!(!effects.register_inputs.contains(&reg), "save-only register counted as input: {reg:?}");
        }
        assert!(!effects.unresolved_indirect && !effects.unknown_memory_read && !effects.unknown_memory_write, "{effects:?}");
        assert!(effects.memory_writes.iter().any(|region| region.base == RegionBase::Stack && region.offset == -40
            && region.stride == Some(Stride { step: 8, index_bounds: Some((0, 3)) })), "{effects:?}");
        let strict = recover_with_contract(&fs[&CALLEE], abi, FrameContract::StrictFlatMemory)?;
        assert!(strict.realigned_slots.is_empty() && strict.machine_returns.is_empty());
    }
    Ok(())
}

#[test]
fn x86_realigned_locals_fail_closed_on_unproved_frames() -> Result<(), String> {
    for (label, alloc, body_end, exit) in [
        ("clobbered frame pointer", REALIGNED_ALLOC, "31 ed ", REALIGNED_EXIT),
        ("no stack restore", REALIGNED_ALLOC, "", "5d c3"),
        ("nonconstant mask", "48 21 cc 48 83 ec 40 ", "", REALIGNED_EXIT),
        ("non-power-of-two mask", "48 83 e4 d0 48 83 ec 40 ", "", REALIGNED_EXIT),
        ("leaked realigned pointer", REALIGNED_ALLOC, "48 8d 44 24 38 ", REALIGNED_EXIT),
        ("realigned slot crosses zero", REALIGNED_ALLOC, "48 89 44 24 3c ", REALIGNED_EXIT),
        ("entry-relative access below the partition", REALIGNED_ALLOC, "48 89 45 f8 ", REALIGNED_EXIT),
    ] {
        let hex = format!("{REALIGNED_START}{alloc}{REALIGNED_BODY}{body_end}{exit}");
        let f = lift(assume_canonical_memory_and_control_targets(), CALLEE, &hex)?;
        for abi in [&WIN64, &arch_common::abi::SYSV] {
            let frame = recover_with_contract(&f, abi, FrameContract::AbiPrivateLocals)?;
            assert!(frame.realigned_anchor().is_none() && frame.realigned_slots.is_empty()
                && frame.machine_returns.is_empty() && !frame.preserved_registers.contains(&RBP),
                "{label} under {}: {frame:?}", abi.name);
            assert!(frame.scoped.iter().all(|web| web.realigned.is_none()));
        }
    }
    Ok(())
}

#[test]
fn x86_realigned_call_home_space_is_not_a_private_local() -> Result<(), String> {
    let hex = format!("{REALIGNED_START}{REALIGNED_ALLOC}\
        48 89 44 24 18 48 89 44 24 38 e8 00 10 00 00 \
        48 8b 44 24 18 48 03 44 24 38 {REALIGNED_EXIT}");
    let f = lift(assume_canonical_memory_and_control_targets(), CALLEE, &hex)?;
    for (abi, low) in [(&WIN64, SlotLifetime::Escaping), (&arch_common::abi::SYSV, SlotLifetime::NonEscaping)] {
        let frame = recover_with_contract(&f, abi, FrameContract::AbiPrivateLocals)?;
        assert_eq!(frame.machine_returns.len(), 1, "{}: {f}", abi.name);
        assert_eq!(frame.realigned_slots[&(-40, Width::B64)].lifetime, low, "{}", abi.name);
        assert_eq!(frame.realigned_slots[&(-8, Width::B64)].lifetime, SlotLifetime::NonEscaping, "{}", abi.name);
    }
    Ok(())
}
