use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use ir_analysis::{Tag, analyze, analyze_bounded, view::link_calls};
use ir_core::{ast::*, provenance::Address, text::parse};
use std::collections::BTreeMap;
fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}
fn linked(pc: u64, words: &[u32]) -> Result<Function, String> {
    let mut units = BTreeMap::new();
    for (n, &word) in words.iter().enumerate() {
        let address = at(pc + n as u64 * 4);
        let unit = Gba.lift(Window {
            address,
            bytes: &word.to_le_bytes(),
        })?;
        units.insert(address, unit);
    }
    link_calls(at(pc), units, &AAPCS)
}
#[test]
fn different_callers_can_instantiate_one_register_identity_differently() -> Result<(), String> {
    let callee = linked(0x2000, &[0xe1a00001, 0xe12fff1e])?; // mov r0,r1; bx lr
    let make = |pc: u32, op| {
        let off = (0x2000i32 - (pc + 4 + 8) as i32) >> 2;
        linked(
            pc.into(),
            &[
                0xe1a0400e,
                0xeb000000 | (off as u32 & 0xffffff),
                op,
                0xe12fff14,
            ],
        )
    };
    let ptr = make(0x1000, 0xe5d00003)?; // ldrb r0,[r0,#3]
    let integer = make(0x3000, 0xe2200001)?; // eor r0,r0,#1
    let fs = BTreeMap::from([
        (at(0x1000), ptr),
        (at(0x2000), callee),
        (at(0x3000), integer),
    ]);
    let result = analyze(&fs, &AAPCS)?;
    let evidence = |pc| &result.types[result.signatures[&at(pc)].inputs[&RegId(1)].0].tags;
    assert!(evidence(0x1000).contains(&Tag::Pointer));
    assert!(evidence(0x3000).contains(&Tag::Integer));
    assert!(!evidence(0x3000).contains(&Tag::Pointer));
    assert!(!evidence(0x2000).contains(&Tag::Pointer));
    assert_eq!(result.calls.len(), 2);
    for site in result.calls.values() {
        assert_eq!(site.target, Some(at(0x2000)));
    }
    Ok(())
}
#[test]
fn recursive_calls_terminate_without_collapsing_unrelated_roots() -> Result<(), String> {
    let f = parse(
        "fn @self() -> () {\n bb0:\n %a: bv32 = read_reg[0, bv32]\n %c: bv1 = eq %a, 0:bv32\n br_if %c, done, again\n again:\n call 0:bv32, 4096:bv32, done\n done:\n ret\n }",
    )?;
    let fs = BTreeMap::from([(at(4096), f)]);
    let r = analyze_bounded(&fs, &AAPCS, 100)?;
    assert_eq!(r.calls.len(), 1);
    assert!(analyze_bounded(&fs, &AAPCS, 1).is_err());
    Ok(())
}

#[test]
fn recursive_partial_definition_only_requires_an_input_if_read() -> Result<(), String> {
    for read in [true, false] {
        let body = format!("fn @partial() -> () {{
            entry: %c: bv1 = read_reg[3, bv1]
                br_if %c, done, again
            again: write_reg[3, bv1] 1:bv1
                call 0:bv32, 4096:bv32, after
            after: {}
                write_reg[0, bv32] 7:bv32
                jump done
            done: ret
        }}", if read { "%before: bv32 = read_reg[0, bv32]" } else { "" });
        let r = analyze(&BTreeMap::from([(at(4096), parse(&body)?)]), &AAPCS)?;
        assert_eq!(r.signatures[&at(4096)].inputs.contains_key(&RegId(0)), read);
        assert!(r.signatures[&at(4096)].outputs.contains_key(&RegId(0)));
    }
    Ok(())
}

#[test]
fn recursive_return_through_defining_base_case_does_not_forward_entry() -> Result<(), String> {
    let rec = parse("fn @rec() -> () {
        entry: %c: bv1 = read_reg[3,bv1]
            br_if %c, done, again
        again: write_reg[3,bv1] 1:bv1
            call 0:bv32, 4096:bv32, end
        done: write_reg[0,bv32] 7:bv32
            jump end
        end: ret
    }")?;
    let caller = parse("fn @caller() -> () {
        entry: call 0:bv32, 4096:bv32, after
        after: %used: bv32 = read_reg[0,bv32]
            ret
    }")?;
    let r = analyze(&BTreeMap::from([(at(4096),rec), (at(8192),caller)]), &AAPCS)?;
    assert!(!r.signatures[&at(8192)].inputs.contains_key(&RegId(0)));
    Ok(())
}

#[test]
fn recursive_overwrites_stabilize_before_input_propagation() -> Result<(), String> {
    let body = |next, ops| parse(&format!("fn @member() -> () {{
        entry: call 0:bv32, {next}:bv32, after
        after: {ops}
            ret
    }}"));
    let functions = BTreeMap::from([
        (at(4096), body(8192, "%x: bv32 = read_reg[0, bv32]")?),
        (at(8192), body(12288, "write_reg[0, bv32] 7:bv32")?),
        (at(12288), body(4096, "")?),
    ]);
    let r = analyze(&functions, &AAPCS)?;
    assert!(r.signatures.values().all(|s| !s.inputs.contains_key(&RegId(0))));
    Ok(())
}
#[test]
fn thumb_bundle_reports_call_but_standalone_suffix_does_not() -> Result<(), String> {
    let address = Address {
        context: THUMB,
        pc: 0xffff_fffe,
    };
    let bytes = [0, 0xf0, 0, 0xf8];
    let pair = Gba.lift(Window {
        address,
        bytes: &bytes,
    })?;
    let call = pair.exits.direct_call().ok_or("missing Thumb BL")?;
    assert_eq!(call.block, BlockId(0));
    assert_eq!(call.target, Address { pc: 2, ..address });
    assert_eq!(call.resume, call.target);
    let view = link_calls(address, BTreeMap::from([(address, pair)]), &AAPCS)?;
    assert!(matches!(&view.blocks[0].term, Term::Call { .. }));
    let head = Gba.lift(Window {
        address,
        bytes: &bytes[..2],
    })?;
    assert!(head.exits.call_site().is_none());
    let tail = Gba.lift(Window {
        address: Address { pc: 0, ..address },
        bytes: &bytes[2..],
    })?;
    assert!(tail.exits.call_site().is_none());
    Ok(())
}

#[test]
fn attaching_a_guarded_call_consumes_only_the_taken_exit() -> Result<(), String> {
    let mut unit = Gba.lift(Window {
        address: at(0x1000),
        bytes: &0x0b00_0002u32.to_le_bytes(), // bleq 0x1010
    })?;
    let (taken, _) = unit.exits.call_site().ok_or("missing conditional call")?;
    let Term::BranchIf { no, .. } = &unit.function.blocks[0].term else {
        return Err("missing predicate".into());
    };
    let untaken = no.block;
    let resume = ir_analysis::view::attach_call(&mut unit, Width::B32)?.ok_or("missing resume")?;
    assert!(matches!(&unit.function.blocks[taken.0 as usize].term,
        Term::Call { continuation, .. } if continuation.block == resume));
    assert!(unit.exits.is_fallthrough(untaken));
    assert!(unit.exits.call_site().is_none());
    assert_eq!(ir_analysis::view::attach_call(&mut unit, Width::B32)?, None);
    Ok(())
}

#[test]
fn conditional_arm_bl_is_only_a_call_on_the_taken_path() -> Result<(), String> {
    let address = at(0x1000);
    let unit = Gba.lift(Window {
        address,
        bytes: &0x0b00_0002u32.to_le_bytes(), // bleq 0x1010
    })?;
    let call = unit.exits.direct_call().ok_or("missing conditional ARM BL")?;
    let Term::BranchIf { yes, no, .. } = &unit.function.blocks[0].term else {
        return Err("missing ARM predicate".into());
    };
    assert_eq!(call.block, yes.block);
    assert_ne!(call.block, no.block);
    assert_eq!(call.target, at(0x1010));
    assert_eq!(call.resume, at(0x1004));

    let view = link_calls(address, BTreeMap::from([(address, unit)]), &AAPCS)?;
    let Term::BranchIf { yes, no, .. } = &view.blocks[0].term else {
        return Err("analysis lost the ARM predicate".into());
    };
    let word = |n| Operand::Imm(Bits::from_u64(Width::B32, n));
    let fallthrough = Term::IndirectJump {
        context: word(ARM.0.into()),
        target: word(call.resume.pc),
    };
    assert_eq!(view.blocks[no.block.0 as usize].term, fallthrough);
    let Term::Call {
        context,
        target,
        continuation,
    } = &view.blocks[yes.block.0 as usize].term
    else {
        return Err("taken ARM branch is not a call".into());
    };
    assert_eq!(*context, word(ARM.0.into()));
    assert_eq!(*target, word(call.target.pc));
    assert_eq!(view.blocks[continuation.block.0 as usize].term, fallthrough);
    Ok(())
}
