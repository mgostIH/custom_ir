use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::{Gba, bus::GbaBus};
use ir_analysis::value::{analyze, analyze_with_entry_stack_alignment, optimize_with_rule_packs};
use ir_core::{
    ast::{Binary, Bits, BlockId, Function, Op, Operand, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_eval::{Executable, memory::Ram};
use ir_passes::{
    canonical_body,
    saturate::{KnownBits, RulePacks, saturate_with_packs},
    simplify::simplify,
};

#[test]
fn stack_slot_arithmetic_only_inherits_alignment_from_entry_sp() -> Result<(), String> {
    let f = parse("fn @slot(%sp: bv32) -> (bv32, bv32, bv32) {
        entry:
            %other: bv32 = read_reg[0, bv32]
            write_reg[0, bv32] %sp
            %initial: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %initial, 12:bv32
            write_reg[13, bv32] %sp
            %replacement: bv32 = read_reg[13, bv32]
            ret %other, %slot, %replacement
    }")?;
    let insts = &f.blocks[0].insts;
    let [other, initial, slot, replacement] = [0, 2, 3, 5].map(|i| insts[i].results[0].id);

    let analysis = analyze_with_entry_stack_alignment(&f, &AAPCS)?;
    let param = Operand::Value(f.params[0].id);
    assert_eq!(analysis.operand(BlockId(0), &param).and_then(|v| v.known_bits()), Some((0, 0)));
    let known = analysis.definition_known_bits();
    assert_eq!(known[&initial], KnownBits { zero: 7, one: 0 });
    assert_eq!(known[&slot], KnownBits { zero: 3, one: 4 });
    for id in [other, f.params[0].id, replacement] {
        assert!(!known.contains_key(&id));
    }
    assert!(analyze(&f)?.definition_known_bits().is_empty());
    Ok(())
}

#[test]
fn amd64_call_push_sets_bit_three_at_entry_only() -> Result<(), String> {
    let f = parse("fn @stack(%new: bv64) -> (bv64, bv64, bv64) {
        entry:
            %initial: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %initial, 8:bv64
            write_reg[4, bv64] %new
            %replacement: bv64 = read_reg[4, bv64]
            ret %initial, %slot, %replacement
    }")?;
    let [initial, slot, replacement] = [0, 1, 3].map(|i| f.blocks[0].insts[i].results[0].id);
    for abi in [&arch_common::abi::SYSV, &arch_common::abi::WIN64] {
        let known = analyze_with_entry_stack_alignment(&f, abi)?.definition_known_bits();
        assert_eq!(known[&initial], KnownBits { zero: 7, one: 8 });
        assert_eq!(known[&slot], KnownBits { zero: 15, one: 0 });
        assert!(!known.contains_key(&replacement));
    }
    Ok(())
}

#[test]
fn calls_and_opaque_events_discard_entry_sp() -> Result<(), String> {
    for (transfer, preserves_sp) in [
        ("jump next", true),
        ("barrier[fence]\n jump next", false),
        ("call 0:bv32, 8192:bv32, next", false),
    ] {
        let f = parse(&format!("fn @continuation() -> (bv32) {{
            entry:
                {transfer}
            next:
                %sp: bv32 = read_reg[13, bv32]
                ret %sp
        }}"))?;
        let id = f.blocks[1].insts[0].results[0].id;
        let facts = analyze_with_entry_stack_alignment(&f, &AAPCS)?.definition_known_bits();
        assert_eq!(facts.get(&id).copied(), preserves_sp.then_some(KnownBits { zero: 7, one: 0 }));
    }
    Ok(())
}

#[test]
fn reentry_after_a_stack_write_can_take_a_misaligned_path() -> Result<(), String> {
    let f = parse("fn @reentry(%changed: bv32) -> (bv32) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %low: bv32 = and %sp, 3:bv32
            %aligned: bv1 = eq %low, 0:bv32
            br_if %aligned, again, exit
        again:
            write_reg[13, bv32] %changed
            jump entry
        exit:
            ret %low
    }")?;
    let insts = &f.blocks[0].insts;
    let [sp, low, aligned] = [0, 1, 2].map(|i| insts[i].results[0].id);
    let analysis = analyze_with_entry_stack_alignment(&f, &AAPCS)?;
    let facts = analysis.definition_known_bits();
    assert!(analysis.reachable(BlockId(2)));
    assert!(!facts.contains_key(&sp));
    assert!(!facts.contains_key(&aligned));
    assert_eq!(facts[&low], KnownBits { zero: 0xffff_fffc, one: 0 });
    Ok(())
}

#[test]
fn gba_stack_word_rotation_requires_the_opt_in_entry_alignment() -> Result<(), String> {
    // Thumb LDR r0,[sp,#4]. The original effective address is still passed to the GBA bus.
    let l0 = Gba.lift(Window {
        address: Address { context: THUMB, pc: 0x0800_0000 },
        bytes: &0x9801u16.to_le_bytes(),
    })?.function;
    let canonical = canonical_body(&l0, &ir_passes::CANONICAL)?;
    let insts = canonical.blocks.iter().flat_map(|b| &b.insts);
    let rotate = insts.clone().find(|i| i.op == Op::Binary(Binary::Ror)).ok_or("missing lossless rotate")?;
    let read = insts.clone().find(|i| matches!(i.op, Op::ReadMem(_))).ok_or("missing load")?;
    let (Operand::Value(address), Operand::Value(count)) = (&read.args[0], &rotate.args[1]) else {
        return Err("expected a dynamic address and rotate count".into());
    };
    let lossless_facts = analyze(&canonical)?.definition_known_bits();
    assert!(!lossless_facts.get(count).is_some_and(|bits| bits.zero == u64::from(u32::MAX)));
    let aligned_facts = analyze_with_entry_stack_alignment(&canonical, &AAPCS)?.definition_known_bits();
    assert_eq!(aligned_facts[address], KnownBits { zero: 3, one: 4 });
    assert_eq!(aligned_facts[count], KnownBits { zero: u64::from(u32::MAX), one: 0 });

    let packs = RulePacks::for_gba();
    let lossless = optimize_with_rule_packs(canonical.clone(), packs)?;
    let mut aligned = canonical;
    saturate_with_packs(&mut aligned, &aligned_facts, packs)?;
    simplify(&mut aligned)?;
    let has_rotate = |f: &Function| {
        f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Binary(Binary::Ror))
    };
    assert!(has_rotate(&lossless));
    assert!(!has_rotate(&aligned));

    let base = 0x0200_0000;
    let word = 0x4433_2211u32;
    let run = |f: &Function, sp: u64| -> Result<u64, String> {
        let mut bus = GbaBus { inner: Ram {
            base,
            bytes: [0; 4].into_iter().chain(word.to_le_bytes()).collect(),
            regs: [(AAPCS.stack_pointer, Bits::from_u64(Width::B32, sp))].into(),
        } };
        Executable::new(f)?.start(&[])?.run(&mut bus, 64)?;
        Ok(bus.inner.regs[&RegId(0)].low_u64())
    };
    assert_eq!(run(&aligned, base)?, u64::from(word));
    for misalignment in 0..4 {
        assert_eq!(run(&lossless, base + misalignment)?, u64::from(word.rotate_right(misalignment as u32 * 8)));
    }
    Ok(())
}
