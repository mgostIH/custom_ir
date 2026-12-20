use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

use arch_common::{Lifter, Window};
use arch_common::registers::gba::ARM;
use arch_gba::Gba;
use arch_common::registers::x86::LONG;
use arch_x86::X86;
use ir_core::{ast::*, provenance::Address, text::parse, verify::verify};
use ir_eval::{Executable, Exit, memory::Ram};
use ir_passes::{
    canonical_body, cfg,
    saturate::{
        KnownBits, RULES, RulePacks, registry, saturate, saturate_profiled, saturate_with_facts,
        saturate_with_facts_profiled, saturate_with_packs, saturate_with_packs_profiled,
    },
};

fn assert_parity<const N: usize>(
    before: &Function,
    after: &Function,
    inputs: impl IntoIterator<Item = [Bits; N]>,
) -> Result<(), String> {
    let original = Executable::new(before)?;
    let saturated = Executable::new(after)?;
    for input in inputs {
        let expected = original.start(&input)?.run(&mut Ram::default(), 1000)?;
        let actual = saturated.start(&input)?.run(&mut Ram::default(), 1000)?;
        assert_eq!(expected, actual, "{input:?}");
    }
    Ok(())
}

fn compare(source: &str) -> Result<(Function, Function), String> {
    let before = parse(source)?;
    verify(&before)?;
    let mut after = before.clone();
    saturate(&mut after)?;
    verify(&after)?;
    let mut repeat = before.clone();
    saturate(&mut repeat)?;
    assert_eq!(after, repeat, "egglog extraction must be deterministic");
    Ok((before, after))
}

#[test]
fn word_shift_pairs_extract_the_low_byte_or_halfword() -> Result<(), String> {
    for shift in [16, 24] {
        let (original, simplified) = compare(&format!("fn @narrow(%x: bv32) -> bv32 {{
            entry: %left: bv32 = shl %x, {shift}:bv32
                %low: bv32 = lshr %left, {shift}:bv32
                ret %low
        }}"))?;
        assert!(simplified.blocks[0].insts.iter().any(|i| i.op == Op::Binary(Binary::And)
            && i.args.iter().any(|a| matches!(a, Operand::Imm(bits) if bits.low_u64() == u64::from(u32::MAX >> shift)))));
        assert_parity(&original, &simplified, [0xff00_ff00, 0x1234_5678, u64::from(u32::MAX)].map(|x| [Bits::from_u64(Width::B32,x)]))?;
    }
    Ok(())
}

#[test]
fn signed_narrow_range_keeps_both_modular_interval_boundaries() -> Result<(), String> {
    let (before, after) = compare(
        "fn @fit(%x: bv128) -> bv1 {
        entry:
            %n: bv65 = trunc[bv65] %x
            %s: bv128 = sext[bv128] %n
            %fits: bv1 = eq %s, %x
            ret %fits
        }",
    )?;
    assert_eq!(after.blocks[0].insts.len(), 2);
    let width = Width::new(128).expect("positive width");
    let bias = 1u128 << 64;
    for (n, fits) in [
        (0, true),
        (bias - 1, true),
        (bias, false),
        (0u128.wrapping_sub(bias), true),
        (u128::MAX - bias, false),
        (u128::MAX, true),
    ] {
        let arg = Bits::from_le_bytes(width, &n.to_le_bytes());
        for f in [&before, &after] {
            let exit = Executable::new(f)?
                .start(std::slice::from_ref(&arg))?
                .run(&mut Ram::default(), 8)?;
            assert_eq!(
                exit,
                Exit::Return(vec![Bits::from_u64(Width::B1, u64::from(fits))])
            );
        }
    }
    Ok(())
}

#[test]
fn opposing_shifts_keep_the_wide_mask_but_discard_shifted_out_flags() -> Result<(), String> {
    let (before, after) = compare(
        "fn @mask(%x: bv129) -> (bv129, bv8, bv1) {
        entry:
            %l: bv129 = shl %x, 32:bv129
            %r: bv129 = lshr %l, 32:bv129
            %low: bv8 = extract[5, bv8] %l
            %high: bv1 = extract[128, bv1] %r
            ret %r, %low, %high
        }",
    )?;
    let ops = &after.blocks[0].insts;
    assert_eq!(ops.len(), 1);
    assert_eq!(ops[0].op, Op::Binary(Binary::And));
    let w = Width::new(129).expect("positive width");
    let expected = Bits::parse(w, "0x1ffffffffffffffffffffffff")?; // 97 low bits
    assert!(ops[0].args.contains(&Operand::Imm(expected)));
    assert_parity(
        &before,
        &after,
        [
            [Bits::from_le_bytes(w, &[0xff; 17])],
            [Bits::parse(w, "0x100000000000022223333444455556666")?],
        ],
    )
}

#[test]
fn profiled_counts_engine_matches_across_rounds_and_regions() -> Result<(), String> {
    let mut single = parse(
        "fn @single(%a: bv8) -> bv8 {
        entry:
            %l: bv8 = shl %a, 3:bv8
            %r: bv8 = lshr %a, 5:bv8
            %rot: bv8 = or %r, %l
            ret %rot
        }",
    )?;
    let mut multiple = parse(
        "fn @multiple(%a: bv8) -> bv8 {
        entry:
            %l: bv8 = shl %a, 3:bv8
            %r: bv8 = lshr %a, 5:bv8
            %rot: bv8 = or %r, %l
            write_mem[bv8, le, align=1] 0:bv8, %rot
            %l2: bv8 = shl %a, 3:bv8
            %r2: bv8 = lshr %a, 5:bv8
            %rot2: bv8 = or %r2, %l2
            ret %rot2
        }",
    )?;
    verify(&single)?;
    verify(&multiple)?;
    let mut unprofiled = multiple.clone();
    let stops = saturate(&mut unprofiled)?;
    let all = saturate_profiled(&mut multiple)?;
    assert_eq!(all.stops, stops);
    let once = saturate_profiled(&mut single)?;
    assert_eq!(multiple, unprofiled);
    verify(&multiple)?;
    assert_eq!(multiple.blocks[0].insts.len(), 3);

    // The rotate can match only after commutation inserts the other orientation.
    assert!(once.matches["rotate-left-shift-pair"] > 0);
    assert!(once.matches["or-commute"] >= 2);
    assert_eq!(once.matches["xor-self"], 0);
    assert_eq!(all.matches.len(), once.matches.len());
    for (slug, count) in once.matches {
        assert_eq!(all.matches[&slug], 2 * count, "{slug}");
    }
    Ok(())
}

#[test]
fn profiled_includes_unmatched_rules_without_live_regions() -> Result<(), String> {
    let mut f = parse(
        "fn @dead(%a: bv8) -> bv8 {
        entry:
            %unused: bv8 = xor %a, %a
            ret %a
        }",
    )?;
    verify(&f)?;
    let stats = saturate_profiled(&mut f)?;
    assert_eq!(stats.matches["xor-self"], 0);
    assert_eq!(stats.stops, Default::default());
    assert!(stats.matches.values().all(|&count| count == 0));
    assert!(f.blocks[0].insts.is_empty());
    Ok(())
}

fn fact(id: ValueId, zero: u64, one: u64) -> (ValueId, KnownBits) {
    (id, KnownBits { zero, one })
}

#[test]
fn supplied_facts_remove_variable_shifts_masks_and_extensions() -> Result<(), String> {
    let before = parse(
        "fn @facts(%x: bv64, %mask: bv64, %upper: bv64, %subset: bv64, %count: bv64, %neg: bv64)
            -> (bv64, bv64, bv64, bv64, bv64, bv64, bv64, bv64, bv64, bv64, bv64) {
        entry:
            %shl: bv64 = shl %x, %count
            %lshr: bv64 = lshr %x, %count
            %ashr: bv64 = ashr %x, %count
            %rol: bv64 = rol %x, %count
            %ror: bv64 = ror %x, %count
            %and_imm: bv64 = and 0xffffffff:bv64, %x
            %and_value: bv64 = and %x, %mask
            %or: bv64 = or %x, %subset
            %disjoint: bv64 = and %x, %upper
            %low: bv32 = trunc[bv32] %x
            %zext: bv64 = zext[bv64] %low
            %sign: bv8 = extract[0, bv8] %neg
            %sext: bv64 = sext[bv64] %sign
            ret %shl, %lshr, %ashr, %rol, %ror, %and_imm, %and_value, %or, %disjoint, %zext, %sext
        }",
    )?;
    verify(&before)?;
    let [x, mask, upper, subset, count, neg] = before.params.as_slice() else {
        return Err("unexpected test parameters".into());
    };
    let lower = u64::from(u32::MAX);
    let set = 0x1_0001;
    let facts = HashMap::from([
        fact(x.id, !lower, set),
        fact(mask.id, 0, lower),
        fact(upper.id, lower, 0),
        fact(subset.id, !set, 0),
        fact(count.id, u64::MAX, 0),
        fact(neg.id, 0, !0x7f),
    ]);

    let mut after = before.clone();
    let stats = saturate_with_facts_profiled(&mut after, &facts)?;
    verify(&after)?;
    let mut repeat = before.clone();
    saturate_with_facts(&mut repeat, &facts)?;
    assert_eq!(repeat, after);
    assert!(after.blocks[0].insts.is_empty());
    let mut expected = vec![Operand::Value(x.id); 11];
    expected[8] = Operand::Imm(Bits::from_u64(Width::B64, 0));
    expected[10] = Operand::Value(neg.id);
    assert_eq!(after.blocks[0].term, Term::Return(expected));
    let mut baseline = before.clone();
    let unconditional = saturate_profiled(&mut baseline)?;
    let mut empty = before.clone();
    let empty_stats = saturate_with_facts_profiled(&mut empty, &HashMap::new())?;
    assert_eq!(empty, baseline);
    assert_eq!(empty_stats, unconditional);
    for name in [
        "shl-fact-zero-amount",
        "lshr-fact-zero-amount",
        "ashr-fact-zero-amount",
        "rotl-fact-zero-amount",
        "rotr-fact-zero-amount",
        "and-fact-identity",
        "or-fact-identity",
        "and-fact-disjoint",
        "zext-fact-roundtrip",
        "sext-fact-roundtrip",
    ] {
        assert!(stats.matches[name] > 0, "{name}");
        assert_eq!(unconditional.matches[name], 0, "{name}");
    }
    assert_parity(
        &before,
        &after,
        [
            [set, lower, !lower, set, 0, !0x7f],
            [lower, u64::MAX, 0, 0, 0, u64::MAX],
            [set | 0x8000_0000, lower, 1 << 63, 1, 0, !0x20],
        ]
        .map(|case| case.map(|x| Bits::from_u64(Width::B64, x))),
    )
}

#[test]
fn fact_guards_need_all_discarded_bits_and_the_retained_sign() -> Result<(), String> {
    let before = parse(
        "fn @partial(%x: bv32, %y: bv32, %count: bv32) -> (bv32, bv32, bv32, bv32, bv32) {
        entry:
            %shift: bv32 = ror %x, %count
            %and: bv32 = and %x, %y
            %or: bv32 = or %x, %y
            %sign: bv8 = trunc[bv8] %y
            %sx: bv32 = sext[bv32] %sign
            %low: bv8 = trunc[bv8] %x
            %zx: bv32 = zext[bv32] %low
            ret %shift, %and, %or, %sx, %zx
        }",
    )?;
    verify(&before)?;
    let facts = HashMap::from([
        fact(before.params[0].id, 0x7fff_ff00, 0),
        fact(before.params[1].id, 0xffff_ff00, 0),
        fact(before.params[2].id, 0xffff_fffe, 0),
    ]);
    let mut after = before.clone();
    let stats = saturate_with_facts_profiled(&mut after, &facts)?;
    verify(&after)?;
    assert!(
        stats
            .matches
            .iter()
            .all(|(name, &count)| !name.contains("-fact-") || count == 0)
    );
    assert_eq!(after, before);
    assert_parity(
        &before,
        &after,
        [[0x8000_0081, 0x81, 1], [0x80, 1, 0]]
            .map(|case| case.map(|x| Bits::from_u64(Width::B32, x))),
    )
}

#[test]
fn facts_on_original_ssa_definitions_survive_region_cuts_and_aliases() -> Result<(), String> {
    let mut source = String::from(
        "fn @cuts(%x: bv32, %count: bv32) -> (bv32, bv32) {
        entry:
            %local: bv32 = sub %count, %count
            %first: bv32 = rol %x, %local\n",
    );
    // The final copy is exported from the full region and used as a leaf in the next.
    for i in 0..126 {
        writeln!(source, "%copy{i}: bv32 = or %count, 0:bv32").expect("writing to a string");
    }
    source.push_str(
        "%second: bv32 = lshr %x, %copy125
         barrier[2]
         %third: bv32 = ashr %second, %copy125
         ret %first, %third
         }",
    );
    let mut f = parse(&source)?;
    verify(&f)?;
    let facts = HashMap::from([
        fact(f.blocks[0].insts[0].results[0].id, 0xffff_ffff, 0),
        fact(f.blocks[0].insts[127].results[0].id, 0xffff_ffff, 0),
    ]);
    let before = f.clone();
    let stats = saturate_with_facts_profiled(&mut f, &facts)?;
    verify(&f)?;
    assert!(stats.matches["rotl-fact-zero-amount"] > 0);
    assert!(stats.matches["lshr-fact-zero-amount"] > 0);
    assert!(stats.matches["ashr-fact-zero-amount"] > 0);
    assert_eq!(f.blocks[0].insts, vec![before.blocks[0].insts[129].clone()]);
    assert_eq!(
        f.blocks[0].term,
        Term::Return(vec![Operand::Value(f.params[0].id); 2])
    );
    assert_parity(
        &before,
        &f,
        [0, 1, u64::from(u32::MAX)].map(|x| [x, 0].map(|x| Bits::from_u64(Width::B32, x))),
    )
}

#[test]
fn malformed_fact_maps_fail_before_any_rewrite() -> Result<(), String> {
    let before = parse(
        "fn @invalid(%x: bv8, %wide: bv65) -> bv8 {
        entry:
            %zero: bv8 = xor %x, %x
            ret %zero
        }",
    )?;
    verify(&before)?;
    let p = before.params[0].id;
    for ((id, bits), error) in [
        (fact(ValueId(u32::MAX), 0, 0), "unknown SSA value"),
        (fact(before.params[1].id, 0, 0), "exceeds 64"),
        (fact(p, 4, 4), "masks overlap"),
        (fact(p, 0, 256), "masks exceed"),
    ] {
        let mut f = before.clone();
        let got = saturate_with_facts(&mut f, &HashMap::from([(id, bits)]))
            .expect_err("invalid fact map");
        assert!(got.contains(error), "{got}");
        assert_eq!(f, before);
    }
    Ok(())
}

#[test]
fn address_alignment_uses_a_constant_across_an_effect_boundary() -> Result<(), String> {
    let before = parse(
        "fn @align(%ptr: bv32) -> (bv32, bv32) {
        entry:
            %keep: bv32 = const 0xfffffffc
            barrier[2]
            %word: bv32 = and %ptr, %keep
            %lane: bv32 = and %ptr, 3:bv32
            ret %word, %lane
        }",
    )?;
    verify(&before)?;
    let ptr = before.params[0].id;
    let mut after = before.clone();
    saturate_with_facts(&mut after, &HashMap::from([fact(ptr, 3, 0)]))?;
    verify(&after)?;
    assert_eq!(after.blocks[0].insts, vec![before.blocks[0].insts[1].clone()]);
    assert_eq!(
        after.blocks[0].term,
        Term::Return(vec![
            Operand::Value(ptr),
            Operand::Imm(Bits::from_u64(Width::B32, 0)),
        ])
    );
    assert_parity(
        &before,
        &after,
        [0, 0x8000_0004, 0xffff_fffc].map(|x| [Bits::from_u64(Width::B32, x)]),
    )
}

#[test]
fn registry_checks_the_host_fact_relation_signatures() -> Result<(), String> {
    let rules = registry::parse(RULES)?;
    let disjoint = rules
        .iter()
        .find(|rule| rule.name == "and-fact-disjoint")
        .ok_or("missing guarded rewrite")?;
    assert!(matches!(
        disjoint.guards.as_slice(),
        [registry::Form::List(terms)] if matches!(
            terms.as_slice(),
            [
                registry::Form::Atom("FactDisjoint"),
                registry::Form::Atom("w"),
                registry::Form::Atom("a"),
                registry::Form::Atom("b"),
            ]
        )
    ));
    let declaration = "(relation FactDisjoint (i64 E E))";
    for invalid in [
        "",
        "(relation FactDisjoint (i64 i64 E))",
        "(relation FactDisjoint (i64 E E)) (relation FactDisjoint (i64 E E))",
    ] {
        assert!(registry::parse(&RULES.replace(declaration, invalid)).is_err());
    }
    let zero_projection = "(KnownBits w a mask 0) (FactWidthMask w mask)";
    for invalid in [
        "(KnownBits w a mask one) (FactWidthMask w mask)",
        "(KnownBits w a mask 0)",
    ] {
        assert!(registry::parse(&RULES.replace(zero_projection, invalid)).is_err());
    }
    Ok(())
}

#[test]
fn retains_unused_input_reads_in_host_event_order() -> Result<(), String> {
    let (before, after) = compare(
        "fn @inputs(%a: bv8) -> bv8 {
        entry:
            %unused: bv8 = read_input[9, bv8]
            %x: bv8 = xor %a, %a
            write_mem[bv8, le, align=1] 0:bv8, %x
            %input: bv8 = read_input[9, bv8]
            ret %input
        }",
    )?;
    let effect_positions = [0, 2, 3];
    let block = &after.blocks[0];
    assert_eq!(
        block
            .insts
            .iter()
            .filter(|inst| !inst.op.is_pure())
            .map(|inst| &inst.op)
            .collect::<Vec<_>>(),
        effect_positions.map(|index| &before.blocks[0].insts[index].op),
    );
    assert_eq!(
        block.term,
        Term::Return(vec![Operand::Value(
            block.insts.last().ok_or("missing input read")?.results[0].id,
        )]),
    );
    Ok(())
}

#[test]
fn cancels_reassociated_xor_and_affine_terms() -> Result<(), String> {
    let (before, after) = compare(
        "fn @cancel(%a: bv13, %b: bv13, %c: bv13) -> (bv13, bv13, bv13) {
        entry:
            %x: bv13 = xor %b, %a
            %y: bv13 = xor %b, %c
            %xor: bv13 = xor %x, %y
            %first: bv13 = add %b, %a
            %second: bv13 = add %c, %b
            %affine: bv13 = sub %first, %second
            %cancelled: bv13 = sub %first, %b
            ret %xor, %affine, %cancelled
        }",
    )?;
    let block = &after.blocks[0];
    assert_eq!(block.insts.len(), 2);
    assert!(
        matches!(&block.term, Term::Return(args) if args[2] == Operand::Value(after.params[0].id))
    );
    let w = Width::new(13).ok_or("invalid test width")?;
    assert_parity(
        &before,
        &after,
        [[0, 0, 0], [1, 8191, 4096], [8191, 45, 70], [42, 42, 128]]
            .map(|case| case.map(|x| Bits::from_u64(w, x))),
    )
}

#[test]
fn folds_rotate_slice_extensions_and_flag_idioms_with_shift_guards() -> Result<(), String> {
    let (before, after) = compare(
        "fn @idioms(%a: bv8, %b: bv8, %narrow: bv5) -> (bv8, bv3, bv5, bv32, bv1, bv8, bv8) {
        entry:
            %left: bv8 = shl %a, 3:bv8
            %right: bv8 = lshr %a, 5:bv8
            %rotated: bv8 = or %right, %left
            %different: bv8 = lshr %a, 6:bv8
            %not_rotated: bv8 = or %left, %different
            %slice: bv3 = trunc[bv3] %right
            %zx: bv16 = zext[bv16] %narrow
            %sx: bv32 = sext[bv32] %zx
            %back: bv5 = trunc[bv5] %sx
            %diff: bv8 = sub %a, %b
            %flag: bv1 = eq %diff, 0:bv8
            %overshift: bv8 = shl %a, 8:bv8
            ret %rotated, %slice, %back, %sx, %flag, %overshift, %not_rotated
        }",
    )?;
    let block = &after.blocks[0];
    assert_eq!(block.insts.len(), 7);
    assert_eq!(
        block
            .insts
            .iter()
            .filter(|i| i.op == Op::Binary(Binary::Rol))
            .count(),
        1
    );
    assert!(block.insts.iter().any(|i| i.op
        == Op::Extract {
            lo: 5,
            width: Width::B3
        }));
    assert!(block.insts.iter().any(|i| i.op == Op::ZExt(Width::B32)));
    assert!(!block.insts.iter().any(|i| i.op == Op::Binary(Binary::Sub)));
    let Term::Return(args) = &block.term else {
        panic!("expected return")
    };
    assert_eq!(args[2], Operand::Value(after.params[2].id));
    assert_eq!(args[5], Operand::Imm(Bits::from_u64(Width::B8, 0)));
    assert_parity(
        &before,
        &after,
        (0..256).map(|a| {
            [
                Bits::from_u64(Width::B8, a),
                Bits::from_u64(Width::B8, 3 * a),
                Bits::from_u64(Width::B5, a),
            ]
        }),
    )
}

#[test]
fn keeps_high_bits_in_opaque_constants_and_shift_counts() -> Result<(), String> {
    let (before, after) = compare(
        "fn @wide(%a: bv129, %b: bv65) -> (bv129, bv129, bv129, bv1, bv65) {
        entry:
            %high1: bv129 = const 0x100000000000000000000000000000001
            %high2: bv129 = const 0x20000000000000001
            %first: bv129 = xor %a, %high1
            %second: bv129 = xor %first, %high2
            %third: bv129 = xor %second, %high2
            %shifted: bv129 = shl %a, %high1
            %neq: bv1 = eq %high1, %high2
            %copy: bv129 = or %high1, 0:bv129
            %zero: bv65 = xor %b, %b
            ret %third, %shifted, %copy, %neq, %zero
        }",
    )?;
    assert_eq!(after.blocks[0].insts.len(), 3);
    let wide = Width::new(129).ok_or("invalid test width")?;
    let huge = Bits::parse(wide, "0x100000000000000000000000000000001")?;
    let w65 = Width::new(65).ok_or("invalid test width")?;
    let Term::Return(args) = &after.blocks[0].term else {
        panic!("expected return")
    };
    assert_eq!(args[2], Operand::Imm(huge.clone()));
    assert_eq!(args[4], Operand::Imm(Bits::from_u64(w65, 0)));
    assert_parity(
        &before,
        &after,
        [[huge, Bits::parse(w65, "0x10000000000000000")?]],
    )
}

#[test]
fn effects_cut_regions_and_aliases_follow_dominance_not_block_number() -> Result<(), String> {
    let (before, after) = compare(
        "fn @boundary(%x: bv8) -> (bv8, bv8) {
        entry:
            jump producer
        consumer(%p: bv8):
            %a: bv8 = add %copy, 7:bv8
            barrier[2]
            %b: bv8 = sub %a, 7:bv8
            %z: bv8 = xor %p, %p
            ret %b, %z
        producer:
            %zero: bv8 = xor %x, %x
            %copy: bv8 = or %x, %zero
            jump consumer(%copy)
        }",
    )?;
    let consumer = &after.blocks[1];
    assert_eq!(consumer.params, before.blocks[1].params);
    assert_eq!(consumer.insts.len(), 3);
    assert_eq!(consumer.insts[0].op, Op::Binary(Binary::Add));
    assert_eq!(
        consumer.insts[0].args[0],
        Operand::Value(after.params[0].id)
    );
    assert_eq!(consumer.insts[1].op, Op::Barrier(BarrierReason::Arch(2)));
    assert_eq!(consumer.insts[2].op, Op::Binary(Binary::Sub));
    assert!(after.blocks[2].insts.is_empty());
    let Term::Jump(edge) = &after.blocks[2].term else {
        panic!("expected jump")
    };
    assert_eq!(edge.args, vec![Operand::Value(after.params[0].id)]);
    assert_parity(
        &before,
        &after,
        [0, 1, 254, 255].map(|a| [Bits::from_u64(Width::B8, a)]),
    )
}

#[test]
fn retains_faults_even_when_all_their_results_are_dead() -> Result<(), String> {
    let (before, after) = compare(
        "fn @fault(%input: bv32, %mode: bv3) -> () {
        entry:
            %zero: bv32 = xor %input, %input
            write_reg[3, bv32] %zero
            %result: bv32, %flags: bv5 = ffma[f32, ieee] 0:bv32, 0:bv32, 0:bv32, %mode
            write_reg[3, bv32] 1:bv32
            ret
        }",
    )?;
    assert_eq!(after.blocks[0].insts.len(), 3);
    assert_eq!(after.blocks[0].insts[1], before.blocks[0].insts[2]);
    for function in [&before, &after] {
        let code = Executable::new(function)?;
        for (mode, final_value) in [(0, 1), (7, 0)] {
            let mut ram = Ram::default();
            let exit = code
                .start(&[
                    Bits::from_u64(Width::B32, 123),
                    Bits::from_u64(Width::B3, mode),
                ])?
                .run(&mut ram, 1000);
            if mode == 0 {
                assert_eq!(exit?, Exit::Return(vec![]));
            } else {
                assert!(exit.is_err());
            }
            assert_eq!(ram.regs[&RegId(3)], Bits::from_u64(Width::B32, final_value));
        }
    }
    Ok(())
}

#[test]
fn canonical_cleanup_folds_real_arm_and_x86_self_xor() -> Result<(), String> {
    let w128 = Width::new(128).ok_or("invalid XMM width")?;
    // ARM EOR r0,r0,r0 and SSE2 PXOR xmm0,xmm0: canonical L1 neither computes
    // the xor nor reads the register, and saturation has nothing left to fold.
    let cases: [(&dyn Lifter, _, _, _, _); 2] = [
        (
            &Gba,
            ARM,
            [0x00, 0x00, 0x20, 0xe0],
            RegId(0),
            Bits::from_u64(Width::B32, 0x80000007),
        ),
        (
            &X86,
            LONG,
            [0x66, 0x0f, 0xef, 0xc0],
            RegId(32),
            Bits::parse(w128, "0x80000000000000000000000000000007")?,
        ),
    ];
    for (lifter, context, bytes, dst, input) in cases {
        let address = Address {
            context,
            pc: 0x0800_0000,
        };
        let unit = lifter.lift(Window {
            address,
            bytes: &bytes,
        })?;
        let l0 = cfg::link(address, &BTreeMap::from([(address, unit)]))?;
        let l1 = canonical_body(&l0, &ir_passes::CANONICAL)?;
        let computes = |f: &Function| {
            f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Binary(Binary::Xor) || matches!(i.op, Op::ReadReg(r, _) if r == dst))
        };
        assert!(computes(&l0) && !computes(&l1), "{l1}");
        let mut optimized = l1.clone();
        saturate(&mut optimized)?;
        assert!(!computes(&optimized), "{optimized}");
        let mut expected = None;
        for f in [&l0, &l1, &optimized] {
            let mut ram = Ram {
                regs: BTreeMap::from([(dst, input.clone())]),
                ..Ram::default()
            };
            let exit = Executable::new(f)?.start(&[])?.run(&mut ram, 1000)?;
            assert_eq!(ram.regs[&dst], Bits::from_u64(input.width(), 0));
            if let Some((expected_exit, expected_regs)) = &expected {
                assert_eq!(&exit, expected_exit);
                assert_eq!(&ram.regs, expected_regs);
            } else {
                expected = Some((exit, ram.regs));
            }
        }
    }
    Ok(())
}

#[test]
fn clean_packs_recover_cast_stride_and_signed_division() -> Result<(), String> {
    let before = parse("fn @compiled(%x: bv32) -> (bv32, bv32, bv32) {
        entry:
          %l: bv32 = shl %x, 24:bv32
          %cast: bv32 = ashr %l, 24:bv32
          %twice: bv32 = shl %x, 1:bv32
          %three: bv32 = add %twice, %x
          %stride: bv32 = shl %three, 2:bv32
          %sign: bv32 = ashr %x, 31:bv32
          %bias: bv32 = lshr %sign, 30:bv32
          %biased: bv32 = add %x, %bias
          %div: bv32 = ashr %biased, 2:bv32
          ret %cast, %stride, %div
        }")?;
    let mut after = before.clone();
    saturate_with_packs(&mut after, &HashMap::new(), RulePacks::for_gba())?;
    verify(&after)?;
    let ops = &after.blocks[0].insts;
    assert_eq!(ops.len(), 4, "{after}");
    assert!(ops.iter().any(|i| i.op == Op::SExt(Width::B32)));
    assert!(ops.iter().any(|i| i.op == Op::Binary(Binary::SDiv)));
    assert!(ops.iter().any(|i| i.op == Op::Binary(Binary::Mul) &&
        i.args.contains(&Operand::Imm(Bits::from_u64(Width::B32, 12)))));
    assert_parity(&before, &after, [-128i32, -127, -4, -3, -1, 0, 7, 127, 128, i32::MIN, i32::MAX]
        .map(|x| [Bits::from_u64(Width::B32, x as u64)]))
}

#[test]
fn x86_pack_reads_high_byte_without_rebuilding_rax() -> Result<(), String> {
    let before = parse("fn @ah(%high: bv48, %ah: bv8, %al: bv8) -> bv8 {
        entry:
          %upper: bv56 = concat %high, %ah
          %rax: bv64 = concat %upper, %al
          %read: bv8 = extract[8, bv8] %rax
          ret %read
        }")?;
    let mut arm = before.clone();
    let arm_stats = saturate_with_packs_profiled(&mut arm, &HashMap::new(), RulePacks::for_gba())?;
    assert_eq!(arm, before);
    assert!(!arm_stats.matches.contains_key("x86-read-written-high-byte"));
    let mut after = before.clone();
    let stats = saturate_with_packs_profiled(&mut after, &HashMap::new(), RulePacks::for_x86())?;
    assert!(stats.matches["x86-read-written-high-byte"] > 0);
    assert!(after.blocks[0].insts.is_empty());
    assert_eq!(after.blocks[0].term, Term::Return(vec![Operand::Value(after.params[1].id)]));
    verify(&after)
}

#[test]
fn derived_literals_use_guest_width_not_host_width() -> Result<(), String> {
    for (width, c, k) in [(7, 70, 5), (9, 499, 10), (64, 65534, 63), (129, 65534, 119)] {
        let w = Width::new(width).expect("positive width");
        let source = format!("fn @wide(%x: {w}) -> {w} {{
            entry:
              %n: {w} = mul %x, {c}:{w}
              %s: {w} = shl %n, {k}:{w}
              ret %s
            }}");
        let before = parse(&source)?;
        let mut after = before.clone();
        saturate_with_packs(&mut after, &HashMap::new(), RulePacks::IDIOMS)?;
        verify(&after)?;
        assert!(after.blocks[0].insts.len() <= 1, "{after}");
        assert_parity(&before, &after, [0, 1, 3, 0x8000_0001, u64::MAX]
            .map(|x| [Bits::from_u64(w, x)]))?;
    }
    Ok(())
}
