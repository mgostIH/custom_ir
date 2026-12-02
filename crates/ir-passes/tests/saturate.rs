use std::collections::BTreeMap;

use arch_common::{Lifter, Window};
use arch_gba::{ARM, Gba};
use arch_x86::{LONG, X86};
use ir_core::{ast::*, provenance::Address, text::parse, verify::verify};
use ir_eval::{Executable, Exit, memory::Ram};
use ir_passes::{
    canonicalize, cfg,
    saturate::{saturate, saturate_profiled},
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
    saturate(&mut unprofiled)?;
    let all = saturate_profiled(&mut multiple)?;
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
    assert!(stats.matches.values().all(|&count| count == 0));
    assert!(f.blocks[0].insts.is_empty());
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
fn the_same_rules_simplify_real_arm_and_x86_lifts() -> Result<(), String> {
    let w128 = Width::new(128).ok_or("invalid XMM width")?;
    // ARM EOR r0,r0,r0 and SSE2 PXOR xmm0,xmm0.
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
        let l1 = canonicalize(&l0)?;
        assert!(
            l1.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| i.op == Op::Binary(Binary::Xor))
        );
        let mut optimized = l1.clone();
        saturate(&mut optimized)?;
        assert!(
            !optimized
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| i.op == Op::Binary(Binary::Xor))
        );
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
