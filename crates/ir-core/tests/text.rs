#![allow(clippy::unwrap_used)]

use ir_core::ast::{
    Access, BarrierReason, Binary, Binding, Bits, Block, BlockId, Edge, Endian, Function, Inst, Op,
    Operand, RegId, Term, TrapReason, Unary, ValueId, Width,
};
use ir_core::span::Span;
use ir_core::text::parse;
use proptest::prelude::*;

#[test]
fn named_reasons_do_not_claim_architecture_codes() {
    use BarrierReason::{Arch as BarrierArch, Fence};
    use TrapReason::{Arch, FpControlState, FpRoundingMode, FpSubnormal, Unimplemented};
    for (trap, reason, barrier, barrier_reason) in [
        ("unimplemented", Unimplemented, "fence", Fence),
        ("fp_subnormal", FpSubnormal, "0", BarrierArch(0)),
        ("fp_rounding_mode", FpRoundingMode, "1", BarrierArch(1)),
        ("fp_control_state", FpControlState, "fence", Fence),
        ("1", Arch(1), "fence", Fence),
        ("2", Arch(2), "0", BarrierArch(0)),
        ("3", Arch(3), "1", BarrierArch(1)),
    ] {
        let source = format!(
            "fn @reasons() -> () {{\n  bb0:\n    trap[{trap}]\n    barrier[{barrier}]\n    trap_exit[{trap}]\n}}\n"
        );
        let function = parse(&source).unwrap();
        assert_eq!(function.blocks[0].insts[0].op, Op::Trap(reason));
        assert_eq!(function.blocks[0].insts[1].op, Op::Barrier(barrier_reason));
        assert_eq!(function.blocks[0].term, Term::TrapExit(reason));
        let printed = function.to_string();
        assert!(printed.contains(&format!("trap[{trap}]")));
        assert!(printed.contains(&format!("barrier[{barrier}]")));
        assert!(printed.contains(&format!("trap_exit[{trap}]")));
        assert_eq!(parse(&printed).unwrap(), function);
    }
}

#[test]
fn parses_named_loop_with_forward_targets_and_typed_immediates() {
    let source = r#"
fn @sum_loop(%n: bv32) -> bv32 {
  bb0:
    %zero: bv32 = const 0 // const can infer its literal width
    jump bb1(%zero, %zero)

  bb1(%i: bv32, %acc: bv32):
    %cond: bv1 = ult %i, %n
    br_if %cond, next, bb3(%acc)

  next:
    %acc2: bv32 = add %acc, %i
    %0: bv32 = add %i, 1:bv32
    jump bb1(%0, %acc2)

  bb3(%res: bv32):
    ret %res
}
"#;
    let function = parse(source).unwrap();
    assert_eq!(function.name, "sum_loop");
    assert_eq!(function.params[0].id, ValueId(1)); // %0 is reserved, even when it occurs later.
    let Term::BranchIf { yes, no, .. } = &function.blocks[1].term else {
        panic!("expected a conditional branch");
    };
    assert_eq!(yes.block, BlockId(2));
    assert_eq!(no.block, BlockId(3));
    assert_eq!(function.blocks[2].insts[1].results[0].id, ValueId(0));
    assert_eq!(parse(&function.to_string()).unwrap(), function);
}

#[test]
fn formats_addresses_and_wide_masks_without_truncating() {
    let f = parse(
        "fn @hex() -> (bv32, bv17, bv129, bv8) {
       entry:
           %0: bv32 = const 134217734
           ret %0, 256:bv17, 0x100000000000000000000000000000001:bv129, 255:bv8
    }",
    )
    .expect("parse literals");
    let s = f.to_string();
    assert!(s.contains("const 0x08000006"));
    assert!(s.contains("0x00100:bv17, 0x100000000000000000000000000000001:bv129, 255:bv8"));
    assert_eq!(parse(&s).expect("round-trip hexadecimal literals"), f);
}

#[test]
fn prints_multibindings_and_event_attributes_without_losing_order() {
    let source = "\
fn @flags(%17: bv32, %72: bv1) -> (bv32, bv1, bv1) {
  bb0:
    %9: bv32 = read_mem[bv32, be, align=4] %17
    %8: bv32, %4294967295: bv1, %1: bv1 = adc %9, 1:bv32, %72
    write_reg[7, bv32] %8
    %10: bv1 = read_input[4294967295, bv1]
    ret %8, %4294967295, %1
}
";
    let function = parse(source).unwrap();
    let flag_ids: Vec<_> = function.blocks[0].insts[1]
        .results
        .iter()
        .map(|b| b.id)
        .collect();
    assert_eq!(flag_ids, [ValueId(8), ValueId(u32::MAX), ValueId(1)]);
    assert_eq!(function.to_string(), source);
}

#[test]
fn roundtrips_representable_invalid_ir_without_verifying() {
    let source = "\
fn @\"\"(%5: bv8, %5: bv32) -> () {
  bb0:
    %5: bv1 = const 0xff:bv8, %5
    const 0b111:bv3
    %3: bv32 = add %99
    write_mem[bv1, le, align=0]
    %4: bv8 = lane_map[bv8, eq] %5, %5
    jump bb4294967295(%3)
}
";
    let function = parse(source).unwrap();
    let block = &function.blocks[0];
    assert_eq!(block.insts[0].args, [Operand::Value(ValueId(5))]);
    assert_eq!(block.insts[2].args, [Operand::Value(ValueId(99))]);
    assert_eq!(
        block.term,
        Term::Jump(Edge {
            block: BlockId(u32::MAX),
            args: vec![Operand::Value(ValueId(3))]
        })
    );
    assert_eq!(parse(&function.to_string()).unwrap(), function);
}

#[test]
fn quotes_non_identifier_function_names() {
    let name = "Δ : %0 // \"\\\r\n\t\0\u{85}";
    let function = Function {
        name: name.into(),
        params: vec![],
        returns: vec![],
        blocks: vec![],
    };
    let printed = function.to_string();
    assert_eq!(
        printed,
        "fn @\"Δ : %0 // \\\"\\\\\\r\\n\\t\\u{0}\\u{85}\"() -> () {\n}\n"
    );
    assert_eq!(parse(&printed).unwrap(), function);
}

#[test]
fn locates_errors_with_utf8_and_crlf() {
    let source = "// comment\r\nfn @\"δ\"() -> () { bb0: unrecognized }";
    let start = source.find("unrecognized").unwrap();
    let location = Span {
        start,
        end: start + "unrecognized".len(),
    }
    .line_column(source);
    assert_eq!(location, (2, 24));
    let error = parse(source).unwrap_err();
    assert_eq!(error, "2:24: unknown opcode \"unrecognized\"");
}

#[test]
fn rejects_malformed_text() {
    for source in [
        "fn @",
        "fn @\"unfinished",
        "fn @\"escaped quote\\\"",
        "fn @\"bad Unicode \\u{d800}\"() -> () {}",
        "fn @a() -> bv0 {}",
        "fn @a() -> bv65536 {}",
        "fn @a() -> () { start: }",
        "fn @a() -> () { start: ret 256:bv8 }",
        "fn @a() -> () { start: ret 3 }",
        "fn @a() -> () { start: ret %4294967296 }",
        "fn @a() -> () { start: ret %x, }",
        "fn @a() -> () { start: jump missing }",
        "fn @a() -> () { start: jump bb4294967296 }",
        "fn @a() -> () { start: ret\n start: ret }",
        "fn @a() -> () { start: read_mem[bv32, le, align=1\n ret }",
        "fn @a() -> () { start: read_mem[bv32, middle, align=1] 0:bv32\n ret }",
        "fn @a() -> () { start: ret } trailing",
    ] {
        assert!(
            parse(source).is_err(),
            "accepted malformed text: {source:?}"
        );
    }
}

fn sample(width: Width, high: u64, low: u64) -> Bits {
    if width.bits() <= 64 {
        Bits::from_u64(width, low)
    } else {
        let top = high & (u64::MAX >> 128u16.saturating_sub(width.bits()));
        let mut literal = format!("0x{top:x}{low:016x}");
        literal.extend(std::iter::repeat_n(
            '0',
            usize::from(width.bits().saturating_sub(128) / 4),
        ));
        Bits::parse(width, &literal).unwrap()
    }
}

fn binding(id: u32, width: Width) -> Binding {
    Binding {
        id: ValueId(id),
        width,
    }
}

fn every_operation(name: String, width: Width, high: u64, low: u64, initial_id: u32) -> Function {
    let value = sample(width, high, low);
    let params = vec![
        binding(u32::MAX, width),
        binding(3, Width::B1),
        binding(29, Width::B64),
    ];
    let lhs = Operand::Value(params[0].id);
    let rhs = Operand::Imm(value.clone());
    let flag = Operand::Value(params[1].id);
    let addr = Operand::Value(params[2].id);

    let mut insts = Vec::new();
    let mut id = 100 + initial_id % 100_000;
    let mut emit = |op, widths: &[Width], args| {
        let results = widths
            .iter()
            .map(|&width| {
                id += 19;
                binding(id, width)
            })
            .collect();
        insts.push(Inst { results, op, args });
    };

    emit(Op::Const(value), &[width], vec![]);
    for &op in Unary::ALL {
        emit(Op::Unary(op), &[width], vec![rhs.clone()]);
    }
    for &op in Binary::ALL {
        let result = if op.is_comparison() { Width::B1 } else { width };
        emit(Op::Binary(op), &[result], vec![lhs.clone(), rhs.clone()]);
        if !op.is_comparison() {
            let lane = if width.bits().is_multiple_of(8) {
                Width::B8
            } else {
                Width::B1
            };
            emit(
                Op::LaneMap { lane, op },
                &[width],
                vec![lhs.clone(), rhs.clone()],
            );
        }
    }
    for op in [Op::Adc, Op::Sbb] {
        emit(
            op,
            &[width, Width::B1, Width::B1],
            vec![lhs.clone(), rhs.clone(), flag.clone()],
        );
    }
    emit(Op::Select, &[width], vec![flag, lhs.clone(), rhs.clone()]);

    let extended = Width::new(width.bits() + 1).unwrap();
    let concat = Width::new(width.bits() * 2).unwrap();
    emit(
        Op::Extract {
            lo: width.bits() - 1,
            width: Width::B1,
        },
        &[Width::B1],
        vec![rhs.clone()],
    );
    emit(Op::Concat, &[concat], vec![lhs.clone(), rhs.clone()]);
    emit(Op::ZExt(extended), &[extended], vec![rhs.clone()]);
    emit(Op::SExt(extended), &[extended], vec![lhs.clone()]);
    emit(
        Op::Trunc(width),
        &[width],
        vec![Operand::Imm(sample(extended, high, low))],
    );

    let reg = RegId(initial_id as u16);
    emit(Op::ReadReg(reg, width), &[width], vec![]);
    emit(Op::WriteReg(reg, width), &[], vec![lhs]);
    emit(Op::Trap(TrapReason::Arch(initial_id)), &[], vec![]);
    emit(Op::Barrier(BarrierReason::Arch(!initial_id)), &[], vec![]);
    emit(Op::DeviceRead(initial_id, width), &[width], vec![]);
    emit(Op::ReadInput(initial_id, width), &[width], vec![]);
    emit(Op::Havoc(width), &[width], vec![]);
    emit(Op::DeviceWrite(!initial_id, width), &[], vec![rhs]);

    if width.bits().is_multiple_of(8) {
        let source = Operand::Imm(sample(width, high, low));
        let indices = Operand::Imm(sample(width, low, high));
        emit(Op::ByteSelect, &[width], vec![source.clone(), indices]);
        for endian in [Endian::Little, Endian::Big] {
            let access = Access {
                width,
                endian,
                align: 1 << (initial_id % 4),
            };
            emit(Op::ReadMem(access), &[width], vec![addr.clone()]);
            emit(
                Op::WriteMem(access),
                &[],
                vec![addr.clone(), source.clone()],
            );
        }
    }

    Function {
        name,
        params,
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts,
            term: Term::Return(vec![]),
        }],
    }
}

fn every_terminator(
    name: String,
    context: u32,
    address: u64,
    width: Width,
    result_count: usize,
) -> Function {
    let context = Operand::Imm(Bits::from_u64(Width::B32, u64::from(context)));
    let target = Operand::Imm(Bits::from_u64(width, address));
    let cond = binding(u32::MAX, Width::B1);
    let result = binding(999_999, width);
    let edge = |block, args| Edge {
        block: BlockId(block),
        args,
    };
    let block = |term| Block {
        params: vec![],
        insts: vec![],
        term,
    };
    let continuation = edge(3, vec![target.clone()]);
    Function {
        name,
        params: vec![cond],
        returns: vec![width; result_count],
        blocks: vec![
            block(Term::BranchIf {
                cond: Operand::Value(cond.id),
                yes: edge(1, vec![]),
                no: edge(2, vec![]),
            }),
            block(Term::Jump(continuation.clone())),
            block(Term::Call {
                context: context.clone(),
                target: target.clone(),
                continuation,
            }),
            Block {
                params: vec![result],
                ..block(Term::Return(vec![Operand::Value(result.id); result_count]))
            },
            block(Term::IndirectJump { context, target }),
            block(Term::TrapExit(TrapReason::Arch(address as u32))),
        ],
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 48, failure_persistence: Some(Box::new(
        proptest::test_runner::FileFailurePersistence::Direct("tests/text-regressions.txt")
    )), ..ProptestConfig::default() })]

    #[test]
    fn generated_instructions_roundtrip_every_opcode(
        name in any::<String>(),
        high in any::<u64>(),
        low in any::<u64>(),
        id in any::<u32>(),
        other_width in 1u16..=512,
    ) {
        // Include each edge width in every generated case, not just by chance.
        for width in [1, 8, 32, 64, 65, 128, 512, other_width] {
            let function = every_operation(name.clone(), Width::new(width).unwrap(), high, low, id);
            let printed = function.to_string();
            prop_assert_eq!(parse(&printed), Ok(function), "{}", printed);
        }
    }

    #[test]
    fn generated_terminators_roundtrip_every_opcode(
        name in any::<String>(),
        context in any::<u32>(),
        address in any::<u64>(),
        width in 1u16..=64,
        result_count in 0usize..=4,
    ) {
        let function = every_terminator(name, context, address, Width::new(width).unwrap(), result_count);
        let printed = function.to_string();
        prop_assert_eq!(parse(&printed), Ok(function), "{}", printed);
    }

    #[test]
    fn arbitrary_text_does_not_panic(source in any::<String>()) {
        let _ = parse(&source);
    }
}
