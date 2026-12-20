use ir_core::ast::{
    Access, BarrierReason, Binary, Binding, Bits, Block, BlockId, Edge, Endian, Function, Inst, Op,
    Operand, RegId, Term, TrapReason, Unary, ValueId, Width,
};
use ir_core::memory::{MemoryContract, RegisterEffect};
use ir_core::verify::{result_widths, verify};

const B1: Width = Width::B1;
const B8: Width = Width::B8;
const B16: Width = Width::B16;
const B32: Width = Width::B32;
const B64: Width = Width::B64;

fn bv(bits: u16) -> Width {
    Width::new(bits).expect("valid test width")
}

fn binding(id: u32, width: Width) -> Binding {
    Binding {
        id: ValueId(id),
        width,
    }
}

fn value(id: u32) -> Operand {
    Operand::Value(ValueId(id))
}

fn imm(width: Width) -> Operand {
    Operand::Imm(Bits::from_u64(width, 0))
}

fn edge(id: u32, args: Vec<Operand>) -> Edge {
    Edge {
        block: BlockId(id),
        args,
    }
}

fn block(term: Term) -> Block {
    Block {
        params: vec![],
        insts: vec![],
        term,
    }
}

fn function(blocks: Vec<Block>) -> Function {
    Function {
        name: "test".into(),
        params: vec![],
        returns: vec![],
        blocks,
    }
}

#[test]
fn instruction_width_requires_an_instruction_not_a_terminator() -> Result<(), String> {
    use ir_core::verify::{width_at_inst, width_at_terminator};
    let mut f = function(vec![block(Term::Return(vec![]))]);
    let bb = BlockId(0);
    assert!(width_at_inst(&f, &imm(B32), bb, 0).is_err());
    f.blocks[0].insts.push(Inst { op: Op::Const(Bits::from_u64(B32, 1)), results: vec![binding(0, B32)], args: vec![] });
    verify(&f)?;
    assert_eq!(width_at_inst(&f, &imm(B32), bb, 0)?, Some(B32));
    assert_eq!(width_at_inst(&f, &value(0), bb, 0)?, None);
    assert!(width_at_inst(&f, &value(0), bb, 1).is_err());
    assert_eq!(width_at_terminator(&f, &value(0), bb)?, Some(B32));
    Ok(())
}

fn rejected(f: &Function, diagnostic: &str) {
    let error = verify(f).expect_err("malformed IR must be rejected");
    assert!(
        error.contains(diagnostic),
        "expected {diagnostic:?} in {error:?}"
    );
}

#[test]
fn infer_every_operation_signature_without_declared_results() {
    let b128 = bv(128);
    let reg = RegId(7);
    let access = Access {
        width: b128,
        endian: Endian::Big,
        align: 16,
    };
    for &unary in Unary::ALL {
        assert_eq!(result_widths(&Op::Unary(unary), &[B8]), Ok(vec![B8]));
        assert!(result_widths(&Op::Unary(unary), &[]).is_err());
    }
    for &binary in Binary::ALL {
        let output = if binary.is_comparison() { B1 } else { B32 };
        assert_eq!(
            result_widths(&Op::Binary(binary), &[B32, B32]),
            Ok(vec![output])
        );
        assert!(result_widths(&Op::Binary(binary), &[B32, B8]).is_err());
    }
    let signatures: &[(Op, &[Width], &[Width])] = &[
        (Op::Const(Bits::from_u64(B16, 0)), &[], &[B16]),
        (Op::Binary(Binary::Eq), &[B32, B32], &[B1]),
        (Op::Adc, &[B32, B32, B1], &[B32, B1, B1]),
        (Op::Sbb, &[B8, B8, B1], &[B8, B1, B1]),
        (Op::Select, &[B1, b128, b128], &[b128]),
        (Op::Extract { lo: 120, width: B8 }, &[b128], &[B8]),
        (Op::Concat, &[B64, B64], &[b128]),
        (Op::Concat, &[bv(u16::MAX - 1), B1], &[bv(u16::MAX)]),
        (Op::ZExt(b128), &[B32], &[b128]),
        (Op::SExt(B64), &[B1], &[B64]),
        (Op::Trunc(B1), &[B64], &[B1]),
        (Op::ZExt(B8), &[B8], &[B8]),
        (Op::SExt(B8), &[B8], &[B8]),
        (Op::Trunc(B8), &[B8], &[B8]),
        (
            Op::LaneMap {
                lane: B1,
                op: Binary::Xor,
            },
            &[b128, b128],
            &[b128],
        ),
        (
            Op::LaneMap {
                lane: b128,
                op: Binary::Add,
            },
            &[b128, b128],
            &[b128],
        ),
        (Op::ByteSelect, &[b128, b128], &[b128]),
        (Op::ReadReg(reg, B32), &[], &[B32]),
        (Op::WriteReg(reg, B32), &[B32], &[]),
        (Op::ReadMem(access), &[B1], &[b128]),
        (Op::WriteMem(access), &[B64, b128], &[]),
        (Op::ReadInput(u32::MAX, B1), &[], &[B1]),
        (Op::Trap(TrapReason::Arch(0)), &[], &[]),
        (Op::Barrier(BarrierReason::Arch(0)), &[], &[]),
        (Op::DeviceRead(3, B8), &[], &[B8]),
        (Op::DeviceWrite(3, B8), &[B8], &[]),
    ];
    for (op, args, expected) in signatures {
        assert_eq!(result_widths(op, args).as_deref(), Ok(*expected), "{op:?}");
        let mut extra = args.to_vec();
        extra.push(B1);
        assert!(
            result_widths(op, &extra).is_err(),
            "{op:?} accepted excess operands"
        );
    }
}

#[test]
fn input_reads_only_observe_registers_on_precise_faults() {
    let input = Op::ReadInput(3, B1);
    let device = Op::DeviceRead(3, B1);
    assert!(!input.is_pure());
    assert!(!input.is_total_pure());
    for (contract, effect) in [
        (MemoryContract::Normal, RegisterEffect::Preserve),
        (MemoryContract::PreciseFaults, RegisterEffect::Observe),
    ] {
        assert_eq!(contract.register_effect(&input), effect);
        assert_eq!(contract.register_effect(&device), RegisterEffect::Clobber);
    }
}

#[test]
fn reject_invalid_width_relations_and_vector_boundaries() {
    let b128 = bv(128);
    let invalid: &[(Op, &[Width])] = &[
        (Op::Adc, &[B8, B16, B1]),
        (Op::Sbb, &[B8, B8, B8]),
        (Op::Select, &[B8, B32, B32]),
        (Op::Select, &[B1, B32, B64]),
        (Op::Extract { lo: 121, width: B8 }, &[b128]),
        (
            Op::Extract {
                lo: u16::MAX,
                width: B8,
            },
            &[b128],
        ),
        (Op::Concat, &[bv(u16::MAX), B1]),
        (Op::ZExt(B8), &[B16]),
        (Op::SExt(B8), &[B16]),
        (Op::Trunc(B16), &[B8]),
        (
            Op::LaneMap {
                lane: B8,
                op: Binary::Add,
            },
            &[B8, B16],
        ),
        (
            Op::LaneMap {
                lane: B16,
                op: Binary::Add,
            },
            &[B8, B8],
        ),
        (
            Op::LaneMap {
                lane: bv(3),
                op: Binary::Add,
            },
            &[b128, b128],
        ),
        (
            Op::LaneMap {
                lane: B8,
                op: Binary::ULt,
            },
            &[b128, b128],
        ),
        (Op::ByteSelect, &[B16, B8]),
        (Op::ByteSelect, &[B1, B1]),
        (Op::ByteSelect, &[bv(9), bv(9)]),
    ];
    for (op, args) in invalid {
        assert!(result_widths(op, args).is_err(), "{op:?} accepted {args:?}");
    }
}

#[test]
fn check_every_ordered_multi_result_binding() {
    for op in [Op::Adc, Op::Sbb] {
        let mut f = function(vec![block(Term::Return(vec![
            value(0),
            value(1),
            value(2),
        ]))]);
        f.returns = vec![B8, B1, B1];
        f.blocks[0].insts.push(Inst {
            results: vec![binding(0, B8), binding(1, B1), binding(2, B1)],
            op,
            args: vec![imm(B8), imm(B8), imm(B1)],
        });
        verify(&f).expect("ordered arithmetic and flag results");

        let mut wrong = f.clone();
        wrong.blocks[0].insts[0].results.pop();
        rejected(&wrong, "expected 3 result(s)");
        wrong.blocks[0].insts[0]
            .results
            .extend([binding(2, B1), binding(3, B1)]);
        rejected(&wrong, "expected 3 result(s)");
        for (index, bad_width) in [B16, B8, B8].into_iter().enumerate() {
            let mut wrong = f.clone();
            wrong.blocks[0].insts[0].results[index].width = bad_width;
            rejected(&wrong, &format!("result {index}:"));
        }
        f.blocks[0].insts[0].results[2].id = ValueId(1);
        rejected(&f, "duplicate definition of value %1");
    }
}

#[test]
fn reject_undefined_forward_and_self_uses() {
    let mut f = function(vec![block(Term::Return(vec![value(0)]))]);
    f.returns = vec![B8];
    f.blocks[0].insts = vec![
        Inst {
            results: vec![binding(0, B8)],
            op: Op::Unary(Unary::Not),
            args: vec![value(1)],
        },
        Inst {
            results: vec![binding(1, B8)],
            op: Op::Const(Bits::from_u64(B8, 0)),
            args: vec![],
        },
    ];
    rejected(&f, "value %1 used before its definition");
    f.blocks[0].insts[0].args[0] = value(0);
    rejected(&f, "value %0 used before its definition");
    f.blocks[0].insts[0].args[0] = value(2);
    rejected(&f, "undefined value %2");
    f.blocks[0].insts[0].args[0] = value(1);
    f.blocks[0].insts.swap(0, 1);
    verify(&f).expect("a preceding definition can be consumed");
}

#[test]
fn block_and_function_parameters_share_the_ssa_namespace() {
    let mut f = function(vec![
        block(Term::Jump(edge(1, vec![value(0)]))),
        block(Term::Return(vec![])),
    ]);
    f.params = vec![binding(0, B8)];
    f.blocks[1].params = vec![binding(1, B8)];
    verify(&f).expect("distinct parameter ids");

    f.blocks[1].params[0].id = ValueId(0);
    rejected(&f, "duplicate definition of value %0");
    f.blocks[1].params[0].id = ValueId(1);
    f.blocks[0].insts.push(Inst {
        results: vec![binding(1, B8)],
        op: Op::Const(Bits::from_u64(B8, 0)),
        args: vec![],
    });
    rejected(&f, "duplicate definition of value %1");
}

#[test]
fn dominance_is_independent_of_block_number_and_requires_all_paths() {
    let mut f = function(vec![
        block(Term::Jump(edge(2, vec![]))),
        block(Term::Return(vec![value(0)])),
        block(Term::Jump(edge(1, vec![]))),
    ]);
    f.returns = vec![B8];
    f.blocks[2].insts.push(Inst {
        results: vec![binding(0, B8)],
        op: Op::Const(Bits::from_u64(B8, 0)),
        args: vec![],
    });
    verify(&f).expect("bb2 dominates bb1 despite its greater index");

    f.blocks[0].term = Term::BranchIf {
        cond: imm(B1),
        yes: edge(2, vec![]),
        no: edge(1, vec![]),
    };
    rejected(&f, "definition of value %0 in bb2 does not dominate bb1");

    f.blocks[1].params = vec![binding(1, B8)];
    f.blocks[1].term = Term::Return(vec![value(1)]);
    f.blocks[2].term = Term::Jump(edge(1, vec![value(0)]));
    f.blocks[0].term = Term::BranchIf {
        cond: imm(B1),
        yes: edge(2, vec![]),
        no: edge(1, vec![value(0)]),
    };
    rejected(&f, "definition of value %0 in bb2 does not dominate bb0");
}

#[test]
fn loop_edges_observe_definitions_at_the_source() {
    let mut f = function(vec![
        block(Term::Jump(edge(1, vec![value(0)]))),
        block(Term::BranchIf {
            cond: value(1),
            yes: edge(2, vec![]),
            no: edge(3, vec![value(2)]),
        }),
        block(Term::Jump(edge(1, vec![value(3)]))),
        block(Term::Return(vec![value(4)])),
    ]);
    f.params = vec![binding(0, B8), binding(1, B1)];
    f.returns = vec![B8];
    f.blocks[1].params = vec![binding(2, B8)];
    f.blocks[2].insts.push(Inst {
        results: vec![binding(3, B8)],
        op: Op::Binary(Binary::Add),
        args: vec![value(2), imm(B8)],
    });
    f.blocks[3].params = vec![binding(4, B8)];
    verify(&f).expect("loop header dominates its body and latch result is carried by an edge");

    f.blocks[0].term = Term::Jump(edge(1, vec![value(2)]));
    rejected(&f, "definition of value %2 in bb1 does not dominate bb0");
    f.blocks[0].term = Term::Jump(edge(1, vec![value(0)]));
    f.blocks[1].term = Term::BranchIf {
        cond: value(1),
        yes: edge(2, vec![]),
        no: edge(3, vec![value(3)]),
    };
    rejected(&f, "definition of value %3 in bb2 does not dominate bb1");
}

#[test]
fn irreducible_cycles_and_backedges_to_entry_do_not_add_dominators() {
    let mut f = function(vec![
        block(Term::BranchIf {
            cond: imm(B1),
            yes: edge(1, vec![]),
            no: edge(2, vec![]),
        }),
        block(Term::Jump(edge(2, vec![]))),
        block(Term::BranchIf {
            cond: value(0),
            yes: edge(1, vec![]),
            no: edge(0, vec![]),
        }),
    ]);
    f.blocks[1].insts.push(Inst {
        results: vec![binding(0, B1)],
        op: Op::Const(Bits::from_u64(B1, 0)),
        args: vec![],
    });
    rejected(&f, "definition of value %0 in bb1 does not dominate bb2");
    f.blocks[0].insts = std::mem::take(&mut f.blocks[1].insts);
    verify(&f).expect("entry dominates both paths even if it is itself a branch target");
}

#[test]
fn reject_missing_or_unreachable_blocks_and_entry_parameters() {
    rejected(&function(vec![]), "missing entry block");
    let mut f = function(vec![
        block(Term::TrapExit(TrapReason::Arch(7))),
        block(Term::TrapExit(TrapReason::Arch(8))),
    ]);
    rejected(&f, "unreachable block bb1");
    f.blocks[0].term = Term::Jump(edge(2, vec![]));
    rejected(&f, "nonexistent block bb2");
    f.blocks[0].term = Term::Jump(edge(1, vec![]));
    f.blocks[0].params = vec![binding(0, B32)];
    rejected(&f, "use function parameters");
}

#[test]
fn enforce_each_branch_argument_and_function_return_exactly() {
    let branch = |condition, yes, no| Term::BranchIf {
        cond: condition,
        yes: edge(1, yes),
        no: edge(1, no),
    };
    let mut f = function(vec![
        block(branch(imm(B1), vec![imm(B8)], vec![imm(B8)])),
        block(Term::Return(vec![value(0), imm(B16)])),
    ]);
    f.blocks[1].params = vec![binding(0, B8)];
    f.returns = vec![B8, B16];
    verify(&f).expect("both edges to the same block are correctly typed");

    f.blocks[0].term = branch(imm(B1), vec![imm(B8)], vec![]);
    rejected(&f, "expected 1 edge argument(s)");
    f.blocks[0].term = branch(imm(B1), vec![imm(B16)], vec![imm(B8)]);
    rejected(&f, "edge argument 0: expected bv8, found bv16");
    f.blocks[0].term = branch(imm(B8), vec![imm(B8)], vec![imm(B8)]);
    rejected(&f, "expected bv1, found bv8");
    f.blocks[0].term = Term::Jump(edge(1, vec![imm(B8)]));
    f.blocks[1].term = Term::Return(vec![value(0)]);
    rejected(&f, "expected 2 return value(s)");
    f.blocks[1].term = Term::Return(vec![imm(B16), value(0)]);
    rejected(&f, "return value 0: expected bv8, found bv16");
}

#[test]
fn enforce_call_continuations_and_machine_target_widths() {
    let mut f = function(vec![
        block(Term::Call {
            context: imm(B32),
            target: imm(B64),
            continuation: edge(1, vec![imm(B8)]),
        }),
        block(Term::IndirectJump {
            context: imm(B32),
            target: value(0),
        }),
    ]);
    f.blocks[1].params = vec![binding(0, B8)];
    verify(&f).expect("call has a well-typed continuation and indirect jump");

    let mut wrong = f.clone();
    wrong.blocks[0].term = Term::Call {
        context: imm(B64),
        target: imm(B64),
        continuation: edge(1, vec![imm(B8)]),
    };
    rejected(&wrong, "expected bv32, found bv64");
    wrong.blocks[0].term = Term::Call {
        context: imm(B32),
        target: imm(B64),
        continuation: edge(1, vec![value(0)]),
    };
    rejected(
        &wrong,
        "definition of value %0 in bb1 does not dominate bb0",
    );
    f.blocks[1].term = Term::IndirectJump {
        context: imm(B32),
        target: imm(bv(65)),
    };
    rejected(&f, "branch target requires at most 64 bits");
}

#[test]
fn verifier_checks_register_widths_across_blocks_and_event_results() {
    let id = RegId(5);
    let mut f = function(vec![
        block(Term::Jump(edge(1, vec![]))),
        block(Term::Return(vec![])),
    ]);
    f.blocks[0].insts.push(Inst {
        results: vec![binding(0, B8)],
        op: Op::ReadReg(id, B8),
        args: vec![],
    });
    f.blocks[1].insts.push(Inst {
        results: vec![],
        op: Op::WriteReg(id, B8),
        args: vec![value(0)],
    });
    verify(&f).expect("one storage width per register");

    f.blocks[1].insts[0].op = Op::WriteReg(id, B32);
    rejected(&f, "expected bv32, found bv8");
    f.blocks[1].insts[0].args[0] = imm(B32);
    rejected(&f, "inconsistent width for register 5");
    f.blocks[1].insts[0].op = Op::WriteReg(RegId(6), B32);
    verify(&f).expect("different registers may have different widths");
    f.blocks[1].insts[0].results = vec![binding(1, B32)];
    rejected(&f, "expected 0 result(s)");
}

#[test]
fn validate_memory_attributes_address_bounds_and_data_widths() {
    for endian in [Endian::Little, Endian::Big] {
        let access = Access {
            width: B16,
            endian,
            align: 8,
        };
        assert_eq!(result_widths(&Op::ReadMem(access), &[B32]), Ok(vec![B16]));
        assert_eq!(
            result_widths(&Op::WriteMem(access), &[B32, B16]),
            Ok(vec![])
        );
        assert!(result_widths(&Op::ReadMem(access), &[bv(65)]).is_err());
        assert!(result_widths(&Op::WriteMem(access), &[bv(65), B16]).is_err());
        assert!(result_widths(&Op::WriteMem(access), &[B32, B8]).is_err());
        for bad in [
            Access { align: 0, ..access },
            Access { align: 3, ..access },
            Access {
                width: bv(9),
                ..access
            },
        ] {
            assert!(result_widths(&Op::ReadMem(bad), &[B32]).is_err());
            assert!(result_widths(&Op::WriteMem(bad), &[B32, bad.width]).is_err());
        }
    }
}

#[test]
fn replay_effects_require_the_selected_layout_and_atomic_carrier() -> Result<(), Box<dyn std::error::Error>> {
    use ir_core::{ast::RegId, observation::*, text::parse, verify::{verify, verify_with_layout}};
    let slot = StatusSlot::new(0)?;
    let other = StatusSlot::new(1)?;
    assert!(StatusSlot::new(65536).is_err());
    let binding = StatusBinding::new(slot, RegId(65535));
    assert!(ReplayLayout::new([binding, StatusBinding::new(other, RegId(65535))], []).is_err());
    assert!(ReplayLayout::new([binding, StatusBinding::new(slot, RegId(2))], []).is_err());
    let layout = ReplayLayout::new([binding], [Width::B64])?;
    let f = parse("fn @replay(%arg:bv64) -> bv1 {
        entry:
            require_concrete[bv64] %arg
            invalidate[0]
            write_status[0] 1:bv1, 1:bv1
            require_valid[0]
            %r:bv1 = read_reg[65535, bv1]
            ret %r
    }")?;
    assert!(verify(&f).is_err());
    verify_with_layout(&f, &layout)?;
    assert_eq!(parse(&f.to_string())?, f);
    for bad in ["require_valid[1]", "invalidate[0] 1:bv1", "write_status[0] 1:bv1",
        "write_status[0] 1:bv8, 1:bv1", "write_status[0] 1:bv1, 1:bv8",
        "require_concrete[bv64] 0:bv32", "require_concrete[bv32] 0:bv32",
        "write_reg[65535, bv1] 1:bv1", "%r:bv1 = read_reg[65535, bv1]",
        "require_valid[0]\n invalidate[0]\n %r:bv1 = read_reg[65535, bv1]",
        "require_valid[0]\n barrier[1]\n %r:bv1 = read_reg[65535, bv1]",
        "%s:bv1 = invalidate[0]"] {
        let bad_ir = parse(&format!("fn @bad() -> () {{\nentry:\n {bad}\n ret\n}}"))?;
        assert!(verify_with_layout(&bad_ir, &layout).is_err(), "{bad}");
    }
    let policy = ExecutionPolicy::new(ir_core::MemoryContract::PreciseFaults, ReadPolicy::Fallible,
        Addressing::Flat, IoPolicy::Ordinary, HostBus::GenericBus);
    let second = StatusBinding::new(other, RegId(1));
    let a = ObservationContract::replay(policy, ReplayLayout::new([binding, second], [Width::B32, Width::B64])?)?;
    let b = ObservationContract::replay(policy, ReplayLayout::new([second, binding], [Width::B64, Width::B32])?)?;
    assert_eq!(a.descriptor(), b.descriptor());
    assert_ne!(a.descriptor(), ObservationContract::instruction(policy)?.descriptor());
    Ok(())
}
