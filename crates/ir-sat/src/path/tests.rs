use ir_analysis::value::analyze;
use ir_core::ast::{Binding, Bits, Block, Endian};

use super::*;
use crate::query::{Answer, Queries};

fn value(id: u32) -> Operand {
    Operand::Value(ValueId(id))
}

fn imm(width: Width, n: u64) -> Operand {
    Operand::Imm(Bits::from_u64(width, n))
}

fn binding(id: u32, width: Width) -> Binding {
    Binding { id: ValueId(id), width }
}

fn edge(to: u32, args: Vec<Operand>) -> Edge {
    Edge { block: BlockId(to), args }
}

fn block(term: Term) -> Block {
    Block { params: Vec::new(), insts: Vec::new(), term }
}

fn function(params: Vec<Binding>, returns: Vec<Width>, blocks: Vec<Block>) -> Function {
    Function { name: "paths".into(), params, returns, blocks }
}

fn projected(f: &Function, at: u32, args: &[&Operand]) -> Result<Projection, String> {
    encode(f, &analyze(f)?, BlockId(at), args, &ReadOnlyImage::new(&[])?, None, Limits::default())?
        .ok_or_else(|| "expected a bounded projection".into())
}

fn outputs_are(p: &Projection, want: &[u64]) -> Vec<Lit> {
    let mut assumptions = vec![p.guard];
    for (word, &want) in p.outputs.iter().zip(want) {
        assumptions.extend(word.iter().enumerate().map(|(i, &bit)| {
            if want & (1 << i) != 0 { bit } else { !bit }
        }));
    }
    assumptions
}

#[test]
fn same_destination_edges_select_parallel_phi_arguments() -> Result<(), String> {
    let bits = Width::B8;
    let entry = block(Term::BranchIf {
        cond: value(0),
        yes: edge(1, vec![imm(bits, 9), imm(bits, 3)]),
        no: edge(1, vec![imm(bits, 3), imm(bits, 9)]),
    });
    let join = Block { params: vec![binding(1, bits), binding(2, bits)], ..block(Term::Return(vec![value(1), value(2)])) };
    let f = function(vec![binding(0, Width::B1)], vec![bits, bits], vec![entry, join]);
    let p = projected(&f, 1, &[&value(0), &value(1), &value(2)])?;
    assert!(p.exact);
    let mut q = Queries::new(&p.aig, 4, 1_000_000)?;
    assert!(matches!(q.solve(&outputs_are(&p, &[1, 9, 3]))?, Answer::Sat(_)));
    assert!(matches!(q.solve(&outputs_are(&p, &[0, 3, 9]))?, Answer::Sat(_)));
    assert!(matches!(q.solve(&outputs_are(&p, &[0, 9, 3]))?, Answer::Unsat));
    assert!(matches!(q.solve(&outputs_are(&p, &[1, 9, 9]))?, Answer::Unsat));
    Ok(())
}

#[test]
fn stable_entry_register_survives_arm_without_write() -> Result<(), String> {
    let width = Width::B8;
    let reg = RegId(0);
    let read = |id| Inst { results: vec![binding(id, width)], op: Op::ReadReg(reg, width), args: vec![] };
    let entry = Block { insts: vec![read(1)], ..block(Term::BranchIf { cond: value(0), yes: edge(1, vec![]), no: edge(2, vec![]) }) };
    let write = Block { insts: vec![Inst { results: vec![], op: Op::WriteReg(reg, width), args: vec![imm(width, 42)] }], ..block(Term::Jump(edge(3, vec![]))) };
    let skip = block(Term::Jump(edge(3, vec![])));
    let join = Block { insts: vec![read(2)], ..block(Term::Return(vec![value(1), value(2)])) };
    let f = function(vec![binding(0, Width::B1)], vec![width, width], vec![entry, write, skip, join]);
    let p = projected(&f, 3, &[&value(0), &value(1), &value(2)])?;
    assert!(p.exact);
    let mut q = Queries::new(&p.aig, 4, 1_000_000)?;
    assert!(matches!(q.solve(&outputs_are(&p, &[0, 6, 6]))?, Answer::Sat(_)));
    assert!(matches!(q.solve(&outputs_are(&p, &[0, 6, 7]))?, Answer::Unsat));
    assert!(matches!(q.solve(&outputs_are(&p, &[1, 6, 42]))?, Answer::Sat(_)));
    assert!(matches!(q.solve(&outputs_are(&p, &[1, 6, 6]))?, Answer::Unsat));
    Ok(())
}

#[test]
fn side_cycle_does_not_remove_other_arm_but_cycle_to_site_is_rejected() -> Result<(), String> {
    let branch = block(Term::BranchIf { cond: value(0), yes: edge(1, vec![]), no: edge(2, vec![]) });
    let closed = block(Term::Jump(edge(1, vec![])));
    let exit = block(Term::Return(vec![value(0)]));
    let f = function(vec![binding(0, Width::B1)], vec![Width::B1], vec![branch, closed, exit]);
    let p = projected(&f, 2, &[&value(0)])?;
    assert!(p.exact);
    let mut q = Queries::new(&p.aig, 2, 1_000_000)?;
    assert!(matches!(q.solve(&outputs_are(&p, &[0]))?, Answer::Sat(_)));
    assert!(matches!(q.solve(&outputs_are(&p, &[1]))?, Answer::Unsat));
    let facts = analyze(&f)?;
    let image = ReadOnlyImage::new(&[])?;
    for at in [BlockId(1), BlockId(3)] {
        assert!(matches!(encode_detailed(&f, &facts, at, &[&value(0)], &image, None, Limits::default())?, Encode::Unsupported));
    }
    let limits = Limits { max_blocks: 1, ..Limits::default() };
    assert!(matches!(encode_detailed(&f, &facts, BlockId(2), &[&value(0)], &image, None, limits)?, Encode::Limit));
    Ok(())
}

#[test]
fn opaque_path_loss_is_guarded() -> Result<(), String> {
    let branch = block(Term::BranchIf { cond: value(0), yes: edge(1, vec![]), no: edge(2, vec![]) });
    let read = Block {
        insts: vec![Inst { results: vec![binding(1, Width::B8)], op: Op::DeviceRead(0, Width::B8), args: vec![] }],
        ..block(Term::Jump(edge(3, vec![value(1)])))
    };
    let skip = block(Term::Jump(edge(3, vec![imm(Width::B8, 6)])));
    let exit = Block { params: vec![binding(2, Width::B8)], ..block(Term::Return(vec![value(2)])) };
    let f = function(vec![binding(0, Width::B1)], vec![Width::B8], vec![branch, read, skip, exit]);
    let p = projected(&f, 3, &[&value(0), &value(2)])?;
    assert!(!p.exact);
    let mut q = Queries::new(&p.aig, 3, 1_000_000)?;
    assert!(matches!(q.solve(&[p.imprecise, p.outputs[0][0]])?, Answer::Sat(_)));
    assert!(matches!(q.solve(&[p.imprecise, !p.outputs[0][0]])?, Answer::Unsat));
    assert!(matches!(q.solve(&outputs_are(&p, &[0, 6]))?, Answer::Sat(_)));
    Ok(())
}

#[test]
fn ordinary_stores_are_not_opaque_events() -> Result<(), String> {
    let b8 = Width::B8;
    for (op, args, opaque) in [
        (Op::WriteMem(Access { width: b8, endian: Endian::Little, align: 1 }),
            vec![imm(Width::B32, 0), value(0)], false),
        (Op::DeviceWrite(1, b8), vec![value(0)], true),
        (Op::Barrier(ir_core::ast::BarrierReason::Fence), vec![], true),
        (Op::Trap(ir_core::ast::TrapReason::Arch(7)), vec![], true),
    ] {
        let effect = Inst { results: vec![], op, args };
        let entry = Block {
            insts: vec![effect],
            ..block(Term::Return(vec![value(0)]))
        };
        let f = function(vec![binding(0, b8)], vec![b8], vec![entry]);
        let p = projected(&f, 0, &[&value(0)])?;
        assert_eq!(p.exact, !opaque, "{:?}", f.blocks[0].insts[0].op);
        assert_eq!(p.aig.solve(&[p.imprecise])?.is_some(), opaque);
    }
    Ok(())
}

#[test]
fn rom_holes_are_kept_in_the_imprecise_guard() -> Result<(), String> {
    let b2 = Width::new(2).ok_or("invalid test width")?;
    let address = Inst {
        results: vec![binding(1, Width::B32)],
        op: Op::ZExt(Width::B32),
        args: vec![value(0)],
    };
    let odd = Inst {
        results: vec![binding(2, Width::B1)],
        op: Op::Extract {
            lo: 0,
            width: Width::B1,
        },
        args: vec![value(0)],
    };
    let load = Inst {
        results: vec![binding(3, Width::B8)],
        op: Op::ReadMem(Access {
            width: Width::B8,
            endian: Endian::Little,
            align: 1,
        }),
        args: vec![value(1)],
    };
    let ranges: [(u64, &[u8]); 2] = [(0, &[7]), (2, &[13])];
    let image = ReadOnlyImage::new(&ranges)?;
    for guarded in [true, false] {
        let entry_term = if guarded {
            Term::BranchIf {
                cond: value(2),
                yes: edge(2, vec![]),
                no: edge(1, vec![]),
            }
        } else {
            Term::Jump(edge(1, vec![]))
        };
        let mut blocks = vec![
            Block {
                insts: vec![address.clone(), odd.clone()],
                ..block(entry_term)
            },
            Block {
                insts: vec![load.clone()],
                ..block(Term::Return(vec![value(3)]))
            },
        ];
        if guarded {
            blocks.push(block(Term::Return(vec![imm(Width::B8, 0)])));
        }
        let f = function(vec![binding(0, b2)], vec![Width::B8], blocks);
        let p = encode(
            &f,
            &analyze(&f)?,
            BlockId(1),
            &[&value(0), &value(3)],
            &image,
            None,
            Limits::default(),
        )?
        .ok_or("expected ROM projection")?;
        let mut q = Queries::new(&p.aig, 3, 1_000_000)?;
        assert!(matches!(q.solve(&outputs_are(&p, &[2, 13]))?, Answer::Sat(_)));
        assert!(matches!(q.solve(&outputs_are(&p, &[2, 7]))?, Answer::Unsat));
        if guarded {
            assert!(matches!(q.solve(&[p.imprecise])?, Answer::Unsat));
        } else {
            assert!(!p.exact);
            assert!(matches!(q.solve(&[p.imprecise])?, Answer::Sat(_)));
        }
    }
    Ok(())
}

#[test]
fn massive_constant_division_hits_work_limit_before_blasting() -> Result<(), String> {
    let width = Width::new(u16::MAX).ok_or("invalid test width")?;
    let inst = Inst {
        results: vec![binding(0, width)],
        op: Op::Binary(Binary::UDiv),
        args: vec![imm(width, 1), imm(width, 1)],
    };
    let f = function(vec![], vec![width], vec![Block { insts: vec![inst], ..block(Term::Return(vec![value(0)])) }]);
    let facts = analyze(&f)?;
    let image = ReadOnlyImage::new(&[])?;
    assert!(matches!(encode_detailed(&f, &facts, BlockId(0), &[&value(0)], &image, None, Limits::default())?, Encode::Limit));
    Ok(())
}

#[test]
fn scalar_and_order_constraints_match_concrete_bits() -> Result<(), String> {
    use ir_analysis::value::Relation;
    let b4 = Width::new(4).ok_or("invalid test width")?;
    let fact = AbsVal::top(b4)
        .restrict_unsigned(2, 13)
        .and_then(|f| f.restrict_signed(-5, 5))
        .and_then(|f| f.restrict_known_bits(1, 0))
        .ok_or("inconsistent test domain")?;
    let mut aig = Aig::default();
    let (a, b) = (aig.fresh(b4), aig.fresh(b4));
    let scalar = constraints::scalar(&mut aig, &a, fact);
    let relations = [
        Relation::Ult,
        Relation::Ule,
        Relation::Slt,
        Relation::Sle,
        Relation::Eq,
        Relation::Ne,
    ].map(|r| constraints::relation(&mut aig, &a, &b, r));
    for lhs in 0..16 {
        for rhs in 0..16 {
            let inputs = std::array::from_fn::<_, 8, _>(|i| {
                (if i < 4 { lhs } else { rhs }) & (1 << (i % 4)) != 0
            });
            let model = aig.evaluate(&inputs)?;
            let signed = |x| (x ^ 8) as i32 - 8;
            let want = [
                lhs < rhs,
                lhs <= rhs,
                signed(lhs) < signed(rhs),
                signed(lhs) <= signed(rhs),
                lhs == rhs,
                lhs != rhs,
            ];
            assert_eq!(model.get(scalar), fact.contains(lhs));
            assert_eq!(relations.map(|lit| model.get(lit)), want);
        }
    }
    Ok(())
}

#[test]
fn private_spills_require_an_abi_valid_entry_stack() -> Result<(), String> {
    use arch_common::{Abi, PointerDisplacement};
    use ir_analysis::frame::recover;

    let b4 = Width::new(4).ok_or("invalid test width")?;
    let offset_cases = [
        (PointerDisplacement::Native, 16, 8, 8, true),
        (PointerDisplacement::Native, 16, 8, 4, false),
        (PointerDisplacement::SignExtended(b4), 1, 1, 4, true),
        (PointerDisplacement::SignExtended(b4), 1, 1, 8, false),
    ];
    let width = Width::B8;
    let reg = RegId(7);
    for (displacement, alignment, access_alignment, depth, reachable) in offset_cases {
        let abi = Abi {
            stack_pointer: reg,
            stack_alignment: alignment,
            call_return_stack_adjust: 0,
            call_stack_home: 0,
            pointer_width: width,
            pointer_displacement: displacement,
            return_address: arch_common::ReturnAddress::None,
            literal_pool_address: None,
            args: &[],
            results: &[],
            callee_saved: &[],
        };
        let access = Access {
            width,
            endian: Endian::Little,
            align: access_alignment,
        };
        let insts = vec![
            Inst {
                results: vec![binding(0, width)],
                op: Op::ReadReg(reg, width),
                args: vec![],
            },
            Inst {
                results: vec![binding(1, width)],
                op: Op::Binary(Binary::Sub),
                args: vec![value(0), imm(width, depth)],
            },
            Inst {
                results: vec![],
                op: Op::WriteMem(access),
                args: vec![value(1), imm(width, 42)],
            },
            Inst {
                results: vec![binding(2, width)],
                op: Op::ReadMem(access),
                args: vec![value(1)],
            },
        ];
        let f = function(
            vec![],
            vec![width],
            vec![Block { insts, ..block(Term::Return(vec![value(2)])) }],
        );
        let p = encode(
            &f,
            &analyze(&f)?,
            BlockId(0),
            &[&value(2)],
            &ReadOnlyImage::new(&[])?,
            Some(&recover(&f, &abi)?),
            Limits::default(),
        )?
        .ok_or("expected private spill projection")?;
        assert!(p.exact, "{displacement:?}, depth {depth}");
        let mut q = Queries::new(&p.aig, 1, 1_000_000)?;
        let answer = q.solve(&outputs_are(&p, &[42]))?;
        assert!(
            if reachable {
                matches!(answer, Answer::Sat(_))
            } else {
                matches!(answer, Answer::Unsat)
            },
            "{displacement:?}, depth {depth}: {answer:?}"
        );
    }
    Ok(())
}
