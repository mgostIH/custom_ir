use ir_analysis::value::analyze;
use ir_core::ast::{Binding, Bits, Block, Endian};

use super::*;
use query::{Answer, Queries};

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

/// The projection, if one was built.
fn built(encoded: Encode<'_>) -> Option<Projection<'_>> {
    match encoded {
        Encode::Projected(projection) => Some(*projection),
        Encode::Unsupported | Encode::Loop | Encode::Limit(_) => None,
    }
}

fn projected(f: &Function, at: u32, args: &[&Operand]) -> Result<Projection<'static>, String> {
    built(encode(f, &analyze(f)?, BlockId(at), args, &ReadOnlyImage::new(&[])?, None, Limits::default())?)
        .ok_or_else(|| "expected a bounded projection".into())
}

/// The projection's queries, guard and outputs, after checking exactness.
fn queries(p: Projection<'_>, exact: bool, calls: usize) -> (Queries<'static>, Expr, Vec<Expr>, Expr) {
    assert_eq!(p.exact, exact);
    (Queries::new(p.solver, calls, 1_000_000), p.guard, p.outputs, p.imprecise)
}

/// Solves for `guard` with the outputs equal to `want`.
fn holds(q: &mut Queries, guard: Expr, outputs: &[Expr], want: &[u64]) -> Result<Answer, String> {
    let t = q.terms();
    let mut assumptions = vec![guard];
    for (&word, &want) in outputs.iter().zip(want) {
        let value = t.bv_u64(want, t.width(word));
        assumptions.push(t.eq(word, value));
    }
    q.solve(&assumptions)
}

/// Evaluates `roots` with `inputs` substituted for their variables.
fn evaluate(t: &mut Terms, roots: &[Expr], inputs: &[(Expr, u64)]) -> Vec<u64> {
    let pairs: Vec<(Expr, Expr)> = inputs.iter().map(|&(var, value)| (var, t.bv_u64(value, t.width(var)))).collect();
    t.substitute_pairs(roots, &pairs).into_iter().map(|r| {
        t.bool_value(r).map(u64::from).or_else(|| t.bv_value(r).map(|v| v.low_u64())).expect("ground term")
    }).collect()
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
    let (mut q, guard, outputs, _) = queries(p, true, 4);
    assert!(matches!(holds(&mut q, guard, &outputs, &[1, 9, 3])?, Answer::Sat(_)));
    assert!(matches!(holds(&mut q, guard, &outputs, &[0, 3, 9])?, Answer::Sat(_)));
    assert!(matches!(holds(&mut q, guard, &outputs, &[0, 9, 3])?, Answer::Unsat));
    assert!(matches!(holds(&mut q, guard, &outputs, &[1, 9, 9])?, Answer::Unsat));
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
    let (mut q, guard, outputs, _) = queries(p, true, 4);
    assert!(matches!(holds(&mut q, guard, &outputs, &[0, 6, 6])?, Answer::Sat(_)));
    assert!(matches!(holds(&mut q, guard, &outputs, &[0, 6, 7])?, Answer::Unsat));
    assert!(matches!(holds(&mut q, guard, &outputs, &[1, 6, 42])?, Answer::Sat(_)));
    assert!(matches!(holds(&mut q, guard, &outputs, &[1, 6, 6])?, Answer::Unsat));
    Ok(())
}

#[test]
fn side_cycle_does_not_remove_other_arm_but_cycle_to_site_is_rejected() -> Result<(), String> {
    let branch = block(Term::BranchIf { cond: value(0), yes: edge(1, vec![]), no: edge(2, vec![]) });
    let closed = block(Term::Jump(edge(1, vec![])));
    let exit = block(Term::Return(vec![value(0)]));
    let f = function(vec![binding(0, Width::B1)], vec![Width::B1], vec![branch, closed, exit]);
    let p = projected(&f, 2, &[&value(0)])?;
    let (mut q, guard, outputs, _) = queries(p, true, 2);
    assert!(matches!(holds(&mut q, guard, &outputs, &[0])?, Answer::Sat(_)));
    assert!(matches!(holds(&mut q, guard, &outputs, &[1])?, Answer::Unsat));
    let facts = analyze(&f)?;
    let image = ReadOnlyImage::new(&[])?;
    assert!(matches!(encode(&f, &facts, BlockId(1), &[&value(0)], &image, None, Limits::default())?, Encode::Loop));
    assert!(matches!(encode(&f, &facts, BlockId(3), &[&value(0)], &image, None, Limits::default())?, Encode::Unsupported));
    let limits = Limits { max_blocks: 1, ..Limits::default() };
    assert!(matches!(encode(&f, &facts, BlockId(2), &[&value(0)], &image, None, limits)?, Encode::Limit(Budget::Blocks)));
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
    let (mut q, guard, outputs, imprecise) = queries(p, false, 3);
    let set = crate::word::is_set(q.terms(), outputs[0]);
    let clear = q.terms().not(set);
    assert!(matches!(q.solve(&[imprecise, set])?, Answer::Sat(_)));
    assert!(matches!(q.solve(&[imprecise, clear])?, Answer::Unsat));
    assert!(matches!(holds(&mut q, guard, &outputs, &[0, 6])?, Answer::Sat(_)));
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
        let (mut q, _, _, imprecise) = queries(p, !opaque, 1);
        assert_eq!(matches!(q.solve(&[imprecise])?, Answer::Sat(_)), opaque, "{:?}", f.blocks[0].insts[0].op);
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
        let p = built(encode(&f, &analyze(&f)?, BlockId(1), &[&value(0), &value(3)], &image, None, Limits::default())?)
            .ok_or("expected ROM projection")?;
        let exact = p.exact;
        let (mut q, guard, outputs, imprecise) = queries(p, exact, 3);
        assert!(matches!(holds(&mut q, guard, &outputs, &[2, 13])?, Answer::Sat(_)));
        assert!(matches!(holds(&mut q, guard, &outputs, &[2, 7])?, Answer::Unsat));
        if guarded {
            assert!(matches!(q.solve(&[imprecise])?, Answer::Unsat));
        } else {
            assert!(!exact);
            assert!(matches!(q.solve(&[imprecise])?, Answer::Sat(_)));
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
    assert!(matches!(encode(&f, &facts, BlockId(0), &[&value(0)], &image, None, Limits::default())?, Encode::Limit(Budget::Gates)));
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
    let mut t = Terms::new();
    let (a, b) = (t.declare_bv("a", 4), t.declare_bv("b", 4));
    let scalar = constraints::scalar(&mut t, a, fact);
    let relations = [
        Relation::Ult,
        Relation::Ule,
        Relation::Slt,
        Relation::Sle,
        Relation::Eq,
        Relation::Ne,
    ].map(|r| constraints::relation(&mut t, a, b, r));
    for lhs in 0..16 {
        for rhs in 0..16 {
            let mut roots = vec![scalar];
            roots.extend(relations);
            let values = evaluate(&mut t, &roots, &[(a, lhs), (b, rhs)]);
            let signed = |x| (x ^ 8) as i32 - 8;
            let want = [
                lhs < rhs,
                lhs <= rhs,
                signed(lhs) < signed(rhs),
                signed(lhs) <= signed(rhs),
                lhs == rhs,
                lhs != rhs,
            ];
            assert_eq!(values[0] == 1, fact.contains(lhs));
            assert_eq!(values[1..].iter().map(|&v| v == 1).collect::<Vec<_>>(), want);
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
            name: "test",
            stack_pointer: reg,
            program_counter: None,
            stack_alignment: alignment,
            entry_stack: None, open_call_flags: &[],
            call_return_stack_adjust: 0,
            call_stack_home: 0,
            pointer_width: width,
            pointer_displacement: displacement,
            return_address: arch_common::ReturnAddress::None,
            literal_pool_address: None,
            code_pointer: arch_common::CodePointerKind::None,
            args: &[],
            results: &[],
            fp_args: &[],
            fp_results: &[],
            arg_banks: arch_common::ArgBankLayout::Independent,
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
        let image = ReadOnlyImage::new(&[])?;
        let p = built(encode(&f, &analyze(&f)?, BlockId(0), &[&value(2)], &image, Some(&recover(&f, &abi)?), Limits::default())?)
            .ok_or("expected private spill projection")?;
        assert!(p.exact, "{displacement:?}, depth {depth}");
        let (mut q, guard, outputs, _) = queries(p, true, 1);
        let answer = holds(&mut q, guard, &outputs, &[42])?;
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
