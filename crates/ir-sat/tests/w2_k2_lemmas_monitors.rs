//! End-to-end gates against original IR. No caller-supplied execution or
//! postcondition can issue stream-refinement evidence.
use arch_common::MachineTarget;
use ir_core::{
    ast::{BlockId, ContextId as Mode, RegId, ValueId},
    provenance::Address,
};
use ir_sat::{
    proof::*,
    receipt::{MachineKind, Program},
};
use std::num::NonZeroU16;

type Test = Result<(), Box<dyn std::error::Error>>;

fn program(pc: u64, ir: &str) -> Result<Program, Error> {
    let body = ir_core::text::parse(ir).map_err(Error::Unsupported)?;
    Program::supplied(
        Address {
            context: Mode(0),
            pc,
        },
        MachineKind::X86SysVElf64,
        MachineTarget::X86_SYSV.abi(),
        body,
    )
    .map_err(Error::Unsupported)
}

fn bv(raw: &mut RawExprArena, n: u64, width: u32) -> ExprId {
    raw.bv(BvVal::from_u64(n, width))
}

fn parameter(raw: &mut RawExprArena, width: u16) -> Result<TypedParameter, Error> {
    let sort = RawSort::bv(width)?;
    Ok(TypedParameter {
        declaration: raw.declare("x", sort),
        sort,
    })
}

fn double(raw: &mut RawExprArena) -> Result<LemmaStatement, Error> {
    let p = parameter(raw, 8)?;
    let x = p.declaration.expr();
    let one = bv(raw, 1, 8);
    Ok(LemmaStatement {
        parameters: Box::new([p]),
        premises: Box::default(),
        lhs: raw.apply(RawOp::Add, &[x, x])?,
        rhs: raw.apply(RawOp::Shl, &[x, one])?,
    })
}

#[test]
fn open_arithmetic_equation_at_two_machine_sites_and_as_a_dependency() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let stmt = double(&mut raw)?;
    let formal = stmt.parameters[0].declaration;
    let lemma = stmt.prove(&raw, &mut s, &[])?;
    let body = program(
        1,
        "fn @sites(%0:bv8) -> bv8 {
        entry: jump second(%0)
        second(%1:bv8): ret %1
    }",
    )?;
    let mut plan = Procedure::new(&mut s, &body)?;
    for (i, direction) in [(0, Direction::Forward), (1, Direction::Reverse)] {
        let local = parameter(&mut raw, 8)?;
        let x = local.declaration.expr();
        let app = lemma.use_lemma(&mut raw, &mut s, &[(formal, x)], &[], direction)?;
        let one = bv(&mut raw, 1, 8);
        let sum = raw.apply(RawOp::Add, &[x, x])?;
        let shift = raw.apply(RawOp::Shl, &[x, one])?;
        assert_eq!(
            app.conclusion(),
            if i == 0 { (sum, shift) } else { (shift, sum) }
        );
        let bindings = MachineBindings::from([(MachineSlot::Value(ValueId(i)), local.declaration)]);
        plan.use_lemma(&mut s, &raw, BlockId(i), "double", &app, &bindings)?;
        let derived = LemmaStatement {
            parameters: Box::new([local]),
            premises: Box::default(),
            lhs: shift,
            rhs: sum,
        }
        .prove(&raw, &mut s, &[app])?;
        assert_eq!(derived.dependencies(), &[lemma.id()]);
        assert_ne!(derived.id(), lemma.id());
    }
    let x = plan.entry().value(ValueId(0))?;
    plan.ensures
        .assert("actual return", s.eq(plan.exit().returns()[0], x));
    plan.check(&mut s, 2)?;
    Ok(())
}

#[test]
fn every_guard_is_required_both_locally_and_at_the_machine_site() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let p = parameter(&mut raw, 8)?;
    let x = p.declaration.expr();
    let zero = bv(&mut raw, 0, 8);
    let top = bv(&mut raw, 128, 8);
    let positive = raw.apply(RawOp::Ult, &[zero, x])?;
    let small = raw.apply(RawOp::Ult, &[x, top])?;
    let sum = raw.apply(RawOp::Add, &[x, x])?;
    let wide = raw.apply(RawOp::Zext(8), &[x])?;
    let stmt = LemmaStatement {
        parameters: Box::new([p]),
        premises: Box::new([positive, small]),
        lhs: raw.apply(RawOp::Zext(8), &[sum])?,
        rhs: raw.apply(RawOp::Add, &[wide, wide])?,
    };
    let lemma = stmt.clone().prove(&raw, &mut s, &[])?;
    let pairs = [(p.declaration, x)];
    for context in [&[][..], &[positive], &[small]] {
        assert!(matches!(
            lemma.use_lemma(&mut raw, &mut s, &pairs, context, Direction::Forward),
            Err(Error::Refuted { .. })
        ));
    }
    let guard = raw.apply(RawOp::And, &[positive, small])?;
    let app = lemma.use_lemma(&mut raw, &mut s, &pairs, &[guard], Direction::Reverse)?;
    let unguarded = LemmaStatement {
        premises: Box::default(),
        ..stmt
    };
    assert!(matches!(
        unguarded.prove(&raw, &mut s, std::slice::from_ref(&app)),
        Err(Error::InvalidContext)
    ));
    let body = program(1, "fn @id(%0:bv8) -> bv8 { entry: ret %0 }")?;
    let mut plan = Procedure::new(&mut s, &body)?;
    let bindings = MachineBindings::from([(MachineSlot::Value(ValueId(0)), p.declaration)]);
    plan.use_lemma(&mut s, &raw, BlockId(0), "guarded double", &app, &bindings)?;
    assert!(
        matches!(plan.check(&mut s, 1), Err(Error::Diagnostic(d)) if d.clause == "guarded double")
    );
    let input = plan.entry().value(ValueId(0))?;
    let five = s.bv_u64(5, 8);
    plan.requested = s.eq(input, five);
    plan.check(&mut s, 1)?;
    Ok(())
}

#[test]
fn wrong_width_wrong_arity_and_foreign_identities_fail_closed() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let stmt = double(&mut raw)?;
    let x = stmt.parameters[0].declaration;
    let lemma = stmt.prove(&raw, &mut s, &[])?;
    let wide = bv(&mut raw, 1, 16);
    let mut foreign = RawExprArena::new();
    let other = bv(&mut foreign, 1, 8);
    for pairs in [
        &[][..],
        &[(x, wide)],
        &[(x, other)],
        &[(x, x.expr()), (x, x.expr())],
    ] {
        assert!(matches!(
            lemma.use_lemma(&mut raw, &mut s, pairs, &[], Direction::Forward),
            Err(Error::InvalidTerm)
        ));
    }
    let mut wrong = Solver::new();
    assert!(matches!(
        lemma.use_lemma(
            &mut raw,
            &mut wrong,
            &[(x, x.expr())],
            &[],
            Direction::Forward
        ),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn universal_index_cannot_escape_even_inside_an_erased_replacement() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let stmt = double(&mut raw)?;
    let x = stmt.parameters[0].declaration;
    let lemma = stmt.prove(&raw, &mut s, &[])?;
    let j = raw.binder("x", RawSort::bv(8)?).expr();
    let erased = raw.apply(RawOp::BvXor, &[j, j])?;
    for arg in [j, erased] {
        assert!(matches!(
            lemma.use_lemma(&mut raw, &mut s, &[(x, arg)], &[], Direction::Forward),
            Err(Error::IndexCapture)
        ));
    }
    Ok(())
}

#[test]
fn substitution_is_simultaneous_and_declared_parameters_are_exact() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let a = parameter(&mut raw, 8)?;
    let b = parameter(&mut raw, 8)?;
    let (x, y) = (a.declaration.expr(), b.declaration.expr());
    let lhs = raw.apply(RawOp::Add, &[x, y])?;
    let rhs = raw.apply(RawOp::Add, &[y, x])?;
    let lemma = LemmaStatement {
        parameters: Box::new([a, b]),
        premises: Box::default(),
        lhs,
        rhs,
    }
    .prove(&raw, &mut s, &[])?;
    let app = lemma.use_lemma(
        &mut raw,
        &mut s,
        &[(b.declaration, x), (a.declaration, y)],
        &[],
        Direction::Forward,
    )?;
    assert_eq!(app.conclusion(), (rhs, lhs));
    assert!(matches!(
        lemma.use_lemma(
            &mut raw,
            &mut s,
            &[(a.declaration, y), (a.declaration, x)],
            &[],
            Direction::Forward
        ),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn lemma_discharge_rejects_bad_scope_sorts_vacuity_false_claims_and_ambient_assertions() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let stmt = double(&mut raw)?;
    let hidden = parameter(&mut raw, 8)?.declaration.expr();
    let erased = raw.apply(RawOp::Eq, &[hidden, hidden])?;
    let invalid = LemmaStatement {
        premises: Box::new([erased]),
        ..stmt.clone()
    };
    assert!(matches!(
        invalid.prove(&raw, &mut s, &[]),
        Err(Error::UnboundVariable(_))
    ));
    let falsehood = raw.boolean(false);
    let empty = LemmaStatement {
        premises: Box::new([falsehood]),
        ..stmt.clone()
    };
    assert!(matches!(
        empty.prove(&raw, &mut s, &[]),
        Err(Error::EmptyDomain(Origin::Entry))
    ));
    let ill_typed = LemmaStatement {
        rhs: falsehood,
        ..stmt.clone()
    };
    assert!(matches!(
        ill_typed.prove(&raw, &mut s, &[]),
        Err(Error::InvalidTerm)
    ));
    let false_eq = LemmaStatement {
        rhs: bv(&mut raw, 0, 8),
        ..stmt.clone()
    };
    assert!(matches!(
        false_eq.prove(&raw, &mut s, &[]),
        Err(Error::Refuted { .. })
    ));
    let lemma = stmt.clone().prove(&raw, &mut s, &[])?;
    let p = stmt.parameters[0].declaration;
    let bad = s.ff();
    s.assert(bad);
    assert!(matches!(
        stmt.prove(&raw, &mut s, &[]),
        Err(Error::AmbientAssertions)
    ));
    assert!(matches!(
        lemma.use_lemma(&mut raw, &mut s, &[(p, p.expr())], &[], Direction::Forward),
        Err(Error::AmbientAssertions)
    ));
    Ok(())
}

fn budget(limits: Work) -> AttemptBudget {
    AttemptBudget::new(limits, u64::MAX)
}

#[test]
fn guarded_lemma_checks_share_one_attempt_and_rewrite_without_reproof() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let x = parameter(&mut raw, 8)?;
    let formal = x.declaration.expr();
    let zero = bv(&mut raw, 0, 8);
    let one = bv(&mut raw, 1, 8);
    let nonzero = raw.apply(RawOp::Ult, &[zero, formal])?;
    let statement = LemmaStatement {
        parameters: Box::new([x]),
        premises: Box::new([nonzero]),
        lhs: raw.apply(RawOp::UDiv, &[formal, formal])?,
        rhs: one,
    };
    let one_query = Work {
        checker_work: 1,
        ..Work::UNLIMITED
    };
    let mut attempt = budget(one_query);
    // The satisfiability witness must not reset the allowance for refutation.
    assert!(matches!(
        statement
            .clone()
            .prove_with_budget(&raw, &mut s, &[], &mut attempt),
        Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
    ));
    let mut attempt = budget(Work {
        checker_work: 3,
        ..Work::UNLIMITED
    });
    let lemma = statement.prove_with_budget(&raw, &mut s, &[], &mut attempt)?;
    let y = parameter(&mut raw, 8)?.declaration;
    let five = bv(&mut raw, 5, 8);
    let guard = raw.apply(RawOp::Eq, &[y.expr(), five])?;
    let pairs = [(x.declaration, y.expr())];
    // Two queries proved the lemma; the third inhabits the local context.
    // Implication of the instantiated guard still needs its own query.
    assert!(matches!(
        lemma.use_lemma_with_budget(
            &mut raw,
            &mut s,
            &pairs,
            &[guard],
            Direction::Forward,
            &mut attempt
        ),
        Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
    ));
    let app = lemma.use_lemma(&mut raw, &mut s, &pairs, &[guard], Direction::Forward)?;
    let quotient = raw.apply(RawOp::UDiv, &[y.expr(), y.expr()])?;
    let root = raw.apply(RawOp::Add, &[quotient, quotient])?;
    let expected = raw.apply(RawOp::Add, &[one, one])?;
    // The spent checker allowance suffices for congruence and site binding.
    let derived = app.rewrite(&mut raw, root, &mut attempt)?;
    assert_eq!(derived.conclusion(), (root, expected));
    assert_eq!(derived.context(), &[guard]);
    assert!(matches!(
        app.rewrite(&mut raw, expected, &mut attempt),
        Err(Error::InvalidTerm)
    ));
    let body = program(1, "fn @id(%0:bv8) -> bv8 { entry: ret %0 }")?;
    let mut plan = Procedure::new(&mut s, &body)?;
    let slot = MachineBindings::from([(MachineSlot::Value(ValueId(0)), y)]);
    let site = plan.use_lemma_with_budget(
        &mut s,
        &raw,
        BlockId(0),
        "five",
        &derived,
        &slot,
        &mut attempt,
    )?;
    let actual = plan.entry().value(ValueId(0))?;
    let five = s.bv_u64(5, 8);
    let at_five = s.eq(actual, five);
    assert_eq!(site.guard().term(&s)?, at_five);
    assert_eq!(site.lemma(), lemma.id());
    let (block, owner) = site.site();
    assert_eq!(block, BlockId(0));
    assert_eq!(owner.term(&s)?, plan.entry().ram());
    let other = Procedure::new(&mut s, &body)?;
    assert_ne!(owner.term(&s)?, other.entry().ram());
    assert_eq!(owner.term(&Solver::new()), Err(Error::InvalidTerm));
    assert_eq!(
        site.consequence().term(&Solver::new()),
        Err(Error::InvalidTerm)
    );
    let fact = site.consequence().term(&s)?;
    let division = s.bvudiv(actual, actual);
    let sum = s.bvadd(division, division);
    let two = s.bv_u64(2, 8);
    let equality = s.eq(sum, two);
    assert_eq!(fact, s.implies(at_five, equality));
    // The only new machine obligation is the guard, never a second proof
    // of the division identity.
    let point = plan.point(&mut s, BlockId(0))?;
    assert_eq!(point.clauses.assertions(), &[("five".into(), at_five)]);
    plan.requested = at_five;
    plan.check(&mut s, 1)?;
    Ok(())
}

#[test]
fn raw_equation_uses_exact_existing_linear_map_columns() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let x = parameter(&mut raw, 2)?;
    let swap = LinearMap::new(vec![BvVal::from_u64(2, 2), BvVal::from_u64(1, 2)])?;
    let once = swap.apply_raw(&mut raw, x.declaration.expr())?;
    let twice = swap.apply_raw(&mut raw, once)?;
    let direct = swap
        .then(&swap)?
        .apply_raw(&mut raw, x.declaration.expr())?;
    let equation = LemmaStatement {
        parameters: Box::new([x]),
        premises: Box::default(),
        lhs: twice,
        rhs: direct,
    };
    equation.clone().prove(&raw, &mut s, &[])?;
    assert!(matches!(
        LemmaStatement {
            lhs: once,
            ..equation
        }
        .prove(&raw, &mut s, &[]),
        Err(Error::Refuted { .. })
    ));
    Ok(())
}

const SUM: &str = "fn @sum() -> bv64 {
entry:
 %0:bv8 = read_mem[bv8, le, align=1] 4096:bv64
 %1:bv8 = read_mem[bv8, le, align=1] 4097:bv64
 %2:bv8 = add %0, %1
 %3:bv64 = zext[bv64] %2
 ret %3
}";
const SCALAR: &str = "fn @scalar() -> bv64 {
entry:
 %0:bv8 = read_mem[bv8, le, align=1] 4096:bv64
 jump second(%0)
second(%1:bv8):
 %2:bv8 = read_mem[bv8, le, align=1] 4097:bv64
 %3:bv8 = add %2, %1
 %4:bv64 = zext[bv64] %3
 ret %4
}";

struct Fixture {
    raw: RawExprArena,
    monitor: StreamMonitor,
    bytes: [ExprId; 3],
}

fn ram(raw: &mut RawExprArena) -> Result<DeclId, Error> {
    let width = |n| NonZeroU16::new(n).ok_or(Error::InvalidTerm);
    let sort = RawSort::Array {
        index: width(64)?.try_into()?,
        value: width(8)?,
    };
    Ok(raw.declare("input RAM", sort))
}

impl Fixture {
    fn new() -> Result<Self, Error> {
        let mut raw = RawExprArena::new();
        let snapshot = ram(&mut raw)?;
        let base = bv(&mut raw, 4096, 64);
        let length = bv(&mut raw, 2, 64);
        let input = StreamInput {
            snapshot,
            base,
            length,
            element_width: 8,
        };
        let zero = bv(&mut raw, 0, 8);
        let state = raw.declare("state", RawSort::bv(8)?);
        let byte = raw.declare("byte", RawSort::bv(8)?);
        let step = raw.apply(RawOp::Add, &[state.expr(), byte.expr()])?;
        let observe = raw.apply(RawOp::Zext(56), &[state.expr()])?;
        let reference = StreamSpec::new(&raw, input, zero, state, byte, step, observe)?;
        let mut bytes = [zero; 3];
        for (i, lane) in bytes.iter_mut().enumerate() {
            let address = bv(&mut raw, 4096 + i as u64, 64);
            *lane = raw.apply(RawOp::Select, &[snapshot.expr(), address])?;
        }
        let monitor = StreamMonitor {
            reference,
            domain: StreamDomain {
                bindings: MachineBindings::from([(MachineSlot::Ram, snapshot)]),
                requested: raw.boolean(true),
            },
            observation: ObservationPolicy::Return,
            points: vec![StreamPoint {
                block: BlockId(0),
                bindings: MachineBindings::new(),
                cursor: bv(&mut raw, 0, 64),
                state: zero,
                consume: Some(Consume::new([bytes[0], bytes[1]])?),
            }],
        };
        Ok(Self {
            raw,
            monitor,
            bytes,
        })
    }

    fn scalar(&mut self) -> Result<StreamMonitor, Error> {
        let mut monitor = self.monitor.clone();
        monitor.points[0].consume = Some(Consume::new([self.bytes[0]])?);
        let acc = self.raw.declare("acc", RawSort::bv(8)?);
        monitor.points.push(StreamPoint {
            block: BlockId(1),
            bindings: MachineBindings::from([(MachineSlot::Value(ValueId(1)), acc)]),
            cursor: bv(&mut self.raw, 1, 64),
            state: acc.expr(),
            consume: Some(Consume::new([self.bytes[1]])?),
        });
        Ok(monitor)
    }

    fn check(&self, source: &str, monitor: StreamMonitor) -> Result<CheckedRefinement, Error> {
        let mut s = Solver::new();
        let body = program(1, source)?;
        let plan = plan(&mut s, &body)?;
        monitor.check(&self.raw, &mut s, plan, 4)
    }

    fn check_bytes(&self, bytes: &[ExprId]) -> Result<CheckedRefinement, Error> {
        let mut monitor = self.monitor.clone();
        monitor.points[0].consume = Some(Consume::new(bytes)?);
        self.check(SUM, monitor)
    }
}

fn plan<'a>(s: &mut Solver, body: &'a Program) -> Result<Procedure<'a>, Error> {
    let mut plan = Procedure::new(s, body)?;
    let base = s.bv_u64(4096, 64);
    let length = s.bv_u64(2, 64);
    plan.layout.reads.push(Slice::new(
        s,
        plan.target(),
        plan.entry().ram(),
        base,
        length,
    )?);
    Ok(plan)
}

fn request(left: &CheckedRefinement, right: &CheckedRefinement) -> EquivalenceProblem {
    EquivalenceProblem {
        left: left.subject().clone(),
        right: right.subject().clone(),
        reference: left.monitor().reference.clone(),
        domain: left.monitor().domain.clone(),
        observation: left.monitor().observation,
        assumptions: left.summary().assumptions().clone(),
        callees: left.callees().clone(),
        termination: TerminationRequirement::Total,
    }
}

#[test]
fn a_full_width_consume_declines_before_constructing_lanes() -> Test {
    let mut f = Fixture::new()?;
    f.monitor.points[0].consume = Some(Consume::new(vec![f.bytes[0]; usize::from(u16::MAX)])?);
    let body = program(1, SUM)?;
    let mut s = Solver::new();
    let p = plan(&mut s, &body)?;
    let before = s.len();
    assert!(matches!(
        f.monitor.clone().check(&f.raw, &mut s, p, 0),
        Err(Error::PathBudget { phase: 0 })
    ));
    assert_eq!(s.len(), before);
    let p = plan(&mut s, &body)?;
    let before = s.len();
    let mut tight = budget(Work {
        expression_nodes: 1024,
        ..Work::UNLIMITED
    });
    assert!(matches!(
        f.monitor
            .check_with_budget(&f.raw, &mut s, p, 1, &mut tight),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "expression_nodes"
        )))
    ));
    assert_eq!(s.len(), before);
    Ok(())
}

#[test]
fn ghost_installation_reserves_live_capacity_before_growing_the_arena() -> Test {
    let mut raw = RawExprArena::new();
    let monitor = constant_monitor(&mut raw, 7)?;
    let body = program(
        1,
        "fn @constant() -> () { entry: write_reg[0, bv64] 7:bv64\nret }",
    )?;
    for spare in [0, 1] {
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &body)?;
        p.point(&mut s, BlockId(0))?;
        let before = s.len();
        let mut attempt = budget(Work::UNLIMITED).with_peaks(Peaks {
            live_nodes: before as u64 + spare,
            retained_bytes: u64::MAX,
        });
        assert!(matches!(
            monitor
                .clone()
                .check_with_budget(&raw, &mut s, p, 1, &mut attempt),
            Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
        ));
        assert_eq!(s.len(), before);
    }
    Ok(())
}

#[test]
fn consume_rechecks_live_capacity_after_point_lowering() -> Test {
    let mut f = Fixture::new()?;
    let body = program(1, SUM)?;
    // Stop immediately after the fold, before exit formulas or native queries.
    // SUM returns a value; it cannot use a register observation.
    f.monitor.observation = ObservationPolicy::Register(RegId(0));
    let run = |live_nodes| -> Result<_, Error> {
        let mut s = Solver::new();
        let p = plan(&mut s, &body)?;
        let mut attempt = budget(Work::UNLIMITED).with_peaks(Peaks {
            live_nodes,
            retained_bytes: u64::MAX,
        });
        let result = f
            .monitor
            .clone()
            .check_with_budget(&f.raw, &mut s, p, 1, &mut attempt);
        // Both lanes passed the up-front reservation.
        assert_eq!(attempt.spent().checker_work, 2);
        Ok((result, s.len() as u64))
    };
    let (baseline, folded) = run(u64::MAX)?;
    assert!(matches!(baseline, Err(Error::AbiMismatch)));
    let cap = folded - 1;
    let (result, live) = run(cap)?;
    assert!(matches!(
        result,
        Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
    ));
    assert!(live <= cap, "lane grew the arena past its live-node limit");
    Ok(())
}

#[test]
fn folded_32_bit_lane_with_two_address_slots_respects_the_live_cap() -> Test {
    let body = Program::supplied(
        Address {
            context: Mode(0),
            pc: 0,
        },
        MachineKind::GbaAapcs,
        MachineTarget::GBA.abi(),
        ir_core::text::parse("fn @slots(%0:bv32, %1:bv32) -> bv8 { entry: ret 0:bv8 }")
            .map_err(Error::Unsupported)?,
    )
    .map_err(Error::Unsupported)?;
    let mut raw = RawExprArena::new();
    let snapshot = ram(&mut raw)?;
    let input = StreamInput {
        snapshot,
        base: bv(&mut raw, 4096, 32),
        length: bv(&mut raw, 3, 32),
        element_width: 8,
    };
    let a = raw.declare("a", RawSort::bv(32)?);
    let b = raw.declare("b", RawSort::bv(32)?);
    let first = raw.apply(RawOp::Concat, &[a.expr(), b.expr()])?;
    let second = raw.apply(RawOp::Concat, &[b.expr(), a.expr()])?;
    let bytes = [
        raw.apply(RawOp::Select, &[snapshot.expr(), first])?,
        raw.apply(RawOp::Select, &[snapshot.expr(), second])?,
    ];
    let zero = bv(&mut raw, 0, 8);
    let state = raw.declare("state", RawSort::bv(8)?);
    let byte = raw.declare("byte", RawSort::bv(8)?);
    let monitor = StreamMonitor {
        reference: StreamSpec::new(&raw, input, zero, state, byte, state.expr(), state.expr())?,
        domain: StreamDomain {
            bindings: MachineBindings::from([
                (MachineSlot::Ram, snapshot),
                (MachineSlot::Value(ValueId(0)), a),
                (MachineSlot::Value(ValueId(1)), b),
            ]),
            requested: raw.boolean(true),
        },
        // Stop at the observation check before constructing any exit terms.
        observation: ObservationPolicy::Register(RegId(0)),
        points: vec![StreamPoint {
            block: BlockId(0),
            bindings: MachineBindings::new(),
            cursor: bv(&mut raw, 0, 32),
            state: zero,
            consume: Some(Consume::new(bytes)?),
        }],
    };
    let run = |live_nodes| -> Result<_, Error> {
        let mut s = Solver::new();
        let p = Procedure::new(&mut s, &body)?;
        let mut attempt = budget(Work::UNLIMITED).with_peaks(Peaks {
            live_nodes,
            retained_bytes: u64::MAX,
        });
        let result = monitor
            .clone()
            .check_with_budget(&raw, &mut s, p, 1, &mut attempt);
        assert_eq!(attempt.spent().checker_work, 2);
        Ok((result, s.len() as u64))
    };
    let (baseline, folded) = run(u64::MAX)?;
    assert!(matches!(baseline, Err(Error::AbiMismatch)));
    // Leave eight slots for lane one, excluding the final cursor update.
    // It needs nine: offset, 4097, sum, concat, two equalities, their
    // conjunction, cumulative validity, and the original snapshot read.
    let cap = folded - 1 - 1;
    let (result, live) = run(cap)?;
    assert!(matches!(
        result,
        Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
    ));
    assert!(live <= cap, "second lane overshot its live-node limit");
    Ok(())
}

#[test]
fn shared_concat_step_cannot_expand_past_the_live_cap() -> Test {
    let mut f = Fixture::new()?;
    let raw = &mut f.raw;
    let mut input = f.monitor.reference.input();
    input.length = bv(raw, 1, 64);
    let initial = bv(raw, 0, 128);
    let state = raw.declare("state128", RawSort::bv(128)?);
    let byte = raw.declare("byte", RawSort::bv(8)?);
    let mut repeated = state.expr();
    for _ in 0..5 {
        repeated = raw.apply(RawOp::Concat, &[repeated, repeated])?;
    }
    let limbs = std::array::from_fn::<_, 64, _>(|i| i as u64 + 1);
    let literal = raw.bv(BvVal::from_limbs(4096, &limbs));
    let equal = raw.apply(RawOp::Eq, &[repeated, literal])?;
    let one = bv(raw, 1, 128);
    let step = raw.apply(RawOp::Ite, &[equal, one, state.expr()])?;
    let observe = raw.apply(RawOp::Extract { hi: 63, lo: 0 }, &[state.expr()])?;

    // Confirm the discrepancy between the shared syntax and the ordinary
    // solver template. The state variable occurs in 32 distinct equalities.
    let mut normal = Solver::new();
    let root = raw.lower(&mut normal, &[step])?.term(&normal, step)?;
    let equations = normal
        .topological(&[root])
        .into_iter()
        .filter(|&t| normal.kind(t) == Kind::Eq)
        .count();
    assert_eq!(equations, 32);
    assert!(raw.topological(&[step])?.len() < equations);

    f.monitor.reference = StreamSpec::new(raw, input, initial, state, byte, step, observe)?;
    f.monitor.points[0].state = initial;
    f.monitor.points[0].consume = Some(Consume::new([f.bytes[0]])?);
    let body = program(1, "fn @zero() -> bv64 { entry: ret 0:bv64 }")?;
    let run = |observation, live_nodes| -> Result<_, Error> {
        let mut s = Solver::new();
        s.set_term_limit(Some(100_000));
        let p = plan(&mut s, &body)?;
        let mut attempt = budget(Work::UNLIMITED).with_peaks(Peaks {
            live_nodes,
            retained_bytes: u64::MAX,
        });
        let mut monitor = f.monitor.clone();
        monitor.observation = observation;
        let result = monitor.check_with_budget(raw, &mut s, p, 1, &mut attempt);
        assert_eq!(s.config().term_limit, 100_000);
        assert!(!s.over_limit());
        Ok((result, s.len() as u64, attempt.peaks(), attempt.spent()))
    };
    // Full native proof: a repeated state cannot equal these distinct limbs.
    run(ObservationPolicy::Return, u64::MAX)?.0?;
    // Stop immediately after the fold to isolate the live capacity it needs.
    let stop = ObservationPolicy::Register(RegId(0));
    let (baseline, folded, _, _) = run(stop, u64::MAX)?;
    assert!(matches!(baseline, Err(Error::AbiMismatch)));
    let cap = folded - 2; // exclude the cursor update and the final step node
    let (result, live, peaks, spent) = run(stop, cap)?;
    assert!(matches!(
        result,
        Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
    ));
    assert_eq!(spent.checker_work, 1, "lane must pass admission");
    assert!(live <= cap && peaks.live_nodes <= cap);
    Ok(())
}

#[test]
fn monitor_construction_and_native_queries_share_the_attempt() -> Test {
    let f = Fixture::new()?;
    let body = program(1, SUM)?;
    let mut s = Solver::new();
    let p = plan(&mut s, &body)?;
    // Two lane checks plus one domain witness leave no allowance for the
    // segment refutation. A fresh budget for native induction would pass.
    let mut tight = budget(Work {
        checker_work: 3,
        ..Work::UNLIMITED
    });
    assert!(matches!(
        f.monitor
            .check_with_budget(&f.raw, &mut s, p, 1, &mut tight),
        Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
    ));
    Ok(())
}

#[test]
fn skipping_the_middle_byte_fails_even_when_the_result_would_be_correct() -> Test {
    let f = Fixture::new()?;
    assert!(
        matches!(f.check_bytes(&[f.bytes[0], f.bytes[2]]), Err(Error::Diagnostic(d)) if d.clause == "stream input and progress")
    );
    Ok(())
}

#[test]
fn duplicating_a_byte_fails_even_when_the_result_would_be_correct() -> Test {
    let f = Fixture::new()?;
    assert!(
        matches!(f.check_bytes(&[f.bytes[0], f.bytes[0]]), Err(Error::Diagnostic(d)) if d.clause == "stream input and progress")
    );
    Ok(())
}

#[test]
fn right_byte_wrong_snapshot_is_not_a_consume() -> Test {
    let mut f = Fixture::new()?;
    let input = f.monitor.reference.input();
    // Extensional equality is insufficient. A solver may erase this store.
    let wrong = f.raw.apply(
        RawOp::Store,
        &[input.snapshot.expr(), input.base, f.bytes[0]],
    )?;
    let replaced = f.raw.apply(RawOp::Select, &[wrong, input.base])?;
    assert!(matches!(
        f.check_bytes(&[replaced, f.bytes[1]]),
        Err(Error::InvalidTransition)
    ));
    Ok(())
}

#[test]
fn progress_terminal_position_and_machine_relation_are_checked() -> Test {
    let mut f = Fixture::new()?;
    assert!(matches!(Consume::new([]), Err(Error::InvalidTerm)));
    assert!(matches!(f.check_bytes(&f.bytes), Err(Error::Diagnostic(_))));
    assert!(matches!(
        f.check_bytes(&f.bytes[..1]),
        Err(Error::Diagnostic(_))
    ));
    let mut scalar = f.scalar()?;
    scalar.points[1].state = bv(&mut f.raw, 0, 8);
    assert!(
        matches!(f.check(SCALAR, scalar), Err(Error::Diagnostic(d)) if d.clause == "stream relation")
    );
    Ok(())
}

#[test]
fn unrelated_existential_observers_cannot_supply_a_reference() -> Test {
    let mut f = Fixture::new()?;
    let spec = &f.monitor.reference;
    let (state, byte, step) = spec.step();
    for value in [7, 9] {
        let body = program(
            value,
            &format!("fn @observer() -> bv64 {{ entry: ret {value}:bv64 }}"),
        )?;
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &body)?;
        let initial = s.bv_u64(value, 64);
        p.ghost(&mut s, "witness", initial)?;
        let witness = p.exit().ghost("witness")?;
        p.ensures
            .assert("observed", s.eq(witness, p.exit().returns()[0]));
        p.check(&mut s, 1)?;
        // A per-body constant ghost witnesses the return, but neither result
        // agrees with the sum of two arbitrary original bytes on this domain.
        assert!(
            matches!(f.monitor.clone().check(&f.raw, &mut s, p, 1), Err(Error::Diagnostic(d)) if d.clause == "stream observation")
        );
        let hidden = f.raw.declare("witness", RawSort::bv(64)?);
        assert!(matches!(
            StreamSpec::new(
                &f.raw,
                spec.input(),
                spec.initial(),
                state,
                byte,
                step,
                hidden.expr()
            ),
            Err(Error::UnboundVariable(_))
        ));
    }
    Ok(())
}

#[test]
fn two_independent_scalar_and_block_refinements_compose() -> Test {
    let mut f = Fixture::new()?;
    let scalar = f.scalar()?;
    let left = f.check(SCALAR, scalar)?;
    let right = f.check(SUM, f.monitor.clone())?;
    let req = request(&left, &right);
    let proof = compose_refinements(&left, &right, &req)?;
    assert_ne!(proof.request().left, proof.request().right);
    let (a, b) = proof.refinements();
    let amounts = |r: &CheckedRefinement| {
        r.consumes()
            .map(|c| c.action().amount().get())
            .collect::<Vec<_>>()
    };
    assert_eq!(amounts(a), [1, 1]);
    assert_eq!(amounts(b), [2]);
    Ok(())
}

#[test]
fn different_observation_policies_cannot_compose() -> Test {
    let f = Fixture::new()?;
    let left = f.check(SUM, f.monitor.clone())?;
    let mut register = f.monitor.clone();
    register.observation = ObservationPolicy::Register(RegId(0));
    let code = SUM
        .replace("-> bv64", "-> ()")
        .replace("ret %3", "write_reg[0, bv64] %3\n ret");
    let right = f.check(&code, register)?;
    let req = request(&left, &right);
    assert_eq!(
        compose_refinements(&left, &right, &req).expect_err("unmatched output"),
        CompositionError::Observation
    );
    Ok(())
}

#[test]
fn different_step_with_the_same_formals_and_display_names_cannot_compose() -> Test {
    let mut f = Fixture::new()?;
    let left = f.check(SUM, f.monitor.clone())?;
    let mut alternate = f.monitor.clone();
    let spec = &alternate.reference;
    let (state, byte, _) = spec.step();
    let step = f.raw.apply(RawOp::BvXor, &[state.expr(), byte.expr()])?;
    alternate.reference = StreamSpec::new(
        &f.raw,
        spec.input(),
        spec.initial(),
        state,
        byte,
        step,
        spec.observe().1,
    )?;
    let right = f.check(&SUM.replace("add %0", "xor %0"), alternate)?;
    let req = request(&left, &right);
    assert_eq!(
        compose_refinements(&left, &right, &req).expect_err("not the same transducer"),
        CompositionError::Reference
    );
    Ok(())
}

#[test]
fn composition_pins_order_domain_environment_and_totality() -> Test {
    let mut f = Fixture::new()?;
    let left = f.check(SUM, f.monitor.clone())?;
    let scalar = f.scalar()?;
    let right = f.check(SCALAR, scalar)?;
    let mut req = request(&left, &right);
    assert_eq!(
        compose_refinements(&right, &left, &req).expect_err("reversed"),
        CompositionError::Subject
    );
    req.domain.requested = f.raw.boolean(false);
    assert_eq!(
        compose_refinements(&left, &right, &req).expect_err("narrowed"),
        CompositionError::Domain
    );
    req.domain = left.monitor().domain.clone();
    req.domain
        .bindings
        .insert(MachineSlot::Ram, ram(&mut f.raw)?);
    assert_eq!(
        compose_refinements(&left, &right, &req).expect_err("other input"),
        CompositionError::InputMapping
    );
    let body = program(2, SUM)?;
    let mut s = Solver::new();
    let mut conditional = plan(&mut s, &body)?;
    conditional.assume_environment("extra condition");
    let extra = f.monitor.clone().check(&f.raw, &mut s, conditional, 1)?;
    let req = request(&left, &extra);
    assert_eq!(
        compose_refinements(&left, &extra, &req).expect_err("extra premise"),
        CompositionError::Environment
    );
    let mut partial = plan(&mut s, &body)?;
    partial.termination = TerminationStatus::Partial;
    let partial = f.monitor.check(&f.raw, &mut s, partial, 1)?;
    let mut req = request(&left, &partial);
    assert_eq!(
        compose_refinements(&left, &partial, &req).expect_err("partial only"),
        CompositionError::Termination
    );
    req.termination = TerminationRequirement::Partial;
    compose_refinements(&left, &partial, &req)?;
    Ok(())
}

fn constant_monitor(raw: &mut RawExprArena, result: u64) -> Result<StreamMonitor, Error> {
    let snapshot = ram(raw)?;
    let zero = bv(raw, 0, 64);
    let input = StreamInput {
        snapshot,
        base: zero,
        length: zero,
        element_width: 8,
    };
    let initial = bv(raw, result, 64);
    let state = raw.declare("state", RawSort::bv(64)?);
    let byte = raw.declare("byte", RawSort::bv(8)?);
    Ok(StreamMonitor {
        reference: StreamSpec::new(raw, input, initial, state, byte, state.expr(), state.expr())?,
        domain: StreamDomain {
            bindings: MachineBindings::from([(MachineSlot::Ram, snapshot)]),
            requested: raw.boolean(true),
        },
        observation: ObservationPolicy::Register(RegId(0)),
        points: Vec::new(),
    })
}

fn callee(s: &mut Solver, value: u64, wrapped: bool) -> Result<CheckedSummary, Error> {
    let body = program(
        32,
        &format!("fn @leaf() -> () {{ entry: write_reg[0, bv64] {value}:bv64\nret }}"),
    )?;
    let mut p = Procedure::new(s, &body)?;
    let value = s.bv_u64(value, 64);
    let result = s.eq(p.exit().reg(RegId(0))?, value);
    p.ensures.assert("leaf result", result);
    let leaf = p.check(s, 1)?;
    if !wrapped {
        return Ok(leaf);
    }
    let body = program(
        48,
        "fn @wrapper() -> () { entry: call 0:bv32, 32:bv64, next\nnext: ret }",
    )?;
    let mut p = Procedure::new(s, &body)?;
    p.call(BlockId(0), &leaf)?;
    let mut effects = s.eq(p.exit().reg(RegId(0))?, value);
    for (&reg, &before) in p.entry().registers() {
        if reg != RegId(0) {
            let same = s.eq(before, p.exit().reg(reg)?);
            effects = s.and2(effects, same);
        }
    }
    p.ensures.assert("wrapper effects", effects);
    p.check(s, 2)
}

#[test]
fn retention_reserves_transitive_originals_alongside_the_native_proof() -> Test {
    let mut raw = RawExprArena::new();
    let monitor = constant_monitor(&mut raw, 7)?;
    let run = |wrapped, limit| -> Result<_, Error> {
        let target = if wrapped { 48 } else { 32 };
        let body = program(
            1,
            &format!("fn @root() -> () {{ entry: call 0:bv32, {target}:bv64, next\nnext: ret }}"),
        )?;
        let mut s = Solver::new();
        let child = callee(&mut s, 7, wrapped)?;
        let mut p = Procedure::new(&mut s, &body)?;
        p.call(BlockId(0), &child)?;
        let mut attempt = budget(Work::UNLIMITED).with_peaks(Peaks {
            live_nodes: u64::MAX,
            retained_bytes: limit,
        });
        monitor
            .clone()
            .check_with_budget(&raw, &mut s, p, 2, &mut attempt)?;
        Ok(attempt.peaks().retained_bytes)
    };
    let direct = run(false, u64::MAX)?;
    // The same root with an extra wrapper retains at least one more
    // address-to-original entry in addition to the native summary.
    let tight = direct + size_of::<(Address, SubjectKey)>() as u64 - 1;
    assert!(matches!(
        run(true, tight),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "retained_bytes"
        )))
    ));
    run(true, u64::MAX)?;
    Ok(())
}

#[test]
fn same_address_different_callee_originals_do_not_prove_seven_equals_five() -> Test {
    let mut raw = RawExprArena::new();
    let seven = constant_monitor(&mut raw, 7)?;
    let five = constant_monitor(&mut raw, 5)?;
    for wrapped in [false, true] {
        let target = if wrapped { 48 } else { 32 };
        let left_body = program(
            1,
            &format!("fn @left() -> () {{ entry: call 0:bv32, {target}:bv64, next\nnext: ret }}"),
        )?;
        let right_body = program(
            2,
            &format!(
                "fn @right() -> () {{
                entry: call 0:bv32, {target}:bv64, next
                next:
                 %0:bv64 = read_reg[0, bv64]
                 %1:bv64 = sub %0, 2:bv64
                 write_reg[0, bv64] %1
                 ret
            }}"
            ),
        )?;
        let check = |body: &Program, value, monitor: &StreamMonitor| {
            let mut s = Solver::new();
            let child = callee(&mut s, value, wrapped)?;
            let mut p = Procedure::new(&mut s, body)?;
            p.call(BlockId(0), &child)?;
            monitor.clone().check(&raw, &mut s, p, 2)
        };
        let left = check(&left_body, 7, &seven)?;
        let right = check(&right_body, 9, &seven)?;
        assert_eq!(left.summary().assumptions(), right.summary().assumptions());
        let addr = |pc| Address {
            pc,
            context: Mode(0),
        };
        if wrapped {
            assert_eq!(left.callees()[&addr(48)], right.callees()[&addr(48)]);
        }
        assert_ne!(left.callees()[&addr(32)], right.callees()[&addr(32)]);
        let req = request(&left, &right);
        assert_eq!(
            compose_refinements(&left, &right, &req).expect_err("inconsistent callee"),
            CompositionError::Environment
        );
        // Under one common original the second root returns five, not seven.
        check(&right_body, 7, &five)?;
        assert!(
            matches!(check(&right_body, 7, &seven), Err(Error::Diagnostic(d)) if d.clause == "stream observation")
        );
        let same = check(&left_body, 7, &seven)?;
        let mut req = request(&left, &same);
        compose_refinements(&left, &same, &req)?;
        req.callees.remove(&addr(32));
        assert_eq!(
            compose_refinements(&left, &same, &req).expect_err("omitted leaf"),
            CompositionError::Environment
        );
        let direct = program(
            3,
            "fn @constant() -> () { entry: write_reg[0, bv64] 7:bv64\nret }",
        )?;
        let mut s = Solver::new();
        let p = Procedure::new(&mut s, &direct)?;
        let direct = seven.clone().check(&raw, &mut s, p, 1)?;
        let req = request(&left, &direct);
        assert_eq!(
            compose_refinements(&left, &direct, &req).expect_err("no call on right"),
            CompositionError::Environment
        );
    }
    Ok(())
}

#[test]
fn residual_register_and_ram_changes_are_observable_even_with_correct_return() -> Test {
    let f = Fixture::new()?;
    for (instruction, label) in [
        ("write_reg[0, bv64] %3", "stream residual effects"),
        ("write_mem[bv8, le, align=1] 4096:bv64, 3:bv8", "stream RAM"),
    ] {
        let source = SUM.replace("ret %3", &format!("{instruction}\n ret %3"));
        let body = program(1, &source)?;
        let mut s = Solver::new();
        let mut plan = plan(&mut s, &body)?;
        plan.layout.modifies.push(plan.layout.reads[0]);
        assert!(
            matches!(f.monitor.clone().check(&f.raw, &mut s, plan, 1), Err(Error::Diagnostic(d)) if d.clause == label)
        );
    }
    Ok(())
}

#[test]
fn symbolic_length_loop_synchronizes_at_the_cut_and_in_the_consume_body() -> Test {
    let body = program(
        3,
        "fn @loop_sum(%0:bv64) -> bv64 {
        entry: jump head(0:bv64, 0:bv8)
        head(%1:bv64, %2:bv8):
         %3:bv1 = ult %1, %0
         br_if %3, body, done
        body:
         %4:bv64 = add %1, 4096:bv64
         %5:bv8 = read_mem[bv8, le, align=1] %4
         %6:bv8 = add %2, %5
         %7:bv64 = add %1, 1:bv64
         jump head(%7, %6)
        done:
         %8:bv64 = zext[bv64] %2
         ret %8
    }",
    )?;
    let mut f = Fixture::new()?;
    let spec = &f.monitor.reference;
    let (state, byte, step) = spec.step();
    let n = f.raw.declare("length", RawSort::bv(64)?);
    let input = StreamInput {
        length: n.expr(),
        ..spec.input()
    };
    f.monitor.reference = StreamSpec::new(
        &f.raw,
        input,
        spec.initial(),
        state,
        byte,
        step,
        spec.observe().1,
    )?;
    f.monitor
        .domain
        .bindings
        .insert(MachineSlot::Value(ValueId(0)), n);
    let cap = bv(&mut f.raw, 8, 64);
    f.monitor.domain.requested = f.raw.apply(RawOp::Ule, &[n.expr(), cap])?;
    let i = f.raw.declare("offset", RawSort::bv(64)?);
    let acc = f.raw.declare("acc", RawSort::bv(8)?);
    let address = f.raw.apply(RawOp::Add, &[input.base, i.expr()])?;
    let read = f
        .raw
        .apply(RawOp::Select, &[input.snapshot.expr(), address])?;
    let sync = StreamPoint {
        block: BlockId(1),
        bindings: MachineBindings::from([
            (MachineSlot::Value(ValueId(1)), i),
            (MachineSlot::Value(ValueId(2)), acc),
        ]),
        cursor: i.expr(),
        state: acc.expr(),
        consume: None,
    };
    let step = StreamPoint {
        block: BlockId(2),
        consume: Some(Consume::new([read])?),
        ..sync.clone()
    };
    f.monitor.points = vec![sync, step];
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let n = p.entry().value(ValueId(0))?;
    let base = s.bv_u64(4096, 64);
    p.layout
        .reads
        .push(Slice::new(&mut s, p.target(), p.entry().ram(), base, n)?);
    let head = p.cut(&mut s, BlockId(1))?;
    let i = head.state().value(ValueId(1))?;
    let length = Unsigned::word(&mut s, n)?;
    let used = Unsigned::word(&mut s, i)?;
    head.rank.push(length.minus(&mut s, used)?);
    let refined = f.monitor.check(&f.raw, &mut s, p, 5)?;
    assert_eq!(refined.summary().termination(), TerminationStatus::Total);
    let proof = refined.consumes().next().ok_or(Error::InvalidTransition)?;
    assert_eq!(proof.point().block, BlockId(2));
    assert_eq!(proof.action().bytes(), &[read]);
    Ok(())
}

#[test]
fn guarded_equality_rejects_mismatched_sites_and_swapped_points() -> Test {
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let stmt = double(&mut raw)?;
    let formal = stmt.parameters[0].declaration;
    let lemma = stmt.prove(&raw, &mut s, &[])?;
    let body = program(
        1,
        "fn @sites(%0:bv8) -> bv8 {
        entry: jump second(%0)
        second(%1:bv8): ret %1
    }",
    )?;
    let mut first = Procedure::new(&mut s, &body)?;
    let mut second = Procedure::new(&mut s, &body)?;
    let local = parameter(&mut raw, 8)?;
    let x = local.declaration.expr();
    let app = lemma.use_lemma(&mut raw, &mut s, &[(formal, x)], &[], Direction::Forward)?;
    let bindings = MachineBindings::from([(MachineSlot::Value(ValueId(0)), local.declaration)]);
    let eq = first.use_lemma(&mut s, &raw, BlockId(0), "double", &app, &bindings)?;
    let (site, owner) = eq.site();
    assert_eq!(site, BlockId(0));
    assert_eq!(owner.term(&s)?, first.entry().ram());
    assert_eq!(eq.lemma(), lemma.id());

    // Reject attaching to a different procedure in the same solver or another block.
    assert!(matches!(
        second.apply_guarded_equality(&s, BlockId(0), eq),
        Err(Error::InvalidCut(0))
    ));
    let _ = first.point(&mut s, BlockId(1))?;
    assert!(matches!(
        first.apply_guarded_equality(&s, BlockId(1), eq),
        Err(Error::InvalidCut(1))
    ));

    // Reject foreign solver arena.
    let mut other = Solver::new();
    let mut foreign = Procedure::new(&mut other, &body)?;
    let _ = foreign.point(&mut other, BlockId(0))?;
    assert!(matches!(
        foreign.apply_guarded_equality(&other, BlockId(0), eq),
        Err(Error::InvalidTerm)
    ));

    // Swapped point templates in the same solver must fail closed.
    let a = first.point(&mut s, BlockId(0))?;
    let b = second.point(&mut s, BlockId(0))?;
    std::mem::swap(a, b);
    assert!(matches!(
        first.apply_guarded_equality(&s, BlockId(0), eq),
        Err(Error::InvalidCut(0))
    ));
    let other_bindings = MachineBindings::from([(MachineSlot::Value(ValueId(0)), local.declaration)]);
    assert!(matches!(
        first.use_lemma(&mut s, &raw, BlockId(0), "swapped", &app, &other_bindings),
        Err(Error::InvalidCut(0))
    ));
    Ok(())
}

#[test]
fn guarded_equality_is_consumed_at_cut_and_call_blocks_and_small_const_stays_bounded() -> Test {
    // 1) Guarded equality must actually be available on outgoing segments.
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let x = parameter(&mut raw, 8)?;
    let two = bv(&mut raw, 2, 8);
    let five = bv(&mut raw, 5, 8);
    let guard = raw.apply(RawOp::Eq, &[x.declaration.expr(), five])?;
    let div = raw.apply(RawOp::UDiv, &[x.declaration.expr(), x.declaration.expr()])?;
    let sum = raw.apply(RawOp::Add, &[div, div])?;
    let stmt = LemmaStatement {
        parameters: Box::new([x]),
        premises: Box::new([guard]),
        lhs: sum,
        rhs: two,
    };
    let mut tight_lemma = budget(Work::UNLIMITED).with_peaks(Peaks {
        live_nodes: u64::MAX,
        retained_bytes: 0,
    });
    assert!(matches!(
        stmt.clone().prove_with_budget(&raw, &mut s, &[], &mut tight_lemma),
        Err(Error::Resource(Exhaustion::BudgetExceeded("retained_bytes")))
    ));
    let lemma = stmt.prove(&raw, &mut s, &[])?;
    let local = parameter(&mut raw, 8)?;
    let local_guard = raw.apply(RawOp::Eq, &[local.declaration.expr(), five])?;
    let app = lemma.use_lemma(
        &mut raw,
        &mut s,
        &[(x.declaration, local.declaration.expr())],
        &[local_guard],
        Direction::Forward,
    )?;
    let body = program(
        10,
        "fn @use_cut(%0:bv8) -> bv8 {
            entry: jump mid(%0)
            mid(%1:bv8): ret %1
        }",
    )?;
    let mut proc_plan = Procedure::new(&mut s, &body)?;
    let bindings = MachineBindings::from([(MachineSlot::Value(ValueId(1)), local.declaration)]);
    proc_plan.cut(&mut s, BlockId(1))?;
    let eq = proc_plan.use_lemma(&mut s, &raw, BlockId(1), "five", &app, &bindings)?;
    let mid_val = proc_plan.point(&mut s, BlockId(1))?.state().value(ValueId(1))?;
    let div_term = s.bvudiv(mid_val, mid_val);
    let sum_term = s.bvadd(div_term, div_term);
    let two_term = s.bv_u64(2, 8);
    let five_term = s.bv_u64(5, 8);
    let at_five = s.eq(mid_val, five_term);
    let sum_is_two = s.eq(sum_term, two_term);
    assert_eq!(
        eq.consequence().term(&s)?,
        s.implies(at_five, sum_is_two)
    );
    let entry_val = proc_plan.entry().value(ValueId(0))?;
    let req = s.eq(entry_val, five_term);
    proc_plan.requested = req;
    let ret = proc_plan.exit().returns()[0];
    let ret_div = s.bvudiv(ret, ret);
    let ret_sum = s.bvadd(ret_div, ret_div);
    proc_plan.ensures.assert("implied", s.eq(ret_sum, two_term));
    proc_plan.check(&mut s, 4)?;

    // 2) Comparing a 5-shared-concat state against 0 or 1 must not split into 32 equalities.
    let mut f = Fixture::new()?;
    let raw = &mut f.raw;
    let mut input = f.monitor.reference.input();
    input.length = bv(raw, 1, 64);
    let state = raw.declare("state128_z", RawSort::bv(128)?);
    let byte = raw.declare("byte_z", RawSort::bv(8)?);
    let mut repeated = state.expr();
    for _ in 0..5 {
        repeated = raw.apply(RawOp::Concat, &[repeated, repeated])?;
    }
    let zero_lit = bv(raw, 0, 4096);
    let is_z = raw.apply(RawOp::Eq, &[repeated, zero_lit])?;
    let one128 = bv(raw, 1, 128);
    let step = raw.apply(RawOp::Ite, &[is_z, one128, state.expr()])?;
    let observe = raw.apply(RawOp::Extract { hi: 63, lo: 0 }, &[state.expr()])?;
    let initial = bv(raw, 0, 128);
    f.monitor.reference = StreamSpec::new(raw, input, initial, state, byte, step, observe)?;
    f.monitor.points[0].state = initial;
    f.monitor.points[0].consume = Some(Consume::new([f.bytes[0]])?);
    let body = program(11, "fn @one() -> bv64 { entry: ret 1:bv64 }")?;
    let mut s2 = Solver::new();
    let p2 = plan(&mut s2, &body)?;
    f.monitor.check(&f.raw, &mut s2, p2, 1)?;

    // 3) Zero-lane monitor entry lowering rejects many literals before interning past live_nodes.
    let mut f3 = Fixture::new()?;
    let raw3 = &mut f3.raw;
    let mut acc = bv(raw3, 1, 8);
    for i in 2..12u64 {
        let c = bv(raw3, i, 8);
        acc = raw3.apply(RawOp::Add, &[acc, c])?;
    }
    let mut in3 = f3.monitor.reference.input();
    in3.length = bv(raw3, 0, 64);
    let st3 = raw3.declare("st3", RawSort::bv(8)?);
    let b3 = raw3.declare("b3", RawSort::bv(8)?);
    let step3 = raw3.apply(RawOp::Add, &[st3.expr(), b3.expr()])?;
    let obs3 = st3.expr();
    f3.monitor.reference = StreamSpec::new(raw3, in3, acc, st3, b3, step3, obs3)?;
    f3.monitor.points.clear();
    let mut s3 = Solver::new();
    let z8_prog = program(12, "fn @z8() -> bv8 { entry: ret 0:bv8 }")?;
    let p3 = plan(&mut s3, &z8_prog)?;
    let cap3 = s3.len() as u64 + 3;
    let mut tight3 = budget(Work::UNLIMITED).with_peaks(Peaks {
        live_nodes: cap3,
        retained_bytes: u64::MAX,
    });
    let res3 = f3.monitor.check_with_budget(raw3, &mut s3, p3, 1, &mut tight3);
    assert!(matches!(
        res3,
        Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
    ));
    assert!(s3.len() as u64 <= cap3);

    // 4) Reject mismatched binding width (bv8 formal bound to bv16 parameter).
    let mut f4 = Fixture::new()?;
    let raw4 = &mut f4.raw;
    let wide = raw4.declare("wide16", RawSort::bv(16)?);
    let st4 = raw4.declare("st4", RawSort::bv(8)?);
    let b4 = raw4.declare("b4", RawSort::bv(8)?);
    let mut in4 = f4.monitor.reference.input();
    in4.length = bv(raw4, 0, 64);
    let zero8 = bv(raw4, 0, 8);
    let step4 = raw4.apply(RawOp::Add, &[st4.expr(), b4.expr()])?;
    f4.monitor.reference = StreamSpec::new(raw4, in4, zero8, st4, b4, step4, st4.expr())?;
    f4.monitor.domain.bindings.insert(MachineSlot::Value(ValueId(0)), wide);
    f4.monitor.points.clear();
    let mut s4 = Solver::new();
    let p4_prog = program(13, "fn @m8(%x:bv8) -> bv8 { entry: ret 0:bv8 }")?;
    let p4 = plan(&mut s4, &p4_prog)?;
    assert_eq!(
        f4.monitor.check(&f4.raw, &mut s4, p4, 1).err(),
        Some(Error::InvalidTerm)
    );

    // 5) Slice::new admission must reject when base/length/initial leave <18 slots.
    let mut f5 = Fixture::new()?;
    let raw5 = &mut f5.raw;
    let mut in5 = f5.monitor.reference.input();
    in5.base = bv(raw5, 0, 64);
    in5.length = bv(raw5, 0, 64);
    let z64 = bv(raw5, 0, 64);
    let st5 = raw5.declare("st5", RawSort::bv(64)?);
    let b5 = raw5.declare("b5", RawSort::bv(8)?);
    f5.monitor.reference = StreamSpec::new(raw5, in5, z64, st5, b5, st5.expr(), st5.expr())?;
    f5.monitor.domain.requested = raw5.boolean(true);
    f5.monitor.points.clear();
    let mut s5 = Solver::new();
    let p5_prog = program(14, "fn @z64() -> bv64 { entry: ret 0:bv64 }")?;
    let p5 = plan(&mut s5, &p5_prog)?;
    let cap5 = s5.len() as u64 + 3;
    let mut tight5 = budget(Work::UNLIMITED).with_peaks(Peaks {
        live_nodes: cap5,
        retained_bytes: u64::MAX,
    });
    assert!(matches!(
        f5.monitor.check_with_budget(raw5, &mut s5, p5, 1, &mut tight5),
        Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
    ));
    assert!(s5.len() as u64 <= cap5);

    // 6) Small-const concat comparison covers both `0` and `1` (reversed order)
    //    without splitting into 32 `Kind::Eq` nodes.
    let mut f6 = Fixture::new()?;
    let raw6 = &mut f6.raw;
    let mut in6 = f6.monitor.reference.input();
    in6.length = bv(raw6, 1, 64);
    let st6 = raw6.declare("st128_1", RawSort::bv(128)?);
    let b6 = raw6.declare("b6", RawSort::bv(8)?);
    let mut rep6 = st6.expr();
    for _ in 0..5 {
        rep6 = raw6.apply(RawOp::Concat, &[rep6, rep6])?;
    }
    let one4096 = bv(raw6, 1, 4096);
    let eq_rev = raw6.apply(RawOp::Eq, &[one4096, rep6])?;
    let two128 = bv(raw6, 2, 128);
    let step6 = raw6.apply(RawOp::Ite, &[eq_rev, two128, st6.expr()])?;
    let obs6 = raw6.apply(RawOp::Extract { hi: 63, lo: 0 }, &[st6.expr()])?;
    let init6 = bv(raw6, 0, 128);
    f6.monitor.reference = StreamSpec::new(raw6, in6, init6, st6, b6, step6, obs6)?;
    f6.monitor.points[0].state = init6;
    f6.monitor.points[0].consume = Some(Consume::new([f6.bytes[0]])?);
    let mut s6 = Solver::new();
    let p6_prog = program(15, "fn @z64_one() -> bv64 { entry: ret 0:bv64 }")?;
    let p6 = plan(&mut s6, &p6_prog)?;
    let before6 = s6.len();
    f6.monitor.check(&f6.raw, &mut s6, p6, 1)?;
    let after6 = s6.len();
    assert!(
        after6 - before6 < 120,
        "small-const concat comparison should stay bounded, grew by {}",
        after6 - before6
    );
    Ok(())
}
