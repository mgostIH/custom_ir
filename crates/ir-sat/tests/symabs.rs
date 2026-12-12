use std::{borrow::Cow, collections::BTreeSet};

use ir_analysis::{value::AbsVal, view::PreparedFunction};
use ir_core::{
    ast::{Bits, BlockId, Function, Operand, Term, ValueId, Width},
    provenance::Site,
    text::parse,
};
use ir_eval::{Event, Executable, MachineEnv, Step};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::Scope,
    path::Limits,
    symabs::{ProjectionOrigin, Report, Status, Unreachability, tighten},
};

const XOR_SWAP: &str = "
fn @xor_swap(%a: bv4, %b: bv4) -> bv4 {
  entry:
    %mixed: bv4 = xor %a, %b
    %right_after: bv4 = xor %mixed, %b
    %left_after: bv4 = xor %mixed, %right_after
    %difference: bv4 = xor %left_after, %b
    ret %difference
}";

const MINMAX: &str = "
fn @minmax(%x: bv4, %y: bv4) -> bv1 {
  entry:
    %less: bv1 = ult %x, %y
    br_if %less, small, large
  small:
    jump joined(%x, %y)
  large:
    jump joined(%y, %x)
  joined(%lo: bv4, %hi: bv4):
    %reversed: bv1 = ult %hi, %lo
    ret %reversed
}";

const MASKED: &str = "
fn @masked(%x: bv4) -> bv4 {
  entry:
    %low: bv4 = and %x, 7:bv4
    %set_sign: bv4 = or %low, 8:bv4
    %delta: bv4 = xor %set_sign, %x
    ret %delta
}";

/// Word-level rewriting alone shows the low bits are zero (`x ^ x` is zero);
/// the value analysis does not.
const STRUCTURAL: &str = "
fn @structural(%x: bv4) -> bv4 {
  entry:
    %same: bv4 = xor %x, %x
    %sign: bv4 = and %x, 8:bv4
    %out: bv4 = or %same, %sign
    ret %out
}";

const PARITY: &str = "
fn @parity(%x: bv4) -> bv4 {
  entry:
    %next: bv4 = add %x, 1:bv4
    %product: bv4 = mul %x, %next
    %odd: bv4 = add %product, 1:bv4
    ret %odd
}";

const INTERVALS: &str = "
fn @intervals(%x: bv4) -> bv4 {
  entry:
    %low: bv4 = and %x, 7:bv4
    %sign: bv4 = and %x, 8:bv4
    %too_low: bv1 = ult %low, 2:bv4
    %too_high: bv1 = ult 5:bv4, %low
    %floored: bv4 = select %too_low, 2:bv4, %low
    %clamped: bv4 = select %too_high, 5:bv4, %floored
    %out: bv4 = or %clamped, %sign
    ret %out
}";

fn ir(source: &str) -> Function {
    parse(source).expect("IR fixture parses")
}

fn returned(f: &Function, at: BlockId) -> &Operand {
    let Term::Return(values) = &f.blocks[at.0 as usize].term else {
        panic!("expected a return terminator");
    };
    let [target] = values.as_slice() else {
        panic!("expected one return value");
    };
    target
}

struct Host(u8);

impl MachineEnv for Host {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::ReadMem(16, access) = event {
            Ok(Some(Bits::from_u64(access.width, u64::from(self.0))))
        } else {
            Err(format!("unexpected event: {event:?}"))
        }
    }
}

fn outcomes(
    f: &Function,
    at: BlockId,
    target: &Operand,
    host: &mut Host,
) -> Result<BTreeSet<u64>, String> {
    let executable = Executable::new(f)?;
    let input_bits: u16 = f.params.iter().map(|param| param.width.bits()).sum();
    assert!(input_bits <= 8, "the fixture must stay exhaustively enumerable");
    let mut values = BTreeSet::new();
    for input in 0..1u64 << input_bits {
        let mut bit = 0;
        let args: Vec<Bits> = f
            .params
            .iter()
            .map(|param| {
                let arg = Bits::from_u64(param.width, input >> bit);
                bit += param.width.bits();
                arg
            })
            .collect();
        let mut machine = executable.start(&args)?;
        loop {
            if machine.site() == Some(Site::Term(at)) {
                let value = match target {
                    Operand::Imm(bits) => bits,
                    Operand::Value(id) => machine.value(*id).ok_or("target must be bound")?,
                };
                values.insert(value.low_u64());
                break;
            }
            if let Step::Exit(_) = machine.step(host)? {
                break;
            }
        }
    }
    Ok(values)
}

fn solve(
    prepared: &PreparedFunction<'_, '_>,
    at: BlockId,
    target: &Operand,
    limits: Limits,
) -> Result<Report, String> {
    tighten(&Scope::new(prepared, limits), at, target)
}

fn hull(width: Width, values: impl IntoIterator<Item = u64>) -> Option<AbsVal> {
    values
        .into_iter()
        .map(|value| AbsVal::constant(width, value))
        .reduce(AbsVal::join)
}

fn assert_sound(report: &Report, baseline: AbsVal, values: &BTreeSet<u64>, max_calls: usize) {
    assert!(report.calls <= max_calls);
    let outer = report.outer.expect("the examples have concrete outcomes");
    assert_eq!(
        outer.join(baseline),
        baseline,
        "must refine the incoming facts"
    );
    assert_ne!(report.status, Status::Unreachable);
    assert!(
        values.iter().all(|&value| outer.contains(value)),
        "{report:?} excludes {values:?}"
    );
    assert!(report.witnesses.iter().all(|value| values.contains(value)));
    assert_eq!(
        report.witnesses.len(),
        report.witnesses.iter().copied().collect::<BTreeSet<_>>().len()
    );
}

#[test]
fn exact_bounds_and_witnesses_match_exhaustive_execution() -> Result<(), String> {
    for (name, source, at) in [
        ("xor-swap", XOR_SWAP, BlockId(0)),
        ("minmax", MINMAX, BlockId(3)),
        ("masked", MASKED, BlockId(0)),
        ("parity", PARITY, BlockId(0)),
        ("intervals", INTERVALS, BlockId(0)),
    ] {
        let f = ir(source);
        let target = returned(&f, at);
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let baseline = prepared.facts().operand(at, target).expect("in-scope return value");
        let values = outcomes(&f, at, target, &mut Host(0))?;
        let exact = hull(baseline.width(), values.iter().copied());
        let limits = Limits {
            max_calls: 128,
            ..Limits::default()
        };
        let report = solve(&prepared, at, target, limits)?;
        assert_sound(&report, baseline, &values, limits.max_calls);
        assert_eq!(report.status, Status::Complete, "{name}: {report:?}");
        assert!(report.projection_exact, "{name}: {report:?}");
        assert_ne!(report.outer, Some(baseline), "{name} already precise stepwise");
        assert_eq!(report.outer, exact, "{name}: {values:?}");
        assert_eq!(hull(baseline.width(), report.witnesses), exact, "{name}");
    }
    Ok(())
}

#[test]
fn partial_query_budget_preserves_proofs_and_concrete_inner_values() -> Result<(), String> {
    let at = BlockId(0);
    let f = ir(INTERVALS);
    let target = returned(&f, at);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let baseline = prepared.facts().operand(at, target).expect("in-scope return value");
    let values = outcomes(&f, at, target, &mut Host(0))?;
    let mut previous = baseline;
    let mut saw_partial_improvement = false;
    for max_calls in 0..=24 {
        let limits = Limits {
            max_calls,
            ..Limits::default()
        };
        let report = solve(&prepared, at, target, limits)?;
        assert_sound(&report, baseline, &values, max_calls);
        let outer = report.outer.expect("concrete outcomes");
        assert_eq!(
            outer.join(previous),
            previous,
            "proofs should be retained: {report:?}"
        );
        previous = outer;
        if report.status == Status::Partial && outer != baseline {
            assert!(!report.witnesses.is_empty());
            assert_ne!(hull(baseline.width(), report.witnesses), Some(outer));
            saw_partial_improvement = true;
        }
    }
    assert!(saw_partial_improvement);
    assert_eq!(previous.unsigned(), Some((2, 13)));
    assert_eq!(previous.signed(), Some((-6, 5)));
    assert_eq!(previous.known_bits(), Some((0, 0)));

    // A structural bit proof does not depend on getting a SAT model first.
    let f = ir(STRUCTURAL);
    let target = returned(&f, at);
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let structural = solve(
        &prepared,
        at,
        target,
        Limits {
            max_calls: 0,
            ..Limits::default()
        },
    )?;
    assert_eq!(structural.status, Status::Partial);
    assert_eq!(structural.calls, 0);
    assert_eq!(structural.projection_origin, ProjectionOrigin::BoundedPath);
    assert!(structural.structural_refinement);
    assert!(!structural.unsat_refinement);
    assert!(structural.witnesses.is_empty());
    assert_eq!(
        structural.outer.and_then(AbsVal::known_bits),
        Some((0b0111, 0))
    );
    Ok(())
}

#[test]
fn exhausted_gates_or_ticks_never_fabricate_proofs() -> Result<(), String> {
    let at = BlockId(0);
    for source in [XOR_SWAP, PARITY] {
        let f = ir(source);
        let target = returned(&f, at);
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let baseline = prepared.facts().operand(at, target).expect("in-scope return value");
        let values = outcomes(&f, at, target, &mut Host(0))?;
        let exact = hull(baseline.width(), values.iter().copied());
        let budgets = [0, 1, 8, 24].map(|max_gates| Limits { max_gates, ..Limits::default() })
            .into_iter()
            .chain([0, 1, 2, 4].map(|max_ticks| Limits { max_ticks, ..Limits::default() }));
        for limits in budgets {
            let report = solve(&prepared, at, target, limits)?;
            assert_sound(&report, baseline, &values, limits.max_calls);
            // Only a finished search may claim optimal bounds.
            if report.status == Status::Complete {
                assert_eq!(report.outer, exact, "{limits:?}: {report:?}");
            }
        }
        // The parity fact needs bit-level search, which four ticks cannot finish.
        if source == PARITY {
            let report = solve(&prepared, at, target, Limits { max_ticks: 4, ..Limits::default() })?;
            assert_eq!(report.status, Status::Partial, "{report:?}");
        }
    }
    Ok(())
}

#[test]
fn inexact_projection_withholds_sat_witnesses() -> Result<(), String> {
    let f = ir("
fn @opaque() -> bv8 {
  entry:
    %a: bv8 = read_mem[bv8, le, align=1] 16:bv32
    %b: bv8 = read_mem[bv8, le, align=1] 16:bv32
    %x: bv8 = xor %a, %b
    %out: bv8 = and %x, 5:bv8
    ret %out
}");
    let at = BlockId(0);
    let target = returned(&f, at);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let baseline = prepared.facts().operand(at, target).expect("in-scope return value");
    let report = solve(&prepared, at, target, Limits::default())?;
    assert_eq!(report.status, Status::Complete);
    assert!(!report.projection_exact);
    assert_eq!(report.projection_origin, ProjectionOrigin::BoundedPath);
    assert!(report.witnesses.is_empty());
    let mut concrete = BTreeSet::new();
    for byte in 0..=u8::MAX {
        concrete.extend(outcomes(&f, at, target, &mut Host(byte))?);
    }
    assert_eq!(concrete, BTreeSet::from([0]));
    assert_sound(&report, baseline, &concrete, Limits::default().max_calls);
    assert!(report.outer.expect("reachable").contains(5), "{report:?}");
    Ok(())
}

#[test]
fn inductive_bounds_use_inclusive_cutpoint_order_without_witnesses() -> Result<(), String> {
    use ir_sat::check::{Cmp, Rhs, Verdict, assert_formula};

    let f = ir("
fn @scans() -> bv8 {
  entry:
    jump header(0:bv8, 0:bv8)
  header(%i: bv8, %count: bv8):
    %more: bv1 = ult %i, 8:bv8
    br_if %more, body, exit
  body:
    %byte: bv8 = read_mem[bv8, le, align=1] 16:bv32
    %step: bv8 = and %byte, 1:bv8
    %count_next: bv8 = add %count, %step
    %i_next: bv8 = add %i, 1:bv8
    jump header(%i_next, %count_next)
  exit:
    %even: bv8 = add %count, %count
    %odd: bv8 = or %even, 1:bv8
    ret %odd
}");
    let at = BlockId(3);
    let target = returned(&f, at);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, true)?;
    let baseline = prepared.facts().operand(at, target).expect("return facts");
    let mut values = outcomes(&f, at, target, &mut Host(0))?;
    values.extend(outcomes(&f, at, target, &mut Host(1))?);
    assert_eq!(values, BTreeSet::from([1, 17]));
    let limits = Limits::default();
    let scope = Scope::new(&prepared, limits);
    let (verdict, proof) = assert_formula(&scope, at, &[vec![(target, Cmp::Ule, Rhs::constant(17))]])?;
    assert_eq!(verdict, Verdict::Proved);
    assert!(proof.expect("cutpoint proof").invariants.iter().any(|c| c.contains("<=u %")));
    assert!(matches!(
        assert_formula(&scope, at, &[vec![(target, Cmp::Ule, Rhs::constant(16))]])?.0,
        Verdict::Witnessed(w) if w.values[0].low_u64() == 17 && w.memory.get(&16) == Some(&1)
    ));
    let report = solve(&prepared, at, target, limits)?;
    assert_sound(&report, baseline, &values, limits.max_calls);
    assert_eq!(report.status, Status::OuterOnly, "{report:?}");
    assert_eq!(report.stopped, None);
    assert_eq!(report.outer, hull(baseline.width(), (1..=17).step_by(2)));
    assert_ne!(report.outer, Some(baseline));
    assert!(!report.projection_exact);
    assert_eq!(report.projection_origin, ProjectionOrigin::CutpointInduction);
    assert!(report.unsat_refinement);
    assert!(report.witnesses.is_empty());

    let capped = solve(&prepared, at, target, Limits { max_calls: 1, ..limits })?;
    assert_sound(&capped, baseline, &values, 1);
    assert_eq!(capped.calls, 1);
    assert_eq!(capped.stopped, Some(ir_sat::path::Unknown::Budget(ir_sat::path::Budget::Calls)));
    assert!(capped.witnesses.is_empty());

    for (limits, expected) in [
        (Limits { max_ticks: 0, ..limits }, ir_sat::path::Budget::Ticks),
        (Limits { max_gates: 1, ..limits }, ir_sat::path::Budget::Gates),
    ] {
        let report = solve(&prepared, at, target, limits)?;
        assert_sound(&report, baseline, &values, limits.max_calls);
        assert_eq!(report.status, Status::NotProjected);
        assert_eq!(report.stopped, Some(ir_sat::path::Unknown::Budget(expected)));
        assert!(report.witnesses.is_empty());
    }
    Ok(())
}

#[test]
fn infeasible_guard_requires_a_proof_not_a_budget_failure() -> Result<(), String> {
    let f = ir("
fn @empty(%x: bv4) -> bv4 {
  entry:
    %square: bv4 = mul %x, %x
    %low: bv4 = and %square, 3:bv4
    %different: bv1 = eq %low, 2:bv4
    br_if %different, dead, live
  dead:
    ret %x
  live:
    br_if 0:bv1, dead_by_facts, done
  dead_by_facts:
    ret 0:bv4
  done:
    ret %x
}");
    let at = BlockId(1);
    let target = returned(&f, at);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let facts = prepared.facts();
    assert!(facts.reachable(at));
    assert!(outcomes(&f, at, target, &mut Host(0))?.is_empty());
    let no_calls = Limits { max_calls: 0, ..Limits::default() };
    let budget = solve(&prepared, at, target, no_calls)?;
    assert_eq!(budget.status, Status::Partial);
    assert_eq!(budget.outer, facts.operand(at, target));
    assert!(budget.witnesses.is_empty());
    let proved = solve(&prepared, at, target, Limits::default())?;
    assert_eq!(proved.status, Status::Unreachable);
    assert_eq!(proved.outer, None);
    assert_eq!(proved.unreachability, Some(Unreachability::Unsat));
    assert_eq!(proved.projection_origin, ProjectionOrigin::BoundedPath);
    assert!(proved.witnesses.is_empty());
    assert_eq!(proved.calls, 1);

    let input = ir_sat::dep::Input::Register(ir_core::ast::RegId(42), None);
    for (block, limits, expected) in [
        (at, Limits::default(), ir_sat::dep::Verdict::Unreachable),
        (BlockId(4), Limits::default(), ir_sat::dep::Verdict::UnreadRegister),
        (at, no_calls, ir_sat::dep::Verdict::Unknown(ir_sat::path::Unknown::Budget(ir_sat::path::Budget::Calls))),
    ] {
        let scope = ir_sat::check::Scope::new(&prepared, limits);
        assert_eq!(ir_sat::dep::analyze(&scope, block, target, input)?, expected);
    }

    let dead_by_facts = BlockId(3);
    let by_facts = solve(&prepared, dead_by_facts, returned(&f, dead_by_facts), no_calls)?;
    assert_eq!(by_facts.status, Status::Unreachable);
    assert_eq!(by_facts.calls, 0);
    assert_eq!(by_facts.projection_origin, ProjectionOrigin::None);
    assert_eq!(by_facts.unreachability, Some(Unreachability::ValueAnalysis));
    assert!(solve(&prepared, BlockId(100), target, no_calls).is_err());
    assert!(solve(&prepared, at, &Operand::Value(ValueId(u32::MAX)), no_calls).is_err());
    Ok(())
}

#[test]
fn a_feasibility_call_is_not_an_unsat_refinement() -> Result<(), String> {
    let f = ir("fn @constant() -> bv8 { entry: ret 7:bv8 }");
    let at = BlockId(0);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let report = solve(&prepared, at, returned(&f, at), Limits::default())?;
    assert_eq!(report.status, Status::Complete);
    assert_eq!(report.calls, 1);
    assert!(report.projection_exact);
    assert!(!report.structural_refinement);
    assert!(!report.unsat_refinement);
    assert_eq!(report.witnesses, [7]);
    Ok(())
}

#[test]
fn unreachable_cutpoint_observation_keeps_its_inductive_origin() -> Result<(), String> {
    let f = ir("
fn @looping(%x: bv4) -> bv4 {
  entry:
    jump header(0:bv4)
  header(%i: bv4):
    %more: bv1 = ult %i, 8:bv4
    br_if %more, body, done
  body:
    %square: bv4 = mul %x, %x
    %low: bv4 = and %square, 3:bv4
    %impossible: bv1 = eq %low, 2:bv4
    br_if %impossible, dead, next
  next:
    %increment: bv4 = add %i, 1:bv4
    jump header(%increment)
  dead:
    ret %i
  done:
    ret %i
}");
    let at = BlockId(4);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    assert!(prepared.facts().reachable(at));
    let report = solve(&prepared, at, returned(&f, at), Limits::default())?;
    assert_eq!(report.status, Status::Unreachable, "{report:?}");
    assert_eq!(report.projection_origin, ProjectionOrigin::CutpointInduction);
    assert_eq!(report.unreachability, Some(Unreachability::Unsat));
    assert!(!report.projection_exact);
    Ok(())
}

#[test]
fn extremum_ordering_handles_full_width_and_opaque_widths() -> Result<(), String> {
    let f = ir("
fn @sign(%take: bv1) -> bv64 {
  entry:
    %pattern: bv64 = select %take, 0x8000000000000000:bv64, 0x7fffffffffffffff:bv64
    %mixed: bv64 = xor %pattern, 0x1111111111111111:bv64
    %out: bv64 = xor %mixed, 0x1111111111111111:bv64
    ret %out
}");
    let at = BlockId(0);
    let target = returned(&f, at);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let report = solve(&prepared, at, target, Limits::default())?;
    let values = outcomes(&f, at, target, &mut Host(0))?;
    let outer = report.outer.expect("concrete outcomes");
    assert_eq!(report.status, Status::Complete);
    assert_eq!(report.outer, hull(Width::B64, values));
    assert_eq!(outer.unsigned(), Some((i64::MAX as u64, 1 << 63)));
    assert_eq!(outer.signed(), Some((i64::MIN, i64::MAX)));

    let f = ir("fn @wide(%out: bv65) -> bv65 { entry: ret %out }");
    let target = returned(&f, at);
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let report = solve(&prepared, at, target, Limits::default())?;
    assert_eq!(report.status, Status::NotProjected);
    assert_eq!(report.outer, prepared.facts().operand(at, target));
    assert_eq!(report.calls, 0);
    assert!(report.witnesses.is_empty());
    Ok(())
}
