use ir_analysis::value::AbsVal;
use ir_core::{ast::ValueId, text::parse};

use super::*;

fn bits(n: u64) -> Bits { Bits::from_u64(Width::B8, n) }

#[test]
fn verdict_mutant_controls() -> Result<(), String> {
    let f = parse("fn @observation(%p: bv8) -> bv8 {
        entry:
            %out: bv8 = and %p, 1:bv8
            ret %out
    }")?;
    let exe = Executable::new(&f)?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let block = BlockId(0);
    let site = Site::Term(block);
    let out = Operand::Value(ValueId(1));
    let zero = Operand::Imm(bits(0));
    let assertion = Assertion { cmp: Cmp::Eq, rhs: &zero, constant: true };
    let points = BTreeMap::from([(site, vec![out.clone()])]);
    let run = |arg| execute(&exe, Entry { args: vec![bits(arg)], ..Entry::default() }, &points, None);
    let traces = [run(0)?, run(1)?];
    let samples: Vec<_> = traces.iter().flat_map(|trace| trace.at(site)).collect();
    let vary = Vary::Param(0, 0);

    let reach = check::reach(&scope, block)?;
    assert_eq!(check_reach(&exe, site, &samples, &reach)?, "witness");
    assert!(check_reach(&exe, site, &samples, &check::Verdict::Proved).is_err(), "false UNREACHABLE survived");
    let check::Verdict::Witnessed(mut wrong_reach) = reach else { unreachable!() };
    wrong_reach.params.clear();
    assert!(check_reach(&exe, site, &samples, &check::Verdict::Witnessed(wrong_reach)).is_err(), "malformed reach witness survived");

    let checked = check::assert(&scope, block, &out, Cmp::Eq, Rhs::constant(0))?;
    assert_eq!(assertion.validate(&exe, site, &out, &samples, &checked)?, "witness");
    assert!(assertion.validate(&exe, site, &out, &samples, &check::Verdict::Proved).is_err(), "false PROVED survived");
    let well_formed_non_refutation = check::Verdict::Witnessed(Witness { params: vec![bits(0)], values: vec![bits(0)], ..Witness::default() });
    assert!(assertion.validate(&exe, site, &out, &samples, &well_formed_non_refutation).is_err(), "non-refuting witness survived");

    let mut bounds = symabs::tighten(&scope, block, &out)?;
    assert_eq!(check_bounds(&scope, &exe, block, &out, &samples, &bounds)?, "witness");
    bounds.outer = Some(AbsVal::constant(Width::B8, 0));
    assert!(check_bounds(&scope, &exe, block, &out, &samples, &bounds).is_err(), "underapproximated bounds survived");
    bounds.outer = Some(AbsVal::top(Width::B8));
    bounds.witnesses.push(2);
    assert!(check_bounds(&scope, &exe, block, &out, &samples, &bounds).is_err(), "impossible bounds witness survived");

    let dependence = dep::analyze(&scope, block, &out, vary.query(&f))?;
    let pairs = [(run(0)?, run(1)?)];
    assert_eq!(check_dep(&exe, site, &out, vary, &pairs, &dependence)?, "witness");
    assert!(check_dep(&exe, site, &out, vary, &pairs, &dep::Verdict::Independent).is_err(), "false INDEPENDENT survived");
    let dep::Verdict::ValueDependent { first, mut second } = dependence else { unreachable!() };
    second.params[0] = bits(second.params[0].low_u64() ^ 2);
    assert!(check_dep(&exe, site, &out, vary, &pairs, &dep::Verdict::ValueDependent { first, second }).is_err(), "uncoupled witness pair survived");

    let reports = sink::analyze(&scope, sink::Selector::Block(block), &BTreeMap::new(), |_| false)?;
    let mut corrupt = reports.into_iter().next().ok_or("missing block sink report")?.result;
    let ops = sink_ops(&f, site);
    assert_eq!(check_sink(&exe, site, &ops, &traces, &corrupt)?, "witness");
    assert!(check_sink(&exe, site, &ops, &traces, &sink::Verdict::Unreachable).is_err(), "false unreachable sink survived");
    let sink::Verdict::Reachable { witness, .. } = &mut corrupt else { unreachable!() };
    witness.values[0] = bits(witness.values[0].low_u64() ^ 1);
    assert!(check_sink(&exe, site, &ops, &traces, &corrupt).is_err(), "wrong sink witness operands survived");
    Ok(())
}

#[test]
fn loop_outer_only_mutant_controls() -> Result<(), String> {
    let f = parse("fn @walk(%input: bv8) -> bv8 {
        entry:
            jump header(1:bv8)
        header(%word: bv8):
            %within: bv1 = ult %word, 7:bv8
            br_if %within, back, exit
        back:
            %flag: bv8 = and %input, 2:bv8
            %step: bv8 = add %flag, 2:bv8
            %next: bv8 = add %word, %step
            jump header(%next)
        exit:
            ret %word
    }")?;
    let exe = Executable::new(&f)?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let cut = BlockId(1);
    let site = Site::Term(cut);
    let word = Operand::Value(f.blocks[1].params[0].id);
    let points = BTreeMap::from([(site, vec![word.clone()])]);
    let traces = (0..=u8::MAX).map(|param| {
        execute(&exe, Entry { args: vec![bits(param.into())], ..Entry::default() }, &points, None)
    }).collect::<Result<Vec<_>, _>>()?;
    let concrete: Vec<_> = traces.iter().flat_map(|trace| trace.at(site)).collect();
    assert_eq!(concrete.iter().map(|v| v[0].low_u64()).collect::<BTreeSet<_>>(), BTreeSet::from([1, 3, 5, 7, 9]));

    let mut bounds = symabs::tighten(&scope, cut, &word)?;
    assert_eq!(check_bounds(&scope, &exe, cut, &word, &concrete, &bounds)?, "inductive outer-only");
    // The value 9 fits the mask of 0..=8, but not its endpoint.
    bounds.outer = AbsVal::top(Width::B8).restrict_unsigned(0, 8);
    assert!(check_bounds(&scope, &exe, cut, &word, &concrete, &bounds)
        .expect_err("narrowed range survived").starts_with("bounds exclude concrete value"));
    // A broad interval still cannot stand in for correct known bits.
    bounds.outer = AbsVal::top(Width::B8).restrict_known_bits(1, 0);
    assert!(check_bounds(&scope, &exe, cut, &word, &concrete, &bounds)
        .expect_err("incorrect bit mask survived").starts_with("known bits exclude concrete value"));
    Ok(())
}

#[test]
fn dead_fault_witness_mutant() -> Result<(), String> {
    let f = parse("fn @dead_fault() -> bv8 {
        entry:
            %dead: bv32 = read_mem[bv32, le, align=4] 1:bv32
            ret 0:bv8
    }")?;
    let exe = Executable::new(&f)?;
    let block = BlockId(0);
    let site = Site::Term(block);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    assert_eq!(check_reach(&exe, site, &[], &check::reach(&scope, block)?)?, "unreachable");
    assert!(check_reach(&exe, site, &[], &check::Verdict::Witnessed(Witness::default())).is_err(), "witness crossing the dead fault survived");
    Ok(())
}

#[test]
fn effects_mutant_controls() -> Result<(), String> {
    let f = parse("fn @effects() -> () {
        entry:
            %v: bv8 = read_mem[bv8, le, align=1] 4097:bv32
            write_mem[bv8, le, align=1] 8193:bv32, %v
            %i: bv8 = read_input[1, bv8]
            %d: bv8 = device_read[2, bv8]
            device_write[3, bv8] %d
            barrier[fence]
            trap[7]
            call 0:bv32, 16384:bv32, done
        done:
            ret
    }")?;
    let callee = parse("fn @callee() -> () { entry: ret }")?;
    let key = ROOT;
    let target = Address { context: ContextId(0), pc: 16384 };
    let funcs = BTreeMap::from([(key, f.clone()), (target, callee)]);
    let analysis = ir_analysis::analyze(&funcs, &AAPCS)?;
    let summary = || {
        effects::summarize(&funcs, &analysis, &AAPCS)?.remove(&key)
            .ok_or_else(|| "missing effects summary for root".to_owned())
    };
    let entry = Entry::default();
    let trace = execute(&Executable::new(&f)?, entry.clone(), &Points::new(), None)?;
    assert!(trace.fault.is_none());
    let validate = |effects| check_effects(&f, &entry, &effects, &trace, &mut Tally::default());
    validate(summary()?)?;
    type Mutation = (&'static str, fn(&mut Effects));
    let mutations: [Mutation; 9] = [
        ("RAM read", |e| e.memory_reads.clear()),
        ("RAM write", |e| e.memory_writes.clear()),
        ("RAM address", |e| {
            e.memory_reads = e.memory_reads.iter().map(|r| MemoryRegion { offset: r.offset + 1, ..*r }).collect();
        }),
        ("direct call", |e| e.direct_callees.clear()),
        ("trap", |e| e.trap = false),
        ("read input", |e| e.read_input = false),
        ("device read", |e| e.device_read = false),
        ("device write", |e| e.device_write = false),
        ("barrier", |e| e.barrier = false),
    ];
    for (name, mutate) in mutations {
        let mut mutant = summary()?;
        mutate(&mut mutant);
        assert!(validate(mutant).is_err(), "effect omission {name} survived");
    }
    let mut unknown = summary()?;
    unknown.memory_reads.clear();
    unknown.unknown_memory_read = true;
    validate(unknown)?;
    Ok(())
}

#[test]
fn synchronous_fp_trap_effect_control() -> Result<(), String> {
    let f = parse("fn @fp_effect() -> () {
        entry:
            %unused: bv32, %flags: bv5 = fadd[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=on] 1:bv32, 1:bv32, 0:bv3
            ret
    }")?;
    let exe = Executable::new(&f)?;
    let entry = Entry::default();
    let trace = execute(&exe, entry.clone(), &Points::new(), None)?;
    assert!(matches!(trace.effects.as_slice(), [(_, Effect::Request(Request::Trap(TrapReason::FpSubnormal)))]));
    let funcs = BTreeMap::from([(ROOT, f.clone())]);
    let analysis = ir_analysis::analyze(&funcs, &AAPCS)?;
    let mut summary = effects::summarize(&funcs, &analysis, &AAPCS)?.remove(&ROOT)
        .ok_or("missing effects summary for FP fixture")?;
    let validate = |e: &Effects| check_effects(&f, &entry, e, &trace, &mut Tally::default());
    validate(&summary)?;
    summary.trap = false;
    assert!(validate(&summary).is_err(), "FP trap omission survived");
    Ok(())
}
