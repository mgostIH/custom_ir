use std::borrow::Cow;

use ir_analysis::view::PreparedFunction;
use ir_core::{ast::{Bits, BlockId, Operand, RegId, ValueId, Width}, text::parse};
use ir_passes::ReadOnlyImage;
use ir_sat::{check::Scope, dep::{Input, Verdict, analyze}, path::{Budget, Cause, Limits, Unknown}};

fn value(id: u32) -> Operand { Operand::Value(ValueId(id)) }
fn constant(n: u64) -> Operand { Operand::Imm(Bits::from_u64(Width::B8, n)) }

const BRANCH: &str = "
fn @branch(%selected: bv8, %other: bv8) -> bv8 {
  entry:
    %bit: bv1 = extract[0, bv1] %selected
    br_if %bit, observed, bypass
  observed:
    jump after
  bypass:
    ret 0:bv8
  after:
    ret %other
}";

#[test]
fn distinguishes_value_and_execution_dependence() -> Result<(), String> {
    let f = parse(BRANCH)?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let site = BlockId(1);
    let low = Input::Parameter(ValueId(0), Some((0, 1)));
    let high = Input::Parameter(ValueId(0), Some((1, 1)));
    let execution = analyze(&scope, site, &constant(42), low)?;
    let Verdict::ExecutionDependent { reaches, exits } = execution else { return Err(format!("{execution:?}")); };
    assert_eq!(reaches.params[0].low_u64() ^ exits.params[0].low_u64(), 1);
    assert_eq!(reaches.params[0].low_u64() & 1, 1);
    assert_eq!(reaches.params[1], exits.params[1]);
    assert_eq!(reaches.values, vec![Bits::from_u64(Width::B8, 42)]);
    assert!(exits.values.is_empty());

    let observed = analyze(&scope, site, &value(0), high)?;
    let Verdict::ValueDependent { first, second } = observed else { return Err(format!("{observed:?}")); };
    assert_eq!(first.params[0].low_u64() ^ second.params[0].low_u64(), 2);
    assert_eq!(first.params[0].low_u64() & 1, 1);
    assert_eq!(first.params[1], second.params[1]);
    assert_ne!(first.values, second.values);
    // If both dimensions can vary, report the value witness.
    assert!(matches!(analyze(&scope, site, &value(0), Input::Parameter(ValueId(0), None))?, Verdict::ValueDependent { .. }));
    assert_eq!(analyze(&scope, site, &constant(42), high)?, Verdict::Independent);
    assert_eq!(analyze(&scope, site, &constant(42), Input::Register(RegId(42), None))?, Verdict::UnreadRegister);
    Ok(())
}

#[test]
fn unresolved_transfers_and_effects_are_not_normal_returns() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (tail, cause) in [
        ("indirect_jump 0:bv32, 0x100:bv32", Cause::IndirectExit),
        ("call 0:bv32, 0x100:bv32, after", Cause::Call),
        ("barrier[23]\n    ret 0:bv8", Cause::Event),
        ("trap_exit[unimplemented]", Cause::Event),
    ] {
        let source = BRANCH.replace("bypass:\n    ret 0:bv8", &format!("bypass:\n    {tail}"));
        let f = parse(&source)?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        let verdict = analyze(&scope, BlockId(1), &constant(42), Input::Parameter(ValueId(0), Some((0, 1))))?;
        assert!(matches!(&verdict, Verdict::Unknown(Unknown::Imprecise(Some(loss))) if loss.cause == cause), "{verdict:?}");
    }

    let f = parse(&BRANCH.replace("bypass:\n    ret 0:bv8", "bypass:\n    trap_exit[7]"))?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    assert_eq!(analyze(&scope, BlockId(1), &constant(42), Input::Parameter(ValueId(0), Some((0, 1))))?, Verdict::Independent);
    Ok(())
}

#[test]
fn exhaustion_does_not_witness_a_bypass() -> Result<(), String> {
    let f = parse(&BRANCH.replace("bypass:\n    ret 0:bv8", "bypass:\n    jump exit\n  exit:\n    ret 0:bv8"))?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let input = Input::Parameter(ValueId(0), Some((0, 1)));
    let no_calls = Scope::new(&prepared, Limits { max_calls: 1, ..Limits::default() });
    assert_eq!(analyze(&no_calls, BlockId(1), &constant(42), input)?, Verdict::Unknown(Unknown::Budget(Budget::Calls)));
    let short = Scope::new(&prepared, Limits::default()).with_replay_steps(3);
    let verdict = analyze(&short, BlockId(1), &constant(42), input)?;
    assert!(matches!(&verdict, Verdict::Unknown(Unknown::Replay(why)) if why.contains("step budget")), "{verdict:?}");
    Ok(())
}

#[test]
fn execution_pairs_couple_ram_and_registers_across_different_slices() -> Result<(), String> {
    let f = parse("
fn @ram() -> bv8 {
  entry:
    %test: bv8 = read_mem[bv8, le, align=1] 16:bv64
    %take: bv1 = ne %test, 0:bv8
    br_if %take, observed, bypass
  observed:
    %data: bv8 = read_mem[bv8, le, align=1] 32:bv64
    ret %data
  bypass:
    %dispatch: bv8 = read_reg[3, bv8]
    %far: bv1 = ne %dispatch, 0:bv8
    br_if %far, first, second
  first:
    ret 0:bv8
  second:
    ret 1:bv8
}")?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, true)?;
    let scope = Scope::new(&prepared, Limits::default());
    let site = BlockId(1);
    let verdict = analyze(&scope, site, &value(2), Input::Memory { address: 16, bytes: 2 })?;
    let Verdict::ExecutionDependent { reaches, exits } = verdict else { return Err(format!("{verdict:?}")); };
    assert_ne!(reaches.memory[&16], 0);
    assert_eq!(exits.memory[&16], 0);
    assert_eq!(reaches.memory[&32], exits.memory[&32]);
    assert_eq!(reaches.registers[&RegId(3)], exits.registers[&RegId(3)]);
    assert_eq!(analyze(&scope, site, &constant(42), Input::Register(RegId(3), None))?, Verdict::Independent);
    Ok(())
}
