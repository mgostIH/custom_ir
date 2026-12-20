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
fn shared_gate_cannot_hide_a_feasible_unresolved_transfer() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let selected = Input::Parameter(ValueId(1), None);
    for (tail, cause) in [
        ("indirect_jump 0:bv32, 0x100:bv32", Cause::IndirectExit),
        ("call 0:bv32, 0x100:bv32, after", Cause::Call),
    ] {
        let f = parse(&BRANCH.replace("bypass:\n    ret 0:bv8", &format!("bypass:\n    {tail}")))?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        // The only explicit reaching arm and the unresolved arm have opposite
        // values of the unchanged gate. The opaque arm could enter the site.
        let at = BlockId(1);
        for input in [selected, Input::Register(RegId(42), None)] {
            let verdict = analyze(&scope, at, &constant(42), input)?;
            assert!(matches!(&verdict, Verdict::Unknown(Unknown::Imprecise(Some(loss))) if loss.cause == cause), "{verdict:?}");
        }
        assert!(matches!(analyze(&scope, at, &value(1), selected)?, Verdict::ValueDependent { .. }));
    }

    // The local CFG cannot reach the observation at all, but its unseen
    // continuation prevents a proof of unreachability.
    let f = parse(&BRANCH.replace("br_if %bit, observed, bypass", "br_if 0:bv1, observed, bypass")
        .replace("bypass:\n    ret 0:bv8", "bypass:\n    indirect_jump 0:bv32, 0x100:bv32"))?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let verdict = analyze(&scope, BlockId(1), &constant(42), selected)?;
    assert!(matches!(&verdict, Verdict::Unknown(Unknown::Imprecise(Some(loss))) if loss.cause == Cause::IndirectExit), "{verdict:?}");

    let f = parse(&BRANCH.replace("br_if %bit, observed, bypass", "br_if 1:bv1, observed, bypass")
        .replace("bypass:\n    ret 0:bv8", "bypass:\n    indirect_jump 0:bv32, 0x100:bv32"))?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    assert_eq!(analyze(&scope, BlockId(1), &constant(42), selected)?, Verdict::Independent);
    Ok(())
}

#[test]
fn synthetic_notification_can_divert_before_the_observed_terminator() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (before, site) in [("observed:\n    ", BlockId(1)), ("bypass:\n    ", BlockId(2))] {
        let f = parse(&BRANCH.replace(before, &format!("{before}trap[unimplemented]\n    ")))?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        for input in [Input::Parameter(ValueId(1), None), Input::Register(RegId(42), None)] {
            let verdict = analyze(&scope, BlockId(1), &constant(42), input)?;
            assert!(matches!(&verdict, Verdict::Unknown(Unknown::Imprecise(Some(loss)))
                if loss.site == ir_core::provenance::Site::Inst(site, 0) && loss.cause == Cause::Event), "{verdict:?}");
        }
    }
    Ok(())
}

#[test]
fn bypass_return_cannot_use_an_unrecorded_reply() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let selected = Input::Parameter(ValueId(0), Some((0, 1)));
    let f = parse(&BRANCH.replace("bypass:\n    ret 0:bv8", "bypass:\n    %reply:bv8 = read_input[1,bv8]\n    ret %reply"))?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, true)?;
    let scope = Scope::new(&prepared, Limits::default());
    let decision = analyze(&scope, BlockId(1), &constant(42), selected)?;
    let Verdict::ExecutionDependent { reaches, exits } = decision else { return Err(format!("{decision:?}")); };
    assert!(reaches.inputs.is_empty());
    assert_eq!(exits.inputs[0].source, 1);
    {
        let read = "read_mem[bv8, le, align=1] 16:bv64";
        let missing = "unrecorded replay RAM byte";
        let f = parse(&BRANCH.replace("bypass:\n    ret 0:bv8", &format!("bypass:\n    %reply: bv8 = {read}\n    ret %reply")))?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, true)?;
        let scope = Scope::new(&prepared, Limits::default());
        let verdict = analyze(&scope, BlockId(1), &constant(42), selected)?;
        assert!(matches!(&verdict, Verdict::Unknown(Unknown::Replay(why)) if why.contains(missing)), "{verdict:?}");
    }
    let image = ReadOnlyImage::new(&[(16, &[7])])?;
    let f = parse(&BRANCH.replace("bypass:\n    ret 0:bv8",
        "bypass:\n    %known: bv8 = read_mem[bv8, le, align=1] 16:bv64\n    ret %known"))?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    assert!(matches!(analyze(&scope, BlockId(1), &constant(42), selected)?, Verdict::ExecutionDependent { .. }));

    let f = parse(&BRANCH.replace("bypass:\n    ret 0:bv8",
        "bypass:\n    %reg: bv8 = read_reg[3, bv8]\n    ret %reg"))?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let verdict = analyze(&scope, BlockId(1), &constant(42), selected)?;
    let Verdict::ExecutionDependent { reaches, exits } = verdict else { return Err(format!("{verdict:?}")); };
    assert_eq!(reaches.registers.get(&RegId(3)), Some(&Bits::from_u64(Width::B8, 0)));
    assert_eq!(reaches.registers, exits.registers);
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
