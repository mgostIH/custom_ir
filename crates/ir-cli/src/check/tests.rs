use super::*;
use ir_sat::check::{Cmp,BigInt};
use parse::{assertion,resolve_operand,resolve_block,site};
#[test]
fn assertions_parse_operators_by_position_and_length() -> Result<(), String> {
    let c = |value: i128| Operand2::Constant(BigInt::from(value));
    let wide = |text: &str| BigInt::parse_bytes(text.as_bytes(), 16).map(Operand2::Constant).ok_or("hex");
    for (text, value, cmp, rhs) in [
        ("%3<=0x10", "%3", Cmp::Ule, c(16)),
        ("%3 < 7", "%3", Cmp::Ult, c(7)),
        ("%3>=1", "%3", Cmp::Uge, c(1)),
        ("%3!=0", "%3", Cmp::Ne, c(0)),
        ("%3 >= +0", "%3", Cmp::Uge, c(0)),
        ("%3 s<= -1", "%3", Cmp::Sle, c(-1)),
        ("%3 s>-0x80", "%3", Cmp::Sgt, c(-128)),
        ("%3 s< 0X7f", "%3", Cmp::Slt, c(127)),
        ("%3 s>= -0x8000000000000000", "%3", Cmp::Sge, c(-(1 << 63))),
        ("%3 <= 0xffffffffffffffffffffffffffffffff", "%3", Cmp::Ule, wide("ffffffffffffffffffffffffffffffff")?),
        ("%3 s>= -0x100000000000000000000000000000000", "%3", Cmp::Sge, Operand2::Constant(-BigInt::from(1) << 128)),
        ("%3==-1", "%3", Cmp::Eq, c(-1)),
        ("%3<-1", "%3", Cmp::Ult, c(-1)),
        ("%3>=%4", "%3", Cmp::Uge, Operand2::Value("%4")),
        (" %a.b-c s< %d_e ", "%a.b-c", Cmp::Slt, Operand2::Value("%d_e")),
        // A name runs to the first character that cannot continue it.
        ("%vs<0", "%vs", Cmp::Ult, c(0)),
        ("%v s<0", "%v", Cmp::Slt, c(0)),
    ] {
        assert_eq!(assertion_atom(text)?, (value, cmp, rhs), "{text}");
    }
    assert_eq!(assertion_atom(" %low ")?, ("%low", Cmp::Ne, c(0)));
    for bad in [
        "%4 <",
        "% < 1",
        "%4 = 1",
        "%4 <> 1",
        "%4 < --1",
        "%4 < -",
        "%4 < +-1",
        "%4 < 0x",
        "%4 < 0x+1",
        "%4 < 1 2",
        "%4 < 1_0",
        "%4 < %",
        "%4 < %5 + 1",
        "4 < 1",
        "%4 s 1",
        "%4 =< 1",
        "%v<=1s",
    ] {
        assert!(assertion("bb0", bad).is_err(), "{bad}");
    }
    assert!(site("bb4").is_err());
    assert!(resolve_block(None, 8, "4").is_err());
    Ok(())
}

#[test]
fn assertion_rhs_register_name_is_validated_by_the_isa() -> Result<(), String> {
    let (_, _, Operand2::Value(rhs)) = assertion_atom("%v<=s1")? else {
        return Err("expected a register candidate on the assertion RHS".into());
    };
    let f = ir_core::text::parse("fn @leaf() -> () { entry: ret }")?;
    for arch in [&arch_x86::X86 as &dyn Lifter, &Gba, &Vr4300] {
        let err =
            resolve_operand(None, Some(arch), &f, BlockId(0), rhs).expect_err("accepted s1 as an ISA register name");
        assert_eq!(err, "unknown register \"s1\" for this architecture; expected regN or an ABI name");
    }
    Ok(())
}

#[test]
fn separate_block_preserves_operand_and_memory_input() -> Result<(), String> {
    let query = CheckKind::DependsOn.parse(Some("entry"), "%value:mem:0x100:1")?;
    assert!(matches!(query, CheckQuery::DependsOn { block: "entry", operand: "%value", input: "mem:0x100:1" }));

    let query = CheckQuery::Bounds { block: "done", operand: "%value" };
    let request =
        CheckRequest::new(std::slice::from_ref(&query), BoundOptions::default(), crate::format::TextFormat::Json)
            .validate_inline(ProofPolicy::Bounded)?;
    let parsed = crate::standalone::inline(
        "fn @value() -> bv8 { entry:
        jump done
    done:
        %value: bv8 = add 2:bv8, 3:bv8
        ret %value
    }",
    )?;
    let mut out = Vec::new();
    assert!(matches!(check_inline(&mut out, parsed, request)?, ReportStatus::Verdict(Outcome::Holds,_)));
    let row: Value = serde_json::from_slice(&out).map_err(|error| error.to_string())?;
    let observation = &row["observations"][0];
    assert_eq!(observation["block"], "done");
    assert_eq!(observation["operand"], "%value");
    assert_eq!(observation["outer"]["unsigned"], json!([5, 5]));
    Ok(())
}

#[test]
fn request_validation_rejects_incompatible_modes() {
    use crate::format::TextFormat::{Json, Text};

    let defaults = BoundOptions::default();
    let image = CheckMode::Image { modified: false };
    let config = CheckRequest::new(&[], BoundOptions { synthesize: true, ..defaults }, Json).config;
    assert!(config.validate(image, ProofPolicy::Local, std::iter::once(CheckKind::DependsOn)).is_err());

    let mut config = CheckRequest::new(&[], defaults, Json).config;
    config.use_caller_ranges = true;
    assert!(config.validate(CheckMode::Inline, ProofPolicy::Bounded, std::iter::once(CheckKind::Reach)).is_err());

    for (kind, format, mode) in [
        (CheckKind::Reach, Text, image),
        (CheckKind::DependsOn, Json, image),
        (CheckKind::Reach, Json, CheckMode::Inline),
        (CheckKind::Reach, Json, CheckMode::Image { modified: true }),
    ] {
        let mut config = CheckRequest::new(&[], defaults, format).config;
        config.seed = Some(SeedOutput::Inline);
        assert!(config.validate(mode, ProofPolicy::Bounded, std::iter::once(kind)).is_err());
    }
}

#[test]
fn bounded_replay_and_inline_caps_are_independent() -> Result<(), String> {
    use crate::format::TextFormat::Json;

    let defaults = BoundOptions::default();
    let mode = CheckMode::Image { modified: false };
    let validate = |settings, policy| {
        CheckRequest::new(&[], settings, Json).config.validate(mode, policy, std::iter::once(CheckKind::Reach))
    };
    validate(
        BoundOptions { replay_steps: DEFAULT_REPLAY_STEPS, inline_depth: MAX_INLINE_DEPTH, ..defaults },
        ProofPolicy::Bounded,
    )?;
    for (settings, field) in [
        (BoundOptions { replay_steps: DEFAULT_REPLAY_STEPS + 1, ..defaults }, "max_steps"),
        (BoundOptions { inline_depth: MAX_INLINE_DEPTH + 1, ..defaults }, "inline_depth"),
    ] {
        let reason = validate(settings, ProofPolicy::Bounded).expect_err("bounded cap");
        assert!(reason.contains(field), "{reason}");
        validate(settings, ProofPolicy::Local)?;
    }
    let no_calls = BoundOptions { limits: Limits { max_calls: 0, ..defaults.limits }, ..defaults };
    let reason = validate(no_calls, ProofPolicy::Local).expect_err("positive budget");
    assert!(reason.contains("max_calls"), "{reason}");
    Ok(())
}
