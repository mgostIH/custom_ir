use super::*;
use cartridge::inlined_size;
use parse::{assertion, resolve_block, site};
use receipts::call_stack_offsets;
use render::report;

#[test]
fn receipt_fallback_checks_spend_the_verdicts_solver_allowance() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let f = ir_core::text::parse(
        "fn @guard(%p: bv1) -> () { entry:
        br_if %p, fallback, continuation
      fallback:
        ret
      continuation:
        ret
    }",
    )?;
    let subject = Subject {
        entry: None,
        image_sha1: None,
        admission: None,
        placement: Default::default(),
        boot_mapping: None,
        label: "guarded projection".into(),
        prepared: PreparedFunction::new(Cow::Owned(f), &image, None, false)?,
        names: None,
        provenance: Provenance::new(),
        inlined: Vec::new(),
        retained: Vec::new(),
        reentry_call: None,
        redirected_calls: Vec::new(),
        windows: Vec::new(),
        trampolines: BTreeMap::new(),
        guarded_calls: None,
        receipts: Vec::new(),
        summarized: vec![SummaryCall {
            entry: Address { context: ContextId(0), pc: 0x1000 },
            line: "guarded callee".into(),
            callee: "guarded".into(),
            pc: None,
            guarded: true,
            fallbacks: vec![BlockId(1)],
        }],
    };
    let limits = Limits { max_calls: 1, ..Limits::default() };
    let budget = SolverBudget::new(limits.max_calls, limits.max_ticks);
    let options = Options {
        caller_index: None,
        source: Source::Ir,
        queries: &[CheckQuery::Reach { block: "bb2" }],
        limits,
        budget: Some(&budget),
        replay_steps: None,
        emit_ir: false,
        require_reachable: false,
        json: true,
        synthesize: false,
        telemetry: None,
        seed: None,
        private_stack: false,
        ordinary_ram: false,
        inline_depth: 0,
        summary_requested: false,
    };
    let mut out = Vec::new();
    report(&mut out, &options, &subject)?;
    let result: Value = serde_json::from_slice(&out).map_err(|error| error.to_string())?;
    assert_eq!(result["solver_work"]["calls"], 1, "{result}");
    assert_eq!(result["guards"][0]["status"], "reachable", "{result}");
    assert_eq!(result["observations"][0]["verdict"], "unknown", "{result}");
    assert!(result["observations"][0]["detail"].as_str().is_some_and(|s| s.contains("call limit")), "{result}");
    Ok(())
}

#[test]
fn repeated_return_selectors_charge_their_own_dead_exit_proofs() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    // Model the leftover indirect fallback after inlining an always-returning callee.
    let f = ir_core::text::parse(
        "fn @caller(%x: bv32) -> () { entry:
        %n: bv32 = add %x, 1:bv32
        %p: bv32 = mul %x, %n
        %odd: bv1 = trunc[bv1] %p
        br_if %odd, fallback, done
      fallback:
        indirect_jump 1:bv32, %x
      done:
        ret
    }",
    )?;
    let subject = Subject {
        entry: None,
        image_sha1: None,
        admission: None,
        placement: Default::default(),
        boot_mapping: None,
        label: "inlined caller".into(),
        prepared: PreparedFunction::new(Cow::Owned(f), &image, None, false)?,
        names: None,
        provenance: Provenance::new(),
        inlined: vec!["callee".into()],
        reentry_call: None,
        redirected_calls: Vec::new(),
        summarized: Vec::new(),
        retained: Vec::new(),
        windows: Vec::new(),
        trampolines: BTreeMap::new(),
        guarded_calls: None,
        receipts: Vec::new(),
    };
    for (max_calls, expected) in [(1, "unknown"), (2, "reachable")] {
        let limits = Limits { max_calls, ..Limits::default() };
        let budget = SolverBudget::new(max_calls, limits.max_ticks);
        let options = Options {
            caller_index: None,
            source: Source::Ir,
            queries: &[CheckQuery::Reach { block: "return" }, CheckQuery::Reach { block: "return" }],
            limits,
            budget: Some(&budget),
            replay_steps: None,
            emit_ir: false,
            require_reachable: false,
            json: true,
            synthesize: false,
            telemetry: None,
            seed: None,
            private_stack: false,
            ordinary_ram: false,
            inline_depth: 1,
            summary_requested: false,
        };
        let mut out = Vec::new();
        report(&mut out, &options, &subject)?;
        let result: Value = serde_json::from_slice(&out).map_err(|error| error.to_string())?;
        assert!(result["error"].is_null(), "{result}");
        for n in 0..2 {
            let row = &result["observations"][n];
            assert_eq!(row["verdict"], expected, "{result}");
            if max_calls == 1 {
                assert!(row["detail"].as_str().is_some_and(|s| s.contains("call limit")), "{result}");
            }
        }
        assert_eq!(result["solver_work"]["calls"], max_calls * 2, "{result}");
    }
    Ok(())
}

/// A caller stores a word below its SP, calls, then reads it back: the callee's
/// private window covers that word, so erasing the call must not make it private.
/// With SP lowered past the word before the call, the word is the caller's own.
#[test]
fn erasing_a_call_must_not_privatize_a_word_in_its_window() -> Result<(), String> {
    let caller = |frame: &str, call: &str| {
        ir_core::text::parse(&format!(
            "fn @caller() -> () {{ entry:
            %sp: bv32 = read_reg[13, bv32]
            %low: bv32 = add %sp, 0xfffffff8:bv32
            write_mem[bv32, le, align=4] %low, 0:bv32
            %lowered: bv32 = add %sp, {frame}:bv32
            write_reg[13, bv32] %lowered
            {call}
        after:
            %slot: bv32 = add %sp, 0xfffffff8:bv32
            %word: bv32 = read_mem[bv32, le, align=4] %slot
            write_reg[0, bv32] %word
            write_reg[13, bv32] %sp
            ret
        }}"
        ))
    };
    let call = "call 1:bv32, 0x08001000:bv32, after";
    let at_call = |frame: &str| -> Result<_, String> { Ok(call_stack_offsets(&caller(frame, call)?)) };
    assert_eq!(at_call("0")?, BTreeMap::from([(BlockId(0), Some(0))]));
    assert_eq!(at_call("0xfffffff0")?, BTreeMap::from([(BlockId(0), Some(-16))]));
    let erased = ir_analysis::frame::recover_with_contract(
        &caller("0", "jump after")?,
        &AAPCS,
        ir_analysis::frame::FrameContract::AbiPrivateLocals,
    )?;
    let window = |w: Range<i64>| hidden_slots(&erased, std::slice::from_ref(&w));
    // An 8-byte window below SP at the call covers the word; a 4-byte one does not.
    assert_eq!(window(-8..0), [-8]);
    assert!(window(-4..0).is_empty());
    // SP 16 bytes lower at the call: the window [-24, -16) leaves the word alone.
    assert!(window(-24..-16).is_empty());
    Ok(())
}

/// SP offsets at calls wrap at the pointer width, and a call that reads a
/// dominator's joined value directly sees the joined (unknown) offset.
#[test]
fn call_stack_offsets_wrap_and_follow_joined_values() -> Result<(), String> {
    let wrapped = ir_core::text::parse(
        "fn @wrap() -> () { entry:
            %sp: bv32 = read_reg[13, bv32]
            %a: bv32 = add %sp, 0x40000000:bv32
            %b: bv32 = add %a, 0x40000000:bv32
            %c: bv32 = add %b, 0x40000000:bv32
            %d: bv32 = add %c, 0x40000000:bv32
            write_reg[13, bv32] %d
            call 1:bv32, 0x08001000:bv32, after
        after:
            ret
        }",
    )?;
    assert_eq!(call_stack_offsets(&wrapped), BTreeMap::from([(BlockId(0), Some(0))]));
    let joined = ir_core::text::parse(
        "fn @join() -> () { entry:
            %sp: bv32 = read_reg[13, bv32]
            %x: bv32 = read_reg[0, bv32]
            %bit: bv1 = trunc[bv1] %x
            br_if %bit, short, long
        short:
            %s8: bv32 = add %sp, 0xfffffff8:bv32
            jump merge(%s8)
        merge(%saved: bv32):
            jump call
        call:
            write_reg[13, bv32] %saved
            call 1:bv32, 0x08001000:bv32, after
        after:
            ret
        long:
            jump longer
        longer:
            %s4: bv32 = add %sp, 0xfffffffc:bv32
            jump merge(%s4)
        }",
    )?;
    assert_eq!(call_stack_offsets(&joined), BTreeMap::from([(BlockId(3), None)]));
    Ok(())
}

/// Review regression: the expansion budget counts what `inline_call` adds for each
/// callee machine return (a fallback block and its guard), not just the two bodies.
#[test]
fn the_inline_budget_bounds_the_inlined_function() -> Result<(), String> {
    let caller = ir_core::text::parse(
        "fn @caller() -> () { entry:
            call 1:bv32, 0x08001000:bv32, after
        after:
            ret
        }",
    )?;
    let callee = ir_core::text::parse(
        "fn @callee() -> () { entry:
            %lr: bv32 = read_reg[14, bv32]
            %bit: bv1 = extract[0, bv1] %lr
            br_if %bit, thumb, arm
        thumb:
            indirect_jump 1:bv32, %lr
        arm:
            indirect_jump 0:bv32, %lr
        }",
    )?;
    let back = Address { context: THUMB, pc: 0x0800_0004 };
    let inlined = inline_call(&caller, BlockId(0), &callee, CalleeReturn::Jump(back))?.function;
    let insts = inlined.blocks.iter().map(|b| b.insts.len()).sum::<usize>();
    assert_eq!(inlined_size(&caller, &callee), (inlined.blocks.len(), insts));
    Ok(())
}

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
    assert!(matches!(check_inline(&mut out, parsed, request)?, ReportStatus::Verdict(Outcome::Holds)));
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
