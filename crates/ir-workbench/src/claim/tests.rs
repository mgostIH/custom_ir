use super::*;
use cartridge::inlined_size;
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
    let mut subject = IrSubject::new(f, None, &image, false)?;
    subject.body.inlined.push("callee".into());
    for (max_calls, expected) in [(1, "unknown"), (2, "reachable")] {
        let limits = Limits {
            max_calls,
            ..Default::default()
        };
        let budget = SolverBudget::new(max_calls, limits.max_ticks);
        let options = QueryLimits {
            limits,
            budget: Some(&budget),
            ..Default::default()
        };
        let mut batch = QueryBatch::new(Subject::Ir(&subject), options, 2);
        for _ in 0..2 {
            let row = batch.check(&CheckQuery::Reach { block: "return" })?.into_record();
            assert_eq!(row["verdict"], expected, "{row}");
            if max_calls == 1 {
                assert!(
                    row["detail"].as_str().is_some_and(|s| s.contains("call limit")),
                    "{row}"
                );
            }
        }
        assert_eq!(batch.extra_work().0 + budget.work().0, max_calls * 2);
    }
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
    let back = Address {
        context: THUMB,
        pc: 0x0800_0004,
    };
    let inlined = inline_call(&caller, BlockId(0), &callee, CalleeReturn::Jump(back))?.function;
    let insts = inlined.blocks.iter().map(|b| b.insts.len()).sum::<usize>();
    assert_eq!(inlined_size(&caller, &callee), (inlined.blocks.len(), insts));
    Ok(())
}

fn admit(words: &[u32]) -> Result<AdmittedImage, String> {
    let mut rom = vec![0; 0x1040];
    rom[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    rom[8..12].copy_from_slice(&0x80000400u32.to_be_bytes());
    for (bytes, word) in rom[0x1000..].chunks_exact_mut(4).zip(words) {
        bytes.copy_from_slice(&word.to_be_bytes());
    }
    ir_image::admit(
        ir_image::ImageSource::N64(rom),
        ir_image::PlacementRequest::default(),
        ir_image::AdmissionPolicy::default(),
    )
    .map_err(|e| e.to_string())
}
fn prepare_fixture<'a>(image: &'a AdmittedImage, mem: &'a MachineMemory<'a>) -> Result<MachineSubject<'a>, String> {
    let ImageBytes::N64(n) = image.bytes() else {
        unreachable!()
    };
    prepare_machine(image, MachinePreparation::new(mem, n.entry)).map_err(|e| e.to_string())
}
fn universal(subject: &MachineSubject, control: &ControlAssessment, property: Property) -> Result<Decision, String> {
    let statement = BoundStatement::bind(
        Subject::Machine(subject),
        format!("{property:?}"),
        vec![Site::Term(BlockId(0))],
        property,
        &[],
    );
    decide(
        statement,
        "projection",
        json!({}),
        Evidence::Universal(property),
        control,
    )
}
#[test]
fn universal_families_require_this_live_owner_and_preserve_local_evidence() -> Result<(), String> {
    use Property::*;
    let image = admit(&[0x03e00008, 0])?;
    let mem = MachineMemory::new(&image, None)?;
    let closed = prepare_fixture(&image, &mem)?;
    let mut other = prepare_fixture(&image, &mem)?;
    assert!(
        matches!(assess_control(&closed), ControlAssessment::Closed(_)),
        "{:?}",
        closed.control_issue()
    );
    assert!(universal(&closed, &assess_control(&other), Assertion).is_err());
    other.premises.push(Premise::PrivateStack);
    let direct = admit(&[0x0c000200, 0, 0x03e00008, 0])?;
    let direct_mem = MachineMemory::new(&direct, None)?;
    let open = prepare_fixture(&direct, &direct_mem)?;
    assert!(matches!(
        open.control_issue().map(|x| x.kind),
        Some(OpenControlReason::OpaqueCall(_))
    ));
    for property in [
        Unreachable,
        Assertion,
        Bounds,
        LoopInvariant,
        Independent,
        UnreadRegister,
        SinkAbsence,
        SinkOperands,
        SinkInventory,
        ExcludedBranch,
        Equivalent,
    ] {
        assert!(matches!(
            universal(&closed, &assess_control(&closed), property)?,
            Decision::Machine(_)
        ));
        assert!(matches!(
            universal(&other, &assess_control(&other), property)?,
            Decision::Conditional(_)
        ));
        let decision = universal(&open, &assess_control(&open), property)?;
        assert_eq!(decision.status(), "unknown");
        assert!(decision.local().is_some());
    }
    Ok(())
}
#[test]
fn indirect_call_keeps_entry_witness_but_cannot_certify_empty_sinks() -> Result<(), String> {
    let image = admit(&[0x0320f809, 0, 0x03e00008, 0])?;
    let mem = MachineMemory::new(&image, None)?;
    let s = prepare_fixture(&image, &mem)?;
    assert!(matches!(
        s.control_issue().map(|x| x.kind),
        Some(OpenControlReason::IndirectCall(_))
    ));
    let entry = check_machine(&s, &CheckQuery::Reach { block: "bb0" }, QueryLimits::default())?;
    assert!(matches!(entry.decision(), Decision::Witnessed(_)));
    let empty = check_machine(&s, &CheckQuery::Sink { selector: "device" }, QueryLimits::default())?;
    assert_eq!(empty.decision().status(), "unknown");
    assert_eq!(empty.reachability().status(), SiteReachability::Undetermined);
    Ok(())
}
#[test]
fn reentry_into_eliminated_delay_slot_cannot_be_waived() -> Result<(), String> {
    let image = admit(&[0x0c000101, 0, 0x03e00008, 0])?;
    let mem = MachineMemory::new(&image, None)?;
    let s = prepare_fixture(&image, &mem)?;
    assert!(
        matches!(
            s.control_issue().map(|x| x.kind),
            Some(OpenControlReason::DirectReentry(_))
        ),
        "{:?}",
        s.control_issue()
    );
    Ok(())
}
