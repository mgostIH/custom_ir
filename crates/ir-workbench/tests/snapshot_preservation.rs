use arch_common::{MachineTarget, abi::SYSV, registers::x86};
use ir_analysis::snapshot::{CodeSnapshot, PlacementBinding, SnapshotLiftPolicy};
use ir_core::{
    ast::{Bits, RegId, Width},
    provenance::Address,
};
use ir_sat::{
    footprint::{ByteRange, Commit, EffectKind, Operation},
    receipt::{MachineKind, Program, bind_machine},
    spec::{Byte, Contract, ExactLimits, Region, RegionKind, WordInit, preservation},
};
use ir_workbench::claim::snapshot::{
    SnapshotOrigin,
    emitter::{BoundLeaf, EmitterCheck, EmitterOutcome},
    preservation::{
        BoundSnapshot, EntryDomain, FramePreservation, Outcome, Publication, Report, TemporalExclusion,
    },
};

const BASE: u64 = 0x401000;
const STACK: u64 = 0x7ff8;
const STORE: &[u8] = &[0xc6, 0x07, 0x55, 0xc3]; // mov byte [rdi], 0x55; ret

fn snapshot(bytes: &[u8]) -> Result<CodeSnapshot, String> {
    let target = MachineTarget::X86_SYSV;
    let placement =
        PlacementBinding::new(BASE, bytes.len(), x86::LONG, target).map_err(|e| e.to_string())?;
    CodeSnapshot::new(placement, bytes, SnapshotLiftPolicy::default_for(target))
        .map_err(|e| e.to_string())
}

fn bind(code: &CodeSnapshot, pc: u64) -> Result<BoundSnapshot, String> {
    BoundSnapshot::from_snapshot(
        code,
        Address {
            context: x86::LONG,
            pc,
        },
        SnapshotOrigin::detached_bytes(code),
        Publication::CoherentIdentity,
    )
    .map_err(|e| e.to_string())
}

fn word(v: u64) -> Bits {
    Bits::from_u64(Width::B64, v)
}
fn fixed(v: u64) -> WordInit {
    WordInit::Fixed(word(v))
}
fn domain(pointer: WordInit) -> EntryDomain {
    EntryDomain {
        registers: [(x86::RSP, fixed(STACK)), (SYSV.args[0], pointer)].into(),
        ..Default::default()
    }
}

#[test]
fn specialized_comparison_cannot_prove_preservation_under_daz() -> Result<(), String> {
    // ucomiss xmm0, xmm1; jne done; mov byte [rdi], 0x55; done: ret.
    // The least positive subnormal compares equal to zero with DAZ enabled,
    // but not under the specialized lift's default-MXCSR assumption.
    let bytes = [0x0f, 0x2e, 0xc1, 0x75, 0x03, 0xc6, 0x07, 0x55, 0xc3];
    let windows = [0, 3, 5, 8].map(|off| Address {
        context: x86::LONG,
        pc: BASE + off,
    });
    let program = Program::linked(
        MachineKind::X86SysVElf64,
        &SYSV,
        &arch_x86::AnalysisView::LOSSLESS.and_default_mxcsr(),
        BASE,
        &bytes,
        windows[0],
        &windows,
    )?;
    let limits = ExactLimits::default();
    let mut contract = Contract {
        registers: domain(fixed(BASE)).registers,
        regions: vec![Region::absolute(BASE, vec![Byte::ANY], RegionKind::Ram)?],
        ..Default::default()
    };
    bind_machine(&program, &mut contract, limits.max_bytes)?;
    for (reg, value) in [(x86::MXCSR, 0x1fc0), (RegId(32), 1), (RegId(33), 0)] {
        let width = x86::BANK.width(reg).ok_or("missing x86 register")?;
        contract
            .registers
            .insert(reg, WordInit::Fixed(Bits::from_u64(width, value)));
    }
    let d = [ByteRange::checked(BASE, 1)?];
    assert!(matches!(
        preservation::check(program.original().function(), &contract, &d, limits).outcome(),
        Outcome::Refused(why) if why.contains("MXCSR")
    ));
    Ok(())
}

#[test]
fn replay_rejects_lift_premises_even_for_identical_store_bytes() -> Result<(), String> {
    let code = snapshot(STORE)?;
    let subject = bind(&code, BASE)?;
    let limits = ExactLimits::default();
    let evidence = subject.check(domain(fixed(BASE)), limits);
    let Outcome::Violated(witness) = evidence.outcome() else {
        panic!("{:?}", evidence.report())
    };
    let entry = evidence.entry();
    let windows = [
        entry,
        Address {
            pc: BASE + 3,
            ..entry
        },
    ];
    for lifter in [
        arch_x86::AnalysisView::LOSSLESS,
        arch_x86::AnalysisView::LOSSLESS.and_default_mxcsr(),
        arch_x86::assume_canonical_memory_and_control_targets(),
    ] {
        let program = Program::linked(
            MachineKind::X86SysVElf64,
            &SYSV,
            &lifter,
            BASE,
            STORE,
            entry,
            &windows,
        )?;
        let mut contract = Contract {
            registers: evidence.registers().clone(),
            regions: evidence.regions().to_vec(),
            ..Default::default()
        };
        bind_machine(&program, &mut contract, limits.max_bytes)?;
        let replay = preservation::replay(
            program.original().function(),
            &contract,
            &[evidence.fetch().bytes()],
            witness,
            limits.max_blocks,
        );
        if program.lift_policy() == arch_common::X86LiftPolicy::default() {
            replay?;
        } else {
            assert!(matches!(replay, Err(why) if why.contains("lossless lift")));
        }
    }
    Ok(())
}

#[test]
fn disjoint_symbolic_buffer_preserves_the_bound_writable_fetch_window() -> Result<(), String> {
    let code = snapshot(STORE)?;
    let subject = bind(&code, BASE)?;
    let mut inputs = domain(WordInit::range(word(0x6000), word(0x6007))?);
    inputs.regions.push(Region::absolute(
        0x6000,
        vec![Byte::ANY; 8],
        RegionKind::Ram,
    )?);
    let evidence = subject.check(inputs, ExactLimits::default());
    assert_eq!(evidence.outcome(), Outcome::Preserved);
    assert!(matches!(
        evidence.report(),
        Report::Checked {
            frame: FramePreservation::Proved,
            temporal: TemporalExclusion::Proved
        }
    ));
    assert_eq!(evidence.premise().digest(), code.key());
    assert_eq!(evidence.origin(), &SnapshotOrigin::detached_bytes(&code));
    assert_eq!(evidence.entry(), code.placement().start_address());
    assert_eq!(evidence.snapshot().bytes(), STORE);
    for op in [Operation::Read, Operation::Write, Operation::Fetch] {
        assert!(evidence.fetch().permits(op, evidence.fetch().bytes()));
    }
    assert!(!evidence.fetch().permissions().immutable);
    assert!(subject.replay(&evidence).is_err());
    Ok(())
}

#[test]
fn interior_store_is_replayed_at_the_original_pc_not_faulted_or_folded() -> Result<(), String> {
    let code = snapshot(STORE)?;
    let subject = bind(&code, BASE)?;
    let evidence = subject.check(domain(fixed(BASE + 1)), ExactLimits::default());
    let Outcome::Violated(witness) = evidence.outcome() else {
        panic!("{:?}", evidence.report())
    };
    let effect = &witness.first.effect;
    assert_eq!(effect.at.pc, Some(code.placement().start_address()));
    assert_eq!(effect.address, BASE + 1);
    assert_eq!(effect.kind(), EffectKind::Store);
    assert_eq!(effect.value(), &Bits::from_u64(Width::B8, 0x55));
    assert_eq!(effect.footprint().commit(), &Commit::Uniform(true));
    assert_eq!(
        witness.first.overlap,
        std::slice::from_ref(&(BASE + 1..=BASE + 1))
    );
    assert!(
        matches!(evidence.report(), Report::Checked { frame: FramePreservation::Changed { address }, .. } if *address == BASE + 1)
    );
    assert!(
        evidence
            .regions()
            .iter()
            .any(|r| r.absolute_base() == Ok(BASE) && r.kind == RegionKind::Ram)
    );
    subject.replay(&evidence)?;
    assert!(bind(&code, BASE + 3)?.replay(&evidence).is_err());
    let other = snapshot(&[0xc6, 0x07, 0x56, 0xc3])?;
    assert!(bind(&other, BASE)?.replay(&evidence).is_err());
    assert!(
        BoundSnapshot::from_snapshot(
            &other,
            other.placement().start_address(),
            SnapshotOrigin::detached_bytes(&code),
            Publication::CoherentIdentity,
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn write_and_restore_has_a_true_frame_and_a_false_temporal_property() -> Result<(), String> {
    // not byte [rdi]; not byte [rdi]; ret. The second NOT must see the first
    // committed value through the same physical alias, not a frozen overlay.
    let code = snapshot(&[0xf6, 0x17, 0xf6, 0x17, 0xc3])?;
    let subject = bind(&code, BASE)?;
    let mut inputs = domain(fixed(BASE + 1));
    inputs
        .regions
        .push(Region::absolute(BASE, vec![Byte::ANY; 5], RegionKind::Ram)?);
    let evidence = subject.check(inputs, ExactLimits::default());
    let Report::Checked {
        frame: FramePreservation::Proved,
        temporal: TemporalExclusion::Violated(w),
    } = evidence.report()
    else {
        panic!("{:?}", evidence.report())
    };
    assert_eq!(w.first.effect.at.pc, Some(code.placement().start_address()));
    assert_eq!(
        w.first.effect.value().low_u64(),
        u64::from(!code.bytes()[1])
    );
    assert_eq!(
        w.first.overlap,
        std::slice::from_ref(&(BASE + 1..=BASE + 1))
    );
    assert_eq!(w.inputs.memory[0], code.bytes());
    subject.replay(&evidence)
}

#[test]
fn reachable_condition_and_same_value_store_are_temporal_violations() -> Result<(), String> {
    // test rsi, rsi; jz ret; mov byte [rdi], 0x55; ret
    let code = snapshot(&[0x48, 0x85, 0xf6, 0x74, 0x03, 0xc6, 0x07, 0x55, 0xc3])?;
    let subject = bind(&code, BASE)?;
    let mut inputs = domain(fixed(BASE + 7));
    inputs.registers.insert(SYSV.args[1], fixed(0));
    assert_eq!(
        subject
            .check(inputs.clone(), ExactLimits::default())
            .outcome(),
        Outcome::Preserved
    );
    inputs
        .registers
        .insert(SYSV.args[1], WordInit::Full(Width::B64));
    let evidence = subject.check(inputs, ExactLimits::default());
    let Report::Checked {
        frame: FramePreservation::Proved,
        temporal: TemporalExclusion::Violated(w),
    } = evidence.report()
    else {
        panic!("{:?}", evidence.report())
    };
    assert_ne!(w.inputs.registers[&SYSV.args[1]].low_u64(), 0);
    assert_eq!(w.first.effect.at.pc.map(|p| p.pc), Some(BASE + 5));
    assert_eq!(
        w.first.overlap,
        std::slice::from_ref(&(BASE + 7..=BASE + 7))
    );
    subject.replay(&evidence)
}

#[test]
fn refused_alias_and_incomplete_execution_are_not_proofs() -> Result<(), String> {
    let code = snapshot(STORE)?;
    let subject = bind(&code, BASE)?;
    let mut incompatible = domain(fixed(BASE));
    incompatible.regions.push(Region::absolute(
        BASE,
        vec![Byte::fixed(STORE[0])],
        RegionKind::ReadOnly,
    )?);
    assert!(matches!(
        subject
            .check(incompatible, ExactLimits::default())
            .outcome(),
        Outcome::Refused(_)
    ));
    let limits = ExactLimits {
        max_bytes: STORE.len(),
        ..Default::default()
    };
    assert!(matches!(
        subject.check(domain(fixed(BASE)), limits).outcome(),
        Outcome::Unknown(_)
    ));
    assert!(matches!(
        subject
            .check(domain(fixed(0x5000)), ExactLimits::default())
            .outcome(),
        Outcome::Unknown(_)
    ));
    Ok(())
}

#[test]
fn d2a_leaf_still_requires_register_only_code() -> Result<(), String> {
    let code = snapshot(STORE)?;
    assert!(BoundLeaf::from_snapshot(&code, SnapshotOrigin::detached_bytes(&code)).is_err());
    let identity = snapshot(&[0x48, 0x89, 0xf8, 0xc3])?; // mov rax, rdi; ret
    let leaf = BoundLeaf::from_snapshot(&identity, SnapshotOrigin::detached_bytes(&identity))?;
    let spec = ir_core::text::parse("fn @id(%x:bv64) -> bv64 { entry: ret %x }")?;
    let evidence = leaf.check(&spec, EmitterCheck::Exact)?;
    assert!(matches!(
        evidence.outcome(),
        EmitterOutcome::Conditional { .. }
    ));
    assert_eq!(evidence.premise().digest(), identity.key());
    Ok(())
}
