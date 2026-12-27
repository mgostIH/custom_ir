use ir_core::{
    ast::{Bits, BlockId, RegId, Width},
    provenance::Site,
    text::parse,
};
use ir_sat::{
    footprint::{ByteRange, Commit, EffectKind},
    spec::{
        Bus, Byte, Contract, ExactLimits, Region, RegionKind, WordInit,
        preservation::{
            FramePreservation, Outcome, Report, TemporalExclusion, Violation, check, replay,
        },
    },
};

fn ram(base: u64, count: usize) -> Result<Region, String> {
    Region::absolute(base, vec![Byte::ANY; count], RegionKind::Ram)
}

fn violation(report: &Report) -> &Violation {
    let Outcome::Violated(witness) = report.outcome() else {
        panic!("expected violation: {report:?}")
    };
    witness
}

#[test]
fn symbolic_buffer_or_one_byte_interior_hit() -> Result<(), String> {
    let binary = parse(
        "fn @store() -> () {
        entry:
            %p:bv64 = read_reg[0,bv64]
            write_mem[bv8,le,align=1] %p, 17:bv8
            ret
    }",
    )?;
    let d = [ByteRange::checked(0x1000, 8)?];
    let ptr = |p| Bits::from_u64(Width::B64, p);
    let mut c = Contract {
        registers: [(RegId(0), WordInit::range(ptr(0x2000), ptr(0x200f))?)].into(),
        regions: vec![ram(0x1000, 8)?, ram(0x2000, 16)?],
        ..Default::default()
    };
    let report = check(&binary, &c, &d, ExactLimits::default());
    assert!(
        matches!(
            report,
            Report::Checked {
                frame: FramePreservation::Proved,
                temporal: TemporalExclusion::Proved
            }
        ),
        "{report:?}"
    );
    assert_eq!(report.outcome(), Outcome::Preserved);
    c.registers.insert(RegId(0), WordInit::Fixed(ptr(0x1004)));
    let report = check(&binary, &c, &d, ExactLimits::default());
    assert!(
        matches!(
            report,
            Report::Checked {
                frame: FramePreservation::Changed { address: 0x1004 },
                ..
            }
        ),
        "{report:?}"
    );
    let bad = &violation(&report).first;
    assert_eq!(bad.overlap, std::slice::from_ref(&(0x1004..=0x1004)));
    assert_eq!(bad.effect.at.site, Site::Inst(BlockId(0), 1));
    assert_eq!(bad.effect.at.step, 1);
    assert_eq!(bad.effect.address, 0x1004);
    assert_eq!(bad.effect.footprint().access().width, Width::B8);
    assert_eq!(bad.effect.footprint().commit(), &Commit::Uniform(true));
    assert_eq!(bad.effect.kind(), EffectKind::Store);
    Ok(())
}

#[test]
fn wrapping_protected_set_and_top_physical_byte_are_observed_exactly() -> Result<(), String> {
    for (width, last) in [(Width::B32, u64::from(u32::MAX)), (Width::B64, u64::MAX)] {
        let d = [ByteRange::wrapping(last - 1, 4, width)?];
        let c = Contract {
            regions: vec![ram(last - 1, 2)?, ram(0, 3)?],
            ..Default::default()
        };
        for (start, width, overlap) in [(1, 16, 1..=1), (last, 8, last..=last)] {
            let binary = parse(&format!(
                "fn @store() -> () {{ entry:
                write_mem[bv{width},be,align=1] {start:#x}:bv64, 42:bv{width}
                ret
            }}"
            ))?;
            let report = check(&binary, &c, &d, ExactLimits::default());
            assert_eq!(violation(&report).first.overlap, [overlap]);
        }
    }
    Ok(())
}

#[test]
fn restoring_symbolic_ram_does_not_restore_temporal_exclusion() -> Result<(), String> {
    let binary = parse(
        "fn @restore() -> () {
        entry:
            %orig:bv8 = read_mem[bv8,le,align=1] 16:bv64
            %inv:bv8 = not %orig
            write_mem[bv8,le,align=1] 16:bv64, %inv
            write_mem[bv8,le,align=1] 16:bv64, %orig
            ret
    }",
    )?;
    let d = [ByteRange::checked(16, 1)?];
    let c = Contract {
        regions: vec![ram(16, 1)?],
        ..Default::default()
    };
    let report = check(&binary, &c, &d, ExactLimits::default());
    assert!(
        matches!(
            report,
            Report::Checked {
                frame: FramePreservation::Proved,
                ..
            }
        ),
        "{report:?}"
    );
    let w = violation(&report);
    assert_eq!(w.first.effect.at.step, 2);
    assert_eq!(
        w.first.effect.value().low_u64(),
        u64::from(!w.inputs.memory[0][0])
    );
    replay(&binary, &c, &d, w, 1)?;
    let mut later = w.clone();
    later.first.effect.at.step = 3;
    later.first.effect.at.site = Site::Inst(BlockId(0), 3);
    assert!(replay(&binary, &c, &d, &later, 1).is_err());
    Ok(())
}

#[test]
fn conditional_store_uses_satisfiability_not_syntactic_reachability() -> Result<(), String> {
    let binary = parse(
        "fn @guard() -> () {
        entry:
            %x:bv8 = read_reg[0,bv8]
            %cond:bv1 = eq %x,7:bv8
            br_if %cond,write,done
        write:
            write_mem[bv8,le,align=1] 0:bv64, 42:bv8
            jump done
        done: ret
    }",
    )?;
    let d = [ByteRange::checked(0, 1)?];
    let mut c = Contract {
        regions: vec![ram(0, 1)?],
        ..Default::default()
    };
    let byte = |v| Bits::from_u64(Width::B8, v);
    c.registers
        .insert(RegId(0), WordInit::range(byte(0), byte(6))?);
    assert_eq!(
        check(&binary, &c, &d, ExactLimits::default()).outcome(),
        Outcome::Preserved
    );
    c.registers.insert(RegId(0), WordInit::Full(Width::B8));
    let report = check(&binary, &c, &d, ExactLimits::default());
    let witness = violation(&report);
    assert_eq!(witness.inputs.registers[&RegId(0)], byte(7));
    assert_eq!(witness.first.effect.at.step, 3);
    assert_eq!(witness.first.effect.at.site, Site::Inst(BlockId(1), 0));
    Ok(())
}

#[test]
fn original_prefix_survives_open_suffix_with_choice_tape() -> Result<(), String> {
    let binary = parse(
        "fn @open() -> () {
        entry:
            %flag:bv16 = read_input[0,bv16]
            %take:bv1 = eq %flag,13:bv16
            br_if %take,write,done
        write:
            write_mem[bv8,le,align=1] 0:bv64, 83:bv8
            call 0:bv32, 0x100:bv64, done
        done: ret
    }",
    )?;
    let c = Contract {
        symbolic_undefined_flags: true,
        regions: vec![ram(0, 2)?],
        ..Default::default()
    };
    let d = [ByteRange::checked(0, 1)?];
    let report = check(&binary, &c, &d, ExactLimits::default());
    let w = violation(&report);
    assert_eq!(w.undef_flags[0].value, 13);
    replay(&binary, &c, &d, w, 2)?;
    let mut invalid = w.clone();
    invalid.undef_flags.clear();
    assert!(replay(&binary, &c, &d, &invalid, 2).is_err());
    let open = check(
        &binary,
        &c,
        &[ByteRange::checked(1, 1)?],
        ExactLimits::default(),
    );
    assert_eq!(open.outcome(), Outcome::Unknown("unknown callee"));
    Ok(())
}

#[test]
fn physical_not_cpu_overlap_and_whole_access_faults() -> Result<(), String> {
    let binary = parse(
        "fn @gba() -> () { entry:
        write_mem[bv32,le,align=1] 0x02000003:bv32, 9:bv32
        ret
    }",
    )?;
    let d = [ByteRange::checked(0x0200_0000, 1)?];
    let mut c = Contract {
        binary_bus: Bus::Gba,
        regions: vec![ram(0x0200_0000, 4)?],
        ..Default::default()
    };
    let report = check(&binary, &c, &d, ExactLimits::default());
    let first = &violation(&report).first;
    assert_eq!(first.effect.address, 0x0200_0003);
    assert_eq!(
        first.overlap,
        std::slice::from_ref(&(0x0200_0000..=0x0200_0000))
    );
    c.regions[0] = ram(0x0200_0000, 3)?;
    assert!(matches!(
        check(&binary, &c, &d, ExactLimits::default()).outcome(),
        Outcome::Unknown(_)
    ));
    Ok(())
}

#[test]
fn incomplete_or_incompatible_domains_never_prove_absence() -> Result<(), String> {
    let binary = parse("fn @plain() -> () { entry: ret }")?;
    let d = [ByteRange::checked(0, 1)?];
    let mut c = Contract {
        regions: vec![ram(0, 1)?],
        ..Default::default()
    };
    for limits in [
        ExactLimits {
            max_blocks: 0,
            ..Default::default()
        },
        ExactLimits {
            max_states: 0,
            ..Default::default()
        },
        ExactLimits {
            max_terms: 1,
            ..Default::default()
        },
        ExactLimits {
            max_bytes: 0,
            ..Default::default()
        },
    ] {
        assert!(matches!(
            check(&binary, &c, &d, limits).outcome(),
            Outcome::Unknown(_)
        ));
    }
    assert!(matches!(
        check(
            &binary,
            &c,
            &[ByteRange::checked(0, 2)?],
            ExactLimits::default()
        ),
        Report::Refused(_)
    ));
    c.regions.push(Region::absolute(
        0,
        vec![Byte::fixed(42)],
        RegionKind::ReadOnly,
    )?);
    assert!(matches!(
        check(&binary, &c, &d, ExactLimits::default()),
        Report::Refused(_)
    ));
    Ok(())
}
