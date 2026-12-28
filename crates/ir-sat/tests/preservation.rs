use ir_core::{
    ast::{Bits, BlockId, RegId, Width},
    provenance::{Address, Site},
    text::parse,
};
use ir_sat::{
    footprint::{ByteRange, Commit, EffectKind},
    receipt::{MachineKind, Program, bind_machine},
    spec::{
        Base, Bus, Byte, Contract, ExactLimits, Region, RegionKind, WordInit,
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
fn replay_cannot_enable_undefined_flags_outside_the_checked_policy() -> Result<(), String> {
    let binary = parse(
        "fn @flags() -> () { entry:
            %v:bv16 = read_input[0,bv16]
            write_mem[bv16,le,align=1] 0x02000000:bv32, %v
            ret
        }",
    )?;
    let d = [ByteRange::checked(0x0200_0000, 2)?];
    let mut c = Contract {
        symbolic_undefined_flags: true,
        regions: vec![ram(0x0200_0000, 2)?],
        ..Default::default()
    };
    let report = check(&binary, &c, &d, ExactLimits::default());
    let witness = violation(&report);
    assert_eq!(witness.undef_flags.len(), 1);
    replay(&binary, &c, &d, witness, 1)?;
    for (enabled, bus) in [(false, Bus::Flat), (true, Bus::Gba)] {
        c.symbolic_undefined_flags = enabled;
        c.binary_bus = bus;
        assert!(matches!(
            check(&binary, &c, &d, ExactLimits::default()).outcome(),
            Outcome::Unknown(_)
        ));
        assert!(replay(&binary, &c, &d, witness, 1).is_err());
    }
    Ok(())
}

#[test]
fn exhausted_suffix_keeps_only_replayed_prefix_counterexamples() -> Result<(), String> {
    let binary = parse(
        "fn @budget() -> () { entry:
            %p:bv64 = read_reg[0,bv64]
            write_mem[bv8,le,align=1] %p, 17:bv8
            %wide:bv4096 = mul 2:bv4096, 3:bv4096
            ret
        }",
    )?;
    let ptr = |p| Bits::from_u64(Width::B64, p);
    let c = Contract {
        registers: [(RegId(0), WordInit::range(ptr(0), ptr(1))?)].into(),
        regions: vec![ram(0, 3)?],
        ..Default::default()
    };
    let d = [ByteRange::checked(1, 1)?];
    let report = check(&binary, &c, &d, ExactLimits::default());
    assert!(matches!(
        &report,
        Report::Checked { frame: FramePreservation::Unknown(why), .. }
            if why.contains("work budget")
    ));
    let witness = violation(&report);
    assert_eq!(witness.inputs.registers[&RegId(0)], ptr(1));
    assert_eq!(witness.first.effect.at.step, 1);
    assert_eq!(witness.first.effect.address, 1);
    replay(&binary, &c, &d, witness, 1)?;

    // The overlap term exists, but this byte is unreachable under the input
    // bounds. An incomplete walk cannot prove exclusion even on an UNSAT hit.
    let other = [ByteRange::checked(2, 1)?];
    assert!(matches!(
        check(&binary, &c, &other, ExactLimits::default()).outcome(),
        Outcome::Unknown(why) if why.contains("work budget")
    ));
    Ok(())
}

#[test]
fn gba_wait_state_aliases_cannot_supply_independent_rom_bytes() -> Result<(), String> {
    let d = [ByteRange::checked(0x0200_0000, 1)?];
    let rom = |start, byte| Region::absolute(start, vec![Byte::fixed(byte)], RegionKind::ReadOnly);
    for mirror in [0x0a00_0000, 0x0c00_0000] {
        let binary = parse(&format!(
            "fn @aliases() -> () {{ entry:
                %a:bv8 = read_mem[bv8,le,align=1] 0x08000000:bv32
                %b:bv8 = read_mem[bv8,le,align=1] {mirror:#x}:bv32
                %same:bv1 = eq %a, %b
                br_if %same,done,write
            write:
                write_mem[bv8,le,align=1] 0x02000000:bv32, 99:bv8
                jump done
            done: ret
            }}"
        ))?;
        let mut c = Contract {
            regions: vec![ram(0x0200_0000, 1)?, rom(0x0800_0000, 1)?, rom(mirror, 2)?],
            ..Default::default()
        };
        // A genuine flat-memory witness is not a possible GBA execution.
        let flat = check(&binary, &c, &d, ExactLimits::default());
        let witness = violation(&flat);
        replay(&binary, &c, &d, witness, 3)?;
        c.binary_bus = Bus::Gba;
        assert!(matches!(
            check(&binary, &c, &d, ExactLimits::default()).outcome(),
            Outcome::Refused(why) if why.contains("wait-state alias")
        ));
        assert!(replay(&binary, &c, &d, witness, 3).is_err());

        c.registers.insert(
            RegId(0),
            WordInit::Fixed(Bits::from_u64(Width::B32, mirror - 1)),
        );
        c.regions[2].span.base = Base::EntryReg(RegId(0));
        c.regions[2].span.displacement = 1;
        assert!(matches!(
            check(&binary, &c, &d, ExactLimits::default()).outcome(),
            Outcome::Refused(why) if why.contains("wait-state alias")
        ));
    }
    Ok(())
}

#[test]
fn gba_primary_rom_endpoint_is_valid_but_straddles_and_ram_mirrors_are_not() -> Result<(), String> {
    let binary = parse("fn @plain() -> () { entry: ret }")?;
    let d = [ByteRange::checked(0x0200_0000, 1)?];
    let mut c = Contract {
        binary_bus: Bus::Gba,
        regions: vec![
            ram(0x0200_0000, 1)?,
            Region::absolute(0x09ff_ffff, vec![Byte::ANY], RegionKind::ReadOnly)?,
        ],
        ..Default::default()
    };
    assert_eq!(
        check(&binary, &c, &d, ExactLimits::default()).outcome(),
        Outcome::Preserved
    );
    for region in [
        Region::absolute(0x09ff_ffff, vec![Byte::ANY; 2], RegionKind::ReadOnly)?,
        ram(0x0204_0000, 1)?,
        ram(0x0300_8000, 1)?,
    ] {
        c.regions[1] = region;
        assert!(matches!(
            check(&binary, &c, &d, ExactLimits::default()),
            Report::Refused(_)
        ));
    }
    Ok(())
}

#[test]
fn gba_rotating_load_requires_a_lossless_lift_for_check_and_replay() -> Result<(), String> {
    use arch_common::{Lifter, abi::AAPCS, registers::gba};

    fn lift(lifter: &impl Lifter) -> Result<Program, String> {
        // ldr r2, [r0]; cmp r2, #1; strbeq r2, [r1]; bx lr
        let code = [0xe590_2000u32, 0xe352_0001, 0x05c1_2000, 0xe12f_ff1e].map(u32::to_le_bytes);
        let windows = [0, 4, 8, 12].map(|off| Address {
            context: gba::ARM,
            pc: 0x0800_0100 + off,
        });
        Program::linked(
            MachineKind::GbaAapcs,
            &AAPCS,
            lifter,
            windows[0].pc,
            code.as_flattened(),
            windows[0],
            &windows,
        )
    }

    // The aligned bus word is 0x100. A load at +1 rotates it to 1, so the
    // original machine takes the conditional store. Neither analysis view
    // may use a missing rotation or an alignment fault to hide this write.
    let fixed = |v| WordInit::Fixed(Bits::from_u64(Width::B32, v));
    let mut c = Contract {
        binary_bus: Bus::Gba,
        registers: [
            (RegId(0), fixed(0x0200_0001)),
            (RegId(1), fixed(0x0200_0004)),
            (gba::SP, fixed(0x0300_7000)),
            (gba::LR, fixed(0x0800_0200)),
        ]
        .into(),
        regions: vec![Region::absolute(
            0x0200_0000,
            [0, 1, 0, 0, 0].map(Byte::fixed).into(),
            RegionKind::Ram,
        )?],
        ..Default::default()
    };
    let limits = ExactLimits::default();
    let d = [ByteRange::checked(0x0200_0004, 1)?];
    let lossless = lift(&arch_gba::Gba)?;
    bind_machine(&lossless, &mut c, limits.max_bytes)?;
    let binary = lossless.original().function();
    let report = check(binary, &c, &d, limits);
    let witness = violation(&report);
    assert_eq!(witness.first.effect.at.pc.map(|p| p.pc), Some(0x0800_0108));
    assert_eq!(witness.first.effect.value().low_u64(), 1);
    replay(binary, &c, &d, witness, limits.max_blocks)?;
    assert_eq!(
        check(binary, &c, &[ByteRange::checked(0x0200_0000, 4)?], limits).outcome(),
        Outcome::Preserved
    );

    for program in [
        lift(&arch_gba::assume_aligned_loads())?,
        lift(&arch_gba::checked_assume_aligned_loads())?,
    ] {
        bind_machine(&program, &mut c, limits.max_bytes)?;
        let binary = program.original().function();
        assert!(matches!(check(binary, &c, &d, limits), Report::Refused(_)));
        assert!(matches!(
            replay(binary, &c, &d, witness, limits.max_blocks),
            Err(why) if why.contains("lossless lift")
        ));
    }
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
