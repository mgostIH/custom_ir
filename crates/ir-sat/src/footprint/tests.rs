use super::*;
use arch_common::MachineTarget;
use ir_core::ast::{BlockId, Width};
use sat_smt::{SolveResult, Solver};

const WORD: Access = Access {
    width: Width::B32,
    endian: Endian::Big,
    align: 1,
};

fn effect(step: u64, physical: ByteRange, mask: Commit<bool>) -> Result<OriginalEffect, String> {
    OriginalEffect::new(
        EffectSite {
            step,
            site: Site::Inst(BlockId(0), 0),
            pc: None,
        },
        physical.start(),
        physical,
        Footprint::new(WORD, mask)?,
        Bits::from_u64(Width::B32, 0x1122_3344),
    )
}

#[test]
fn checked_endpoints_and_canonical_halves() -> Result<(), String> {
    assert!(ByteRange::checked(0, 0).is_err());
    assert!(ByteRange::checked(u64::MAX, 2).is_err());
    assert!(ByteRange::checked(u64::MAX, 1)?.contains(u64::MAX));
    assert!(ByteRange::on_target(MachineTarget::GBA, 0xffff_fffe, 4).is_err());
    assert!(ByteRange::on_target(MachineTarget::X86_SYSV, 0x7fff_ffff_ffff, 2).is_err());
    assert!(ByteRange::on_target(MachineTarget::X86_SYSV, 0, u64::MAX).is_err());
    assert!(ByteRange::on_target(MachineTarget::MIPS_O32, 0x8000_0000, 1).is_err());
    assert!(
        ByteRange::on_target(MachineTarget::MIPS_O32, 0xffff_ffff_8000_0000, 4)?
            .contains(0xffff_ffff_8000_0003)
    );
    assert!(ByteRange::wrapping(1 << 32, 1, Width::B32).is_err());
    assert!(ByteRange::wrapping(1, (1 << 32) + 1, Width::B32).is_err());
    Ok(())
}

#[test]
fn modular_overlap_includes_zero_but_not_the_exclusive_end() -> Result<(), String> {
    for (width, last) in [(Width::B32, u64::from(u32::MAX)), (Width::B64, u64::MAX)] {
        let wrapping = ByteRange::wrapping(last - 1, 4, width)?;
        let low = ByteRange::checked(0, 2)?;
        assert_eq!(wrapping.alias(low), Alias::Partial);
        assert!(low.overlaps(wrapping));
        assert!(!wrapping.overlaps(ByteRange::checked(2, 1)?));
        assert_eq!(wrapping.address(4), None);
        let skipped = effect(2, wrapping, Commit::Uniform(false))?;
        let store = effect(6, wrapping, Commit::Uniform(true))?;
        let bad = FirstBadStep::find([skipped, store], &[low]).ok_or("missed wrapped store")?;
        assert_eq!(bad.effect.at.step, 6);
        assert_eq!(bad.overlap, std::slice::from_ref(&(0..=1)));
        assert_eq!(bad.effect.overlap(&[wrapping]), [last - 1..=last, 0..=1]);
        let mut s = Solver::new();
        let start = s.bv_u64(last - 1, u32::from(width.bits()));
        let commit = s.tt();
        let lanes = Footprint::new(WORD, Commit::Uniform(commit))?;
        let hit = symbolic::modular_overlap(&mut s, start, &lanes, &[low])?;
        assert_eq!(s.bool_value(hit), Some(true));
    }
    Ok(())
}

#[test]
fn permissions_distinguish_fetch_from_immutability() -> Result<(), String> {
    let bytes = ByteRange::checked(32, 8)?;
    let rx = Mapping::new(bytes, Permissions::RX)?;
    let rw = Mapping::new(ByteRange::checked(36, 8)?, Permissions::RW)?;
    assert!(rx.permits(Operation::Fetch, bytes));
    assert!(!rx.permits(Operation::Write, bytes));
    assert!(!rw.permits(Operation::Fetch, rw.bytes()));
    assert!(!rw.permits(Operation::Read, bytes));
    assert_eq!(rx.alias(rw)?, Alias::Partial);
    let rom = Mapping::new(
        bytes,
        Permissions {
            immutable: true,
            ..Permissions::RX
        },
    )?;
    assert!(rom.alias(rw).is_err());
    assert!(
        Mapping::new(
            bytes,
            Permissions {
                immutable: true,
                ..Permissions::RWX
            }
        )
        .is_err()
    );
    assert_eq!(rx.alias(rom)?, Alias::Exact);
    Ok(())
}

#[test]
fn masks_and_overlapping_writes_instantiate_the_byte_frame() -> Result<(), String> {
    let bytes = ByteRange::checked(4, 4)?;
    let partial = effect(
        0,
        bytes,
        Commit::Masked(Box::new([true, false, true, true])),
    )?;
    assert_eq!(partial.kind(), EffectKind::MaskedStore);
    assert_eq!(
        partial
            .bytes()
            .map(|(a, l)| (a, l.shift))
            .collect::<Vec<_>>(),
        [(4, 24), (5, 16), (6, 8), (7, 0)]
    );
    assert_eq!(partial.overlap(&[bytes]), [4..=4, 6..=7]);
    assert!(!frame_at(5, 1, 2, std::slice::from_ref(&partial)));
    assert!(frame_at(5, 1, 1, std::slice::from_ref(&partial)));
    let another = effect(1, ByteRange::checked(5, 4)?, Commit::Uniform(true))?;
    assert!(frame_at(5, 1, 2, &[partial, another]));
    assert!(Footprint::new(WORD, Commit::Masked(Box::new([true]))).is_err());
    assert!(effect(0, ByteRange::checked(4, 1)?, Commit::Uniform(true)).is_err());
    Ok(())
}

#[test]
fn symbolic_mask_uses_the_overlapping_lanes_guard_only() -> Result<(), String> {
    let mut s = Solver::new();
    let control = s.declare_bv("control", 1);
    let one = s.bv_u64(1, 1);
    let guard = s.eq(control, one);
    let off = s.not(guard);
    let start = s.bv_u64(0xffff_fffe, 32);
    let lanes = Footprint::new(WORD, Commit::Masked(Box::new([off, off, guard, off])))?;
    let hit = symbolic::modular_overlap(&mut s, start, &lanes, &[ByteRange::checked(0, 1)?])?;
    assert!(matches!(
        s.check_sat_assuming(&[off, hit]),
        SolveResult::Unsat(_)
    ));
    assert!(matches!(
        s.check_sat_assuming(&[guard, hit]),
        SolveResult::Sat(_)
    ));
    Ok(())
}
