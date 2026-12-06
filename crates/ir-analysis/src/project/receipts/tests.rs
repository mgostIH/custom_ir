use arch_gba::{AAPCS, THUMB};
use ir_core::{ast::{Bits, Width}, text::parse};
use ir_passes::ReadOnlyImage;

use crate::l3;

use super::*;

const ENTRY: Address = Address { context: THUMB, pc: 0x0800_0100 };
const TABLE: u64 = 0x0800_0104;
const IMAGE: &[u8] = &[0, 0x48, 0x70, 0x47, 0x78, 0x56, 0x34, 0x12, 0xaa, 0xbb, 0xcc, 0xdd];
const WORD: ByteRange = ByteRange { start: TABLE, end: TABLE + 4 };
const FIXED_LOAD: &str = "fn @lookup(%x: bv32) -> bv32 {
    entry:
        %ptr: bv32 = const 0x08000104:bv32
        %value: bv32 = read_mem[bv32, le, align=1] %ptr
        %r: bv32 = xor %x, %value
        ret %r
}";

fn receipt(spec: &str, verification: Verification, footprint: SummaryFootprint, readonly: &ReadOnlyImage<'_>) -> Result<BoundSummary, String> {
    let binding = RegisterBinding { register: 0, width: 32 };
    let c = SummaryContract {
        domain: "immutable summary fixture".into(), test_domain: "synthetic regression record".into(),
        parameters: vec![binding], results: vec![binding],
        preserved: AAPCS.callee_saved.iter().copied().chain([AAPCS.stack_pointer, RegId(1)]).collect::<BTreeSet<_>>()
            .into_iter().map(|r| r.0).collect(),
        clobbers: vec![], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::Gba,
    };
    VerifiedSummary::seal_with_readonly(ENTRY.into(), IMAGE, &IMAGE[..4], "specs/lookup.ir".into(), spec, c,
        verification, footprint, &AAPCS, readonly)
}

fn footprint() -> SummaryFootprint {
    SummaryFootprint { register_reads: vec![0], register_writes: vec![0], memory_reads: vec![WORD], ..SummaryFootprint::default() }
}

#[test]
fn exact_immutable_read_seals_offset_and_substitutes_only_for_that_mapping() -> Result<(), String> {
    let actual = [(TABLE, &IMAGE[4..8])];
    let image = ReadOnlyImage::new(&actual)?;
    let bound = receipt(FIXED_LOAD, Verification::ExactSmtUnsat, footprint(), &image)?;
    l3::substitutable(&bound, &AAPCS)?;
    assert_eq!(bound.record.immutable_read_offsets, [4]);
    assert!(matches!(bound.spec.blocks[0].insts[1].op, Op::ReadMem(_)));
    assert_eq!(bound.scalar_spec()?.blocks[0].insts[1].op, Op::Const(Bits::from_u64(Width::B32, 0x1234_5678)));
    let bound = BoundSummaries(BTreeMap::from([(ENTRY, bound)]));
    let caller = parse("fn @caller() -> bv32 { entry:
        call 1:bv32, 0x08000100:bv32, next
        next:
        %result: bv32 = read_reg[0, bv32]
        ret %result
    }")?;
    bound.check_proof_image(IMAGE, &image)?;
    let mut projected = caller.clone();
    let application = l3::substitute(&mut projected, &Default::default(), &AAPCS, &bound)?;
    assert_eq!(application.applied.len(), 1, "{:?}", application.retained);
    assert!(!projected.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::ReadMem(_))));

    let copied = IMAGE[4..8].to_vec();
    for wrong_map in [&[][..], &[(TABLE, &IMAGE[4..7])], &[(TABLE, &IMAGE[8..])], &[(TABLE, copied.as_slice())]] {
        let wrong = ReadOnlyImage::new(wrong_map)?;
        assert!(bound.check_proof_image(IMAGE, &wrong).is_err());
        let known = bound.get(&ENTRY).ok_or("missing bound receipt")?;
        let different = BoundSummary::with_image(known.record.clone(), known.spec.clone(), IMAGE, &wrong);
        assert!(l3::substitutable(&different, &AAPCS).is_err_and(|e| e.contains("immutable image coverage")));
        let different = BoundSummaries(BTreeMap::from([(ENTRY, different)]));
        let mut unchanged = caller.clone();
        let report = l3::substitute(&mut unchanged, &Default::default(), &AAPCS, &different)?;
        assert!(report.applied.is_empty());
        assert_eq!(unchanged, caller);
    }
    let mut changed = IMAGE.to_vec();
    changed[7] ^= 1;
    let changed_map = [(TABLE, &changed[4..8])];
    let changed_image = ReadOnlyImage::new(&changed_map)?;
    assert!(bound.check_proof_image(&changed, &changed_image).is_err_and(|e| e.contains("image SHA-1")));
    Ok(())
}

#[test]
fn immutable_exact_substitution_refuses_unsafe_spec_reads_and_effects() -> Result<(), String> {
    let ranges = [(TABLE, &IMAGE[4..])];
    let readonly = ReadOnlyImage::new(&ranges)?;
    let bounded = |spec: &str, f: SummaryFootprint| receipt(spec, Verification::ExactSmtUnsat, f, &readonly);
    for (spec, reason) in [
        (FIXED_LOAD.replace("align=1] %ptr", "align=1] %x"), "fixed scalar addresses"),
        (FIXED_LOAD.replace("0x08000104", "0x08000108"), "outside the sealed immutable read envelope"),
        (FIXED_LOAD.replace("0x08000104", "0x08000105"), "unaligned"),
        (FIXED_LOAD.replace("bv32, le", "bv32, be"), "not a supported immutable bus access"),
    ] {
        let mut f = footprint();
        if reason == "unaligned" { f.memory_reads[0].end += 1; }
        let error = l3::substitutable(&bounded(&spec, f)?, &AAPCS).expect_err(reason);
        assert!(error.contains(reason), "{error}");
    }
    for f in [
        SummaryFootprint { unknown_memory_read: true, ..footprint() },
        SummaryFootprint { unknown_memory_write: true, ..footprint() },
        SummaryFootprint { may_trap: true, ..footprint() },
        SummaryFootprint { memory_writes: vec![WORD], ..footprint() },
        SummaryFootprint { relative_reads: vec![RelativeRange { register: 0, start: 0, end: 4 }], ..footprint() },
    ] {
        assert!(l3::substitutable(&bounded(FIXED_LOAD, f)?, &AAPCS).is_err_and(|e| e.contains("observable effects")));
    }
    let empirical = receipt(FIXED_LOAD, Verification::CraneliftDifferential { cases: 10_000, seed: 1 }, footprint(), &readonly)?;
    assert!(l3::substitutable(&empirical, &AAPCS).is_err_and(|e| e.contains("immutable image coverage")));
    Ok(())
}

#[test]
fn bounded_indexed_reads_fold_only_with_full_immutable_coverage() -> Result<(), String> {
    let indexed = "fn @lookup(%x: bv32) -> bv32 {
        entry:
            %valid: bv1 = ule %x, 1:bv32
            %index: bv32 = select %valid, %x, 0:bv32
            %offset: bv32 = mul %index, 4:bv32
            %addr: bv32 = add 0x08000104:bv32, %offset
            %value: bv32 = read_mem[bv32, le, align=1] %addr
            ret %value
    }";
    let ranges = [(TABLE, &IMAGE[4..])];
    let image = ReadOnlyImage::new(&ranges)?;
    let mut effects = footprint();
    effects.memory_reads[0].end += 4;
    let seal = |spec: &str, effects: SummaryFootprint| receipt(spec, Verification::ExactSmtUnsat, effects, &image);
    let bound = seal(indexed, effects.clone())?;
    l3::substitutable(&bound, &AAPCS)?;
    let executable = ir_eval::Executable::new(bound.scalar_spec()?)?;
    struct Pure;
    impl ir_eval::MachineEnv for Pure {
        fn event(&mut self, e: ir_eval::Event<'_>) -> Result<Option<Bits>, String> { Err(format!("unexpected event {e:?}")) }
    }
    for (input, expected) in [(0, 0x1234_5678), (1, 0xddcc_bbaa), (2, 0x1234_5678), (u32::MAX.into(), 0x1234_5678)] {
        let exit = executable.start(&[Bits::from_u64(Width::B32, input)])?.run(&mut Pure, 64)?;
        assert_eq!(exit, ir_eval::Exit::Return(vec![Bits::from_u64(Width::B32, expected)]));
    }
    for (spec, effects, reason) in [
        (indexed.to_owned(), footprint(), "outside the sealed immutable read envelope"),
        (indexed.replace("mul %index, 4:bv32", "mul %index, 0xffffffff:bv32"), effects.clone(), "nonwrapping"),
        (indexed.replace("%x, 0:bv32", "%x, 2:bv32"), effects.clone(), "bounded"),
        (indexed.replace("ule %x", "slt %x"), effects, "bounded"),
    ] {
        let err = l3::substitutable(&seal(&spec, effects)?, &AAPCS).expect_err(reason);
        assert!(err.contains(reason), "{err}");
    }
    Ok(())
}
