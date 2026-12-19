use arch_gba::{AAPCS, THUMB};
use ir_core::{ast::{Bits, Width}, text::parse};
use ir_passes::ReadOnlyImage;

use crate::l3;

use super::*;

const ENTRY: Address = Address { context: THUMB, pc: 0x0800_0100 };
const TABLE: u64 = 0x0800_0104;
static IMAGE: &[u8] = &[0, 0x48, 0x70, 0x47, 0x78, 0x56, 0x34, 0x12, 0xaa, 0xbb, 0xcc, 0xdd];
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

const SCALAR: &str = "fn @scalar(%x: bv32) -> bv32 {
entry:
    %r: bv32 = and %x, 7:bv32
    ret %r
}";

fn project_with_receipt(verification: Verification, modify: impl FnOnce(&mut VerifiedSummary)) -> Result<super::super::Project, String> {
    let readonly = ReadOnlyImage::new(&[])?;
    let footprint = SummaryFootprint { register_reads: vec![0], register_writes: vec![0], ..Default::default() };
    let mut record = receipt(SCALAR, verification, footprint, &readonly)?.record;
    modify(&mut record);
    record.receipt_sha1 = record.computed_seal()?;
    let manifest = Manifest {
        load_base: None,
        version: 1, sha1: record.image_sha1.clone(), isa: "gba".into(), abi: "aapcs".into(),
        contracts: vec![], rule_packs: vec![], code: vec![], memory: vec![], linked_libraries: vec![],
    };
    let specs = BTreeMap::from([(record.spec.clone(), SCALAR.to_owned())]);
    Ok(super::super::Project { manifest, entries: BTreeMap::new(), targets: vec![], annotations: Default::default(),
        summaries: vec![record], specs, contracts: BTreeMap::new(), linked_libraries: vec![], proof_artifacts: BTreeSet::new() })
}

fn registers() -> impl Iterator<Item = (RegId, Width)> {
    (0..=arch_gba::T.0).map(RegId)
        .filter_map(|reg| Some((reg, arch_common::Lifter::register(&arch_gba::Gba, reg)?.width)))
}

#[test]
fn proved_body_admission_refuses_incompatible_or_unchecked_evidence() -> Result<(), String> {
    use crate::frame::FrameContract::{AbiPrivateLocals, StrictFlatMemory};
    let exact = Verification::ExactSmtUnsat;
    let base = project_with_receipt(exact.clone(), |_| ())?;
    let admit = |project: &super::super::Project, abi: &Abi<'_>, frame| {
        project.proved_bodies(IMAGE, "gba", "aapcs", abi, frame, registers(), &[], |_, _| Ok(&IMAGE[..4]))
            .map(|_| ())
    };
    let changed = [0; IMAGE.len()];
    let error = base.proved_bodies(&changed, "gba", "aapcs", &AAPCS, AbiPrivateLocals, registers(), &[], |_, _| Ok(&changed[..4]))
        .err().ok_or("admitted the wrong image")?;
    assert!(error.contains("project SHA-1 mismatch"), "{error}");
    let error = base.proved_bodies(IMAGE, "gba", "different", &AAPCS, AbiPrivateLocals, registers(), &[], |_, _| Ok(&IMAGE[..4]))
        .err().ok_or("admitted the wrong calling convention")?;
    assert!(error.contains("project ISA/ABI mismatch"), "{error}");
    for (abi, reason) in [
        (Abi { args: &[], ..AAPCS }, "incompatible ABI register"),
        (Abi { call_return_stack_adjust: 4, ..AAPCS }, "return moves the stack pointer by 4 bytes"),
    ] {
        let error = admit(&base, &abi, AbiPrivateLocals).expect_err(reason);
        assert!(error.contains(reason), "{error}");
    }

    let wrong_bus = project_with_receipt(exact.clone(), |r| {
        r.contract.bus = SummaryBus::OrdinaryMemory;
        r.contract.stack = SummaryStack::AbiPrivate { below_sp: 4 };
    })?;
    let private = project_with_receipt(exact.clone(), |r| r.contract.stack = SummaryStack::AbiPrivate { below_sp: 4 })?;
    let guarded = project_with_receipt(exact.clone(), |r| {
        r.contract.preconditions.push(ValuePrecondition { register: 0, width: 32, constraint: ValueConstraint::NonZero });
    })?;
    let differential = project_with_receipt(Verification::CraneliftDifferential { cases: 100, seed: 1 }, |_| ())?;
    let mut tampered = base.clone();
    tampered.specs.insert(tampered.summaries[0].spec.clone(), SCALAR.replace("7:bv32", "1:bv32"));
    let proof = project_with_receipt(Verification::ExactSatDrat { cnf_sha1: "aa".repeat(20), drat_sha1: "bb".repeat(20) }, |_| ())?;
    for (project, frame, reason) in [
        (wrong_bus, AbiPrivateLocals, "different or unbound bus"),
        (private, StrictFlatMemory, "requires the AbiPrivateLocals frame contract"),
        (guarded, AbiPrivateLocals, "requires empty preconditions"),
        (differential, AbiPrivateLocals, "requires exact verification"),
        (tampered, AbiPrivateLocals, "summary spec SHA-1 mismatch"),
        (proof, AbiPrivateLocals, "summary proof artifact was not validated on load"),
    ] {
        let error = admit(&project, &AAPCS, frame).expect_err(reason);
        assert!(error.contains(reason), "{error}");
    }
    Ok(())
}

#[test]
fn proved_body_only_preserves_listed_registers_and_returns_in_proved_mode() -> Result<(), String> {
    use crate::frame::FrameContract::AbiPrivateLocals;
    let unpreserved_sp = project_with_receipt(Verification::ExactSmtUnsat, |r| {
        r.contract.preserved.retain(|&reg| reg != AAPCS.stack_pointer.0);
    })?;
    let private = project_with_receipt(Verification::ExactSmtUnsat, |r| {
        r.contract.stack = SummaryStack::AbiPrivate { below_sp: 4 };
    })?;
    let admit = |project: &super::super::Project| project.proved_bodies(
        IMAGE, "gba", "aapcs", &AAPCS, AbiPrivateLocals, registers(), &[], |_, _| Ok(&IMAGE[..4]));
    let first = admit(&unpreserved_sp)?;
    let proved = admit(&private)?;
    assert_eq!(proved.receipts[&ENTRY], private.summaries[0].receipt_sha1);
    assert_eq!(proved.private_stack[&ENTRY], 4);
    for (view, project) in [(first, unpreserved_sp), (proved, private)] {
        let c = &project.summaries[0].contract;
        let unlisted = registers().map(|(reg, _)| reg).filter(|&reg|
            Some(reg) != AAPCS.program_counter && !c.preserved.contains(&reg.0) && reg != RegId(0)).collect::<BTreeSet<_>>();
        let analysis = crate::analyze(&view.bodies, &AAPCS)?;
        // Neither preserved nor a result: it may change, and is never a definite
        // overwrite; the value it may keep is not read.
        let effects = crate::effects::summarize(&view.bodies, &analysis, &AAPCS)?;
        let e = &effects[&ENTRY];
        // The link register is read only as the return target.
        let link = if let arch_common::ReturnAddress::Interwork { reg } = AAPCS.return_address { Some(reg) } else { None };
        for reg in &unlisted {
            assert!(e.register_outputs.contains(reg) && !e.preserves(*reg), "{reg:?} {e:?}");
            assert!(!e.must_write_regs.contains(reg), "{reg:?} is no definite overwrite: {:?}", e.must_write_regs);
            assert!(Some(*reg) == link || !e.register_inputs.contains(reg), "{reg:?} is no input: {:?}", e.register_inputs);
        }
        let returns: Vec<_> = view.bodies[&ENTRY].blocks.iter().enumerate()
            .filter(|(_, block)| matches!(block.term, ir_core::ast::Term::IndirectJump { .. }))
            .map(|(n, _)| ir_core::ast::BlockId(n as u32)).collect();
        assert!(!returns.is_empty());
        for block in returns {
            assert_eq!(analysis.frames[&ENTRY].fixed_returns.get(&block), Some(&true), "{block:?}");
        }
    }
    Ok(())
}

#[test]
fn tampered_proof_artifact_prevents_loading_a_receipt_project() -> Result<(), String> {
    use std::{fs, path::PathBuf};
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let root = std::env::temp_dir().join(format!("ir-tampered-proof-{}", std::process::id()));
    fs::create_dir(&root).map_err(|e| e.to_string())?;
    let scratch = Scratch(root);
    let cnf = b"p cnf 1 2\n1 0\n-1 0\n";
    let drat = b"0\n";
    let cnf_sha1 = sha1(cnf);
    let drat_sha1 = sha1(drat);
    let project = project_with_receipt(Verification::ExactSatDrat {
        cnf_sha1: cnf_sha1.clone(), drat_sha1: drat_sha1.clone(),
    }, |_| ())?;
    let write = |path: &str, bytes: &[u8]| fs::write(scratch.0.join(path), bytes).map_err(|e| e.to_string());
    for subdir in ["facts/specs", "facts/proofs"] {
        fs::create_dir_all(scratch.0.join(subdir)).map_err(|e| e.to_string())?;
    }
    write("manifest.json", &serde_json::to_vec(&project.manifest).map_err(|e| e.to_string())?)?;
    let record = &project.summaries[0];
    write("facts/summaries.jsonl", &serde_json::to_vec(record).map_err(|e| e.to_string())?)?;
    write(&format!("facts/{}", record.spec), SCALAR.as_bytes())?;
    write(&format!("facts/proofs/{cnf_sha1}.cnf"), cnf)?;
    write(&format!("facts/proofs/{drat_sha1}.drat"), b"d 1 0\n")?;
    let error = super::super::Project::load(&scratch.0).expect_err("tampered proof was loaded");
    assert!(error.contains("summary proof SHA-1 mismatch") && error.contains(&drat_sha1), "{error}");
    Ok(())
}

#[test]
fn stack_return_admission_replays_the_original_frame_even_after_resealing() -> Result<(), String> {
    let abi = &arch_x86::SYSV;
    let legacy_abi = Abi { fp_args: &[], fp_results: &[], ..*abi };
    let entry = Address { context: arch_x86::LONG, pc: 0x1000 };
    // ret; followed by a separate function that overwrites its return address.
    let image = [0xc3, 0x48, 0xc7, 0x04, 0x24, 0, 0, 0, 0, 0xc3];
    let spec_text = "fn @empty() -> () { entry: ret }";
    let cnf_sha1 = "aa".repeat(20);
    let drat_sha1 = "bb".repeat(20);
    let bound = VerifiedSummary::seal_stack_return(entry.into(), &image, &image[..1], "specs/empty.ir".into(), spec_text,
        SummaryContract {
            domain: "ordinary stack".into(), test_domain: "strict frame".into(), parameters: vec![], results: vec![],
            preserved: abi.callee_saved.iter().filter(|&&reg| reg != abi.stack_pointer).map(|reg| reg.0).collect(),
            clobbers: vec![], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::OrdinaryMemory,
        }, Verification::ExactSatDrat { cnf_sha1: cnf_sha1.clone(), drat_sha1: drat_sha1.clone() },
        SummaryFootprint::default(), &legacy_abi)?;
    let manifest = Manifest {
        load_base: None,
        version: 1, sha1: bound.record.image_sha1.clone(), isa: "x86".into(), abi: abi.name.into(),
        contracts: vec![], rule_packs: vec![], code: vec![], memory: vec![], linked_libraries: vec![],
    };
    let admit = |mut record: VerifiedSummary, bytes, abi: &Abi<'_>| {
        record.receipt_sha1 = record.computed_seal()?;
        let project = super::super::Project { manifest: manifest.clone(), entries: BTreeMap::new(), targets: vec![],
            annotations: Default::default(), specs: BTreeMap::from([(record.spec.clone(), spec_text.into())]),
            summaries: vec![record], contracts: BTreeMap::new(), linked_libraries: vec![],
            proof_artifacts: BTreeSet::from([format!("facts/proofs/{cnf_sha1}.cnf"), format!("facts/proofs/{drat_sha1}.drat")]),
        };
        project.bind_summaries(&image, "x86", manifest.abi.as_str(), abi, |_, _| Ok(bytes)).map(|_| ())
    };
    admit(bound.record.clone(), &image[..1], abi)?;
    for (parameter, reason) in [(true, "summary parameter"), (false, "summary result")] {
        let mut invalid = bound.record.clone();
        let binding = RegisterBinding { register: abi.fp_results[0].0, width: 64 };
        if parameter {
            invalid.contract.parameters.push(binding);
            invalid.footprint.register_reads.push(binding.register);
        } else {
            invalid.contract.results.push(binding);
            invalid.footprint.register_writes.push(binding.register);
        }
        assert!(admit(invalid, &image[..1], abi).is_err_and(|e| e.contains(reason) && e.contains("incompatible ABI")));
    }
    let unbound = BoundSummary::without_image(bound.record.clone(), bound.spec);
    assert!(l3::substitutable(&unbound, abi).is_err_and(|e| e.contains("has not been replayed")));
    let changed_abi = Abi { stack_alignment: 16, ..*abi };
    assert!(admit(bound.record.clone(), &image[..1], &changed_abi).is_err_and(|e| e.contains("ABI disagree")));
    let mut moved = bound.record.clone();
    moved.entry = crate::Pc(entry.context.0, entry.pc + 0x100);
    assert!(admit(moved, &image[..1], abi).is_err_and(|e| e.contains("frame judgment differs")));
    let mut changed_frame = bound.record.clone();
    changed_frame.stack_return.as_mut().ok_or("missing frame certificate")?.frame_sha1 = "cd".repeat(20);
    assert!(admit(changed_frame, &image[..1], abi).is_err_and(|e| e.contains("frame judgment differs")));
    let mut bypassed = bound.record;
    bypassed.entry = crate::Pc(entry.context.0, entry.pc + 1);
    bypassed.body_len = (image.len() - 1) as u64;
    bypassed.body_sha1 = sha1(&image[1..]);
    assert!(admit(bypassed, &image[1..], abi).is_err_and(|e| e.contains("return-address slot is not proved intact")));
    Ok(())
}

#[test]
fn receipt_effects_cover_the_proved_link_mode_only() -> Result<(), String> {
    use crate::{effects::{self, UnknownCause}, frame::FrameContract::AbiPrivateLocals};
    let project = project_with_receipt(Verification::ExactSmtUnsat, |_| ())?;
    let mut fs = project.proved_bodies(IMAGE, "gba", "aapcs", &AAPCS, AbiPrivateLocals, registers(), &[],
        |_, _| Ok(&IMAGE[..4]))?.bodies;
    let thumb = Address { context: THUMB, pc: ENTRY.pc + 0x100 };
    let arm = Address { context: arch_gba::ARM, ..thumb };
    for (caller, bit) in [(arm, 0), (thumb, 1)] {
        fs.insert(caller, parse(&format!("fn @caller() -> () {{
            entry:
                write_reg[14, bv32] {}:bv32
                call 1:bv32, {}:bv32, back
            back:
                ret
        }}", (caller.pc + 4) | bit, ENTRY.pc))?);
    }
    let analysis = crate::analyze(&fs, &AAPCS)?;
    let summaries = effects::summarize(&fs, &analysis, &AAPCS)?;
    assert!(!summaries[&thumb].unknown_memory_read && !summaries[&thumb].unknown_memory_write);
    assert!(summaries[&arm].unknown_memory_read && summaries[&arm].unknown_causes.read.contains(UnknownCause::LinkMode));
    Ok(())
}

#[test]
fn guarded_receipt_declines_a_link_returning_inside_its_body() -> Result<(), String> {
    use ir_core::provenance::{Provenance, Site, SourceInst};

    let binding = RegisterBinding { register: 0, width: 32 };
    let receipt = VerifiedSummary::seal_with_readonly(
        ENTRY.into(), IMAGE, &IMAGE[..4], "specs/bound.ir".into(),
        "fn @bound(%divisor: bv32) -> bv32 { entry: ret 1:bv32 }",
        SummaryContract {
            domain: "guarded result".into(), test_domain: "fixture".into(),
            parameters: vec![binding], results: vec![binding], preserved: vec![], clobbers: vec![],
            preconditions: vec![ValuePrecondition { register: 0, width: 32,
                constraint: ValueConstraint::UnsignedRange { min: 1, max: u64::from(u32::MAX) } }],
            stack: SummaryStack::None, bus: SummaryBus::Gba,
        },
        Verification::ExactSmtUnsat,
        SummaryFootprint { register_reads: vec![0], register_writes: vec![0], ..Default::default() },
        &AAPCS, &ReadOnlyImage::new(&[])?,
    )?;
    let receipt = VerifiedSummary::seal_guarded(receipt, GuardedReturnBound { result: 0, divisor: 0, min: 1 })?;
    let bound = BoundSummaries(BTreeMap::from([(ENTRY, receipt)]));
    for (distance, imm, applied) in [(6, 1, 1), (4, 0, 0)] {
        let call = Address { pc: ENTRY.pc - distance, ..ENTRY };
        let caller = parse(&format!("fn @caller() -> () {{
            entry:
                write_reg[14, bv32] {}:bv32
                call 1:bv32, {}:bv32, back
            back:
                write_reg[0, bv32] 0:bv32
                ret
        }}", (call.pc + 4) | 1, ENTRY.pc))?;
        let source = Provenance::from([(Site::Term(BlockId(0)), vec![
            SourceInst { address: call, bytes: Box::new([0x00, 0xf0]) },
            SourceInst { address: Address { pc: call.pc + 2, ..call }, bytes: Box::new([imm, 0xf8]) },
        ].into())]);
        let claims = bound.guarded_calls(&caller, &source, &AAPCS, crate::frame::FrameContract::StrictFlatMemory)?;
        assert_eq!(claims.len(), applied, "call at {call:?}");
    }
    Ok(())
}

fn guarded_fixture(bytes: &[u8], body: &[u8], readonly: &ReadOnlyImage<'_>) -> Result<BoundSummary, String> {
    let r0 = RegisterBinding { register: 0, width: 32 };
    let receipt = VerifiedSummary::seal_with_readonly(
        ENTRY.into(), bytes, body, "specs/bound.ir".into(),
        "fn @bound(%d: bv32) -> bv32 { entry: ret 1:bv32 }",
        SummaryContract {
            domain: "guarded result".into(), test_domain: "fixture".into(),
            parameters: vec![r0], results: vec![r0], preserved: vec![], clobbers: vec![arch_gba::N.0, arch_gba::Z.0],
            preconditions: vec![ValuePrecondition { register: 0, width: 32,
                constraint: ValueConstraint::UnsignedRange { min: 2, max: u32::MAX.into() } }],
            stack: SummaryStack::None, bus: SummaryBus::Gba,
        }, Verification::ExactSmtUnsat,
        SummaryFootprint { register_reads: vec![0], register_writes: vec![0, arch_gba::N.0, arch_gba::Z.0],
            ..Default::default() }, &AAPCS, readonly,
    )?;
    VerifiedSummary::seal_guarded(receipt, GuardedReturnBound { result: 0, divisor: 0, min: 2 })
}

#[test]
fn guarded_receipts_require_the_same_executable_even_without_readonly_spans() -> Result<(), String> {
    use arch_common::Window;
    use crate::{discover::Limits, frame::FrameContract, view::{CheckContract, CheckDiscovery, ExecutableMap, GuardedCalls, PreparedFunction, ValidatedSummaries}};

    fn code(bytes: &[u8], callee_offset: usize) -> Result<ExecutableMap<'_>, String> {
        let caller = Address { pc: ENTRY.pc - 6, ..ENTRY };
        ExecutableMap::new(bytes, [
            (Window { address: caller, bytes: &bytes[..6] }, 2),
            (Window { address: ENTRY, bytes: &bytes[callee_offset..callee_offset + 4] }, 2),
        ])
    }

    fn prepare<'a>(
        bytes: &'a [u8], readonly: &'a ReadOnlyImage<'a>, receipts: &ValidatedSummaries<'_, 'a>,
        abi: &'a Abi<'a>, callee_offset: usize,
    ) -> Result<PreparedFunction<'a, 'a>, String> {
        let caller = Address { pc: ENTRY.pc - 6, ..ENTRY };
        let code = code(bytes, callee_offset)?;
        let discovery = CheckDiscovery::new(caller, abi, readonly, &code, Limits::default(), &arch_gba::Gba, None, true)?;
        let contract = CheckContract { frame: FrameContract::StrictFlatMemory, ordinary_ram: false, registers: &[] };
        let (proof, _, _) = discovery.proof_function(caller, 100, Some(receipts), contract)?;
        Ok(proof)
    }

    let readonly = ReadOnlyImage::new(&[])?;
    let first = [0x00, 0xf0, 0x01, 0xf8, 0x18, 0x47, 0x00, 0x20, 0x70, 0x47, 0x02, 0x20, 0x70, 0x47];
    let mut second = first;
    second[6] = 1;
    let bind = |bytes: &[u8]| {
        let mut receipt = guarded_fixture(bytes, &bytes[6..10], &readonly)?;
        receipt.record = receipt.record.with_executable_map(code(bytes, 6)?.fingerprint())?;
        Ok::<_, String>(BoundSummaries(BTreeMap::from([(ENTRY, receipt)])))
    };
    let a = bind(&first)?;
    let b = bind(&second)?;
    let a = ValidatedSummaries::new(&a, &readonly, &first)?;
    let b = ValidatedSummaries::new(&b, &readonly, &second)?;
    // Both maps use the same physical image and readonly object; only the
    // translation of the executable callee address has changed.
    let remapped = prepare(&first, &readonly, &a, &AAPCS, 10).err().ok_or("accepted remapped code")?;
    assert!(remapped.contains("different executable mapping"), "{remapped}");
    let changed_abi = Abi { stack_alignment: 4, ..AAPCS };
    let mismatch = prepare(&first, &readonly, &a, &changed_abi, 6).err().ok_or("accepted a different ABI")?;
    assert!(mismatch.contains("different proof ABI"), "{mismatch}");
    let wrong = prepare(&second, &readonly, &b, &AAPCS, 6)?;
    assert_eq!(wrong.function(), prepare(&first, &readonly, &a, &AAPCS, 6)?.function());
    assert!(GuardedCalls::from_receipts(wrong, &a).is_err_and(|e| e.contains("different proof image")));
    let (a, a_calls) = GuardedCalls::from_receipts(prepare(&first, &readonly, &a, &AAPCS, 6)?, &a)?;
    let (b, b_calls) = GuardedCalls::from_receipts(prepare(&second, &readonly, &b, &AAPCS, 6)?, &b)?;
    assert_eq!(a.function(), b.function());
    let a_calls = a_calls.ok_or("first executable has no guarded call")?;
    let b_calls = b_calls.ok_or("second executable has no guarded call")?;
    assert_eq!(a_calls.for_subject(&a)?.len(), 1);
    assert_eq!(b_calls.for_subject(&b)?.len(), 1);
    assert!(a_calls.for_subject(&b).is_err());
    assert!(b_calls.for_subject(&a).is_err());
    let detached = PreparedFunction::new(std::borrow::Cow::Owned(a.into_function()), &readonly, None, false)?;
    assert!(a_calls.for_subject(&detached).is_err());
    Ok(())
}

#[test]
fn guarded_receipt_rejects_tail_helper_remapped_outside_its_extent() -> Result<(), String> {
    use arch_common::Window;
    use crate::{discover::Limits, frame::FrameContract, view::{CheckContract, CheckDiscovery, ExecutableMap, GuardedCalls, ValidatedSummaries}};

    let caller = Address { pc: ENTRY.pc - 6, ..ENTRY };
    let helper = Address { pc: ENTRY.pc + 4, ..ENTRY };
    // Caller BL; receipt body B to the tail helper, which lies outside the
    // receipt's two-byte extent. The alternative helper returns seven, not zero.
    let image = [0x00, 0xf0, 0x01, 0xf8, 0x18, 0x47, 0x00, 0xe0, 0, 0, 0, 0x20, 0x70, 0x47, 7, 0x20, 0x70, 0x47];
    let readonly = ReadOnlyImage::new(&[])?;
    let map = |offset| ExecutableMap::new(&image, [
        (Window { address: caller, bytes: &image[..6] }, 2),
        (Window { address: ENTRY, bytes: &image[6..8] }, 2),
        (Window { address: helper, bytes: &image[offset..offset + 4] }, 2),
    ]);
    let original = map(10)?;
    let remapped = map(14)?;
    let mut receipt = guarded_fixture(&image, &image[6..8], &readonly)?;
    let contract = || CheckContract {
        frame: FrameContract::StrictFlatMemory, ordinary_ram: false, registers: &[],
    };
    let discovery = CheckDiscovery::new(caller, &AAPCS, &readonly, &original, Limits::default(), &arch_gba::Gba, None, true)?;
    {
        let legacy = BoundSummaries(BTreeMap::from([(ENTRY, receipt.clone())]));
        let legacy = ValidatedSummaries::new(&legacy, &readonly, &image)?;
        let error = discovery.proof_function(caller, 100, Some(&legacy), contract()).err()
            .ok_or("admitted a receipt without its executable map")?;
        assert!(error.contains("does not bind the verifier's executable mapping"), "{error}");
    }
    let sealed = receipt.record.with_executable_map(original.fingerprint())?;
    receipt.record = serde_json::from_slice(&serde_json::to_vec(&sealed).map_err(|error| error.to_string())?)
        .map_err(|error| error.to_string())?;
    assert_eq!(receipt.record.computed_seal()?, receipt.record.receipt_sha1);
    let bound = BoundSummaries(BTreeMap::from([(ENTRY, receipt)]));
    let validated = ValidatedSummaries::new(&bound, &readonly, &image)?;
    let (prepared, _, _) = discovery.proof_function(caller, 100, Some(&validated), contract())?;
    let (prepared, calls) = GuardedCalls::from_receipts(prepared, &validated)?;
    assert_eq!(calls.ok_or("original mapping did not admit its guarded call")?.for_subject(&prepared)?.len(), 1);
    let wrong = CheckDiscovery::new(caller, &AAPCS, &readonly, &remapped, Limits::default(), &arch_gba::Gba, None, true)?;
    assert_eq!(discovery.discovery().functions[&caller], wrong.discovery().functions[&caller]);
    let error = wrong.proof_function(caller, 100, Some(&validated), contract()).err()
        .ok_or("admitted a receipt after remapping its tail helper")?;
    assert!(error.contains("different executable mapping"), "{error}");
    Ok(())
}
