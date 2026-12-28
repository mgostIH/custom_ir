use super::*;
use ir_sat::{receipt::{MachineKind, PremiseId, PureSymbol, SymbolId}, spec::SiteAxiom};

#[test]
fn replay_checks_each_body_owner_resume_and_abi() -> Result<(), String> {
    let at = |pc| Address { context: ContextId(0), pc };
    let abi = &arch_common::abi::SYSV;
    let lift = |entry: Address| Program::linked(
        MachineKind::X86SysVElf64, abi, &ir_image::elf::analysis_lifter(false),
        entry.pc, &[0xe8, 0xfb, 0x0f, 0, 0, 0xc3], entry, &[entry, at(entry.pc + 5)],
    );
    let root = lift(at(0x1000))?;
    let child = lift(at(0x2000))?;
    let ax = Axiom::Pure(PureSymbol { id: SymbolId::new(1, 2), arguments: Box::new([]),
        results: Box::new([ir_core::ast::Width::B64]) });
    let premise = PremiseId::declaration(&ax);
    let mut plan = SiteAxiomPlan::default();
    plan.premises.insert(premise, ax);
    plan.callee_bodies.insert(child.entry(), Arc::new(child.original().function().clone()));
    for (owner, program) in [(None, &root), (Some(child.entry()), &child)] {
        let (&block, call) = program.machine_body().expect("machine").calls.first_key_value().expect("call");
        plan.call_resumes.insert((owner, block), (call.resume(), program.boundary().expect("boundary")));
        plan.sites.insert((owner, block), SiteAxiom::Pure {
            premise, site: call.source(), arg_regs: Box::new([]), result_regs: Box::new([abi.results[0]]),
            preserved: abi.callee_saved.into(), stack_pointer: Some(abi.stack_pointer),
            stack_adjust: i64::from(abi.call_return_stack_adjust),
        });
    }
    let check = |plan: &SiteAxiomPlan| authenticate_plan(&root, plan, lift);
    check(&plan)?;
    let mut forged = plan.clone();
    forged.callee_bodies.insert(child.entry(), Arc::new(root.original().function().clone()));
    assert!(check(&forged).is_err());
    let key = *plan.sites.last_key_value().expect("nested").0;
    let mut forged = plan.clone();
    forged.call_resumes.get_mut(&key).expect("resume").0.pc += 1;
    assert!(check(&forged).is_err());
    forged.call_resumes.remove(&key);
    assert!(check(&forged).is_err());
    for mutation in 0..4 {
        let mut forged = plan.clone();
        let SiteAxiom::Pure { site, result_regs, preserved, stack_adjust, .. } =
            forged.sites.get_mut(&key).expect("site") else { unreachable!() };
        match mutation {
            0 => site.pc += 1,
            1 => result_regs[0] = abi.stack_pointer,
            2 => *preserved = Box::new([]),
            _ => *stack_adjust = 0,
        }
        assert!(check(&forged).is_err());
    }
    Ok(())
}

#[test]
fn sealed_contract_checks_closed_vs_conditional_and_exact_equality() {
    let regs = std::collections::BTreeSet::from([arch_common::registers::x86::RSP]);
    let closed_c = ComparisonContract::closed(regs.clone());
    assert!(closed_c.is_closed());
    let closed_tok = ClosedEquivalence::mint(closed_c.clone(), RelationalProofKind::Complete);
    let closed_v = RelationalVerdict::Equivalent(closed_tok);
    assert!(closed_v.require_closed().is_ok());
    assert!(closed_v.require_under(&closed_c).is_ok());

    let mut mxcsr_c = closed_c.clone();
    mxcsr_c.assume_default_mxcsr = true;
    assert!(!mxcsr_c.is_closed());
    assert_eq!(closed_v.require_under(&mxcsr_c).expect_err("expected contract mismatch"), CompareExpectationError::ContractMismatch {
        expected: Box::new(mxcsr_c.clone()),
        actual: Box::new(closed_c.clone()),
    });

    let cond_tok = ConditionalEquivalence::mint(mxcsr_c.clone(), mxcsr_c.premises(), RelationalProofKind::Complete);
    let cond_v = RelationalVerdict::Conditional(cond_tok);
    assert!(matches!(cond_v.require_closed(), Err(CompareExpectationError::NotClosed { .. })));
    assert!(cond_v.require_under(&mxcsr_c).is_ok());
    assert!(matches!(cond_v.require_under(&closed_c), Err(CompareExpectationError::ContractMismatch { .. })));

    let mut aligned_c = closed_c.clone();
    aligned_c.aligned_loads = true;
    assert!(!aligned_c.is_closed());
    assert_eq!(aligned_c.premises(), vec![ComparisonPremise::AlignedLoads]);

    let mut dedup_mxcsr = closed_c.clone();
    dedup_mxcsr.assume_default_mxcsr = true;
    dedup_mxcsr.receipt_premises.insert(PremiseId::default_mxcsr());
    let mut fake_sat = Contract {
        registers: regs,
        assume_default_mxcsr: true,
        ..Contract::default()
    };
    let ir = ir_core::text::parse("fn @id() -> () { entry: ret }").expect("ir");
    let mem = ir_passes::ReadOnlyImage::new(&[]).expect("mem");
    let subj = IrSubject::new(ir, None, &mem, false).expect("subj");
    let normalized = ComparisonContract::from_sat_contract(
        ComparisonBody::Ir(subj.body.prepared.function()),
        ComparisonBody::Ir(subj.body.prepared.function()),
        &fake_sat,
        false,
        BTreeSet::from([PremiseId::default_mxcsr()]),
    );
    assert_eq!(normalized.premises(), vec![ComparisonPremise::DefaultMxcsr]);

    // Unconstrained `canonical_stack` without `private_stack` is normalized away.
    fake_sat.assume_default_mxcsr = false;
    fake_sat.canonical_stack = true;
    let no_stack = ComparisonContract::from_sat_contract(
        ComparisonBody::Ir(subj.body.prepared.function()),
        ComparisonBody::Ir(subj.body.prepared.function()),
        &fake_sat,
        false,
        BTreeSet::new(),
    );
    assert!(!no_stack.canonical_stack && no_stack.is_closed());

    // Machine-side synthetic table overlay blocks ClosedEquivalence.
    fake_sat.canonical_stack = false;
    fake_sat.sides[0].table = Some(compare::Table { base: 0x1000, bytes: vec![7] });
    let tabled = ComparisonContract::from_sat_contract(
        ComparisonBody::Ir(subj.body.prepared.function()),
        ComparisonBody::Ir(subj.body.prepared.function()),
        &fake_sat,
        false,
        BTreeSet::new(),
    );
    assert!(!tabled.is_closed());
    assert!(matches!(tabled.premises().first(), Some(ComparisonPremise::SideOverlay { side: 0, .. })));

    // Even with SubjectScope::Machine, a side table and an unverified image stay non-closed.
    let mut machine_like = closed_c.clone();
    machine_like.side_tables[0] = Some("deadbeef".into());
    machine_like.unverified_machine_image[1] = true;
    assert!(!machine_like.is_closed());
    assert_eq!(machine_like.premises().len(), 2);

    // Lifting-time prepared_private_stack stays emitted even when c.private_stack is set.
    let mut lifted_stack = closed_c.clone();
    lifted_stack.prepared_private_stack = true;
    assert_eq!(lifted_stack.premises(), vec![ComparisonPremise::PreparedPrivateStack]);
    lifted_stack.private_stack = Some((arch_common::registers::x86::RSP, 64, 16, 8));
    assert!(lifted_stack.premises().contains(&ComparisonPremise::PreparedPrivateStack));
    assert!(lifted_stack.premises().iter().any(|p| matches!(p, ComparisonPremise::PrivateStack { .. })));

    // Partial memory output over a Ram region is NOT labeled Observe::Ram.
    let mut spec_c = SpecContract {
        regions: vec![ir_sat::spec::Region::absolute(0x1000, vec![ir_sat::spec::Byte::ANY; 16], ir_sat::spec::RegionKind::Ram).expect("ram")],
        outputs: vec![{
            let w = ir_sat::spec::MemoryWord::absolute(0x1000, ir_core::ast::Width::B64, ir_core::ast::Endian::Little).expect("word");
            (ir_sat::spec::Output::Memory(w), ir_sat::spec::Output::Memory(w))
        }],
        ..SpecContract::default()
    };
    assert!(!all_ram_bytes_observed(&spec_c));
    let w2 = ir_sat::spec::MemoryWord::absolute(0x1008, ir_core::ast::Width::B64, ir_core::ast::Endian::Little).expect("word2");
    let w2_alt = ir_sat::spec::MemoryWord {
        span: ir_sat::spec::ByteSpan {
            base: ir_sat::spec::Base::Absolute(0x1000),
            displacement: 8,
            len: std::num::NonZeroU64::new(8).expect("len"),
        },
        endian: ir_core::ast::Endian::Little,
    };
    spec_c.outputs.push((ir_sat::spec::Output::Memory(w2), ir_sat::spec::Output::Memory(w2_alt)));
    assert!(all_ram_bytes_observed(&spec_c));

    // Different subject IDs fail require_under even with identical scopes and premises.
    let other_ids = ComparisonContract::closed_for(["machine:a".into(), "machine:b".into()], closed_c.registers.clone());
    assert!(matches!(closed_v.require_under(&other_ids), Err(CompareExpectationError::ContractMismatch { .. })));
}

#[test]
fn mxcsr_policy_mismatches_and_spec_fingerprint_domain_separation() -> Result<(), String> {
    // Minimal valid ET_EXEC x86-64 ELF64 containing a single `ret` function at 0x401000.
    let text_base = 0x401000u64;
    let text_file = 0x1000usize;
    let text_size = 0x100usize;
    let shoff = 0x1200usize;
    let symtab_off = 0x1380usize;
    let strtab_off = 0x1400usize;
    let shstrtab_off = 0x1440usize;
    let mut elf = vec![0u8; 0x1500usize];
    let u32_at = |buf: &mut [u8], at: usize, v: u32| buf[at..at + 4].copy_from_slice(&v.to_le_bytes());
    let u64_at = |buf: &mut [u8], at: usize, v: u64| buf[at..at + 8].copy_from_slice(&v.to_le_bytes());
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut elf, 20, 1);
    u64_at(&mut elf, 24, text_base);
    u64_at(&mut elf, 32, 64);
    u64_at(&mut elf, 40, shoff as u64);
    elf[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 5, 0, 4, 0]);
    u32_at(&mut elf, 64, 1);
    u32_at(&mut elf, 68, 5);
    u64_at(&mut elf, 72, text_file as u64);
    u64_at(&mut elf, 80, text_base);
    u64_at(&mut elf, 88, text_base);
    u64_at(&mut elf, 96, text_size as u64);
    u64_at(&mut elf, 104, text_size as u64);
    u64_at(&mut elf, 112, 0x1000);
    elf[text_file] = 0xc3; // ret
    let mut symbols = vec![0u8; 24];
    symbols.extend_from_slice(&1u32.to_le_bytes());
    symbols.extend_from_slice(&[0x12, 0, 1, 0]);
    symbols.extend_from_slice(&text_base.to_le_bytes());
    symbols.extend_from_slice(&1u64.to_le_bytes());
    let strings = b"\0f\0";
    let shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    elf[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
    elf[strtab_off..strtab_off + strings.len()].copy_from_slice(strings);
    elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
    for (i, (name, kind, flags, addr, off, size, link, info, align, entsize)) in [
        (1u32, 1u32, 6u64, text_base, text_file as u64, text_size as u64, 0u32, 0u32, 16u64, 0u64),
        (7, 2, 0, 0, symtab_off as u64, symbols.len() as u64, 3, 1, 8, 24),
        (15, 3, 0, 0, strtab_off as u64, strings.len() as u64, 0, 0, 1, 0),
        (23, 3, 0, 0, shstrtab_off as u64, shstrtab.len() as u64, 0, 0, 1, 0),
    ]
    .into_iter()
    .enumerate()
    {
        let at = shoff + 64 * (i + 1);
        u32_at(&mut elf, at, name);
        u32_at(&mut elf, at + 4, kind);
        u64_at(&mut elf, at + 8, flags);
        u64_at(&mut elf, at + 16, addr);
        u64_at(&mut elf, at + 24, off);
        u64_at(&mut elf, at + 32, size);
        u32_at(&mut elf, at + 40, link);
        u32_at(&mut elf, at + 44, info);
        u64_at(&mut elf, at + 48, align);
        u64_at(&mut elf, at + 56, entsize);
    }
    let entry = Address { context: arch_common::registers::x86::LONG, pc: text_base };
    let make_subj = |mxcsr: bool| -> Result<AxiomSubject, String> {
        let admitted = ir_image::admit(
            ir_image::ImageSource::Elf(&elf),
            ir_image::PlacementRequest::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| e.to_string())?;
        AxiomSubject::elf_with_mxcsr(admitted, elf.clone(), entry, mxcsr)
    };
    let l_mx = make_subj(true)?;
    let r_mx = make_subj(true)?;
    let l_no = make_subj(false)?;
    let r_no = make_subj(false)?;

    // #2: both AxiomSubjects lifted with mxcsr=true must be rejected when opts.assume_default_mxcsr=false.
    let opts_false = PinnedComparisonOptions::default();
    let err = build_pinned_comparison(&l_mx, &r_mx, None, None, &opts_false)
        .err()
        .expect("must reject mxcsr=true subjects when opts.assume_default_mxcsr=false");
    assert!(err.contains("assume_default_mxcsr"), "{err}");

    // #7 / HIGH: compare_axioms rejects default-MXCSR lifting as well as mismatched policies.
    let ax_err = compare_axioms(&l_mx, &r_no, &SpecContract::default(), None, ExactLimits::default())
        .err()
        .expect("compare_axioms must reject mismatched mxcsr policies");
    assert!(ax_err.contains("MXCSR"), "{ax_err}");
    let ax_mx_err = compare_axioms(&l_mx, &r_mx, &SpecContract::default(), None, ExactLimits::default())
        .err()
        .expect("compare_axioms must reject default-MXCSR lifting");
    assert!(ax_mx_err.contains("default-MXCSR"), "{ax_mx_err}");

    // MEDIUM: compare_spec_sealed_with_diagnostics requires fixed default MXCSR when lifted with mxcsr=true.
    let spec_mx_missing = compare_spec_sealed_with_diagnostics(&l_mx, &r_mx, &SpecContract::default(), None, ExactLimits::default())
        .expect_err("must reject missing fixed MXCSR");
    assert!(spec_mx_missing.contains("MXCSR"), "{spec_mx_missing}");
    let mut spec_mx_bad = SpecContract::default();
    spec_mx_bad.registers.insert(
        arch_common::registers::x86::MXCSR,
        ir_sat::spec::WordInit::Fixed(ir_core::ast::Bits::from_u64(Width::B32, 0)),
    );
    let spec_mx_bad_err = compare_spec_sealed_with_diagnostics(&l_mx, &r_mx, &spec_mx_bad, None, ExactLimits::default())
        .expect_err("must reject non-default MXCSR");
    assert!(spec_mx_bad_err.contains("MXCSR"), "{spec_mx_bad_err}");
    let mut spec_machine_mismatch = spec_mx_bad.clone();
    spec_machine_mismatch.registers.insert(
        arch_common::registers::x86::MXCSR,
        ir_sat::spec::WordInit::Fixed(ir_core::ast::Bits::from_u64(Width::B32, 0x1f80)),
    );
    spec_machine_mismatch.machine = Some(l_no.program().clone());
    let (mismatch_verdict, _, _) =
        compare_spec_sealed_with_diagnostics(&l_mx, &r_mx, &spec_machine_mismatch, None, ExactLimits::default())?;
    assert!(matches!(mismatch_verdict, RelationalVerdict::Inconclusive(_)));

    // #3: spec_fingerprint distinguishes mxcsr=false vs mxcsr=true when contract.machine is None,
    // registers contains only observed Output::Register(r), and memory outputs appear in spec_constraints.
    let mut spec_c = SpecContract::default();
    spec_c.registers.insert(RegId(0), ir_sat::spec::WordInit::Full(Width::B64));
    spec_c.registers.insert(RegId(7), ir_sat::spec::WordInit::Full(Width::B64));
    let w = ir_sat::spec::MemoryWord::absolute(0x500000, Width::B64, ir_core::ast::Endian::Little)?;
    spec_c.outputs.push((ir_sat::spec::Output::Register(RegId(7)), ir_sat::spec::Output::Register(RegId(7))));
    spec_c.outputs.push((ir_sat::spec::Output::Memory(w), ir_sat::spec::Output::Memory(w)));
    let c_no = derive_spec_contract(&l_no, &r_no, &spec_c, None, BTreeSet::new(), BTreeSet::new());
    let c_mx = derive_spec_contract(&l_mx, &r_mx, &spec_c, None, BTreeSet::new(), BTreeSet::new());
    assert_ne!(c_no.spec_fingerprint, c_mx.spec_fingerprint);
    assert!(!c_no.assume_default_mxcsr);
    assert!(c_mx.assume_default_mxcsr);
    assert_eq!(c_no.registers, BTreeSet::from([RegId(7)]));
    assert!(c_no.spec_constraints.contains("observed_ram:abs:0x500000+0:8"));
    Ok(())
}
