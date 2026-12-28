//! Round 88 Phase 88A authority, policy, receipt, pinned comparison, and
//! workspace consistency regression tests.

use std::{
    fs,
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use arch_common::registers::x86::LONG;
use ir_core::{
    ast::{RegId, Width},
    provenance::Address,
};
use ir_image::{AdmissionPolicy, AdmittedImage, ImageSource, PatchEdit, PatchSet, PlacementRequest, admit};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    receipt::{
        self, Axiom, ChannelId, Coupling, DispatchRestriction, EntropySource, EntropyStatus,
        ExactMethod, PureSymbol, Request, SymbolId,
    },
    spec::{
        BinaryExit, Bus, Contract as SpecContract, ExactLimits, Output, SiteAxiom, SiteAxiomPlan,
        WordInit,
    },
};
use ir_workbench::{
    claim::{
        self, AddressGuardPolicy, AxiomSubject, CheckQuery, Decision, IrSubject, MachineMemory,
        MachinePreparation, PinnedComparisonOptions, PinnedStackSpec, QueryLimits,
        build_pinned_comparison, check_ir, check_machine, compare_axioms, compare_prepared_pinned,
        compare_spec_sealed_with_diagnostics, prepare_machine, prepare_pinned_comparison, receipts,
    },
    workspace::{Capabilities, Capability, OpenOptions, WorkspaceGeneration},
};

const TEXT_BASE: u64 = 0x401000;
const DATA_BASE: u64 = 0x402000;
const RDI: RegId = RegId(7);
const RAX: RegId = RegId(0);

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct PrivateTempDir(PathBuf);

impl PrivateTempDir {
    fn new(tag: &str) -> Self {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!(
                "custom_ir_wb_r88_{tag}_{}_{id}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            if builder.create(&path).is_ok() {
                return Self(path);
            }
        }
        panic!("failed to allocate unique private temp dir");
    }

    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

/// Minimal ELF64 with one RX `.text` segment at `TEXT_BASE` and one R `.rodata` segment at `DATA_BASE`.
fn build_elf(functions: &[(u64, &str, &[u8])]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let ro_file = 0x2000usize;
    let ro_size = 0x200usize;
    let shoff = ro_file + ro_size + 0x100;
    let symtab_off = shoff + 6 * 64 + 0x40;
    let strtab_off = symtab_off + 0x400;
    let shstrtab_off = strtab_off + 0x400;
    let total_len = shstrtab_off + 0x100;
    let mut image = vec![0u8; total_len];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, shoff as u64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 2, 0, 64, 0, 6, 0, 5, 0]);

    // PT_LOAD 0: RX .text
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);

    // PT_LOAD 1: R .rodata
    let p2 = 64 + 56;
    u32_at(&mut image, p2, 1);
    u32_at(&mut image, p2 + 4, 4);
    u64_at(&mut image, p2 + 8, ro_file as u64);
    u64_at(&mut image, p2 + 16, DATA_BASE);
    u64_at(&mut image, p2 + 24, DATA_BASE);
    u64_at(&mut image, p2 + 32, ro_size as u64);
    u64_at(&mut image, p2 + 40, ro_size as u64);
    u64_at(&mut image, p2 + 48, 0x1000);

    let mut strings = vec![0u8];
    let mut symbols = vec![0u8; 24];
    for &(pc, name, bytes) in functions {
        let off = text_file + usize::try_from(pc - TEXT_BASE).expect("code offset");
        image[off..off + bytes.len()].copy_from_slice(bytes);
        symbols.extend_from_slice(&(strings.len() as u32).to_le_bytes());
        symbols.extend_from_slice(&[0x12, 0, 1, 0]);
        symbols.extend_from_slice(&pc.to_le_bytes());
        symbols.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    image[ro_file..ro_file + 8].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
    image[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
    image[strtab_off..strtab_off + strings.len()].copy_from_slice(&strings);
    let shstrtab = b"\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0";
    image[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);

    let s1 = shoff + 64;
    u32_at(&mut image, s1, 1);
    u32_at(&mut image, s1 + 4, 1);
    u64_at(&mut image, s1 + 8, 6);
    u64_at(&mut image, s1 + 16, TEXT_BASE);
    u64_at(&mut image, s1 + 24, text_file as u64);
    u64_at(&mut image, s1 + 32, text_size as u64);
    u64_at(&mut image, s1 + 48, 16);

    let s2 = shoff + 2 * 64;
    u32_at(&mut image, s2, 7);
    u32_at(&mut image, s2 + 4, 1);
    u64_at(&mut image, s2 + 8, 2);
    u64_at(&mut image, s2 + 16, DATA_BASE);
    u64_at(&mut image, s2 + 24, ro_file as u64);
    u64_at(&mut image, s2 + 32, ro_size as u64);
    u64_at(&mut image, s2 + 48, 8);

    let s3 = shoff + 3 * 64;
    u32_at(&mut image, s3, 15);
    u32_at(&mut image, s3 + 4, 2);
    u64_at(&mut image, s3 + 24, symtab_off as u64);
    u64_at(&mut image, s3 + 32, symbols.len() as u64);
    u32_at(&mut image, s3 + 40, 4);
    u32_at(&mut image, s3 + 44, 1);
    u64_at(&mut image, s3 + 48, 8);
    u64_at(&mut image, s3 + 56, 24);

    let s4 = shoff + 4 * 64;
    u32_at(&mut image, s4, 23);
    u32_at(&mut image, s4 + 4, 3);
    u64_at(&mut image, s4 + 24, strtab_off as u64);
    u64_at(&mut image, s4 + 32, strings.len() as u64);
    u64_at(&mut image, s4 + 48, 1);

    let s5 = shoff + 5 * 64;
    u32_at(&mut image, s5, 31);
    u32_at(&mut image, s5 + 4, 3);
    u64_at(&mut image, s5 + 24, shstrtab_off as u64);
    u64_at(&mut image, s5 + 32, shstrtab.len() as u64);
    u64_at(&mut image, s5 + 48, 1);
    image
}

fn admit_elf(raw: &[u8]) -> AdmittedImage {
    admit(
        ImageSource::Elf(raw),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("admit ELF")
}

fn publish_leaf_receipt(dir: &std::path::Path, raw: &[u8], leaf_pc: u64) {
    let exe = ir_image::elf::Executable::load(raw, None).expect("load elf");
    let leaf_addr = Address {
        context: LONG,
        pc: leaf_pc,
    };
    let leaf_prog =
        receipts::x86_program(&exe, raw, leaf_addr, receipts::MxcsrAssumption::Checked, receipts::DEFAULT_LIFT_BUDGET)
            .expect("lift leaf");
    let spec = ir_core::text::parse(
        "fn @leaf_add(%edi: bv64) -> bv64 {
           entry:
             %lo: bv32 = trunc[bv32] %edi
             %sum: bv32 = add %lo, 7:bv32
             %out: bv64 = zext[bv64] %sum
             ret %out
         }",
    )
    .expect("parse spec");
    let mut contract = SpecContract {
        registers: [(RDI, WordInit::Full(Width::B64))].into_iter().collect(),
        spec_args: vec![ir_sat::spec::Source::Register(RDI)],
        outputs: vec![(Output::Register(RAX), Output::Return(0))],
        binary_exit: BinaryExit::MachineReturn,
        binary_bus: Bus::Flat,
        spec_bus: Bus::Flat,
        ..SpecContract::default()
    };
    receipt::bind_machine(&leaf_prog, &mut contract, 64).expect("bind machine");
    let req = Request::verification(leaf_prog, spec, contract, ExactMethod::ExactSmtUnsat)
        .expect("request");
    receipt::publish_with_options(dir, &[req], false).expect("publish receipt");
}

#[test]
fn snapshot_preservation_keeps_file_backed_v5_bytes_separate() -> Result<(), String> {
    use arch_common::MachineTarget;
    use ir_analysis::snapshot::{CodeSnapshot, PlacementBinding, SnapshotLiftPolicy};
    use ir_workbench::claim::snapshot::{SnapshotOrigin, preservation::{BoundSnapshot, EntryDomain, Outcome, Publication}};

    let leaf = [0x8d, 0x47, 0x07, 0xc3]; // lea eax, [rdi+7]; ret
    let elf = build_elf(&[(TEXT_BASE, "leaf_add", &leaf)]);
    let package = || {
        let dir = PrivateTempDir::new("v5_snapshot");
        publish_leaf_receipt(dir.path(), &elf, TEXT_BASE);
        let manifest = fs::read(dir.path().join("manifest.json")).expect("file-backed manifest");
        assert!(manifest.starts_with(br#"{"format":"custom-ir-receipts-v5","encoding":1,"roots":["#));
        let mut files = std::collections::BTreeMap::new();
        for group in ["subjects", "claims", "proofs", "ir", "artifacts"] {
            for item in fs::read_dir(dir.path().join(group)).expect("receipt group") {
                let item = item.expect("receipt file");
                files.insert((group, item.file_name()), fs::read(item.path()).expect("receipt bytes"));
            }
        }
        (manifest, files)
    };
    let before = package();
    let target = MachineTarget::X86_SYSV;
    let placement = PlacementBinding::new(TEXT_BASE, leaf.len(), LONG, target).map_err(|e| e.to_string())?;
    let snapshot = CodeSnapshot::new(placement, leaf, SnapshotLiftPolicy::default_for(target)).map_err(|e| e.to_string())?;
    let subject = BoundSnapshot::from_snapshot(
        &snapshot, placement.start_address(), SnapshotOrigin::detached_bytes(&snapshot), Publication::CoherentIdentity,
    ).map_err(|e| e.to_string())?;
    let evidence = subject.check(EntryDomain::default(), ExactLimits::default());
    assert_eq!(evidence.outcome(), Outcome::Preserved);
    assert_eq!(package(), before);
    Ok(())
}

fn build_single_call_plan(raw: &[u8], caller_pc: u64) -> Arc<SiteAxiomPlan> {
    let exe = ir_image::elf::Executable::load(raw, None).expect("load elf");
    let abi = &arch_common::abi::SYSV;
    let root = receipts::x86_program(
        &exe,
        raw,
        Address {
            context: LONG,
            pc: caller_pc,
        },
        receipts::MxcsrAssumption::Checked,
        receipts::DEFAULT_LIFT_BUDGET,
    )
    .expect("lift caller");
    let (&block, call) = root
        .machine_body()
        .expect("machine")
        .calls
        .first_key_value()
        .expect("call site");
    let ax = Axiom::Pure(PureSymbol {
        id: SymbolId::new(1, 2),
        arguments: Box::new([]),
        results: Box::new([Width::B64]),
    });
    let premise = ir_sat::receipt::PremiseId::declaration(&ax);
    let mut plan = SiteAxiomPlan::default();
    plan.premises.insert(premise, ax);
    plan.call_resumes
        .insert((None, block), (call.resume(), root.boundary().expect("boundary")));
    plan.sites.insert(
        (None, block),
        SiteAxiom::Pure {
            premise,
            site: call.source(),
            arg_regs: Box::new([]),
            result_regs: Box::new([abi.results[0]]),
            preserved: abi.callee_saved.into(),
            stack_pointer: Some(abi.stack_pointer),
            stack_adjust: i64::from(abi.call_return_stack_adjust),
        },
    );
    Arc::new(plan)
}

#[test]
fn address_guard_policy_is_recorded_across_specialized_retained_receipt_gba_and_ir() {
    // mov eax, 0; ret
    let leaf: &[u8] = &[0x8d, 0x47, 0x07, 0xc3];
    let elf = build_elf(&[(TEXT_BASE, "leaf_add", leaf)]);
    let image = admit_elf(&elf);
    let memory = MachineMemory::new(&image, None).expect("machine memory");
    let entry = Address {
        context: LONG,
        pc: TEXT_BASE,
    };

    // Specialized x86 lift omits canonical-address guards.
    let spec_prep = MachinePreparation::new(&memory, entry);
    let spec_subject = prepare_machine(&image, spec_prep).expect("specialized subject");
    let spec_res = check_machine(
        &spec_subject,
        &CheckQuery::Reach { block: "bb0" },
        QueryLimits::default(),
    )
    .expect("check specialized");
    let Decision::Witnessed(w_spec) = spec_res.decision() else {
        panic!("expected Witnessed");
    };
    assert_eq!(
        w_spec.statement().assumptions().address_guard_policy,
        AddressGuardPolicy::AssumeCanonicalMemoryAndControlTargets
    );
    let spec_conc = serde_json::to_value(spec_res.conclusion()).expect("conclusion json");
    assert_eq!(
        spec_conc["domain"]["address_guard_policy"],
        "assume_canonical_memory_and_control_targets"
    );
    let spec_rec = spec_res.into_record();
    assert_eq!(
        spec_rec["address_guard_policy"],
        "assume_canonical_memory_and_control_targets"
    );

    // Retained x86 lift (`include_exceptions: true`).
    let mut ret_prep = MachinePreparation::new(&memory, entry);
    ret_prep.include_exceptions = true;
    let ret_subject = prepare_machine(&image, ret_prep).expect("retained subject");
    let ret_res = check_machine(
        &ret_subject,
        &CheckQuery::Reach { block: "bb0" },
        QueryLimits::default(),
    )
    .expect("check retained");
    let Decision::Witnessed(w_ret) = ret_res.decision() else {
        panic!("expected Witnessed");
    };
    assert_eq!(
        w_ret.statement().assumptions().address_guard_policy,
        AddressGuardPolicy::Retained
    );
    assert_eq!(
        serde_json::to_value(ret_res.conclusion()).expect("conc")["domain"]["address_guard_policy"],
        "retained"
    );
    assert_eq!(ret_res.into_record()["address_guard_policy"], "retained");

    // Receipt-forced lossless lifting sets Retained even when include_exceptions == false.
    let dir = PrivateTempDir::new("receipt_guard");
    publish_leaf_receipt(dir.path(), &elf, TEXT_BASE);
    let session = receipts::Session::load(dir.path(), &image, Some(&elf), None, receipts::MxcsrAssumption::Checked)
        .expect("load base receipts");
    let mut rec_prep = MachinePreparation::new(&memory, entry);
    rec_prep.ordinary_ram = true;
    rec_prep.private_stack = true;
    rec_prep.include_exceptions = false;
    rec_prep.receipts = Some(&session);
    let rec_subject = prepare_machine(&image, rec_prep).expect("receipt subject");
    let rec_res = check_machine(
        &rec_subject,
        &CheckQuery::Reach { block: "bb0" },
        QueryLimits::default(),
    )
    .expect("check receipt");
    let Decision::Witnessed(w_rec) = rec_res.decision() else {
        panic!("expected Witnessed");
    };
    assert_eq!(
        w_rec.statement().assumptions().address_guard_policy,
        AddressGuardPolicy::Retained
    );
    assert_eq!(rec_res.into_record()["address_guard_policy"], "retained");

    // Non-x86 (N64) sets NotApplicable.
    let mut n64_rom = vec![0u8; 0x2000];
    n64_rom[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    n64_rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    // jr $ra; nop
    n64_rom[0x1000..0x1008].copy_from_slice(&[0x03, 0xe0, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00]);
    let n64 = admit(
        ImageSource::N64(n64_rom),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("admit n64");
    let n64_mem = MachineMemory::new(&n64, None).expect("n64 mem");
    let n64_entry = Address {
        context: arch_common::registers::mips::MIPS,
        pc: 0xffff_ffff_8000_0400,
    };
    let n64_subject =
        prepare_machine(&n64, MachinePreparation::new(&n64_mem, n64_entry)).expect("n64 subject");
    let n64_res = check_machine(
        &n64_subject,
        &CheckQuery::Reach { block: "bb0" },
        QueryLimits::default(),
    )
    .expect("check n64");
    let Decision::Witnessed(w_n64) = n64_res.decision() else {
        panic!("expected Witnessed");
    };
    assert_eq!(
        w_n64.statement().assumptions().address_guard_policy,
        AddressGuardPolicy::NotApplicable
    );
    assert_eq!(n64_res.into_record()["address_guard_policy"], "not_applicable");

    // Standalone IR sets NotApplicable.
    let ir_fn = ir_core::text::parse("fn @demo() -> () { entry: ret }").expect("parse ir");
    let ro = ReadOnlyImage::new(&[]).expect("empty ro");
    let ir_subject = IrSubject::new(ir_fn, None, &ro, false).expect("ir subject");
    let ir_res = check_ir(
        &ir_subject,
        &CheckQuery::Reach { block: "bb0" },
        QueryLimits::default(),
    )
    .expect("check ir");
    let Decision::Witnessed(w_ir) = ir_res.decision() else {
        panic!("expected Witnessed");
    };
    assert_eq!(
        w_ir.statement().assumptions().address_guard_policy,
        AddressGuardPolicy::NotApplicable
    );
    assert_eq!(ir_res.into_record()["address_guard_policy"], "not_applicable");
}

#[test]
fn receipt_session_load_rejects_patched_images_and_mismatched_raw_bytes() {
    let leaf: &[u8] = &[0x8d, 0x47, 0x07, 0xc3];
    let elf = build_elf(&[(TEXT_BASE, "leaf_add", leaf)]);
    let dir = PrivateTempDir::new("receipt_base_only");
    publish_leaf_receipt(dir.path(), &elf, TEXT_BASE);

    let base_img = admit_elf(&elf);
    // Valid base image passes.
    receipts::Session::load(dir.path(), &base_img, Some(&elf), None, receipts::MxcsrAssumption::Checked)
        .expect("valid base receipt load");

    // Patched image rejected even when project is None.
    let patch = PatchSet::from_edits(vec![
        PatchEdit::new(TEXT_BASE + 2, vec![0x07], vec![0x08], Some("inc".into())).expect("edit"),
    ])
    .expect("patch set");
    let patched_img = base_img.with_patch_set(patch).expect("patch").into_admitted();
    let patched_err = match receipts::Session::load(dir.path(), &patched_img, Some(&elf), None, receipts::MxcsrAssumption::Checked) {
        Ok(_) => panic!("patched image must be rejected without project"),
        Err(err) => err,
    };
    assert!(
        patched_err.to_string().contains("unmodified base image"),
        "{patched_err}"
    );

    // Wrong raw bytes (modified trailing non-code byte on ELF) rejected.
    let mut bad_elf = elf.clone();
    let last = bad_elf.len() - 1;
    bad_elf[last] ^= 0xff;
    let raw_err = match receipts::Session::load(dir.path(), &base_img, Some(&bad_elf), None, receipts::MxcsrAssumption::Checked) {
        Ok(_) => panic!("modified trailing ELF byte must be rejected"),
        Err(err) => err,
    };
    assert_eq!(raw_err, ir_sat::receipt::Refusal::ImageMismatch);

    // Non-ELF (GBA) mismatched raw bytes rejected.
    let rom = vec![0u8; 0x200];
    let mut wrong_rom = rom.clone();
    wrong_rom[0x1ff] ^= 0x01;
    let gba = admit(
        ImageSource::Gba {
            rom: &rom,
            symbols: None,
        },
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("admit gba");
    let gba_err = match receipts::Session::load(dir.path(), &gba, Some(&wrong_rom), None, receipts::MxcsrAssumption::Checked) {
        Ok(_) => panic!("mismatched raw GBA bytes must be rejected"),
        Err(err) => err,
    };
    assert_eq!(gba_err, ir_sat::receipt::Refusal::ImageMismatch);
}

#[test]
fn empty_site_axiom_plans_and_bad_ram_spans_are_rejected_before_selection() {
    // 0x401000 caller: call 0x401010; ret
    let caller: &[u8] = &[0xe8, 0x0b, 0x00, 0x00, 0x00, 0xc3];
    // 0x401010 callee: mov eax, 1; ret
    let callee: &[u8] = &[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let elf = build_elf(&[
        (TEXT_BASE, "caller", caller),
        (TEXT_BASE + 0x10, "callee", callee),
    ]);
    let left = AxiomSubject::elf(admit_elf(&elf), elf.clone(), Address { context: LONG, pc: TEXT_BASE })
        .expect("left");
    let right = AxiomSubject::elf(admit_elf(&elf), elf.clone(), Address { context: LONG, pc: TEXT_BASE })
        .expect("right");
    let empty_plan = Arc::new(SiteAxiomPlan::default());
    let nonempty_plan = build_single_call_plan(&elf, TEXT_BASE);
    let opts = PinnedComparisonOptions {
        observe_ram: false,
        observed_registers: [RAX].into_iter().collect(),
        init_regs: Vec::new(),
        ram_spans: vec![(0x500000, 8)],
        private_stack: Some(PinnedStackSpec {
            frame_bytes: 64,
            alignment: 16,
            residue: 8,
        }),
        assume_default_mxcsr: false,
        max_blocks: Some(16),
        max_bytes: None,
    };

    // Empty left, empty right, and empty combined rejected in build_pinned_comparison.
    assert!(build_pinned_comparison(&left, &right, Some(empty_plan.clone()), None, &opts).is_err());
    assert!(build_pinned_comparison(&left, &right, None, Some(empty_plan.as_ref()), &opts).is_err());
    assert!(
        build_pinned_comparison(
            &left,
            &right,
            Some(empty_plan.clone()),
            Some(empty_plan.as_ref()),
            &opts
        )
        .is_err()
    );

    // Legitimate one-sided nonempty plan works in build_pinned_comparison.
    build_pinned_comparison(&left, &right, Some(nonempty_plan.clone()), None, &opts)
        .expect("one-sided nonempty SiteAxiomPlan must succeed");

    // Reusing `PreparedPinnedComparison` with swapped `AxiomSubject`s on either
    // side must NOT skip `authenticate_plan`.
    let prepared_both = prepare_pinned_comparison(
        &left,
        &right,
        Some(nonempty_plan.clone()),
        Some(nonempty_plan.clone()),
        &opts,
    )
    .expect("prepare with authenticated plans on both sides");
    let other_caller: &[u8] = &[0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret (no matching call site)
    let other_elf = build_elf(&[
        (TEXT_BASE, "caller", other_caller),
        (TEXT_BASE + 0x10, "callee", callee),
    ]);
    let other_subj = AxiomSubject::elf(
        admit_elf(&other_elf),
        other_elf,
        Address { context: LONG, pc: TEXT_BASE },
    )
    .expect("other subject");
    assert!(
        compare_prepared_pinned(&other_subj, &right, &prepared_both, Some(nonempty_plan.clone()))
            .is_err(),
        "swapping left AxiomSubject must re-run authenticate_plan and fail"
    );
    assert!(
        compare_prepared_pinned(&left, &other_subj, &prepared_both, Some(nonempty_plan.clone()))
            .is_err(),
        "swapping right AxiomSubject must re-run authenticate_plan and fail"
    );

    // Empty plans rejected in compare_spec_sealed_with_diagnostics and compare_axioms.
    let spec_empty = SpecContract {
        site_axioms: Some(empty_plan.clone()),
        ..SpecContract::default()
    };
    assert!(
        compare_spec_sealed_with_diagnostics(
            &left,
            &right,
            &spec_empty,
            None,
            ExactLimits::default()
        )
        .is_err()
    );
    assert!(
        compare_spec_sealed_with_diagnostics(
            &left,
            &right,
            &SpecContract::default(),
            Some(empty_plan.clone()),
            ExactLimits::default()
        )
        .is_err()
    );
    assert!(compare_axioms(&left, &right, &spec_empty, None, ExactLimits::default()).is_err());
    assert!(
        compare_axioms(
            &left,
            &right,
            &SpecContract::default(),
            Some(empty_plan.clone()),
            ExactLimits::default()
        )
        .is_err()
    );

    // Overlapping --ram spans and immutable-RO-shadowing spans are rejected (even with empty plan rejected earlier).
    let mut overlap_opts = opts.clone();
    overlap_opts.observe_ram = true;
    overlap_opts.ram_spans = vec![(0x500000, 16), (0x500008, 16)];
    assert!(
        build_pinned_comparison(&left, &right, None, None, &overlap_opts).is_err(),
        "overlapping RAM spans must be rejected"
    );
    let mut ro_shadow_opts = opts;
    ro_shadow_opts.observe_ram = true;
    ro_shadow_opts.ram_spans = vec![(DATA_BASE, 8)];
    assert!(
        build_pinned_comparison(&left, &right, None, None, &ro_shadow_opts).is_err(),
        "immutable .rodata shadowing RAM span must be rejected"
    );
}

#[test]
fn conditional_dispatch_target_mismatch_is_rejected_during_prepare() {
    // 0x401000 caller: call rdi; ret
    let caller: &[u8] = &[0xff, 0xd7, 0xc3];
    // 0x401010 callee: mov eax, 1; ret
    let callee: &[u8] = &[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let elf = build_elf(&[
        (TEXT_BASE, "caller", caller),
        (TEXT_BASE + 0x10, "callee", callee),
    ]);
    let left = AxiomSubject::elf(admit_elf(&elf), elf.clone(), Address { context: LONG, pc: TEXT_BASE })
        .expect("left");
    let right = AxiomSubject::elf(admit_elf(&elf), elf.clone(), Address { context: LONG, pc: TEXT_BASE })
        .expect("right");
    let (&block, call) = left
        .program()
        .machine_body()
        .expect("machine")
        .calls
        .first_key_value()
        .expect("indirect call");
    let abi = &arch_common::abi::SYSV;
    let target_addr = Address {
        context: LONG,
        pc: TEXT_BASE + 0x10,
    };
    let ax = Axiom::ConditionalDispatch(DispatchRestriction {
        id: SymbolId::new(2, 1),
        site: call.source(),
        targets: Box::new([target_addr]),
    });
    let premise = ir_sat::receipt::PremiseId::declaration(&ax);
    let mut bad_plan = SiteAxiomPlan::default();
    bad_plan.premises.insert(premise, ax);
    bad_plan
        .call_resumes
        .insert((None, block), (call.resume(), left.program().boundary().expect("boundary")));
    bad_plan.sites.insert(
        (None, block),
        SiteAxiom::ConditionalDispatch {
            premise,
            site: call.source(),
            resume: call.resume(),
            targets: Box::new([]), // empty bound set disagrees with declaration
            stack_pointer: Some(abi.stack_pointer),
            stack_adjust: i64::from(abi.call_return_stack_adjust),
        },
    );
    let opts = PinnedComparisonOptions {
        observe_ram: false,
        observed_registers: [RAX].into_iter().collect(),
        init_regs: Vec::new(),
        ram_spans: vec![(0x500000, 8)],
        private_stack: Some(PinnedStackSpec {
            frame_bytes: 64,
            alignment: 16,
            residue: 8,
        }),
        assume_default_mxcsr: false,
        max_blocks: Some(16),
        max_bytes: None,
    };
    let err = match build_pinned_comparison(&left, &right, Some(Arc::new(bad_plan)), None, &opts) {
        Ok(_) => panic!("mismatched ConditionalDispatch target set must fail in build_pinned_comparison"),
        Err(err) => err,
    };
    assert!(
        err.contains("conditional dispatch binding target set does not match"),
        "{err}"
    );
}

#[test]
fn paired_entropy_channel_widths_and_pure_result_arity_are_rejected_during_prepare() {
    // 0x401000 caller: call 0x401010; ret
    let caller: &[u8] = &[0xe8, 0x0b, 0x00, 0x00, 0x00, 0xc3];
    // 0x401010 callee: mov eax, 1; ret
    let callee: &[u8] = &[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let elf = build_elf(&[
        (TEXT_BASE, "caller", caller),
        (TEXT_BASE + 0x10, "callee", callee),
    ]);
    let left = AxiomSubject::elf(admit_elf(&elf), elf.clone(), Address { context: LONG, pc: TEXT_BASE })
        .expect("left");
    let right = AxiomSubject::elf(admit_elf(&elf), elf, Address { context: LONG, pc: TEXT_BASE })
        .expect("right");
    let (&block, call) = left
        .program()
        .machine_body()
        .expect("machine")
        .calls
        .first_key_value()
        .expect("call site");
    let abi = &arch_common::abi::SYSV;
    let boundary = left.program().boundary().expect("boundary");
    let opts = PinnedComparisonOptions {
        observe_ram: false,
        observed_registers: [RAX].into_iter().collect(),
        init_regs: Vec::new(),
        ram_spans: vec![(0x500000, 8)],
        private_stack: Some(PinnedStackSpec {
            frame_bytes: 64,
            alignment: 16,
            residue: 8,
        }),
        assume_default_mxcsr: false,
        max_blocks: Some(16),
        max_bytes: None,
    };

    // (a) Shared entropy channel with bv32 on left and bv64 on right fails during prepare.
    let make_entropy_plan = |id: SymbolId, width: Width| {
        let ax = Axiom::Entropy(EntropySource {
            id,
            width,
            coupling: Coupling::SharedChannel(ChannelId(7)),
            status: EntropyStatus::AlwaysValue,
        });
        let premise = ir_sat::receipt::PremiseId::declaration(&ax);
        let mut plan = SiteAxiomPlan::default();
        plan.premises.insert(premise, ax);
        plan.call_resumes.insert((None, block), (call.resume(), boundary));
        plan.sites.insert(
            (None, block),
            SiteAxiom::Entropy {
                premise,
                site: call.source(),
                result_reg: abi.results[0],
                preserved: abi.callee_saved.into(),
                stack_pointer: Some(abi.stack_pointer),
                stack_adjust: i64::from(abi.call_return_stack_adjust),
            },
        );
        plan
    };
    let left_ent = Arc::new(make_entropy_plan(SymbolId::new(3, 1), Width::B32));
    let right_ent = make_entropy_plan(SymbolId::new(3, 2), Width::B64);
    let ent_err = match build_pinned_comparison(&left, &right, Some(left_ent), Some(&right_ent), &opts) {
        Ok(_) => panic!("mismatched shared entropy channel width must fail in build_pinned_comparison"),
        Err(err) => err,
    };
    assert!(
        ent_err.contains("shared entropy channel mixes incompatible draw widths"),
        "{ent_err}"
    );

    // (b) Two-result Pure declaration + binding fails during prepare.
    let pure_ax = Axiom::Pure(PureSymbol {
        id: SymbolId::new(4, 1),
        arguments: Box::new([]),
        results: Box::new([Width::B64, Width::B64]),
    });
    let pure_premise = ir_sat::receipt::PremiseId::declaration(&pure_ax);
    let mut pure_plan = SiteAxiomPlan::default();
    pure_plan.premises.insert(pure_premise, pure_ax);
    pure_plan.call_resumes.insert((None, block), (call.resume(), boundary));
    pure_plan.sites.insert(
        (None, block),
        SiteAxiom::Pure {
            premise: pure_premise,
            site: call.source(),
            arg_regs: Box::new([]),
            result_regs: Box::new([abi.results[0], RegId(2)]),
            preserved: abi.callee_saved.into(),
            stack_pointer: Some(abi.stack_pointer),
            stack_adjust: i64::from(abi.call_return_stack_adjust),
        },
    );
    let pure_err = match build_pinned_comparison(&left, &right, Some(Arc::new(pure_plan)), None, &opts) {
        Ok(_) => panic!("two-result Pure axiom must fail in build_pinned_comparison"),
        Err(err) => err,
    };
    assert!(
        pure_err.contains("pure call-site axiom expects a single scalar result"),
        "{pure_err}"
    );
}

#[test]
fn workspace_open_shared_refuses_pending_overlay_commit() {
    let elf = build_elf(&[(TEXT_BASE, "f", &[0xc3])]);
    let img = admit_elf(&elf);
    let dir = PrivateTempDir::new("pending_overlay");
    let overlay_path = dir.path().join("overlay.json");
    let pending_path = dir.path().join(".presentation.commit.json");
    fs::write(&pending_path, r#"{"corrupt":true}"#).expect("write pending marker");

    // Presentation mode refuses pending commit.
    let pres_err = WorkspaceGeneration::open_shared(
        Some(admit_elf(&elf)),
        None,
        OpenOptions {
            capabilities: Capabilities::default().with(Capability::Presentation),
            overlay: Some(&overlay_path),
            ..OpenOptions::default()
        },
        |_, _| (),
    )
    .expect_err("Presentation open_shared must refuse pending commit");
    assert!(pres_err.to_string().contains("incomplete presentation transaction"), "{pres_err}");

    // WritableOverlay mode refuses pending commit.
    let write_err = WorkspaceGeneration::open_shared(
        Some(img),
        None,
        OpenOptions {
            capabilities: Capabilities::default().with(Capability::WritableOverlay),
            overlay: Some(&overlay_path),
            ..OpenOptions::default()
        },
        |_, _| (),
    )
    .expect_err("WritableOverlay open_shared must refuse pending commit");
    assert!(write_err.to_string().contains("incomplete presentation transaction"), "{write_err}");

    let _ = claim::AddressGuardPolicy::NotApplicable;
}
