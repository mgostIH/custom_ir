use super::*;
use crate::target::Elf64;
use ir_protocol::ImageDigest;

const HOST_ELF: &[u8] = include_bytes!("../../../../../tests/fixtures/link/host.elf");

fn synthetic_session() -> Session<Elf64, Gdb> {
    let program = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let base_copy = admit_program_copy(&program, None).expect("base copy");
    let eff_copy = admit_program_copy(&program, None).expect("eff copy");
    let contract = ImageContract {
        target: MachineTarget::X86_SYSV,
        sha1: program.digest().parse::<ImageDigest>().expect("sha1"),
        placement: Placement {
            static_base: base_copy.load_base(),
            runtime_base: base_copy.load_base(),
            mapping_spans: crate::live::linux::parse_elf64_load_spans(HOST_ELF)
                .expect("phdrs")
                .mapping_spans
                .into_iter()
                .map(|s| AddrSpan {
                    start: s.start + base_copy.load_base(),
                    len: s.len,
                })
                .collect(),
        },
    };
    let verified = AttestationReport::verified_interval(64);
    let sid = next_default_session_id().expect("sid");
    let owner_id = next_session_owner().expect("owner");
    let journal = EventJournal::new_with_attestation(
        SessionId::new(sid).expect("sid"),
        contract,
        Vec::new(),
        verified,
    )
    .expect("journal");
    Session {
        #[cfg(unix)]
        process: None,
        #[cfg(not(unix))]
        _no_unix: (),
        owner_id,
        op_timeout: Duration::from_secs(1),
        terminal_reason: None,
        base_image: base_copy,
        image: eff_copy,
        evidence_image: None,
        active_revision: RevisionId::BASE,
        active_patches: PatchSet::empty(),
        checkpoint_revisions: BTreeMap::new(),
        next_checkpoint_token: 1,
        live_checkpoints: BTreeMap::new(),
        mappings: crate::live::MappingJournal::new(Elf64::MACHINE, journal.cursor()),
        journal,
        last_observation_epoch: Epoch(0),
        retained: 0,
        probes: BTreeMap::new(),
        active_thread: None,
        thread_epoch: 0,
        snapshot_threads: BTreeMap::new(),
        diverged_or_mutated_code: false,
        cleanup_result: None,
        revision_history: VecDeque::new(),
        raw_code_mutations: Vec::new(),
        raw_code_mutations_overflow: false,
        #[cfg(feature = "live")]
        mgba_scope: None,
        _target: PhantomData,
        _backend: PhantomData,
    }
}

fn hit_event(addr: u64) -> RuntimeEvent {
    RuntimeEvent {
        epoch: Epoch(0),
        probe_id: ProbeId(1),
        payload: EventPayload::Hit {
            coord: Coord { context: 0, addr },
            regs: BTreeMap::new(),
        },
    }
}

fn build_minimal_pe64(preferred_base: u64) -> Vec<u8> {
    let file_align = 0x200usize;
    let sec_align = 0x1000u32;
    let nt = 0x80usize;
    let coff = nt + 4;
    let opt = coff + 20;
    let opt_size = 0xf0usize;
    let sec_table = opt + opt_size;
    let header_len = (sec_table + 2 * 40).div_ceil(file_align) * file_align;
    let mut pe = vec![0u8; header_len + 2 * file_align];
    pe[0..2].copy_from_slice(b"MZ");
    pe[0x3c..0x40].copy_from_slice(&(nt as u32).to_le_bytes());
    pe[nt..nt + 4].copy_from_slice(b"PE\0\0");
    pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes()); // AMD64
    pe[coff + 2..coff + 4].copy_from_slice(&2u16.to_le_bytes()); // .text + .reloc
    pe[coff + 16..coff + 18].copy_from_slice(&(opt_size as u16).to_le_bytes());
    pe[coff + 18..coff + 20].copy_from_slice(&0x2022u16.to_le_bytes()); // EXE | LAA | DLL
    pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes()); // PE32+
    pe[opt + 16..opt + 20].copy_from_slice(&0x1000u32.to_le_bytes()); // entry RVA
    pe[opt + 24..opt + 32].copy_from_slice(&preferred_base.to_le_bytes());
    pe[opt + 32..opt + 36].copy_from_slice(&sec_align.to_le_bytes());
    pe[opt + 36..opt + 40].copy_from_slice(&(file_align as u32).to_le_bytes());
    pe[opt + 56..opt + 60].copy_from_slice(&0x3000u32.to_le_bytes()); // SizeOfImage
    pe[opt + 60..opt + 64].copy_from_slice(&(header_len as u32).to_le_bytes());
    pe[opt + 68..opt + 70].copy_from_slice(&3u16.to_le_bytes()); // CONSOLE
    pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes
    // Base relocation directory (index 5) with one DIR64 entry at .text+8.
    pe[opt + 112 + 5 * 8..opt + 112 + 5 * 8 + 4].copy_from_slice(&0x2000u32.to_le_bytes());
    pe[opt + 112 + 5 * 8 + 4..opt + 112 + 5 * 8 + 8].copy_from_slice(&12u32.to_le_bytes());
    pe[sec_table..sec_table + 8].copy_from_slice(b".text\0\0\0");
    pe[sec_table + 8..sec_table + 12].copy_from_slice(&0x100u32.to_le_bytes()); // VirtualSize
    pe[sec_table + 12..sec_table + 16].copy_from_slice(&0x1000u32.to_le_bytes()); // VirtualAddress
    pe[sec_table + 16..sec_table + 20].copy_from_slice(&(file_align as u32).to_le_bytes());
    pe[sec_table + 20..sec_table + 24].copy_from_slice(&(header_len as u32).to_le_bytes());
    pe[sec_table + 36..sec_table + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes()); // RX code
    let reloc_ent = sec_table + 40;
    let reloc_off = header_len + file_align;
    pe[reloc_ent..reloc_ent + 8].copy_from_slice(b".reloc\0\0");
    pe[reloc_ent + 8..reloc_ent + 12].copy_from_slice(&12u32.to_le_bytes());
    pe[reloc_ent + 12..reloc_ent + 16].copy_from_slice(&0x2000u32.to_le_bytes());
    pe[reloc_ent + 16..reloc_ent + 20].copy_from_slice(&(file_align as u32).to_le_bytes());
    pe[reloc_ent + 20..reloc_ent + 24].copy_from_slice(&(reloc_off as u32).to_le_bytes());
    pe[reloc_ent + 36..reloc_ent + 40].copy_from_slice(&0x4200_0040u32.to_le_bytes());
    pe[header_len..header_len + 6].copy_from_slice(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    pe[header_len + 8..header_len + 16].copy_from_slice(&(preferred_base + 0x1000).to_le_bytes());
    pe[reloc_off..reloc_off + 4].copy_from_slice(&0x1000u32.to_le_bytes());
    pe[reloc_off + 4..reloc_off + 8].copy_from_slice(&12u32.to_le_bytes());
    pe[reloc_off + 8..reloc_off + 10].copy_from_slice(&0xa008u16.to_le_bytes()); // DIR64 @ +8
    pe[reloc_off + 10..reloc_off + 12].copy_from_slice(&0u16.to_le_bytes()); // padding
    pe
}

#[test]
fn observations_rejects_diverged_session_even_with_verified_segment_and_initial_codegen() {
    let mut session = synthetic_session();
    // Append a real non-empty Verified segment on BranchId::FIRST so `saw_evidence == true`.
    session
        .journal
        .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
        .expect("verified segment");
    assert_eq!(session.journal.segments().len(), 1);
    // Verify baseline selects and accepts that verified segment cleanly.
    {
        let baseline = session
            .observations(SelectionRequest {
                branch: Some(BranchId::FIRST),
                ..SelectionRequest::default()
            })
            .expect("verified baseline");
        assert_eq!(baseline.lineage().segments.len(), 1);
    }

    // Simulate `diff_live` / uncertain mutation marking journal Diverged with code_gen == 0.
    let diverged = make_diverged_attestation(
        session.journal.attestation(),
        CodeGeneration::INITIAL,
        "simulated drift".into(),
    );
    assert_eq!(diverged.evidence_level, EvidenceLevel::Diverged);
    assert_eq!(diverged.verified_bytes, 0);
    session
        .journal
        .record_attestation(&diverged)
        .expect("record diverged");
    session.diverged_or_mutated_code = true;

    assert_eq!(session.code_generation(), CodeGeneration::INITIAL);
    assert_eq!(session.evidence_level(), EvidenceLevel::Diverged);
    assert_eq!(
        session
            .observations(SelectionRequest {
                branch: Some(BranchId::FIRST),
                ..SelectionRequest::default()
            })
            .err(),
        Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged))
    );

    // Bumping code_generation escalates permanently to CodeGenerationMutated.
    let bumped = make_diverged_attestation(
        session.journal.attestation(),
        CodeGeneration(1),
        "simulated code mutation".into(),
    );
    session
        .journal
        .record_attestation(&bumped)
        .expect("record bumped");
    assert_eq!(
        session
            .observations(SelectionRequest {
                branch: Some(BranchId::FIRST),
                ..SelectionRequest::default()
            })
            .err(),
        Some(EvidenceError::CodeGenerationMutated(CodeGeneration(1)))
    );
}

#[test]
fn observations_rejects_when_only_sticky_diverged_flag_is_set() {
    let mut session = synthetic_session();
    session
        .journal
        .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
        .expect("verified segment");
    assert_eq!(session.journal.segments().len(), 1);
    session.diverged_or_mutated_code = true;
    assert_eq!(
        session.observations(SelectionRequest::default()).err(),
        Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged))
    );
}

#[test]
fn observations_reports_code_generation_mutated_over_sampled_segment() {
    let mut session = synthetic_session();
    let sampled = AttestationReport {
        evidence_level: EvidenceLevel::Sampled,
        code_generation: CodeGeneration::INITIAL,
        verified_bytes: 32,
        total_exec_bytes: 64,
        detail: None,
    };
    session
        .journal
        .record_attestation(&sampled)
        .expect("record sampled");
    session
        .journal
        .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
        .expect("sampled segment");
    assert_eq!(
        session
            .observations(SelectionRequest {
                branch: Some(BranchId::FIRST),
                ..SelectionRequest::default()
            })
            .err(),
        Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Sampled))
    );

    let mutated = make_diverged_attestation(
        session.journal.attestation(),
        CodeGeneration(1),
        "code mutated after sampled segment".into(),
    );
    session
        .journal
        .record_attestation(&mutated)
        .expect("record mutated");
    assert_eq!(
        session
            .observations(SelectionRequest {
                branch: Some(BranchId::FIRST),
                ..SelectionRequest::default()
            })
            .err(),
        Some(EvidenceError::CodeGenerationMutated(CodeGeneration(1)))
    );
}

#[test]
fn retain_failure_clears_verified_bytes_and_blocks_observations() {
    let mut session = synthetic_session();
    session
        .journal
        .append(vec![hit_event(0x401000)], None, Completeness::Complete, None)
        .expect("verified segment");
    assert_eq!(session.journal.attestation().verified_bytes, 64);
    let pre_gap_through = session.journal.cursor().sequence;
    session.retained = MAX_HISTORY_BYTES - 10;
    assert!(session.retain(64, None).is_err());
    assert_eq!(session.evidence_level(), EvidenceLevel::Diverged);
    assert_eq!(session.journal.attestation().verified_bytes, 0);
    assert_eq!(
        session
            .observations(SelectionRequest {
                branch: Some(BranchId::FIRST),
                through: Some(pre_gap_through),
                ..SelectionRequest::default()
            })
            .err(),
        Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged))
    );
}

#[test]
fn write_regs_rejects_non_register_fields() {
    let mut session = synthetic_session();
    let mut mem_delta = StateDelta::default();
    mem_delta
        .regs
        .insert(RegId(0), Bits::from_u64(ir_core::ast::Width::B64, 0x42));
    mem_delta.mem.push((0x401000, vec![0x90]));
    let mem_err = session
        .write_regs(mem_delta)
        .expect_err("mixed reg+mem write_regs must fail");
    #[cfg(unix)]
    assert!(
        mem_err.to_string().contains("register edits only"),
        "{mem_err}"
    );
    #[cfg(not(unix))]
    assert!(mem_err.to_string().contains("require Unix"), "{mem_err}");

    let mut input_delta = StateDelta::default();
    input_delta
        .regs
        .insert(RegId(0), Bits::from_u64(ir_core::ast::Width::B64, 0x42));
    input_delta.inputs.insert(0, 1);
    let input_err = session
        .write_regs(input_delta)
        .expect_err("mixed reg+inputs write_regs must fail");
    #[cfg(unix)]
    assert!(
        input_err.to_string().contains("register edits only"),
        "{input_err}"
    );
    #[cfg(not(unix))]
    assert!(input_err.to_string().contains("require Unix"), "{input_err}");
}

#[test]
fn pie_evidence_image_binds_at_static_base_zero() {
    let program = Program::<Elf64>::from_elf_bytes_at(
        HOST_ELF.to_vec(),
        PlacementRequest::at(0x400_000),
    )
    .expect("admit PIE host.elf at 0x400000");
    assert_eq!(program.image().load_base(), 0x400_000);
    let contract = crate::live::linux::build_elf_contract(&program).expect("linux contract");
    assert_eq!(contract.placement.static_base, 0);

    let wrong_base_copy = admit_program_copy(&program, None).expect("default copy");
    let placement = crate::live::linux::linux_admit_placement(&program);
    assert_eq!(placement, Some(0));
    let launcher_copy = admit_program_copy(&program, placement).expect("launcher copy");
    assert_eq!(launcher_copy.load_base(), 0);

    let mut session = synthetic_session();
    session.journal = EventJournal::new_with_attestation(
        SessionId::new(1).expect("sid"),
        contract,
        Vec::new(),
        AttestationReport::verified_interval(64),
    )
    .expect("journal");
    session
        .journal
        .append(vec![hit_event(0x1000)], None, Completeness::Complete, None)
        .expect("verified segment");

    session.image = wrong_base_copy;
    assert_eq!(
        session.observations(SelectionRequest::default()).err(),
        Some(EvidenceError::ImageMismatch)
    );

    session.image = launcher_copy;
    assert!(session.observations(SelectionRequest::default()).is_ok());
}

#[test]
fn admit_program_copy_preserves_rebased_pe_load_base() {
    let preferred = 0x1_4000_0000u64;
    let rebased = 0x1_8000_0000u64;
    let pe_bytes = build_minimal_pe64(preferred);
    let program = Program::<crate::target::Pe64>::from_pe_bytes_at(
        pe_bytes,
        PlacementRequest::at(rebased),
    )
    .expect("admit rebased PE");
    assert_eq!(program.image().load_base(), rebased);
    let copied = admit_program_copy(&program, None).expect("copy rebased PE");
    assert_eq!(copied.load_base(), rebased);

    let spec = crate::live::gdb::GdbTargetSpec::from_pe(&program, "rebased.dll".into())
        .expect("canonical preferred-base PE spec");
    assert_eq!(spec.static_base, preferred);
    assert_eq!(program.image().load_base(), rebased);
    crate::live::gdb::validate_gdb_spec_for_program(&program, &spec)
        .expect("canonical PE spec must validate against rebased program");
}

#[test]
fn make_diverged_attestation_clears_verified_bytes_and_merges_conservatively() {
    let mut session = synthetic_session();
    assert_eq!(session.journal.attestation().verified_bytes, 64);
    let div = make_diverged_attestation(
        session.journal.attestation(),
        CodeGeneration::INITIAL,
        "uncertain apply_revision".into(),
    );
    session
        .journal
        .record_attestation(&div)
        .expect("record diverged");
    let after = session.journal.attestation();
    assert_eq!(after.evidence_level, EvidenceLevel::Diverged);
    assert_eq!(after.verified_bytes, 0);
    assert_eq!(after.code_generation, CodeGeneration::INITIAL);
}

#[test]
fn default_sessions_have_distinct_ids_and_owners() {
    let a = synthetic_session();
    let b = synthetic_session();
    assert_ne!(a.journal.cursor().session, b.journal.cursor().session);
    assert_ne!(a.owner_id, b.owner_id);
}

#[test]
fn checkpoint_owner_and_release_checks_reject_before_rpc() {
    let mut a = synthetic_session();
    let mut b = synthetic_session();
    let ck_raw = CheckpointId(1);
    a.journal.checkpoint(ck_raw).expect("journal ck a");
    b.journal.checkpoint(ck_raw).expect("journal ck b");
    let ck_a = a.record_checkpoint_handle(ck_raw).expect("record ck a");
    let ck_b = b.record_checkpoint_handle(ck_raw).expect("record ck b");

    // Cross-session restore and release must fail on owner mismatch before touching process.
    let restore_err = b.restore(&ck_a).expect_err("foreign checkpoint restore must fail");
    assert!(
        restore_err.to_string().contains("different runtime session"),
        "{restore_err}"
    );
    let release_err = b
        .release_checkpoint(&ck_a)
        .expect_err("foreign checkpoint release must fail");
    assert!(
        release_err.to_string().contains("different runtime session"),
        "{release_err}"
    );

    // Self-validation accepts ck_a while present; once released and even if
    // the backend reuses CheckpointId(1), the old handle remains rejected.
    assert_eq!(a.validate_checkpoint(&ck_a).expect("valid ck_a"), None);
    assert_eq!(b.validate_checkpoint(&ck_b).expect("valid ck_b"), None);
    a.journal.release(ck_raw).expect("release journal ck_a");
    a.live_checkpoints.remove(&ck_raw.0);
    a.checkpoint_revisions.remove(&ck_raw.0);
    assert!(a.validate_checkpoint(&ck_a).is_err());

    a.journal.checkpoint(ck_raw).expect("re-capture reused id 1");
    let ck_a_new = a.record_checkpoint_handle(ck_raw).expect("record reused id 1");
    assert!(
        a.validate_checkpoint(&ck_a).is_err(),
        "stale handle must stay rejected after backend reuses CheckpointId(1)"
    );
    assert_eq!(a.validate_checkpoint(&ck_a_new).expect("new handle valid"), None);
}

#[test]
fn stage_checkpoint_image_and_failed_restore_preserve_state_and_monotonic_gen() {
    let preferred = 0x1_4000_0000u64;
    let pe_bytes = build_minimal_pe64(preferred);
    let program = Program::<crate::target::Pe64>::from_pe_bytes(pe_bytes)
        .expect("admit minimal PE64");
    let exec_pc = preferred + 0x1000;
    let orig = 0xb8u8;
    let ps1 = PatchSet::from_edits(vec![
        ir_image::PatchEdit::new(exec_pc, vec![orig], vec![orig ^ 1], Some("p1".into()))
            .expect("e1"),
    ])
    .expect("ps1");
    let ps2 = PatchSet::from_edits(vec![
        ir_image::PatchEdit::new(exec_pc, vec![orig], vec![orig ^ 2], Some("p2".into()))
            .expect("e2"),
    ])
    .expect("ps2");
    let rev1 = program.apply_patch(ps1.clone()).expect("rev1");
    let rev2 = program.apply_patch(ps2.clone()).expect("rev2");

    let mut s = synthetic_session();
    s.base_image = admit_program_copy(&program, None).expect("base pe");
    s.image = admit_program_copy(&program, None).expect("eff pe");
    let ck_base_id = CheckpointId(10);
    let ck_rev1_id = CheckpointId(11);
    let ck_rev2_id = CheckpointId(12);
    s.journal.checkpoint(ck_base_id).expect("ck base");
    let ck_base = s.record_checkpoint_handle(ck_base_id).expect("record ck base");

    // Advance active state to rev1 and record ck_rev1.
    let r1_img = s.base_image.with_patch_set(ps1.clone()).expect("apply p1");
    let r1_id = r1_img.revision_id();
    assert_eq!(r1_id.short(), rev1.revision_id().short());
    s.image = r1_img.into_admitted();
    s.active_revision = r1_id;
    s.active_patches = ps1.clone();
    s.journal
        .apply_scoped(
            StateDelta::default(),
            MutationScope::Code {
                new_generation: CodeGeneration(1),
            },
            &make_diverged_attestation(
                s.journal.attestation(),
                CodeGeneration(1),
                "apply rev1".into(),
            ),
        )
        .expect("journal rev1");
    s.journal.checkpoint(ck_rev1_id).expect("ck rev1");
    s.checkpoint_revisions
        .insert(ck_rev1_id.0, (r1_id, ps1.clone()));
    s.journal
        .append(vec![hit_event(exec_pc)], None, Completeness::Complete, None)
        .expect("segment after rev1");

    // Stage rev1 -> base and verify rebuilt effective digest matches base digest.
    let (rebuilt_base, base_rev, base_patches) = s
        .stage_checkpoint_image(&ck_base, None)
        .expect("stage base")
        .expect("differs from rev1");
    assert_eq!(base_rev, RevisionId::BASE);
    assert!(base_patches.is_empty());
    assert_eq!(rebuilt_base.digest(), s.base_image.digest());

    // Stage rev1 -> rev2 (revision-to-revision) rejects journal/saved revision mismatch.
    s.journal.checkpoint(ck_rev2_id).expect("ck rev2");
    let ck_rev2 = s.record_checkpoint_handle(ck_rev2_id).expect("record ck rev2");
    s.checkpoint_revisions
        .insert(ck_rev2_id.0, (rev2.revision_id(), ps2.clone()));
    let mismatched = s.stage_checkpoint_image(&ck_rev2, Some(*r1_id.as_bytes()));
    assert!(mismatched.is_err(), "journal/saved revision mismatch must fail");

    // With matching journal revision metadata, stage succeeds and matches rev2 digest.
    let mut s2 = synthetic_session();
    s2.base_image = admit_program_copy(&program, None).expect("base pe s2");
    s2.image = s2.base_image.with_patch_set(ps1.clone()).expect("p1").into_admitted();
    s2.active_revision = r1_id;
    s2.active_patches = ps1.clone();
    let rev2_att = make_diverged_attestation(
        s2.journal.attestation(),
        CodeGeneration(1),
        "apply rev2".into(),
    );
    s2.journal
        .apply_revision_scoped(
            StateDelta::default(),
            CodeGeneration(1),
            Some(*rev2.revision_id().as_bytes()),
            &rev2_att,
        )
        .expect("journal rev2");
    s2.journal.checkpoint(ck_rev2_id).expect("ck rev2 s2");
    let ck_rev2_s2 = s2
        .record_checkpoint_handle(ck_rev2_id)
        .expect("record ck rev2 s2");
    s2.checkpoint_revisions
        .insert(ck_rev2_id.0, (rev2.revision_id(), ps2.clone()));
    let (rebuilt_rev2, r2_id, _) = s2
        .stage_checkpoint_image(&ck_rev2_s2, Some(*rev2.revision_id().as_bytes()))
        .expect("stage rev2")
        .expect("differs from rev1");
    assert_eq!(r2_id, rev2.revision_id());
    assert_eq!(rebuilt_rev2.digest(), rev2.effective_digest());

    // Failed restore (no live process) leaves active image/revision/patches untouched.
    let before_digest = s.image.digest().to_owned();
    let before_rev = s.active_revision;
    assert!(s.restore(&ck_base).is_err());
    assert_eq!(s.image.digest(), before_digest);
    assert_eq!(s.active_revision, before_rev);
    assert_eq!(s.active_patches, ps1);

    // Journal restore keeps code_generation monotonic so observations stay refused.
    s.journal.restore(ck_base_id).expect("restore journal to base");
    assert_eq!(s.journal.attestation().code_generation, CodeGeneration(1));
    assert_eq!(
        s.observations(SelectionRequest {
            branch: Some(BranchId::FIRST),
            ..SelectionRequest::default()
        })
        .err(),
        Some(EvidenceError::CodeGenerationMutated(CodeGeneration(1)))
    );
}

#[cfg(unix)]
#[test]
fn capture_code_negotiates_and_detaches_without_promoting_live_authority() {
    use std::{os::unix::net::UnixStream, thread};
    use ir_protocol::{
        CapturedSpan, CodeRange, CodeSnapshotCapture, CodeSnapshotRequest, CodeSpanKind,
        CoverageBitmap, CoverageHit, CoverageKind, CoverageWindow, IrpbVersion, Mapping,
        MappingBatch, MappingChange, MappingEvent, MappingPermissions, SharingEvidence,
        transport::{ServerLimits, serve_observable},
    };

    const TEXT: Mapping = Mapping {
        span: AddrSpan { start: 0x500000, len: 2 },
        backing_incarnation_id: 128,
        backing_offset: 64,
        permissions: MappingPermissions::RX,
        sharing_evidence: SharingEvidence::Anonymous,
    };
    const DATA: Mapping = Mapping {
        span: AddrSpan { start: 0x510000, len: 3 },
        backing_incarnation_id: 129,
        backing_offset: 0,
        permissions: MappingPermissions::R,
        sharing_evidence: SharingEvidence::SharedBacking { backing_id: 75 },
    };
    const WINDOW: CoverageWindow = CoverageWindow { first_frame: 70, frame_count: 40 };

    struct Peer {
        contract: ImageContract,
        version: IrpbVersion,
        coverage: CoverageKind,
        drained: bool,
    }

    impl ObservableMachine for Peer {
        fn contract(&self) -> &ImageContract { &self.contract }
        fn irpb_version(&self) -> IrpbVersion { self.version }
        fn snapshot(&mut self, _: &StateQuery) -> Result<PartialState, RuntimeError> {
            Err(RuntimeError::InvalidProbe)
        }
        fn install(&mut self, _: ProbeSpec) -> Result<ProbeId, RuntimeError> {
            Err(RuntimeError::InvalidProbe)
        }
        fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
            Err(RuntimeError::UnknownProbe(id))
        }
        fn run(&mut self, _: RunUntil) -> Result<StopReport, RuntimeError> {
            Err(RuntimeError::InvalidProbe)
        }
        fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
            Ok(vec![])
        }
        fn drain_mappings(&mut self) -> Result<MappingBatch, RuntimeError> {
            assert_eq!(self.coverage, CoverageKind::JournalObserved);
            if self.drained {
                // Event 3 was missed. No subsequent capture can repair the gap.
                return Ok(MappingBatch { first_sequence: 4, coverage: self.coverage, events: vec![] });
            }
            self.drained = true;
            Ok(MappingBatch {
                first_sequence: 1, coverage: self.coverage,
                events: [TEXT, DATA].into_iter().map(|mapping| MappingEvent {
                    epoch: Epoch(10), change: MappingChange::MappingAdded(mapping),
                }).collect(),
            })
        }
        fn coverage_bitmap(&mut self, window: CoverageWindow) -> Result<CoverageBitmap, RuntimeError> {
            assert_eq!(window, WINDOW);
            Ok(CoverageBitmap { window, hits: vec![CoverageHit {
                pc: Coord { context: 0, addr: TEXT.span.start }, count: 125,
            }] })
        }
        fn capture_code(&mut self, request: &CodeSnapshotRequest) -> Result<CodeSnapshotCapture, RuntimeError> {
            assert_eq!(request.spans[0].span, TEXT.span);
            Ok(CodeSnapshotCapture {
                epoch: Epoch(11), coverage: self.coverage,
                spans: vec![
                    CapturedSpan { mapping: TEXT, kind: request.spans[0].kind, bytes: vec![0x90, 0xc3] },
                    CapturedSpan { mapping: DATA, kind: request.spans[1].kind, bytes: vec![1, 2, 3] },
                ],
            })
        }
    }

    let request = CodeSnapshotRequest { spans: vec![
        CodeRange { span: TEXT.span, kind: CodeSpanKind::Executable { context: 0 } },
        CodeRange { span: DATA.span, kind: CodeSpanKind::ReadOnly },
    ] };
    for (version, coverage) in [
        (IrpbVersion::V8, CoverageKind::StopBoundaryOnly),
        (IrpbVersion::V9, CoverageKind::StopBoundaryOnly),
        (IrpbVersion::V9, CoverageKind::JournalObserved),
    ] {
        let mut session = synthetic_session();
        let mut peer = Peer { contract: session.contract().clone(), version, coverage, drained: false };
        let (client, server) = UnixStream::pair().expect("socket pair");
        let task = thread::spawn(move || {
            serve_observable(server.try_clone().expect("server reader"), server, &mut peer, ServerLimits::default())
                .expect("serve IRPB");
        });
        session.process = Some(AdapterProcess::from_mock_machine(
            client, Instant::now() + Duration::from_secs(5), session.contract(),
        ).expect("negotiate"));
        assert_eq!(session.irpb_version().expect("connected"), version);
        if version == IrpbVersion::V8 {
            let error = session.capture_code(&request).err().expect("unsupported");
            assert!(error.to_string().contains("unsupported by IRPB v8"));
            assert!(session.coverage_bitmap(WINDOW).is_err());
            assert!(session.mapping_journal().is_err());
            assert!(session.is_live());
        } else {
            let at = session.cursor();
            let observed = session.capture_code(&request).expect("capture");
            assert_eq!(observed.cursor(), at);
            assert_eq!(observed.epoch(), Epoch(11));
            assert_eq!(observed.coverage(), coverage);
            assert_eq!(observed.spans()[0].mapping, TEXT);
            assert_eq!(observed.spans()[1].mapping, DATA);
            let detached = observed.into_frozen().expect("detach");
            let record = detached.origin().capture().expect("retained capture");
            assert_eq!(record.cursor, at);
            assert_eq!(record.coverage, coverage);
            assert_eq!(record.mapping, TEXT);
            assert_eq!(record.bundle_key, detached.key());
            assert_eq!(record.window_key, detached.snapshot().key());
            assert_eq!(detached.spans()[1].mapping, Some(DATA));
            assert_eq!(&*detached.spans()[1].bytes, &[1, 2, 3]);
            let lift = detached.entry_function().expect("entry").lift().expect("lift observed code");
            assert_eq!(lift.origin().capture(), Some(record));
            assert!(lift.snapshot().readonly_spans().is_empty());
            assert_eq!(session.coverage_bitmap(WINDOW).expect("window").hits[0].count, 125);
            let later = session.capture_code(&request).expect("recapture after lost mapping");
            assert_eq!(later.coverage(), CoverageKind::StopBoundaryOnly);
            let later = later.into_frozen().expect("detach downgraded");
            assert_eq!(later.origin().capture().expect("capture").coverage, CoverageKind::StopBoundaryOnly);
            assert_eq!(later.key(), detached.key(), "observation counters do not belong in content keys");
        }
        assert!(session.close().detach_ok);
        task.join().expect("server joined");
    }
}

#[cfg(unix)]
#[test]
fn mapping_drains_isolate_forks_and_reject_stale_stop_only_captures() {
    use std::{os::unix::net::UnixStream, thread};
    use ir_protocol::{
        CapturedSpan, CodeRange, CodeSnapshotCapture, CodeSnapshotRequest, CodeSpanKind,
        CoverageKind, DirtyRegion, IrpbVersion, Mapping, MappingBatch, MappingChange,
        MappingEvent, MappingPermissions, SharingEvidence,
        transport::{CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, serve},
    };

    const SPAN: AddrSpan = AddrSpan { start: 0x500000, len: 1 };
    struct Peer {
        contract: ImageContract,
        pending: Vec<MappingEvent>,
        next_sequence: u64,
    }
    impl Peer {
        fn dirty(&mut self) -> u64 {
            let seq = self.next_sequence + self.pending.len() as u64;
            self.pending.push(MappingEvent {
                epoch: Epoch(seq),
                change: MappingChange::DirtyRegion(DirtyRegion {
                    address_space: 0, span: SPAN, backing_incarnation_id: None,
                }),
            });
            seq
        }
    }
    impl ObservableMachine for Peer {
        fn contract(&self) -> &ImageContract { &self.contract }
        fn irpb_version(&self) -> IrpbVersion { IrpbVersion::V9 }
        fn snapshot(&mut self, _: &StateQuery) -> Result<PartialState, RuntimeError> { panic!("unexpected snapshot") }
        fn install(&mut self, _: ProbeSpec) -> Result<ProbeId, RuntimeError> { panic!("unexpected install") }
        fn remove(&mut self, _: ProbeId) -> Result<(), RuntimeError> { panic!("unexpected remove") }
        fn run(&mut self, _: RunUntil) -> Result<StopReport, RuntimeError> { panic!("unexpected run") }
        fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { Ok(vec![]) }
        fn drain_mappings(&mut self) -> Result<MappingBatch, RuntimeError> {
            let first_sequence = self.next_sequence;
            let events = std::mem::take(&mut self.pending);
            self.next_sequence += events.len() as u64;
            Ok(MappingBatch { first_sequence, coverage: CoverageKind::JournalObserved, events })
        }
        fn capture_code(&mut self, request: &CodeSnapshotRequest) -> Result<CodeSnapshotCapture, RuntimeError> {
            Ok(CodeSnapshotCapture {
                epoch: Epoch(5), coverage: CoverageKind::StopBoundaryOnly,
                spans: vec![CapturedSpan {
                    mapping: Mapping {
                        span: SPAN, backing_incarnation_id: 1, backing_offset: 0,
                        permissions: MappingPermissions::RX, sharing_evidence: SharingEvidence::Anonymous,
                    },
                    kind: request.spans[0].kind, bytes: vec![0xc3],
                }],
            })
        }
    }
    impl ReversibleMachine for Peer {
        fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> {
            // A notification queued just after saving, still on the old branch.
            Ok(CheckpointId(self.dirty()))
        }
        fn restore(&mut self, _: CheckpointId) -> Result<(), RuntimeError> {
            self.dirty();
            Ok(())
        }
        fn release_checkpoint(&mut self, _: CheckpointId) -> Result<(), RuntimeError> { Ok(()) }
    }
    impl MutableMachine for Peer {
        fn apply(&mut self, _: &StateDelta) -> Result<(), RuntimeError> {
            self.dirty();
            Ok(())
        }
    }

    let mut session = synthetic_session();
    let mut peer = Peer { contract: session.contract().clone(), pending: vec![], next_sequence: 1 };
    let (client, server) = UnixStream::pair().expect("socket pair");
    let task = thread::spawn(move || {
        let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("caps");
        serve(server.try_clone().expect("reader"), server, &mut peer, caps).expect("serve IRPB");
    });
    session.process = Some(AdapterProcess::from_mock_machine(
        client, Instant::now() + Duration::from_secs(5), session.contract(),
    ).expect("negotiate"));

    // No mapping query precedes the first restore. Odd epochs belong to
    // the branch being left; even epochs are emitted by the transition.
    for epoch in [2, 4, 6] {
        let old = session.cursor().branch;
        let ck = session.checkpoint().expect("checkpoint");
        if epoch == 2 {
            session.restore(&ck).expect("restore");
        } else if epoch == 4 {
            session.write_memory(SPAN.start, vec![1]).expect("memory write");
        } else {
            let mut delta = StateDelta::default();
            delta.regs.insert(RegId(0), Bits::from_u64(ir_core::ast::Width::B64, 42));
            session.write_regs(delta).expect("register write");
        }
        let at = session.cursor();
        assert_ne!(at.branch, old);
        let journal = session.mapping_journal().expect("first mapping drain on new branch");
        assert_eq!(journal.cursor(), at);
        assert_eq!(journal.next_sequence(), epoch + 1);
        assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
        assert_eq!(journal.dirty_regions().map(|(e, _)| e).collect::<Vec<_>>(), [Epoch(epoch)]);
    }
    let request = CodeSnapshotRequest {
        spans: vec![CodeRange { span: SPAN, kind: CodeSpanKind::Executable { context: 0 } }],
    };
    let error = session.capture_code(&request).err().expect("capture predates latest mapping event");
    assert!(error.to_string().contains("stale code capture epoch"));
    assert!(!session.is_live());
    task.join().expect("server joined");
}

#[cfg(unix)]
#[test]
fn mock_rpc_checkpoint_apply_revision_and_restore_round_trip() {
    checkpoint_revision_round_trip(ir_protocol::IrpbVersion::V8);
}

#[cfg(unix)]
#[test]
fn v9_revision_and_restore_exclude_preflight_and_legacy_drain_notifications() {
    checkpoint_revision_round_trip(ir_protocol::IrpbVersion::V9);
}

#[cfg(unix)]
fn checkpoint_revision_round_trip(version: ir_protocol::IrpbVersion) {
    use std::io::{BufReader, BufWriter};
    use std::os::unix::net::UnixStream;
    use std::sync::{Arc, Mutex};
    use std::thread;

    use ir_protocol::{
        CoverageKind, DirtyRegion, IrpbVersion, MappingBatch, MappingChange, MappingEvent,
        transport::{CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, serve},
    };

    // Distinct region tags identify the RPC that queued each notification.
    const SNAPSHOT: u32 = 1;
    const LEGACY_DRAIN: u32 = 2;
    const APPLY: u32 = 3;
    const RESTORE: u32 = 4;

    struct MockReversibleMachine {
        version: IrpbVersion,
        pending: MappingBatch,
        drains_since_snapshot: usize,
        contract: ImageContract,
        attestation: AttestationReport,
        entry_pc: u64,
        mem: BTreeMap<u64, u8>,
        checkpoints: BTreeMap<u64, (BTreeMap<u64, u8>, AttestationReport)>,
        next_ck: u64,
        restored: Arc<Mutex<Vec<u64>>>,
    }

    impl MockReversibleMachine {
        fn notify(&mut self, address_space: u32) {
            if self.version == IrpbVersion::V9 {
                self.pending.events.push(MappingEvent {
                    epoch: Epoch(1),
                    change: MappingChange::DirtyRegion(DirtyRegion {
                        address_space, span: AddrSpan { start: 0, len: 1 }, backing_incarnation_id: None,
                    }),
                });
            }
        }
    }

    impl ObservableMachine for MockReversibleMachine {
        fn contract(&self) -> &ImageContract { &self.contract }
        fn irpb_version(&self) -> IrpbVersion { self.version }
        fn attestation(&self) -> AttestationReport { self.attestation.clone() }
        fn snapshot(&mut self, query: &StateQuery) -> std::result::Result<PartialState, RuntimeError> {
            self.drains_since_snapshot = 0;
            self.notify(SNAPSHOT);
            let mut mem = ir_protocol::MemoryMap::default();
            for q in &query.mem_spans {
                match q {
                    MemSpanQuery::Absolute(span) => {
                        let bytes: Vec<u8> = (span.start..span.start + span.len)
                            .map(|a| self.mem.get(&a).copied().unwrap_or(0))
                            .collect();
                        mem.insert(span.start, bytes, true)?;
                    }
                    MemSpanQuery::RegRelative { .. } | MemSpanQuery::PointerChase { .. } => {}
                }
            }
            Ok(PartialState {
                location: TargetAddr::Module(Coord { context: 0, addr: self.entry_pc }),
                chase_ends: Vec::new(),
                epoch: Epoch(1),
                regs: BTreeMap::new(),
                mem,
            })
        }
        fn install(&mut self, _spec: ProbeSpec) -> std::result::Result<ProbeId, RuntimeError> {
            Ok(ProbeId(1))
        }
        fn remove(&mut self, _id: ProbeId) -> std::result::Result<(), RuntimeError> { Ok(()) }
        fn run(&mut self, _until: RunUntil) -> std::result::Result<StopReport, RuntimeError> {
            Ok(StopReport {
                location: TargetAddr::Module(Coord { context: 0, addr: self.entry_pc }),
                epoch: Epoch(1),
                reason: StopReason::StepLimit,
                steps: 0,
                events_truncated: false,
            })
        }
        fn drain_events(&mut self) -> std::result::Result<Vec<RuntimeEvent>, RuntimeError> {
            self.drains_since_snapshot += 1;
            self.notify(LEGACY_DRAIN);
            Ok(Vec::new())
        }
        fn drain_mappings(&mut self) -> Result<MappingBatch, RuntimeError> {
            let events = std::mem::take(&mut self.pending.events);
            let first_sequence = self.pending.first_sequence;
            self.pending.first_sequence += events.len() as u64;
            Ok(MappingBatch { first_sequence, coverage: self.pending.coverage, events })
        }
    }

    impl MutableMachine for MockReversibleMachine {
        fn apply(&mut self, delta: &StateDelta) -> std::result::Result<(), RuntimeError> {
            self.notify(APPLY);
            for (addr, bytes) in &delta.mem {
                for (off, &b) in bytes.iter().enumerate() {
                    self.mem.insert(*addr + off as u64, b);
                }
            }
            if !delta.mem.is_empty() {
                let next_gen = CodeGeneration(self.attestation.code_generation.0 + 1);
                self.attestation = make_diverged_attestation(
                    &self.attestation,
                    next_gen,
                    "mock patch applied".into(),
                );
            }
            Ok(())
        }
    }

    impl ReversibleMachine for MockReversibleMachine {
        fn checkpoint(&mut self) -> std::result::Result<CheckpointId, RuntimeError> {
            let id = self.next_ck;
            self.next_ck += 1;
            self.checkpoints
                .insert(id, (self.mem.clone(), self.attestation.clone()));
            Ok(CheckpointId(id))
        }
        fn restore(&mut self, id: CheckpointId) -> std::result::Result<(), RuntimeError> {
            if self.version == IrpbVersion::V8 {
                assert_eq!(self.drains_since_snapshot, 2, "v8 SDK and transport both drain before restore");
            }
            self.notify(RESTORE);
            let (mem, att) = self
                .checkpoints
                .get(&id.0)
                .cloned()
                .ok_or_else(|| RuntimeError::Trace(format!("missing ck {}", id.0)))?;
            self.mem = mem;
            self.attestation = att;
            self.restored.lock().expect("lock").push(id.0);
            Ok(())
        }
        fn release_checkpoint(&mut self, id: CheckpointId) -> std::result::Result<(), RuntimeError> {
            self.checkpoints.remove(&id.0);
            Ok(())
        }
    }

    let program = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let base_digest = program.digest().to_owned();
    let entry_pc = match program.image().bytes() {
        ImageBytes::Elf(e) => e.entry.pc,
        ImageBytes::Pe(_) | ImageBytes::N64(_) | ImageBytes::Gba { .. } => {
            panic!("expected ELF")
        }
    };
    let orig_byte = program
        .image()
        .locate(entry_pc)
        .expect("entry byte")
        .1
        .bytes[0];
    let repl_byte = if orig_byte == 0x90 { 0xc3 } else { 0x90 };
    let patches = PatchSet::from_edits(vec![
        ir_image::PatchEdit::new(entry_pc, vec![orig_byte], vec![repl_byte], Some("mock".into()))
            .expect("edit"),
    ])
    .expect("patchset");
    let revision = program.apply_patch(patches.clone()).expect("apply patch");

    let mut session = synthetic_session();
    let contract = session.journal.contract().clone();
    let mut initial_mem = BTreeMap::new();
    for (start, bytes) in base_exec_slices(program.image()) {
        for (off, &b) in bytes.iter().enumerate() {
            initial_mem.insert(start + off as u64, b);
        }
    }
    let restored = Arc::new(Mutex::new(Vec::new()));
    let restored_srv = Arc::clone(&restored);
    let (client_stream, server_stream) = UnixStream::pair().expect("socket pair");
    let srv_att = AttestationReport::verified_interval(64);
    let server_thread = thread::spawn(move || {
        let mut machine = MockReversibleMachine {
            version,
            pending: MappingBatch { first_sequence: 1, coverage: CoverageKind::JournalObserved, events: vec![] },
            drains_since_snapshot: 0,
            contract,
            attestation: srv_att,
            entry_pc,
            mem: initial_mem,
            checkpoints: BTreeMap::new(),
            next_ck: 1,
            restored: restored_srv,
        };
        let reader = BufReader::new(server_stream.try_clone().expect("clone server"));
        let writer = BufWriter::new(server_stream);
        let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("caps");
        let _ = serve(reader, writer, &mut machine, caps);
    });

    let expected = session.journal.contract().clone();
    let deadline = Instant::now() + Duration::from_secs(5);
    session.process = Some(
        AdapterProcess::from_mock_machine(client_stream, deadline, &expected)
            .expect("connect mock RPC"),
    );

    let ck = session.checkpoint().expect("mock checkpoint");
    // Seed a verified event before patch mutation so we confirm permanent refusal after restore.
    session
        .journal
        .append(vec![hit_event(entry_pc)], None, Completeness::Complete, None)
        .expect("verified segment");
    let base_branch = session.cursor().branch;
    let check_branch = |session: &mut Session<Elf64, Gdb>, expected: &[u32]| {
        let at = session.cursor();
        let mappings = session.mapping_journal().expect("drain new branch");
        assert_eq!(mappings.cursor(), at);
        assert_eq!(mappings.coverage(), CoverageKind::JournalObserved);
        assert_eq!(mappings.dirty_regions().map(|(_, d)| d.address_space).collect::<Vec<_>>(), expected);
    };

    // Drive the real public `Session::apply_revision` path end-to-end.
    let mut_outcome = session.apply_revision(&revision).expect("public apply_revision");
    assert!(
        matches!(mut_outcome, MutationOutcome::Applied { .. }),
        "expected Applied apply_revision outcome: {mut_outcome:?}"
    );
    assert_eq!(session.effective_digest(), revision.effective_digest());
    assert_ne!(session.effective_digest(), base_digest);
    if version == IrpbVersion::V9 {
        // The mapping query itself causes the final legacy drain.
        check_branch(&mut session, &[APPLY, LEGACY_DRAIN]);
    }
    let read_byte = |sess: &mut Session<Elf64, Gdb>| -> u8 {
        let snap = sess
            .inspect(StateQuery {
                regs: Vec::new(),
                mem_spans: vec![MemSpanQuery::Absolute(
                    AddrSpan::new(entry_pc, 1).expect("1-byte span"),
                )],
            })
            .expect("inspect entry byte");
        snap.snapshot
            .mem
            .segments()
            .find_map(|(start, seg)| {
                let off = usize::try_from(entry_pc.checked_sub(start)?).ok()?;
                seg.bytes.get(off).copied()
            })
            .expect("entry byte present in snapshot")
    };
    assert_eq!(read_byte(&mut session), repl_byte);

    // Restore through mock RPC + journal publication + atomic image rebuild.
    let (restored_branch, _seq) = session.restore(&ck).expect("mock restore");
    assert_ne!(restored_branch, base_branch);
    assert_eq!(*restored.lock().expect("lock"), vec![ck.id.0]);
    if version == IrpbVersion::V9 {
        check_branch(&mut session, &[RESTORE, LEGACY_DRAIN]);
    }
    assert_eq!(session.active_revision(), RevisionId::BASE);
    assert!(session.active_patches().is_empty());
    assert_eq!(session.effective_digest(), base_digest);
    // Confirm backend memory itself was restored over RPC, not just session metadata.
    assert_eq!(read_byte(&mut session), orig_byte);
    // Code generation stays monotonic so prior-branch observations stay refused.
    let code_gen = session.code_generation();
    assert!(code_gen.0 >= 1, "expected mutated code generation >= 1, got {code_gen:?}");
    assert_eq!(
        session
            .observations(SelectionRequest {
                branch: Some(base_branch),
                ..SelectionRequest::default()
            })
            .err(),
        Some(EvidenceError::CodeGenerationMutated(code_gen))
    );

    if version == IrpbVersion::V9 {
        // Matching live bytes produce a metadata-only fork after preflight.
        session.write_memory(entry_pc, vec![repl_byte]).expect("raw patch");
        let transition = session.apply_revision_transition(
            revision.revision_id(), &patches, revision.base_digest(), program.image().load_base(),
            Some(RevisionId::BASE), crate::live::TransitionBaseline::ObservedLive,
        ).expect("adopt existing patch");
        assert!(matches!(transition, MutationOutcome::MetadataOnly { .. }));
        check_branch(&mut session, &[LEGACY_DRAIN]);
    }

    drop(session.process.take());
    server_thread.join().expect("join mock server");
}
