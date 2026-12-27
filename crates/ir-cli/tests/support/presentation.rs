use super::*;
use ir_index::{
    Header, PublishedSummary, WorkspaceSession,
    overlay::{LocalAnchor, Overlay, OverlayProvenance, SiteNote, Stamped},
};
use ir_workbench::workspace::{
    Identity,
    tx::{self, ConflictPolicy, EditOp, Revision},
};

fn decoded_note(path: &str, value: &str) {
    let overlay = Overlay::read(path.as_ref()).expect("presentation fixture");
    let note = SiteNote {
        decoded_string: Some(value.into()),
        evaluated_provenance: Some(OverlayProvenance::Agent),
        ..Default::default()
    };
    tx::commit(
        path.as_ref(),
        &overlay.image_sha1,
        overlay.image_base,
        Some(Revision(overlay.revision)),
        ConflictPolicy::Replace,
        &[EditOp::SetSiteNote {
            key: "0x4010c0@0x4010c0".into(),
            note,
        }],
    )
    .expect("presentation fixture");
}

#[test]
fn presentation_is_opt_in_bound_and_separate_from_formal_authority() {
    let dir = TempDir::new();
    let elf = dir.join("presentation.elf");
    let archive = dir.join("presentation.index");
    let sidecar = dir.join("overlay.json");
    let (elf, archive, sidecar) = (path_text(&elf), path_text(&archive), path_text(&sidecar));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let bytes = fs::read(archive).expect("index bytes");
    cli_output(&["overlay", "init", "--elf", elf, "--output", sidecar]);
    cli_output(&[
        "overlay",
        "set-fn",
        "--overlay",
        sidecar,
        "--entry",
        "0x4010c0",
        "--name",
        "decoded_name",
        "--param",
        "rdi=encoded",
    ]);
    cli_output(&[
        "overlay",
        "set-struct",
        "--overlay",
        sidecar,
        "--name",
        "Example",
        "--size",
        "8",
        "--field",
        "4:32:payload",
        "--field",
        "0:32:kind",
    ]);
    decoded_note(sidecar, "café");
    let find = cli_output(&[
        "query",
        archive,
        "--overlay",
        sidecar,
        "--find",
        "decoded_name",
    ]);
    assert!(find.contains("decrypt"), "{find}");
    let listing = cli_output(&[
        "inspect",
        "--elf",
        elf,
        "--symbol",
        "decrypt",
        "--overlay",
        sidecar,
        "--index",
        archive,
        "--format",
        "pseudo",
        "--pseudo-strict",
        "--root-only",
    ]);
    for needle in [
        "fn decoded_name(",
        "encoded",
        "café",
        "struct Example",
        "payload",
    ] {
        assert!(listing.contains(needle), "{listing}");
    }
    let path = std::path::Path::new(sidecar);
    let read = || Overlay::read(path).expect("presentation fixture");
    let ov = read();
    let proposal = ir_index::overlay::AssumptionProposal {
        format_version: ir_index::overlay::ASSUMPTIONS_VERSION,
        id: "hyp-1".into(),
        entry: Some("0x4010c0".into()),
        statement: "r0 != 0".into(),
        rationale: Some("observed in trace".into()),
        provenance: OverlayProvenance::ObservedHypothesis,
    };
    tx::commit(
        path,
        &ov.image_sha1,
        ov.image_base,
        Some(Revision(ov.revision)),
        ConflictPolicy::Replace,
        &[EditOp::UpsertAssumption { proposal }],
    )
    .expect("presentation fixture");
    let assumptions = tx::read_assumptions_consistent_shared(path).expect("presentation fixture");
    assert_eq!(assumptions[0].id, "hyp-1");
    assert_eq!(
        assumptions[0].provenance,
        OverlayProvenance::ObservedHypothesis
    );
    let before = read();
    let dry = cli_output(&[
        "overlay",
        "delete-struct",
        "--overlay",
        sidecar,
        "--name",
        "Example",
        "--dry-run",
    ]);
    assert!(dry.contains("revision"));
    assert_eq!(read().revision, before.revision);
    assert!(read().structs.contains_key("Example"));
    assert!(
        tx::preview_with_placement(
            path,
            &ov.image_sha1,
            tx::PlacementExpectation::Base(1234),
            None,
            ConflictPolicy::Replace,
            &[EditOp::DeleteStruct {
                name: "Example".into()
            }]
        )
        .is_err()
    );
    cli_output(&[
        "overlay",
        "set-global",
        "--overlay",
        sidecar,
        "--revision",
        &before.revision.to_string(),
        "--addr",
        "0x403000",
        "--name",
        "g0",
    ]);
    let rev = read().revision;
    cli_output(&[
        "overlay",
        "set-global",
        "--overlay",
        sidecar,
        "--addr",
        "0x403008",
        "--name",
        "outside",
    ]);
    assert!(tx::undo(path, Some(Revision(rev))).is_err());
    assert_eq!(fs::read(archive).expect("unchanged index"), bytes);
}

#[test]
fn annotate_persists_typed_locals_checks_anchors_and_rejects_ambiguous_keys() {
    let dir = TempDir::new();
    let elf = dir.join("locals.elf");
    let path = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let sidecar = path_text(&path);
    cli_output(&[
        "overlay",
        "init",
        "--elf",
        path_text(&elf),
        "--output",
        sidecar,
    ]);
    cli_output(&[
        "overlay",
        "set-fn",
        "--overlay",
        sidecar,
        "--entry",
        "0x4010c0",
        "--abi-local",
        "rdi=ptr",
        "--frame-local",
        "-16:32=word",
    ]);
    let read = || Overlay::read(&path).expect("overlay");
    let first = read();
    let note = &first.functions["0x4010c0"];
    assert_eq!(note.locals.len(), 2);
    assert!(
        matches!(note.locals[0].anchor, LocalAnchor::Frame(f) if f.entry_sp_offset == -16 && f.width_bits == 32)
    );
    cli_output(&[
        "overlay",
        "set-global",
        "--overlay",
        sidecar,
        "--addr",
        "0x403000",
        "--type",
        "Packet",
    ]);
    assert_eq!(
        read().globals["0x403000"]
            .type_hint
            .as_ref()
            .expect("ty")
            .provenance,
        OverlayProvenance::Analyst
    );
    for invalid in ["-16:0=z", "-16:7=z"] {
        assert!(
            !eval_elf::invoke(&[
                "overlay",
                "set-fn",
                "--overlay",
                sidecar,
                "--entry",
                "0x4010c0",
                "--frame-local",
                invalid
            ])
            .status
            .success()
        );
    }
    cli_output(&["overlay", "undo", "--overlay", sidecar]);
    assert!(read().globals.is_empty());
}

#[test]
fn annotate_binds_base_and_handles_n64_and_mips_contexts() {
    let dir = TempDir::new();
    let elf = dir.join("pie.elf");
    let overlay = dir.join("overlay.json");
    let mut image = eval_elf::image();
    image[16..18].copy_from_slice(&3u16.to_le_bytes());
    fs::write(&elf, image).expect("PIE");
    let (elf_s, ov_s) = (path_text(&elf), path_text(&overlay));
    cli_output(&[
        "overlay", "init", "--elf", elf_s, "--base", "0x100000", "--output", ov_s,
    ]);
    cli_output(&[
        "overlay",
        "set-global",
        "--overlay",
        ov_s,
        "--addr",
        "0x503000",
        "--name",
        "data",
    ]);
    let bad_base = eval_elf::invoke(&[
        "inspect",
        "--elf",
        elf_s,
        "--base",
        "0x200000",
        "--symbol",
        "decrypt",
        "--overlay",
        ov_s,
        "--format",
        "pseudo",
    ]);
    assert!(
        !bad_base.status.success()
            && String::from_utf8_lossy(&bad_base.stderr).contains("overlay image_base mismatch")
    );
    let idx_orig = dir.join("original.index");
    let idx_rebased = dir.join("rebased.index");
    for (path, base) in [(&idx_orig, "0x100000"), (&idx_rebased, "0x200000")] {
        let snapshot = Index {
            header: Header {
                semantic_contract: ir_index::SemanticContract::new(
                    &"a".repeat(40),
                    "x86",
                    "win64",
                    ir_index::ImagePlacement::Pe32Plus {
                        load_base: u64::from_str_radix(base.trim_start_matches("0x"), 16)
                            .expect("fixture base"),
                        loader: ir_index::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
                    },
                ),
                contracts: vec![format!("Windows x86-64 PE32+ at base {base}: fixture")],
            },
            ..Default::default()
        };
        snapshot
            .write(fs::File::create(path).expect("index"))
            .expect("write index");
    }
    let mut notes = Overlay::new(&"a".repeat(40)).expect("presentation fixture");
    notes.image_base = Some(0x100000);
    let bound = WorkspaceSession::open(&idx_orig).expect("presentation fixture");
    Identity::index(bound.header())
        .check_overlay(&notes)
        .expect("presentation fixture");
    let rebased = WorkspaceSession::open(&idx_rebased).expect("presentation fixture");
    assert!(
        Identity::index(rebased.header())
            .check_overlay(&notes)
            .is_err()
    );
    // N64 sign-extended keys.
    let rom = dir.join("boot.z64");
    fs::create_dir_all(dir.join("n64")).expect("n64 dir");
    let n64_ov = dir.join("n64/overlay.json");
    let mut boot = vec![0; 0x1008];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0x03e0_0008)] {
        boot[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, boot).expect("N64");
    let path = path_text(&n64_ov);
    cli_output(&[
        "overlay",
        "init",
        "--n64",
        path_text(&rom),
        "--output",
        path,
    ]);
    let key = |at| {
        format!(
            "{:#x}",
            ir_index::GuestDataAddr::resolve(&arch_common::abi::O32, at)
                .expect("presentation fixture")
                .get()
        )
    };
    let owner = key(0x80004200);
    let slot = key(0x80004204);
    cli_output(&[
        "overlay",
        "set-fn",
        "--overlay",
        path,
        "--entry",
        &owner,
        "--name",
        "bootstrap",
    ]);
    cli_output(&[
        "overlay",
        "set-global",
        "--overlay",
        path,
        "--addr",
        &slot,
        "--name",
        "constant",
    ]);
    cli_output(&[
        "overlay",
        "set-site-note",
        "--overlay",
        path,
        "--entry",
        &owner,
        "--pc",
        &slot,
        "--comment",
        "delay slot",
    ]);
    let ov = ir_index::overlay::Overlay::read(&n64_ov).expect("n64 overlay");
    assert_eq!(
        ov.functions["0xffffffff80004200"].name_str(),
        Some("bootstrap")
    );
    assert_eq!(
        ov.globals["0xffffffff80004204"].name_str(),
        Some("constant")
    );
    assert_eq!(
        ov.site_notes["0xffffffff80004200@0xffffffff80004204"].comment_str(),
        Some("delay slot")
    );
    let mips_idx = dir.join("context.index");
    let snapshot = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &"a".repeat(40),
                "mips",
                "o32",
                Default::default(),
            ),
            ..Default::default()
        },
        functions: [
            (1, 0xffff_ffff_8000_4200),
            (0, 0xffff_ffff_8000_4210),
            (1, 0xffff_ffff_8000_4210),
        ]
        .into_iter()
        .map(|(ctx, addr)| {
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = Pc(ctx, addr);
            f
        })
        .collect(),
        ..Default::default()
    };
    snapshot
        .write(fs::File::create(&mips_idx).expect("index"))
        .expect("write");
    let mut mips = WorkspaceSession::open(mips_idx).expect("presentation fixture");
    assert_eq!(
        mips.select_entry("0x80004200", None)
            .expect("presentation fixture"),
        Pc(1, 0xffff_ffff_8000_4200)
    );
    assert!(
        mips.select_entry("0x80004210", None)
            .is_err_and(|e| e.contains("ambiguous"))
    );
}

#[test]
fn local_keys_keep_the_original_digest_spelling_and_refuse_ambiguous_edits() {
    let dir = TempDir::new();
    let elf = dir.join("locals.elf");
    let path = dir.join("overlay.json");
    let batch = dir.join("edit.json");
    fs::write(&elf, eval_elf::image()).expect("presentation fixture");
    cli_output(&[
        "overlay",
        "init",
        "--elf",
        path_text(&elf),
        "--output",
        path_text(&path),
    ]);
    let update = |id: Option<&str>, name: &str| {
        let local = json!({"anchor":{"kind":"frame","entry_sp_offset":-16,"width_bits":32},"body_id":id,"name":{"value":name,"provenance":"analyst"}});
        fs::write(
            &batch,
            json!({"ops":[{"op":"set-function","key":"0x4010c0","locals":[local]}]}).to_string(),
        )
        .expect("presentation fixture");
        eval_elf::invoke(&[
            "overlay",
            "apply-batch",
            "--overlay",
            path_text(&path),
            "--batch",
            path_text(&batch),
            "--conflict",
            "replace",
        ])
    };
    assert!(update(Some("AA01"), "first").status.success());
    assert!(update(Some("aa01"), "updated").status.success());
    let after = Overlay::read(&path).expect("presentation fixture");
    let locals = &after.functions["0x4010c0"].locals;
    assert_eq!(locals.len(), 1);
    assert_eq!(locals[0].body_id.as_deref(), Some("AA01"));
    assert_eq!(locals[0].name.value, "updated");
    for body in [Some("aa01"), None] {
        let mut legacy = after.clone();
        let values = &mut legacy
            .functions
            .get_mut("0x4010c0")
            .expect("presentation fixture")
            .locals;
        if body.is_none() {
            values[0].body_id = None;
        }
        let mut duplicate = values[0].clone();
        duplicate.body_id = body.map(str::to_owned);
        duplicate.name = Stamped::new("legacy".into(), OverlayProvenance::Agent);
        values.push(duplicate);
        legacy.write_atomic(&path).expect("presentation fixture");
        let saved = fs::read(&path).expect("presentation fixture");
        let result = update(body, "bad");
        assert!(
            !result.status.success()
                && String::from_utf8_lossy(&result.stderr).contains("ambiguous"),
            "{result:?}"
        );
        assert_eq!(fs::read(&path).expect("presentation fixture"), saved);
    }
}

#[test]
fn annotate_escapes_terminal_controls_comment_terminators_and_injected_names() {
    let dir = TempDir::new();
    let elf = dir.join("escape.elf");
    let archive = dir.join("escape.index");
    let sidecar = dir.join("overlay.json");
    let (elf, archive, sidecar) = (path_text(&elf), path_text(&archive), path_text(&sidecar));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    cli_output(&["overlay", "init", "--elf", elf, "--output", sidecar]);
    decoded_note(sidecar, "café\u{1b}[2J\u{7}\u{85}*/");
    let inspect = |name| {
        cli_output(&[
            "inspect",
            "--elf",
            elf,
            "--symbol",
            name,
            "--overlay",
            sidecar,
            "--index",
            archive,
            "--format",
            "pseudo",
            "--root-only",
        ])
    };
    let safe = inspect("decrypt");
    assert!(!safe.contains(['\u{1b}', '\u{7}', '\u{85}']), "{safe}");
    assert!(safe.contains(r"café\u{1b}[2J\u{7}\u{85}* /"), "{safe}");
    let address = WorkspaceSession::open(archive)
        .expect("presentation fixture")
        .select_entry("read_frame", None)
        .expect("presentation fixture");
    cli_output(&[
        "overlay",
        "set-fn",
        "--overlay",
        sidecar,
        "--entry",
        &format!("{:#x}", address.1),
        "--name",
        "f() { injected(); } */",
    ]);
    let quoted = inspect("read_frame");
    assert!(
        quoted.contains("fn \"f() { injected(); } * /\"("),
        "{quoted}"
    );
}
