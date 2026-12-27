//! Cross-surface soundness regressions.
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
};

use ir_analysis::Pc;
use ir_index::{Header, Index, PublishedSummary};
use serde_json::{Value, json};

use support::eval_elf;

#[path = "index_support/mod.rs"]
mod support;
use support::Build;

use ir_sdk::{
    ByteLen, Elf64, Program, ReportFormat, X86Reg,
    index::{
        open_index,
        overlay::{
            self, ConflictPolicy, EditOp, Overlay, OverlayProvenance, Revision, Stamped,
            StructField,
        },
    },
};
use ir_workbench::workspace::tx;

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        for n in 0.. {
            let path = parent.join(format!("custom-ir-relocated-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => panic!("temporary directory: {e}"),
            }
        }
        unreachable!()
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn path_text(path: &Path) -> &str {
    path.to_str().expect("UTF-8 path")
}

#[test]
fn set_struct_validates_layout_before_journaling_and_respects_revision()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = TempDir::new();
    let path = dir.join("overlay.json");
    let image = Program::<Elf64>::from_elf_bytes(eval_elf::image())?;
    Overlay::new(image.digest())?.write_atomic(&path)?;
    let saved = fs::read(&path)?;
    let field = |offset, width, name: &str| StructField {
        offset,
        width,
        name: name.into(),
        type_hint: None,
        enum_ref: None,
        comment: None,
        provenance: OverlayProvenance::Analyst,
    };
    let mut high = field(8, 64, "payload");
    high.type_hint = Some("net::Header*".into());
    let low = field(0, 32, "kind");
    let packet = |size, fields| {
        Ok::<_, ir_sdk::SdkError>(EditOp::SetStruct {
            name: "Packet".into(),
            def: overlay::analyst_layout(size, fields)?,
        })
    };
    let op = packet(Some(16), vec![high.clone(), low.clone()])?;
    let ops = std::slice::from_ref(&op);
    let rev = Some(Revision(0));
    let policy = ConflictPolicy::Replace;
    assert!(tx::preview(&path, image.digest(), None, rev, policy, ops)?.overlay_changed);
    assert_eq!(fs::read(&path)?, saved);
    let edit = |revision, policy, ops: &[EditOp]| {
        tx::commit(&path, image.digest(), None, revision, policy, ops)
    };
    let applied = edit(rev, policy, ops)?;
    assert!(applied.changed);
    let committed = Overlay::read(&path)?;
    let def = &committed.structs["Packet"];
    let size = def.size.as_ref().expect("explicit size");
    assert_eq!(
        (size.value, size.provenance),
        (16, OverlayProvenance::Analyst)
    );
    assert_eq!(def.fields.len(), 2);
    assert_eq!(
        (
            def.fields[0].name.as_str(),
            def.fields[0].width,
            def.fields[0].offset
        ),
        ("kind", 32, 0)
    );
    assert_eq!(def.fields[1].type_hint.as_deref(), Some("net::Header*"));
    assert_eq!(def.fields[1].offset, 8);
    assert_eq!(def.fields[1].provenance, OverlayProvenance::Analyst);
    let saved = fs::read(&path).expect("committed bytes");

    assert!(!edit(None, policy, &[packet(Some(16), vec![low, high])?])?.changed);
    for invalid in [
        vec![],
        vec![field(-1, 8, "x")],
        vec![field(0, 0, "x")],
        vec![field(0, 7, "x")],
        vec![field(i64::MAX, 8, "x")],
        vec![field(0, 8, " ")],
        vec![field(1, 32, "x")],
        vec![field(1, 8, "x"), field(1, 8, "y")],
        vec![field(0, 8, "x"), field(1, 8, "x")],
    ] {
        assert!(packet(Some(4), invalid).is_err());
    }
    assert!(packet(Some(0), vec![field(0, 8, "x")]).is_err());
    let op = packet(None, vec![field(0, 8, "a"), field(1, 8, "b")])?;
    let ops = std::slice::from_ref(&op);
    assert!(edit(rev, policy, ops).is_err());
    assert!(edit(None, ConflictPolicy::Fail, ops).is_err());
    assert_eq!(fs::read(&path)?, saved);
    let next = edit(Some(applied.revision), policy, ops)?;
    assert!(Overlay::read(&path)?.structs["Packet"].size.is_none());
    tx::undo(&path, Some(next.revision))?;
    assert_eq!(&Overlay::read(&path)?.structs["Packet"], def);
    Ok(())
}

#[test]
fn evaluated_annotations_round_trip_without_becoming_proof_premises()
-> Result<(), Box<dyn std::error::Error>> {
    use ir_index::overlay::{HYPOTHESES_VERSION, HypothesisRecord, HypothesisStatus, stores};
    let dir = TempDir::new();
    let elf = dir.join("round-trip.elf");
    let archive = dir.join("round-trip.index");
    let sidecar = dir.join("overlay.json");
    let hypotheses = dir.join("hypotheses.json");

    fs::write(&elf, eval_elf::image())?;
    let p = Program::<Elf64>::open_elf(&elf)?;
    let artifact = Build::elf(&elf, &archive).run();
    let get = |name: &str| {
        artifact
            .functions
            .iter()
            .find(|f| f.name == name)
            .expect("caller")
    };
    let f = p.function_by_name("decrypt")?;
    let mut ov = Overlay::new(p.digest())?;
    ov.image_base = Some(p.image().load_base());
    ov.write_atomic(&sidecar)?;
    let mut edits = Vec::new();
    for (name, addr, len, xor) in [
        ("first_caller", 0x402000, 6, 0x5a),
        ("second_caller", 0x402020, 8, 0x31),
    ] {
        let ev = f
            .eval()
            .reg_u64(X86Reg::RDI, addr)?
            .reg_u64(X86Reg::RSI, len)?
            .reg_u64(X86Reg::RDX, xor)?
            .buffer(X86Reg::RCX, ByteLen::new(len as usize))?
            .run()?;
        let bytes = &ev.buffers["rcx"].bytes;
        let decoded = std::str::from_utf8(bytes)?
            .trim_end_matches('\0')
            .to_string();
        let caller = get(name);
        let key = overlay::site_key(
            caller.entry,
            caller
                .joined()
                .calls
                .iter()
                .find(|e| e.target == get("decrypt").entry)
                .ok_or("call")?
                .source,
        )
        .to_string();
        let note = overlay::SiteNote {
            decoded_string: Some(decoded),
            evaluated_provenance: Some(OverlayProvenance::EvaluatedConstant),
            ..Default::default()
        };
        if name == "first_caller" {
            let pc = get("decrypt").entry;
            edits.push(EditOp::SetSiteNote {
                key: overlay::site_key(pc, pc).to_string(),
                note: note.clone(),
            });
        }
        edits.push(EditOp::SetSiteNote { key, note });
    }
    let proposal = overlay::c_header(
        "struct Face { unsigned tag; uint8_t bytes[12]; };",
        overlay::Abi::Sysv,
    )?;
    assert!(Overlay::read(&sidecar)?.structs.is_empty());
    edits.extend(proposal.edits);
    tx::commit(
        &sidecar,
        p.digest(),
        ov.image_base,
        None,
        ConflictPolicy::Fail,
        &edits,
    )?;
    let mut ov = Overlay::read(&sidecar)?;
    let query = |flag: &str, s: &str| -> Result<String, Box<dyn std::error::Error>> {
        let mut session = open_index(&archive)?;
        let mut out = Vec::new();
        session.query_with_presentation(
            flag,
            Some(s),
            &mut out,
            ir_index::QueryPresentation {
                overlay: Some(&ov),
                ..Default::default()
            },
        )?;
        Ok(String::from_utf8(out)?)
    };
    let result = query("--function", "decrypt")?;
    assert!(
        result.contains("[overlay:evaluated-constant]") && result.contains("Alpha"),
        "{result}"
    );
    assert!(query("--call-sites", "decrypt")?.contains("second!"));
    let layout = query("--global-struct", "Face")?;
    assert!(
        layout.contains("struct Face (16 bytes) [overlay:imported]")
            && layout.contains("bv96 bytes [overlay:imported]"),
        "{layout}"
    );
    assert!(!query("--global-struct", "0xface")?.contains("struct Face"));
    let bad = Overlay::new(&"0".repeat(40))?;
    let id = ir_workbench::workspace::Identity::index(&artifact.header);
    assert!(id.check_overlay(&bad).is_err());
    for raw in [
        "evaluated-constant",
        "evaluated_constant",
        "EvaluatedConstant",
    ] {
        let matches = overlay::search(
            &ov,
            overlay::Search {
                kind: Some("site"),
                pattern: Some("alpha"),
                provenance: Some(overlay::parse_provenance(raw)?),
                ..Default::default()
            },
        );
        assert_eq!(matches.matches[0].provenance, "evaluated-constant");
        assert_eq!(matches.matches[0].field, "decoded_string");
    }
    assert!(overlay::parse_provenance("bogus").is_err());
    ov.enums.insert(
        "State".into(),
        overlay::EnumDef {
            width: 32,
            bitflags: false,
            members: [(0, Stamped::new("OK".into(), OverlayProvenance::Analyst))].into(),
        },
    );
    let state = |provenance| {
        overlay::search(
            &ov,
            overlay::Search {
                kind: Some("enum"),
                pattern: Some("state"),
                provenance,
                ..Default::default()
            },
        )
    };
    assert_eq!(state(Some(OverlayProvenance::Analyst)).total_matches, 0);
    assert_eq!(state(None).matches[0].provenance, "unstamped");
    ov.site_notes
        .values_mut()
        .next()
        .ok_or("missing note")?
        .comment = Some(Stamped::new(
        "a\u{202e}b".into(),
        OverlayProvenance::Analyst,
    ));
    let mut text = Vec::new();
    overlay::search(&ov, overlay::Search::default()).write_text(&mut text)?;
    let text = String::from_utf8(text)?;
    assert!(
        !text.contains('\u{202e}')
            && text.contains("\\u{202e}")
            && text.contains("presentation-only")
            && text.contains("evaluated-constant"),
        "{text}"
    );
    let plain = support::query(&archive, "--function", Some("first_caller"));
    let mut overlay = Overlay::new(p.digest())?;
    overlay
        .write_atomic(&hypotheses)
        .expect("publish hypotheses overlay");
    let hyp_path = stores::hypotheses_path(&hypotheses);
    stores::write_hypotheses_atomic(
        &hyp_path,
        &[HypothesisRecord {
            format_version: HYPOTHESES_VERSION,
            id: "fake-effects".into(),
            entry: "0x401000".into(),
            kind: "effects".into(),
            entry_mode_unknown: false,
            claim: json!({"unknown_call":false,"must_return":true}),
            evidence_refs: Vec::new(),
            legacy_status: Some(HypothesisStatus::DeclaredContract),
            provenance: OverlayProvenance::Analyst,
            notes: None,
        }],
    )
    .expect("publish hypotheses store");

    let loaded = Overlay::read(&hypotheses)?;
    let mut session = open_index(&archive)?;
    let mut out = Vec::new();
    session.query_with_presentation(
        "--function",
        Some("first_caller"),
        &mut out,
        ir_index::QueryPresentation {
            overlay: Some(&loaded),
            ..Default::default()
        },
    )?;
    assert_eq!(plain, String::from_utf8(out)?);
    Ok(())
}
#[test]
fn why_machine_return_keeps_frontier_without_fallback_and_escapes_receiver() {
    use ir_index::{Completeness, FlowLoss, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let (path, trace) = (dir.join("return.index"), dir.join("return.trace"));
    let sha = "a".repeat(40);
    let entry = Pc(0, 0x1000);
    let pc = Pc(0, 0x1010);
    let kind = SiteKind::IndirectJump;
    let receiver = "entry:r1\n    value-flow-open kind=fake";
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "x86",
                "sysv",
                Default::default(),
            ),
            ..Default::default()
        },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture.edit_identity().name = "returning".into();
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = 2;
            fixture.edit_local().machine_returns = 1;
            fixture.edit_local().machine_return_sites = vec![pc];
            *fixture.edit_diagnostics() = vec![format!(
                "return-site-encoding {pc} return-reject escaping_return_slot"
            )];
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                block: Some(0),
                source: Some(pc),
                kind,
                origin: SiteOrigin::Unclassified,
                completeness: Completeness::Open,
                location: None,
                reason: None,
                targets: vec![],
                evidence: Default::default(),
            }]);
            fixture.edit_joined().flow_losses = vec![FlowLoss {
                source: Some(pc),
                block: Some(0),
                kind,
                owner: entry,
                at_block: Some(0),
                instruction: None,
                blocker: ir_analysis::codeptr::flow::Blocker::UnresolvedReceiver,
                coordinate: None,
                receiver: Some(receiver.parse().expect("valid receiver")),
                field: None,
                publications: 0,
                callee: None,
                store: None,
                stack_interval: None,
                budget: None,
            }];
            fixture
        }],
        ..Default::default()
    };
    index
        .write(File::create(&path).expect("fixture index"))
        .expect("write fixture");
    fs::write(
        &trace,
        json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
            {"kind":"edge","src_rva":pc.1,"dst_rva":0x1050,"edge_kind":"indirect_jump","count":1}
        ]})
        .to_string(),
    )
    .expect("return trace");
    let (path, trace) = (path_text(&path), path_text(&trace));

    let mut out = Vec::new();
    open_index(path)
        .expect("index")
        .query_with_presentation(
            "--open-breakdown",
            None,
            &mut out,
            ir_index::QueryPresentation {
                by_loss: true,
                ..Default::default()
            },
        )
        .expect("query");
    for text in [
        support::query(path, "--function", Some("returning")),
        String::from_utf8(out).expect("breakdown"),
    ] {
        assert!(
            text.contains(r#"receiver="entry:r1\n    value-flow-open kind=fake""#)
                && !text.contains(receiver),
            "{text}"
        );
    }

    for witness in [None, Some(Path::new(trace))] {
        let render = |format| {
            let mut session = open_index(path).expect("index");
            let bound = witness.map(|p| {
                ir_sdk::index::trace::load_trace(
                    session.report_snapshot().expect("snapshot"),
                    p,
                    Some(0),
                )
                .expect("bind explicit static base")
            });
            let why = ir_sdk::index::why::indexed(
                &mut session,
                None,
                "0x1010",
                bound.as_ref(),
                ir_sdk::index::why::TraceDetail::Observations,
            )
            .expect("why");
            let mut out = Vec::new();
            ir_sdk::index::why::write(&mut out, why, format, Some(&session)).expect("render");
            String::from_utf8(out).expect("UTF-8")
        };
        let text = render(ReportFormat::Text);
        assert!(
            text.contains("machine_return")
                && text.contains("Frontier:")
                && !text.contains("Required:"),
            "{text}"
        );

        let report: Value = serde_json::from_str(&render(ReportFormat::Json)).expect("JSON");
        let row = &report["observations"][0];
        assert!(row["missing_premise"].is_null(), "{row}");
        assert_eq!(row["frontier"]["receiver"], receiver);
        if witness.is_some() {
            assert_eq!(row["trace_consistency"], "open");
        }
    }
}
