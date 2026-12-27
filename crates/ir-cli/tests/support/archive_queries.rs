use std::fs::{self, File};
use std::io::BufReader;

use ir_analysis::Pc;
use ir_index::{Header, Index, IndirectReason, PublishedSummary};
use serde_json::{Value, json};

use super::{TempDir, boot_payload, cli_output, path_text, symbol_index};
use ir_index::WorkspaceSession;
use std::process::Command;
fn binary() -> Command {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
}
fn cached(path: &str, cache: &str, flags: &[&str]) -> String {
    let output = cli_output(&[&["query", path], flags].concat());
    assert_eq!(
        cli_output(&[&["query", path, "--cache", cache], flags].concat()),
        output
    );
    output
}

#[test]
fn lifecycle_and_queries_match_between_archive_and_qidx() {
    let dir = TempDir::new();
    let archive = dir.join("thumb.index");
    let cache = dir.join("thumb.qidx");
    let (source, cache) = (path_text(&archive), path_text(&cache));
    let built = binary()
        .args([
            "inspect",
            "--fixture",
            "thumb",
            "--index-all",
            "--index-out",
            source,
        ])
        .output()
        .expect("build fixture index");
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let built_cache = binary()
        .args(["query", source, "--write-query-cache", cache])
        .output()
        .expect("build query cache");
    assert!(
        built_cache.status.success(),
        "{}",
        String::from_utf8_lossy(&built_cache.stderr)
    );
    let index =
        Index::read(BufReader::new(File::open(&archive).expect("archive"))).expect("archive index");
    let session = WorkspaceSession::open_with_cache(source, cache).expect("cache");
    assert_eq!(
        ir_index::display::contracts_sha256(&index.header).expect("archive queries fixture"),
        ir_index::display::contracts_sha256(session.header()).expect("archive queries fixture")
    );
    cached(source, cache, &["--stats"]);
    cached(
        source,
        cache,
        &["--stats", "--top-globals", "1", "--format", "json"],
    );
    let found = cached(
        source,
        cache,
        &["--find", "inspect_fixture", "--format", "json"],
    );
    let matches: Value = serde_json::from_str(&found).expect("archive queries fixture");
    let entry = matches["functions"][0]["id"]
        .as_str()
        .expect("archive queries fixture");
    let function = cached(source, cache, &["--function", entry, "--format", "json"]);
    let row: Value = serde_json::from_str(&function).expect("archive queries fixture");
    assert_eq!(row["function"]["entry"], matches["functions"][0]["entry"]);
    assert_eq!(
        function,
        cached(source, cache, &["--address", entry, "--format", "json"])
    );
    let score = cli_output(&["scorecard", source]);
    let mut session =
        WorkspaceSession::open_with_cache(source, cache).expect("archive queries fixture");
    assert_eq!(
        serde_json::to_value(session.scorecard().expect("archive queries fixture"))
            .expect("archive queries fixture"),
        serde_json::from_str::<Value>(&score).expect("archive queries fixture")
    );
}

#[test]
fn open_breakdown_and_function_listing_match_archive() {
    use ir_index::{Completeness, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let (source, cache) = (dir.join("sites.index"), dir.join("sites.qidx"));
    let entry = Pc(0, 0x1000);
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &"a".repeat(40),
                "x86",
                "sysv",
                Default::default(),
            ),
            ..Header::default()
        },
        functions: vec![{
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = entry;
            f.edit_identity().name = "dispatcher".into();
            f.edit_identity().blocks = 6;
            f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            f.edit_joined().indirect_sites = Some(
                (0..6)
                    .map(|block| IndirectRecord {
                        block: Some(block),
                        source: Some(Pc(0, entry.1 + 4 * u64::from(block))),
                        kind: SiteKind::IndirectJump,
                        origin: SiteOrigin::Unclassified,
                        completeness: Completeness::Open,
                        location: None,
                        reason: Some(IndirectReason::ResidualIndirectJump),
                        targets: Vec::new(),
                        evidence: Default::default(),
                    })
                    .collect(),
            );
            f
        }],
        ..Index::default()
    };
    index
        .write(File::create(&source).expect("fixture index"))
        .expect("write index");
    ir_index::WorkspaceSession::write_query_cache(&source, &cache).expect("write cache");
    let (source, cache) = (path_text(&source), path_text(&cache));
    for format in ["text", "json"] {
        cached(
            source,
            cache,
            &["--open-breakdown", "--all-witnesses", "--format", format],
        );
        cached(source, cache, &["--list-functions", "--format", format]);
    }
}

#[test]
fn scorecard_uses_bound_archive_and_rejects_modified_qidx_source() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    let cache = dir.join("source.qidx");
    let replacement = dir.join("replacement.index");
    let header = symbol_index(&archive, 'a', &["original"]);
    symbol_index(&replacement, 'b', &["replacement", "extra"]);
    ir_index::WorkspaceSession::write_query_cache(&archive, &cache).expect("write cache");
    let mut bound = WorkspaceSession::open_with_cache(&archive, &cache).expect("pinned");
    fs::rename(&replacement, &archive).expect("replace archive path");
    let score = serde_json::to_value(bound.scorecard().expect("archive queries fixture"))
        .expect("archive queries fixture");
    assert_eq!(score["index"]["sha1"], header.semantic_contract.sha1);
    assert_eq!(score["index"]["function_count"], 1);
    let archive2 = dir.join("tampered.index");
    let cache2 = dir.join("tampered.qidx");
    symbol_index(&archive2, 'a', &["original"]);
    ir_index::WorkspaceSession::write_query_cache(&archive2, &cache2).expect("write cache2");
    let mut tampered =
        WorkspaceSession::open_with_cache(&archive2, &cache2).expect("archive queries fixture");
    symbol_index(&archive2, 'b', &["changed in place"]);
    assert!(
        tampered
            .scorecard()
            .is_err_and(|e| e.contains("query cache source SHA-256 mismatch"))
    );
}

#[test]
fn find_symbols_double_dash_and_utf8() {
    let dir = TempDir::new();
    let archive = dir.join("unicode.index");
    symbol_index(&archive, 'c', &["with--dashes", "café"]);
    let mut bound = WorkspaceSession::open(&archive).expect("archive");
    let mut find = |pattern: &str| {
        let mut out = Vec::new();
        let request = ir_index::QueryRequest::Find {
            pattern: pattern.into(),
        }
        .validate()
        .expect("archive queries fixture");
        bound
            .execute_bound(
                &request,
                ir_index::QueryPresentation {
                    json: true,
                    ..Default::default()
                },
                &mut out,
            )
            .expect("archive queries fixture");
        serde_json::from_slice::<Value>(&out).expect("archive queries fixture")
    };
    let matches = find("--");
    assert_eq!(matches["functions"].as_array().expect("functions").len(), 1);
    assert_eq!(matches["functions"][0]["name"], "with--dashes");
    assert_eq!(find("é")["functions"][0]["name"], "café");
}

#[test]
fn bound_object_queries_resolve_project_aliases_like_cli() {
    let dir = TempDir::new();
    let (rom, project, archive) = (
        dir.join("named.z64"),
        dir.join("project"),
        dir.join("named.index"),
    );
    let bytes = boot_payload(&[0x03e0_0008, 0x2402_0007]);
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&rom, bytes).expect("ROM");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(
        project.join("manifest.json"),
        json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32"}).to_string(),
    )
    .expect("manifest");
    let entry = Pc(0, 0xffff_ffff_8000_4200);
    fs::write(
        project.join("facts/entries.jsonl"),
        format!("{}\n", json!({"address":entry,"name":"ProjectAlias"})),
    )
    .expect("aliases");
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "mips",
                "o32",
                ir_index::ImagePlacement::MappedBoot {
                    entry: entry.1,
                    memory: ir_index::BootMemory::Mutable,
                },
            ),
            ..Default::default()
        },
        functions: vec![{
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = entry;
            f.edit_identity().name = "original".into();
            f
        }],
        ..Default::default()
    };
    index
        .write(File::create(&archive).expect("archive"))
        .expect("index");
    let (path, project) = (path_text(&archive), path_text(&project));
    let cache = dir.join("aliases.qidx");
    WorkspaceSession::write_query_cache(path, &cache).expect("archive queries fixture");
    for flag in ["--layout", "--field-accesses", "--touches"] {
        for format in ["text", "json"] {
            cached(
                path,
                path_text(&cache),
                &[
                    "--project",
                    project,
                    flag,
                    "ProjectAlias",
                    "--format",
                    format,
                ],
            );
        }
    }
}

#[test]
fn query_index_field_deps_matches_cli_on_archive_and_qidx() {
    use ir_index::{
        Access, CallArgValue, CallEdge, CallSiteArg, EdgeKind, FieldGuard, FieldType, ParamField,
    };

    let dir = TempDir::new();
    let (source, cache, trace) = (
        dir.join("deps.index"),
        dir.join("deps.qidx"),
        dir.join("trace.json"),
    );
    let (path, qidx, capture) = (path_text(&source), path_text(&cache), path_text(&trace));
    let pc = |at| Pc(0, at);
    let edge = |source, target, args| CallEdge {
        source: pc(source),
        target: pc(target),
        kind: EdgeKind::Direct,
        location: None,
        reads: None,
        args,
    };
    let global = |base| Access {
        base,
        width: 16,
        address_bits: 32,
        ..Default::default()
    };
    let ptr_ty = || ir_index::PortType {
        scalar: ir_index::PortScalar::Pointer,
        ..Default::default()
    };
    let port = || ir_index::PortType {
        scalar: ir_index::PortScalar::Pointer,
        shape: Some(ir_index::ShapeRef(0)),
        ..Default::default()
    };
    let param = |write| ParamField {
        site: (1, u32::from(write)),
        register: 0,
        offset: 4,
        width: 32,
        write,
        arithmetic: Default::default(),
        source: Some(pc(if write { 0x2014 } else { 0x2010 })),
        type_hint: Some(FieldType::Ptr),
        guarded: false,
        guards: vec![FieldGuard {
            block: 0,
            register: 1,
            equal: true,
            width: 8,
            value: 7,
        }],
    };
    let digest = "a".repeat(40);
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &digest,
                "gba",
                arch_common::abi::AAPCS.name,
                ir_index::ImagePlacement::Cartridge { load_base: 0 },
            ),
            ..Default::default()
        },
        functions: vec![
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(0x2000);
                f.edit_identity().name = "SetField".into();
                f.edit_identity().blocks = 2;
                f.edit_identity().ops = 4;
                f.edit_local().inputs = vec![0, 1];
                f.edit_joined().method_slots = vec![(0x7000, 1)];
                f.edit_local().param_fields = vec![param(false), param(true)];
                f.edit_local().field_deps = vec![ir_index::FieldDep {
                    read: None,
                    write: ir_index::FieldRef::Parameter(1),
                    effect: ir_index::Mutation::ConstWrite,
                    amount: 7,
                }];
                f.edit_local().input_types = [(0, port())].into();
                f.edit_local().shapes = vec![ir_index::Shape {
                    fields: vec![ir_index::ShapeFieldGroup::Field(ir_index::ShapeField {
                        offset: 4,
                        width: 32,
                        reads: vec![ptr_ty()],
                        writes: vec![ptr_ty()],
                    })],
                    ..Default::default()
                }];
                f
            },
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(0x3000);
                f.edit_identity().name = "Handler".into();
                f.edit_identity().blocks = 2;
                f.edit_identity().ops = 2;
                f.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
                f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                f.edit_joined().calls = vec![edge(
                    0x3010,
                    0x2000,
                    vec![
                        CallSiteArg {
                            register: 0,
                            value: CallArgValue::Const { v: 0xa000 },
                        },
                        CallSiteArg {
                            register: 1,
                            value: CallArgValue::Const { v: 0x107 },
                        },
                    ],
                )];
                f
            },
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(0x6000);
                f.edit_identity().name = "Array".into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 4;
                f.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
                f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                f.edit_local().accesses = [(0, None), (40, None), (8, Some((1, 4))), (128, None)]
                    .into_iter()
                    .enumerate()
                    .map(|(i, (offset, bounds))| Access {
                        offset,
                        stride: if i == 2 { 8 } else { 88 },
                        bounds,
                        write: true,
                        field_offset: (i == 3).then_some(40),
                        site: Some((0, i as u32)),
                        ..global(0xb000)
                    })
                    .collect();
                f.edit_local().field_deps = (0..4)
                    .map(|i| ir_index::FieldDep {
                        read: None,
                        write: ir_index::FieldRef::Global(i),
                        effect: ir_index::Mutation::Zero,
                        amount: 0,
                    })
                    .collect();
                f
            },
        ],
        ..Default::default()
    };
    index
        .write(File::create(&source).expect("archive"))
        .expect("write fixture");
    cli_output(&["query", path, "--write-query-cache", qidx]);
    fs::write(
        &trace,
        json!({
            "trace_version": 2,
            "image_sha1": digest,
            "module_base": 4096,
            "records": [{
                "kind": "vptr_sample",
                "site_rva": "0x3010",
                "receiver_addr": "0x3000",
                "vptr_rva": "0x3000",
            }],
        })
        .to_string(),
    )
    .expect("trace");

    for format in ["json", "text"] {
        let compare = |flags: &[&str]| {
            let cli = cached(
                path,
                qidx,
                &[&["--trace", capture, "--format", format], flags].concat(),
            );
            if format == "json" {
                serde_json::from_str::<Value>(&cli).expect("field_deps JSON")
            } else {
                Value::Null
            }
        };
        let deps = compare(&[
            "--field-deps",
            "0x7000",
            "--offset",
            "+0x4",
            "--hops",
            "2",
            "--direction",
            "backward",
            "--effect",
            "any",
        ]);
        let bound = compare(&["--field-deps", "0xa000", "--offset", "+0x4"]);
        let array = compare(&["--field-deps", "0xb000", "--offset", "+0x28"]);
        let zero = compare(&["--field-deps", "0xb000", "--offset", "+0x28", "--hops", "0"]);
        if format == "json" {
            assert_eq!(deps["hops"][0]["effect"], "ConstWrite");
            assert_eq!(bound["hops"][0]["provenance"], "via-dispatcher");
            assert_eq!(bound["hops"][0]["call"], json!([pc(0x3000), pc(0x3010)]));
            assert_eq!(array["hops"][0]["match_kind"], "bounded_start");
            assert_eq!(array["hops"][1]["match_kind"], "structural");
            assert_eq!(array["hops"][2]["match_kind"], "structural");
            assert_eq!(array["hops"][2]["write"]["offset"], 128);
            assert_eq!(array["hops"].as_array().expect("starts").len(), 3);
            assert_eq!(
                array["possible_unbounded"][0]["match_kind"],
                "possible_unbounded"
            );
            assert_eq!(array["possible_unbounded"][0]["write"]["offset"], 0);
            assert_eq!(zero["hops"], json!([]));
            assert_eq!(zero["possible_unbounded"], json!([]));
            assert_eq!(zero["depth_truncated"], true);
        }
    }
}
