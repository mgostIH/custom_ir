use std::{fs, path::Path};

use flate2::{Compression, GzBuilder};
use ir_analysis::{Pc, project::FunctionAnnotation};

use super::*;
use crate::{CallEdge, EdgeKind, PublishedSummary, Header, ObjectName, VIA_CALL_TRUNCATED};

#[test]
fn decorated_aliases_do_not_consume_explicit_coordinates() -> Result<(), Box<dyn std::error::Error>> {
    let dir = tempfile::tempdir()?;
    let (source, cache) = (dir.path().join("archive"), dir.path().join("cache"));
    let mut index = fixture();
    index.function_aliases = vec![("entry@0x1000".into(), Pc(0,0x2000)), ("handler@8".into(), Pc(0,0x1000))];
    index.write(File::create(&source)?)?;
    WorkspaceSession::write_query_cache(&source, &cache)?;
    for mut session in [WorkspaceSession::open(&source)?, WorkspaceSession::open_with_cache(&source, &cache)?] {
        for name in ["handler@8", "entry@0x1000", "0x1000/ctx0"] {
            let mut out = Vec::new();
            session.query("--function", Some(name), &mut out)?;
            assert!(String::from_utf8(out)?.contains("entry@0x1000/ctx0"), "{name}");
        }
    }
    Ok(())
}

#[test]
fn raw_mips_global_dependencies_match_without_competing_functions() -> Result<(), Box<dyn std::error::Error>> {
    let dir = tempfile::tempdir()?;
    let (source, cache) = (dir.path().join("archive"), dir.path().join("cache"));
    let index = Index {
        header: Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40),
            "mips", arch_common::abi::O32.name, Default::default()), ..Default::default() },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().name = "writer".into();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = 1;
            fixture.edit_local().accesses = vec![crate::Access { base: 0x8000_0100, width: 32, write: true, address_bits: 64,
                site: Some((0,0)), ..Default::default() }];
            fixture.edit_local().field_deps = vec![crate::FieldDep { write: crate::FieldRef::Global(0), read: None,
                effect: crate::Mutation::Zero, amount: 0 }];
            fixture.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
            fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
            fixture
        }], ..Default::default()
    };
    index.write(File::create(&source)?)?;
    WorkspaceSession::write_query_cache(&source, &cache)?;
    let mut archive = WorkspaceSession::open(&source)?;
    let mut cached = WorkspaceSession::open_with_cache(&source, &cache)?;
    for selector in ["0x80000100", "global:0x80000100"] {
        let (mut expected, mut actual) = (Vec::new(), Vec::new());
        archive.query_json("--field-deps", Some(selector), &mut expected)?;
        cached.query_json("--field-deps", Some(selector), &mut actual)?;
        assert_eq!(serde_json::from_slice::<serde_json::Value>(&expected)?["hops"].as_array().expect("hops").len(), 1);
        assert_eq!(actual, expected, "{selector}");
    }
    Ok(())
}

fn fixture() -> Index {
    let caller = Pc(0, 0x1000);
    let callee = Pc(1, 0x2000);
    let import = Pc(0, 0x3000);
    let elf_import = Pc(0, 0x4000);
    let edge = |target, kind| CallEdge { target, kind, source: caller, reads: Some(vec![]), location: None,
        args: vec![crate::CallSiteArg { register: arch_common::abi::WIN64.args[0].0, value: crate::CallArgValue::Const { v: 0x3000 } }] };
    let mut index = Index {
        header: Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()), contracts: vec![] },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = callee;
                fixture.edit_identity().name = "?method@Scope@@YAXXZ".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_machine().effects = crate::EffectFlags { host_observer: true, arch_host_observer: true, ..Default::default() };
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = caller;
                fixture.edit_identity().name = "entry".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 3;
                fixture.edit_joined().transitive_globals = crate::GlobalFootprint { reads: vec![crate::GlobalSpan::UnknownGlobal], writes: vec![crate::GlobalSpan::UnknownGlobal] };
                *fixture.edit_delegation_truncated() = true;
                *fixture.edit_diagnostics() = vec![VIA_CALL_TRUNCATED.into()];
                fixture.edit_local().partial_types = true;
                fixture.edit_local().data_refs = vec![crate::DataRef { addr: import.1, source: Some(caller) }];
                fixture.edit_joined().calls = vec![edge(callee, EdgeKind::Direct), edge(import, EdgeKind::DirectExternal),
                    edge(elf_import, EdgeKind::DirectExternal)];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x2000);
                fixture.edit_identity().name = "shadow".into();
                fixture
            },
        ],
        objects: vec![
            ObjectName { base: import.1, size: 0, name: "fixture.dll!?draw@Widget@@YAXXZ".into(),
                provenance: Some(crate::ObjectProvenance::PeImport) },
            ObjectName { base: elf_import.1, size: 0, name: "_ZN5ElfNs6methodEv".into(),
                provenance: Some(crate::ObjectProvenance::ElfImport) },
        ],
        ..Default::default()
    };
    index.annotations.functions.push(FunctionAnnotation { address: callee, name: "human label".into() });
    index
}

#[test]
fn cache_binds_typed_semantics_not_header_prose() -> Result<(), Box<dyn std::error::Error>> {
    use crate::{ElfPlacement, ImagePlacement, PltGotModel, RelroModel};
    use serde_json::json;
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("archive");
    let cache = temp.path().join("cache");
    let mut index = fixture();
    index.header.semantic_contract.placement = ImagePlacement::Elf64 {
        mode: ElfPlacement::PositionIndependent, load_base: 0x1000,
        relro: RelroModel::NotAssumed, pltgot: PltGotModel::BoundPltMutableResolverSlots,
    };
    index.header.semantic_contract.execution_mode = index.header.semantic_contract.placement.execution_mode();
    index.header.contracts.push("Original description".into());
    index.write(fs::File::create(&source)?)?;
    WorkspaceSession::write_query_cache(&source, &cache)?;
    let bytes = fs::read(&cache)?;
    let offset = u64::from_le_bytes(bytes[12..20].try_into()?) as usize;
    let metadata_len = u64::from_le_bytes(bytes[offset..offset+8].try_into()?) as usize;
    let metadata_end = offset + 8 + metadata_len;
    let change = |path: &str, value| -> Result<(), Box<dyn std::error::Error>> {
        let mut metadata: serde_json::Value = serde_json::from_slice(&bytes[offset+8..metadata_end])?;
        if let Some(field) = metadata.pointer_mut(path) {
            *field = value;
        } else {
            let (parent, name) = path.rsplit_once('/').expect("metadata path");
            metadata.pointer_mut(parent).expect("cache metadata field")[name] = value;
        }
        let metadata = serde_json::to_vec(&metadata)?;
        let mut changed = bytes[..offset].to_vec();
        changed.extend_from_slice(&(metadata.len() as u64).to_le_bytes());
        changed.extend_from_slice(&metadata);
        changed.extend_from_slice(&bytes[metadata_end..]);
        let digest = arch_common::sha256::digest_parts([&bytes[20..52], &changed[offset..]]);
        changed[52..84].copy_from_slice(&digest);
        fs::write(&cache, changed)?;
        Ok(())
    };
    change("/header/contracts/0", json!("Reworded description"))?;
    assert_eq!(WorkspaceSession::open_with_cache(&source, &cache)?.header(), &index.header);
    for (field, value) in [
        ("sha1", json!("b".repeat(40))),
        ("isa", json!("other")),
        ("execution_mode", json!("unspecified")),
        ("abi", json!("other")),
        ("view", json!("fact_guided")),
        ("placement/mode", json!("fixed")),
        ("placement/load_base", json!(0x2000)),
        ("placement/relro", json!("protected_full_pages")),
        ("assumptions/frame", json!("strict_flat_memory")),
        ("admission/readonly_sha256", json!(vec![1; 32])),
        ("admission/eval_readonly_sha256", json!(vec![3; 32])),
        ("admission/split_views_sha256", json!(vec![4; 32])),
        ("admission/code_sha256", json!(vec![2; 32])),
        ("observation_descriptor", json!([])),
        ("assumptions/memory", json!("precise_faults")),
        ("assumptions/memory_bus", json!("generic_bus")),
        ("assumptions/assume_aligned_loads", json!(true)),
        ("assumptions/assume_default_mxcsr", json!("default_controls_at_op_sites")),
        ("assumptions/private_stack_values", json!(true)),
        ("declared", json!([{"entry":[0,4096],"sha1":"a".repeat(40)}])),
        ("proved", json!([{"entry":[0,4096],"sha1":"a".repeat(40)}])),
    ] {
        change(&format!("/header/semantic_contract/{field}"), value)?;
        let error = WorkspaceSession::open_with_cache(&source, &cache).err().expect("incompatible cache");
        let expected = match field {
            "assumptions/memory" | "assumptions/memory_bus" | "observation_descriptor" => "observation descriptor disagrees",
            _ => "header disagrees",
        };
        assert!(error.contains(expected), "{field}: {error}");
    }
    Ok(())
}

fn write_archive(path: &Path, mtime: u32) -> Vec<u8> {
    let mut gzip = GzBuilder::new().mtime(mtime).write(Vec::new(), Compression::fast());
    fixture().write(&mut gzip).expect("valid fixture index");
    let bytes = gzip.finish().expect("gzip fixture");
    fs::write(path, &bytes).expect("write fixture");
    bytes
}

fn result(query: impl FnOnce(&mut Vec<u8>) -> Result<(), String>) -> (Result<(), String>, Vec<u8>) {
    let mut out = Vec::new();
    (query(&mut out), out)
}

#[test]
fn full_and_seekable_sessions_match_archival_queries_and_errors() {
    let dir = tempfile::tempdir().expect("temporary directory");
    let source = dir.path().join("archive.ndjson.gz");
    let cache = dir.path().join("one.qidx");
    let other = dir.path().join("two.qidx");
    let bytes = write_archive(&source, 0);
    WorkspaceSession::write_query_cache(&source, &cache).expect("first build");
    WorkspaceSession::write_query_cache(&source, &other).expect("second build");
    assert_eq!(fs::read(&cache).expect("cache"), fs::read(&other).expect("other cache"));
    assert_eq!(fs::read(&source).expect("unchanged archive"), bytes);
    let archive = Index::read(BufReader::new(&bytes[..])).expect("read archive");
    let mut memory = WorkspaceSession::open(&source).expect("open archive");
    let mut seekable = WorkspaceSession::open_with_cache(&source, &cache).expect("open cache");
    for (flag, arg) in [
        ("--stats", None),
        ("--function", Some("entry")),
        ("--symbol", Some("Scope::method")),
        ("--symbol", Some("?method@Scope@@YAXXZ")),
        ("--symbol", Some("human label")),
        ("--symbol", Some("meth")),
        ("--address", Some("0x2000/ctx1")),
        ("--address", Some("human label@0x2000/ctx1")),
        ("--address", Some("0x3000")),
        ("--address", Some("0x2000")),
        ("--address", Some("0x2000/ctxoops")),
        ("--symbol", Some("missing")),
        ("--callers", Some("Scope::method")),
        ("--callees", Some("entry")),
        ("--xrefs", Some("Widget::draw")),
        ("--xrefs", Some("ElfNs::method")),
        ("--callers", Some("ElfNs::method")),
        ("--call-sites", Some("ElfNs::method")),
        ("--call-sites", Some("Widget::draw")),
        ("--symbol", Some("Widget::draw")),
        ("--symbol", Some("fixture.dll!?draw@Widget@@YAXXZ")),
        ("--symbol", Some("ElfNs::method")),
        ("--symbol", Some("_ZN5ElfNs6methodEv")),
        ("--refs-from", Some("entry")),
        ("--call-sites", Some("Scope::method")),
        ("--transitive-effects", Some("entry")),
        ("--function", Some("entry")),
    ] {
        let expected = result(|out| archive.query(flag, arg, out));
        if matches!(arg, Some("Widget::draw" | "fixture.dll!?draw@Widget@@YAXXZ" | "ElfNs::method" | "_ZN5ElfNs6methodEv")) {
            assert!(expected.0.is_ok(), "{flag} {arg:?}: {:?}", expected.0);
        }
        assert_eq!(result(|out| memory.query(flag, arg, out)), expected, "archive session {flag} {arg:?}");
        assert_eq!(result(|out| seekable.query(flag, arg, out)), expected, "seekable session {flag} {arg:?}");
    }
}

#[test]
fn session_json_rejects_text_only_queries() {
    let dir = tempfile::tempdir().expect("temporary directory");
    let source = dir.path().join("archive.ndjson.gz");
    let cache = dir.path().join("archive.qidx");
    write_archive(&source, 0);
    WorkspaceSession::write_query_cache(&source, &cache).expect("build cache");

    for mut session in [
        WorkspaceSession::open(&source).expect("open archive"),
        WorkspaceSession::open_with_cache(&source, &cache).expect("open cache"),
    ] {
        let mut out = Vec::new();
        session.query_json("--stats", None, &mut out).expect("structured census");
        let stats: serde_json::Value = serde_json::from_slice(&out).expect("stats JSON");
        assert_eq!(stats["functions"], 3);
        assert_eq!(stats["direct_calls"], 3);
        assert_eq!(stats["external_calls"], 2);
        assert_eq!(stats["partial_types"], 1);
        for (flag, arg) in [("--callers", Some("Scope::method")), ("--unknown-causes", None)] {
            let (status, out) = result(|out| session.query_json(flag, arg, out));
            assert!(status.expect_err(flag).contains("does not support JSON"), "{flag}");
            assert!(out.is_empty(), "{flag} wrote output before rejecting JSON");
        }
        for (flag, arg) in [
            ("--function", "entry"),
            ("--address", "0x2000/ctx1"),
            ("--symbol", "Scope::method"),
            ("--find", "method"),
            ("--explain-unknown", "entry"),
            ("--xrefs", "Widget::draw"),
            ("--xrefs", "ElfNs::method"),
            ("--refs-from", "entry"),
            ("--call-sites", "Scope::method"),
        ] {
            let (status, out) = result(|out| session.query_json(flag, Some(arg), out));
            let (archive_status, archived) = result(|out| WorkspaceSession::open(&source)?.query_json(flag, Some(arg), out));
            assert_eq!(status, archive_status);
            assert_eq!(out, archived);
            status.expect(flag);
            let value: serde_json::Value = serde_json::from_slice(&out).expect(flag);
            if flag == "--symbol" && arg == "Scope::method" {
                assert_eq!(value["function"]["component"]["result"]["body"]["machine"]["effects"]["arch_host_observer"], true);
            }
        }
    }
}

#[test]
fn archive_replacement_and_cache_corruption_fail_closed_at_the_read_boundary() {
    let dir = tempfile::tempdir().expect("temporary directory");
    let source = dir.path().join("archive.ndjson.gz");
    let cache = dir.path().join("cache.qidx");
    let bytes = write_archive(&source, 0);
    WorkspaceSession::write_query_cache(&source, &cache).expect("write cache");
    let valid = fs::read(&cache).expect("cache bytes");
    let reject = |expected: &str| match WorkspaceSession::open_with_cache(&source, &cache) {
        Err(error) => assert!(error.contains(expected), "{error}"),
        Ok(_) => panic!("expected {expected}"),
    };
    assert_eq!(bytes.len(), write_archive(&source, 1).len());
    reject("source SHA-256 mismatch");
    fs::write(&source, &bytes).expect("restore source");
    let mut previous_format = valid.clone();
    assert_eq!(&previous_format[..8], b"IRQIDX\x0f\0");
    previous_format[..8].copy_from_slice(b"IRQIDX\x0e\0");
    fs::write(&cache, previous_format).expect("write previous cache format");
    reject("not a supported query cache: format 14 (expected 15)");
    let previous_schema = crate::CURRENT_SCHEMA_VERSION - 1;
    let mut wrong_schema = valid.clone();
    wrong_schema[8..12].copy_from_slice(&previous_schema.to_le_bytes());
    fs::write(&cache, wrong_schema).expect("write wrong schema");
    reject(&format!("unsupported index version {previous_schema} (expected {})", crate::CURRENT_SCHEMA_VERSION));
    fs::write(&cache, &valid[..valid.len() - 1]).expect("truncate cache");
    reject("directory SHA-256 mismatch");
    let mut wrong_dir = valid.clone();
    *wrong_dir.last_mut().expect("directory byte") ^= 1;
    fs::write(&cache, wrong_dir).expect("alter directory");
    reject("directory SHA-256 mismatch");

    let mut wrong_body = valid;
    // The first body belongs to `entry`. A later query must not decode it.
    wrong_body[snapshot::PREFIX_LEN as usize] ^= 1;
    fs::write(&cache, wrong_body).expect("alter body");
    let mut session = WorkspaceSession::open_with_cache(&source, &cache).expect("open intact directory");
    let mut memory = WorkspaceSession::open(&source).expect("open archive");
    for (flag, arg) in [("--stats", None), ("--function", Some("shadow")), ("--callers", Some("Scope::method"))] {
        let expected = result(|out| memory.query(flag, arg, out));
        assert!(expected.0.is_ok());
        assert_eq!(result(|out| session.query(flag, arg, out)), expected);
    }
    let (error, output) = result(|out| session.query("--function", Some("entry"), out));
    assert!(error.expect_err("corrupted requested body").contains("body SHA-256 mismatch"));
    assert!(output.is_empty());

    let mut stale_session = WorkspaceSession::open_with_cache(&source, &cache).expect("open before archive mutation");
    write_archive(&source, 2);
    let (error, output) = result(|out| stale_session.query("--callees", Some("entry"), out));
    assert!(error.expect_err("source mutated before lazy full load").contains("source SHA-256 mismatch"));
    assert!(output.is_empty());
}

#[test]
fn previous_archive_is_rejected_by_index_and_workspace_readers() -> Result<(), Box<dyn std::error::Error>> {
    let dir = tempfile::tempdir()?;
    let source = dir.path().join("old.ndjson.gz");
    let cache = dir.path().join("cache.qidx");
    let mut json = Vec::new();
    fixture().write(&mut json)?;
    let previous_schema = crate::CURRENT_SCHEMA_VERSION - 1;
    let old = std::str::from_utf8(&json)?.replacen(
        &format!("\"version\":{}", crate::CURRENT_SCHEMA_VERSION),
        &format!("\"version\":{previous_schema}"),
        1,
    );
    let mut gzip = GzBuilder::new().write(fs::File::create(&source)?, Compression::fast());
    std::io::Write::write_all(&mut gzip, old.as_bytes())?;
    gzip.finish()?;
    let expected = format!("unsupported index version {previous_schema} (expected {})", crate::CURRENT_SCHEMA_VERSION);
    assert_eq!(Index::read(old.as_bytes()).expect_err("previous JSON"), expected);
    assert_eq!(Index::read(std::io::BufReader::new(fs::File::open(&source)?)).expect_err("previous archive"), expected);
    assert!(WorkspaceSession::open(&source).err().expect("previous session").contains(&expected));
    assert!(WorkspaceSession::write_query_cache(&source, &cache).expect_err("previous source").contains(&expected));
    Ok(())
}

#[test]
fn cache_output_cannot_replace_the_archive_or_an_existing_artifact() {
    let dir = tempfile::tempdir().expect("temporary directory");
    let source = dir.path().join("archive.ndjson.gz");
    let bytes = write_archive(&source, 0);
    let alias = dir.path().join("hardlink.qidx");
    fs::hard_link(&source, &alias).expect("hard link");
    assert!(WorkspaceSession::write_query_cache(&source, &alias).expect_err("hard link exists").contains("already exists"));
    assert_eq!(fs::read(alias).expect("unchanged alias"), bytes);
    let same_path = dir.path().join("./archive.ndjson.gz");
    assert!(WorkspaceSession::write_query_cache(&source, same_path).expect_err("archive exists").contains("already exists"));
    #[cfg(unix)]
    {
        let link = dir.path().join("symlink.qidx");
        std::os::unix::fs::symlink(&source, &link).expect("symlink");
        assert!(WorkspaceSession::write_query_cache(&source, &link).expect_err("symlink exists").contains("already exists"));
        assert_eq!(fs::read_link(link).expect("unchanged link"), source);
    }
    assert_eq!(fs::read(source).expect("unchanged archive"), bytes);
}

#[test]
fn scoped_receipts_round_trip_through_archive_and_seekable_queries() -> Result<(), Box<dyn std::error::Error>> {
    use ir_analysis::value::{RemainderBasis, RemainderClaim, RemainderEvidence, RemainderExit,
        RemainderObligations, RemainderScope, RemainderTransport, RemainderTrust, ScopedRemainder};

    let dir = tempfile::tempdir()?;
    let source = dir.path().join("archive");
    let cache = dir.path().join("archive.qidx");
    let mut index = fixture();
    index.header.contracts.push(crate::whole::PROVED_RECEIPT_CONTRACT.into());
    index.header.semantic_contract.proved.push(crate::EntryIdentity { entry: Pc(1, 0x2000), sha1: "ff".repeat(20) });
    let caller = index.functions.iter_mut().find(|row| row.name == "entry").expect("fixture caller");
    caller.edit_local().proved_receipt = true;
    for (block, evidence) in [RemainderEvidence::Drat, RemainderEvidence::Exact].into_iter().enumerate() {
        caller.edit_transfers().remainder_uses.push(crate::RemainderUse {
            block: block as u32, callee: Pc(1, 0x2000), divisor_value: None,
            claim: RemainderClaim { register: 0, divisor: 1, scoped: ScopedRemainder {
                bits: 64, scope: RemainderScope { exits: RemainderExit::NormalReturn, link_mode: None },
                basis: RemainderBasis { trust: RemainderTrust::ProvedReceipt, evidence,
                    transport: RemainderTransport::Local, depends_on_declarations: false },
                obligations: RemainderObligations::EntryDivisorAtLeast { min: 4 },
            }},
        });
    }
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let archive = Index::read(bytes.as_slice())?;
    assert_eq!(archive.version, crate::CURRENT_SCHEMA_VERSION);
    fs::write(&source, &bytes)?;
    WorkspaceSession::write_query_cache(&source, &cache)?;
    let mut cached = WorkspaceSession::open_with_cache(&source, &cache)?;
    let mut full = Vec::new();
    archive.query("--function", Some("entry"), &mut full)?;
    let mut seekable = Vec::new();
    cached.query("--function", Some("entry"), &mut seekable)?;
    assert_eq!(seekable, full);
    let rendered = String::from_utf8(seekable)?;
    assert!(rendered.contains("DRAT") && rendered.contains("exact SAT proof")
        && rendered.contains("entry divisor must be at least 4"), "{rendered}");
    Ok(())
}
