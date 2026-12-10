use std::{fs, path::Path};

use flate2::{Compression, GzBuilder};
use ir_analysis::{Pc, project::FunctionAnnotation};

use super::*;
use crate::{CallEdge, EdgeKind, FunctionSummary, Header, ObjectName, VIA_CALL_TRUNCATED};

fn fixture() -> Index {
    let caller = Pc(0, 0x1000);
    let callee = Pc(1, 0x2000);
    let import = Pc(0, 0x3000);
    let elf_import = Pc(0, 0x4000);
    let edge = |target, kind| CallEdge { target, kind, source: caller, reads: Some(vec![]), location: None,
        args: vec![crate::CallSiteArg { register: arch_x86::WIN64.args[0].0, value: crate::CallArgValue::Const { v: 0x3000 } }] };
    let mut index = Index {
        header: Header { sha1: "a".repeat(40), isa: "x86".into(), abi: "win64".into(), view: "canonical".into(), contracts: vec![] },
        functions: vec![
            FunctionSummary { entry: callee, name: "?method@Scope@@YAXXZ".into(), blocks: 1, ops: 2, ..Default::default() },
            FunctionSummary { entry: caller, name: "entry".into(), blocks: 2, ops: 3,
                diagnostics: vec![VIA_CALL_TRUNCATED.into()],
                partial_types: true, data_refs: vec![crate::DataRef { addr: import.1, source: Some(caller) }],
                calls: vec![edge(callee, EdgeKind::Direct), edge(import, EdgeKind::DirectExternal),
                    edge(elf_import, EdgeKind::DirectExternal)], ..Default::default() },
            FunctionSummary { entry: Pc(0, 0x2000), name: "shadow".into(), ..Default::default() },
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
        for (flag, arg) in [("--stats", None), ("--callers", Some("Scope::method")), ("--failures", None)] {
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
            serde_json::from_slice::<serde_json::Value>(&out).expect(flag);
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
    assert_eq!(&previous_format[..8], b"IRQIDX\x04\0");
    previous_format[6] = 3;
    fs::write(&cache, previous_format).expect("write previous cache format");
    reject("not a supported query cache");
    let mut wrong_schema = valid.clone();
    wrong_schema[8..12].copy_from_slice(&(crate::CURRENT_SCHEMA_VERSION + 1).to_le_bytes());
    fs::write(&cache, wrong_schema).expect("write wrong schema");
    reject("unsupported index version");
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
fn v17_scoped_receipts_round_trip_through_archive_and_seekable_queries() -> Result<(), Box<dyn std::error::Error>> {
    use ir_analysis::value::{RemainderBasis, RemainderClaim, RemainderEvidence, RemainderExit,
        RemainderObligations, RemainderScope, RemainderTransport, RemainderTrust, ScopedRemainder};

    let dir = tempfile::tempdir()?;
    let source = dir.path().join("archive");
    let cache = dir.path().join("archive.qidx");
    let mut index = fixture();
    index.header.contracts.push(crate::whole::PROVED_RECEIPT_CONTRACT.into());
    let caller = index.functions.iter_mut().find(|row| row.name == "entry").expect("fixture caller");
    caller.proved_receipt = true;
    for (block, evidence) in [RemainderEvidence::Drat, RemainderEvidence::Exact].into_iter().enumerate() {
        caller.remainder_uses.push(crate::RemainderUse {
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
