use std::{fs, path::{Path, PathBuf}};

use ir_analysis::Pc;
use ir_index::{CallEdge, EdgeKind, FunctionSummary, Header, Index};

use super::run;

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..).find_map(|n| {
            let path = parent.join(format!("custom-ir-query-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => Some(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => None,
                Err(e) => panic!("temporary directory: {e}"),
            }
        }).expect("temporary directory");
        let this = Self(dir);
        let from = Pc(0, 0x1000);
        let to = Pc(0, 0x2000);
        let index = Index {
            header: Header { sha1: "a".repeat(40), isa: "x86".into(), abi: "sysv".into(), view: "canonical".into(), contracts: vec![] },
            functions: vec![
                FunctionSummary { entry: from, name: "root with space".into(), blocks: 1, ops: 2,
                    calls: vec![CallEdge { target: to, kind: EdgeKind::Direct, source: from, reads: Some(vec![]), location: None }], ..Default::default() },
                FunctionSummary { entry: to, name: "callee".into(), blocks: 1, ops: 1, ..Default::default() },
            ],
            ..Default::default()
        };
        index.write(fs::File::create(this.archive()).expect("archive file")).expect("write archive");
        this
    }

    fn archive(&self) -> PathBuf { self.0.join("source.jsonl") }
    fn cache(&self) -> PathBuf { self.0.join("cache.qidx") }
}

impl Drop for Fixture {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn path_text(path: &Path) -> &str { path.to_str().expect("temporary path is UTF-8") }

fn cli(path: &Path, args: &[&str], input: &[u8]) -> (Result<(), String>, Vec<u8>) {
    let mut out = Vec::new();
    let args = std::iter::once(path_text(path)).chain(args.iter().copied()).map(str::to_owned).collect();
    (run(args, input, &mut out), out)
}

#[test]
fn cache_and_both_batch_modes_match_cold_cli_output() {
    let fixture = Fixture::new();
    let (source, cache) = (fixture.archive(), fixture.cache());
    let cache_path = path_text(&cache);
    cli(&source, &["--write-query-cache", cache_path], b"").0.expect("build cache");
    let cases: &[&[&str]] = &[
        &["--stats"],
        &["--function", "root with space"],
        &["--address", "0x2000"],
        &["--symbol", "root with space", "--format", "json"],
        &["--callers", "callee"],
        &["--callees", "root with space", "--include-local"],
        &["--transitive-effects", "root with space", "--max-depth", "1"],
        &["--function", "root with space"],
    ];
    let mut expected = Vec::new();
    let mut batch = Vec::new();
    for &args in cases {
        let (status, cold) = cli(&source, args, b"");
        status.expect("cold query");
        let mut fast_args = vec!["--cache", cache_path];
        fast_args.extend_from_slice(args);
        let (status, fast) = cli(&source, &fast_args, b"");
        status.expect("fast query");
        assert_eq!(cold, fast, "{args:?}");
        expected.extend(cold);
        serde_json::to_writer(&mut batch, args).expect("encode batch line");
        batch.push(b'\n');
    }
    for flags in [&["--batch"][..], &["--cache", cache_path, "--batch"][..]] {
        let (status, output) = cli(&source, flags, &batch);
        status.expect("batch query");
        assert_eq!(output, expected, "{flags:?}");
    }
}

#[test]
fn batch_reports_the_failing_line_and_does_not_run_later_queries() {
    let fixture = Fixture::new();
    let source = fixture.archive();
    let (status, expected) = cli(&source, &["--function", "callee"], b"");
    status.expect("cold query");
    let input = b"[\"--function\",\"callee\"]\n[\"--function\"]\n[\"--stats\"]\n";
    let (status, output) = cli(&source, &["--batch"], input);
    assert!(status.expect_err("missing target").contains("stdin line 2: --function requires a value"));
    assert_eq!(output, expected);
}

#[test]
fn explicit_bad_cache_and_output_alias_are_errors_without_stdout() {
    let fixture = Fixture::new();
    let (source, cache) = (fixture.archive(), fixture.cache());
    fs::write(&cache, b"unrelated").expect("invalid cache");
    let (status, output) = cli(&source, &["--cache", path_text(&cache), "--stats"], b"");
    assert!(status.expect_err("bad cache").contains("not a supported query cache"));
    assert!(output.is_empty());
    let original = fs::read(&source).expect("archive bytes");
    let alias = fixture.0.join("./source.jsonl");
    let (status, output) = cli(&source, &["--write-query-cache", path_text(&alias)], b"");
    assert!(status.expect_err("output aliases archive").contains("output already exists"));
    assert!(output.is_empty());
    assert_eq!(fs::read(source).expect("unchanged source"), original);
}
