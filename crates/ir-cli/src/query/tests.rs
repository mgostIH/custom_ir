use std::{fs, path::{Path, PathBuf}};

use ir_analysis::Pc;
use ir_index::{CallEdge, EdgeKind, PublishedSummary, Header, Index};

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
            header: Header { semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "x86", "sysv", Default::default()), contracts: vec![] },
            functions: vec![
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = from;
                    fixture.edit_identity().name = "root with space".into();
                    fixture.edit_identity().blocks = 1;
                    fixture.edit_identity().ops = 2;
                    fixture.edit_joined().calls = vec![CallEdge { target: to, kind: EdgeKind::Direct, source: from, reads: Some(vec![]), location: None, args: Vec::new() }];
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = to;
                    fixture.edit_identity().name = "callee".into();
                    fixture.edit_identity().blocks = 1;
                    fixture.edit_identity().ops = 1;
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(0, 0x3000);
                    fixture.edit_identity().name = "?create@CCSprite@cocos2d@@SAPEAV12@XZ".into();
                    fixture.edit_identity().blocks = 1;
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(0, 0x4000);
                    fixture.edit_identity().name = "_ZN2ns6Widget5buildEv".into();
                    fixture.edit_identity().blocks = 1;
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(0, 0x5000);
                    fixture.edit_identity().name = "_RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec".into();
                    fixture.edit_identity().blocks = 1;
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(0, 0x6000);
                    fixture.edit_identity().name = "_ZN4core3ptr13drop_in_place17h0123456789abcdefE".into();
                    fixture.edit_identity().blocks = 1;
                    fixture
                },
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
fn offline_batch_rejects_live_image_flags_instead_of_running_default_stats() {
    let fixture = Fixture::new();
    let (status, output) = cli(&fixture.archive(), &["--batch"],
        b"[\"--root-only\", \"--n64\", \"unused.z64\", \"--typo\"]\n");
    let error = status.expect_err("cannot turn an offline query into a live inspection");
    assert!(error.contains("stdin line 1:") && error.contains("display option (--root-only)"), "{error}");
    assert!(output.is_empty());
}

#[test]
fn batch_keep_going_drops_partial_errors_and_jsonl_frames_every_line() {
    let fixture = Fixture::new();
    let source = fixture.archive();
    let input = b"[\"--function\",\"callee\"]\n[\"--function\",\"missing\"]\n[\"--find\",\"callee\"]\n";
    let (status, text) = cli(&source, &["--batch", "--keep-going"], input);
    status.expect("continued text batch");
    let text = String::from_utf8(text).expect("text");
    assert!(text.contains("error: stdin line 2:") && text.contains("Matches for \"callee\""), "{text}");

    let (status, jsonl) = cli(&source, &["--batch", "--batch-format", "jsonl"], input);
    status.expect("continued JSONL batch");
    let rows: Vec<serde_json::Value> = String::from_utf8(jsonl).expect("text").lines()
        .map(|line| serde_json::from_str(line).expect("one object per input line")).collect();
    assert_eq!(rows.len(), 3);
    assert_eq!((rows[0]["ok"].as_bool(), rows[1]["ok"].as_bool(), rows[2]["ok"].as_bool()), (Some(true), Some(false), Some(true)));
    assert!(rows[1]["error"].as_str().expect("error").contains("stdin line 2:"));
    assert!(rows[2]["output"].as_str().expect("output").contains("Matches for \"callee\""));
}

#[test]
fn find_matches_qualified_symbols_without_changing_raw_identifiers() {
    let fixture = Fixture::new();
    let source = fixture.archive();
    for (fragment, alias, raw) in [
        ("CCSprite::create", "cocos2d::CCSprite::create", "?create@CCSprite@cocos2d@@SAPEAV12@XZ"),
        ("widget::BUILD", "ns::Widget::build", "_ZN2ns6Widget5buildEv"),
        ("PushConstOp::exec", "rust_hard::PushConstOp::exec", "_RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec"),
        ("ptr::drop_in_place", "core::ptr::drop_in_place", "_ZN4core3ptr13drop_in_place17h0123456789abcdefE"),
    ] {
        let (status, text) = cli(&source, &["--find", fragment], b"");
        status.expect("text find");
        let text = String::from_utf8(text).expect("find text");
        assert!(text.contains(&format!("{raw}@")) && text.contains(&format!("({alias})")), "{text}");
        let (status, json) = cli(&source, &["--find", fragment, "--format", "json"], b"");
        status.expect("JSON find");
        let row: serde_json::Value = serde_json::from_slice(&json).expect("structured find");
        let matches = row["functions"].as_array().expect("functions");
        assert_eq!(matches.len(), 1);
        assert_eq!(matches[0]["name"], raw);
        assert_eq!(matches[0]["demangled"], alias);
    }
    for fragment in ["Widget::exec", "CCSprite::build", "PushConstOp::opcode", "ptr::h0123456789abcdef"] {
        let (status, text) = cli(&source, &["--find", fragment], b"");
        status.expect("find with no match");
        assert!(String::from_utf8(text).expect("find text").contains("0 functions, 0 objects"));
    }
}

#[test]
fn annotated_find_id_round_trips_as_function_selector() {
    let fixture = Fixture::new();
    let source = fixture.archive();
    let mut index = Index::read(std::io::BufReader::new(fs::File::open(&source).expect("fixture archive")))
        .expect("fixture index");
    index.annotations.functions.push(ir_analysis::project::FunctionAnnotation {
        address: Pc(0, 0x2000), name: "annotated callee".into(),
    });
    index.write(fs::File::create(&source).expect("open archive for replacement")).expect("write annotated index");
    let (status, json) = cli(&source, &["--find", "annotated callee", "--format", "json"], b"");
    status.expect("find annotated callee");
    let row: serde_json::Value = serde_json::from_slice(&json).expect("find JSON");
    let hit = &row["functions"][0];
    let display = hit["display"].as_str().expect("human-readable label");
    assert!(display.contains("[human]") && display.contains("(indexed name callee)"), "{row}");
    let id = hit["id"].as_str().expect("function selector");
    let (status, json) = cli(&source, &["--function", id, "--format", "json"], b"");
    status.expect("round-trip find selector");
    let function: serde_json::Value = serde_json::from_slice(&json).expect("function JSON");
    assert_eq!(function["function"]["entry"], hit["entry"]);
    assert_eq!(function["function"]["name"], "callee");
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
