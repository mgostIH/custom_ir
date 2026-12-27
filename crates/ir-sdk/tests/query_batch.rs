use std::{
    fs,
    path::{Path, PathBuf},
};

use ir_analysis::Pc;
use ir_index::{CallEdge, EdgeKind, Header, Index, PublishedSummary};

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..)
            .find_map(|n| {
                let path = parent.join(format!("custom-ir-query-{}-{n}", std::process::id()));
                match fs::create_dir(&path) {
                    Ok(()) => Some(path),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => None,
                    Err(e) => panic!("temporary directory: {e}"),
                }
            })
            .expect("temporary directory");
        let this = Self(dir);
        let from = Pc(0, 0x1000);
        let to = Pc(0, 0x2000);
        let index = Index {
            header: Header {
                semantic_contract: ir_index::SemanticContract::new(
                    &"a".repeat(40),
                    "x86",
                    "sysv",
                    Default::default(),
                ),
                contracts: vec![],
            },
            functions: vec![
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = from;
                    fixture.edit_identity().name = "root with space".into();
                    fixture.edit_identity().blocks = 1;
                    fixture.edit_identity().ops = 2;
                    fixture.edit_joined().calls = vec![CallEdge {
                        target: to,
                        kind: EdgeKind::Direct,
                        source: from,
                        reads: Some(vec![]),
                        location: None,
                        args: Vec::new(),
                    }];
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
                    fixture.edit_identity().name =
                        "_RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec"
                            .into();
                    fixture.edit_identity().blocks = 1;
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(0, 0x6000);
                    fixture.edit_identity().name =
                        "_ZN4core3ptr13drop_in_place17h0123456789abcdefE".into();
                    fixture.edit_identity().blocks = 1;
                    fixture
                },
            ],
            ..Default::default()
        };
        index
            .write(fs::File::create(this.archive()).expect("archive file"))
            .expect("write archive");
        this
    }

    fn archive(&self) -> PathBuf {
        self.0.join("source.jsonl")
    }
    fn cache(&self) -> PathBuf {
        self.0.join("cache.qidx")
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

use ir_index::WorkspaceSession;
use ir_sdk::index::{
    open_index, open_index_with_cache,
    query::{self, BatchPolicy, Format, QueryRequest as Q, Resources},
};
fn execute(path: &Path, q: Q, format: Format) -> Vec<u8> {
    let mut out = Vec::new();
    query::execute(
        &mut open_index(path).expect("session"),
        q,
        Resources {
            format,
            ..Default::default()
        },
        &mut out,
    )
    .expect("query");
    out
}
#[test]
fn cache_and_both_batch_modes_match_cold_output() {
    let fixture = Fixture::new();
    let path = fixture.archive();
    let cache = fixture.cache();
    WorkspaceSession::write_query_cache(&path, &cache).expect("cache");
    let cases = [
        Q::Stats { top_globals: None },
        Q::Function {
            selector: "root with space".into(),
            verbose: false,
        },
        Q::Address {
            selector: "0x2000".into(),
        },
        Q::Symbol {
            selector: "root with space".into(),
        },
        Q::Find {
            pattern: "callee".into(),
        },
    ];
    for mut session in [
        open_index(&path).expect("cold"),
        open_index_with_cache(&path, &cache).expect("cache"),
    ] {
        for format in [Format::Json, Format::Text] {
            let calls = Q::Callers {
                selector: "callee".into(),
                include_possible: false,
                witness_limit: None,
            };
            let mut bytes = Vec::new();
            let result = query::execute(
                &mut session,
                calls.clone(),
                Resources {
                    format,
                    ..Default::default()
                },
                &mut bytes,
            );
            if format == Format::Json {
                assert!(result.is_err_and(|e| e.to_string().contains("does not support JSON")));
                assert!(bytes.is_empty());
            } else {
                result.expect("text callers");
                assert_eq!(bytes, execute(&path, calls, format));
            }
            for policy in [BatchPolicy::Continue, BatchPolicy::StopOnError] {
                let mut count = 0;
                query::batch(
                    &mut session,
                    cases.clone(),
                    Resources {
                        format,
                        ..Default::default()
                    },
                    policy,
                    |line, response| {
                        assert_eq!(line, count + 1);
                        assert_eq!(response?, execute(&path, cases[count].clone(), format));
                        count += 1;
                        Ok(())
                    },
                )
                .expect("batch");
                assert_eq!(count, cases.len());
            }
        }
    }
}
#[test]
fn failing_lines_are_atomic_and_stop_or_continue() {
    let fixture = Fixture::new();
    let mut session = open_index(fixture.archive()).expect("archive");
    for policy in [BatchPolicy::Continue, BatchPolicy::StopOnError] {
        let mut lines = Vec::new();
        let reply = query::batch(
            &mut session,
            [
                Q::Stats { top_globals: None },
                Q::Function {
                    selector: "absent".into(),
                    verbose: false,
                },
                Q::Function {
                    selector: "callee".into(),
                    verbose: false,
                },
            ],
            Resources {
                format: Format::Json,
                ..Default::default()
            },
            policy,
            |line, reply| {
                lines.push((line, reply.is_ok()));
                if let Ok(bytes) = reply {
                    serde_json::from_slice::<serde_json::Value>(bytes).expect("complete frame");
                }
                Ok(())
            },
        );
        match policy {
            BatchPolicy::Continue => {
                reply.expect("continue");
                assert_eq!(lines, [(1, true), (2, false), (3, true)]);
            }
            BatchPolicy::StopOnError => {
                assert!(
                    reply
                        .expect_err("missing selector")
                        .to_string()
                        .contains("query 2")
                );
                assert_eq!(lines, [(1, true)]);
            }
        }
    }
}
#[test]
fn find_matches_qualified_symbols_without_changing_raw_identifiers() {
    let fixture = Fixture::new();
    let source = fixture.archive();
    for (fragment, alias, raw) in [
        (
            "CCSprite::create",
            "cocos2d::CCSprite::create",
            "?create@CCSprite@cocos2d@@SAPEAV12@XZ",
        ),
        (
            "widget::BUILD",
            "ns::Widget::build",
            "_ZN2ns6Widget5buildEv",
        ),
        (
            "PushConstOp::exec",
            "rust_hard::PushConstOp::exec",
            "_RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec",
        ),
        (
            "ptr::drop_in_place",
            "core::ptr::drop_in_place",
            "_ZN4core3ptr13drop_in_place17h0123456789abcdefE",
        ),
    ] {
        let text = execute(
            &source,
            Q::Find {
                pattern: fragment.into(),
            },
            Format::Text,
        );
        let text = String::from_utf8(text).expect("find text");
        assert!(
            text.contains(&format!("{raw}@")) && text.contains(&format!("({alias})")),
            "{text}"
        );
        let json = execute(
            &source,
            Q::Find {
                pattern: fragment.into(),
            },
            Format::Json,
        );
        let row: serde_json::Value = serde_json::from_slice(&json).expect("structured find");
        let matches = row["functions"].as_array().expect("functions");
        assert_eq!(matches.len(), 1);
        assert_eq!(matches[0]["name"], raw);
        assert_eq!(matches[0]["demangled"], alias);
    }
    for fragment in [
        "Widget::exec",
        "CCSprite::build",
        "PushConstOp::opcode",
        "ptr::h0123456789abcdef",
    ] {
        let text = execute(
            &source,
            Q::Find {
                pattern: fragment.into(),
            },
            Format::Text,
        );
        assert!(
            String::from_utf8(text)
                .expect("find text")
                .contains("0 functions, 0 objects")
        );
    }
}

#[test]
fn annotated_find_id_round_trips_as_function_selector() {
    let fixture = Fixture::new();
    let source = fixture.archive();
    let mut index = Index::read(std::io::BufReader::new(
        fs::File::open(&source).expect("fixture archive"),
    ))
    .expect("fixture index");
    index
        .annotations
        .functions
        .push(ir_analysis::project::FunctionAnnotation {
            address: Pc(0, 0x2000),
            name: "annotated callee".into(),
        });
    index
        .write(fs::File::create(&source).expect("open archive for replacement"))
        .expect("write annotated index");
    let json = execute(
        &source,
        Q::Find {
            pattern: "annotated callee".into(),
        },
        Format::Json,
    );
    let row: serde_json::Value = serde_json::from_slice(&json).expect("find JSON");
    let hit = &row["functions"][0];
    let display = hit["display"].as_str().expect("human-readable label");
    assert!(
        display.contains("[human]") && display.contains("(indexed name callee)"),
        "{row}"
    );
    let id = hit["id"].as_str().expect("function selector");
    let json = execute(
        &source,
        Q::Function {
            selector: id.into(),
            verbose: false,
        },
        Format::Json,
    );
    let function: serde_json::Value = serde_json::from_slice(&json).expect("function JSON");
    assert_eq!(function["function"]["entry"], hit["entry"]);
    assert_eq!(function["function"]["name"], "callee");
}

#[test]
fn explicit_bad_cache_and_output_alias_are_errors_without_stdout() {
    let fixture = Fixture::new();
    let (source, cache) = (fixture.archive(), fixture.cache());
    fs::write(&cache, b"unrelated").expect("invalid cache");
    assert!(
        matches!(open_index_with_cache(&source,&cache),Err(e) if e.to_string().contains("not a supported query cache"))
    );
    let original = fs::read(&source).expect("archive bytes");
    let alias = fixture.0.join("./source.jsonl");
    assert!(WorkspaceSession::write_query_cache(&source, &alias).is_err());
    assert_eq!(fs::read(source).expect("unchanged source"), original);
}
