//! Restored Round 88 CLI diagnostic and JSON-advertised query invariant tests
//! (originally deleted from `tests/support/schema_coverage.rs` during R87).

use std::path::Path;
use serde_json::Value;

#[path = "support/eval_elf.rs"]
mod eval_elf;

struct TempDir(std::path::PathBuf);

impl TempDir {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        for n in 0.. {
            let path = parent.join(format!("custom-ir-r88-diag-{}-{n}", std::process::id()));
            match std::fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => panic!("temporary directory: {e}"),
            }
        }
        unreachable!()
    }

    fn join(&self, name: &str) -> std::path::PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn path_text(path: &Path) -> &str {
    path.to_str().expect("UTF-8 path")
}

fn cli_output(args: &[&str]) -> String {
    let cli = eval_elf::invoke(args);
    assert!(cli.status.success(), "{args:?}: {}", String::from_utf8_lossy(&cli.stderr));
    String::from_utf8(cli.stdout).expect("CLI UTF-8")
}

#[test]
fn json_diagnostic_advertises_only_working_queries() {
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("examples.elf"), dir.join("examples.index"));
    let archive = path_text(&archive);
    std::fs::write(&elf, eval_elf::image()).expect("ELF");
    eval_elf::build_index(path_text(&elf), archive);
    for args in [
        &["--who-touches", "0x403000", "--include-possible", "--selector-breakdown",
          "--reads-only", "--offset", "+0x0", "--format", "json"][..],
        &["--indirect-sites", "--open-only", "--witness-limit", "1"],
        &["--call-paths", "first_caller", "decrypt", "--max-depth", "1"],
        &["--callees", "first_caller", "--include-local"],
    ] {
        let output = cli_output(&[&["query", archive], args].concat());
        assert!(!output.trim().is_empty(), "{args:?}");
    }
    let failures_json = eval_elf::invoke(&["query", archive, "--failures", "--format", "json"]);
    assert!(failures_json.status.success(), "{failures_json:?}");
    let failures_doc: Value = serde_json::from_slice(&failures_json.stdout).expect("failures json");
    assert!(failures_doc["outcomes"].is_object() && failures_doc["buckets"].is_array(), "{failures_doc}");
    let run = eval_elf::invoke(&["query", archive, "--unknown-causes", "--format", "json"]);
    assert!(!run.status.success());
    let error = String::from_utf8(run.stderr).expect("diagnostic");
    let (_, list) = error.split_once("--format json requires ").expect("query list");
    for option in ["--stats", "--field-deps", "--address", "--symbol"] {
        assert!(list.split([',', ' ']).any(|f| f.trim() == option), "{error}");
    }
    for item in list.trim().split(", ") {
        let mut words = item.trim_start_matches("or ").split_whitespace();
        let flag = words.next().expect("query");
        let mut args = vec!["query", archive, flag];
        match flag {
            "--stats" | "--list-functions" | "--open-breakdown" | "--top-globals"
            | "--indirect-tables" | "--failures" => (),
            "--address" => args.push("0x4010c0"),
            "--field-search" => args.push("+0x0"),
            "--global-struct" | "--who-touches" | "--field-accesses" | "--field-writers"
            | "--layout" | "--field-deps" | "--table-entries" => args.push("0x403000"),
            _ => args.push("decrypt"),
        }
        args.extend(words.filter(|word| *word != "with"));
        args.extend(["--format", "json"]);
        let output = cli_output(&args);
        serde_json::from_str::<Value>(&output).unwrap_or_else(|e| panic!("{args:?}: {e}: {output}"));
    }
}

#[test]
fn diagnostics_name_the_missing_requirement_and_correct_cap() {
    for (args, required) in [
        (&["check", "--index", "absent", "--reach", "bb0"][..], "--index requires --use-caller-ranges"),
        (&["check", "--elf", "absent", "--entry", "1000", "--reach", "bb0", "--use-caller-ranges"], "--use-caller-ranges requires --index"),
        (&["check", "--ir", "absent", "--reach", "bb0", "--index", "absent", "--use-caller-ranges"], "image-backed --reach or --bounds"),
        (&["query", "absent", "--indirect-tables", "--limit", "4"], "use --witness-limit N"),
        (&["query", "absent", "--xrefs", "x", "--max-results", "4"], "use --witness-limit N"),
        (&["query", "absent", "--stats", "--witness-limit", "4"], "use --top-globals N"),
        (&["query", "absent", "--open-breakdown", "--limit", "-1"], "--limit expects"),
        (&["query", "absent", "--open-breakdown", "--limit", "0", "--all-witnesses"], "--all-witnesses and --limit"),
        (&["audit", "absent", "--outlier-callers", "--limit", "1"], "--max-results N"),
        (&["audit", "absent", "--blast-radius", "--witness-limit", "1"], "--max-results N"),
        (&["audit", "absent", "--rom-table-targets", "--all-witnesses"], "--max-results N"),
    ] {
        let result = eval_elf::invoke(args);
        let message = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && message.contains(required),
            "{args:?}: expected {required:?} in {message:?}"
        );
    }
}
