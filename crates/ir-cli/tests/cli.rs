//! Process-level contract of the `custom-ir` binary: subcommand dispatch, exit
//! codes, and explicit real-ROM runs that fail instead of skipping.
use std::{
    fs::File,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

fn custom_ir(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args)
        .env_remove("POKEEMERALD_DIR")
        .output()
        .expect("custom-ir runs")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn standalone_export_refuses_views_with_unserialized_assumptions() {
    let path = std::env::temp_dir().join(format!("contractless-{}.ir", std::process::id()));
    for source in [&["inspect", "--fixture", "thumb"][..], &["n64", "--fixture"]] {
        for view in [&["--mem2reg"][..], &["--view", "clean"], &["--view", "guided"]] {
            let args = [source, view, &["--export-ir", path.to_str().expect("UTF-8 path")]].concat();
            let run = custom_ir(&args);
            assert!(!run.status.success() && text(&run.stderr).contains("canonical"), "{args:?}: {}", text(&run.stderr));
            assert!(!path.exists(), "must not create a contractless export");
        }
    }
}

#[test]
fn explicit_real_runs_without_images_exit_nonzero() {
    for args in [
        &["inspect", "--real", "--checkout", "/nonexistent"][..],
        &["inspect", "--hardware", "--checkout", "/nonexistent", "trace.txt"],
        &["verify", "--demo", "SanitizeItemId", "--real", "--checkout", "/nonexistent", "--fuzz"],
    ] {
        let output = custom_ir(args);
        assert!(!output.status.success(), "{args:?} must fail, not skip");
        let stderr = text(&output.stderr);
        assert!(stderr.contains("/nonexistent"), "{args:?}: {stderr}");
        assert!(!text(&output.stdout).contains("SKIP"), "{args:?}");
    }
    // verify keeps 1 for a counterexample and uses 2 for an inconclusive error.
    let verify = custom_ir(&["verify", "--demo", "SanitizeItemId", "--real", "--checkout", "/nonexistent"]);
    assert_eq!(verify.status.code(), Some(2));
}

#[test]
fn real_runs_without_a_checkout_name_the_flag_and_variable() {
    for args in [&["inspect", "--real"][..], &["verify", "--demo", "SanitizeItemId", "--real"]] {
        let output = custom_ir(args);
        assert!(!output.status.success(), "{args:?}");
        let stderr = text(&output.stderr);
        assert!(stderr.contains("--checkout") && stderr.contains("POKEEMERALD_DIR"), "{args:?}: {stderr}");
    }
}

#[test]
fn old_n64_rom_options_point_to_the_shared_image_flag() {
    for prefix in [
        &["inspect", "--n64"][..], &["eval", "--n64"], &["check", "--n64"], &["challenge", "--n64"],
        &["why", "--n64"], &["n64"], &["mcp", "--n64"], &["overlay", "init", "--n64"],
        &["read-bytes", "--n64"], &["query", "unused.index", "--n64"],
    ] {
        let args = [prefix, &["--rom", "unused.z64"]].concat();
        let output = custom_ir(&args);
        assert!(!output.status.success() && text(&output.stderr).contains("use --n64 PATH"), "{args:?}: {output:?}");
    }
}

#[test]
fn query_is_inspect_query_index_without_lifting() {
    let dir = std::env::temp_dir().join(format!("custom-ir-cli-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let index = dir.join("thumb.index");
    let index_arg = index.to_str().expect("UTF-8 temporary path");
    let built = custom_ir(&["inspect", "--fixture", "thumb", "--index-all", "--index-out", index_arg]);
    assert!(built.status.success(), "{}", text(&built.stderr));
    let query = custom_ir(&["query", index_arg, "--stats"]);
    let long_form = custom_ir(&["inspect", "--query-index", index_arg, "--stats"]);
    assert!(query.status.success(), "{}", text(&query.stderr));
    assert_eq!(query.stdout, long_form.stdout);
    assert!(text(&query.stdout).contains("functions"), "{}", text(&query.stdout));
    std::fs::remove_dir_all(PathBuf::from(&dir)).expect("remove temporary directory");

    let missing = custom_ir(&["query", "--stats"]);
    assert!(!missing.status.success() && text(&missing.stderr).contains("custom-ir query INDEX"));
}

#[test]
fn scorecard_counts_fixture_evidence_and_is_identical_across_build_jobs() {
    let dir = std::env::temp_dir().join(format!("custom-ir-scorecard-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let serial = dir.join("serial.index");
    let parallel = dir.join("parallel.index");
    let serial = serial.to_str().expect("UTF-8 path");
    let parallel = parallel.to_str().expect("UTF-8 path");
    for (jobs, path) in [("1", serial), ("2", parallel)] {
        let out = custom_ir(&["inspect", "--fixture", "thumb", "--index-all", "--jobs", jobs, "--index-out", path]);
        assert!(out.status.success(), "{}", text(&out.stderr));
    }

    let score = |path, args: &[&str]| {
        let out = custom_ir(&[&["scorecard", path][..], args].concat());
        assert!(out.status.success(), "{}", text(&out.stderr));
        out.stdout
    };
    let detailed = score(serial, &["--per-function"]);
    assert_eq!(detailed, score(serial, &["--per-function"]));
    assert_eq!(detailed, score(parallel, &["--per-function"]));
    let card: serde_json::Value = serde_json::from_slice(&detailed).expect("scorecard JSON");
    assert_eq!(card["scorecard_version"], 1);
    assert_eq!(card["index"]["schema_version"], ir_index::CURRENT_SCHEMA_VERSION);
    assert_eq!(card["index"]["function_count"], 6);
    assert_eq!(card["totals"], serde_json::json!({
        "resolved_calls": 5, "closed_indirect": 1, "partial_indirect": 0, "open_indirect": 0,
        "corroborated_slots": 0, "unknown_call": 0, "unknown_read": 0, "unknown_write": 0, "unresolved_local": 0,
        "out_writes": 0, "return_origins": 3, "type_ports": 57, "partial_types": 0, "failures": 0,
    }));
    let functions = card["functions"].as_array().expect("functions");
    let key = |row: &serde_json::Value| (row["entry"][1].as_u64(), row["entry"][0].as_u64());
    assert_eq!(functions.len(), 6);
    assert!(functions.is_sorted_by(|l, r| key(l) < key(r)));
    let dispatch = functions.iter().find(|row| row["name"] == "dispatch").expect("indirect jump owner");
    assert_eq!(dispatch["metrics"]["closed_indirect"], 1);
    assert_eq!(dispatch["metrics"]["resolved_calls"], 0);

    let simple = score(serial, &[]);
    let simple: serde_json::Value = serde_json::from_slice(&simple).expect("totals JSON");
    assert!(simple.get("functions").is_none());
    assert_eq!(simple["totals"], card["totals"]);
    let output = dir.join("score.json");
    assert!(score(parallel, &["--per-function", "--output", output.to_str().expect("UTF-8 path")]).is_empty());
    assert_eq!(std::fs::read(output).expect("scorecard file"), detailed);
    std::fs::remove_dir_all(dir).expect("remove temporary directory");
}

#[cfg(unix)]
#[test]
fn scorecard_rejects_output_aliases_without_modifying_index() {
    use std::{fs, os::unix::fs::symlink};

    let dir = std::env::temp_dir().join(format!("custom-ir-scorecard-alias-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("temporary directory");
    let index = dir.join("input.index");
    let input = index.to_str().expect("UTF-8 path");
    let run = custom_ir(&["inspect", "--fixture", "thumb", "--index-all", "--index-out", input]);
    assert!(run.status.success(), "{}", text(&run.stderr));
    let original = fs::read(&index).expect("index bytes");
    let symbolic = dir.join("symbolic.index");
    let hard = dir.join("hard.index");
    symlink(&index, &symbolic).expect("symbolic link");
    fs::hard_link(&index, &hard).expect("hard link");
    for path in [&index, &symbolic, &hard] {
        let run = custom_ir(&["scorecard", input, "--output", path.to_str().expect("UTF-8 path")]);
        assert!(
            !run.status.success() && text(&run.stderr).contains("refusing to overwrite input index"),
            "{}",
            text(&run.stderr)
        );
        assert_eq!(fs::read(&index).expect("preserved index"), original);
    }
    fs::remove_dir_all(dir).expect("remove temporary directory");
}

#[test]
fn lookup_queries_and_brief_modes_report_exit_status() {
    let dir = std::env::temp_dir().join(format!("custom-ir-lookup-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let index = dir.join("thumb.index");
    let index_arg = index.to_str().expect("UTF-8 temporary path");
    let built = custom_ir(&["inspect", "--fixture", "thumb", "--index-all", "--index-out", index_arg]);
    assert!(built.status.success(), "{}", text(&built.stderr));
    for (args, wanted) in [
        (&["--find", "FIXTURE"][..], "Matches for \"FIXTURE\" (case-insensitive)"),
        (&["--failures"], "Failed functions: 0 failed, 0 unsupported, 0 skipped_by_budget (0 of"),
        (&["--stats"], "delegation-truncated functions: 0"),
    ] {
        let run = custom_ir(&[&["query", index_arg][..], args].concat());
        assert!(run.status.success(), "{args:?}: {}", text(&run.stderr));
        assert!(text(&run.stdout).contains(wanted), "{args:?}: {}", text(&run.stdout));
    }
    let found = text(&custom_ir(&["query", index_arg, "--find", "inspect_fixture"]).stdout);
    let entry = found.lines().find_map(|line| line.strip_prefix("  function ")?.split(' ').next())
        .and_then(|name| name.split_once('@')).map(|(_, pc)| pc.to_owned()).expect("indexed fixture function");
    let function = custom_ir(&["query", index_arg, "--function", &entry]);
    assert!(function.status.success(), "{}", text(&function.stderr));
    assert!(text(&function.stdout).contains("local accesses"), "{}", text(&function.stdout));
    for args in [&["--function", "no_such_function"][..], &["--failures", "extra"], &["--find"]] {
        let run = custom_ir(&[&["query", index_arg][..], args].concat());
        assert_eq!(run.status.code(), Some(1), "{args:?}: {}", text(&run.stdout));
    }
    // Round 16: `--format json` prints the stored row; no internal flag leaks.
    let json = custom_ir(&["query", index_arg, "--function", &entry, "--format", "json"]);
    assert!(json.status.success(), "{}", text(&json.stderr));
    let row: serde_json::Value = serde_json::from_slice(&json.stdout).expect("one JSON row");
    assert_eq!(row["version"], ir_index::CURRENT_SCHEMA_VERSION, "{row}");
    assert!(row["function"]["entry"].is_array() && row["function"]["blocks"].is_u64(), "{row}");
    let why = custom_ir(&["query", index_arg, "--explain-unknown", &entry, "--format", "json"]);
    assert!(why.status.success(), "{}", text(&why.stderr));
    let why: serde_json::Value = serde_json::from_slice(&why.stdout).expect("one explanation");
    assert_eq!(why["function"]["entry"], row["function"]["entry"]);
    assert!(why["reads"]["local_causes"].is_array() && why["writes"]["direct_callees"].is_array(), "{why}");
    let no_argument = custom_ir(&["query", index_arg, "--explain-unknown"]);
    assert_eq!(no_argument.status.code(), Some(1));
    assert!(text(&no_argument.stderr).contains("--explain-unknown requires a value"));
    for (args, reason) in [
        (&["--unknown-causes", "--format", "json"][..], "--format json requires"),
        (&["--function", &entry, "--format", "xml"], "an index query prints text or json"),
        (&["--function", &entry, "--max-functions", "1"], "takes no lifting, indexing or display option (--max-functions)"),
        (&["--stats", "--search"], "unknown option --search"),
        (&["--function", &entry, "--format", "text", "--format", "json"], "repeated --format"),
        (&["--stats", "--jobs", "1"], "takes no lifting, indexing or display option (--jobs)"),
    ] {
        let run = custom_ir(&[&["query", index_arg][..], args].concat());
        assert_eq!(run.status.code(), Some(1), "{args:?}");
        let error = text(&run.stderr);
        assert!(error.contains(reason) && !error.contains("--query-index"), "{args:?}: {error}");
    }
    std::fs::remove_dir_all(PathBuf::from(&dir)).expect("remove temporary directory");

    let brief = ["inspect", "--fixture", "thumb", "--max-functions", "1", "--format", "brief"];
    let summary = custom_ir(&[&brief[..], &["--summary-only"]].concat());
    assert!(summary.status.success(), "{}", text(&summary.stderr));
    let body = text(&summary.stdout);
    assert!(body.contains("L1 blocks omitted (--summary-only)") && body.contains("Discovery"), "{body}");
    assert!(!body.contains("  bb0:"), "{body}");
    for (args, reason) in [
        (&["--summary-only", "--slice-only", "--slice", "return"][..], "mutually exclusive"),
        (&["--slice-only", "--summary-only", "--slice", "return"], "mutually exclusive"),
    ] {
        let run = custom_ir(&[&brief[..], args].concat());
        assert_eq!(run.status.code(), Some(1), "{args:?}");
        assert!(text(&run.stderr).contains(reason), "{args:?}: {}", text(&run.stderr));
    }
    let text_format = custom_ir(&["inspect", "--fixture", "thumb", "--summary-only"]);
    assert_eq!(text_format.status.code(), Some(1));
    assert!(text(&text_format.stderr).contains("requires --format brief"), "{}", text(&text_format.stderr));
    let n64 = custom_ir(&["n64", "--fixture", "--format", "brief", "--summary-only", "--slice-only", "--slice", "return"]);
    assert_eq!(n64.status.code(), Some(2));
    let n64 = custom_ir(&["n64", "--fixture", "--format", "brief", "--summary-only"]);
    assert!(n64.status.success() && text(&n64.stdout).contains("L1 blocks omitted"), "{}", text(&n64.stderr));
}

#[test]
fn help_and_unknown_commands() {
    let help = custom_ir(&["help"]);
    assert!(help.status.success());
    for spelling in [&[][..], &["--help"], &["-h"]] {
        let same = custom_ir(spelling);
        assert!(same.status.success() && same.stdout == help.stdout, "{spelling:?}");
    }
    for command in ["inspect", "query", "verify", "check", "n64"] {
        assert!(text(&help.stdout).contains(command), "{command}");
    }
    let body = text(&help.stdout);
    assert!(body.contains("matched cartridge ELF and ROM") && body.contains("--checkout DIR"), "{body}");
    assert!(!body.replace(gba_image::CHECKOUT_ENV, "").to_ascii_lowercase().contains("emerald"), "{body}");
    for command in ["inspect", "check", "eval", "audit", "mcp", "learn", "read-bytes", "verify"] {
        let usage = custom_ir(&["help", command]);
        assert!(usage.status.success() && !text(&usage.stdout).contains(gba_image::CHECKOUT_ENV), "{command}");
    }
    assert!(body.contains(gba_image::CHECKOUT_ENV), "{body}");
    for args in [&["frobnicate"][..], &["help", "frobnicate"]] {
        let unknown = custom_ir(args);
        assert_eq!(unknown.status.code(), Some(1));
        let stderr = text(&unknown.stderr);
        assert!(stderr.contains("unknown command \"frobnicate\""), "{stderr}");
        assert!(!stderr.contains("Some("), "{stderr}");
    }
    let no_source = custom_ir(&["n64"]);
    assert!(!no_source.status.success() && text(&no_source.stderr).contains("--n64 PATH or --fixture"));
}

#[test]
fn json_verdict_commands_envelope_argument_errors() {
    for (command, format, extra) in [
        ("check", "custom-ir-check-v3", &[][..]),
        ("verify", "custom-ir-verify-v5", &[][..]),
        ("verify", "custom-ir-verify-v5", &["--scaffold-contract"][..]),
    ] {
        let args = [&[command][..], extra, &["--bogus", "--format", "json"]].concat();
        let output = custom_ir(&args);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        let record: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|error| panic!("{args:?}: {error}; {}", text(&output.stderr)));
        assert_eq!(record["format"], format);
        assert_eq!(record["verdict"], "error");
        assert_eq!(record["arguments"], serde_json::json!(&args[1..]));
        assert!(record["error"].as_str().is_some_and(|s| s.contains("--bogus")), "{record}");

        let output = custom_ir(&args[..args.len() - 2]);
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        assert!(text(&output.stderr).contains("--bogus"));
    }
}

#[cfg(unix)]
#[test]
fn json_verdict_commands_envelope_non_utf8_arguments() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    for (command, schema) in [("check", "custom-ir-check-v3"), ("verify", "custom-ir-verify-v5")] {
        let output = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args([OsStr::new(command), OsStr::from_bytes(b"\xff"), OsStr::new("--format"), OsStr::new("json")])
            .output().expect("custom-ir runs");
        assert_eq!(output.status.code(), Some(2));
        let record: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON argument error");
        assert_eq!(record["format"], schema);
        assert_eq!(record["verdict"], "error");
        assert!(record["error"].as_str().is_some_and(|s| s.contains("not UTF-8")), "{record}");
    }
}

#[test]
fn every_help_spelling_prints_the_same_command_specific_usage() {
    let expected: [(&str, &[&str], &[&str]); 9] = [
        ("inspect", &["--fixture", "--index-all --index-out FILE", "--query-index FILE"], &[]),
        ("query", &["Usage: custom-ir query INDEX QUERY...", "--who-touches SELECTOR", "--callers TARGET",
            "--witness-limit N", "--find PATTERN", "--function TARGET", "--failures", "--indirect-tables [SELECTOR]",
            "--explain-unknown TARGET", "--selector-breakdown", "--overlay PATH", "--project DIR", "--allow-sha1-mismatch"],
            &["--fixture", "--index-all"]),
        ("diff", &["Usage: custom-ir diff A.index B.index", "--format text|json", "--summary", "--top N"], &["--who-touches"]),
        ("scorecard", &["Usage: custom-ir scorecard INDEX", "--per-function", "--output PATH"], &["--who-touches"]),
        ("verify", &["Usage: custom-ir verify", "--demo NAME", "--counterexample FILE",
            "--export-summary DIR", "v5 receipt DAG", "--callee-summary DIR"], &["--who-touches"]),
        ("check", &["Usage: custom-ir check", "--reach bbN", "--assert bbN:%V[OP RHS]",
            "inspect callees for transitive effects"], &["--demo"]),
        ("n64", &["custom-ir n64", "--n64 PATH", "--project DIR", "custom-ir inspect --help"],
            &["--index-private-stack-values"]),
        ("mcp", &["Usage: custom-ir mcp", "--writable-overlay"], &[]),
        ("overlay", &["Usage: custom-ir overlay init", "import-c", "import-dwarf"], &[]),
    ];
    for (command, wanted, unwanted) in expected {
        let usage = custom_ir(&["help", command]);
        assert!(usage.status.success(), "help {command}: {}", text(&usage.stderr));
        let body = text(&usage.stdout);
        for line in wanted {
            assert!(body.contains(line), "help {command} lacks {line:?}:\n{body}");
        }
        for line in unwanted {
            assert!(!body.contains(line), "help {command} has {line:?}:\n{body}");
        }
        for flag in ["--help", "-h"] {
            let inline = custom_ir(&[command, flag]);
            assert!(inline.status.success(), "{command} {flag}: {}", text(&inline.stderr));
            assert_eq!(text(&inline.stdout), body, "{command} {flag}");
        }
    }
}

/// Run with stdout connected to a pipe whose reader has already closed, as
/// `custom-ir verify ... | grep -q ...` after the match.
fn custom_ir_into(stdout: impl Into<Stdio>, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args)
        .env_remove("POKEEMERALD_DIR")
        .stdout(stdout)
        .output()
        .expect("custom-ir runs")
}

fn closed_pipe() -> std::io::PipeWriter {
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    writer
}

#[test]
fn fixed_arm_exit_can_use_entry_sp_without_export() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("fixed-entry-sp-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    let (rom, spec, contract) = (dir.join("raw.gba"), dir.join("spec.ir"), dir.join("contract.json"));
    // ldrb r0,[sp]; bx lr
    let mut image = vec![0; 0x100];
    image.extend([0xe5dd0000u32, 0xe12fff1e].into_iter().flat_map(u32::to_le_bytes));
    std::fs::write(&rom, image)?;
    std::fs::write(&spec, "fn @result() -> bv32 { entry: ret 42:bv32 }")?;
    std::fs::write(&contract, serde_json::json!({
        "registers": [{"id":13,"init":{"fixed":"0x02000000:bv32"}}, {"id":14,"init":{"fixed":"0x08000200:bv32"}}],
        "regions": [{"base":{"entry_sp":0},"kind":"ram","bytes":[{"hex":"2a"}]}],
        "binary_args":[], "spec_args":[], "outputs":[{"binary":{"register":0},"spec":{"return":0}}],
        "binary_exit":{"indirect":{"address":"0x08000200","mode":"arm"}}, "binary_bus":"gba", "spec_bus":"flat"
    }).to_string())?;
    let out = custom_ir(&["verify", "--rom", rom.to_str().ok_or("rom")?, "--entry", "0x08000100", "--mode", "arm",
        "--spec", spec.to_str().ok_or("spec")?, "--contract", contract.to_str().ok_or("contract")?, "--require", "exact-total"]);
    std::fs::remove_dir_all(dir)?;
    assert!(out.status.success(), "{} {}", text(&out.stdout), text(&out.stderr));
    Ok(())
}
#[test]
fn verify_exit_status_is_the_verdict_even_when_stdout_closes() {
    let dir = std::env::temp_dir().join(format!("custom-ir-verify-pipe-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let witness = dir.join("witness.json");
    let witness_arg = witness.to_str().expect("UTF-8 temporary path");
    let mismatch = custom_ir_into(closed_pipe(),
        &["verify", "--demo", "GetCameraCoords", "--mutant", "--counterexample", witness_arg]);
    assert_eq!(mismatch.status.code(), Some(1), "{}", text(&mismatch.stderr));
    // The check ran to completion: the requested counterexample file exists.
    assert!(std::fs::read_to_string(&witness).expect("counterexample file").contains("inputs"));
    for (flags, kind) in [(vec!["--replay",witness_arg],"replay"),(vec!["--fuzz","--cases","4"],"differential")] {
        let run = custom_ir(&[&["verify","--demo","GetCameraCoords","--require","exact-total","--format","json"][..], &flags].concat());
        assert_eq!(run.status.code(),Some(2),"{}",text(&run.stderr));
        let json: serde_json::Value = serde_json::from_slice(&run.stdout).expect("verify JSON");
        assert_eq!(json["evidence_kind"], kind); assert_ne!(json["termination"], "proved");
    }
    let error = custom_ir_into(closed_pipe(),
        &["verify", "--demo", "GetCameraCoords", "--replay", dir.join("missing.json").to_str().expect("UTF-8")]);
    assert_eq!(error.status.code(), Some(2), "{}", text(&error.stderr));
    let proved = custom_ir_into(closed_pipe(), &["verify", "--demo", "GetCameraCoords"]);
    assert_eq!(proved.status.code(), Some(0), "{}", text(&proved.stderr));
    std::fs::remove_dir_all(&dir).expect("remove temporary directory");
    // Any other stdout failure is still an error, never a verdict.
    if Path::new("/dev/full").exists() {
        let full = File::options().write(true).open("/dev/full").expect("/dev/full");
        let failed = custom_ir_into(full, &["verify", "--demo", "GetCameraCoords", "--mutant"]);
        assert_eq!(failed.status.code(), Some(2), "{}", text(&failed.stderr));
    }
}

/// `x * x` modulo 4 is never 2: only bit-level reasoning shows it. Printed as bb0..bb4
/// with %0 = x, %1 = x * x, %2 = low bits, %4 = x > 200.
const SQUARES: &str = "fn @squares(%x: bv8) -> bv8 {
  entry:
    %square: bv8 = mul %x, %x
    %low: bv8 = and %square, 3:bv8
    %two: bv1 = eq %low, 2:bv8
    br_if %two, impossible, possible
  impossible:
    ret 0:bv8
  possible:
    %big: bv1 = ult 200:bv8, %x
    br_if %big, large, small
  large:
    ret %x
  small:
    ret %low
}";

#[test]
fn check_exit_status_is_proved_refuted_or_unknown() {
    let dir = std::env::temp_dir().join(format!("custom-ir-check-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let ir = dir.join("squares.ir");
    std::fs::write(&ir, SQUARES).expect("write IR");
    let ir = ir.to_str().expect("UTF-8 temporary path");
    let run = |queries: &[&str]| custom_ir(&[&["check", "--ir", ir][..], queries].concat());

    let holds = run(&["--reach", "bb3", "--bounds", "bb4:%2", "--assert", "bb4:%2<=1", "--assert", "bb3:%0 > 200"]);
    assert_eq!(holds.status.code(), Some(0), "{}{}", text(&holds.stdout), text(&holds.stderr));
    let body = text(&holds.stdout);
    for line in ["reach bb3: REACHABLE; witness params [", "bounds bb4:%2: unsigned [0x0, 0x1]", "complete",
        "assert bb4: %2 <= 0x1: PROVED", "assert bb3: %0 > 0xc8: PROVED"] {
        assert!(body.contains(line), "lacks {line:?}:\n{body}");
    }
    let structured = run(&["--format","json","--bounds","bb4:%2","--assert","bb4:%2==0"]);
    assert_eq!(structured.status.code(),Some(1));
    let report: serde_json::Value = serde_json::from_slice(&structured.stdout).expect("check JSON");
    assert_eq!(report["observations"][0]["outer"]["unsigned"],serde_json::json!([0,1]));
    assert_eq!(report["observations"][1]["witness"]["values"][0],"0x1");
    let refuted = run(&["--reach", "bb3", "--reach", "bb1", "--assert", "bb4:%2==0"]);
    assert_eq!(refuted.status.code(), Some(1), "{}", text(&refuted.stderr));
    let body = text(&refuted.stdout);
    assert!(body.contains("reach bb1: UNREACHABLE (proved)"), "{body}");
    assert!(body.contains("assert bb4: %2 == 0x0: COUNTEREXAMPLE %2 = 0x1; params ["), "{body}");
    // One query that runs out of budget makes the whole run inconclusive.
    let unknown = run(&["--reach", "bb1", "--assert", "bb4:%2<=1", "--max-ticks", "1", "--max-calls", "1"]);
    let body = text(&unknown.stdout);
    assert_eq!(unknown.status.code(), Some(2), "{body}{}", text(&unknown.stderr));
    assert!(body.contains("assert bb4: %2 <= 0x1: UNKNOWN (tick limit)"), "{body}");
    let partial = run(&["--bounds", "bb4:%2", "--max-calls", "1"]);
    let body = text(&partial.stdout);
    assert!(body.contains("partial (call limit): bounds sound"), "{body}{}", text(&partial.stderr));
    let emitted = run(&["--emit-ir"]);
    assert!(emitted.status.success() && text(&emitted.stdout).contains("  bb4:"), "{}", text(&emitted.stderr));
    for (args, reason) in [
        (&["--reach", "bb9"][..], "block 9 does not exist"),
        (&["--assert", "bb4:%2==256"], "does not fit"),
        (&["--bounds", "bb4:%9"], "not in scope"),
        (&["--reach", "4"], "expected a block bbN"),
        (&["--reach", "bb1", "--inline-depth", "1"], "--inline-depth require --real"),
        (&["--reach", "bb1", "--inline-depth", "deep"], "--inline-depth"),
        (&["--reach", "bb1", "--callee-summary", "project"], "--callee-summary requires a machine image"),
        (&[], "no query"),
    ] {
        let error = run(args);
        assert_eq!(error.status.code(), Some(2), "{args:?}");
        assert!(text(&error.stderr).contains(reason), "{args:?}: {}", text(&error.stderr));
    }
    std::fs::remove_dir_all(&dir).expect("remove temporary directory");
    let real = custom_ir(&["check", "--real", "--symbol", "CalculateChecksum", "--reach", "bb0"]);
    assert_eq!(real.status.code(), Some(2));
    assert!(text(&real.stderr).contains("POKEEMERALD_DIR"), "{}", text(&real.stderr));
}

#[test]
fn check_loop_bounds_are_outer_only_in_text_and_json() {
    let dir = std::env::temp_dir().join(format!("custom-ir-loop-bounds-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let ir = dir.join("loop.ir");
    std::fs::write(&ir, "fn @scan(%skip: bv1) -> bv8 {
        entry:
            br_if %skip, early, start
        early:
            jump exit(2:bv8)
        start:
            jump header(0:bv8)
        header(%i: bv8):
            %more: bv1 = ult %i, 8:bv8
            br_if %more, next, done
        next:
            %new: bv8 = add %i, 1:bv8
            jump header(%new)
        done:
            jump exit(%i)
        exit(%ret: bv8):
            ret %ret
    }").expect("write IR");
    let ir = ir.to_str().expect("UTF-8 path");
    let body = custom_ir(&["check", "--ir", ir, "--bounds", "exit:%ret"]);
    assert_eq!(body.status.code(), Some(0), "{}", text(&body.stderr));
    let body = text(&body.stdout);
    assert!(body.contains("unsigned [0x2, 0x8]") && body.contains("outer only (inductive overapproximation)"), "{body}");
    assert!(!body.contains("witnesses"), "{body}");
    let structured = custom_ir(&["check", "--ir", ir, "--format", "json", "--bounds", "exit:%ret"]);
    assert_eq!(structured.status.code(), Some(0), "{}", text(&structured.stderr));
    let report: serde_json::Value = serde_json::from_slice(&structured.stdout).expect("check JSON");
    let row = &report["observations"][0];
    assert_eq!(row["outer"]["unsigned"], serde_json::json!([2, 8]));
    assert_eq!(row["verdict"], "sound_outer_bounds");
    assert_eq!(row["evidence_kind"], "inductive_projection");
    assert_eq!(row["projection_exact"], false);
    assert_eq!(row["values"], serde_json::json!([]));
    std::fs::remove_dir_all(&dir).expect("remove temporary directory");
}

/// `less` (bb1) runs when `%a <u %b` and defines `%next` (%4); `negative` (bb3) when
/// `%a <s 0`. `%w` (%2) is wider than the bytes `%a` (%0) and `%b` (%1).
const PAIR: &str = "fn @pair(%a: bv8, %b: bv8, %w: bv16) -> bv8 {
  entry:
    %lt: bv1 = ult %a, %b
    br_if %lt, less, done
  less:
    %next: bv8 = add %a, 1:bv8
    ret %next
  done:
    %neg: bv1 = slt %a, 0:bv8
    br_if %neg, negative, other
  negative:
    ret %a
  other:
    ret %b
}";

#[test]
fn check_asserts_signed_comparisons_and_value_pairs() {
    let dir = std::env::temp_dir().join(format!("custom-ir-check-pair-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let ir = dir.join("pair.ir");
    std::fs::write(&ir, PAIR).expect("write IR");
    let ir = ir.to_str().expect("UTF-8 temporary path");
    let run = |queries: &[&str]| custom_ir(&[&["check", "--ir", ir][..], queries].concat());

    let holds = run(&[
        "--assert", "negative:%a s< 0", "--assert", "bb3:%0 s<= -1", "--assert", "negative:%a s>= -0x80",
        "--assert", "negative:%a >=u 0x80", "--assert", "less:%a <u %b", "--assert", "less:%next <=u %1",
        "--assert", "bb4:%0 >= %b", "--assert", "negative:%a >u 127",
    ]);
    let body = text(&holds.stdout);
    assert_eq!(holds.status.code(), Some(0), "{body}{}", text(&holds.stderr));
    for line in [
        "assert bb3 (negative): %0 (%a) s< 0: PROVED",
        "assert bb3: %0 s<= -1: PROVED",
        "assert bb3 (negative): %0 (%a) s>= -128: PROVED",
        "assert bb3 (negative): %0 (%a) >= 0x80: PROVED",
        "assert bb1 (less): %0 (%a) < %1 (%b): PROVED",
        "assert bb1 (less): %4 (%next) <= %1: PROVED",
        "assert bb4: %0 >= %1 (%b): PROVED",
        "assert bb3 (negative): %0 (%a) > 0x7f: PROVED",
    ] {
        assert!(body.contains(line), "lacks {line:?}:\n{body}");
    }
    let refuted = run(&["--assert", "negative:%a s> -128", "--assert", "less:%a s< %b"]);
    let body = text(&refuted.stdout);
    assert_eq!(refuted.status.code(), Some(1), "{body}{}", text(&refuted.stderr));
    assert!(body.contains("assert bb3 (negative): %0 (%a) s> -128: COUNTEREXAMPLE %0 = 0x80; params [0x80, "), "{body}");
    // Both compared values: %a below %b unsigned, not signed, so %b has its sign bit set.
    let line = body.lines().find(|l| l.starts_with("assert bb1 (less): %0 (%a) s< %1 (%b): COUNTEREXAMPLE %0 = 0x")).unwrap_or_else(|| panic!("{body}"));
    let values: Vec<u64> = line.split("; ").take(2).map(|part| {
        let hex = part.rsplit("= 0x").next().unwrap_or_else(|| panic!("{line}"));
        u64::from_str_radix(hex, 16).unwrap_or_else(|_| panic!("{line}"))
    }).collect();
    assert!(values[0] < values[1] && values[1] >= 0x80 && (values[0] < 0x80 || values[0] >= values[1]), "{line}");
    assert!(line.contains("%1 = 0x"), "{line}");
    for (args, reason) in [
        (&["--assert", "less:%a == %w"][..], "different widths: 8 and 16 bits"),
        (&["--assert", "negative:%a == %next"], "%4 is not in scope at the terminator of bb3"),
        (&["--assert", "negative:%next == 1"], "%4 is not in scope at the terminator of bb3"),
        (&["--assert", "negative:%a s< 128"], "does not fit the 8-bit operand of s<: -128..=127"),
        (&["--assert", "negative:%a < -1"], "does not fit the 8-bit operand of <: 0..=255"),
        (&["--assert", "negative:%a == -129"], "does not fit"),
        (&["--assert", "negative:%a s<"], "invalid assertion constant"),
        (&["--assert", "negative:%a => 1"], "expected an operator"),
        (&["--assert", "negative:%a == %nothing"], "unknown value \"%nothing\""),
        (&["--assert", "negative:%as<0"], "hint: add a space before signed operators like '%v s< 0'"),
    ] {
        let error = run(args);
        assert_eq!(error.status.code(), Some(2), "{args:?}");
        assert!(text(&error.stderr).contains(reason), "{args:?}: {}", text(&error.stderr));
    }
    std::fs::remove_dir_all(&dir).expect("remove temporary directory");
}

#[test]
fn check_accepts_source_labels_and_value_names() {
    let dir = std::env::temp_dir().join(format!("custom-ir-check-names-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let ir = dir.join("squares.ir");
    std::fs::write(&ir, SQUARES).expect("write IR");
    // The label `bb2` names the fourth block, so `bb2` is ambiguous in this file.
    let ambiguous = dir.join("ambiguous.ir");
    std::fs::write(
        &ambiguous,
        "fn @f(%x: bv1) -> bv8 {\n entry:\n br_if %x, bb2, other\n other:\n jump spare\n spare:\n ret 2:bv8\n bb2:\n ret 1:bv8\n}",
    )
        .expect("write IR");
    let ir = ir.to_str().expect("UTF-8 temporary path");
    let run = |file: &str, queries: &[&str]| custom_ir(&[&["check", "--ir", file][..], queries].concat());

    let named = run(ir, &["--reach", "large", "--bounds", "small:%low", "--assert", "large:%x > 200", "--assert", "bb4:%2<=1"]);
    let body = text(&named.stdout);
    assert_eq!(named.status.code(), Some(0), "{body}{}", text(&named.stderr));
    for line in ["reach bb3 (large): REACHABLE; witness params [", "bounds bb4 (small):%2 (%low): unsigned [0x0, 0x1]",
        "assert bb3 (large): %0 (%x) > 0xc8: PROVED", "assert bb4: %2 <= 0x1: PROVED"] {
        assert!(body.contains(line), "lacks {line:?}:\n{body}");
    }
    let refuted = run(ir, &["--reach", "impossible", "--assert", "small:%low == 0"]);
    let body = text(&refuted.stdout);
    assert_eq!(refuted.status.code(), Some(1), "{body}");
    assert!(body.contains("reach bb1 (impossible): UNREACHABLE (proved)"), "{body}");
    assert!(body.contains("assert bb4 (small): %2 (%low) == 0x0: COUNTEREXAMPLE %2 = 0x1"), "{body}");
    let ambiguous = ambiguous.to_str().expect("UTF-8 temporary path");
    for (file, args, reason) in [
        (ir, &["--reach", "nowhere"][..], "expected a block bbN or a block label"),
        (ir, &["--bounds", "small:%nothing"], "unknown value \"%nothing\""),
        (ir, &["--assert", "small:low"], "unknown register \"low\": expected regN"),
        (ambiguous, &["--reach", "bb2"], "ambiguous block \"bb2\""),
    ] {
        let error = run(file, args);
        assert_eq!(error.status.code(), Some(2), "{args:?}");
        assert!(text(&error.stderr).contains(reason), "{args:?}: {}", text(&error.stderr));
    }
    // Labels that match their own printed number are not ambiguous.
    let same = run(ambiguous, &["--reach", "bb3", "--reach", "other"]);
    assert_eq!(same.status.code(), Some(0), "{}{}", text(&same.stdout), text(&same.stderr));
    // Nor are labels spelled like a block number that does not exist.
    let lone = dir.join("lone.ir");
    std::fs::write(&lone, "fn @f() -> () {\n bb9:\n ret\n}").expect("write IR");
    let lone = run(lone.to_str().expect("UTF-8 temporary path"), &["--reach", "bb9"]);
    assert_eq!(lone.status.code(), Some(0), "{}{}", text(&lone.stdout), text(&lone.stderr));
    assert!(text(&lone.stdout).contains("reach bb0 (bb9): REACHABLE"), "{}", text(&lone.stdout));
    // Or a block number too large to print.
    let huge = dir.join("huge.ir");
    std::fs::write(&huge, "fn @f() -> () {\n bb4294967296:\n ret\n}").expect("write IR");
    let huge = run(huge.to_str().expect("UTF-8 temporary path"), &["--reach", "bb4294967296"]);
    assert_eq!(huge.status.code(), Some(0), "{}{}", text(&huge.stdout), text(&huge.stderr));
    assert!(text(&huge.stdout).contains("reach bb0 (bb4294967296): REACHABLE"), "{}", text(&huge.stdout));
    std::fs::remove_dir_all(&dir).expect("remove temporary directory");
}
