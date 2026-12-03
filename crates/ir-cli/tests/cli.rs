//! Process-level contract of the `custom-ir` binary: subcommand dispatch, exit
//! codes, and explicit real-ROM runs that fail instead of skipping.
use std::{
    path::PathBuf,
    process::{Command, Output},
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
fn help_and_unknown_commands() {
    let help = custom_ir(&["help"]);
    assert!(help.status.success());
    for command in ["inspect", "query", "verify", "n64"] {
        assert!(text(&help.stdout).contains(command), "{command}");
        let usage = custom_ir(&["help", command]);
        assert!(usage.status.success() && !usage.stdout.is_empty(), "help {command}");
        for flag in ["--help", "-h"] {
            let inline = custom_ir(&[command, flag]);
            assert!(inline.status.success() && !inline.stdout.is_empty(), "{command} {flag}: {}", text(&inline.stderr));
        }
    }
    let unknown = custom_ir(&["frobnicate"]);
    assert!(!unknown.status.success() && text(&unknown.stderr).contains("unknown command"));
    let no_source = custom_ir(&["n64"]);
    assert!(!no_source.status.success() && text(&no_source.stderr).contains("--rom PATH or --fixture"));
}
