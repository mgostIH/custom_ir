use std::process::{Command, Output};

fn launch(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args)
        .output()
        .expect("run custom-ir")
}

#[test]
fn retired_inspection_paths_are_not_silently_accepted() {
    for mode in ["ir", "cfg", "disasm", "bytes", "search"] {
        let output = launch(&["inspect", "--mode", mode]);
        assert_eq!(output.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&output.stderr).contains("unknown command"));
    }
    for flag in ["--pseudo-strict", "--root-only", "--real"] {
        let output = launch(&["pseudo", flag]);
        assert_eq!(output.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&output.stderr).contains(&format!("unknown option {flag}")));
    }
    let output = launch(&["pseudo", "--format", "pseudo"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("expected --format text|json"));
}

#[test]
fn pseudo_accepts_direct_and_explicit_elf_selectors() {
    let image = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/fixtures/link/host.elf");
    let positional = launch(&["pseudo", image, "host_fill", "--strict"]);
    let explicit = launch(&["pseudo", "--elf", image, "--symbol", "host_fill", "--strict"]);
    for output in [&positional, &explicit] {
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        assert!(String::from_utf8_lossy(&output.stdout).lines().any(|line| line.starts_with("fn ")));
    }
    assert_eq!(positional.stdout, explicit.stdout);
}
