use std::io::Write;
use std::process::{Command, Output, Stdio};

pub fn check(source: &str, assertions: &str) -> Output {
    let binary = std::env::var_os("LEAN_BIN").unwrap_or_else(|| "lean".into());
    let mut lean = Command::new(&binary)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|err| panic!("could not start {binary:?}: {err}"));
    let sent = {
        let mut input = lean.stdin.take().expect("piped Lean stdin");
        input
            .write_all(source.as_bytes())
            .and_then(|()| input.write_all(assertions.as_bytes()))
    };
    let output = lean.wait_with_output().expect("wait for Lean");
    assert!(
        output.status.success(),
        "Lean rejected the export:\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    sent.expect("send generated source and assertions to Lean");
    output
}
