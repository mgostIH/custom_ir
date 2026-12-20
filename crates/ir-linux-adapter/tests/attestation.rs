#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

use std::{fs, os::unix::fs::PermissionsExt, process::{Command, Stdio}};
use ir_protocol::MachineTarget;
use ir_protocol::{
    ImageContract, ImageDigest, ObservableMachine, Placement, RunUntil, RuntimeError,
    StopReason, transport::TransportMachine,
};

#[test]
fn hello_attests_the_kernel_selected_executable_not_the_launch_path() {
    // A shebang gives a deterministic discrepancy without a racy path-swap loop.
    let dir = std::env::temp_dir().join(format!("ir-exec-{}", std::process::id()));
    fs::create_dir(&dir).expect("isolated fixture");
    let script = dir.join("launch");
    fs::write(&script, b"#!/bin/true\n").expect("script");
    fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).expect("make executable");
    let executed = ImageDigest(ir_protocol::image_sha1(&fs::read("/bin/true").expect("interpreter")));
    let launch = ImageDigest(ir_protocol::image_sha1(&fs::read(&script).expect("script")));
    for sha1 in [launch, executed] {
        let mut adapter = Command::new(env!("CARGO_BIN_EXE_ir-linux-adapter")).arg(&script)
            .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("adapter");
        let expected = ImageContract {
            target: MachineTarget::X86_SYSV, sha1,
            placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: Vec::new() },
        };
        let reader = adapter.stdout.take().expect("protocol output");
        let writer = adapter.stdin.take().expect("protocol input");
        let connection = TransportMachine::connect(reader, writer, &expected);
        if sha1 == launch {
            assert!(matches!(connection, Err(RuntimeError::DigestMismatch { expected, actual })
                if expected == launch && actual == executed));
        } else {
            let mut machine = connection.expect("interpreter digest");
            assert_eq!(machine.run(RunUntil::Exit).expect("run").reason, StopReason::Exited(0));
        }
        assert!(adapter.wait().expect("adapter exit").success());
    }
    fs::remove_dir_all(dir).expect("cleanup");
}
