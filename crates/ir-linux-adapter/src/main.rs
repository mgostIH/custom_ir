#![deny(unsafe_code)]

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod machine;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[allow(unsafe_code)]
mod sys;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn main() -> Result<(), ir_protocol::RuntimeError> {
    use std::{io, sync::{Arc, atomic::{AtomicBool, Ordering}}};
    use ir_protocol::transport::{CAP_HW_WATCHPOINT, CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, serve};

    let mut args = std::env::args_os().skip(1);
    match args.next().as_deref().and_then(std::ffi::OsStr::to_str) {
        Some("--help" | "-h") => {
            println!(
                "Launch a Linux x86-64 ELF under ptrace for an IRPB v{} client.\n\
                 Usage: ir-linux-adapter ELF [ARG ...]\n\
                 Example via the client: custom-ir runtime probe --elf ./app --probe exec:main\n\n\
                 ELF is a path, not a PATH lookup. Remaining arguments go to the child.\n\
                 Run only trusted programs: the child is not sandboxed. It reads from\n\
                 /dev/null and sends stdout and stderr to adapter stderr. The adapter uses\n\
                 stdin and stdout for binary requests and replies, including register and\n\
                 memory writes. Closing the session kills a still-running child.\n\
                 Up to four aligned hardware watches of 1, 2, 4 or 8 bytes (write or read/write).\n\
                 IRPB_EVENT_LIMIT=1..8191 lowers the 8192-event queue limit (also 4 MiB).\n\
                 -h, --help shows this help. -V, --version prints adapter and protocol versions.",
                ir_protocol::transport::protocol::VERSION
            );
            return Ok(());
        }
        Some("--version" | "-V") => {
            println!(
                "ir-linux-adapter {} (IRPB v{})",
                env!("CARGO_PKG_VERSION"),
                ir_protocol::transport::protocol::VERSION
            );
            return Ok(());
        }
        _ => {}
    }

    let cancelled = Arc::new(AtomicBool::new(false));
    let serve = || {
        let (child, input, output) = sys::Tracee::launch(cancelled.clone())?;
        let mut machine = machine::LinuxPtraceMachine::new(child)?;
        let mut bits = CAP_OBSERVE | CAP_MUTATE | CAP_HW_WATCHPOINT;
        if ir_protocol::IrpbVersion::controller_offer() == ir_protocol::IrpbVersion::V9 {
            bits |= CAP_REVERSIBLE;
        }
        serve(input, output, &mut machine, Capabilities::from_bits(bits)?)
    };
    match serve() {
        _ if cancelled.load(Ordering::Relaxed) => Ok(()),
        Err(ir_protocol::RuntimeError::Io(e)) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
        result => result,
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn main() -> Result<(), &'static str> {
    Err("ir-linux-adapter requires Linux x86-64")
}
