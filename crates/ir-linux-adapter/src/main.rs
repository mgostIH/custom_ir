#![deny(unsafe_code)]

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod machine;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[allow(unsafe_code)]
mod sys;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn main() -> Result<(), ir_protocol::RuntimeError> {
    use std::{io, sync::{Arc, atomic::{AtomicBool, Ordering}}};
    use ir_protocol::transport::{CAP_HW_WATCHPOINT, CAP_MUTATE, CAP_OBSERVE, Capabilities, serve_mutable};

    let mut args = std::env::args_os().skip(1);
    match args.next().as_deref().and_then(std::ffi::OsStr::to_str) {
        Some("--help" | "-h") => {
            println!(
                "Usage: ir-linux-adapter <program> [args...]\n\
                 Headless Linux x86-64 ptrace IRPB v{} adapter (speaks IRPB on stdio).",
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
        let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_HW_WATCHPOINT)?;
        serve_mutable(input, output, &mut machine, caps)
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
