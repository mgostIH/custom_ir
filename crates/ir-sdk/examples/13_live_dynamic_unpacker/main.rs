//! Observe a live arithmetic specialization, detach its code and constant,
//! and compare the resulting function to a statically compiled reference.
//! Build `ir-linux-adapter`, then `cargo run -p ir-sdk --example 13_live_dynamic_unpacker`.
#![forbid(unsafe_code)]

#[cfg(all(feature = "live", target_os = "linux", target_arch = "x86_64"))]
mod app {
    use std::{
        fs,
        os::unix::fs::DirBuilderExt,
        path::{Path, PathBuf},
        process::Command,
    };

    use ir_sdk::{
        Program, Result, SdkError,
        frozen::{FrozenCode, FrozenCompareVerdict},
        live::{
            AddrSpan, CodeRange, CodeSnapshotRequest, CodeSpanKind, Coord, CoverageKind,
            IrpbVersion, LINUX_ADAPTER_ENV, Linux, LinuxLaunchConfig, MappingChange,
            MappingPermissions, Session, StopReason, locate_linux_adapter,
        },
        options::{PseudoStyle, StackLayout},
        target::{Elf64, X86Reg},
    };

    struct WorkDir(PathBuf);
    impl Drop for WorkDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn observe(program: &Program<Elf64>, path: &Path) -> Result<FrozenCode<Elf64>> {
        let adapter = if std::env::var_os(LINUX_ADAPTER_ENV).is_some() {
            locate_linux_adapter(None)?
        } else {
            // Cargo puts examples in PROFILE/examples, adapters in PROFILE.
            let exe = std::env::current_exe().map_err(|e| SdkError::io("current executable", e))?;
            let profile = exe
                .parent()
                .and_then(Path::parent)
                .ok_or("missing Cargo profile")?;
            locate_linux_adapter(Some(&profile.join("ir-linux-adapter")))?
        };
        let cfg = LinuxLaunchConfig {
            adapter: Some(adapter),
            ..LinuxLaunchConfig::default()
        };
        let mut session = Session::<Elf64, Linux>::launch_linux(program, path, &cfg)?;
        assert_eq!(session.irpb_version()?, IrpbVersion::V9);
        let invoke = program.function_by_name("invoke")?;
        let stop = session.continue_to_pc(Coord {
            context: 0,
            addr: invoke.pc(),
        })?;
        if !matches!(stop.reason, StopReason::ProbeHit(_)) {
            return Err(SdkError::analysis(format!(
                "expected a stop before the call, got {:?}",
                stop.reason
            )));
        }
        let journal = session.mapping_journal()?;
        let entry = journal
            .events()
            .iter()
            .find_map(|e| {
                if let MappingChange::ProtectionChanged {
                    span,
                    old: MappingPermissions::RW,
                    new: MappingPermissions::RX,
                    ..
                } = e.change
                {
                    Some(span.start)
                } else {
                    None
                }
            })
            .ok_or("missing RW -> RX observation")?;
        let call = session.step()?;
        let mut expected = invoke.address();
        expected.pc = entry;
        assert_eq!(call.location, session.contract().placement.target(expected));
        let request = CodeSnapshotRequest {
            spans: vec![
                CodeRange {
                    span: AddrSpan {
                        start: entry,
                        len: 4,
                    },
                    kind: CodeSpanKind::Executable { context: 0 },
                },
                CodeRange {
                    span: AddrSpan {
                        start: entry + 4096,
                        len: 4,
                    },
                    kind: CodeSpanKind::ReadOnly,
                },
            ],
        };
        let observed = session.capture_code(&request)?;
        assert_eq!(observed.coverage(), CoverageKind::JournalObserved);
        assert_eq!(observed.spans()[1].bytes, 7u32.to_le_bytes());
        let frozen = observed.into_frozen()?;
        assert_eq!(session.step_n(16)?.reason, StopReason::Exited(0));
        Ok(frozen)
    }

    pub fn run() -> Result<()> {
        let path = std::env::temp_dir().join(format!("ir-sdk-affine-{}", std::process::id()));
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&path)
            .map_err(|e| SdkError::io(path.display().to_string(), e))?;
        let dir = WorkDir(path);
        let bin = dir.0.join("affine");
        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("examples/13_live_dynamic_unpacker/affine.S");
        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
        let status = Command::new(&cc)
            .args(["-nostdlib", "-static", "-no-pie", "-Wl,--build-id=none"])
            .arg(source)
            .arg("-o")
            .arg(&bin)
            .status()
            .map_err(|e| SdkError::io(format!("Linux x86-64 compiler {cc:?} (set CC)"), e))?;
        if !status.success() {
            return Err(SdkError::analysis(format!("compiler exited with {status}")));
        }
        let program = Program::<Elf64>::open_elf(&bin)?;
        let frozen = observe(&program, &bin)?;
        let function = frozen.entry_function()?;
        let lifted = function.lift()?;
        let pseudo = lifted.pseudo_listing(PseudoStyle::BestEffort)?;
        assert!(!pseudo.text.trim().is_empty());
        println!("pseudo v2:\n{}", pseudo.text);
        let verdict = function
            .compare_against_program(program.function_by_name("reference")?)
            .private_stack(X86Reg::RSP, StackLayout::new(256, 16, 8))
            .register(X86Reg::RAX)
            .run()?;
        let FrozenCompareVerdict::Conditional(proof) = verdict else {
            return Err(SdkError::analysis(format!(
                "expected conditional equivalence, got {verdict:?}"
            )));
        };
        println!(
            "13_live_dynamic_unpacker OK: RW -> RX, JournalObserved, {} spans, RAX: Conditional equivalence (entry {:#x})",
            frozen.spans().len(),
            proof.left_premise().base()
        );
        Ok(())
    }
}

#[cfg(all(feature = "live", target_os = "linux", target_arch = "x86_64"))]
fn main() -> ir_sdk::Result<()> {
    app::run()
}

#[cfg(not(all(feature = "live", target_os = "linux", target_arch = "x86_64")))]
fn main() {
    eprintln!("13_live_dynamic_unpacker requires Linux x86-64 and ir-sdk's live feature");
}
