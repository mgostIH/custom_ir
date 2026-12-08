//! End-to-end PE32+ indexing and inspection through the real CLI.

#[path = "support/pe_fixture.rs"]
mod pe_fixture;

use std::{error::Error, fs, path::{Path, PathBuf}, process::{Command, Output}, sync::atomic::{AtomicUsize, Ordering}};

use ir_index::{EdgeKind, Index};
use pe_fixture::{ENTRY_RVA, FRAGMENT_RVA, IMAGE_BASE, PRIMARY_RVA, RELOC_RVA, fixture};
use serde_json::{Value, json};

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("custom-ir-pe-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn path_arg(path: &Path) -> &str { path.to_str().expect("UTF-8 test path") }

fn invoke(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args).env_remove("POKEEMERALD_DIR").output().expect("custom-ir runs")
}

fn custom_ir(args: &[&str]) -> String {
    let output = invoke(args);
    assert!(output.status.success(), "{args:?}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).expect("UTF-8 output")
}

#[test]
fn pe_indexes_direct_and_thunk_iat_calls_and_callee_free_argument_writes() -> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("fixture.exe");
    let first = scratch.0.join("first.index");
    let second = scratch.0.join("second.index");
    fs::write(&image, fixture(true))?;
    let image = path_arg(&image);
    let first = path_arg(&first);
    custom_ir(&["pe", image, "--index-all", "--index-out", first]);
    custom_ir(&["inspect", "--pe", image, "--index-all", "--index-out", path_arg(&second)]);
    let bytes = fs::read(first)?;
    assert_eq!(bytes, fs::read(second)?, "the alias and explicit PE index must be byte-identical");

    let index = Index::read(bytes.as_slice())?;
    assert_eq!(index.header.isa, "x86");
    assert_eq!(index.header.abi, "win64");
    let entry = index.functions.iter().find(|row| row.name == "entry_probe").expect("named entry row");
    assert_eq!(entry.entry.1, IMAGE_BASE + u64::from(ENTRY_RVA));
    assert!(entry.failure.is_none(), "{entry:?}");
    assert_eq!(entry.calls.len(), 2, "{entry:?}");
    let query = custom_ir(&["query", first, "--callees", "entry_probe"]);
    let targets = [("fixture-a.dll!Acquire", 8), ("fixture-b.dll!#17", 14)].map(|(name, offset)| {
        let label = index.objects.iter().find(|label| label.name == name).expect("import label");
        assert_eq!(label.size, 0);
        assert!(label.base >= IMAGE_BASE + u64::from(RELOC_RVA) + 0x1000);
        assert!(!index.functions.iter().any(|row| row.entry.1 == label.base));
        let edge = entry.calls.iter().find(|edge| edge.source.1 == entry.entry.1 + offset).expect("call at the instruction PC");
        assert_eq!(edge.kind, EdgeKind::DirectExternal);
        assert_eq!(edge.target.1, label.base);
        assert!(query.contains(&format!("direct external (proved target, unavailable body) -> {name}@")), "{query}");
        edge.target
    });
    assert_ne!(targets[0], targets[1]);

    // The ordinal-only export jumps to its own chained fragment, where it
    // writes to the first Win64 argument and returns without any callee.
    let writer = index.functions.iter().find(|row| row.entry.1 == IMAGE_BASE + u64::from(PRIMARY_RVA))
        .expect("ordinal export row");
    assert!(writer.failure.is_none() && !writer.effects.unknown_call, "{writer:?}");
    assert!(!writer.calls.iter().any(|edge| matches!(edge.kind, EdgeKind::Direct | EdgeKind::DirectExternal)));
    assert!(!index.functions.iter().any(|row| row.entry.1 == IMAGE_BASE + u64::from(FRAGMENT_RVA)));
    assert_eq!(writer.unlisted.entry, [0, 1], "{writer:?}");
    let rcx = arch_x86::WIN64.args[0].0;
    let field = writer.out_writes.iter().find(|field| (field.register, field.offset, field.bits) == (rcx, 8, 8))
        .expect("byte write through the first Win64 argument");
    let value = field.value.as_ref().expect("known field payload");
    assert_eq!(value.unsigned, (42, 42));
    Ok(())
}

#[test]
fn pe_check_and_inspect_share_the_loader_and_reject_mismatched_index_contracts() -> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("fixture.exe");
    let index = scratch.0.join("fixture.index");
    fs::write(&image, fixture(false))?;
    let image = path_arg(&image);
    let index = path_arg(&index);
    custom_ir(&["pe", image, "--index-all", "--index-out", index]);
    let live = ["inspect", "--pe", image, "--symbol", "entry_probe", "--format", "brief", "--index", index];
    let reused = custom_ir(&live);
    assert!(reused.contains("entry_probe"), "{reused}");

    let new_base = 0x1_8000_0000u64;
    let base_arg = format!("{new_base:#x}");
    for extra in [&["--base", &base_arg][..], &["--assume-default-mxcsr"]] {
        let output = invoke(&[live.as_slice(), extra].concat());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("another loader model"), "{extra:?}: {stderr}");
    }

    let relocated_entry = new_base + u64::from(ENTRY_RVA);
    let entry_arg = format!("{relocated_entry:#x}");
    for (entry, extra, assume) in [
        (json!("entry_probe"), &["--symbol", "entry_probe"][..], false),
        (json!(relocated_entry), &["--entry", &entry_arg, "--base", &base_arg, "--assume-default-mxcsr"][..], true),
    ] {
        let args = [&["check", "--pe", image, "--format", "json", "--emit-ir"][..], extra].concat();
        let report: Value = serde_json::from_str(&custom_ir(&args))?;
        assert_eq!(report["subject"]["source"]["pe"], image);
        assert_eq!(report["subject"]["isa"], "x86");
        assert_eq!(report["subject"]["entry"], entry);
        assert_eq!(report["contract"]["readonly_tables"], true);
        assert_eq!(report["contract"]["assume_default_mxcsr"], assume);
    }
    Ok(())
}
