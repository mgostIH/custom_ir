//! Opt-in end-to-end checks of the x86-64 ELF frontend on the held-out
//! benchmark executables (`IR_BENCHMARKS_DIR`, holding `bin/*.elf`).
use std::{env, fs, path::PathBuf, process::Command};

fn bin(name: &str) -> PathBuf {
    let root = env::var_os("IR_BENCHMARKS_DIR").expect("IR_BENCHMARKS_DIR names the benchmark checkout");
    PathBuf::from(root).join("bin").join(name)
}

fn custom_ir(args: &[&str]) -> String {
    let run = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output().expect("custom-ir runs");
    let out = String::from_utf8_lossy(&run.stdout).into_owned();
    assert!(run.status.success(), "{args:?}\n{out}\n{}", String::from_utf8_lossy(&run.stderr));
    out
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

/// Index `elf` into the scratch directory; its `--stats` and the index path.
fn index(scratch: &Scratch, elf: &str) -> (String, String) {
    let out = scratch.0.join(format!("{elf}.index")).to_str().expect("UTF-8 path").to_owned();
    custom_ir(&["elf", bin(elf).to_str().expect("UTF-8 path"), "--index-all", "--index-out", &out]);
    (custom_ir(&["query", &out, "--stats"]), out)
}

#[test]
#[ignore = "requires the held-out x86-64 benchmark executables in IR_BENCHMARKS_DIR"]
fn benchmark_executables_index_with_named_tables_stubs_and_unwind_roots() {
    let scratch = Scratch(env::temp_dir().join(format!("custom-ir-x86-{}", std::process::id())));
    fs::create_dir_all(&scratch.0).expect("scratch directory");

    // A fixed-address executable: a symbol-named read-only table indexed by a byte.
    let (stats, rust) = index(&scratch, "rust_easy.elf");
    assert!(stats.starts_with("functions: 17 (failed 0,"), "{stats}");
    assert!(stats.contains("fixed addresses"), "{stats}");
    let crc = custom_ir(&["query", &rust, "--function", "crc16_ccitt"]);
    assert!(crc.contains("CRC16_TABLE+0x0) +0x0 bv16 stride 2 index 0..=255"), "{crc}");
    // Stripped: the unwind table's function starts root the same functions.
    let (stripped, _) = index(&scratch, "rust_easy.stripped.elf");
    assert!(stripped.starts_with("functions: 17 (failed 0,"), "{stripped}");

    // A position-independent executable calling imports through linkage stubs.
    let (stats, cpp) = index(&scratch, "cpp_hard.elf");
    assert!(stats.contains("(failed 0,"), "{stats}");
    assert!(stats.contains("position-independent, loaded at base 0x555555554000"), "{stats}");
    assert!(stats.contains("strong imports each bound to its own address"), "{stats}");
    let stub = custom_ir(&["query", &cpp, "--function", "strlen@plt"]);
    assert!(stub.contains("Function strlen@plt@"), "{stub}");
    // The stub's slot is bound and immutable: its jump is a tail call of the
    // import's own address, whose body the image does not hold.
    assert!(stub.contains("direct external (proved target, unavailable body) -> strlen@"), "{stub}");
}

#[test]
#[ignore = "requires the held-out x86-64 benchmark executables in IR_BENCHMARKS_DIR"]
fn rust_hard_v0_inherent_and_trait_impl_methods_resolve_at_the_scoped_tier() {
    let scratch = Scratch(env::temp_dir().join(format!("custom-ir-v0-{}", std::process::id())));
    fs::create_dir_all(&scratch.0).expect("scratch directory");
    let executable = bin("rust_hard.elf");
    let snapshots = scratch.0.join("rust.index");
    let snapshot = snapshots.to_str().expect("UTF-8 path");
    custom_ir(&["elf", executable.to_str().expect("UTF-8 path"), "--index-all", "--max-functions", "16",
        "--symbol", "Formatter25debug_tuple_field1_finish", "--symbol",
        "_RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec", "--index-out", snapshot]);
    for (scope, prefix, suffix) in [
        ("Formatter::debug_tuple_field1_finish", "_RNvM", "Formatter25debug_tuple_field1_finish"),
        ("PushConstOp::exec", "_RNvX", "9OpHandler4exec"),
    ] {
        let text = custom_ir(&["query", snapshot, "--function", scope, "--format", "json"]);
        let value: serde_json::Value = serde_json::from_str(&text).expect("function row");
        let name = value["function"]["name"].as_str().expect("raw symbol");
        assert!(name.starts_with(prefix) && name.ends_with(suffix), "{name}");
        assert!(value["function"]["component"]["result"]["body"].is_object(), "{value}");
    }
}

#[test]
#[ignore = "requires the held-out x86-64 benchmark executables in IR_BENCHMARKS_DIR"]
fn rust_eh_personality_indexes_after_local_table_discovery() {
    let scratch = Scratch(env::temp_dir().join(format!("custom-ir-personality-{}", std::process::id())));
    fs::create_dir_all(&scratch.0).expect("scratch directory");
    let image = bin("rust_hard.elf");
    let snapshot = scratch.0.join("personality.index");
    let snapshot = snapshot.to_str().expect("UTF-8 path");
    let symbol = "rust_eh_personality";
    custom_ir(&["elf", image.to_str().expect("UTF-8 path"), "--index-all",
        "--max-functions", "1", "--symbol", symbol, "--index-out", snapshot]);
    let row = custom_ir(&["query", snapshot, "--function", symbol, "--format", "json"]);
    let value: serde_json::Value = serde_json::from_str(&row).expect("function row");
    assert_eq!(value["function"]["name"], symbol);
    assert!(value["function"]["component"]["result"]["body"].is_object(), "{row}");
}
