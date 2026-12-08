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
