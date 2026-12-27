//! Held-out frontend and unwind controls over executable bytes only.
use ir_sdk::{Elf64, Program, index::IndexBuildRequest};
use std::{env, fs, path::PathBuf};
fn bin(name: &str) -> PathBuf {
    let root =
        env::var_os("IR_BENCHMARKS_DIR").expect("IR_BENCHMARKS_DIR names the benchmark checkout");
    PathBuf::from(root).join("bin").join(name)
}
struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..)
            .map(|n| parent.join(format!("sdk-guest-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            })
            .expect("temporary directory");
        Self(dir)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
type Test = Result<(), Box<dyn std::error::Error>>;
fn build(
    name: &str,
    roots: &[&str],
    limit: Option<usize>,
) -> Result<(Program<Elf64>, ir_index::Index), Box<dyn std::error::Error>> {
    let p = Program::<Elf64>::open_elf(bin(name))?;
    let mut req = IndexBuildRequest::new(&p);
    req.options.max_functions = limit;
    for symbol in roots {
        req.options
            .roots
            .push(p.function_by_name(symbol)?.address());
    }
    let result = req.build()?.artifact;
    Ok((p, result))
}
fn query(
    root: &Temp,
    index: &ir_index::Index,
    symbol: &str,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let path = root.0.join("snapshot");
    index.write(fs::File::create(&path)?)?;
    let mut session = ir_index::WorkspaceSession::open(&path)?;
    let mut out = Vec::new();
    session.query_json("--function", Some(symbol), &mut out)?;
    Ok(serde_json::from_slice(&out)?)
}
#[test]
#[ignore = "requires held-out IR_BENCHMARKS_DIR x86 executables"]
fn benchmark_executables_index_with_named_tables_stubs_and_unwind_roots() -> Test {
    let scratch = Temp::new();
    for name in ["rust_easy.elf", "rust_easy.stripped.elf"] {
        let (p, index) = build(name, &[], None)?;
        assert_eq!(index.functions.len(), 17);
        assert!(index.functions.iter().all(|f| f.failure().is_none()));
        assert_eq!(p.image().load_base(), 0);
        if name == "rust_easy.elf" {
            let crc = query(&scratch, &index, "crc16_ccitt")?;
            let evidence = crc.to_string();
            assert!(
                evidence.contains("CRC16_TABLE")
                    && evidence.contains("255")
                    && evidence.contains("stride"),
                "{crc}"
            );
        }
    }
    let (p, index) = build("cpp_hard.elf", &[], None)?;
    assert_eq!(p.image().load_base(), 0x5555_5555_4000);
    assert!(index.functions.iter().all(|f| f.failure().is_none()));
    let stub = query(&scratch, &index, "strlen@plt")?;
    assert_eq!(stub["function"]["name"], "strlen@plt");
    let row = index
        .functions
        .iter()
        .find(|f| f.name == "strlen@plt")
        .ok_or("stub")?;
    let sites = row
        .joined()
        .indirect_sites
        .as_ref()
        .ok_or("missing bound import")?;
    assert!(
        sites
            .iter()
            .any(|s| s.targets.len() == 1
                && !index.functions.iter().any(|f| f.entry == s.targets[0]))
    );
    Ok(())
}
#[test]
#[ignore = "requires held-out IR_BENCHMARKS_DIR x86 executables"]
fn rust_hard_v0_inherent_and_trait_impl_methods_resolve_at_the_scoped_tier() -> Test {
    let scratch = Temp::new();
    let (_, index) = build(
        "rust_hard.elf",
        &[
            "Formatter25debug_tuple_field1_finish",
            "_RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec",
        ],
        Some(16),
    )?;
    for (scope, prefix, suffix) in [
        (
            "Formatter::debug_tuple_field1_finish",
            "_RNvM",
            "Formatter25debug_tuple_field1_finish",
        ),
        ("PushConstOp::exec", "_RNvX", "9OpHandler4exec"),
    ] {
        let value = query(&scratch, &index, scope)?;
        let name = value["function"]["name"].as_str().expect("raw symbol");
        assert!(name.starts_with(prefix) && name.ends_with(suffix), "{name}");
        assert!(
            value["function"]["component"]["result"]["body"].is_object(),
            "{value}"
        );
    }
    Ok(())
}
#[test]
#[ignore = "requires held-out IR_BENCHMARKS_DIR x86 executables"]
fn rust_eh_personality_indexes_after_local_table_discovery() -> Test {
    let scratch = Temp::new();
    let symbol = "rust_eh_personality";
    let (_, index) = build("rust_hard.elf", &[symbol], Some(1))?;
    let value = query(&scratch, &index, symbol)?;
    assert_eq!(value["function"]["name"], symbol);
    assert!(
        value["function"]["component"]["result"]["body"].is_object(),
        "{value}"
    );
    Ok(())
}
