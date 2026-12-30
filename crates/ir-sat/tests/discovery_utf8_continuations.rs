#![forbid(unsafe_code)]

use ir_sat::discovery::{
    ExtraByteTreatment, FrozenDfa, LearningBudget, PaddingPolicy, SignatureError, SignatureTable,
    StateId, WordArena, canonical_utf8_suffixes, strict_utf8_dfa,
};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{self, Command},
};

struct WorkDir(PathBuf);
impl Drop for WorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(cmd: &mut Command) {
    let status = cmd.status().expect("start fixture build or replay");
    assert!(status.success(), "{cmd:?} returned {status}");
}

// Keep arch-x86 and ir-image out of the SAT crate's dependency graph. Link
// the test driver with Cargo's public workspace artifacts, never a guessed
// hashed rlib or a locally reimplemented instruction decoder.
#[test]
fn compiled_originals_and_shared_finishes() -> Result<(), Box<dyn std::error::Error>> {
    let exe = env::current_exe()?;
    let path = exe.with_file_name(format!("utf8-l0-{}", process::id()));
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder.create(&path)?;
    let dir = WorkDir(path);
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let source = fixtures.join("strict_utf8.c");
    for (name, flags) in [
        ("exact", &[][..]),
        ("transformed", &["-DTRANSFORM_TAIL"][..]),
        ("padded", &["-DCALLER_PADDED"][..]),
        ("unmasked", &["-DCALLER_PADDED", "-DOMIT_TAIL_MASK"][..]),
    ] {
        run(
            Command::new(env::var_os("CC").unwrap_or_else(|| "cc".into()))
                .env("TMPDIR", &dir.0)
                .args([
                    "-std=c11",
                    "-O2",
                    "-march=x86-64",
                    "-mssse3",
                    "-mno-sse4.1",
                    "-mno-avx",
                    "-ffreestanding",
                    "-fno-builtin",
                    "-fno-tree-vectorize",
                    "-fno-stack-protector",
                    "-fno-tree-loop-distribute-patterns",
                    // Keep the scratch object separate from stack spills of
                    // hoisted vector constants across the recurrent marker.
                    "-fno-tree-loop-im",
                    "-fno-move-loop-invariants",
                    "-fno-tree-pre",
                    "-fno-gcse",
                    "-fno-unroll-loops",
                    "-fno-tree-ch",
                    // Do not require MULTIBYTENOP for alignment padding.
                    "-fno-align-loops",
                    "-fno-align-jumps",
                    "-fno-align-labels",
                    "-fno-align-functions",
                    "-fno-crossjumping",
                    "-fno-reorder-blocks",
                    "-fno-reorder-blocks-and-partition",
                    "-mno-red-zone",
                    "-nostdlib",
                    "-static",
                    "-fno-pie",
                    "-no-pie",
                    "-Wl,--build-id=none,-e,utf8_ssse3",
                ])
                .args(flags)
                .arg(&source)
                .arg("-o")
                .arg(dir.0.join(name)),
        );
    }
    let target = env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target"));
    let libs = target.join("debug");
    let driver = dir.0.join("driver");
    let mut cargo = Command::new(env!("CARGO"));
    cargo.args(["build", "--locked", "--offline", "--lib", "--message-format=json"]);
    let mut rustc = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    rustc.args(["--edition=2024", "-Dwarnings"]);
    for package in [
        "arch-common",
        "arch-x86",
        "ir-core",
        "ir-eval",
        "ir-image",
        "ir-passes",
        "ir-sat",
    ] {
        cargo.args(["-p", package]);
        let name = package.replace('-', "_");
        let path = libs.join(format!("lib{name}.rlib"));
        rustc
            .arg("--extern")
            .arg(format!("{name}={}", path.display()));
    }
    let output = cargo.output().expect("build utf8 driver libraries");
    assert!(
        output.status.success(),
        "cargo build failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    // Supply only the active dependency search paths emitted by Cargo so old
    // cached build/*/*/out directories on a shared target dir cannot overflow
    // the linker's command-line limit (ARG_MAX).
    let deps = libs.join("deps");
    if deps.is_dir() {
        rustc.arg("-L").arg(deps);
    } else {
        let mut search_dirs = std::collections::BTreeSet::new();
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            if !line.contains("\"reason\":\"compiler-artifact\"") {
                continue;
            }
            let Some(pos) = line.find("\"filenames\":[") else {
                continue;
            };
            let rest = &line[pos + "\"filenames\":[".len()..];
            let mut chars = rest.chars();
            let mut in_string = false;
            let mut current = String::new();
            let mut items = Vec::new();
            while let Some(ch) = chars.next() {
                if in_string {
                    match ch {
                        '\\' => match chars.next() {
                            Some('u') => {
                                let parse_hex4 = |chars: &mut std::str::Chars<'_>| -> u32 {
                                    let hex: String = chars.by_ref().take(4).collect();
                                    assert!(
                                        hex.len() == 4 && hex.bytes().all(|b| b.is_ascii_hexdigit()),
                                        "invalid JSON \\u escape {hex:?}"
                                    );
                                    u32::from_str_radix(&hex, 16)
                                        .expect("validated 4 ASCII hex digits")
                                };
                                let code = parse_hex4(&mut chars);
                                let decoded = if (0xD800..=0xDBFF).contains(&code) {
                                    assert_eq!(chars.next(), Some('\\'), "unpaired high surrogate");
                                    assert_eq!(chars.next(), Some('u'), "unpaired high surrogate");
                                    let low = parse_hex4(&mut chars);
                                    assert!(
                                        (0xDC00..=0xDFFF).contains(&low),
                                        "invalid low surrogate {low:#x}"
                                    );
                                    let scalar = 0x10000
                                        + (((code - 0xD800) << 10) | (low - 0xDC00));
                                    char::from_u32(scalar).expect("valid surrogate scalar")
                                } else {
                                    char::from_u32(code).expect("valid JSON unicode scalar")
                                };
                                current.push(decoded);
                            }
                            Some('"') => current.push('"'),
                            Some('\\') => current.push('\\'),
                            Some('/') => current.push('/'),
                            Some('b') => current.push('\u{0008}'),
                            Some('f') => current.push('\u{000c}'),
                            Some('n') => current.push('\n'),
                            Some('r') => current.push('\r'),
                            Some('t') => current.push('\t'),
                            Some(other) => panic!("unsupported JSON escape \\{other}"),
                            None => panic!("truncated JSON escape"),
                        },
                        '"' => {
                            in_string = false;
                            items.push(std::mem::take(&mut current));
                        }
                        other => current.push(other),
                    }
                } else {
                    match ch {
                        '"' => in_string = true,
                        ']' => break,
                        _ => {}
                    }
                }
            }
            for item in items {
                let artifact = Path::new(&item);
                if artifact
                    .extension()
                    .is_some_and(|e| e == "rlib" || e == "so" || e == "rmeta")
                    && let Some(parent) = artifact.parent()
                {
                    search_dirs.insert(parent.to_path_buf());
                }
            }
        }
        assert!(
            !search_dirs.is_empty(),
            "no active artifact search paths returned by cargo build"
        );
        for search in search_dirs {
            rustc.arg("-L").arg(search);
        }
    }
    run(rustc
        .arg(fixtures.join("utf8_driver.rs"))
        .arg("-o")
        .arg(&driver));
    run(Command::new(driver).arg(&dir.0));
    Ok(())
}

fn frozen(arena: &mut WordArena) -> FrozenDfa {
    let mut dfa = strict_utf8_dfa(arena).expect("UTF-8 reference");
    // Do not hand the six reference suffixes to the distinguisher.
    dfa.distinguishing_suffixes.truncate(1);
    FrozenDfa::freeze_with_certificate(17, dfa, arena).expect("valid DFA")
}

#[test]
fn blind_distinguishers_and_bottom() {
    let mut arena = WordArena::new(8, 4096);
    let dfa = frozen(&mut arena);
    let table = SignatureTable::derive(&dfa, LearningBudget::default()).expect("minimal DFA");
    let expected = canonical_utf8_suffixes(&mut arena).expect("fixture oracle");
    assert_eq!(
        table
            .experiments()
            .iter()
            .map(AsRef::as_ref)
            .collect::<Vec<&[u8]>>(),
        expected
            .iter()
            .map(|&id| arena.get(id).expect("word"))
            .collect::<Vec<_>>()
    );
    for (state, &id) in dfa.dfa().access_words.iter().enumerate() {
        let word = arena.get(id).expect("access word");
        let row: Vec<_> = table
            .experiments()
            .iter()
            .map(|e| dfa.accepts(&[word, e].concat()))
            .collect();
        assert_eq!(table.classify(&row), Some(StateId(state as u32)));
    }
    assert_eq!(table.classify(&[true; 6]), None);
    assert_eq!(table.classify(&[]), None);
}

#[test]
fn collisions_request_separation_or_minimization() {
    let mut arena = WordArena::new(8, 4096);
    let dfa = frozen(&mut arena);
    let budget = LearningBudget::default();
    assert!(
        matches!(SignatureTable::from_suffixes(&dfa, &[&[]], budget),
        Err(SignatureError::Collision { left: StateId(1), right: StateId(2), ref suffix }) if suffix == &[0x80])
    );
    let mut collapsed = dfa.dfa().clone();
    collapsed.transitions[2] = collapsed.transitions[1];
    let collapsed =
        FrozenDfa::freeze_with_certificate(18, collapsed, &arena).expect("reachable aliases");
    assert!(matches!(
        SignatureTable::derive(&collapsed, budget),
        Err(SignatureError::Equivalent {
            left: StateId(1),
            right: StateId(2)
        })
    ));
    for limit in [
        LearningBudget {
            max_suffixes: 5,
            ..budget
        },
        LearningBudget {
            max_word_len: 2,
            ..budget
        },
    ] {
        assert!(matches!(
            SignatureTable::derive(&dfa, limit),
            Err(SignatureError::Budget(_))
        ));
    }
}

#[test]
fn direct_overread_is_not_scratch_and_cannot_wrap() {
    let owned = PaddingPolicy::OwnedZeroedScratch { bytes: 16 };
    let caller = PaddingPolicy::CallerProvided {
        readable_after_end: 15,
        treatment: ExtraByteTreatment::Arbitrary,
    };
    for policy in [PaddingPolicy::NoExtraReads, owned, caller] {
        assert!(policy.allows_input_read(32, 16, 16));
        assert!(!policy.allows_input_read(32, usize::MAX, 2));
        assert!(!policy.allows_input_read(0, 0, 16));
        assert_eq!(policy.allows_input_read(1, 0, 16), policy == caller);
    }
}
