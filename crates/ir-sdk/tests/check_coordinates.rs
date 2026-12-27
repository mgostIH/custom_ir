//! Observed incoming values are explicit query premises, not universal facts.
use ir_index::WorkspaceSession;
use ir_sdk::{
    Elf64, N64, Pe64, Program,
    check::N64Selector,
    index::{IndexBuildRequest, IndexOutput},
};
use serde_json::json;
use std::{fs, path::PathBuf};
#[path = "eval_support/elf.rs"]
#[allow(dead_code)]
mod eval_elf;
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code)]
mod pe_fixture;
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
fn boot_payload(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}
fn split_pe() -> Vec<u8> {
    use pe_fixture::{
        CODE, ENTRY_RVA, Export, ExportTarget, ImportModule, ImportSymbol, PeBuilder,
    };
    let mut image = PeBuilder::new(true);
    image.entry = ENTRY_RVA;
    image.imports = vec![ImportModule {
        name: "external.dll",
        symbols: &[ImportSymbol::Name("visit")],
    }];
    let mut code = vec![0xcc; 0x120];
    let mut function = |offset: usize, name, bytes: &[u8]| {
        code[offset..offset + bytes.len()].copy_from_slice(bytes);
        image.exports.push(Export {
            name: Some(name),
            ordinal: image.exports.len() as u32 + 1,
            target: ExportTarget::Code(ENTRY_RVA + offset as u32),
        });
    };
    // Same eager slot (RVA 0x2100), used as an argument, a call target,
    // a return value, a jump target, and a branch condition respectively.
    function(
        0,
        "data_call",
        &[
            0x48, 0x83, 0xec, 0x28, 0x48, 0x8b, 0x0d, 0xf5, 0x10, 0, 0, 0xe8, 0x80, 0, 0, 0, 0x48,
            0x83, 0xc4, 0x28, 0xc3,
        ],
    );
    function(
        0x20,
        "open_call",
        &[
            0x48, 0x83, 0xec, 0x28, 0xff, 0x15, 0xd6, 0x10, 0, 0, 0xb9, 6, 0, 0, 0, 0xe8, 0x4c, 0,
            0, 0, 0x48, 0x83, 0xc4, 0x28, 0xc3,
        ],
    );
    function(
        0x40,
        "plain_call",
        &[
            0x48, 0x83, 0xec, 0x28, 0xb9, 8, 0, 0, 0, 0xe8, 0x32, 0, 0, 0, 0x48, 0x83, 0xc4, 0x28,
            0xc3,
        ],
    );
    function(
        0x60,
        "stub_call",
        &[
            0x48, 0x83, 0xec, 0x28, 0xe8, 0x47, 0, 0, 0, 0xb9, 7, 0, 0, 0, 0xe8, 0x0d, 0, 0, 0,
            0x48, 0x83, 0xc4, 0x28, 0xc3,
        ],
    );
    function(0x80, "scalar", &[0x48, 0x89, 0xc8, 0xc3]);
    function(0x90, "receive", &[0x48, 0x89, 0xc8, 0xc3]);
    function(
        0xa0,
        "read_slot",
        &[0x48, 0x8b, 0x05, 0x59, 0x10, 0, 0, 0xc3],
    );
    function(0xb0, "jump_slot", &[0xff, 0x25, 0x4a, 0x10, 0, 0]);
    function(
        0xc0,
        "test_slot",
        &[
            0x48, 0x83, 0x3d, 0x38, 0x10, 0, 0, 0, 0x74, 6, 0xb8, 1, 0, 0, 0, 0xc3, 0x31, 0xc0,
            0xc3,
        ],
    );
    // A caller of a static-only body must see an opaque result, while
    // retaining an independent argument assigned after the call.
    function(
        0xe0,
        "opaque_call",
        &[
            0x48, 0x83, 0xec, 0x28, 0xe8, 0xb7, 0xff, 0xff, 0xff, 0x48, 0x89, 0xc1, 0xba, 11, 0, 0,
            0, 0xe8, 0x0a, 0, 0, 0, 0x48, 0x83, 0xc4, 0x28, 0xc3,
        ],
    );
    function(0x100, "pair", &[0x48, 0x8d, 0x04, 0x11, 0xc3]);
    // mov rax,[rip+iat]; mov [rcx],rax; ret
    function(
        0x110,
        "store_slot",
        &[0x48, 0x8b, 0x05, 0xe9, 0x0f, 0, 0, 0x48, 0x89, 0x01, 0xc3],
    );
    image.section(".text", ENTRY_RVA, 0x200, CODE, code);
    image.build()
}
fn elf() -> Vec<u8> {
    let mut image = eval_elf::image();
    // Keep only the null symbol, three callers and their callee. Return RSI,
    // whose observed values 6 and 8 must not leak into an unconditional check.
    image[0x3520..0x3528].copy_from_slice(&(5u64 * 24).to_le_bytes());
    image[0x10c0..0x10c4].copy_from_slice(&[0x48, 0x89, 0xf0, 0xc3]);
    image
}
type Test = Result<(), Box<dyn std::error::Error>>;
#[test]
fn shared_numeric_admission_matrix() -> Test {
    let tmp = Temp::new();
    let path = tmp.0.join("snapshot");
    macro_rules! matrix {
        ($ty:ty,$build:ident,$bytes:expr,$name:expr,$offset:expr) => {{
            let mut bytes = $bytes;
            let p = Program::<$ty>::$build(bytes.clone())?;
            let mut req = IndexBuildRequest::new(&p);
            req.output = Some(IndexOutput::new(&path));
            let mut snapshot = req.build()?.artifact;
            let f = p.function_by_name($name)?;
            let mut index = WorkspaceSession::open(&path)?;
            let mut baseline = None;
            let mut conditional = None;
            for enabled in [false, true, true, false] {
                let q = f.check().bounds("return", "rax");
                if enabled {
                    let scoped = q.run_with_caller_ranges(&mut index)?;
                    let row = serde_json::to_value(&scoped.results()[0])?;
                    assert_eq!(row["outer"]["unsigned"], json!([6, 8]), "{row}");
                    assert_eq!(scoped.premise.ranges.sites, 3);
                    assert_eq!(scoped.premise.scope, "observed_callers_only");
                    assert!(!scoped.premise.ranges.callers_closed);
                    if let Some(previous) = conditional.replace(row.clone()) {
                        assert_eq!(previous, row);
                    }
                } else {
                    let row = q.run_one()?.into_record();
                    assert_ne!(row["outer"]["unsigned"], json!([6, 8]));
                    if let Some(previous) = baseline.replace(row.clone()) {
                        assert_eq!(previous, row);
                    }
                }
            }
            assert!(
                f.check()
                    .assert("return", "rax == 6")
                    .run_with_caller_ranges(&mut index)
                    .is_err()
            );
            assert!(
                f.check()
                    .assume_default_mxcsr()
                    .bounds("return", "rax")
                    .run_with_caller_ranges(&mut index)
                    .is_err()
            );
            bytes[$offset] ^= 1;
            let other = Program::<$ty>::$build(bytes)?;
            assert!(
                other
                    .function_by_name($name)?
                    .check()
                    .bounds("return", "rax")
                    .run_with_caller_ranges(&mut index)
                    .is_err()
            );
            drop(index);
            for alignment in [true, false] {
                let c = &mut snapshot.header.semantic_contract;
                c.assumptions.assume_aligned_loads = alignment;
                if !alignment {
                    c.admission.code_sha256 = Some([7; 32]);
                }
                snapshot.write(fs::File::create(&path)?)?;
                let mut changed = WorkspaceSession::open(&path)?;
                assert!(
                    f.check()
                        .bounds("return", "rax")
                        .run_with_caller_ranges(&mut changed)
                        .is_err()
                );
            }
        }};
    }
    matrix!(Elf64, from_elf_bytes, elf(), "decrypt", 0x10c2);
    matrix!(Pe64, from_pe_bytes, split_pe(), "scalar", 0x200);
    Ok(())
}
#[test]
fn boot_ranges_bind_aligned_aliases_project_code_and_payload() -> Test {
    let tmp = Temp::new();
    let mut bytes = boot_payload(&[
        0x27bd_ffe8,
        0xafbf_0014,
        0x0c00_108a,
        0x2404_0007,
        0x8fbf_0014,
        0,
        0x03e0_0008,
        0x27bd_0018,
        0,
        0,
        0x03e0_0008,
        0x3082_00ff,
        0,
        0,
    ]);
    let p = Program::<N64>::from_n64_bytes(bytes.clone())?;
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(tmp.0.join("manifest.json"),json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32","code":[{"context":0,"start":0xffff_ffff_8000_4200u64,"end":0xffff_ffff_8000_4230u64}]}).to_string())?;
    let project = ir_analysis::project::Project::load(&tmp.0)?;
    let path = tmp.0.join("boot.index");
    for scoped in [false, true] {
        let mut req = IndexBuildRequest::new(&p);
        req.project = scoped.then(|| tmp.0.clone());
        req.output = Some(IndexOutput::new(&path));
        let snapshot = req.build()?.artifact;
        assert!(snapshot.header.semantic_contract.boot_rodata.is_empty());
        let mut session = WorkspaceSession::open(&path)?;
        for at in ["0x80004228", "0xffffffff80004228"] {
            let f = p.fr0_function(N64Selector::Auto(at).resolve(None)?.address().pc)?;
            let builder = || {
                let q = f.check().bounds("return", "$v0");
                if scoped { q.project(&project) } else { q }
            };
            let result = builder().run_with_caller_ranges(&mut session)?;
            let row = serde_json::to_value(&result.results()[0])?;
            assert_eq!(row["outer"]["unsigned"], json!([7, 7]));
            assert!(result.premise.ranges.sites > 0);
            let e = builder()
                .assume_aligned_loads()
                .run_with_caller_ranges(&mut session)
                .err()
                .ok_or("accepted wrong alignment")?;
            assert!(e.to_string().contains("Alignment"), "{e}");
        }
        bytes[0x102f] ^= 1;
        let altered = Program::<N64>::from_n64_bytes(bytes.clone())?;
        assert!(
            altered
                .fr0_function(0xffff_ffff_8000_4228)?
                .check()
                .bounds("return", "$v0")
                .run_with_caller_ranges(&mut session)
                .is_err()
        );
        bytes[0x102f] ^= 1;
    }
    let f = p.fr0_function(0xffff_ffff_8000_4200)?;
    assert!(f.check().reach("0x80004200/ctx1").run().is_err());
    assert!(
        f.check()
            .depends_on("return", "$v0", "mem:0x100000000:1")
            .run()
            .is_err()
    );
    Ok(())
}
#[test]
fn project_entry_prefers_exact_label_over_qualified_syntax() -> Test {
    use arch_common::registers::mips::MIPS;
    use ir_analysis::project::Project;
    use ir_core::provenance::Address;
    let scratch = Temp::new();
    let facts = scratch.0.join("facts");
    fs::create_dir(&facts)?;
    let target = Address {
        context: MIPS,
        pc: 0xffff_ffff_8000_1000,
    };
    let literal = Address {
        context: MIPS,
        pc: 0xffff_ffff_8000_1200,
    };
    fs::write(
        scratch.0.join("manifest.json"),
        serde_json::to_vec(&serde_json::json!({
            "version": 1, "sha1": "0".repeat(40), "isa": "mips", "abi": "o32",
        }))?,
    )?;
    fs::write(
        facts.join("entries.jsonl"),
        format!(
            "{{\"address\":[0,{}],\"name\":\"handler\"}}\n\
             {{\"address\":[0,{}],\"name\":\"handler@0x80001000\"}}\n{{\"address\":[0,{}],\"name\":\"0x80001000\"}}\n",
            target.pc,
            literal.pc,
            literal.pc + 4,
        ),
    )?;
    let project = Project::load(&scratch.0)?;
    let project_entry = |name, project| N64Selector::Symbol(name).resolve(project);
    assert_eq!(
        project_entry("handler@0x80001000", Some(&project))?.address(),
        literal
    );
    assert!(project_entry("handler@0x80001200", Some(&project)).is_err());
    assert_eq!(
        project_entry("handler@0x80001000@0x80001200", Some(&project))?.address(),
        literal
    );
    assert_eq!(
        N64Selector::Symbol("0x80001000")
            .resolve(Some(&project))?
            .address(),
        Address {
            pc: literal.pc + 4,
            ..literal
        }
    );
    assert_eq!(
        N64Selector::Auto("0x80001000")
            .resolve(Some(&project))?
            .address(),
        target
    );
    Ok(())
}
