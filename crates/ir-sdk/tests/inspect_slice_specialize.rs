#[path = "inspect_support/eval_elf.rs"]
mod eval_elf;
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(
    dead_code,
    reason = "only PE fixture builders and imported-symbol types are needed"
)]
mod pe_fixture;
use InspectionFormat::{Ir, IrJson, Pseudo, SliceJson, Text};
use SliceDirection::{Backward, Forward};
use eval_elf::image;
use ir_analysis::project::Project;
use ir_core::ast::{Bits, Width};
use ir_sdk::{
    Elf64, Gba, Program,
    eval::{EvalBufferSpec, EvalResult, EvalStop, GuestEvalSpec, eval_image_ir, execute_eval},
    index::{IndexBuildRequest, IndexOutput},
    inspect::*,
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};
type Test<T = ()> = Result<T, Box<dyn std::error::Error>>;

#[test]
fn executable_specialization_never_admits_synthetic_import_bytes() -> Test {
    use pe_fixture::{
        CODE, ENTRY_RVA, IMAGE_BASE, ImportModule, ImportSymbol, PeBuilder, READ_WRITE,
    };
    let mut pe = PeBuilder::new(false);
    pe.entry = ENTRY_RVA;
    pe.imports = vec![ImportModule {
        name: "Fixture.DLL",
        symbols: &[ImportSymbol::Name("Acquire")],
    }];
    // mov rax,[rip+0x10f9]; ret. The aligned slot is in writable .rdata.
    pe.section(
        ".text",
        ENTRY_RVA,
        0x200,
        CODE,
        vec![0x48, 0x8b, 5, 0xf9, 0x10, 0, 0, 0xc3],
    );
    let mut bytes = pe.build();
    let section = bytes
        .windows(8)
        .position(|w| w == b".rdata\0\0")
        .ok_or("section header")?;
    bytes[section + 36..section + 40].copy_from_slice(&READ_WRITE.to_le_bytes());
    let p = Program::<ir_sdk::Pe64>::from_pe_bytes(bytes)?;
    let entry = p.function(IMAGE_BASE + u64::from(ENTRY_RVA))?.address();
    for include_initial_data in [false, true] {
        let mut query = Specialization::default();
        query.closed_image = true;
        query.include_initial_data = include_initial_data;
        let ir = inspect_image(
            p.image(),
            entry,
            &InspectionOptions {
                specialize: Some(query),
                format: Ir,
                ..Default::default()
            },
        )?;
        let spec = GuestEvalSpec {
            entry,
            include_initial_data,
            ..Default::default()
        };
        let native = execute_eval(p.image(), spec.clone(), None)?;
        let replay = eval_image_ir(p.image(), spec, &ir, Default::default())?;
        assert!(matches!(native.stop, EvalStop::UnmappedRead { .. }));
        assert_eq!(native.stop, replay.stop);
    }
    Ok(())
}
fn special<'a>(binding: &str, format: InspectionFormat) -> Test<InspectionOptions<'a>> {
    let mut query = Specialization::default();
    if !binding.is_empty() {
        query.add(binding)?;
    }
    Ok(InspectionOptions {
        specialize: Some(query),
        format,
        ..Default::default()
    })
}
fn slice<'a>(direction: SliceDirection, spec: &str) -> Test<InspectionOptions<'a>> {
    Ok(InspectionOptions {
        direction_slice: Some(SliceQuery::new(direction, spec.into())?),
        format: SliceJson,
        ..Default::default()
    })
}
fn report(path: impl AsRef<Path>, selector: &str, options: &InspectionOptions<'_>) -> Test<String> {
    let path = path.as_ref();
    let elf;
    let gba;
    let image = if path.extension().is_some_and(|ext| ext == "gba") {
        gba = Program::<Gba>::open_gba(path, None)?;
        gba.image()
    } else {
        elf = Program::<Elf64>::open_elf(path)?;
        elf.image()
    };
    let entry = if let Some(at) = PcSelector::parse(selector) {
        GuestCodePc::resolve(image.abi(), at)?.address()
    } else if let Some((&at, _)) = options
        .resources
        .project
        .and_then(|p| p.entries.iter().find(|(_, name)| name.as_str() == selector))
    {
        at
    } else {
        let guest = ir_sdk::eval::Guest::new(image, None)?;
        guest.symbol(selector)?
    };
    Ok(inspect_image(image, entry, options)?)
}
fn structured(
    path: impl AsRef<Path>,
    selector: &str,
    options: &InspectionOptions<'_>,
) -> Test<Value> {
    Ok(serde_json::from_str(&report(path, selector, options)?)?)
}
fn replay(
    path: &Path,
    residual: &str,
    registers: &[(&str, u64)],
    buffer: Option<Vec<u8>>,
) -> Test<EvalResult> {
    let elf = Program::<Elf64>::open_elf(path)?;
    let guest = ir_sdk::eval::Guest::new(elf.image(), None)?;
    let mut spec = GuestEvalSpec {
        entry: elf.function(0x401370)?.address(),
        ..Default::default()
    };
    for &(name, val) in registers {
        spec.registers
            .insert(guest.register(name)?.id, Bits::from_u64(Width::B64, val));
    }
    if let Some(initial_bytes) = buffer {
        spec.buffers.push(EvalBufferSpec {
            reg: guest.register("rdi")?.id,
            name: "rdi".into(),
            size: initial_bytes.len(),
            initial_bytes,
            uninitialized: false,
        });
    }
    let original = execute_eval(elf.image(), spec.clone(), None)?;
    let result = eval_image_ir(elf.image(), spec, residual, Default::default())?;
    assert_eq!(original.stop, result.stop);
    assert_eq!(original.buffers, result.buffers);
    assert_eq!(original.defined_registers(), result.defined_registers());
    Ok(result)
}
fn verify_x86(f: &ir_core::ast::Function) -> Result<(), Box<dyn std::error::Error>> {
    use arch_common::registers::x86::{AF, CF, OF, PF, SF, ZF};
    use ir_core::{ast::Width, observation::*};
    let layout = ReplayLayout::new(
        [CF, PF, AF, ZF, SF, OF]
            .into_iter()
            .enumerate()
            .map(|(i, r)| StatusBinding::new(StatusSlot::new(i).expect("six slots"), r)),
        [Width::B64],
    )?;
    Ok(ir_core::verify::verify_with_layout(f, &layout)?)
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture(label: &str) -> std::io::Result<Scratch> {
    let scratch = Scratch(std::env::temp_dir().join(format!(
        "ir-slice-specialize-{}-{label}",
        std::process::id()
    )));
    fs::create_dir(&scratch.0)?;
    fs::write(scratch.0.join("fixture.elf"), image())?;
    Ok(scratch)
}

#[test]
fn bare_specialization_requests_precise_faults_on_the_arm_fixture()
-> Result<(), Box<dyn std::error::Error>> {
    let result: Value = serde_json::from_str(&inspect_fixture(
        EmbeddedFixture::Arm,
        None,
        &special("", IrJson)?,
    )?)?;
    assert_eq!(result["contracts"]["memory"], "PreciseFaults");
    assert_eq!(
        result["contracts"]["specialization"]["bindings"],
        serde_json::json!([])
    );
    Ok(())
}

#[test]
fn partial_relro_is_only_an_entry_fact_with_initial_data_enabled()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("partial-relro")?;
    let path = scratch.0.join("partial.elf");
    let mut bytes = eval_elf::eager_relro(30, 0, false); // DT_FLAGS without BIND_NOW
    bytes[16] = 2;
    fs::write(&path, bytes)?;
    for initial in [false, true] {
        let mut opts = special("rdi=0x402000", IrJson)?;
        let query = opts.specialize.as_mut().expect("specialization options");
        query.closed_image = true;
        query.include_initial_data = initial;
        let result = structured(&path, "read_frame", &opts)?;
        let meta = &result["contracts"]["specialization"];
        assert_eq!(meta["pruned_reads"], 0);
        assert_eq!(meta["folded_reads"], usize::from(initial));
    }
    Ok(())
}

#[test]
fn directional_slice_selects_one_lifted_symbol_with_a_matched_index()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("slice")?;
    let elf = scratch.0.join("fixture.elf");
    let idx = scratch.0.join("fixture.index");
    let program = Program::<Elf64>::open_elf(&elf)?;
    let mut request = IndexBuildRequest::new(&program);
    request.output = Some(IndexOutput::new(&idx));
    request.build()?;
    let index = read_index(program.image(), &idx, &InspectionOptions::default())?;
    for (flag, spec, direction) in [
        (Backward, "return", "backward"),
        (Forward, "reg:rdi", "forward"),
    ] {
        let mut opts = slice(flag, spec)?;
        opts.resources.index = Some(&index);
        let report = structured(&elf, "masked_result", &opts)?;
        assert_eq!(report["function"], "masked_result");
        assert_eq!(report["direction"], direction);
        assert!(
            report["seed_sites"]
                .as_array()
                .is_some_and(|s| !s.is_empty()),
            "{report}"
        );
        let rows = report["retained_sites"].as_array().ok_or("missing sites")?;
        assert!(
            rows.iter().any(|site| site["text"]
                .as_str()
                .is_some_and(|s| s.contains("write_reg[rax"))),
            "{report}"
        );
        assert!(
            report["input_regs"]
                .as_array()
                .is_some_and(|s| s.iter().any(|r| r["name"] == "rdi")),
            "{report}"
        );
    }
    let mut opts = slice(Backward, "pc:0x401355")?;
    opts.format = Text;
    assert!(report(&elf, "masked_result", &opts)?.contains("[0x401355/ctx"));
    Ok(())
}

#[test]
fn mutable_image_bytes_require_opt_in_and_disclose_the_premise()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("specialize")?;
    let elf = scratch.0.join("fixture.elf");
    let elf = elf.to_str().ok_or("ELF path")?;
    for (pointer, opt_in, folds) in [
        ("0x402000", false, 1),
        ("0x403000", false, 0),
        ("0x403000", true, 1),
        ("0x900000", true, 0),
    ] {
        let binding = format!("rdi={pointer}");
        let mut opts = special(&binding, IrJson)?;
        opts.specialize
            .as_mut()
            .expect("specialization options")
            .include_initial_data = opt_in;
        let result = structured(elf, "read_frame", &opts)?;
        let meta = &result["contracts"]["specialization"];
        assert_eq!(meta["include_initial_data"], opt_in, "{result}");
        assert_eq!(meta["folded_reads"], folds, "{result}");
        assert_eq!(meta["bindings"][0]["register"], "rdi");
        assert_eq!(meta["budget_hit"], false);
        let spans = meta["admitted_constant_spans"]
            .as_array()
            .ok_or("missing spans")?;
        assert_eq!(spans.iter().any(|s| s["start"] == "0x403000"), opt_in);
    }
    for format in [Text, Ir, Pseudo] {
        let text = report(elf, "opaque", &special("rdi=3", format)?)?;
        // Executable IR also folds status validity guards.
        let result = if format == Pseudo {
            "return 0x2a:bv64"
        } else {
            "write_reg[0, bv64] 42:bv64"
        };
        assert!(
            text.contains("entry bindings: rdi=3")
                && text.contains(result)
                && !text.contains("99:bv64"),
            "{text}"
        );
        if format != Pseudo {
            verify_x86(&ir_core::text::parse(&text)?)?;
        }
    }
    Ok(())
}

#[test]
fn invalid_selectors_conflicting_bindings_and_mixed_requests_fail_closed() -> Test {
    let scratch = fixture("reject")?;
    let path = scratch.0.join("fixture.elf");
    assert!(slice(Backward, "site:bb0:+1").is_err());
    assert!(special("rdi=0b1", Ir).is_err());
    for (binding, reason) in [
        ("no_register=3", "unknown architectural register"),
        ("rdi=18446744073709551616", "does not fit"),
    ] {
        let err = report(&path, "masked_result", &special(binding, Ir)?)
            .expect_err("invalid inspection request");
        assert!(err.to_string().contains(reason), "{err}");
    }
    let mut opts = special("rdi=3", Ir)?;
    opts.specialize
        .as_mut()
        .expect("specialization options")
        .add("rdi=4")?;
    assert!(
        report(&path, "masked_result", &opts)
            .expect_err("invalid inspection request")
            .to_string()
            .contains("conflicting")
    );
    opts.direction_slice = Some(SliceQuery::new(Backward, "return".into())?);
    assert!(report(&path, "masked_result", &opts).is_err());
    assert!(
        report(
            &path,
            "masked_result",
            &slice(Backward, "site:bb99999:term")?
        )
        .expect_err("invalid inspection request")
        .to_string()
        .contains("unknown slice seed")
    );
    Ok(())
}
fn synthetic_elf(
    scratch: &Scratch,
    code: &[u8],
    data: &[(usize, u64)],
) -> std::io::Result<PathBuf> {
    let path = scratch.0.join("fixture.elf");
    let mut bytes = image();
    bytes[0x1370..0x1370 + code.len()].copy_from_slice(code);
    // Replace the fixture's original symbol extent along with its code.
    let symbol = bytes[0x3600..0x3900]
        .as_chunks_mut::<24>()
        .0
        .iter_mut()
        .find(|sym| sym[8..16] == 0x401370u64.to_le_bytes())
        .expect("fixture symbol");
    symbol[16..].copy_from_slice(&(code.len() as u64).to_le_bytes());
    for &(offset, value) in data {
        bytes[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
    }
    fs::write(&path, bytes)?;
    Ok(path)
}

fn write_manifest(
    scratch: &Scratch,
    path: &std::path::Path,
    isa: &str,
    abi: &str,
    memory: Value,
) -> Result<(), Box<dyn std::error::Error>> {
    let digest = ir_image::hex_digest(arch_common::image_sha1(&fs::read(path)?));
    fs::write(
        scratch.0.join("manifest.json"),
        serde_json::to_vec(&serde_json::json!({
            "version":1,"sha1":digest,"isa":isa,"abi":abi,"memory":memory,
        }))?,
    )?;
    Ok(())
}

#[test]
fn closed_image_preserves_dynamic_byte_alias_and_store_fault()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("alias")?;
    // Store a word through the bound pointer, then a byte through a dynamic
    // pointer, and read the word. The two pointers can overlap.
    let image = synthetic_elf(
        &scratch,
        &[
            0xc7, 0x07, 0x44, 0x33, 0x22, 0x11, 0xc6, 0x06, 0xaa, 0x8b, 0x07, 0xc3,
        ],
        &[],
    )?;
    let mut opts = special("rdi=0x700000000000", Ir)?;
    let q = opts.specialize.as_mut().expect("specialization options");
    q.closed_image = true;
    q.saturate = true;
    let residual = report(&image, "401370", &opts)?;
    assert_eq!(residual, report(&image, "401370", &opts)?);
    for offset in [1, 4] {
        let result = replay(
            &image,
            &residual,
            &[("rsi", 0x700000000000 + offset)],
            Some(vec![0; 4]),
        )?;
        if offset == 1 {
            assert_eq!(result.stop, EvalStop::Returned);
            assert_eq!(
                result
                    .register(ir_sdk::X86Reg::RAX)
                    .expect("return value")
                    .low_u64(),
                0x1122aa44
            );
        } else {
            assert!(matches!(
                result.stop,
                EvalStop::UnmappedWrite {
                    addr: 0x700000000004,
                    pc: Some(Address { pc: 0x401376, .. }),
                    ..
                }
            ));
            assert_eq!(result.buffers["rdi"].bytes, [0x44, 0x33, 0x22, 0x11]);
        }
    }
    write_manifest(
        &scratch,
        &image,
        "x86",
        "sysv",
        serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]),
    )?;
    let project = Project::load(&scratch.0)?;
    opts.resources.project = Some(&project);
    assert!(report(&image, "401370", &opts).is_err());
    Ok(())
}
#[test]
fn project_mmio_retains_prior_fifo_read() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("fifo")?;
    let path = synthetic_elf(&scratch, &[0x8b, 0x07, 0x8b, 0x07, 0xc3], &[])?;
    write_manifest(
        &scratch,
        &path,
        "x86",
        "sysv",
        serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]),
    )?;
    let project = Project::load(&scratch.0)?;
    let mut opts = slice(Backward, "pc:0x401372")?;
    opts.resources.project = Some(&project);
    let result = structured(&path, "401370", &opts)?;
    assert_eq!(result["memory_policy"], "generic");
    assert!(
        result["memory_policy_reason"]
            .as_str()
            .is_some_and(|s| s.contains("project declares MMIO"))
    );
    let reads = result["memory_reads"].as_array().ok_or("missing reads")?;
    assert!(
        reads
            .iter()
            .any(|r| r["machine_pcs"][0]["pc"] == "0x401370"),
        "{result}"
    );
    assert!(
        reads
            .iter()
            .any(|r| r["machine_pcs"][0]["pc"] == "0x401372"),
        "{result}"
    );
    assert_eq!(result["entry_host_state"], true);
    Ok(())
}

#[test]
fn specialization_keeps_readonly_switch_cases_local() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("local-switch")?;
    // cmp edi,1; ja default; mov edi,edi; jmp [rdi*8 + table]; three cases.
    let path = synthetic_elf(
        &scratch,
        &[
            0x83, 0xff, 1, 0x77, 0x15, 0x89, 0xff, 0xff, 0x24, 0xfd, 0x40, 0x20, 0x40, 0, 0xb8,
            101, 0, 0, 0, 0xc3, 0xb8, 202, 0, 0, 0, 0xc3, 0xb8, 0x2f, 1, 0, 0, 0xc3,
        ],
        &[(0x2040, 0x40137e), (0x2048, 0x401384)],
    )?;
    for view in [
        InspectionView::Guided,
        InspectionView::Clean {
            private_stack: false,
        },
    ] {
        let mut opts = slice(Backward, "indirect@0x401377")?;
        opts.view = view;
        let report = structured(&path, "401370", &opts)?;
        assert_eq!(report["seed_sites"][0]["machine_pcs"][0]["pc"], "0x401377");
    }
    let text = report(&path, "401370", &special("rdi=1", Ir)?)?;
    let f = ir_core::text::parse(&text)?;
    verify_x86(&f)?;
    assert!(
        text.contains("202:bv64") && !text.contains("101:bv64") && !text.contains("303:bv64"),
        "{text}"
    );
    assert!(
        f.blocks
            .iter()
            .all(|b| !matches!(b.term, ir_core::ast::Term::BranchIf { .. })),
        "{text}"
    );
    Ok(())
}

#[test]
fn guided_slice_matches_folded_call_by_source() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("folded-call")?;
    // mov eax, consume; call rax; ret
    let path = synthetic_elf(
        &scratch,
        &[0xb8, 0x40, 0x11, 0x40, 0, 0xff, 0xd0, 0xc3],
        &[],
    )?;
    for view in [
        InspectionView::Guided,
        InspectionView::Clean {
            private_stack: false,
        },
    ] {
        let mut opts = slice(Backward, "indirect@0x401375")?;
        opts.view = view;
        let report = structured(&path, "401370", &opts)?;
        assert_eq!(report["seed_sites"][0]["machine_pcs"][0]["pc"], "0x401375");
    }
    Ok(())
}

#[test]
fn recursive_specialization_uses_the_generic_base_case() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("self-call")?;
    // test edi,edi; je base; xor edi,edi; call entry; ret; base: mov rax,rsi; ret
    let path = synthetic_elf(
        &scratch,
        &[
            0x85, 0xff, 0x74, 8, 0x31, 0xff, 0xe8, 0xf5, 0xff, 0xff, 0xff, 0xc3, 0x48, 0x89, 0xf0,
            0xc3,
        ],
        &[],
    )?;
    let path = path.to_str().ok_or("ELF path")?;
    let result = structured(path, "401370", &special("rdi=1", IrJson)?)?;
    let functions = result["functions"].as_array().ok_or("missing functions")?;
    assert_eq!(functions.len(), 1);
    assert_eq!(functions[0]["entry"]["pc"], "0x401370");
    let pseudo = report(path, "401370", &special("rdi=1", Pseudo)?)?;
    assert!(
        pseudo.contains("rsi") && pseudo.contains("@0x401370"),
        "{pseudo}"
    );
    assert!(!pseudo.contains("@0xffffffffffffffff"), "{pseudo}");
    Ok(())
}

#[test]
fn raw_project_selects_single_root_and_escapes_ir_header() -> Result<(), Box<dyn std::error::Error>>
{
    let scratch = fixture("raw")?;
    let path = scratch.0.join("test\r\nrom.gba");
    let mut bytes = vec![0; 0x108];
    bytes[0x100..0x104].copy_from_slice(&[7, 0x20, 0x70, 0x47]);
    bytes[0x104..0x108].copy_from_slice(&[9, 0x20, 0x70, 0x47]);
    fs::write(&path, bytes)?;
    write_manifest(
        &scratch,
        &path,
        "gba",
        "aapcs",
        serde_json::json!([{"kind":"mmio","start":67108864,"end":67108868}]),
    )?;
    let facts = scratch.0.join("facts");
    fs::create_dir(&facts)?;
    let context = arch_common::registers::gba::THUMB.0;
    fs::write(
        facts.join("entries.jsonl"),
        format!(
            "{{\"address\":[{context},134217984],\"name\":\"selected\"}}\n{{\"address\":[{context},134217988],\"name\":\"other\"}}\n"
        ),
    )?;
    let path = path.to_str().ok_or("ROM path")?;
    let project = Project::load(&scratch.0)?;
    let mut opts = slice(Backward, "return")?;
    opts.resources.project = Some(&project);
    opts.view = InspectionView::Clean {
        private_stack: true,
    };
    let result = structured(path, "selected", &opts)?;
    assert_eq!(result["function"], "selected");
    assert_eq!(result["memory_policy"], "generic");
    assert_eq!(result["frame_contract"], "AbiPrivateLocals");
    assert!(
        result["memory_policy_reason"]
            .as_str()
            .is_some_and(|reason| reason.starts_with("project declares MMIO ranges"))
    );
    assert!(
        result["view"]
            .as_str()
            .is_some_and(|view| view.contains("private_stack: true"))
    );
    let premise = result["private_stack_mem2reg"]
        .as_str()
        .ok_or("missing mem2reg premise")?;
    assert_eq!(premise, ir_analysis::view::PRIVATE_STACK_CONTRACT);
    opts.format = Text;
    let slice_text = report(path, "selected", &opts)?;
    assert!(
        slice_text.lines().any(|line| line == premise),
        "{slice_text}"
    );
    let mut opts = special("r0=3", Ir)?;
    opts.resources.project = Some(&project);
    let text = report(path, "08000101", &opts)?;
    let layout = ir_core::observation::ReplayLayout::new([], [ir_core::ast::Width::B32])?;
    ir_core::verify::verify_with_layout(&ir_core::text::parse(&text)?, &layout)?;
    assert!(
        text.contains("7:bv32") && !text.contains("9:bv32"),
        "{text}"
    );
    Ok(())
}

#[test]
fn specialization_lifts_local_switch_cases_with_function_symbols()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("symbol-switch")?;
    // An unsized root may jump to local cases that also have symbols.
    let path = scratch.0.join("fixture.elf");
    let mut bytes = image();
    bytes[0x1390..0x139f].copy_from_slice(&[
        0x83, 0xff, 1, 0x77, 9, 0x89, 0xff, 0xff, 0x24, 0xfd, 0x40, 0x20, 0x40, 0, 0xc3,
    ]);
    bytes[0x2040..0x2048].copy_from_slice(&0x401140u64.to_le_bytes());
    bytes[0x2048..0x2050].copy_from_slice(&0x401180u64.to_le_bytes());
    fs::write(&path, bytes)?;
    let text = report(path, "401390", &special("rdi=1", Ir)?)?;
    let f = ir_core::text::parse(&text)?;
    verify_x86(&f)?;
    assert!(text.contains("write_reg[0, bv64] 1:bv64"), "{text}");
    assert!(
        !text.contains("indirect_jump 0:bv32, 0x0000000000401180:bv64"),
        "{text}"
    );
    Ok(())
}

#[test]
fn specialization_lifts_a_call_resume_at_a_second_function_symbol()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("symbolic-resume")?;
    let path = scratch.0.join("fixture.elf");
    let mut image = image();
    // At 0x40113b: call forward to the separate leaf at 0x401180.
    // The following PC 0x401140 is itself a symbol, whose body writes the result.
    image[0x113b..0x1146].copy_from_slice(&[0xe8, 0x40, 0, 0, 0, 0xb8, 71, 0, 0, 0, 0xc3]);
    fs::write(&path, image)?;
    let text = report(path, "40113b", &special("rdi=1", Ir)?)?;
    let f = ir_core::text::parse(&text)?;
    verify_x86(&f)?;
    assert!(
        text.contains("call 0:bv32, 0x0000000000401180:bv64") && text.contains("71:bv64"),
        "{text}"
    );
    Ok(())
}

#[test]
fn mmio_policy_does_not_discover_a_tail_using_private_return_slot_isolation()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("mmio-tail")?;
    // mov [rdi],rsi; jmp to the independently named leaf at 0x401140.
    let image = synthetic_elf(
        &scratch,
        &[0x48, 0x89, 0x37, 0xe9, 0xc8, 0xfd, 0xff, 0xff],
        &[],
    )?;
    let path = image.to_str().ok_or("ELF path")?;
    let mut opts = slice(Forward, "store")?;
    let plain = structured(path, "401370", &opts)?;
    assert!(
        plain["opaque_sites"]
            .as_array()
            .is_some_and(|s| s.iter().any(|row| row["text"]
                .as_str()
                .is_some_and(|text| text.starts_with("call ")))),
        "{plain}"
    );
    write_manifest(
        &scratch,
        &image,
        "x86",
        "sysv",
        serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]),
    )?;
    let project = Project::load(&scratch.0)?;
    opts.resources.project = Some(&project);
    let generic = structured(path, "401370", &opts)?;
    assert_eq!(generic["frame_contract"], "StrictFlatMemory");
    assert_eq!(generic["memory_policy"], "generic");
    assert_eq!(generic["opaque_sites"], serde_json::json!([]), "{generic}");
    assert!(
        generic["memory_reads"].as_array().is_some_and(|sites| sites
            .iter()
            .any(|row| row["machine_pcs"][0]["pc"] == "0x401140")),
        "{generic}"
    );
    let manifest = scratch.0.join("manifest.json");
    let mut explicit: Value = serde_json::from_slice(&fs::read(&manifest)?)?;
    explicit["contracts"] = serde_json::json!(["abi-private-locals"]);
    fs::write(manifest, serde_json::to_vec(&explicit)?)?;
    let project = Project::load(&scratch.0)?;
    opts.resources.project = Some(&project);
    let opted_in = structured(path, "401370", &opts)?;
    assert_eq!(opted_in["frame_contract"], "AbiPrivateLocals");
    assert_eq!(opted_in["memory_policy"], "generic");
    assert_eq!(opted_in["opaque_sites"], generic["opaque_sites"]);
    Ok(())
}

#[test]
fn raw_console_slice_preserves_eeprom_read_order() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("eeprom")?;
    let path = scratch.0.join("fifo.gba");
    let mut bytes = vec![0; 0x10c];
    // Load the EEPROM address, read it twice, and return.
    bytes[0x100..].copy_from_slice(&[1, 0x48, 1, 0x88, 2, 0x88, 0x70, 0x47, 0, 0, 0, 0x0d]);
    fs::write(&path, bytes)?;
    let result = structured(path, "08000101", &slice(Backward, "pc:0x8000104")?)?;
    assert_eq!(result["memory_policy"], "generic");
    assert!(
        result["memory_policy_reason"]
            .as_str()
            .is_some_and(|reason| reason.starts_with("console address space"))
    );
    assert_eq!(result["frame_contract"], "AbiPrivateLocals");
    let reads = result["memory_reads"].as_array().ok_or("missing reads")?;
    for pc in ["0x8000102", "0x8000104"] {
        assert!(
            reads.iter().any(|row| row["machine_pcs"][0]["pc"] == pc),
            "{result}"
        );
    }
    Ok(())
}

#[test]
fn strict_flat_memory_does_not_enable_an_mmio_read_tail() -> Result<(), Box<dyn std::error::Error>>
{
    let scratch = fixture("mmio-read-tail")?;
    // mov rax,[rdi]; jmp to the independently named leaf at 0x401140.
    let image = synthetic_elf(
        &scratch,
        &[0x48, 0x8b, 0x07, 0xe9, 0xc8, 0xfd, 0xff, 0xff],
        &[],
    )?;
    write_manifest(
        &scratch,
        &image,
        "x86",
        "sysv",
        serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]),
    )?;
    let manifest = scratch.0.join("manifest.json");
    let mut explicit: Value = serde_json::from_slice(&fs::read(&manifest)?)?;
    explicit["contracts"] = serde_json::json!(["strict-flat-memory"]);
    fs::write(manifest, serde_json::to_vec(&explicit)?)?;
    let project = Project::load(&scratch.0)?;
    let mut opts = slice(Forward, "pc:0x401370")?;
    opts.resources.project = Some(&project);
    let result = structured(image, "401370", &opts)?;
    assert_eq!(result["frame_contract"], "StrictFlatMemory");
    assert_eq!(result["memory_policy"], "generic");
    assert_eq!(result["opaque_sites"], serde_json::json!([]), "{result}");
    assert!(
        result["memory_reads"].as_array().is_some_and(|sites| sites
            .iter()
            .any(|row| row["machine_pcs"][0]["pc"] == "0x401140")),
        "{result}"
    );
    Ok(())
}

#[test]
fn raw_thumb_nonleaf_return_is_a_seed() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("nonleaf")?;
    let path = scratch.0.join("wrapper.gba");
    let mut bytes = vec![0; 0x10c];
    // push {lr}; bl 0x0800010a; pop {pc}; nop; bx lr.
    bytes[0x100..].copy_from_slice(&[0, 0xb5, 0, 0xf0, 2, 0xf8, 0, 0xbd, 0xc0, 0x46, 0x70, 0x47]);
    fs::write(&path, bytes)?;
    let rom = path.to_str().ok_or("ROM path")?;
    write_manifest(&scratch, &path, "gba", "aapcs", serde_json::json!([]))?;
    let project = Project::load(&scratch.0)?;
    for bound in [None, Some(&project)] {
        let mut opts = slice(Backward, "return")?;
        opts.resources.project = bound;
        let result = structured(rom, "08000101", &opts)?;
        assert_eq!(result["memory_policy"], "generic");
        assert_eq!(result["frame_contract"], "AbiPrivateLocals");
        assert_eq!(result["seed_sites"][0]["machine_pcs"][0]["pc"], "0x8000106");
    }
    Ok(())
}

#[test]
fn closed_image_surfaces_decode_failure_in_a_reachable_leaf() -> Test {
    let scratch = fixture("invalid-leaf")?;
    // call read_frame; ret. The callee starts with push es, invalid in long mode.
    let path = synthetic_elf(&scratch, &[0xe8, 0x2b, 0xff, 0xff, 0xff, 0xc3], &[])?;
    let mut bytes = fs::read(&path)?;
    bytes[0x12a0] = 0x06;
    fs::write(&path, bytes)?;
    let mut opts = special("rdi=0x402000", Ir)?;
    let query = opts.specialize.as_mut().expect("specialization options");
    query.closed_image = true;
    query.inline_leaves = true;
    let error = report(&path, "401370", &opts).expect_err("invalid leaf").to_string();
    assert!(error.contains("0x4012a0") && error.contains("invalid"), "{error}");
    Ok(())
}

#[test]
fn closed_image_prunes_only_permanent_reads_and_keeps_leaf_fault_pc()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("inline-fault")?;
    // call read_frame; ret
    let path = synthetic_elf(&scratch, &[0xe8, 0x2b, 0xff, 0xff, 0xff, 0xc3], &[])?;
    let elf = path.to_str().ok_or("ELF path")?;
    for (pointer, pruned) in [("0x402000", 1), ("0x403000", 0), ("0x900000", 0)] {
        let mut opts = special(&format!("rdi={pointer}"), IrJson)?;
        let q = opts.specialize.as_mut().expect("specialization options");
        q.closed_image = true;
        q.include_initial_data = true;
        let report = structured(elf, "read_frame", &opts)?;
        assert_eq!(
            report["contracts"]["specialization"]["pruned_reads"],
            pruned
        );
    }
    for binding in ["", "rdi=0x900000", "rdi=0x402000"] {
        let mut opts = special(binding, Ir)?;
        let q = opts.specialize.as_mut().expect("specialization options");
        q.closed_image = true;
        q.inline_leaves = true;
        q.saturate = true;
        let residual = report(elf, "401370", &opts)?;
        let folds = binding == "rdi=0x402000";
        assert!(residual.contains(if folds {
            "inlined_calls=1"
        } else {
            "inlined_calls=0"
        }));
        let result = replay(
            &path,
            &residual,
            &[("rdi", if folds { 0x402000 } else { 0x900000 })],
            None,
        )?;
        if !folds {
            assert!(matches!(
                result.stop,
                EvalStop::UnmappedRead {
                    pc: Some(Address { pc: 0x4012a0, .. }),
                    ..
                }
            ));
        }
    }
    Ok(())
}
#[test]
fn private_frame_leaf_retains_dynamic_data_and_first_fault()
-> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("frame-leaf")?;
    // sub rsp,24; mov [rsp],rdi; mov rdi,rsp; call leaf; add rsp,24; ret
    let path = synthetic_elf(
        &scratch,
        &[
            0x48, 0x83, 0xec, 0x18, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0xe7, 0xe8, 0xd0, 0xfd,
            0xff, 0xff, 0x48, 0x83, 0xc4, 0x18, 0xc3,
        ],
        &[],
    )?;
    let mut bytes = fs::read(&path)?;
    // mov rdx,[rdi]; mov eax,[rdx]; xor eax,7; mov [rdi+8],eax; ret
    bytes[0x1150..0x115c].copy_from_slice(&[
        0x48, 0x8b, 0x17, 0x8b, 0x02, 0x83, 0xf0, 7, 0x89, 0x47, 8, 0xc3,
    ]);
    fs::write(&path, &bytes)?;
    let mut opts = special("", Ir)?;
    let q = opts.specialize.as_mut().expect("specialization options");
    q.closed_image = true;
    q.inline_leaves = true;
    let residual = report(&path, "401370", &opts)?;
    assert!(residual.contains("inlined_calls=1"));
    assert_eq!(
        replay(&path, &residual, &[], Some(vec![42, 0, 0, 0]))?.stop,
        EvalStop::Returned
    );
    assert!(matches!(
        replay(&path, &residual, &[("rdi", 0x900000)], None)?.stop,
        EvalStop::UnmappedRead {
            pc: Some(Address { pc: 0x401153, .. }),
            ..
        }
    ));
    bytes[0x115a] = 22;
    fs::write(&path, bytes)?;
    assert!(report(&path, "401370", &opts)?.contains("inlined_calls=0"));
    Ok(())
}
