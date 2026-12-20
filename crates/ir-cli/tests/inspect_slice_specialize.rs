#[path = "support/eval_elf.rs"]
mod eval_elf;

use std::{fs, path::PathBuf};

use eval_elf::{build_index, image, invoke};
use serde_json::Value;

fn verify_x86(f: &ir_core::ast::Function) -> Result<(), Box<dyn std::error::Error>> {
    use arch_common::registers::x86::{CF, PF, AF, ZF, SF, OF};
    use ir_core::{ast::Width, observation::*};
    let layout = ReplayLayout::new([CF, PF, AF, ZF, SF, OF].into_iter().enumerate()
        .map(|(i, r)| StatusBinding::new(StatusSlot::new(i).expect("six slots"), r)), [Width::B64])?;
    Ok(ir_core::verify::verify_with_layout(f, &layout)?)
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn fixture(label: &str) -> std::io::Result<Scratch> {
    let scratch = Scratch(std::env::temp_dir().join(format!("ir-slice-specialize-{}-{label}", std::process::id())));
    fs::create_dir(&scratch.0)?;
    fs::write(scratch.0.join("fixture.elf"), image())?;
    Ok(scratch)
}

fn stdout(args: &[&str]) -> Vec<u8> {
    let run = invoke(args);
    assert!(run.status.success(), "{args:?}\n{}", String::from_utf8_lossy(&run.stderr));
    run.stdout
}

#[test]
fn bare_specialize_leaves_the_fixture_positional_and_requests_precise_faults() -> Result<(), Box<dyn std::error::Error>> {
    let result: Value = serde_json::from_slice(&stdout(&["inspect","--fixture","--specialize","arm","--format","ir-json"]))?;
    assert_eq!(result["contracts"]["memory"], "PreciseFaults");
    assert_eq!(result["contracts"]["specialization"]["bindings"], serde_json::json!([]));
    Ok(())
}

#[test]
fn partial_relro_is_only_an_entry_fact_with_initial_data_enabled() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("partial-relro")?;
    let path = scratch.0.join("partial.elf");
    let mut bytes = eval_elf::eager_relro(30, 0, false); // DT_FLAGS without BIND_NOW
    bytes[16] = 2;
    fs::write(&path, bytes)?;
    for initial in [false, true] {
        let mut args = vec!["inspect","--elf",path.to_str().ok_or("path")?,"--function","read_frame",
            "--specialize","rdi=0x402000","--closed-image","--format","ir-json"];
        if initial { args.push("--include-initial-data"); }
        let result: Value = serde_json::from_slice(&stdout(&args))?;
        let meta = &result["contracts"]["specialization"];
        assert_eq!(meta["pruned_reads"], 0);
        assert_eq!(meta["folded_reads"], usize::from(initial));
    }
    Ok(())
}

#[test]
fn directional_slice_selects_one_lifted_symbol_with_a_matched_index() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("slice")?;
    let elf = scratch.0.join("fixture.elf");
    let idx = scratch.0.join("fixture.index");
    let elf = elf.to_str().ok_or("ELF path")?;
    let idx = idx.to_str().ok_or("index path")?;
    build_index(elf, idx);
    for (flag, spec, direction) in [("--slice-to", "return", "backward"), ("--slice-from", "reg:rdi", "forward")] {
        let output = stdout(&["inspect", "--elf", elf, "--function", "masked_result", "--index", idx, flag, spec, "--format", "json"]);
        let report: Value = serde_json::from_slice(&output)?;
        assert_eq!(report["function"], "masked_result");
        assert_eq!(report["direction"], direction);
        assert!(report["seed_sites"].as_array().is_some_and(|s| !s.is_empty()), "{report}");
        let rows = report["retained_sites"].as_array().ok_or("missing sites")?;
        assert!(rows.iter().any(|site| site["text"].as_str().is_some_and(|s| s.contains("write_reg[rax"))), "{report}");
        assert!(report["input_regs"].as_array().is_some_and(|s| s.iter().any(|r| r["name"] == "rdi")), "{report}");
    }
    let output = stdout(&["inspect", "--elf", elf, "--function", "masked_result", "--slice-to", "pc:0x401355"]);
    assert!(String::from_utf8(output)?.contains("[0x401355/ctx"));
    Ok(())
}

#[test]
fn mutable_image_bytes_require_opt_in_and_disclose_the_premise() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("specialize")?;
    let elf = scratch.0.join("fixture.elf");
    let elf = elf.to_str().ok_or("ELF path")?;
    for (pointer, opt_in, folds) in [("0x402000", false, 1), ("0x403000", false, 0), ("0x403000", true, 1), ("0x900000", true, 0)] {
        let binding = format!("rdi={pointer}");
        let mut args = vec!["inspect", "--elf", elf, "--function", "read_frame", "--specialize", &binding, "--format", "ir-json"];
        if opt_in { args.push("--include-initial-data"); }
        let result: Value = serde_json::from_slice(&stdout(&args))?;
        let meta = &result["contracts"]["specialization"];
        assert_eq!(meta["include_initial_data"], opt_in, "{result}");
        assert_eq!(meta["folded_reads"], folds, "{result}");
        assert_eq!(meta["bindings"][0]["register"], "rdi");
        assert_eq!(meta["budget_hit"], false);
        let spans = meta["admitted_constant_spans"].as_array().ok_or("missing spans")?;
        assert_eq!(spans.iter().any(|s| s["start"] == "0x403000"), opt_in);
    }
    for format in ["text", "ir", "pseudo"] {
        let text = String::from_utf8(stdout(&["inspect", "--elf", elf, "--function", "opaque", "--specialize", "rdi=3", "--format", format]))?;
        // Executable IR also folds status validity guards.
        let result = if format == "pseudo" { "return 0x2a:bv64" } else { "write_reg[0, bv64] 42:bv64" };
        assert!(text.contains("entry bindings: rdi=3") && text.contains(result) && !text.contains("99:bv64"), "{text}");
        if format != "pseudo" { verify_x86(&ir_core::text::parse(&text)?)?; }
    }
    Ok(())
}

#[test]
fn conflicting_or_malformed_cli_requests_fail_closed() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("reject")?;
    let elf = scratch.0.join("fixture.elf");
    let elf = elf.to_str().ok_or("ELF path")?;
    let suffixes: &[(&[&str], &str)] = &[
        (&["--slice-from", "reg:rdi", "--slice-to", "return"], "specify only one"),
        (&["--slice-to", "site:bb0:+1"], "invalid slice selector"),
        (&["--slice-to", "site:bb99999:term"], "unknown slice seed"),
        (&["--slice-to", "return", "--function", "read_frame"], "require exactly one root"),
        (&["--slice-to", "return", "--index-all", "--index-out", "unused"], "cannot be combined with index"),
        (&["--specialize", "no_register=3"], "unknown architectural register"),
        (&["--specialize", "rdi=0b1"], "invalid --specialize binding"),
        (&["--specialize", "rdi=18446744073709551616"], "does not fit"),
        (&["--specialize", "rdi=3", "--specialize", "rdi=4"], "conflicting --specialize bindings"),
        (&["--slice-to", "return", "--include-initial-data"], "requires --specialize"),
    ];
    for (suffix, message) in suffixes {
        let mut args = vec!["inspect", "--elf", elf, "--function", "masked_result"];
        args.extend_from_slice(suffix);
        let result = invoke(&args);
        let stderr = String::from_utf8(result.stderr)?;
        assert!(!result.status.success() && result.stdout.is_empty() && stderr.contains(message), "{args:?}: {stderr}");
    }
    Ok(())
}

fn synthetic_elf(scratch: &Scratch, code: &[u8], data: &[(usize, u64)]) -> std::io::Result<PathBuf> {
    let path = scratch.0.join("fixture.elf");
    let mut bytes = image();
    bytes[0x1370..0x1370 + code.len()].copy_from_slice(code);
    // Replace the fixture's original symbol extent along with its code.
    let symbol = bytes[0x3600..0x3900].as_chunks_mut::<24>().0.iter_mut()
        .find(|sym| sym[8..16] == 0x401370u64.to_le_bytes()).expect("fixture symbol");
    symbol[16..].copy_from_slice(&(code.len() as u64).to_le_bytes());
    for &(offset, value) in data { bytes[offset..offset+8].copy_from_slice(&value.to_le_bytes()); }
    fs::write(&path, bytes)?;
    Ok(path)
}

fn write_manifest(scratch: &Scratch, path: &std::path::Path, isa: &str, abi: &str, memory: Value) -> Result<(), Box<dyn std::error::Error>> {
    let digest = ir_cli::inspect::target::hex_digest(arch_common::image_sha1(&fs::read(path)?));
    fs::write(scratch.0.join("manifest.json"), serde_json::to_vec(&serde_json::json!({
        "version":1,"sha1":digest,"isa":isa,"abi":abi,"memory":memory,
    }))?)?;
    Ok(())
}

#[test]
fn closed_image_preserves_dynamic_byte_alias_and_store_fault() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("alias")?;
    // Store a word through the bound pointer, then a byte through a dynamic
    // pointer, and read the word. The two pointers can overlap.
    let image = synthetic_elf(&scratch, &[0xc7,0x07,0x44,0x33,0x22,0x11,0xc6,0x06,0xaa,0x8b,0x07,0xc3], &[])?;
    let path = image.to_str().ok_or("ELF path")?;
    let ir = scratch.0.join("residual.ir");
    let specialize = ["inspect","--elf",path,"--entry","401370","--format","ir",
        "--specialize","rdi=0x700000000000","--closed-image","--saturate"];
    let residual = stdout(&specialize);
    assert_eq!(residual, stdout(&specialize));
    fs::write(&ir, residual)?;
    for (reg, expected) in [("rsi=0x700000000001", Some("0x1122aa44")), ("rsi=0x700000000004", None)] {
        let args = ["eval","--elf",path,"--entry","0x401370","--reg",reg,"--buf","rdi=4","--format","json"];
        let original: Value = serde_json::from_slice(&stdout(&args))?;
        let replay: Vec<_> = args.into_iter().chain(["--ir",ir.to_str().ok_or("IR path")?]).collect();
        let result: Value = serde_json::from_slice(&stdout(&replay))?;
        assert_eq!(original["buffers"], result["buffers"]);
        assert_eq!(original["verdict"]["kind"], result["verdict"]["kind"]);
        if let Some(value) = expected {
            assert_eq!(result["verdict"]["kind"], "Returned");
            assert_eq!(result["final_regs"]["rax"], value);
        } else {
            assert_eq!(result["verdict"]["kind"], "UnmappedWrite");
            assert_eq!(result["verdict"]["address"], 0x700000000004u64);
            assert_eq!(result["verdict"]["pc"], serde_json::json!([0, 0x401376]));
            assert_eq!(result["verdict"], original["verdict"]);
            assert_eq!(result["buffers"]["rdi"]["preview"]["hex"], "44332211");
        }
    }
    write_manifest(&scratch, &image, "x86", "sysv", serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]))?;
    let project: Vec<_> = specialize.into_iter().chain(["--project",scratch.0.to_str().ok_or("project path")?]).collect();
    let result = invoke(&project);
    assert!(!result.status.success() && result.stdout.is_empty());
    Ok(())
}

#[test]
fn project_mmio_retains_prior_fifo_read() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("fifo")?;
    let path = synthetic_elf(&scratch, &[0x8b, 0x07, 0x8b, 0x07, 0xc3], &[])?;
    write_manifest(&scratch, &path, "x86", "sysv", serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]))?;
    let result: Value = serde_json::from_slice(&stdout(&["inspect","--elf",path.to_str().ok_or("ELF path")?,
        "--project",scratch.0.to_str().ok_or("project path")?,"--entry","401370","--slice-to","pc:0x401372","--format","json"]))?;
    assert_eq!(result["memory_policy"],"generic");
    assert!(result["memory_policy_reason"].as_str().is_some_and(|s| s.contains("project declares MMIO")));
    let reads = result["memory_reads"].as_array().ok_or("missing reads")?;
    assert!(reads.iter().any(|r| r["machine_pcs"][0]["pc"] == "0x401370"), "{result}");
    assert!(reads.iter().any(|r| r["machine_pcs"][0]["pc"] == "0x401372"), "{result}");
    assert_eq!(result["entry_host_state"], true);
    Ok(())
}

#[test]
fn specialization_keeps_readonly_switch_cases_local() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("local-switch")?;
    // cmp edi,1; ja default; mov edi,edi; jmp [rdi*8 + table]; three cases.
    let path = synthetic_elf(&scratch, &[0x83,0xff,1,0x77,0x15,0x89,0xff,0xff,0x24,0xfd,0x40,0x20,0x40,0,
        0xb8,101,0,0,0,0xc3,0xb8,202,0,0,0,0xc3,0xb8,0x2f,1,0,0,0xc3],
        &[(0x2040,0x40137e),(0x2048,0x401384)])?;
    for view in ["guided", "clean"] {
        let report: Value = serde_json::from_slice(&stdout(&["inspect","--elf",path.to_str().ok_or("ELF path")?,
            "--entry","401370","--view",view,"--slice-to","indirect@0x401377","--format","json"]))?;
        assert_eq!(report["seed_sites"][0]["machine_pcs"][0]["pc"], "0x401377");
    }
    let text = String::from_utf8(stdout(&["inspect","--elf",path.to_str().ok_or("ELF path")?,
        "--entry","401370","--specialize","rdi=1","--format","ir"]))?;
    let f = ir_core::text::parse(&text)?;
    verify_x86(&f)?;
    assert!(text.contains("202:bv64") && !text.contains("101:bv64") && !text.contains("303:bv64"), "{text}");
    assert!(f.blocks.iter().all(|b| !matches!(b.term, ir_core::ast::Term::BranchIf { .. })), "{text}");
    Ok(())
}

#[test]
fn guided_slice_matches_folded_call_by_source() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("folded-call")?;
    // mov eax, consume; call rax; ret
    let path = synthetic_elf(&scratch, &[0xb8,0x40,0x11,0x40,0,0xff,0xd0,0xc3], &[])?;
    for view in ["guided", "clean"] {
        let report: Value = serde_json::from_slice(&stdout(&["inspect","--elf",path.to_str().ok_or("ELF path")?,
            "--entry","401370","--view",view,"--slice-to","indirect@0x401375","--format","json"]))?;
        assert_eq!(report["seed_sites"][0]["machine_pcs"][0]["pc"], "0x401375");
    }
    Ok(())
}

#[test]
fn recursive_specialization_uses_the_generic_base_case() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("self-call")?;
    // test edi,edi; je base; xor edi,edi; call entry; ret; base: mov rax,rsi; ret
    let path = synthetic_elf(&scratch, &[0x85,0xff,0x74,8,0x31,0xff,0xe8,0xf5,0xff,0xff,0xff,0xc3,0x48,0x89,0xf0,0xc3], &[])?;
    let path = path.to_str().ok_or("ELF path")?;
    let result: Value = serde_json::from_slice(&stdout(&["inspect","--elf",path,"--entry","401370",
        "--specialize","rdi=1","--format","ir-json"]))?;
    let functions = result["functions"].as_array().ok_or("missing functions")?;
    assert_eq!(functions.len(),1);
    assert_eq!(functions[0]["entry"]["pc"],"0x401370");
    let pseudo = String::from_utf8(stdout(&["inspect","--elf",path,"--entry","401370",
        "--specialize","rdi=1","--format","pseudo"]))?;
    assert!(pseudo.contains("rsi") && pseudo.contains("@0x401370"), "{pseudo}");
    assert!(!pseudo.contains("@0xffffffffffffffff"), "{pseudo}");
    Ok(())
}

#[test]
fn raw_project_selects_single_root_and_escapes_ir_header() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("raw")?;
    let path = scratch.0.join("test\r\nrom.gba");
    let mut bytes = vec![0; 0x108];
    bytes[0x100..0x104].copy_from_slice(&[7,0x20,0x70,0x47]);
    bytes[0x104..0x108].copy_from_slice(&[9,0x20,0x70,0x47]);
    fs::write(&path, bytes)?;
    write_manifest(&scratch, &path, "gba", "aapcs", serde_json::json!([{"kind":"mmio","start":67108864,"end":67108868}]))?;
    let facts = scratch.0.join("facts");
    fs::create_dir(&facts)?;
    let context = arch_common::registers::gba::THUMB.0;
    fs::write(facts.join("entries.jsonl"), format!(
        "{{\"address\":[{context},134217984],\"name\":\"selected\"}}\n{{\"address\":[{context},134217988],\"name\":\"other\"}}\n"))?;
    let path = path.to_str().ok_or("ROM path")?;
    let project = scratch.0.to_str().ok_or("project path")?;
    let result: Value = serde_json::from_slice(&stdout(&["inspect","--rom",path,"--project",project,"--function","selected",
        "--mem2reg","--slice-to","return","--format","json"]))?;
    assert_eq!(result["function"],"selected");
    assert_eq!(result["memory_policy"],"generic");
    assert_eq!(result["frame_contract"],"AbiPrivateLocals");
    assert!(result["memory_policy_reason"].as_str().is_some_and(|reason| reason.starts_with("project declares MMIO ranges")));
    assert!(result["view"].as_str().is_some_and(|view| view.contains("private_stack: true")));
    let premise = result["private_stack_mem2reg"].as_str().ok_or("missing mem2reg premise")?;
    assert_eq!(premise, ir_analysis::view::PRIVATE_STACK_CONTRACT);
    let slice_text = String::from_utf8(stdout(&["inspect","--rom",path,"--project",project,"--function","selected",
        "--mem2reg","--slice-to","return"]))?;
    assert!(slice_text.lines().any(|line| line == premise), "{slice_text}");
    let text = String::from_utf8(stdout(&["inspect","--rom",path,"--project",project,"--entry","08000101",
        "--specialize","r0=3","--format","ir"]))?;
    let layout = ir_core::observation::ReplayLayout::new([], [ir_core::ast::Width::B32])?;
    ir_core::verify::verify_with_layout(&ir_core::text::parse(&text)?, &layout)?;
    assert!(text.contains("7:bv32") && !text.contains("9:bv32"), "{text}");
    Ok(())
}

#[test]
fn specialization_lifts_local_switch_cases_with_function_symbols() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("symbol-switch")?;
    // An unsized root may jump to local cases that also have symbols.
    let path = scratch.0.join("fixture.elf");
    let mut bytes = image();
    bytes[0x1390..0x139f].copy_from_slice(&[0x83,0xff,1,0x77,9,0x89,0xff,0xff,0x24,0xfd,0x40,0x20,0x40,0,0xc3]);
    bytes[0x2040..0x2048].copy_from_slice(&0x401140u64.to_le_bytes());
    bytes[0x2048..0x2050].copy_from_slice(&0x401180u64.to_le_bytes());
    fs::write(&path, bytes)?;
    let text = String::from_utf8(stdout(&["inspect","--elf",path.to_str().ok_or("ELF path")?,
        "--entry","401390","--specialize","rdi=1","--format","ir"]))?;
    let f = ir_core::text::parse(&text)?;
    verify_x86(&f)?;
    assert!(text.contains("write_reg[0, bv64] 1:bv64"), "{text}");
    assert!(!text.contains("indirect_jump 0:bv32, 0x0000000000401180:bv64"), "{text}");
    Ok(())
}

#[test]
fn specialization_lifts_a_call_resume_at_a_second_function_symbol() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("symbolic-resume")?;
    let path = scratch.0.join("fixture.elf");
    let mut image = image();
    // At 0x40113b: call forward to the separate leaf at 0x401180.
    // The following PC 0x401140 is itself a symbol, whose body writes the result.
    image[0x113b..0x1146].copy_from_slice(&[0xe8, 0x40, 0, 0, 0, 0xb8, 71, 0, 0, 0, 0xc3]);
    fs::write(&path, image)?;
    let text = String::from_utf8(stdout(&["inspect","--elf",path.to_str().ok_or("ELF path")?,
        "--entry","40113b","--specialize","rdi=1","--format","ir"]))?;
    let f = ir_core::text::parse(&text)?;
    verify_x86(&f)?;
    assert!(text.contains("call 0:bv32, 0x0000000000401180:bv64") && text.contains("71:bv64"), "{text}");
    Ok(())
}

#[test]
fn mmio_policy_does_not_discover_a_tail_using_private_return_slot_isolation() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("mmio-tail")?;
    // mov [rdi],rsi; jmp to the independently named leaf at 0x401140.
    let image = synthetic_elf(&scratch, &[0x48,0x89,0x37,0xe9,0xc8,0xfd,0xff,0xff], &[])?;
    let path = image.to_str().ok_or("ELF path")?;
    let args = ["inspect","--elf",path,"--entry","401370","--slice-from","store","--format","json"];
    let plain: Value = serde_json::from_slice(&stdout(&args))?;
    assert!(plain["opaque_sites"].as_array().is_some_and(|s| s.iter().any(|row|
        row["text"].as_str().is_some_and(|text| text.starts_with("call ")))), "{plain}");
    write_manifest(&scratch, &image, "x86", "sysv", serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]))?;
    let args: Vec<_> = args.into_iter().chain(["--project",scratch.0.to_str().ok_or("project path")?]).collect();
    let generic: Value = serde_json::from_slice(&stdout(&args))?;
    assert_eq!(generic["frame_contract"], "StrictFlatMemory");
    assert_eq!(generic["memory_policy"], "generic");
    assert_eq!(generic["opaque_sites"], serde_json::json!([]), "{generic}");
    assert!(generic["memory_reads"].as_array().is_some_and(|sites| sites.iter().any(|row|
        row["machine_pcs"][0]["pc"] == "0x401140")), "{generic}");
    let manifest = scratch.0.join("manifest.json");
    let mut explicit: Value = serde_json::from_slice(&fs::read(&manifest)?)?;
    explicit["contracts"] = serde_json::json!(["abi-private-locals"]);
    fs::write(manifest, serde_json::to_vec(&explicit)?)?;
    let opted_in: Value = serde_json::from_slice(&stdout(&args))?;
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
    bytes[0x100..].copy_from_slice(&[1,0x48,1,0x88,2,0x88,0x70,0x47,0,0,0,0x0d]);
    fs::write(&path, bytes)?;
    let result: Value = serde_json::from_slice(&stdout(&["inspect","--rom",path.to_str().ok_or("ROM path")?,
        "--entry","08000101","--thumb","--slice-to","pc:0x8000104","--format","json"]))?;
    assert_eq!(result["memory_policy"],"generic");
    assert!(result["memory_policy_reason"].as_str().is_some_and(|reason| reason.starts_with("console address space")));
    assert_eq!(result["frame_contract"],"AbiPrivateLocals");
    let reads = result["memory_reads"].as_array().ok_or("missing reads")?;
    for pc in ["0x8000102", "0x8000104"] {
        assert!(reads.iter().any(|row| row["machine_pcs"][0]["pc"] == pc), "{result}");
    }
    Ok(())
}

#[test]
fn strict_flat_memory_does_not_enable_an_mmio_read_tail() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("mmio-read-tail")?;
    // mov rax,[rdi]; jmp to the independently named leaf at 0x401140.
    let image = synthetic_elf(&scratch, &[0x48,0x8b,0x07,0xe9,0xc8,0xfd,0xff,0xff], &[])?;
    write_manifest(&scratch, &image, "x86", "sysv", serde_json::json!([{"kind":"mmio","start":4096,"end":4100}]))?;
    let manifest = scratch.0.join("manifest.json");
    let mut explicit: Value = serde_json::from_slice(&fs::read(&manifest)?)?;
    explicit["contracts"] = serde_json::json!(["strict-flat-memory"]);
    fs::write(manifest, serde_json::to_vec(&explicit)?)?;
    let result: Value = serde_json::from_slice(&stdout(&["inspect","--elf",image.to_str().ok_or("ELF path")?,
        "--project",scratch.0.to_str().ok_or("project path")?,"--entry","401370",
        "--slice-from","pc:0x401370","--format","json"]))?;
    assert_eq!(result["frame_contract"], "StrictFlatMemory");
    assert_eq!(result["memory_policy"], "generic");
    assert_eq!(result["opaque_sites"], serde_json::json!([]), "{result}");
    assert!(result["memory_reads"].as_array().is_some_and(|sites| sites.iter().any(|row|
        row["machine_pcs"][0]["pc"] == "0x401140")), "{result}");
    Ok(())
}

#[test]
fn raw_thumb_nonleaf_return_is_a_seed() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("nonleaf")?;
    let path = scratch.0.join("wrapper.gba");
    let mut bytes = vec![0; 0x10c];
    // push {lr}; bl 0x0800010a; pop {pc}; nop; bx lr.
    bytes[0x100..].copy_from_slice(&[0,0xb5,0,0xf0,2,0xf8,0,0xbd,0xc0,0x46,0x70,0x47]);
    fs::write(&path, bytes)?;
    let rom = path.to_str().ok_or("ROM path")?;
    let args = ["inspect","--rom",rom,"--entry","08000101","--thumb","--slice-to","return","--format","json"];
    write_manifest(&scratch, &path, "gba", "aapcs", serde_json::json!([]))?;
    let project_args: Vec<_> = args.into_iter().chain(["--project",scratch.0.to_str().ok_or("project path")?]).collect();
    for args in [args.as_slice(), project_args.as_slice()] {
        let result: Value = serde_json::from_slice(&stdout(args))?;
        assert_eq!(result["memory_policy"],"generic");
        assert_eq!(result["frame_contract"],"AbiPrivateLocals");
        assert_eq!(result["seed_sites"][0]["machine_pcs"][0]["pc"],"0x8000106");
    }
    Ok(())
}

#[test]
fn closed_image_prunes_only_permanent_reads_and_keeps_leaf_fault_pc() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("inline-fault")?;
    // call read_frame; ret
    let path = synthetic_elf(&scratch, &[0xe8,0x2b,0xff,0xff,0xff,0xc3], &[])?;
    let elf = path.to_str().ok_or("ELF path")?;
    for (pointer, pruned) in [("0x402000", 1), ("0x403000", 0), ("0x900000", 0)] {
        let report: Value = serde_json::from_slice(&stdout(&["inspect","--elf",elf,"--function","read_frame",
            "--specialize",&format!("rdi={pointer}"),"--closed-image","--include-initial-data","--format","ir-json"]))?;
        assert_eq!(report["contracts"]["specialization"]["pruned_reads"], pruned);
    }
    let ir = scratch.0.join("residual.ir");
    let args = ["eval","--elf",elf,"--entry","0x401370","--reg","rdi=0x900000","--format","json"];
    let original: Value = serde_json::from_slice(&stdout(&args))?;
    let replay: Vec<_> = args.into_iter().chain(["--ir",ir.to_str().ok_or("IR path")?]).collect();
    // Even a bound pointer does not prove its loaded bytes non-opaque.
    for bindings in [&[][..], &["rdi=0x900000"][..]] {
        let inspect = [&["inspect","--elf",elf,"--entry","401370","--specialize"][..], bindings,
            &["--closed-image","--inline-leaves","--saturate","--format","ir"]].concat();
        let residual = stdout(&inspect);
        assert!(String::from_utf8_lossy(&residual).contains("inlined_calls=0"));
        fs::write(&ir, residual)?;
        let result: Value = serde_json::from_slice(&stdout(&replay))?;
        assert_eq!(result["verdict"], original["verdict"]);
        assert_eq!(result["final_regs"], original["final_regs"]);
        assert_eq!(result["verdict"]["pc"], serde_json::json!([0, 0x4012a0]));
    }
    // Immutable image bytes do prove a concrete result.
    let residual = stdout(&["inspect","--elf",elf,"--entry","401370","--specialize","rdi=0x402000",
        "--closed-image","--inline-leaves","--saturate","--format","ir"]);
    assert!(String::from_utf8_lossy(&residual).contains("inlined_calls=1"));
    fs::write(&ir, residual)?;
    let args = ["eval","--elf",elf,"--entry","0x401370","--reg","rdi=0x402000","--format","json"];
    let original: Value = serde_json::from_slice(&stdout(&args))?;
    let replay: Vec<_> = args.into_iter().chain(["--ir",ir.to_str().ok_or("IR path")?]).collect();
    let result: Value = serde_json::from_slice(&stdout(&replay))?;
    assert_eq!(result["verdict"], original["verdict"]);
    assert_eq!(result["final_regs"], original["final_regs"]);
    Ok(())
}

#[test]
fn private_frame_leaf_retains_dynamic_data_and_first_fault() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = fixture("frame-leaf")?;
    // sub rsp,24; mov [rsp],rdi; mov rdi,rsp; call leaf; add rsp,24; ret
    let path = synthetic_elf(&scratch, &[
        0x48,0x83,0xec,0x18, 0x48,0x89,0x3c,0x24, 0x48,0x89,0xe7,
        0xe8,0xd0,0xfd,0xff,0xff, 0x48,0x83,0xc4,0x18,0xc3,
    ], &[])?;
    let mut bytes = fs::read(&path)?;
    // mov rdx,[rdi]; mov eax,[rdx]; xor eax,7; mov [rdi+8],eax; ret
    bytes[0x1150..0x115c].copy_from_slice(&[0x48,0x8b,0x17,0x8b,0x02,0x83,0xf0,7,0x89,0x47,8,0xc3]);
    fs::write(&path, &bytes)?;
    let elf = path.to_str().ok_or("ELF path")?;
    let args = ["inspect","--elf",elf,"--entry","401370","--specialize","--closed-image","--inline-leaves","--format","ir"];
    let ir = scratch.0.join("frame.ir");
    let residual = stdout(&args);
    assert!(String::from_utf8_lossy(&residual).contains("inlined_calls=1"));
    fs::write(&ir, residual)?;
    for (flag, arg, kind) in [("--buf-hex", "rdi=2a000000", "Returned"), ("--reg", "rdi=0x900000", "UnmappedRead")] {
        let run = ["eval","--elf",elf,"--entry","0x401370",flag,arg,"--format","json"];
        let native: Value = serde_json::from_slice(&stdout(&run))?;
        let replay: Value = serde_json::from_slice(&stdout(&[&run[..], &["--ir",ir.to_str().ok_or("IR path")?]].concat()))?;
        assert_eq!(native["verdict"]["kind"], kind);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
        if kind == "UnmappedRead" { assert_eq!(replay["verdict"]["pc"], serde_json::json!([0, 0x401153])); }
    }
    // A write straddling the upper edge is not a private-frame access.
    bytes[0x115a] = 22;
    fs::write(&path, bytes)?;
    assert!(String::from_utf8_lossy(&stdout(&args)).contains("inlined_calls=0"));
    Ok(())
}
