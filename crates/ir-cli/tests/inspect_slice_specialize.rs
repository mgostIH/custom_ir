#[path = "support/eval_elf.rs"]
mod eval_elf;

use std::{fs, path::PathBuf};

use eval_elf::{build_index, image, invoke};
use serde_json::Value;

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
        assert!(text.contains("entry bindings: rdi=3") && text.contains("folded_branches=1") && !text.contains("99:bv64"), "{text}");
        if format != "pseudo" { ir_core::verify::verify(&ir_core::text::parse(&text)?)?; }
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
        (&["--specialize", "rdi=3", "--pseudo-strict", "--format", "pseudo"], "cannot be combined"),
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
