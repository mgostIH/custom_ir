use std::fs;
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "only the executable fixture and its CLI runner are needed")]
mod fixture;

struct DivisionFixture(std::path::PathBuf);

impl DivisionFixture {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("custom-ir-audit-{name}-{}", std::process::id()));
        fs::create_dir(&path).expect("scratch directory");
        Self(path)
    }
}

fn audit_divisions(image_flag: &str, image: &str, index: &str, function: &str) -> Value {
    let result = fixture::invoke(&["audit", index, image_flag, image, "--function", function,
        "--arithmetic-anomalies", "--divisions-only", "--format", "json"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    serde_json::from_slice(&result.stdout).expect("division report")
}

impl Drop for DivisionFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn division_after_resolved_indirect_jump_keeps_its_zero_obligation() {
    let dir = DivisionFixture::new("resolved-jump");
    let (elf, index) = (dir.0.join("jump.elf"), dir.0.join("jump.index"));
    let (elf, index) = (elf.to_str().expect("ELF path"), index.to_str().expect("index path"));
    let mut image = fixture::image();
    // lea rax,[rip+2]; jmp rax; xor edi,edi; div edi; ret
    let instructions = [0x48, 0x8d, 0x05, 0x02, 0, 0, 0, 0xff, 0xe0, 0x31, 0xff, 0xf7, 0xf7, 0xc3];
    image[0x1150..0x1150 + instructions.len()].copy_from_slice(&instructions);
    fs::write(elf, image).expect("ELF");
    fixture::build_index(elf, index);
    let report = audit_divisions("--elf", elf, index, "opaque");
    assert_eq!(report["checked_divisions"], 1, "{report}");
    assert_eq!(report["div_zero_count"], 1, "{report}");
    assert_eq!(report["div_zeros"][0]["pc"], json!([0, 0x40115b]));
    assert_eq!(report["div_zeros"][0]["op"], "udiv");
    assert_eq!(report["div_zeros"][0]["replayed"], true);
}

#[test]
fn overlapping_elf_functions_report_a_shared_division_only_once() {
    let dir = DivisionFixture::new("overlapping-div");
    let (elf, index) = (dir.0.join("overlap.elf"), dir.0.join("overlap.index"));
    let (elf, index) = (elf.to_str().expect("ELF path"), index.to_str().expect("index path"));
    let mut image = fixture::image();
    // `opaque` jumps over the entry of `input_dependent`; both reach the same div.
    image[0x1150..0x115a].copy_from_slice(&[0xeb, 3, 0x90, 0x66, 0x90, 0x31, 0xff, 0xf7, 0xf7, 0xc3]);
    for sym in image[0x3600..0x3900].as_chunks_mut::<24>().0 {
        match u64::from_le_bytes(sym[8..16].try_into().expect("st_value")) {
            0x401150 => sym[16..24].copy_from_slice(&10u64.to_le_bytes()),
            0x401180 => {
                sym[8..16].copy_from_slice(&0x401153u64.to_le_bytes());
                sym[16..24].copy_from_slice(&7u64.to_le_bytes());
            }
            _ => {}
        }
    }
    fs::write(elf, image).expect("ELF");
    fixture::build_index(elf, index);
    let result = fixture::invoke(&["audit", index, "--elf", elf, "--function", "opaque", "--function", "input_dependent",
        "--arithmetic-anomalies", "--divisions-only", "--max-results", "2", "--format", "json"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report: Value = serde_json::from_slice(&result.stdout).expect("division report");
    assert_eq!(report["checked_divisions"], 2, "{report}");
    assert_eq!(report["div_zero_count"], 1, "{report}");
    let witnesses = report["div_zeros"].as_array().expect("division witnesses");
    assert_eq!(witnesses.len(), 1, "{report}");
    assert_eq!(witnesses[0]["pc"], json!([0, 0x401157]));
}

#[test]
fn mips_division_with_two_occurrences_keeps_the_reachable_zero_arm() {
    let dir = DivisionFixture::new("delay-slot");
    let (rom, index) = (dir.0.join("delay.z64"), dir.0.join("delay.index"));
    let (rom, index) = (rom.to_str().expect("ROM path"), index.to_str().expect("index path"));
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_1000u32.to_be_bytes());
    // The divu is first a delay slot with $v0=1, then a direct target with $v0=0.
    let words = [0x2402_0001u32, 0x0800_0405, 0x0082_001b, 0x03e0_0008, 0, 0x0800_0402, 0x2402_0000];
    image.extend(words.into_iter().flat_map(u32::to_be_bytes));
    fs::write(rom, image).expect("N64 ROM");
    let result = fixture::invoke(&["n64", "--n64", rom, "--index-all", "--index-out", index]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report = audit_divisions("--n64", rom, index, "0xffffffff80001000");
    assert_eq!(report["checked_divisions"], 2, "{report}");
    assert_eq!(report["div_zero_count"], 1, "{report}");
    assert_eq!(report["div_zeros"][0]["pc"], json!([arch_common::registers::mips::MIPS.0, "0xffffffff80001008"]));
    assert_eq!(report["div_zeros"][0]["op"], "udiv");
    assert_eq!(report["div_zeros"][0]["replayed"], true);
}

#[test]
fn blast_sites_respect_context_and_distinguish_omitted_coverage() {
    let dir = std::env::temp_dir().join(format!("custom-ir-audit-{}", std::process::id()));
    fs::create_dir(&dir).expect("scratch directory");
    let elf = dir.join("mutation.elf");
    let index = dir.join("mutation.index");
    let index = index.to_str().expect("UTF-8 index path");
    fs::write(&elf, fixture::image()).expect("ELF");
    fixture::build_index(elf.to_str().expect("UTF-8 ELF path"), index);
    let run = |site| {
        let result = fixture::invoke(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--site", site, "--format", "json"]);
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        serde_json::from_slice::<Value>(&result.stdout).expect("blast report")
    };
    let report = run("0x401240/ctx0");
    assert_eq!(report, run("0:0x401240"));
    assert_eq!(report, run("0x401240"));
    assert_eq!(report["complete"], 1, "{report}");
    assert_eq!(report["overlaps"][0]["layout_kind"], "global");
    assert_eq!(report["overlaps"][0]["write_sites"], json!([[0, 0x401240]]));
    let bad = fixture::invoke(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--site", "0x401240/ctx1"]);
    assert!(!bad.status.success() && String::from_utf8_lossy(&bad.stderr).contains("invalid instruction context"), "{bad:?}");
    fs::remove_dir_all(dir).expect("remove workspace");
}

#[test]
fn caller_range_only_branch_cap_sets_conditional_truncated() {
    let dir = std::env::temp_dir().join(format!("custom-ir-audit-cap-{}", std::process::id()));
    fs::create_dir(&dir).expect("scratch directory");
    let elf = dir.join("cap.elf");
    let index = dir.join("cap.index");
    let (elf_str, index_str) = (elf.to_str().expect("UTF-8"), index.to_str().expect("UTF-8"));
    let mut image = fixture::image();
    // Retarget first_caller and second_caller (ESI in {6, 8}) to `masked_result`
    // (0x401350), which has 176 contiguous bytes to the end of `.text`, and
    // place 17 distinct call-free conditional branches there (> 16-site cap).
    for call_disp in [0x1018usize, 0x1058] {
        let old = i32::from_le_bytes(image[call_disp..call_disp + 4].try_into().expect("rel32"));
        image[call_disp..call_disp + 4].copy_from_slice(&(old + 0x290).to_le_bytes());
    }
    let mut code = Vec::new();
    for i in 0..18usize {
        let rel = ((18 - i - 1) * 5) as u8;
        code.extend_from_slice(&[0x83, 0xee, 0x01, 0x74, rel]); // sub esi, 1; jz done
    }
    code.push(0xc3);
    image[0x1350..0x1350 + code.len()].copy_from_slice(&code);
    for sym in image[0x3600..0x3900].as_chunks_mut::<24>().0 {
        if u64::from_le_bytes(sym[8..16].try_into().expect("st_value")) == 0x401350 {
            sym[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        }
    }
    fs::write(&elf, image).expect("ELF");
    fixture::build_index(elf_str, index_str);
    let result = fixture::invoke(&["audit", index_str, "--elf", elf_str, "--arithmetic-anomalies", "--function", "masked_result", "--format", "json"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report: Value = serde_json::from_slice(&result.stdout).expect("report");
    assert_eq!(report["omitted_branches"], 1, "{report}");
    assert_eq!(report["conditional_truncated"], true, "{report}");
    fs::remove_dir_all(dir).expect("remove workspace");
}
