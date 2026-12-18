use std::fs;
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "only the executable fixture and its CLI runner are needed")]
mod fixture;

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
