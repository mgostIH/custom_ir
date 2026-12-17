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
