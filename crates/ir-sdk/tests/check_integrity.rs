//! Typed adversarial image, proof-output, patched-code and reach seed controls.
use ir_sdk::{
    Elf64, Program,
    concolic::VerifiedSeed,
    index::{IndexBuildRequest, IndexOutput},
};
use std::{fs, path::PathBuf};
#[path = "eval_support/elf.rs"]
#[allow(dead_code)]
mod fixture;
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
#[test]
fn verified_reach_seed_is_bound_to_guest_entry_and_effective_bytes() -> Test {
    let p = Program::<Elf64>::from_elf_bytes(fixture::image())?;
    let code = p.function_by_name("masked_result")?;
    let seed = code.check().reach("bb0").reach_seed()?;
    let record = seed.to_json_value();
    let bytes = serde_json::to_vec(&record)?;
    VerifiedSeed::replay_json(code.code(), &bytes, 8192)?;
    for (field, value) in [
        ("image_sha1", serde_json::json!("0".repeat(40))),
        ("replayed", false.into()),
        ("entry", "0x401351".into()),
        ("image_base", "0x1000".into()),
        ("target", "0x1000".into()),
        ("abi", "win64".into()),
    ] {
        let mut altered = record.clone();
        altered[field] = value;
        assert!(
            VerifiedSeed::replay_json(code.code(), &serde_json::to_vec(&altered)?, 8192).is_err(),
            "{field}"
        );
    }
    let mut modified = fixture::image();
    modified[0x1350] ^= 1;
    let other = Program::<Elf64>::from_elf_bytes(modified)?;
    assert!(
        seed.verify_on(other.function(0x401350)?.code(), 8192)
            .is_err()
    );
    assert!(
        code.check()
            .assert("return", "rax<32")
            .reach_seed()
            .is_err()
    );
    assert!(code.check().reach("bb0").reach("bb0").reach_seed().is_err());
    Ok(())
}
#[test]
#[cfg(unix)]
fn input_as_output_aliasing_refused_across_direct_symlink_and_hardlink() -> Test {
    let tmp = Temp::new();
    let elf = tmp.0.join("in.elf");
    let bytes = fixture::image();
    fs::write(&elf, &bytes)?;
    let link = tmp.0.join("link");
    std::os::unix::fs::symlink(&elf, &link)?;
    let hard = tmp.0.join("hard");
    fs::hard_link(&elf, &hard)?;
    let p = Program::<Elf64>::open_elf(&elf)?;
    for alias in [&elf, &link, &hard] {
        let mut req = IndexBuildRequest::new(&p);
        req.output = Some(IndexOutput::new(alias));
        assert!(req.build().is_err());
        assert!(ir_sdk::emit::same_file(alias, &elf));
        assert!(ir_workbench::workspace::patches::write_new_file_safe(alias, b"invalid").is_err());
        assert_eq!(fs::read(&elf)?, bytes);
    }
    Ok(())
}
#[test]
fn malformed_images_and_json_fail_cleanly() {
    for bytes in [vec![], vec![0xff; 64], b"\x7fELF".to_vec(), b"MZ".to_vec()] {
        assert!(Program::<Elf64>::from_elf_bytes(bytes.clone()).is_err());
        assert!(Program::<ir_sdk::Pe64>::from_pe_bytes(bytes.clone()).is_err());
        assert!(Program::<ir_sdk::N64>::from_n64_bytes(bytes).is_err());
    }
    for bad in ["{", "null", "[]", "{\"garbage\":true}"] {
        assert!(ir_sdk::verify::contract::decode(bad.as_bytes(), None, 4096, None).is_err());
        assert!(ir_sdk::standalone::parse(bad).is_err());
    }
}
