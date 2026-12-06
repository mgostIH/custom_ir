//! The analyst gets two linked images, their admissible ELF maps, and a scalar spec.
//! No compiler, C source, network, or commercial ROM participates in this test.
use std::{error::Error, fs, path::{Path, PathBuf}, process::Command};
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;
fn cli(args: &[&str], code: i32) -> Result<String> {
    let run = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output()?;
    assert_eq!(run.status.code(), Some(code), "{args:?}\n{}\n{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    Ok(String::from_utf8(run.stdout)?)
}
fn path(p: &Path) -> &str { p.to_str().expect("UTF-8 test path") }
fn sha(bytes: &[u8]) -> String { arch_common::image_sha1(bytes).iter().map(|b|format!("{b:02x}")).collect() }

#[test]
fn reuse_the_spec_never_the_receipt() -> Result<()> {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let evidence = std::env::var_os("CUSTOM_IR_FIXTURE_EVIDENCE").map(PathBuf::from);
    let root = evidence.clone().unwrap_or_else(|| std::env::temp_dir().join(format!("two-build-{}", std::process::id())));
    fs::create_dir(&root)?;
    let mut helper_spec = fixture.join("helper.ir");
    for build in ["A", "B"] {
        let dir = root.join(build); fs::create_dir(&dir)?;
        let elf = dir.join("pokeemerald.elf"); let rom = dir.join("pokeemerald.gba");
        fs::copy(fixture.join(format!("{build}.elf")), &elf)?;
        fs::copy(fixture.join(format!("{build}.gba")), &rom)?;
        let elf_bytes = fs::read(&elf)?;
        let file = object::File::parse(&*elf_bytes)?;
        let symbol = |name| file.symbols().find(|s| s.name() == Ok(name)).expect("ELF symbol");
        let helper = symbol("helper");
        let literal = json!({"kind":"read_only", "base":helper.address() & !1, "from_rom":helper.size()});
        let idx = dir.join("index.gz");
        cli(&["inspect","--real","--checkout",path(&dir),"--index-all","--index-out",path(&idx)],0)?;
        let sites = cli(&["query",path(&idx),"--indirect-sites","dispatch"],0)?;
        assert!(sites.contains("TrampolineCall Field Corroborated targets=1"),"{sites}");
        assert!(sites.trim_end().ends_with(&format!("{:#x}/ctx1", helper.address() & !1)), "{sites}");
        fs::write(dir.join("dispatch.txt"),sites)?;
        for (name,expected,exit) in [("counter","dependent",1),("state","independent",0)] {
            let obs = format!("bb0:r0:mem:{:#x}:4",symbol(name).address());
            let report = cli(&["check","--real","--checkout",path(&dir),"--symbol","sample","--ram","--depends-on",&obs,"--format","json"],exit)?;
            assert_eq!(serde_json::from_str::<Value>(&report)?["observations"][0]["verdict"], expected);
            fs::write(dir.join(format!("{name}.json")),report)?;
        }
        let receipt = dir.join("receipts"); let proof = dir.join("proof");
        if build == "B" {
            let old = root.join("A/receipts");
            let result = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(["check","--real","--checkout",path(&dir),
                "--entry",&format!("{:#x}",symbol("caller").address()),"--callee-summary",path(&old),"--emit-ir"]).output()?;
            assert_eq!(result.status.code(),Some(2)); assert!(String::from_utf8_lossy(&result.stderr).contains("SHA-1 mismatch"));
        }
        for name in ["helper","caller"] {
            let input = ["verify","--elf",path(&elf),"--rom",path(&rom),"--symbol",name];
            let mut contract: Value = serde_json::from_str(&cli(&[&input[..], &["--scaffold-contract"]].concat(),0)?)?;
            contract["regions"] = json!([literal]);
            if name == "caller" {
                contract["regions"].as_array_mut().ok_or("expected region list")?.push(json!({"kind":"ram","base":"0x03007ec0","bytes":[{"fill":{"count":64,"value":0,"free":255}}]}));
            }
            let c = dir.join(format!("{name}-contract.json")); fs::write(&c,serde_json::to_vec_pretty(&contract)?)?;
            let caller_spec = fixture.join("caller.ir");
            let spec = if name == "helper" { &helper_spec } else { &caller_spec };
            let base = [&input[..], &["--spec",path(spec),"--contract",path(&c),"--format","json","--require","exact-total"]].concat();
            if build == "B" && name == "caller" {
                let a = root.join("A/receipts");
                let refusal = cli(&[&base[..], &["--callee-summary",path(&a)]].concat(),2)?;
                let negative: Value = serde_json::from_str(&refusal)?;
                assert_eq!(negative["verdict"],"inconclusive"); assert!(negative["error"].as_str().is_some_and(|s|s.contains("SHA-1 mismatch")),"{negative}");
                fs::write(dir.join("foreign-receipt.json"),refusal)?;
            }
            let extra = if name == "helper" { vec!["--export-summary",path(&receipt)] } else {vec!["--callee-summary",path(&receipt),"--proof-dir",path(&proof)]};
            let report = cli(&[&base[..], &extra].concat(),0)?;
            let verdict: Value = serde_json::from_str(&report)?;
            assert_eq!((&verdict["verdict"],&verdict["termination"]),(&json!("proved_equivalent"),&json!("proved")));
            fs::write(dir.join(format!("{name}-verdict.json")),report)?;
            if name == "helper" {
                let bytes = fs::read(&rom)?;
                let mismatch = ir_analysis::project::Project::load(&receipt)?.bind_summaries(&bytes,"gba","aapcs",&arch_gba::AAPCS,
                    |_,len| Ok(&bytes[..len as usize])).err().ok_or("accepted the wrong body from the same image")?;
                assert!(mismatch.contains("summary target SHA-1 mismatch"),"{mismatch}");
                let base = 0x0800_0000u64;
                let map = [(base,bytes.as_slice())];
                let set = ir_analysis::project::Project::load(&receipt)?.bind_summaries_with_readonly(&bytes,"gba","aapcs",&arch_gba::AAPCS,
                    &map, |addr,len| { let n = (addr.pc-base) as usize; Ok(&bytes[n..n+len as usize]) })?;
                let actual = ir_passes::ReadOnlyImage::new(&map)?;
                set.check_proof_image(&bytes,&actual)?;
                assert!(set.check_proof_image(b"another cartridge",&actual).is_err());
                assert!(set.check_proof_image(&bytes,&ir_passes::ReadOnlyImage::new(&[])?) .is_err());
            }
            if name == "caller" {
                let manifest: Value = serde_json::from_slice(&fs::read(proof.join("proof-manifest.json"))?)?;
                assert_eq!(verdict["evidence_kind"],"exact_drat"); assert_eq!(manifest["guest_sha1"], verdict["guest_ir_sha1"]);
                assert_eq!(manifest["spec_sha1"], verdict["spec_ir_sha1"]); assert_eq!(manifest["receipts"], verdict["imported_receipts"]);
                assert!(verdict["contract_sha1"].is_string()); assert_eq!(manifest["contract_sha1"],verdict["contract_sha1"]);
                assert_eq!(manifest["receipts"].as_array().ok_or("expected receipts")?.len(),1);
                let refs = manifest["refutations"].as_array().ok_or("expected refutations")?; assert!(refs.iter().any(|r| r["name"]=="miter"));
                for r in refs { for kind in ["cnf","drat"] {
                    assert_eq!(r[format!("{kind}_sha1")],sha(&fs::read(proof.join(r[kind].as_str().ok_or("missing proof path")?))?));
                } }
                contract["regions"].as_array_mut().ok_or("expected region list")?.remove(0);
                fs::write(&c,serde_json::to_vec(&contract)?)?;
                let refusal = cli(&[&base[..], &["--callee-summary",path(&receipt)]].concat(),2)?;
                assert!(refusal.contains("must map immutable receipt reads"),"{refusal}");
                contract["regions"].as_array_mut().ok_or("expected region list")?.insert(0,literal.clone()); fs::write(&c,serde_json::to_vec_pretty(&contract)?)?;
            }
        }
        if build == "A" { helper_spec = receipt.join("facts/specs/helper.ir"); }
    }
    if evidence.is_none() { fs::remove_dir_all(root)?; }
    Ok(())
}
