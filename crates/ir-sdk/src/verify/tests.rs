//! Load, prove and replay through the public Subject interface.
use super::{ElfEntry, EntryRange, Guest, Input, LoadOptions, Replay, Subject, demo, load};
use ir_sat::spec::{DifferentialOptions, ExactLimits, Verdict};
use std::path::Path;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

const GUEST: &str = "\
fn @guest(%x: bv32, %y: bv32) -> bv32 {
entry:
    %sum: bv32 = add %x, %y
    ret %sum
}";
const FALSE_SPEC: &str = "\
fn @wrong(%x: bv32, %y: bv32) -> bv32 {
entry:
    %sum: bv32 = add %x, %y
    %off_by_one: bv32 = add %sum, 1:bv32
    ret %off_by_one
}";
const FILE_CONTRACT: &str = r#"{
        "registers": [{"id": 0, "init": {"range": {"width": 32, "lo": 1, "hi": 15}}}],
        "regions": [{"base": "0x02000000", "kind": "read_only", "bytes": [{"hex": "feabcd12"}]}],
        "binary_args": [{"register": 0}, {"memory": {"address": "0x02000000", "width": 32, "endian": "be"}}],
        "spec_args": [{"register": 0}, {"constant": "0xfeabcd12:bv32"}],
        "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
        "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat"
    }"#;
const MACHINE_SPEC: &str = "\
fn @spec(%x: bv32) -> bv32 {
entry:
    %sum: bv32 = add %x, 1:bv32
    ret %sum
}";
const MACHINE_CONTRACT: &str = r#"{
        "registers": [{"id": 0, "init": {"range": {"width": 32, "lo": 0, "hi": "0xffffffff"}}},
                      {"id": 14, "init": {"fixed": "0x03007f01:bv32"}}],
        "binary_args": [], "spec_args": [{"register": 0}],
        "outputs": [{"binary": {"register": 0}, "spec": {"return": 0}}],
        "binary_exit": {"indirect": {"address": "0x03007f00", "mode": "thumb"}},
        "binary_bus": "gba", "spec_bus": "flat"
    }"#;

struct Temp(PathBuf);

impl Temp {
    fn new() -> Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "verify_spec-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
    fn path(&self, name: &str) -> String {
        self.0.join(name).display().to_string()
    }
    fn file(&self, name: &str, data: impl AsRef<[u8]>) -> Result<String> {
        let path = self.path(name);
        fs::write(&path, data)?;
        Ok(path)
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn files(
    guest: Guest<'_>,
    spec: &str,
    contract: &str,
    options: LoadOptions<'_>,
) -> Result<Subject> {
    Subject::load(
        Input::Files {
            guest,
            spec: Path::new(spec),
            contract: Path::new(contract),
        },
        options,
    )
}
fn ir(guest: &str, spec: &str, contract: &str) -> Result<Subject> {
    files(
        Guest::Ir(Path::new(guest)),
        spec,
        contract,
        Default::default(),
    )
}
fn raw(path: &Path, pc: u64, mode: ir_core::ast::ContextId) -> Result<Guest<'_>> {
    Ok(Guest::Raw {
        rom: path,
        entry: ir_index::GuestCodePc::resolve(
            &arch_common::abi::AAPCS,
            ir_index::overlay::PcSelector {
                pc,
                context: Some(mode.0),
            },
        )?,
    })
}
fn proof(subject: &Subject) -> Result<super::Proof> {
    Ok(subject.exact(ExactLimits::default())?)
}
fn publish(subject: Subject, path: &Path) -> Result<()> {
    let Verdict::ProvedEquivalent { certificate } = proof(&subject)?.verdict else {
        return Err("not total".into());
    };
    super::publish_checked(
        path,
        &subject.requests(&certificate)?,
        crate::CalleePolicy::ProjectVerified,
    )?;
    Ok(())
}
fn pair(tmp: &Temp) -> Result<Vec<u8>> {
    let elf = demo::FIXTURE_ELF;
    tmp.file("pokeemerald.elf", elf)?;
    let rom = demo::fixture_rom(&gba_image::parse_elf(elf)?)?;
    tmp.file("pokeemerald.gba", &rom)?;
    Ok(rom)
}
#[test]
fn scaffold_selects_a_symbol_from_the_checkout_pair() -> Result<()> {
    let tmp = Temp::new()?;
    let rom = pair(&tmp)?;
    let elf = gba_image::parse_elf(demo::FIXTURE_ELF)?;
    let cart = gba_image::ExecutableRom::new(&elf, &rom)?;
    let scaffold = super::scaffold::cartridge(&cart, ElfEntry::Symbol("GetItemHoldEffect"), None)?;
    assert!(scaffold["registers"].is_array());
    assert!(super::scaffold::cartridge(&cart, ElfEntry::Symbol("not_a_function"), None).is_err());
    Ok(())
}
#[test]
fn rejects_oversized_verify_inputs_before_parsing() -> Result<()> {
    let tmp = Temp::new()?;
    let spec = tmp.file("spec.ir", GUEST)?;
    let contract = tmp.file("contract.json", FILE_CONTRACT)?;
    let oversized = tmp.path("oversized");
    fs::File::create(&oversized)?.set_len(16 * 1024 * 1024 + 1)?;
    for (g, s, c) in [
        (&oversized, &spec, &contract),
        (&spec, &oversized, &contract),
        (&spec, &spec, &oversized),
    ] {
        let error = ir(g, s, c)
            .err()
            .ok_or("accepted oversized file")?
            .to_string();
        assert!(
            error.contains(&oversized) && error.contains("byte limit"),
            "{error}"
        );
    }
    Ok(())
}
#[test]
fn generic_files_prove_and_replay_a_false_spec() -> Result<()> {
    let tmp = Temp::new()?;
    let guest = tmp.file("guest.ir", GUEST)?;
    let correct = tmp.file("correct.ir", GUEST.replace("@guest", "@correct"))?;
    let wrong = tmp.file("wrong.ir", FALSE_SPEC)?;
    let contract = tmp.file("contract.json", FILE_CONTRACT)?;
    let correct = ir(&guest, &correct, &contract)?;
    let wrong = ir(&guest, &wrong, &contract)?;
    let published = tmp.0.join("proof");
    publish(ir(&guest, &tmp.path("correct.ir"), &contract)?, &published)?;
    let manifest: ir_sat::receipt::wire::Manifest =
        ir_sat::receipt::wire::decode(&fs::read(published.join("manifest.json"))?)?;
    assert_eq!(manifest.format, ir_sat::receipt::wire::PACKAGE);
    for (verdict, seed) in [
        (proof(&wrong)?.verdict, None),
        (
            wrong.sample(DifferentialOptions {
                cases: 4,
                seed: 42,
                ..Default::default()
            })?,
            Some(42),
        ),
    ] {
        let Verdict::Counterexample(mismatch) = verdict else {
            return Err("missed mismatch".into());
        };
        let bytes = wrong.witness(&mismatch, seed)?;
        if seed.is_some() {
            let doc: serde_json::Value = serde_json::from_slice(&bytes)?;
            assert_eq!(doc["seed"], "0x2a");
            assert_eq!(doc["case"], 0);
        }
        assert!(matches!(wrong.replay(&bytes, 10_000)?, Replay::Differs(_)));
        assert!(matches!(correct.replay(&bytes, 10_000)?, Replay::Agrees(_)));
    }
    Ok(())
}
#[test]
fn fixture_and_raw_rom_check_explicit_gba_interface() -> Result<()> {
    let tmp = Temp::new()?;
    let spec = tmp.file("spec.ir", MACHINE_SPEC)?;
    let contract = tmp.file("contract.json", MACHINE_CONTRACT)?;
    let fixture = files(Guest::Fixture, &spec, &contract, Default::default())?;
    assert!(matches!(
        proof(&fixture)?.verdict,
        Verdict::ProvedEquivalent { .. }
    ));

    let mut image = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
    image.extend([0x01, 0x30, 0x70, 0x47]);
    let rom = tmp.file("game.gba", image)?;
    let lifted = files(
        raw(
            Path::new(&rom),
            0x080000c0,
            arch_common::registers::gba::THUMB,
        )?,
        &spec,
        &contract,
        Default::default(),
    )?;
    assert!(matches!(
        lifted.sample(DifferentialOptions {
            seed: 42,
            cases: 8,
            ..Default::default()
        })?,
        Verdict::DifferentialPassed { cases: 8, .. }
    ));
    Ok(())
}
#[test]
fn verify_rejects_regions_outside_the_typed_gba_bus_map() -> Result<()> {
    let tmp = Temp::new()?;
    let guest = tmp.file("guest.ir", "fn @guest() -> bv8 { entry: ret 0:bv8 }")?;
    for (base, kind, reason) in [
        ("0x0e000000", "ram", "save bus"),
        ("0x0e000000", "read_only", "save bus"),
        ("0x08000000", "ram", "read-only cartridge ROM"),
        ("0x04000000", "ram", "I/O MMIO"),
        ("0x100000000", "read_only", "GBA address exceeds 32 bits"),
    ] {
        let contract = tmp.file("contract.json", format!(r#"{{
                "registers": [],
                "regions": [{{"base": "{base}", "kind": "{kind}", "bytes": [{{"fill": {{"count": 1, "value": 0, "free": "0xff"}}}}]}}],
                "binary_args": [], "spec_args": [],
                "outputs": [{{"binary": {{"return": 0}}, "spec": {{"return": 0}}}}],
                "binary_exit": "return", "binary_bus": "gba", "spec_bus": "flat"
            }}"#))?;
        let subject = ir(&guest, &guest, &contract)?;
        let errors = [
            subject.exact(Default::default()).err(),
            subject.sample(Default::default()).err(),
        ];
        for error in errors {
            let error = error.ok_or("accepted invalid address")?;
            assert!(error.contains(reason), "{base} {kind}: {error}");
        }
    }
    Ok(())
}
#[test]
fn checked_alignment_rejects_misaligned_cpu_address() -> Result<()> {
    let tmp = Temp::new()?;
    let spec = tmp.file(
        "spec.ir",
        "fn @spec() -> bv32 {\nentry:\n    ret 0x01040302:bv32\n}",
    )?;
    let contract = tmp.file(
        "contract.json",
        r#"{
            "registers": [{"id": 0, "init": {"fixed": "0x02000001:bv32"}},
                          {"id": 14, "init": {"fixed": "0x03007f01:bv32"}}],
            "regions": [{"base":"0x02000000","kind":"read_only","bytes":[{"hex":"01020304"}]}],
            "binary_args": [], "spec_args": [],
            "outputs": [{"binary": {"register": 0}, "spec": {"return": 0}}],
            "binary_exit": {"indirect": {"address": "0x03007f00", "mode": "thumb"}},
            "binary_bus": "gba", "spec_bus": "flat"
        }"#,
    )?;
    let mut image = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
    image.extend([0x00, 0x68, 0x70, 0x47]); // ldr r0,[r0]; bx lr
    let rom = tmp.file("unaligned.gba", image)?;
    let load = |aligned| {
        files(
            raw(
                Path::new(&rom),
                load::FIXTURE_ENTRY,
                arch_common::registers::gba::THUMB,
            )?,
            &spec,
            &contract,
            LoadOptions {
                aligned,
                ..Default::default()
            },
        )
    };
    let lossless = load(false)?;
    assert!(matches!(
        proof(&lossless)?.verdict,
        Verdict::ProvedEquivalent { .. }
    ));
    let aligned = load(true)?;
    for e in [
        aligned.exact(Default::default()).err(),
        aligned
            .sample(DifferentialOptions {
                cases: 1,
                ..Default::default()
            })
            .err(),
    ] {
        let error = e.ok_or("unproved alignment")?;
        assert!(error.contains("alignment precondition"), "{error}");
    }
    Ok(())
}
#[test]
fn identical_programs_without_declared_input_do_not_pass() -> Result<()> {
    let tmp = Temp::new()?;
    let guest = tmp.file(
        "guest.ir",
        "fn @guest() -> bv32 {\nentry:\n    %x: bv32 = read_reg[0, bv32]\n    ret %x\n}",
    )?;
    let contract = tmp.file(
        "contract.json",
        r#"{
            "binary_args": [], "spec_args": [],
            "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
            "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat"
        }"#,
    )?;
    let query = ir(&guest, &guest, &contract)?;
    assert!(query.exact(Default::default()).is_err());
    assert!(query.sample(Default::default()).is_err());
    Ok(())
}
#[test]
fn nested_machine_resume_requires_both_address_and_context() -> Result<()> {
    let tmp = Temp::new()?;
    let spec = tmp.file("spec.ir", MACHINE_SPEC)?;
    let mut interface: serde_json::Value = serde_json::from_str(MACHINE_CONTRACT)?;
    interface["registers"]
        .as_array_mut()
        .expect("registers")
        .push(serde_json::json!({
            "id": 13, "init": {"fixed": "0x03007ef0:bv32"}
        }));
    interface["regions"] = serde_json::json!([
        {"base":"0x03007eec", "kind":"ram", "bytes":[{"hex":"00000000"}]}
    ]);
    interface["preserved"] = serde_json::json!([13]);
    let contract = tmp.file("contract.json", serde_json::to_vec(&interface)?)?;
    let base = [
        0xb500u16, 0x3000, 0xf000, 0xf804, 0x3001, 0xbc02, 0x4708, 0x3000,
    ];
    for (tail, expected) in [
        (&[0x4770u16][..], None),                                      // bx lr
        (&[0x4671, 0x2201, 0x4391, 0x4708][..], Some("ContextId(0)")), // ARM, same aligned PC
        (&[0x4671, 0x3102, 0x4708][..], Some("134217930")),            // Thumb, decoded PC + 2
    ] {
        let mut rom = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
        rom.extend(base.iter().chain(tail).flat_map(|op| op.to_le_bytes()));
        let path = tmp.file("nested.gba", rom)?;
        let query = files(
            raw(
                Path::new(&path),
                load::FIXTURE_ENTRY,
                arch_common::registers::gba::THUMB,
            )?,
            &spec,
            &contract,
            Default::default(),
        )?;
        let result = query.exact(Default::default());
        if let Some(reason) = expected {
            let error = result.err().ok_or("accepted wrong return")?;
            assert!(
                error.contains("wrong exit") && error.contains(reason),
                "{error}"
            );
        } else {
            assert!(matches!(result?.verdict, Verdict::ProvedEquivalent { .. }));
        }
    }
    Ok(())
}
#[test]
fn callee_summaries_compose_into_verified_callers() -> Result<()> {
    let tmp = Temp::new()?;
    pair(&tmp)?;
    let load = |name, mutant, range, dependencies| {
        Subject::load(
            Input::Demo {
                name,
                real: Some(&tmp.0),
                mutant,
                inductive: false,
                invariant: None,
                entry_range: range,
                extra_results: false,
            },
            LoadOptions {
                original_code: true,
                dependencies,
                ..Default::default()
            },
        )
    };
    let exact = tmp.0.join("exact");
    let narrow = tmp.0.join("narrow");
    for (dir, range) in [
        (&exact, None),
        (
            &narrow,
            Some(EntryRange {
                register: ir_core::ast::RegId(0),
                lo: 0,
                hi: 0x100,
            }),
        ),
    ] {
        let child = load("SanitizeItemId", false, range, None)?;
        publish(child, dir)?;
        let getter = load("GetItemHoldEffect", false, None, Some(dir))?;
        let checked = proof(&getter)?;
        assert!(matches!(checked.verdict, Verdict::ProvedEquivalent { .. }));
        let calls = getter
            .contract()
            .calls
            .as_ref()
            .ok_or("missing bound calls")?;
        assert!(calls.decisions().any(|d| d.applied.is_some()));
        if dir == &narrow {
            assert!(
                checked.telemetry.original_callee_activations > 0
                    || checked.telemetry.guarded_original_activations > 0
            );
        }
        assert!(matches!(
            getter.sample(DifferentialOptions {
                cases: 3,
                ..Default::default()
            })?,
            Verdict::DifferentialPassed { cases: 3, .. }
        ));
    }
    let getter = load("GetItemHoldEffect", false, None, Some(&exact))?;
    let mutant = load("GetItemHoldEffect", true, None, Some(&exact))?;
    let Verdict::Counterexample(witness) = proof(&mutant)?.verdict else {
        return Err("admitted mutant".into());
    };
    let bytes = mutant.witness(&witness, None)?;
    assert!(matches!(mutant.replay(&bytes, 10_000)?, Replay::Differs(_)));
    assert!(matches!(getter.replay(&bytes, 10_000)?, Replay::Agrees(_)));
    publish(getter, &tmp.0.join("caller"))?;
    let child = fs::read_dir(exact.join("proofs"))?
        .next()
        .ok_or("missing child")??;
    fs::write(child.path(), b"{}")?;
    assert!(load("GetItemHoldEffect", false, None, Some(&exact)).is_err());
    Ok(())
}
#[test]
fn contract_loops_prove_an_accumulator_or_report_the_failed_obligation() -> Result<()> {
    const MULTIPLY: &str = "fn @multiply(%a: bv32, %b: bv32) -> bv32 {
  entry:
    jump loop(%b, 0:bv32)
  loop(%n: bv32, %acc: bv32):
    %done: bv1 = eq %n, 0:bv32
    br_if %done, exit, body
  body:
    %next_acc: bv32 = add %acc, %a
    %next_n: bv32 = sub %n, 1:bv32
    jump loop(%next_n, %next_acc)
  exit:
    ret %acc
}";
    const PRODUCT: &str = "fn @product(%a: bv32, %b: bv32) -> bv32 {\n  entry:\n    %p: bv32 = mul %a, %b\n    ret %p\n}";
    const INVARIANT: &str = "fn @inv(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 {
  entry:
    %done: bv32 = sub %b, %n
    %want: bv32 = mul %a, %done
    %ok: bv1 = eq %acc, %want
    ret %ok
}";
    let tmp = Temp::new()?;
    let guest = tmp.file("multiply.ir", MULTIPLY)?;
    let spec = tmp.file("product.ir", PRODUCT)?;
    let contract = |invariant: &str,
                    variant: bool,
                    split: Option<serde_json::Value>|
     -> Result<String> {
        let mut lp = serde_json::json!({
            "header": 1,
            "invariant": {"ir": invariant, "args": [{"entry": 0}, {"entry": 1}, {"param": 0}, {"param": 1}]},
        });
        if variant {
            lp["variant"] = serde_json::json!({"ir": "fn @count(%n: bv32) -> bv32 { entry: ret %n }", "args": [{"param": 0}]});
        }
        if let Some(split) = split {
            lp["split"] = split;
        }
        let full = serde_json::json!({"range": {"width": 32, "lo": 0, "hi": "0xffffffff"}});
        let json = serde_json::json!({
            "registers": [{"id": 0, "init": full}, {"id": 1, "init": full}],
            "binary_args": [{"register": 0}, {"register": 1}], "spec_args": [{"register": 0}, {"register": 1}],
            "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
            "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat", "loops": [lp],
        });
        tmp.file(
            &format!(
                "contract-{}.json",
                NEXT_FILE.fetch_add(1, Ordering::Relaxed)
            ),
            json.to_string(),
        )
    };
    static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
    let run_with = |contract: &str| proof(&ir(&guest, &spec, contract)?);
    let total = run_with(&contract(INVARIANT, true, None)?)?;
    assert!(matches!(total.verdict, Verdict::ProvedEquivalent { .. }));
    assert!(!total.obligations.is_empty());
    let partial = run_with(&contract(INVARIANT, false, None)?)?;
    assert!(matches!(partial.verdict, Verdict::ProvedPartial { .. }));
    assert!(!partial.scope.ok_or("partial scope")?.is_closed_total());
    let bad = run_with(&contract(
        "fn @t(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 { entry: ret 1:bv1 }",
        true,
        None,
    )?)?;
    assert!(matches!(bad.verdict, Verdict::InvariantFailed(_)));
    let cases = serde_json::json!({"value":{"param":0},"cases":[0,1,2]});
    let Verdict::InvariantFailed(failure) =
        run_with(&contract(INVARIANT, true, Some(cases))?)?.verdict
    else {
        return Err("unchecked split".into());
    };
    assert!(super::contract::describe_failure(&failure).contains("SplitRange"));
    let range = serde_json::json!({"value": {"param": 0}, "lo": 0, "cases": [1]});
    assert!(run_with(&contract(INVARIANT, true, Some(range))?).is_err());
    // Review regression: a huge range was materialized before its size was checked.
    let huge = serde_json::json!({"value": {"param": 0}, "lo": 0, "hi": "0xffffffffffffffff"});
    assert!(run_with(&contract(INVARIANT, true, Some(huge))?).is_err());
    Ok(())
}
#[test]
fn fixed_arm_exit_can_use_entry_sp_without_export() -> Result<()> {
    let dir = std::env::temp_dir().join(format!("fixed-entry-sp-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    let (rom, spec, contract) = (
        dir.join("raw.gba"),
        dir.join("spec.ir"),
        dir.join("contract.json"),
    );
    // ldrb r0,[sp]; bx lr
    let mut image = vec![0; 0x100];
    image.extend(
        [0xe5dd0000u32, 0xe12fff1e]
            .into_iter()
            .flat_map(u32::to_le_bytes),
    );
    std::fs::write(&rom, image)?;
    std::fs::write(&spec, "fn @result() -> bv32 { entry: ret 42:bv32 }")?;
    std::fs::write(&contract, serde_json::json!({
        "registers": [{"id":13,"init":{"fixed":"0x02000000:bv32"}}, {"id":14,"init":{"fixed":"0x08000200:bv32"}}],
        "regions": [{"base":{"entry_sp":0},"kind":"ram","bytes":[{"hex":"2a"}]}],
        "binary_args":[], "spec_args":[], "outputs":[{"binary":{"register":0},"spec":{"return":0}}],
        "binary_exit":{"indirect":{"address":"0x08000200","mode":"arm"}}, "binary_bus":"gba", "spec_bus":"flat"
    }).to_string())?;
    let subject = Subject::load(
        Input::Files {
            guest: raw(&rom, 0x08000100, arch_common::registers::gba::ARM)?,
            spec: &spec,
            contract: &contract,
        },
        Default::default(),
    )?;
    let verdict = proof(&subject);
    fs::remove_dir_all(dir)?;
    assert!(matches!(verdict?.verdict, Verdict::ProvedEquivalent { .. }));
    Ok(())
}
