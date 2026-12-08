//! Opt-in binary-only test for exact export and composition on paired Emerald images.
use std::{error::Error, fs, path::{Path, PathBuf}, process::Command};

use ir_analysis::project::Project;
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn path(p: &Path) -> &str { p.to_str().expect("UTF-8 test path") }

fn verify(args: &[&str]) -> Result<String> {
    let run = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["verify", "--require", "exact-total"]).args(args).output()?;
    assert!(run.status.success(), "{args:?}\n{}\n{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    let out = String::from_utf8(run.stdout)?;
    assert!(out.contains("PROVED EQUIVALENT"), "{out}");
    Ok(out)
}

fn fixed_ram(base: u32, hex: &str) -> Value {
    json!({"kind":"ram", "base":base, "bytes":[{"hex":hex}]})
}

fn symbolic_ram(base: u32, count: usize, mask: u8) -> Value {
    json!({"kind":"ram", "base":base, "bytes":[{"fill":{"count":count,"value":0,"free":mask}}]})
}

fn word(address: u32, width: u16) -> Value {
    json!({"memory":{"address":address,"width":width,"endian":"le"}})
}

#[test]
#[ignore = "requires the reference paired ELF and ROM in POKEEMERALD_DIR"]
fn item_hold_effect_exact_receipt_composes_into_real_caller() -> Result<()> {
    let checkout = PathBuf::from(std::env::var("POKEEMERALD_DIR")?);
    let root = std::env::temp_dir().join(format!("emerald-receipt-{}", std::process::id()));
    fs::create_dir(&root)?;
    let root = Scratch(root);
    let receipts = root.0.join("receipts");
    let out = verify(&["--demo", "GetItemHoldEffect", "--real", "--checkout", path(&checkout), "--export-summary", path(&receipts)])?;
    assert!(out.contains("substitute this receipt"), "{out}");
    let project = Project::load(&receipts)?;
    let [receipt] = project.summaries.as_slice() else { return Err("expected one receipt".into()); };
    assert!(receipt.verification.is_exact());

    // Fixed pointers and two possible selectors exercise both direct call sites.
    // The local path reads a symbolic halfword; the other reads a symbolic byte.
    // Observe the stored result and command pointer, not unrelated memory.
    let mut regions = vec![
        symbolic_ram(0x0200_0001, 1, 1),                      // command selector
        fixed_ram(0x0203_ab38, "00000002"),                  // command pointer
        fixed_ram(0x0203_ab3c, "00"),                        // local battler
        fixed_ram(0x0202_420c, "01"),                        // other battler
        fixed_ram(0x0202_4064, "00"),                        // selects the local side
        symbolic_ram(0x0202_40b2, 2, 255),                   // local item
        fixed_ram(0x0202_44a8, "00010002"),                  // state pointer
        fixed_ram(0x0200_0114, "0003000200020002"),          // result and remote row pointers
        symbolic_ram(0x0200_0245, 1, 255),                   // remote item
        symbolic_ram(0x0200_0308, 4, 255),                   // result word
        symbolic_ram(0x0300_7eec, 20, 255),                  // caller and erased callee stack windows
    ];
    let elf_path = checkout.join("pokeemerald.elf");
    let elf_bytes = fs::read(&elf_path)?;
    let elf = gba_image::parse_elf(&elf_bytes)?;
    let caller = elf.symbol_by_name("Cmd_get_hold_effect").ok_or("missing caller ELF symbol")?;
    // Not all caller literals must fold for composition. Keep them mapped for replay.
    regions.push(json!({"kind":"read_only", "base":caller.address() & !1, "from_rom":caller.size()}));
    let table = receipt.footprint.memory_reads.iter().find(|r| r.end - r.start == 376 * 44 + 1)
        .ok_or("expected the immutable hold-effect table envelope")?.start;
    for r in &receipt.footprint.memory_reads {
        regions.push(json!({"kind":"read_only", "base":r.start, "from_rom":r.end-r.start}));
    }
    let contract = json!({
        "registers": [
            {"id":4,"init":{"range":{"width":32,"lo":0,"hi":"0xffffffff"}}},
            {"id":13,"init":{"fixed":"0x03007f00:bv32"}},
            {"id":14,"init":{"fixed":"0x0800ff01:bv32"}}
        ],
        "regions": regions,
        "preserved": [4,13],
        "binary_args": [],
        "spec_args": [word(0x0200_0001, 8), word(0x0202_40b2, 16), word(0x0200_0245, 8)],
        "outputs": [
            {"binary":word(0x0200_0308, 32),"spec":{"return":0}},
            {"binary":word(0x0203_ab38, 32),"spec":{"return":1}}
        ],
        "binary_exit": {"indirect":{"address":"0x0800ff00","mode":"thumb"}},
        "binary_bus":"gba", "spec_bus":"flat"
    });
    let spec = format!("fn @command(%selector: bv8, %local: bv16, %remote: bv8) -> (bv32, bv32) {{
    entry:
        %is_local: bv1 = eq %selector, 1:bv8
        %a: bv32 = zext[bv32] %local
        %b: bv32 = zext[bv32] %remote
        %item: bv32 = select %is_local, %a, %b
        %valid: bv1 = ule %item, 376:bv32
        %index: bv32 = select %valid, %item, 0:bv32
        %offset: bv32 = mul %index, 44:bv32
        %addr: bv32 = add {table:#x}:bv32, %offset
        %effect: bv8 = read_mem[bv8, le, align=1] %addr
        %out: bv32 = zext[bv32] %effect
        ret %out, 0x02000002:bv32
    }}");
    let spec_path = root.0.join("caller.ir");
    let contract_path = root.0.join("caller.json");
    fs::write(&spec_path, spec)?;
    fs::write(&contract_path, serde_json::to_vec(&contract)?)?;
    let out = verify(&["--elf", path(&checkout.join("pokeemerald.elf")), "--rom", path(&checkout.join("pokeemerald.gba")),
        "--symbol", "Cmd_get_hold_effect", "--callee-summary", path(&receipts), "--spec", path(&spec_path), "--contract", path(&contract_path)])?;
    assert_eq!(out.matches("summary of GetItemHoldEffect at").count(), 2, "{out}");
    assert!(out.contains("Erased callee windows: no access"), "{out}");
    Ok(())
}

#[test]
#[ignore = "requires the reference paired ELF and ROM in POKEEMERALD_DIR"]
fn emerald_remainder_contract_sharpens_the_nature_call_without_relabeling_checksum() -> Result<()> {
    use ir_analysis::{
        Pc,
        project::contracts::{CalleeContract, DeclaredMemory, DeclaredReturn, DECLARED_CALLEE_CONTRACTS},
        value::{RemainderTransport, RemainderTrust},
    };
    let checkout = PathBuf::from(std::env::var("POKEEMERALD_DIR")?);
    let rom = fs::read(checkout.join("pokeemerald.gba"))?;
    let elf_bytes = fs::read(checkout.join("pokeemerald.elf"))?;
    let elf = gba_image::parse_elf(&elf_bytes)?;
    let helper = elf.symbol_by_name("__umodsi3").ok_or("missing remainder helper")?.address();
    let entry = Pc(if helper & 1 == 0 { arch_gba::ARM.0 } else { arch_gba::THUMB.0 }, helper & !1);
    let sha1: String = arch_common::image_sha1(&rom).iter().map(|byte| format!("{byte:02x}")).collect();
    let root = Scratch(std::env::temp_dir().join(format!("emerald-remainder-{}", std::process::id())));
    fs::create_dir(&root.0)?;
    fs::create_dir(root.0.join("facts"))?;
    fs::write(root.0.join("manifest.json"), serde_json::to_vec(&json!({
        "version": 1, "sha1": sha1, "isa": "gba", "abi": "aapcs", "contracts": [DECLARED_CALLEE_CONTRACTS],
    }))?)?;
    fs::write(root.0.join("facts/contracts.jsonl"), serde_json::to_string(&CalleeContract {
        allocator: None,
        address: entry, evidence: "AAPCS unsigned remainder on normal return, with a nonzero entry divisor".into(),
        reads: vec![0, 1], writes: vec![0, 1, 2, 3, 12, arch_gba::N.0, arch_gba::Z.0, arch_gba::C.0, arch_gba::V.0],
        must_write: vec![0], memory_reads: DeclaredMemory::Unknown, memory_writes: DeclaredMemory::Unknown,
        returns: vec![DeclaredReturn { register: 0, max: None, remainder_by: Some(1) }],
        noreturn: false,
    })?)?;
    let out = root.0.join("emerald.index");
    let run = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["inspect", "--real", "--checkout", path(&checkout), "--symbol", "GetNatureFromPersonality",
            "--symbol", "CalculateBoxMonChecksum", "--project", path(&root.0), "--max-functions", "64",
            "--index-all", "--index-out", path(&out)]).output()?;
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let index = ir_index::Index::read(fs::read(out)?.as_slice())?;
    let leaf = index.functions.iter().find(|row| row.entry == entry).ok_or("no remainder helper row")?;
    let [claim] = leaf.return_remainders.as_slice() else { return Err("missing scoped return claim".into()) };
    let scoped = claim.scoped.as_ref().ok_or("missing return scope")?;
    assert_eq!((claim.register, claim.divisor, scoped.bits), (0, 1, 32));
    assert_eq!(scoped.basis.trust, RemainderTrust::DeclaredContract);
    assert_eq!(scoped.basis.transport, RemainderTransport::Local);
    let row = |name| index.functions.iter().find(|row| row.name == name);
    let nature = row("GetNatureFromPersonality").ok_or("missing nature caller row")?;
    assert!(nature.remainder_uses.iter().any(|site| site.callee == entry && site.claim.scoped == *scoped), "{nature:?}");
    assert_eq!(nature.returns.iter().find(|fact| fact.register == 0).map(|fact| fact.unsigned), Some((0, 24)));
    let checksum = row("CalculateBoxMonChecksum").ok_or("missing checksum row")?;
    assert!(checksum.failure.is_none() && checksum.return_remainders.is_empty(), "{checksum:?}");
    Ok(())
}
