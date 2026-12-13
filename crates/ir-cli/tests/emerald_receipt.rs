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

/// Cut-point annotations for the reference ROM's lifted alignment and reduction
/// loops. The solver checks each annotation against the actual instructions.
fn remainder_cuts() -> Vec<Value> {
    let common = "
      %nonzero: bv1 = ne %bit, 0:bv32
      %mask: bv32 = sub %bit, 1:bv32
      %excess: bv32 = and %bit, %mask
      %single: bv1 = eq %excess, 0:bv32
      %power: bv1 = and %nonzero, %single
      %k: bv32 = ctz %bit
      %fits: bv1 = ule %k, 29:bv32
      %want: bv32 = shl %d, %k
      %reverse: bv32 = lshr %scaled, %k
      %scale_eq: bv1 = eq %scaled, %want
      %scale_fits: bv1 = eq %reverse, %d
      %frame: bv32 = sub %esp, 4:bv32
      %stack_ok: bv1 = eq %sp, %frame
      %a: bv1 = and %power, %fits
      %b: bv1 = and %scale_eq, %scale_fits
      %c: bv1 = and %a, %b
      %common: bv1 = and %c, %stack_ok
    ";
    let align = "
      %dividend: bv1 = eq %r, %n
      %at_least: bv1 = ule %d, %n
      %input: bv1 = and %dividend, %at_least
    ";
    let phase_one = format!("{align}
      %low: bv32 = and %k, 3:bv32
      %aligned: bv1 = eq %low, 0:bv32
      %limit_ok: bv1 = eq %limit, 0x10000000:bv32
      %configuration: bv1 = and %aligned, %limit_ok
      %phase: bv1 = and %input, %configuration
    ");
    let phase_two = format!("{align}
      %limit_ok: bv1 = eq %limit, 0x80000000:bv32
      %phase: bv1 = and %input, %limit_ok
    ");
    // At a reduction head, at most one subtraction of %scaled is needed.
    // Widen before doubling to include scaled divisors with bit 31 set.
    let reduce = "
      %wide_r: bv33 = zext[bv33] %r
      %wide_scaled: bv33 = zext[bv33] %scaled
      %twice: bv33 = shl %wide_scaled, 1:bv33
      %phase: bv1 = ult %wide_r, %twice
    ";
    [(26, 2, phase_one.as_str()), (35, 1, phase_two.as_str()), (42, 0, reduce)].into_iter().map(|(header, rank, phase)| {
        let next = if rank == 0 { "%bit".to_owned() } else { "%v".to_owned() };
        let decreasing = if rank == 0 { "" } else { "%v: bv32 = not %bit" };
        json!({
            "header": header,
            "invariant": {
                "args": [{"entry":0}, {"entry":1}, {"entry":13}, {"register":0}, {"register":1},
                         {"register":3}, {"register":4}, {"register":13}],
                "ir": format!("fn @cut(%n: bv32, %d: bv32, %esp: bv32, %r: bv32, %scaled: bv32,
                    %bit: bv32, %limit: bv32, %sp: bv32) -> bv1 {{
                    entry: {common} {phase} %ok: bv1 = and %common, %phase
                    ret %ok }}"),
            },
            "variant": {
                "args": [{"register":3}],
                "ir": format!("fn @rank(%bit: bv32) -> bv34 {{
                    entry: {decreasing}
                    %rank: bv34 = concat {rank}:bv2, {next}
                    ret %rank }}")
            },
            "split": {"value":{"register":3}, "cases": (0..30).map(|k| 1u32 << k).collect::<Vec<_>>()},
        })
    }).collect()
}

#[test]
#[ignore = "requires the reference paired ELF and ROM in POKEEMERALD_DIR"]
fn proved_guarded_emerald_remainder_only_sharpens_discharged_calls() -> Result<()> {
    use ir_analysis::value::{RemainderEvidence, RemainderObligations, RemainderTrust};
    let checkout = PathBuf::from(std::env::var("POKEEMERALD_DIR")?);
    let (elf_path, rom) = (checkout.join("pokeemerald.elf"), checkout.join("pokeemerald.gba"));
    let bytes = fs::read(&elf_path)?;
    let elf = gba_image::parse_elf(&bytes)?;
    let helper = elf.symbol_by_name("__umodsi3").ok_or("missing remainder helper")?;
    let entry = ir_analysis::Pc(arch_gba::THUMB.0, helper.address() & !1);
    let root = Scratch(std::env::temp_dir().join(format!("emerald-guarded-receipt-{}", std::process::id())));
    fs::create_dir(&root.0)?;
    let spec = root.0.join("bound.ir");
    let contract = root.0.join("contract.json");
    let receipts = std::env::var_os("IR_TEST_GUARDED_RECEIPTS").map_or_else(|| root.0.join("receipts"), PathBuf::from);
    fs::write(&spec, "fn @bound(%n: bv32, %d: bv32) -> bv32 { entry: ret 1:bv32 }")?;
    let registers: Vec<_> = (0..=arch_gba::T.0).map(|id| {
        let init = match ir_core::ast::RegId(id) {
            arch_gba::SP => json!({"fixed":"0x03007f00:bv32"}),
            arch_gba::LR => json!({"fixed":"0x03007e01:bv32"}),
            arch_gba::PC => json!({"fixed":format!("{:#x}:bv32", entry.1)}),
            arch_gba::T => json!({"fixed":"1:bv1"}),
            _ if id >= arch_gba::N.0 => json!({"range":{"width":1,"lo":0,"hi":1}}),
            _ => json!({"range":{"width":32,"lo":if id == 1 {4} else {0},"hi":"0xffffffff"}}),
        };
        json!({"id":id, "init":init})
    }).collect();
    fs::write(&contract, serde_json::to_vec(&json!({
        "registers": registers,
        "regions": [symbolic_ram(0x03007efc, 4, 255)],
        "preserved": [4,5,6,7,8,9,10,11,13], "binary_args": [],
        "spec_args": [{"register":0},{"register":1}],
        "outputs": [{"binary":{"register":0},"spec":{"return":0}}],
        "binary_exit": {"indirect":{"address":"0x03007e00","mode":"thumb"}},
        "binary_bus":"gba", "spec_bus":"flat", "loops": remainder_cuts(),
    }))?)?;
    let proof = verify(&["--elf", path(&elf_path), "--rom", path(&rom), "--symbol", "__umodsi3",
        "--spec", path(&spec), "--contract", path(&contract), "--guarded-return", "r0:r1:4",
        "--export-summary", path(&receipts)])?;
    assert!(proof.contains("termination proved") && proof.contains("Guarded postcondition"), "{proof}");
    println!("{proof}");
    let why = |symbol| -> Result<Value> {
        let run = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args([
            "why", "--kind", "guarded-return", "--real", path(&checkout), "--symbol", symbol,
            "--project", path(&receipts), "--format", "json",
        ]).output()?;
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        Ok(serde_json::from_slice(&run.stdout)?)
    };
    let nature = why("GetNatureFromPersonality")?;
    let nature = nature["observations"].as_array().and_then(|rows| rows.iter().find(|r| r["callee"] == "__umodsi3"))
        .ok_or("missing nature guarded receipt")?;
    assert_eq!(nature["entry_divisor_min"], 4, "{nature}");
    assert_eq!(nature["caller_divisor_facts"]["unsigned"], json!([25,25]), "{nature}");
    assert_eq!(nature["discharge"], "discharged_in_lifted_cfg", "{nature}");
    assert!(nature["guarded_result_outer_unsigned"].is_null(), "{nature}");
    assert_eq!(nature["lifted_cfg_guarded_result_outer_unsigned"], json!([0,24]), "{nature}");
    assert_eq!(nature["receipt"]["verification"]["kind"], "exact_inductive", "{nature}");
    let random = why("ScrCmd_random")?;
    let random = random["observations"].as_array().and_then(|rows| rows.iter().find(|r| r["callee"] == "__umodsi3"))
        .ok_or("missing random guarded receipt")?;
    assert_eq!(random["zero_divisor"], "may_be_zero", "{random}");
    assert_eq!(random["discharge"], "not_discharged", "{random}");
    assert!(random["guarded_result_outer_unsigned"].is_null(), "{random}");
    println!("Emerald why nature: {nature}\nEmerald why random: {random}");
    let result = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args([
        "check", "--real", "--checkout", path(&checkout), "--symbol", "GetNatureFromPersonality",
        "--project", path(&receipts), "--bounds", "return:r0", "--format", "json",
    ]).output()?;
    assert_eq!(result.status.code(), Some(2), "{result:?}");
    let check: Value = serde_json::from_slice(&result.stdout)?;
    assert_eq!(check["observations"][0]["evidence_kind"], "inconclusive_open_cfg", "{check}");
    assert_eq!(check["observations"][0]["lifted_cfg_outer"]["unsigned"], json!([0,24]), "{check}");
    assert!(!check["guarded_receipt_calls"].as_array().ok_or("missing guarded calls")?.is_empty(), "{check}");
    let mut mcp = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp", "--real", path(&checkout), "--project", path(&receipts)])
        .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn()?;
    {
        use std::io::Write;
        let mut input = mcp.stdin.take().ok_or("MCP stdin")?;
        writeln!(input, "{}", json!({"jsonrpc":"2.0","id":1,"method":"tools/call",
            "params":{"name":"check_bounds","arguments":{"target":"GetNatureFromPersonality","query":"return:r0"}}}))?;
    }
    let result = mcp.wait_with_output()?;
    assert!(result.status.success(), "{result:?}");
    let response: Value = serde_json::from_slice(&result.stdout)?;
    let tool: Value = serde_json::from_str(response["result"]["content"][0]["text"].as_str().ok_or("tool text")?)?;
    let bounds: Value = serde_json::from_str(tool["output"].as_str().ok_or("tool output")?)?;
    assert_eq!(bounds["observations"][0]["verdict"], "unknown", "{bounds}");
    assert_eq!(bounds["observations"][0]["lifted_cfg_verdict"], "complete_bounds", "{bounds}");
    assert_eq!(bounds["observations"][0]["lifted_cfg_outer"]["unsigned"], json!([0,24]));
    assert_eq!(bounds["guarded_receipts"][0]["entry_divisor_min"], 4);
    println!("Emerald MCP check_bounds: {bounds}");
    let pseudo = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args([
        "inspect", "--real", path(&checkout), "--symbol", "GetNatureFromPersonality",
        "--project", path(&receipts), "--root-only", "--max-functions", "1", "--format", "pseudo", "--smt-prune",
    ]).output()?;
    assert!(pseudo.status.success(), "{}", String::from_utf8_lossy(&pseudo.stderr));
    println!("Emerald guarded-receipt pseudo:\n{}", String::from_utf8(pseudo.stdout)?);

    let inspect = |out: &Path, project: Option<&Path>, jobs: &str| -> Result<()> {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_custom-ir"));
        cmd.args(["inspect", "--real", "--checkout", path(&checkout), "--symbol", "GetNatureFromPersonality",
            "--symbol", "ScrCmd_random", "--max-functions", "64", "--jobs", jobs, "--index-all", "--index-out", path(out)]);
        if let Some(project) = project { cmd.args(["--project", path(project)]); }
        let run = cmd.output()?;
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        Ok(())
    };
    let baseline = root.0.join("baseline.index");
    let after = root.0.join("guarded.index");
    inspect(&baseline, None, "1")?;
    inspect(&after, Some(&receipts), "1")?;
    let bytes = fs::read(&after)?;
    for jobs in ["4", "8", "12"] {
        let parallel = root.0.join(format!("guarded-{jobs}.index"));
        inspect(&parallel, Some(&receipts), jobs)?;
        assert_eq!(fs::read(parallel)?, bytes, "jobs={jobs}");
    }
    let before = ir_index::Index::read(fs::read(baseline)?.as_slice())?;
    let after = ir_index::Index::read(bytes.as_slice())?;
    let nature = |index: &ir_index::Index| -> Result<_> {
        let row = index.functions.iter().find(|row| row.name == "GetNatureFromPersonality").ok_or("missing nature caller")?;
        Ok((row.returns.iter().find(|fact| fact.register == 0).ok_or("no r0 interval")?.unsigned, row.remainder_uses.clone()))
    };
    let (old, _) = nature(&before)?;
    let (new, uses) = nature(&after)?;
    assert_eq!((old, new), ((0, 255), (0, 24)));
    let use_ = uses.iter().find(|site| site.callee == entry).ok_or("no discharged receipt at nature call")?;
    assert_eq!(use_.claim.scoped.obligations, RemainderObligations::EntryDivisorAtLeast { min: 4 });
    assert_eq!(use_.claim.scoped.basis.trust, RemainderTrust::ProvedReceipt);
    assert_eq!(use_.claim.scoped.basis.evidence, RemainderEvidence::Exact);
    let random = after.functions.iter().find(|row| row.name == "ScrCmd_random").ok_or("missing variable-divisor caller")?;
    assert!(random.failure.is_none() && random.remainder_uses.iter().all(|site| site.callee != entry), "{random:?}");
    println!("GetNatureFromPersonality r0: {old:?} -> {new:?}; ScrCmd_random: divisor may be zero, no guarded conclusion");
    Ok(())
}
