//! Opt-in binary-only test for exact export and composition on paired Emerald images.
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
};

use ir_sat::receipt::wire;
fn key(k: &wire::Digest) -> String {
    k.iter().map(|b| format!("{b:02x}")).collect()
}
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
#[path = "receipt_support/export.rs"]
mod export;
use export::prove;
use ir_sat::spec::Verdict;
use ir_sdk::verify::{Replay, Subject};
use ir_sdk::{
    Gba, MxcsrPolicy, Program as Image,
    verify::{ElfEntry, Guest, Input, LoadOptions, ReceiptSession},
};
use ir_workbench::claim::{publication::GuardedReturn, receipts::binding_report};
fn demo<'a>(checkout: &'a Path, name: &'a str) -> Input<'a> {
    Input::Demo {
        name,
        real: Some(checkout),
        mutant: false,
        inductive: false,
        invariant: None,
        entry_range: None,
        extra_results: false,
    }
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
    let child = root.0.join("sanitize");
    prove(
        demo(&checkout, "SanitizeItemId"),
        Default::default(),
        &child,
    )?;
    let proof = prove(
        demo(&checkout, "GetItemHoldEffect"),
        LoadOptions {
            dependencies: Some(&child),
            ..Default::default()
        },
        &receipts,
    )?;
    assert!(!proof.telemetry.applications.is_empty());
    assert_eq!(
        proof.scope.ok_or("missing proof scope")?.method,
        ir_sat::receipt::ExactMethod::ExactSatDrat
    );
    let manifest: wire::Manifest = wire::decode(&fs::read(receipts.join("manifest.json"))?)?;
    assert_eq!(manifest.format, wire::PACKAGE);
    assert_eq!(manifest.nodes.len(), 2);
    let root_node = manifest
        .nodes
        .iter()
        .find(|n| manifest.roots.contains(&n.proof))
        .ok_or("missing root")?;
    let receipt: wire::ClaimRecord = wire::decode(&fs::read(
        receipts.join(format!("claims/{}.json", key(&root_node.claim))),
    )?)?;
    let child_node = manifest
        .nodes
        .iter()
        .find(|n| n.proof != root_node.proof)
        .ok_or("missing transitive proof")?;

    // Fixed pointers and two possible selectors exercise both direct call sites.
    // The local path reads a symbolic halfword; the other reads a symbolic byte.
    // Observe the stored result and command pointer, not unrelated memory.
    let mut regions = vec![
        symbolic_ram(0x0200_0001, 1, 1),            // command selector
        fixed_ram(0x0203_ab38, "00000002"),         // command pointer
        fixed_ram(0x0203_ab3c, "00"),               // local battler
        fixed_ram(0x0202_420c, "01"),               // other battler
        fixed_ram(0x0202_4064, "00"),               // selects the local side
        symbolic_ram(0x0202_40b2, 2, 255),          // local item
        fixed_ram(0x0202_44a8, "00010002"),         // state pointer
        fixed_ram(0x0200_0114, "0003000200020002"), // result and remote row pointers
        symbolic_ram(0x0200_0245, 1, 255),          // remote item
        symbolic_ram(0x0200_0308, 4, 255),          // result word
        symbolic_ram(0x0300_7eec, 20, 255),         // shared caller and callee stack bytes
    ];
    let elf_path = checkout.join("pokeemerald.elf");
    let elf_bytes = fs::read(&elf_path)?;
    let elf = gba_image::parse_elf(&elf_bytes)?;
    let caller = elf
        .symbol_by_name("Cmd_get_hold_effect")
        .ok_or("missing caller ELF symbol")?;
    // Not all caller literals must fold for composition. Keep them mapped for replay.
    regions
        .push(json!({"kind":"read_only", "base":caller.address() & !1, "from_rom":caller.size()}));
    let table = receipt
        .domain
        .regions
        .iter()
        .find(|r| r.bytes.len() == 376 * 44 + 1)
        .ok_or("missing table")?
        .absolute_base()?;
    for r in &receipt.domain.regions {
        if r.kind == wire::RegionKind::ReadOnly {
            regions.push(
                json!({"kind":"read_only", "base":r.absolute_base()?, "from_rom":r.bytes.len()}),
            );
        }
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
    let spec = format!(
        "fn @command(%selector: bv8, %local: bv16, %remote: bv8) -> (bv32, bv32) {{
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
    }}"
    );
    let spec_path = root.0.join("caller.ir");
    let contract_path = root.0.join("caller.json");
    fs::write(&spec_path, &spec)?;
    fs::write(&contract_path, serde_json::to_vec(&contract)?)?;
    let rom_path = checkout.join("pokeemerald.gba");
    let load = || {
        Subject::load(
            Input::Files {
                guest: Guest::Elf {
                    elf: &elf_path,
                    rom: &rom_path,
                    entry: ElfEntry::Symbol("Cmd_get_hold_effect"),
                    mode: None,
                },
                spec: &spec_path,
                contract: &contract_path,
            },
            LoadOptions {
                dependencies: Some(&receipts),
                ..Default::default()
            },
        )
    };
    let proof = load()?.exact(Default::default())?;
    assert!(matches!(proof.verdict, Verdict::ProvedEquivalent { .. }));
    assert_eq!(proof.telemetry.applications.len(), 3);
    fs::write(
        &spec_path,
        spec.replace("0x02000002:bv32", "0x02000003:bv32"),
    )?;
    let caller = load()?;
    let proof = caller.exact(Default::default())?;
    let Verdict::Counterexample(mismatch) = proof.verdict else {
        return Err("mutant admitted".into());
    };
    let bytes = caller.witness(&mismatch, None)?;
    let Replay::Differs(witness) = caller.replay(&bytes, 1_000_000)? else {
        return Err("original bodies agree".into());
    };
    assert_ne!(witness.binary_outputs, witness.spec_outputs);
    fs::write(&spec_path, spec)?;
    fs::write(
        receipts.join(format!("proofs/{}.json", key(&child_node.proof))),
        b"{}",
    )?;
    assert!(
        load().is_err(),
        "tampering with a transitive proof was ignored"
    );
    Ok(())
}

#[test]
#[ignore = "requires the reference paired ELF and ROM in POKEEMERALD_DIR"]
fn emerald_remainder_contract_sharpens_the_nature_call_without_relabeling_checksum() -> Result<()> {
    use ir_analysis::{
        Pc,
        project::contracts::{
            CalleeContract, DECLARED_CALLEE_CONTRACTS, DeclaredMemory, DeclaredReturn,
        },
        value::{RemainderTransport, RemainderTrust},
    };
    let checkout = PathBuf::from(std::env::var("POKEEMERALD_DIR")?);
    let rom = fs::read(checkout.join("pokeemerald.gba"))?;
    let elf_bytes = fs::read(checkout.join("pokeemerald.elf"))?;
    let elf = gba_image::parse_elf(&elf_bytes)?;
    let helper = elf
        .symbol_by_name("__umodsi3")
        .ok_or("missing remainder helper")?
        .address();
    let entry = Pc(
        if helper & 1 == 0 {
            arch_common::registers::gba::ARM.0
        } else {
            arch_common::registers::gba::THUMB.0
        },
        helper & !1,
    );
    let sha1: String = arch_common::image_sha1(&rom)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let root =
        Scratch(std::env::temp_dir().join(format!("emerald-remainder-{}", std::process::id())));
    fs::create_dir(&root.0)?;
    fs::create_dir(root.0.join("facts"))?;
    fs::write(
        root.0.join("manifest.json"),
        serde_json::to_vec(&json!({
            "version": 1, "sha1": sha1, "isa": "gba", "abi": "aapcs", "contracts": [DECLARED_CALLEE_CONTRACTS],
        }))?,
    )?;
    fs::write(
        root.0.join("facts/contracts.jsonl"),
        serde_json::to_string(&CalleeContract {
            allocator: None,
            address: entry,
            evidence: "AAPCS unsigned remainder on normal return, with a nonzero entry divisor"
                .into(),
            reads: vec![0, 1],
            writes: vec![
                0,
                1,
                2,
                3,
                12,
                arch_common::registers::gba::N.0,
                arch_common::registers::gba::Z.0,
                arch_common::registers::gba::C.0,
                arch_common::registers::gba::V.0,
            ],
            must_write: vec![0],
            memory_reads: DeclaredMemory::Unknown,
            memory_writes: DeclaredMemory::Unknown,
            returns: vec![DeclaredReturn {
                register: 0,
                max: None,
                remainder_by: Some(1),
            }],
            noreturn: false,
        })?,
    )?;
    let program = Image::<Gba>::open_gba(
        checkout.join("pokeemerald.gba"),
        Some(&checkout.join("pokeemerald.elf")),
    )?;
    let mut request = ir_sdk::index::IndexBuildRequest::new(&program);
    request.project = Some(root.0.clone());
    request.options.max_functions = Some(64);
    for name in ["GetNatureFromPersonality", "CalculateBoxMonChecksum"] {
        request
            .options
            .roots
            .push(program.function_by_name(name)?.address());
    }
    let index = request.build()?.artifact;
    let leaf = index
        .functions
        .iter()
        .find(|row| row.entry == entry)
        .ok_or("no remainder helper row")?;
    let [claim] = leaf.transfers().return_remainders.as_slice() else {
        return Err("missing scoped return claim".into());
    };
    let scoped = claim.scoped.as_ref().ok_or("missing return scope")?;
    assert_eq!((claim.register, claim.divisor, scoped.bits), (0, 1, 32));
    assert_eq!(scoped.basis.trust, RemainderTrust::DeclaredContract);
    assert_eq!(scoped.basis.transport, RemainderTransport::Local);
    let row = |name| index.functions.iter().find(|row| row.name == name);
    let nature = row("GetNatureFromPersonality").ok_or("missing nature caller row")?;
    assert!(
        nature
            .transfers()
            .remainder_uses
            .iter()
            .any(|site| site.callee == entry && site.claim.scoped == *scoped),
        "{nature:?}"
    );
    assert_eq!(
        nature
            .transfers()
            .returns
            .iter()
            .find(|fact| fact.register == 0)
            .map(|fact| fact.unsigned),
        Some((0, 24))
    );
    let checksum = row("CalculateBoxMonChecksum").ok_or("missing checksum row")?;
    assert!(
        checksum.failure().is_none() && checksum.transfers().return_remainders.is_empty(),
        "{checksum:?}"
    );
    Ok(())
}

/// Cut-point annotations for the reference ROM's lifted alignment and reduction
/// loops. The solver checks each annotation against the actual instructions.
fn remainder_cuts(heads: [u32; 3]) -> Vec<Value> {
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
    let phase_one = format!(
        "{align}
      %low: bv32 = and %k, 3:bv32
      %aligned: bv1 = eq %low, 0:bv32
      %limit_ok: bv1 = eq %limit, 0x10000000:bv32
      %configuration: bv1 = and %aligned, %limit_ok
      %phase: bv1 = and %input, %configuration
    "
    );
    let phase_two = format!(
        "{align}
      %limit_ok: bv1 = eq %limit, 0x80000000:bv32
      %phase: bv1 = and %input, %limit_ok
    "
    );
    // At a reduction head, at most one subtraction of %scaled is needed.
    // Widen before doubling to include scaled divisors with bit 31 set.
    let reduce = "
      %wide_r: bv33 = zext[bv33] %r
      %wide_scaled: bv33 = zext[bv33] %scaled
      %twice: bv33 = shl %wide_scaled, 1:bv33
      %phase: bv1 = ult %wide_r, %twice
    ";
    [(heads[0], 2, phase_one.as_str()), (heads[1], 1, phase_two.as_str()), (heads[2], 0, reduce)].into_iter().map(|(header, rank, phase)| {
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
    let checkout = PathBuf::from(std::env::var("POKEEMERALD_DIR")?);
    let (elf_path, rom) = (
        checkout.join("pokeemerald.elf"),
        checkout.join("pokeemerald.gba"),
    );
    let bytes = fs::read(&elf_path)?;
    let elf = gba_image::parse_elf(&bytes)?;
    let helper = elf
        .symbol_by_name("__umodsi3")
        .ok_or("missing remainder helper")?;
    let entry = ir_analysis::Pc(arch_common::registers::gba::THUMB.0, helper.address() & !1);
    // Instruction provenance survives changes to the linker's call/resume
    // blocks; their numeric block indices do not.
    let image = fs::read(&rom)?;
    let cart = gba_image::ExecutableRom::new(&elf, &image)?;
    let program = ir_workbench::claim::receipts::gba_program(&cart, entry.into(), 4096)?;
    let provenance = &program
        .machine_body()
        .ok_or("missing machine provenance")?
        .provenance;
    let mut heads = [0; 3];
    for (header, label) in heads.iter_mut().zip(["Loop1", "Loop2", "Loop3"]) {
        let pc = elf
            .symbols()
            .find(|s| {
                s.name() == Ok(label)
                    && (entry.1..entry.1 + helper.size()).contains(&(s.address() & !1))
            })
            .ok_or_else(|| format!("missing {label} in remainder helper"))?
            .address()
            & !1;
        let mut blocks = (0..program.original().function().blocks.len() as u32).filter(|&n| {
            let site = ir_core::provenance::Site::Inst(ir_core::ast::BlockId(n), 0);
            provenance
                .get(&site)
                .and_then(|b| b.first())
                .is_some_and(|s| s.address.pc == pc)
        });
        *header = blocks
            .next()
            .ok_or_else(|| format!("no block at {pc:#x}"))?;
        assert_eq!(blocks.next(), None, "ambiguous {label}");
    }
    let root = Scratch(
        std::env::temp_dir().join(format!("emerald-guarded-receipt-{}", std::process::id())),
    );
    fs::create_dir(&root.0)?;
    let spec = root.0.join("bound.ir");
    let contract = root.0.join("contract.json");
    let receipts = std::env::var_os("IR_TEST_GUARDED_RECEIPTS")
        .map_or_else(|| root.0.join("receipts"), PathBuf::from);
    fs::write(
        &spec,
        "fn @bound(%n: bv32, %d: bv32) -> bv32 { entry: ret 1:bv32 }",
    )?;
    let registers: Vec<_> = (0..=arch_common::registers::gba::T.0)
        .map(|id| {
            let init = match ir_core::ast::RegId(id) {
                arch_common::registers::gba::SP => json!({"fixed":"0x03007f00:bv32"}),
                arch_common::registers::gba::LR => json!({"fixed":"0x03007e01:bv32"}),
                arch_common::registers::gba::PC => json!({"fixed":format!("{:#x}:bv32", entry.1)}),
                arch_common::registers::gba::T => json!({"fixed":"1:bv1"}),
                _ if id >= arch_common::registers::gba::N.0 => {
                    json!({"range":{"width":1,"lo":0,"hi":1}})
                }
                _ => json!({"range":{"width":32,"lo":if id == 1 {4} else {0},"hi":"0xffffffff"}}),
            };
            json!({"id":id, "init":init})
        })
        .collect();
    fs::write(
        &contract,
        serde_json::to_vec(&json!({
            "registers": registers,
            "regions": [symbolic_ram(0x03007efc, 4, 255)],
            "preserved": [4,5,6,7,8,9,10,11,13], "binary_args": [],
            "spec_args": [{"register":0},{"register":1}],
            "outputs": [{"binary":{"register":0},"spec":{"return":0}}],
            "binary_exit": {"indirect":{"address":"0x03007e00","mode":"thumb"}},
            "binary_bus":"gba", "spec_bus":"flat", "loops": remainder_cuts(heads),
        }))?,
    )?;
    prove(
        Input::Files {
            guest: Guest::Elf {
                elf: &elf_path,
                rom: &rom,
                entry: ElfEntry::Symbol("__umodsi3"),
                mode: None,
            },
            spec: &spec,
            contract: &contract,
        },
        LoadOptions {
            guarded_return: Some(GuardedReturn {
                result: 0,
                divisor: 1,
                min: 4,
            }),
            ..Default::default()
        },
        &receipts,
    )?;
    let manifest: wire::Manifest = wire::decode(&fs::read(receipts.join("manifest.json"))?)?;
    let node = manifest.nodes.first().ok_or("missing induction")?;
    let claim: wire::ClaimRecord = wire::decode(&fs::read(
        receipts.join(format!("claims/{}.json", key(&node.claim))),
    )?)?;
    let predicate = claim
        .interface
        .and_then(|i| i.predicate)
        .ok_or("missing checked predicate")?;
    assert_eq!(
        predicate.args,
        [
            wire::CutValue::Register(ir_core::ast::RegId(0)),
            wire::CutValue::Entry(ir_core::ast::RegId(1))
        ]
    );
    assert!(claim.exits.total);
    let program = Image::<Gba>::open_gba(&rom, Some(&elf_path))?;
    let session = ReceiptSession::load_program(&receipts, &program, MxcsrPolicy::Checked)?;
    let check = |name| {
        program
            .function_by_name(name)?
            .check()
            .with_receipts(session.inner())
            .bounds("return", "r0")
            .require_reachable()
            .run_with_subject(|s, limits| binding_report(s, limits, None))
    };
    let (checked, nature) = check("GetNatureFromPersonality")?;
    let binding = &nature[0];
    assert_eq!(binding["receipt"]["method"], "ExactInductive", "{nature:?}");
    assert_eq!(
        binding["postcondition"]["projection"]["method"],
        "ExactInductive"
    );
    assert_ne!(
        binding["postcondition"]["claim"],
        binding["receipt"]["claim"]
    );
    assert_eq!(
        binding["required_guards"][0]["unsigned"],
        json!([4, 4294967295u64]),
        "{binding}"
    );
    assert_eq!(binding["entry_values"], json!([25]));
    assert_eq!(binding["discharge"], "proved");
    assert_eq!(binding["proof_scope"], "lifted_cfg_only");
    let (_, random) = check("ScrCmd_random")?;
    let residual = &random[0];
    assert_eq!(residual["zero_possible"], json!([true]), "{random:?}");
    assert_eq!(residual["discharge"], "residual_required");
    assert_eq!(residual["complement"], "original_body");
    let row = checked.into_results().remove(0).into_record();
    assert_eq!(row["evidence_kind"], "inconclusive_open_cfg", "{row}");
    assert!(row["outer"].is_null());
    assert_eq!(
        row["lifted_cfg"]["property"]["outer"]["unsigned"],
        json!([0, 24]),
        "{row}"
    );
    assert_eq!(row["status"], "unknown", "{row}");
    assert_eq!(row["lifted_cfg"]["status"], "proved", "{row}");
    assert_eq!(row["site_reachability"], "witnessed", "{row}");
    assert_eq!(
        row["reachability_witness"]["provenance"], "original_body_replay",
        "{row}"
    );
    Ok(())
}
