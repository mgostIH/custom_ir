use super::{Scratch, invoke, path_arg, pe_fixture};
use ir_core::{
    ast::{Bits, Endian, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::{
    equiv::{RamContract, RamLimits, verify_ram_equivalence},
    receipt::{self, ExactMethod, MachineKind, Program, RamPlan, Request},
    spec::{BinaryExit, Byte, Contract, MemoryWord, Output, Region, RegionKind, WordInit},
};
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;
const SYSV: MachineKind = MachineKind::X86SysVElf64;
const WIN: MachineKind = MachineKind::X86Win64Pe32Plus;
fn at(pc: u64) -> Address {
    Address {
        context: arch_common::registers::x86::LONG,
        pc,
    }
}
fn lift(kind: MachineKind, raw: &[u8], base: u64, code: &[u8], entry: Address) -> Result<Program> {
    let starts: Vec<_> = arch_x86::instruction_starts(code, entry.pc)
        .map(at)
        .collect();
    let abi = if kind == WIN {
        &arch_common::abi::WIN64
    } else {
        &arch_common::abi::SYSV
    };
    Ok(Program::mapped(
        kind,
        abi,
        &arch_x86::assume_canonical_memory_and_control_targets(),
        entry.pc,
        (raw, base, code),
        entry,
        &starts,
    )?)
}
fn fixed(v: u64) -> WordInit {
    WordInit::Fixed(Bits::from_u64(Width::B64, v))
}
fn ram(base: u64, bytes: Vec<Byte>) -> Region {
    Region::absolute(base, bytes, RegionKind::Ram).expect("valid region")
}
fn cell(base: u64) -> Output {
    Output::Memory(MemoryWord::absolute(base, Width::B8, Endian::Little).expect("valid word"))
}
fn stack(base: u64, token: u64) -> Region {
    let mut bytes = vec![Byte::ANY; 16];
    bytes.extend(token.to_le_bytes().map(Byte::fixed));
    ram(base, bytes)
}
#[test]
fn invalid_entry_precedes_callee_fault_but_not_faulting_call_setup() -> Result<(),String> {
    let execute = |sp:u32| -> Result<_,String> {
        let mut bytes = vec![0xbc];
        bytes.extend(sp.to_le_bytes());
        bytes.extend([0xe8,1,0,0,0,0xc3,0x48,0xc7,0xc0,0xff,0xff,0xff,0xff,0x48,0x8b,0x00,0xc3]);
        let lift = |pcs:&[u64]| Program::linked(SYSV,&arch_common::abi::SYSV,
            &arch_x86::assume_canonical_memory_and_control_targets(),0x1000,&bytes,at(pcs[0]),&pcs.iter().copied().map(at).collect::<Vec<_>>());
        let plan = RamPlan::originals(lift(&[0x1000,0x1005,0x100a])?,[lift(&[0x100b,0x1012,0x1015])?]).map_err(|e|e.to_string())?;
        verify_ram_equivalence(plan.original(),plan.original(),&RamContract { calls:[Some(&plan);2],private_stack:None },RamLimits::default())
    };
    assert!(execute(0x8001).expect_err("unaligned entry").contains("invalid entry"));
    assert!(execute(7)?.is_none(),"wrapping push faults before callee entry");
    assert!(execute(0x8000)?.is_none(),"valid entry may fault in callee");
    Ok(())
}
struct Fixture {
    path: PathBuf,
    package: PathBuf,
    plan: RamPlan,
}
fn elf(dir: &Path, name: &str, store: u8, load: &str) -> Result<Fixture> {
    let asm = dir.join(format!("{name}.s"));
    let path = dir.join(format!("{name}.elf"));
    let package = dir.join(name);
    // Two independent byte offsets may coincide. Neither may overlap the stack.
    fs::write(
        &asm,
        format!(
            r#"
        .text
        .globl root
        .type root,@function
    root:
        mov $0x8000,%esp
        movzbl %dil,%edi
        movzbl %sil,%esi
        call helper
        {load}
        ret
        .size root,.-root
        .type compared,@function
    compared:
        movzbl %dil,%edi
        movzbl %sil,%esi
        call helper
        {load}
        ret
        .size compared,.-compared
        .type corrupt,@function
    corrupt:
        call leaf
        movq $0,(%rsp)
        ret
        .size corrupt,.-corrupt
        .type shifted,@function
    shifted:
        call leaf
        lea 16(%rsp),%rsp
        ret
        .size shifted,.-shifted
        .type helper,@function
    helper:
        lea -8(%rsp),%rsp
        call leaf
        lea 8(%rsp),%rsp
        movb ${store},(%rdi)
        ret
        .size helper,.-helper
        .type leaf,@function
    leaf:
        mov $42,%eax
        ret
        .size leaf,.-leaf
        .type bad_slot,@function
    bad_slot:
        movq $0,(%rsp)
        ret
        .size bad_slot,.-bad_slot
        .type bad_sp,@function
    bad_sp:
        ret $8
        .size bad_sp,.-bad_sp
    "#
        ),
    )?;
    let out = Command::new("cc")
        .args([
            "-nostdlib",
            "-static",
            "-no-pie",
            "-Wl,--build-id=none,-e,root",
            "-o",
        ])
        .arg(&path)
        .arg(asm)
        .output()?;
    assert!(out.status.success(), "{out:?}");
    let raw = fs::read(&path)?;
    let img = ir_image::elf::Executable::load(&raw, None)?;
    let program = |sym: &str| -> Result<Program> {
        let (&entry, (_, len)) = img
            .functions
            .iter()
            .find(|(_, (n, _))| n == sym)
            .ok_or("ELF symbol")?;
        let body = img
            .mappings()
            .iter()
            .find_map(|m| {
                let delta = entry.pc.checked_sub(m.guest.pc)?;
                if delta + len > m.len {
                    return None;
                }
                let off = (m.file_offset + delta) as usize;
                raw.get(off..off + *len as usize)
            })
            .ok_or("ELF extent")?;
        lift(SYSV, &raw, img.base, body, entry)
    };
    let root = program("root")?;
    let helper = program("helper")?;
    let helper_entry = helper.entry();
    let inner = helper_entry.pc + 10;
    let leaf = Request::verification(
        program("leaf")?,
        parse("fn @leaf() -> bv64 { entry: ret 42:bv64 }")?,
        Contract {
            binary_exit: BinaryExit::Indirect(at(inner)),
            registers: [(arch_common::registers::x86::RSP, fixed(0x7fe8))].into(),
            regions: vec![ram(0x7fe8, inner.to_le_bytes().map(Byte::fixed).into())],
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            ..Default::default()
        },
        ExactMethod::ExactSmtUnsat,
    )?;
    // 5-byte MOV, two 4-byte MOVZX, 5-byte CALL.
    let token = root.entry().pc + 18;
    let helper = Request::verification(
        helper,
        parse(&format!("fn @write() -> bv8 {{ entry: ret {store}:bv8 }}"))?,
        Contract {
            binary_exit: BinaryExit::Indirect(at(token)),
            registers: [(arch_common::registers::x86::RSP, fixed(0x7ff8)), (RegId(7), fixed(1))].into(),
            regions: vec![ram(1, vec![Byte::ANY]), stack(0x7fe8, token)],
            outputs: vec![(cell(1), Output::Return(0))],
            ..Default::default()
        },
        ExactMethod::ExactSmtUnsat,
    )?;
    fs::create_dir(&package)?;
    let requests = [leaf, helper];
    receipt::publish(&package, &requests)?;
    let admitted = receipt::admit(&package, &requests)?;
    let plan = admitted.ram_calls(&root,receipt::RamHost::Direct(None))?;
    assert_eq!(plan.decisions().count(), 2);
    assert!(
        plan.decisions()
            .any(|d| d.applied.is_some() && d.target == helper_entry)
    );
    if name == "original" {
        let interface = dir.join("contract.json");
        let spec = dir.join("empty.ir");
        fs::write(
            &interface,
            r#"{"registers":[],"preserved":[],"binary_args":[],"spec_args":[],"outputs":[],"binary_exit":"return","binary_bus":"flat","spec_bus":"flat"}"#,
        )?;
        fs::write(&spec, "fn @empty() -> () { entry: ret }")?;
        for (sym, reason) in [
            ("bad_slot", "return-address slot"),
            ("bad_sp", "SP = entry SP + 8"),
        ] {
            let out = invoke(&[
                "verify",
                "--elf",
                path_arg(&path),
                "--symbol",
                sym,
                "--spec",
                path_arg(&spec),
                "--contract",
                path_arg(&interface),
                "--export-summary",
                path_arg(&dir.join("invalid")),
            ]);
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(reason),
                "{out:?}"
            );
        }
        fs::write(
            &interface,
            r#"{"registers":[],"preserved":[],"binary_args":[],"spec_args":[],"outputs":[{"binary":{"register":0},"spec":{"return":0}}],"binary_exit":"return","binary_bus":"flat","spec_bus":"flat"}"#,
        )?;
        fs::write(&spec, "fn @leaf() -> bv64 { entry: ret 42:bv64 }")?;
        let verify = invoke(&[
            "verify",
            "--elf",
            path_arg(&path),
            "--symbol",
            "leaf",
            "--spec",
            path_arg(&spec),
            "--contract",
            path_arg(&interface),
            "--export-summary",
            path_arg(&dir.join("scalar")),
            "--require",
            "exact-total",
        ]);
        assert!(verify.status.success(), "{verify:?}");
        let out = invoke(&[
            "check",
            "--elf",
            path_arg(&path),
            "--symbol",
            "root",
            "--callee-summary",
            path_arg(&package),
            "--reach",
            &format!("{token:#x}"),
            "--format",
            "json",
        ]);
        assert!(out.status.success(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("invocation"),
            "{out:?}"
        );
    }
    Ok(Fixture {
        path,
        package,
        plan,
    })
}
#[test]
fn nested_sysv_aliased_pointers_and_mutant_replay() -> Result<()> {
    let dir = Scratch::new()?;
    // Keep nested return addresses identical: direct RAM observes both
    // consumed stack slots, even though neither is live after RET.
    let a = elf(&dir.0, "original", 42, "movzbl (%rsi),%eax; nop")?;
    {
        use ir_workbench::claim::{MachineMemory, MachinePreparation, PreparationError, prepare_machine, receipts::Session};
        let raw = fs::read(&a.path)?;
        let image = ir_image::admit(ir_image::ImageSource::Elf(&raw), Default::default(), Default::default())?;
        let session = Session::load(&a.package, &image, Some(&raw), None)?;
        let (&entry, (_, len)) = image.symbols().functions().iter().find(|(_, (name, _))| name == "compared")
            .ok_or("compared symbol")?;
        fs::write(dir.0.join("manifest.json"), serde_json::json!({
            "version":1,"isa":"x86","abi":"sysv","sha1":image.digest(),
            "code":[{"context":0,"start":entry.pc,"end":entry.pc + len}]
        }).to_string())?;
        let project = ir_analysis::project::Project::load(&dir.0)?;
        let memory = MachineMemory::new(&image, Some(&project))?;
        let mut request = MachinePreparation::new(&memory, entry);
        request.receipts = Some(&session);
        assert!(matches!(prepare_machine(&image, request), Err(PreparationError::Receipt(receipt::Refusal::MappingMismatch))));
        assert!(Session::load(&a.package, &image, Some(&raw), Some(&project)).is_err());
    }
    for symbol in ["root", "corrupt", "shifted"] {
        let out = invoke(&["compare", "--left-elf", path_arg(&a.path), "--left-symbol", symbol,
            "--left-receipts", path_arg(&a.package), "--right-elf", path_arg(&a.path), "--right-symbol", symbol,
            "--right-receipts", path_arg(&a.package), "--private-stack", "rsp:512:16", "--format", "json"]);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let report: serde_json::Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(report["blocker"]["kind"], "open_cfg", "{report}");
    }
    for (name, byte, status) in [("independent", 42, 0), ("mutant", 43, 1)] {
        let b = elf(&dir.0, name, byte, "movzbq (%rsi),%rax")?;
        let c = RamContract {
            calls: [Some(&a.plan), Some(&b.plan)],
            ..Default::default()
        };
        let divergence = verify_ram_equivalence(
            a.plan.original(),
            b.plan.original(),
            &c,
            RamLimits::default(),
        )?;
        if byte == 42 {
            assert!(divergence.is_none(), "{divergence:?}");
        } else {
            let d = divergence.ok_or("store mutation hidden")?;
            let address = d.registers[&RegId(7)].low_u64() & 255;
            assert_eq!(
                (d.left.memory[&address], d.right.memory[&address]),
                (42, 43)
            );
        }
        let out = invoke(&[
            "compare",
            "--left-elf",
            path_arg(&a.path),
            "--left-symbol",
            "compared",
            "--left-receipts",
            path_arg(&a.package),
            "--right-elf",
            path_arg(&b.path),
            "--right-symbol",
            "compared",
            "--private-stack",
            "rsp:512:16",
            "--right-receipts",
            path_arg(&b.package),
            "--observe",
            "return",
            "--format",
            "json",
        ]);
        assert_eq!(out.status.code(), Some(status), "{out:?}");
        let json = String::from_utf8(out.stdout)?;
        assert!(json.contains("identical_executable"), "{json}");
        if status == 1 {
            assert!(json.contains("original_body_replay"), "{json}");
        }
    }
    Ok(())
}

#[test]
fn win64_home_space_rejects_sysv_for_identical_pe_bytes() -> Result<()> {
    use pe_fixture::{
        CODE, ENTRY_RVA, IMAGE_BASE, PeBuilder, RuntimeFunction, Unwind, file_offset,
    };
    let dir = Scratch::new()?;
    let path = dir.0.join("home.exe");
    let mut b = PeBuilder::new(false);
    b.entry = ENTRY_RVA;
    // Reserve Win64 home space and call into a distinct executable section.
    let text = vec![0x48,0x8d,0x64,0x24,0xe0, 0xe8,0xf6,0x4f,0,0,
        0x0f,0xb6,0x04,0x24, 0x48,0x8d,0x64,0x24,0x20,0xc3];
    b.section(".text", ENTRY_RVA, 0x1000, CODE, text);
    b.section(".helper", 0x6000, 0x1000, CODE, vec![0xc6,0x44,0x24,8,7,0xc3]);
    for code in [0x1000..0x1014, 0x6000..0x6006] {
        b.runtime_functions.push(RuntimeFunction {
            code,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        });
    }
    let raw = b.build();
    fs::write(&path, &raw)?;
    // The exported claim must be about the same Win64 return and the byte
    // at entry RSP+8, not post-RET RSP+8 or a synthetic return-register model.
    let spec_path = dir.0.join("home.ir");
    let contract_path = dir.0.join("home.json");
    fs::write(&spec_path, "fn @home() -> bv8 { entry: ret 7:bv8 }")?;
    fs::write(&contract_path, r#"{"binary_args":[],"spec_args":[],"outputs":[{"binary":{"memory":{"address":{"entry_sp":8},"width":8,"endian":"le"}},"spec":{"return":0}}],"binary_exit":"machine_return","binary_bus":"flat","spec_bus":"flat"}"#)?;
    let out = invoke(&["verify", "--pe", path_arg(&path), "--entry", &format!("{:#x}", IMAGE_BASE + 0x6000),
        "--contract", path_arg(&contract_path), "--spec", path_arg(&spec_path), "--require", "exact-total",
        "--export-summary", path_arg(&dir.0.join("home-proof"))]);
    assert!(out.status.success(), "{out:?}");
    let start = file_offset(&raw, 0x6000);
    let token = IMAGE_BASE + 0x100a;
    let mut packages = Vec::new();
    for (kind, name) in [(WIN, "win"), (SYSV, "sysv")] {
        let program = lift(kind, &raw, IMAGE_BASE, &raw[start..start + 6], at(IMAGE_BASE + 0x6000))?;
        let c = Contract {
            registers: [(arch_common::registers::x86::RSP, fixed(0x7ff8))].into(),
            regions: vec![
                ram(0x7ff8, token.to_le_bytes().map(Byte::fixed).into()),
                ram(0x8000, vec![Byte::ANY; 32]),
            ],
            outputs: vec![(cell(0x8000), Output::Return(0))],
            binary_exit: BinaryExit::Indirect(at(token)),
            ..Default::default()
        };
        let request = Request::verification(
            program,
            parse("fn @home() -> bv8 { entry: ret 7:bv8 }")?,
            c,
            ExactMethod::ExactSmtUnsat,
        )?;
        let package = dir.0.join(name);
        fs::create_dir(&package)?;
        receipt::publish(&package, &[request])?;
        packages.push(package);
    }
    for (right, status) in packages.iter().zip([0, 2]) {
        let entry = format!("{:#x}", IMAGE_BASE + 0x1000);
        let out = invoke(&[
            "compare",
            "--left-pe",
            path_arg(&path),
            "--left-entry",
            &entry,
            "--left-receipts",
            path_arg(&packages[0]),
            "--right-pe",
            path_arg(&path),
            "--right-entry",
            &entry,
            "--right-receipts",
            path_arg(right),
            "--private-stack",
            "rsp:64:16",
            "--format",
            "json",
        ]);
        assert_eq!(out.status.code(), Some(status), "{out:?}");
        if status == 0 {
            assert!(String::from_utf8_lossy(&out.stdout).contains("identical_executable"));
        } else {
            // Machine kind is included in the live image digest, before ABI checking.
            let report: serde_json::Value = serde_json::from_slice(&out.stdout)?;
            assert_eq!(report["blocker"]["kind"], "receipt");
            assert_eq!(report["blocker"]["side"], "right");
            assert_eq!(report["blocker"]["refusal"]["kind"], "ImageMismatch");
        }
    }
    Ok(())
}
