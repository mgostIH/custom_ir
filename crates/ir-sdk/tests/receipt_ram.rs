#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "this suite uses only one Win64 layout")]
mod pe_fixture;
#[path = "receipt_support/stack.rs"]
mod stack;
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
use ir_sdk::{
    Elf64, MxcsrPolicy, Pe64, Program as Image, StackLayout, X86Reg,
    compare::{CompareBlocker, CompareVerdict},
    verify::{Guest, Input, LoadOptions, ReceiptSession, StackEntry, Subject},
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
        &ir_image::elf::proof_lifter(false),
        entry.pc,
        (raw, base, code),
        entry,
        &starts,
    )?)
}
struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..)
            .map(|n| parent.join(format!("sdk-ram-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            })
            .expect("temporary directory");
        Self(dir)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn check_frame(
    kind: &str,
    image: &Path,
    package: &Path,
    entry: Address,
    displacement: i64,
) -> Result<()> {
    let run = |offset| {
        let req=serde_json::from_value(serde_json::json!({(kind): image,"receipts_dir":package,"entries":[entry.pc],"bounds":[{"entry":entry.pc,"base_reg":arch_common::registers::x86::RSP.0,"displacement":offset,"len":1}]})).expect("frame");
        ir_workbench::evidence::proof::run_frame(req)
    };
    let frame = run(displacement)?;
    assert_eq!(frame.record()["destination"], "Transient");
    if kind == "pe" {
        assert!(
            run(displacement + 1)
                .err()
                .expect("overlap")
                .contains("overlaps")
        );
    }
    Ok(())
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
fn noncanonical_ret_traps_before_advancing_rsp_and_keeps_the_slot_write() -> Result<()> {
    use ir_sat::equiv::{ObservationKind, RamExit};
    let body = |token: u64| -> Result<Program> {
        let mut bytes = vec![0xbc, 0, 0x80, 0, 0, 0x48, 0xb8];
        bytes.extend(token.to_le_bytes());
        bytes.extend([0x48, 0x89, 0x04, 0x24, 0xc3]);
        lift(SYSV, &bytes, 0x1000, &bytes, at(0x1000))
    };
    let bad = body(1 << 47)?;
    let good = body(0x4000)?;
    let w = verify_ram_equivalence(
        bad.original().function(),
        good.original().function(),
        &RamContract::default(),
        RamLimits::default(),
    )?
    .ok_or("lost RET exception")?;
    assert_eq!(w.left.exit, RamExit::Trap(arch_x86::GP));
    assert_eq!(w.left.events, [(ObservationKind::Trap(arch_x86::GP), None)]);
    assert_eq!(
        w.left.registers[&arch_common::registers::x86::RSP].low_u64(),
        0x8000
    );
    assert_eq!(w.left.memory[&0x8005], 0x80);
    assert_eq!(w.right.exit, RamExit::IndirectJump(at(0x4000)));
    Ok(())
}

#[test]
fn invalid_entry_precedes_callee_fault_but_not_faulting_call_setup() -> Result<(), String> {
    let execute = |sp: u32| -> Result<_, String> {
        let mut bytes = vec![0xbc];
        bytes.extend(sp.to_le_bytes());
        bytes.extend([
            0xe8, 1, 0, 0, 0, 0xc3, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x00,
            0xc3,
        ]);
        let lift = |pcs: &[u64]| {
            Program::linked(
                SYSV,
                &arch_common::abi::SYSV,
                &arch_x86::assume_canonical_memory_and_control_targets(),
                0x1000,
                &bytes,
                at(pcs[0]),
                &pcs.iter().copied().map(at).collect::<Vec<_>>(),
            )
        };
        let plan = RamPlan::originals(
            lift(&[0x1000, 0x1005, 0x100a])?,
            [lift(&[0x100b, 0x1012, 0x1015])?],
        )
        .map_err(|e| e.to_string())?;
        verify_ram_equivalence(
            plan.original(),
            plan.original(),
            &RamContract {
                calls: [Some(&plan); 2],
                private_stack: None,
            },
            RamLimits::default(),
        )
    };
    assert!(
        execute(0x8001)
            .expect_err("unaligned entry")
            .contains("invalid entry")
    );
    assert!(
        execute(7)?.is_none(),
        "wrapping push faults before callee entry"
    );
    assert!(
        execute(0x8000)?.is_none(),
        "valid entry may fault in callee"
    );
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
        .type wrapper,@function
    wrapper:
        lea -8(%rsp),%rsp
        call leaf
        lea 8(%rsp),%rsp
        ret
        .size wrapper,.-wrapper
        .type sse_leaf,@function
    sse_leaf:
        mov $42,%eax
        pxor %xmm0,%xmm0
        cvtsi2ss %eax,%xmm0
        ret
        .size sse_leaf,.-sse_leaf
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
    let leaf = program("leaf")?;
    let leaf_entry = leaf.entry();
    let leaf = Request::verification(
        leaf,
        parse("fn @leaf() -> bv64 { entry: ret 42:bv64 }")?,
        Contract {
            binary_exit: BinaryExit::Indirect(at(inner)),
            registers: [
                (arch_common::registers::x86::RSP, fixed(0x7fe8)),
                (arch_common::registers::x86::RIP, WordInit::Full(Width::B64)),
                (RegId(0), WordInit::Full(Width::B64)),
            ]
            .into(),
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
            registers: [
                (arch_common::registers::x86::RSP, fixed(0x7ff8)),
                (RegId(7), fixed(1)),
            ]
            .into(),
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
    let plan = admitted.ram_calls(&root, receipt::RamHost::Direct(None))?;
    assert_eq!(plan.decisions().count(), 2);
    assert!(
        plan.decisions()
            .any(|d| d.applied.is_some() && d.target == helper_entry)
    );
    if name == "original" {
        check_frame("elf", &path, &package, leaf_entry, 0)?;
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
            let subject = Subject::load(
                Input::Files {
                    guest: Guest::StackElf {
                        elf: &path,
                        entry: StackEntry::Symbol(sym),
                    },
                    spec: &spec,
                    contract: &interface,
                },
                LoadOptions::default(),
            )?;
            let err = subject
                .exact(Default::default())
                .err()
                .ok_or("invalid return was accepted")?;
            assert!(err.contains(reason), "{err}");
        }
        fs::write(
            &interface,
            r#"{"registers":[],"preserved":[],"binary_args":[],"spec_args":[],"outputs":[{"binary":{"register":0},"spec":{"return":0}}],"binary_exit":"return","binary_bus":"flat","spec_bus":"flat"}"#,
        )?;
        fs::write(&spec, "fn @leaf() -> bv64 { entry: ret 42:bv64 }")?;
        let program = Image::<Elf64>::from_elf_bytes(raw.clone())?;
        let caller = program.function_by_name("wrapper")?;
        let leaf = program.function_by_name("leaf")?;
        let spec = ir_sdk::standalone::load(&spec)?.0;
        let contract =
            ir_sdk::verify::contract::read(&interface, None, 1024, Some(&arch_common::abi::SYSV))?;
        let scalar = dir.join("scalar");
        let exact = leaf
            .verification(spec.clone(), contract.clone())
            .method(ExactMethod::ExactSatDrat)
            .publish(&scalar)?;
        assert!(exact.scope().is_closed_total());
        let conditional = dir.join("mxcsr");
        let nested = dir.join("mxcsr-nested");
        let sse = dir.join("mxcsr-sse");
        for (symbol, export) in [
            ("leaf", &conditional),
            ("sse_leaf", &sse),
            ("wrapper", &nested),
        ] {
            let f = program.function_by_name(symbol)?;
            let contract = if symbol == "wrapper" {
                stack::caller(contract.clone())
            } else {
                contract.clone()
            };
            let verify = || {
                let check = f
                    .verification(spec.clone(), contract.clone())
                    .method(ExactMethod::ExactSatDrat)
                    .mxcsr(MxcsrPolicy::DefaultControlsAtOpSites);
                if symbol == "wrapper" {
                    check.dependencies(&conditional)
                } else {
                    check
                }
            };
            let proof = verify().publish(export)?;
            let reopened = verify().admit(export)?;
            assert_eq!(proof.scope(), reopened.scope());
            assert!(
                proof.scope().is_total()
                    && proof.scope().is_conditional()
                    && !proof.scope().is_closed_total()
            );
            assert_eq!(
                proof.plan().receipts().count(),
                if symbol == "wrapper" { 2 } else { 1 }
            );
        }
        use ir_workbench::claim::receipts::Session;
        let open =
            |dir: &Path, policy| Session::load(dir, program.image(), Some(&raw), None, policy);
        let closed = open(&scalar, MxcsrPolicy::Checked)?;
        let assumed = open(&conditional, MxcsrPolicy::DefaultControlsAtOpSites)?;
        assert_ne!(closed.plan().roots(), assumed.plan().roots());
        open(&nested, MxcsrPolicy::DefaultControlsAtOpSites)?;
        open(&sse, MxcsrPolicy::DefaultControlsAtOpSites)?;
        let verdict = caller
            .compare(caller)
            .private_stack(X86Reg::RSP, StackLayout::new(32, 16, 8))
            .assume_default_mxcsr()
            .with_receipts(Some(&assumed), Some(&assumed))
            .run()?
            .into_verdict();
        assert!(
            matches!(verdict, CompareVerdict::Conditional(_)),
            "{verdict:?}"
        );
        for (package, policy) in [
            (&scalar, MxcsrPolicy::DefaultControlsAtOpSites),
            (&conditional, MxcsrPolicy::Checked),
            (&nested, MxcsrPolicy::Checked),
        ] {
            assert!(
                matches!(open(package, policy), Err(receipt::Refusal::Invalid(reason)) if reason.contains("MXCSR"))
            );
        }
        let checked = ReceiptSession::load_program(&package, &program, MxcsrPolicy::Checked)?;
        let result = program
            .function_by_name("root")?
            .check()
            .with_receipts(checked.as_session())
            .reach(format!("{token:#x}"))
            .run_one()?;
        assert_eq!(result.outcome(), ir_sdk::check::Outcome::Holds);
    }
    Ok(Fixture {
        path,
        package,
        plan,
    })
}
#[test]
fn nested_sysv_aliased_pointers_and_mutant_replay() -> Result<()> {
    let dir = Scratch::new();
    // Keep nested return addresses identical: direct RAM observes both
    // consumed stack slots, even though neither is live after RET.
    let a = elf(&dir.0, "original", 42, "movzbl (%rsi),%eax; nop")?;
    {
        use ir_workbench::claim::{
            MachineMemory, MachinePreparation, PreparationError, prepare_machine, receipts::Session,
        };
        let raw = fs::read(&a.path)?;
        let image = ir_image::admit(
            ir_image::ImageSource::Elf(&raw),
            Default::default(),
            Default::default(),
        )?;
        let session = Session::load(&a.package, &image, Some(&raw), None, MxcsrPolicy::Checked)?;
        let (&entry, (_, len)) = image
            .symbols()
            .functions()
            .iter()
            .find(|(_, (name, _))| name == "compared")
            .ok_or("compared symbol")?;
        fs::write(
            dir.0.join("manifest.json"),
            serde_json::json!({
                "version":1,"isa":"x86","abi":"sysv","sha1":image.digest(),
                "code":[{"context":0,"start":entry.pc,"end":entry.pc + len}]
            })
            .to_string(),
        )?;
        let project = ir_analysis::project::Project::load(&dir.0)?;
        let memory = MachineMemory::new(&image, Some(&project))?;
        let mut request = MachinePreparation::new(&memory, entry);
        request.receipts = Some(&session);
        assert!(matches!(
            prepare_machine(&image, request),
            Err(PreparationError::Receipt(receipt::Refusal::MappingMismatch))
        ));
        assert!(Session::load(&a.package, &image, Some(&raw), Some(&project), MxcsrPolicy::Checked).is_err());
    }
    for symbol in ["root", "corrupt", "shifted"] {
        let left = Image::<Elf64>::open_elf(&a.path)?;
        let receipts = ReceiptSession::load_program(&a.package, &left, MxcsrPolicy::Checked)?;
        let f = left.function_by_name(symbol)?;
        let verdict = f
            .compare(f)
            .private_stack(X86Reg::RSP, StackLayout::new(512, 16, 0))
            .with_receipts(Some(receipts.as_session()), Some(receipts.as_session()))
            .run()?
            .into_verdict();
        assert!(
            matches!(
                verdict,
                CompareVerdict::Inconclusive(CompareBlocker::OpenControl(_))
            ),
            "{verdict:?}"
        );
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
        let left = Image::<Elf64>::open_elf(&a.path)?;
        let right = Image::<Elf64>::open_elf(&b.path)?;
        let l = ReceiptSession::load_program(&a.package, &left, MxcsrPolicy::Checked)?;
        let r = ReceiptSession::load_program(&b.package, &right, MxcsrPolicy::Checked)?;
        let verdict = left
            .function_by_name("compared")?
            .compare(right.function_by_name("compared")?)
            .private_stack(X86Reg::RSP, StackLayout::new(512, 16, 0))
            .with_receipts(Some(l.as_session()), Some(r.as_session()))
            .run()?
            .into_verdict();
        assert_eq!(verdict.exit_code(), status, "{verdict:?}");
        if let CompareVerdict::Divergent(diff) = verdict {
            assert!(diff.replay().is_some());
        }
    }
    Ok(())
}

#[test]
fn win64_home_space_rejects_sysv_for_identical_pe_bytes() -> Result<()> {
    use pe_fixture::{
        CODE, ENTRY_RVA, IMAGE_BASE, PeBuilder, RuntimeFunction, Unwind, file_offset,
    };
    let dir = Scratch::new();
    let path = dir.0.join("home.exe");
    let mut b = PeBuilder::new(false);
    b.entry = ENTRY_RVA;
    // Reserve Win64 home space and call into a distinct executable section.
    let text = vec![
        0x48, 0x8d, 0x64, 0x24, 0xe0, 0xe8, 0xf6, 0x4f, 0, 0, 0x0f, 0xb6, 0x04, 0x24, 0x48, 0x8d,
        0x64, 0x24, 0x20, 0xc3,
    ];
    b.section(".text", ENTRY_RVA, 0x1000, CODE, text);
    b.section(
        ".helper",
        0x6000,
        0x1000,
        CODE,
        vec![0xc6, 0x44, 0x24, 8, 7, 0xc3],
    );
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
    fs::write(
        &contract_path,
        r#"{"binary_args":[],"spec_args":[],"outputs":[{"binary":{"memory":{"address":{"entry_sp":8},"width":8,"endian":"le"}},"spec":{"return":0}}],"binary_exit":"machine_return","binary_bus":"flat","spec_bus":"flat"}"#,
    )?;
    let program = Image::<Pe64>::from_pe_bytes(raw.clone())?;
    let subject = Subject::load(
        Input::Files {
            guest: Guest::Pe {
                pe: &path,
                entry: StackEntry::Pc(IMAGE_BASE + 0x6000),
            },
            contract: &contract_path,
            spec: &spec_path,
        },
        LoadOptions::default(),
    )?;
    let home = program.function(IMAGE_BASE + 0x6000)?;
    let contract =
        ir_sdk::verify::contract::read(&contract_path, None, 1024, Some(&arch_common::abi::WIN64))?;
    let verify = || home.verification(subject.specification().clone(), contract.clone());
    let dir_closed = dir.0.join("home-proof");
    let closed = verify().publish(&dir_closed)?;
    assert!(closed.scope().is_closed_total());
    assert_eq!(
        verify().admit(&dir_closed)?.admission().root(),
        closed.admission().root()
    );
    let conditional = dir.0.join("home-mxcsr");
    let proof = verify()
        .mxcsr(MxcsrPolicy::DefaultControlsAtOpSites)
        .publish(&conditional)?;
    assert!(proof.scope().is_conditional());
    let admitted = ir_image::admit(
        ir_image::ImageSource::Pe(&raw),
        Default::default(),
        Default::default(),
    )?;
    use ir_workbench::claim::receipts::Session;
    Session::load(&conditional, &admitted, Some(&raw), None, MxcsrPolicy::DefaultControlsAtOpSites)?;
    assert!(
        matches!(Session::load(&conditional, &admitted, Some(&raw), None, MxcsrPolicy::Checked),
        Err(receipt::Refusal::Invalid(reason)) if reason.contains("MXCSR"))
    );
    let start = file_offset(&raw, 0x6000);
    let token = IMAGE_BASE + 0x100a;
    let mut packages = Vec::new();
    for (kind, name) in [(WIN, "win"), (SYSV, "sysv")] {
        let program = lift(
            kind,
            &raw,
            IMAGE_BASE,
            &raw[start..start + 6],
            at(IMAGE_BASE + 0x6000),
        )?;
        // Frame admission checks the entire Win64 reservation as one mapped span.
        let mut reservation = Vec::from(token.to_le_bytes().map(Byte::fixed));
        reservation.resize(40, Byte::ANY);
        let c = Contract {
            registers: [
                (arch_common::registers::x86::RSP, fixed(0x7ff8)),
                (arch_common::registers::x86::RIP, WordInit::Full(Width::B64)),
            ]
            .into(),
            regions: vec![ram(0x7ff8, reservation)],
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
    check_frame("pe", &path, &packages[0], at(IMAGE_BASE + 0x6000), 8)?;
    let session = ReceiptSession::load_program(&packages[0], &program, MxcsrPolicy::Checked)?;
    let f = program.function(IMAGE_BASE + 0x1000)?;
    let verdict = f
        .compare(f)
        .with_receipts(Some(session.as_session()), Some(session.as_session()))
        .private_stack(X86Reg::RSP, StackLayout::new(64, 16, 0))
        .run()?
        .into_verdict();
    assert_eq!(verdict.exit_code(), 0, "{verdict:?}");
    assert!(matches!(
        Session::load(&packages[1], &admitted, Some(&raw), None, MxcsrPolicy::Checked),
        Err(receipt::Refusal::ImageMismatch)
    ));
    Ok(())
}

#[test]
fn inspect_rejects_mismatched_receipt_image_and_mxcsr() -> Result<()> {
    use ir_sdk::inspect::{InspectionFormat, InspectionOptions, InspectionResources, inspect_image};
    let dir = Scratch::new();
    let a = elf(&dir.0, "a", 42, "movzbl (%rsi),%eax; nop")?;
    let b = elf(&dir.0, "b", 43, "movzbl (%rsi),%eax; nop")?;
    let prog_a = Image::<Elf64>::open_elf(&a.path)?;
    let prog_b = Image::<Elf64>::open_elf(&b.path)?;
    let receipts_a = ReceiptSession::load_program(&a.package, &prog_a, MxcsrPolicy::Checked)?;
    let entry_a = prog_a.function_by_name("root")?.address();
    let entry_b = prog_b.function_by_name("root")?.address();
    let options = |mxcsr| InspectionOptions {
        format: InspectionFormat::Pseudo,
        assume_default_mxcsr: mxcsr,
        resources: InspectionResources {
            receipts: Some(receipts_a.as_session()),
            ..Default::default()
        },
        ..Default::default()
    };
    inspect_image(prog_a.image(), entry_a, &options(false))?;
    let wrong_image = inspect_image(prog_b.image(), entry_b, &options(false))
        .expect_err("receipts from image a must be rejected on image b");
    assert!(
        wrong_image.contains("does not match"),
        "unexpected error: {wrong_image}"
    );
    let prog_a2 = Image::<Elf64>::open_elf(&a.path)?;
    let wrong_instance = inspect_image(prog_a2.image(), entry_a, &options(false))
        .expect_err("distinct AdmittedImage instance must be rejected");
    assert!(
        wrong_instance.contains("does not match"),
        "unexpected error: {wrong_instance}"
    );
    let project_dir = dir.0.join("strict_flat");
    fs::create_dir(&project_dir)?;
    fs::write(
        project_dir.join("manifest.json"),
        serde_json::json!({
            "version": 1,
            "isa": "x86",
            "abi": "sysv",
            "sha1": prog_a.image().digest(),
            "contracts": ["strict-flat-memory"]
        })
        .to_string(),
    )?;
    let strict_project = ir_analysis::project::Project::load(&project_dir)?;
    let strict_err = inspect_image(
        prog_a.image(),
        entry_a,
        &InspectionOptions {
            format: InspectionFormat::Pseudo,
            resources: InspectionResources {
                project: Some(&strict_project),
                receipts: Some(receipts_a.as_session()),
                ..Default::default()
            },
            ..Default::default()
        },
    )
    .expect_err("StrictFlatMemory project must be rejected with receipts");
    assert!(
        strict_err.contains("ABI-private frame contract"),
        "unexpected error: {strict_err}"
    );
    let wrong_mxcsr = inspect_image(prog_a.image(), entry_a, &options(true))
        .expect_err("checked receipts must be rejected under assume_default_mxcsr");
    assert!(
        wrong_mxcsr.contains("MXCSR"),
        "unexpected error: {wrong_mxcsr}"
    );
    Ok(())
}
