//! No checkout, compiler or test-only dependency is needed at installation time.
use ir_sdk::{
    ByteLen, Elf64, GuestSpan, LeanExportOptions, LeanKernelStatus, LeanModuleFormat, LeanView,
    LiftDiscipline, Program, X86Reg,
    compare::CompareVerdict,
    lean::{check_lean_source_with_kernel, export_lean},
    live::{
        self, Coord, DifferentialReport, GdbClosePolicy, GdbTargetSpec, GdbVerificationPolicy,
        StopReason,
    },
};
use std::{
    error::Error,
    ffi::OsString,
    fs,
    io::Write,
    path::Path,
    process::{self, ExitCode, Stdio},
};

pub(crate) const HELP:&str="Usage: custom-ir self-test SCENARIO
  compare-ram [--mutate]       Scalar vs AVX2, or a replayed one-byte difference (exit 1)
  export-lean [--out FILE] [--check]   Export semantics; optionally run lean from PATH
  linux-adapter ELF            Run smoke_fn under Linux and compare against the IR
  gdb-adapter ELF IP:PORT      Loopback-only smoke_fn return check; detaches, allows unverified target
  mgba-adapter-stub            Require the installed no-libmgba diagnostic
  all [ELF [IP:PORT]]          Check proofs, optional Lean, and selected adapters
Exit 0: expected result; 1: replayed difference; 2: usage or operational failure.";
type Result<T> = std::result::Result<T, Box<dyn Error>>;
const TEXT_BASE: u64 = 0x401000;

pub(crate) fn run(args: &[OsString]) -> ExitCode {
    match scenario(args) {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            eprintln!("custom-ir self-test: {error}");
            ExitCode::from(2)
        }
    }
}
fn scenario(args: &[OsString]) -> Result<u8> {
    let Some((cmd, args)) = args.split_first() else {
        return Err(HELP.into());
    };
    match (cmd.to_str(), args) {
        (Some("compare-ram"), []) => return compare(RamCase::Equivalent),
        (Some("compare-ram"), [flag]) if flag == "--mutate" => return compare(RamCase::Mutate),
        (Some("export-lean"), _) => {
            let mut output = None;
            let mut check = false;
            let mut iter = args.iter();
            while let Some(opt) = iter.next() {
                match opt.to_str() {
                    Some("--check") if !check => check = true,
                    Some("--out") if output.is_none() => {
                        output = Some(Path::new(
                            iter.next()
                                .filter(|v| *v != "--check" && *v != "--out")
                                .ok_or("--out requires a path")?,
                        ))
                    }
                    _ => return Err(HELP.into()),
                }
            }
            lean(output, check)?;
        }
        (Some("linux-adapter"), [elf]) => linux(Path::new(elf))?,
        (Some("gdb-adapter"), [elf, endpoint]) => gdb(
            Path::new(elf),
            endpoint.to_str().ok_or("expected loopback IP:PORT")?,
        )?,
        (Some("mgba-adapter-stub"), []) => mgba()?,
        (Some("all"), args) if args.len() <= 2 => {
            compare(RamCase::Equivalent)?;
            compare(RamCase::Mutate)?;
            lean(None, true)?;
            if let Some(elf) = args.first() {
                linux(Path::new(elf))?;
            } else {
                println!("linux-adapter skipped: no smoke ELF");
            }
            if let [elf, endpoint] = args {
                gdb(
                    Path::new(elf),
                    endpoint.to_str().ok_or("expected loopback IP:PORT")?,
                )?;
            } else {
                println!("gdb-adapter skipped: no loopback server");
            }
            if std::env::var_os(live::MGBA_ADAPTER_ENV).is_some()
                || std::env::current_exe()?
                    .with_file_name(live::MGBA_ADAPTER)
                    .exists()
            {
                mgba()?;
            } else {
                println!("mgba-adapter-stub skipped: not installed");
            }
        }
        _ => return Err(HELP.into()),
    }
    Ok(0)
}

// A single RX PT_LOAD contains the two tiny routines; never run natively.
fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

fn build_elf(code: &[u8], split: Option<u64>) -> Vec<u8> {
    // The pinned verifier obtains each exact extent from its STT_FUNC, not
    // the segment boundary or an inferred disassembly length.
    let text_file = 0x1000usize;
    let text_size = code.len();
    let sections = (text_file + text_size).next_multiple_of(8);
    let symbols = sections + 5 * 64;
    let symbol_bytes = if split.is_some() { 72 } else { 48 };
    let strings = symbols + symbol_bytes;
    let names = b"\0scalar\0vector\0";
    let section_names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    let mut image = vec![0u8; strings + names.len() + section_names.len()];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, sections as u64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 5, 0, 4, 0]);
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);
    image[text_file..text_file + code.len()].copy_from_slice(code);
    for (i, (name, kind, offset, size, align)) in [
        (1, 1, text_file, text_size, 16),
        (7, 2, symbols, symbol_bytes, 8),
        (15, 3, strings, names.len(), 1),
        (23, 3, strings + names.len(), section_names.len(), 1),
    ]
    .into_iter()
    .enumerate()
    {
        let row = sections + (i + 1) * 64;
        u32_at(&mut image, row, name);
        u32_at(&mut image, row + 4, kind);
        u64_at(&mut image, row + 24, offset as u64);
        u64_at(&mut image, row + 32, size as u64);
        u64_at(&mut image, row + 48, align);
    }
    u64_at(&mut image, sections + 64 + 8, 6);
    u64_at(&mut image, sections + 64 + 16, TEXT_BASE);
    u32_at(&mut image, sections + 128 + 40, 3);
    u32_at(&mut image, sections + 128 + 44, 1);
    u64_at(&mut image, sections + 128 + 56, 24);
    let end_pc = TEXT_BASE + text_size as u64;
    let scalar = (symbols + 24, 1, TEXT_BASE, split.unwrap_or(end_pc));
    for (row, name, start, end) in
        std::iter::once(scalar).chain(split.map(|pc| (symbols + 48, 8, pc, end_pc)))
    {
        u32_at(&mut image, row, name);
        image[row + 4..row + 8].copy_from_slice(&[0x12, 0, 1, 0]);
        u64_at(&mut image, row + 8, start);
        u64_at(&mut image, row + 16, end - start);
    }
    image[strings..strings + names.len()].copy_from_slice(names);
    image[strings + names.len()..].copy_from_slice(section_names);
    image
}

#[derive(Clone, Copy)]
enum RamCase {
    Equivalent,
    Mutate,
}
fn compare(case: RamCase) -> Result<u8> {
    // xor eax,eax; eight dword stores; ret.
    let mut code = vec![0x31, 0xc0, 0x89, 0x07];
    for offset in (4..32).step_by(4) {
        code.extend_from_slice(&[0x89, 0x47, offset]);
    }
    code.push(0xc3);
    let right_pc = TEXT_BASE + code.len() as u64;
    // vpxor ymm1,ymm1,ymm1; vmovdqu [rdi],ymm1; vzeroupper;
    // mov byte ptr [rdi+31],0 (mutant: 1); ret. The fixtures differ by one immediate byte.
    code.extend_from_slice(&[
        0xc5,
        0xf5,
        0xef,
        0xc9,
        0xc5,
        0xfe,
        0x7f,
        0x0f,
        0xc5,
        0xf8,
        0x77,
        0xc6,
        0x47,
        0x1f,
        u8::from(matches!(case, RamCase::Mutate)),
        0xc3,
    ]);
    let program = Program::<Elf64>::from_elf_bytes(build_elf(&code, Some(right_pc)))?;
    let prepared = program
        .function(TEXT_BASE)?
        .compare_pinned(program.function(right_pc)?)
        .init_reg(X86Reg::RDI, 0x500000)
        .init_reg(X86Reg::MXCSR, 0x1f80)
        .ram(GuestSpan::new(0x500000, ByteLen::new(32)))
        .observe_mapped_ram()
        .assume_default_mxcsr()
        .prepare()?;
    let expected = prepared.expected_contract().clone();
    let out = prepared.run()?;
    match (case, out.verdict()) {
        (RamCase::Equivalent, v @ CompareVerdict::Conditional(_))
            if !expected.premises().is_empty() =>
        {
            v.require_under(&expected)?;
            println!(
                "compare-ram Equivalent Conditional premises={} mapped_bytes=32",
                expected.premises().len()
            );
            Ok(0)
        }
        (RamCase::Mutate, CompareVerdict::Divergent(diff)) => {
            // Pinned spec comparisons replay the mapped bytes as little-endian
            // eight-byte observations, not the general RAM host's register dump.
            let left = diff.binary_output_values().ok_or("missing left replay")?;
            let right = diff.spec_output_values().ok_or("missing right replay")?;
            let address = 0x50001f;
            if diff.scope() != "original_body_replay"
                || left.len() != 4
                || right.len() != 4
                || left.iter().any(|word| word.low_u64() != 0)
                || left[..3] != right[..3]
                || right[3].low_u64() != 1 << 56
            {
                return Err("replay did not reproduce the mutated byte".into());
            }
            println!(
                "compare-ram Divergent ReplayedCounterexample address={address:#x} left=0 right=1 first={}",
                diff.first()
            );
            Ok(1)
        }
        (_, actual) => Err(format!("unexpected RAM comparison: {actual:?}").into()),
    }
}

fn lean(output: Option<&Path>, check: bool) -> Result<()> {
    // lea eax, [rdi + rsi]; and eax, 0xff; ret (imm32 so high bytes are masked)
    let elf = build_elf(
        &[0x8d, 0x04, 0x37, 0x25, 0xff, 0x00, 0x00, 0x00, 0xc3],
        None,
    );
    let program = Program::<Elf64>::from_elf_bytes(elf)?;
    let exported = export_lean(
        program.function(TEXT_BASE)?,
        LeanExportOptions {
            name: "addAndMask".to_owned(),
            view: LeanView::Clean,
            format: LeanModuleFormat::WithSemantics,
            discipline: LiftDiscipline::LeanCanonical,
            ..LeanExportOptions::default()
        },
    )?;

    // Concrete execution check: rdi=0x105 (reg 7), rsi=0x208 (reg 6) -> rax=0x0d (reg 0).
    // Asserts `isSome` and exact `0x0d` value, never `none = none`.
    let positive_theorem = r#"
private def findReg (cells : CustomIR.Cells) (id : Nat) : Option CustomIR.Word :=
  (cells.find? (·.1 == id)).map (·.2)

private def demoRegs : CustomIR.Cells :=
  [ (0, CustomIR.Word.ofNat 64 0)
  , (4, CustomIR.Word.ofNat 64 0x70000000)
  , (6, CustomIR.Word.ofNat 64 0x208)
  , (7, CustomIR.Word.ofNat 64 0x105)
  , (16, CustomIR.Word.ofNat 64 0x401000)
  , (17, CustomIR.Word.ofNat 1 0)
  , (18, CustomIR.Word.ofNat 1 0)
  , (19, CustomIR.Word.ofNat 1 0)
  , (20, CustomIR.Word.ofNat 1 0)
  , (21, CustomIR.Word.ofNat 1 0)
  , (22, CustomIR.Word.ofNat 1 0)
  ]

private def demoMem : CustomIR.Memory :=
  [ (0x70000000, [0x00, 0x90, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]) ]

private def runRax : Option Nat := do
  let final ← CustomIR.runFunction CustomIR.addAndMask (fun _ _ w => CustomIR.Word.ofNat w 0) 16 [] demoRegs demoMem
  let rax ← findReg final.regs 0
  pure rax.bits.toNat

example : runRax = some 0x0d := by decide
example : runRax ≠ some 0x0e := by decide
"#;
    let source = format!("{}{positive_theorem}", exported.source());
    if let Some(path) = output {
        let mut file = fs::File::create_new(path)?;
        file.write_all(source.as_bytes())?;
    }
    let status = if check {
        match check_lean_source_with_kernel(&source) {
            LeanKernelStatus::Checked => "kernel_verified",
            LeanKernelStatus::SkippedMissingLean => "kernel_skipped_missing",
            LeanKernelStatus::Failed(e) => {
                return Err(format!("Lean kernel check failed: {e}").into());
            }
        }
    } else {
        "export_only"
    };
    println!(
        "export-lean {status} bytes={} definition=addAndMask with_semantics=true",
        source.len()
    );
    Ok(())
}
fn smoke(elf: &Path) -> Result<(Program<Elf64>, u64)> {
    let program = Program::<Elf64>::open_elf(elf)?;
    let entry = program.function_by_name("smoke_fn")?.pc();
    let offset = entry
        .checked_sub(program.image().load_base())
        .ok_or("smoke_fn precedes image base")?;
    Ok((program, offset))
}
fn linux(elf: &Path) -> Result<()> {
    let (program, entry_offset) = smoke(elf)?;
    let config = live::LinuxDiffConfig {
        entry_offset,
        ..Default::default()
    };
    let report = live::linux::linux_diff_exec(&program, elf, &config)?.report;
    if let DifferentialReport::ExactMatch {
        ir_steps,
        checked_regs,
        ..
    } = &report
        && *ir_steps > 0
        && !checked_regs.is_empty()
    {
        println!(
            "linux-adapter ExactMatch ir_steps={ir_steps} checked_regs={}",
            checked_regs.len()
        );
        Ok(())
    } else {
        Err(format!("expected a checked exact match: {report:?}").into())
    }
}
fn gdb(elf: &Path, endpoint: &str) -> Result<()> {
    if !live::is_loopback_endpoint(endpoint) {
        return Err("expected a loopback IP:PORT".into());
    }
    let (program, offset) = smoke(elf)?;
    let spec = GdbTargetSpec::from_elf(&program, elf.into())?;
    let addr = spec
        .static_base
        .checked_add(offset)
        .ok_or("entry address overflow")?;
    let adapter = live::locate_named(live::GDB_ADAPTER, live::GDB_ADAPTER_ENV, None)?;
    let stop = live::gdb::gdb_return_check(
        &spec,
        &adapter,
        endpoint,
        None,
        5000,
        GdbClosePolicy::Detach,
        GdbVerificationPolicy::AllowUnverified,
        Coord { context: 0, addr },
    )?;
    if !matches!(stop.reason, StopReason::Returned(_)) {
        return Err(format!("expected return, got {:?}", stop.reason).into());
    }
    println!("gdb-adapter Returned return_boundary_only entry={addr:#x} detach=true");
    Ok(())
}
fn mgba() -> Result<()> {
    let adapter = live::locate_named(live::MGBA_ADAPTER, live::MGBA_ADAPTER_ENV, None)?;
    let path = std::env::temp_dir().join(format!(
        "custom-ir-mgba-{}-{}.gba",
        process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    let mut rom = fs::File::create_new(&path)?;
    let result = rom.write_all(&[0; 192]).and_then(|_| {
        live::adapter_command(&adapter, &path, None)
            .stdin(Stdio::null())
            .output()
    });
    drop(rom);
    fs::remove_file(&path)?;
    let result = result?;
    let expected = "ir-mgba-adapter was built without libmgba (set MGBA_BUILD_DIR)";
    if result.status.success()
        || ![result.stderr, result.stdout]
            .iter()
            .any(|b| String::from_utf8_lossy(b).contains(expected))
    {
        return Err("adapter did not report the expected no-libmgba stub".into());
    }
    println!("mgba-adapter-stub {expected}");
    Ok(())
}
