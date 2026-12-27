//! Example 06: Lean 4 export with operational semantics and optional kernel check.
//!
//! Exports an integer-only x86-64 ELF64 function via [`ir_sdk::lean::export_lean`]
//! with `LeanModuleFormat::WithSemantics`. When `lean` is installed on `$PATH`, verifies:
//! 1. the exported module type-checks cleanly,
//! 2. a concrete `CustomIR.runFunction` evaluation reduces to `some ...` (never
//!    `none = none`), and
//! 3. a negative control asserting a wrong expected result fails Lean 4
//!    type-checking.
//!
//! When `lean` is absent, reports an honest [`LeanKernelStatus::SkippedMissingLean`].

#[cfg(feature = "lean")]
use ir_sdk::{options::LeanModuleFormat, prelude::*};

#[cfg(feature = "lean")]
const TEXT_BASE: u64 = 0x401000;

/// Outcome of running [`run_scenario`].
#[cfg(feature = "lean")]
#[derive(Debug)]
pub struct ScenarioSummary {
    pub exported_bytes: usize,
    pub with_semantics: bool,
    pub kernel_status: LeanKernelStatus,
    pub concrete_some_status: LeanKernelStatus,
    pub negative_control_status: LeanKernelStatus,
}

#[cfg(feature = "lean")]
fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

#[cfg(feature = "lean")]
fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

#[cfg(feature = "lean")]
fn build_elf(code: &[u8]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x200usize;
    let mut image = vec![0u8; text_file + text_size];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 0, 0, 0, 0]);
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);
    image[text_file..text_file + code.len()].copy_from_slice(code);
    image
}

/// Export `add_and_mask(rdi, rsi) = (rdi + rsi) & 0xff` and optionally run Lean 4.
#[cfg(feature = "lean")]
pub fn run_scenario() -> Result<ScenarioSummary> {
    // lea eax, [rdi + rsi]; and eax, 0xff; ret (imm32 so high bytes are masked)
    let elf = build_elf(&[0x8d, 0x04, 0x37, 0x25, 0xff, 0x00, 0x00, 0x00, 0xc3]);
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

    let kernel_status = check_with_lean_kernel(&exported);
    if kernel_status == LeanKernelStatus::SkippedMissingLean {
        return Ok(ScenarioSummary {
            exported_bytes: exported.source().len(),
            with_semantics: exported.with_semantics(),
            kernel_status,
            concrete_some_status: LeanKernelStatus::SkippedMissingLean,
            negative_control_status: LeanKernelStatus::SkippedMissingLean,
        });
    }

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
    let negative_theorem = r#"
example : runRax = some 0x0e := by decide
"#;
    let pos_source = format!("{}{positive_theorem}", exported.source());
    let neg_source = format!("{pos_source}{negative_theorem}");
    let concrete_some_status = check_lean_source_with_kernel(&pos_source);
    let negative_control_status = check_lean_source_with_kernel(&neg_source);

    Ok(ScenarioSummary {
        exported_bytes: exported.source().len(),
        with_semantics: exported.with_semantics(),
        kernel_status,
        concrete_some_status,
        negative_control_status,
    })
}

#[cfg(feature = "lean")]
fn is_expected_negative_rejection(err: &str) -> bool {
    err.starts_with("<stdin>:")
        && err.contains(": error: Tactic `decide` proved that the proposition")
        && err.contains("runRax = some 14")
        && err.contains("is false")
}

#[cfg(feature = "lean")]
fn main() -> Result<()> {
    let s = run_scenario()?;
    if !s.with_semantics || s.exported_bytes <= 1000 {
        return Err(SdkError::analysis(format!(
            "06_lean_export export invariant failed: {s:?}"
        )));
    }
    println!("06_lean_export:");
    println!("  exported bytes:          {}", s.exported_bytes);
    println!("  with_semantics:          {}", s.with_semantics);
    println!("  kernel check:            {:?}", s.kernel_status);
    println!("  concrete some = 0x0d:    {:?}", s.concrete_some_status);
    println!("  negative some = 0x0e:    {:?}", s.negative_control_status);
    match &s.kernel_status {
        LeanKernelStatus::SkippedMissingLean => {
            println!("  SKIPPED live Lean 4 kernel check (lean not found on PATH)");
            Ok(())
        }
        LeanKernelStatus::Failed(err) => Err(SdkError::analysis(format!(
            "Lean 4 kernel rejected exported module: {err}"
        ))),
        LeanKernelStatus::Checked => {
            if s.concrete_some_status != LeanKernelStatus::Checked {
                return Err(SdkError::analysis(format!(
                    "concrete `runRax = some 0x0d` (and `!= some 0x0e`) failed Lean 4 check: {:?}",
                    s.concrete_some_status
                )));
            }
            match &s.negative_control_status {
                LeanKernelStatus::Failed(err) if is_expected_negative_rejection(err) => Ok(()),
                LeanKernelStatus::Failed(_)
                | LeanKernelStatus::Checked
                | LeanKernelStatus::SkippedMissingLean => Err(SdkError::analysis(format!(
                    "negative control `runRax = some 0x0e` did not produce expected Lean 4 kernel rejection: {:?}",
                    s.negative_control_status
                ))),
            }
        }
    }
}

#[cfg(not(feature = "lean"))]
fn main() {
    eprintln!("06_lean_export requires the `lean` feature");
}
