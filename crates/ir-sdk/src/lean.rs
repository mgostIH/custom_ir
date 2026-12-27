//! Lean 4 export and optional kernel verification over [`FuncRef`].
//!
//! Gated behind the `lean` Cargo feature. Calls `ir_lean` directly without
//! invoking the CLI. Exporting source does not run Lean; call
//! [`check_with_lean_kernel`] to invoke `lean` when available on `$PATH`.

use std::{
    ffi::OsStr,
    fs,
    io::{self, Write},
    path::Path,
    process::{Command, Stdio},
};

use arch_common::{Abi, target::MachineTarget};
use ir_analysis::{frame::FrameContract, view::IrView};
use ir_core::observation::CommitPoint;
use ir_lean::{PRELUDE, SEMANTICS, definition};
use ir_passes::saturate::RulePacks;
use ir_workbench::claim::{MachineMemory, MachinePreparation, MachineSubject, prepare_machine};
use serde::Deserialize;

use crate::{
    error::{Result, SdkError},
    options::{LeanModuleFormat, LeanModuleOrigin, MxcsrPolicy},
    program::CodeState,
    target::Target,
    view::{FuncRef, LiftDiscipline},
};

/// IR simplification view applied prior to emitting Lean 4 definitions.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LeanView {
    /// Emit canonical lifted IR without rewrite-rule simplification.
    #[default]
    Canonical,
    /// Simplify the IR using the target architecture's rewrite rule pack.
    Clean,
}

/// Options controlling [`export_lean`] and [`export_lean_pair`].
#[derive(Clone, Debug)]
pub struct LeanExportOptions {
    /// Lean identifier for the exported definition (default `"exportedFunction"`).
    pub name: String,
    /// Canonical vs. cleaned IR view.
    pub view: LeanView,
    /// Promote eligible stack locals under `AbiPrivateLocals` (forces [`LeanView::Clean`]).
    pub mem2reg: bool,
    /// MXCSR control policy on x86-64 targets (`Checked` by default).
    pub mxcsr: MxcsrPolicy,
    /// Whether to append `ir_lean::SEMANTICS` (`CustomIR.runFunction` and `runSegment`).
    pub format: LeanModuleFormat,
    /// Explicit lifting discipline (must be [`LiftDiscipline::LeanCanonical`]).
    pub discipline: LiftDiscipline,
}

impl Default for LeanExportOptions {
    fn default() -> Self {
        Self {
            name: "exportedFunction".to_owned(),
            view: LeanView::Canonical,
            mem2reg: false,
            mxcsr: MxcsrPolicy::Checked,
            format: LeanModuleFormat::DefinitionsOnly,
            discipline: LiftDiscipline::LeanCanonical,
        }
    }
}

/// Rendered Lean 4 module emitted by [`export_lean`] or [`export_lean_pair`].
#[derive(Clone, Debug)]
pub struct LeanExport {
    source: String,
    names: Vec<String>,
    format: LeanModuleFormat,
    premises: Vec<String>,
}

impl LeanExport {
    /// Full Lean 4 source text ready to write to a `.lean` file or pass to `lean`.
    pub fn source(&self) -> &str { &self.source }

    /// Consume the export and return its Lean 4 source text.
    pub fn into_source(self) -> String { self.source }

    /// Exported Lean definition names inside `namespace CustomIR`.
    pub fn names(&self) -> &[String] { &self.names }

    /// Whether `ir_lean::SEMANTICS` was appended.
    pub fn format(&self) -> LeanModuleFormat { self.format }

    /// Whether `CustomIR.runFunction` and `CustomIR.runSegment` were appended.
    pub fn with_semantics(&self) -> bool { self.format == LeanModuleFormat::WithSemantics }

    /// Human-readable premise tags recorded in the module header comment.
    pub fn premises(&self) -> &[String] { &self.premises }
}

/// Result of running the external `lean` kernel on exported Lean 4 source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LeanKernelStatus {
    /// `lean` exited with status 0 and accepted the file.
    Checked,
    /// `lean` binary was not found on `$PATH`; no kernel check was performed.
    SkippedMissingLean,
    /// `lean` ran and rejected the file (or failed to execute).
    Failed(String),
}

fn lean_exists_on_path() -> bool {
    let path_var = std::env::var_os("PATH");
    lean_exists_in(path_var.as_deref(), Path::new("."))
}

fn lean_exists_in(path_var: Option<&OsStr>, cwd: &Path) -> bool {
    #[cfg(unix)]
    let effective = path_var.unwrap_or_else(|| OsStr::new("/usr/local/bin:/usr/bin:/bin"));
    #[cfg(not(unix))]
    let Some(effective) = path_var else {
        return false;
    };
    std::env::split_paths(effective).any(|dir| {
        let search_dir = if dir.as_os_str().is_empty() {
            cwd
        } else {
            dir.as_path()
        };
        let candidate = search_dir.join("lean");
        let Ok(meta) = fs::symlink_metadata(&candidate) else {
            return false;
        };
        if meta.file_type().is_symlink() {
            return true;
        }
        if !meta.is_file() {
            return false;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            meta.permissions().mode() & 0o111 != 0
        }
        #[cfg(not(unix))]
        {
            true
        }
    })
}

fn rule_packs(target: MachineTarget) -> RulePacks {
    match target.profile().isa() {
        arch_common::Isa::Gba => RulePacks::for_gba(),
        arch_common::Isa::X86_64 => RulePacks::for_x86(),
        arch_common::Isa::MipsO32 => RulePacks::for_mips(),
    }
}

fn validate_opts<T: Target>(opts: &LeanExportOptions) -> Result<()> {
    if opts.discipline != LiftDiscipline::LeanCanonical {
        return Err(SdkError::invalid_argument(
            "export_lean requires LiftDiscipline::LeanCanonical",
        ));
    }
    if opts.mxcsr == MxcsrPolicy::DefaultControlsAtOpSites
        && !matches!(T::MACHINE, MachineTarget::X86_SYSV | MachineTarget::X86_WIN64)
    {
        return Err(SdkError::invalid_argument(
            "assume_default_mxcsr requires an ELF or PE image",
        ));
    }
    Ok(())
}

/// Lift and format one already-prepared [`MachineSubject`] as a Lean 4 `def` body.
///
/// Shared with `ir-cli`'s `export-lean` front-end so CLI and SDK emit
/// byte-identical Lean 4 output.
pub fn format_prepared_definition(
    subject: &MachineSubject<'_>,
    abi: &Abi<'_>,
    target: MachineTarget,
    ident: &str,
    opts: &LeanExportOptions,
) -> Result<String> {
    let effective_view = if opts.mem2reg { LeanView::Clean } else { opts.view };
    let ir_view = match effective_view {
        LeanView::Canonical => IrView::Canonical,
        LeanView::Clean => IrView::Clean {
            packs: rule_packs(target),
            private_stack: opts.mem2reg,
        },
    };
    let frame = if opts.mem2reg {
        FrameContract::AbiPrivateLocals
    } else {
        FrameContract::StrictFlatMemory
    };
    let (func, _) = ir_analysis::view::prepare(
        subject.prepared.function(),
        &subject.provenance,
        abi,
        frame,
        ir_view,
    )
    .map_err(SdkError::analysis)?;
    definition(&func, ident).map_err(SdkError::analysis)
}

/// Assemble a complete `namespace CustomIR` Lean 4 module from one or two
/// definition snippets produced by [`format_prepared_definition`].
pub fn assemble_module(
    left_def: &str,
    right_def: Option<&str>,
    opts: &LeanExportOptions,
    origin: LeanModuleOrigin,
) -> (String, Vec<String>) {
    let effective_view = if opts.mem2reg { LeanView::Clean } else { opts.view };
    let mut notes = Vec::new();
    if effective_view == LeanView::Clean {
        notes.push("view=clean".to_owned());
    }
    if opts.mem2reg {
        notes.push("mem2reg=true (AbiPrivateLocals)".to_owned());
    }
    if opts.mxcsr == MxcsrPolicy::DefaultControlsAtOpSites {
        notes.push("assume_default_mxcsr=true".to_owned());
    }
    if origin == LeanModuleOrigin::Patched {
        notes.push("patched=true".to_owned());
    }
    let extra = right_def.map_or(0, |d| d.len() + 1);
    let mut source = String::with_capacity(PRELUDE.len() + left_def.len() + extra + 128);
    if !notes.is_empty() {
        source.push_str("-- custom-ir export-lean premises: ");
        source.push_str(&notes.join(", "));
        source.push('\n');
    }
    source.push_str(PRELUDE);
    source.push_str(left_def);
    if let Some(def) = right_def {
        source.push('\n');
        source.push_str(def);
    }
    source.push_str("\nend CustomIR\n");
    if opts.format == LeanModuleFormat::WithSemantics {
        source.push('\n');
        source.push_str(SEMANTICS);
    }
    (source, notes)
}

fn lift_func_def<T: Target, K: CodeState>(
    func: FuncRef<'_, T, K>,
    ident: &str,
    opts: &LeanExportOptions,
) -> Result<String> {
    let image = func.code().image();
    let memory = MachineMemory::new(image, None).map_err(SdkError::workspace)?;
    let mut req = MachinePreparation::new(&memory, func.address());
    req.mxcsr = opts.mxcsr == MxcsrPolicy::DefaultControlsAtOpSites;
    req.include_exceptions = true;
    req.observe = CommitPoint::Exit;
    let subject = prepare_machine(image, req)?;
    format_prepared_definition(
        &subject,
        image.abi(),
        T::MACHINE,
        ident,
        opts,
    )
}

/// Export one lifted guest function as a Lean 4 module in `namespace CustomIR`.
///
/// Always uses [`LiftDiscipline::LeanCanonical`] (exception-inclusive lifting
/// before optional `Clean` / `AbiPrivateLocals` preparation).
pub fn export_lean<T: Target, K: CodeState>(
    func: FuncRef<'_, T, K>,
    opts: LeanExportOptions,
) -> Result<LeanExport> {
    validate_opts::<T>(&opts)?;
    let left_def = lift_func_def(func, &opts.name, &opts)?;
    let origin = if func.code().image().is_patched() {
        LeanModuleOrigin::Patched
    } else {
        LeanModuleOrigin::Base
    };
    let (source, premises) = assemble_module(&left_def, None, &opts, origin);
    Ok(LeanExport {
        source,
        names: vec![opts.name],
        format: opts.format,
        premises,
    })
}

/// Export two lifted guest functions into one shared `namespace CustomIR` Lean 4 module.
pub fn export_lean_pair<T: Target, K: CodeState, U: Target, R: CodeState>(
    left: FuncRef<'_, T, K>,
    left_name: &str,
    right: FuncRef<'_, U, R>,
    right_name: &str,
    opts: LeanExportOptions,
) -> Result<LeanExport> {
    validate_opts::<T>(&opts)?;
    if opts.mxcsr == MxcsrPolicy::DefaultControlsAtOpSites
        && !matches!(U::MACHINE, MachineTarget::X86_SYSV | MachineTarget::X86_WIN64)
    {
        return Err(SdkError::invalid_argument(
            "assume_default_mxcsr requires an ELF or PE image",
        ));
    }
    if left_name == right_name {
        return Err(SdkError::invalid_argument(format!(
            "duplicate Lean definition name {left_name:?}; pass distinct left and right names"
        )));
    }
    let left_def = lift_func_def(left, left_name, &opts)?;
    let right_def = lift_func_def(right, right_name, &opts)?;
    let origin = if left.code().image().is_patched() || right.code().image().is_patched() {
        LeanModuleOrigin::Patched
    } else {
        LeanModuleOrigin::Base
    };
    let (source, premises) = assemble_module(&left_def, Some(&right_def), &opts, origin);
    Ok(LeanExport {
        source,
        names: vec![left_name.to_owned(), right_name.to_owned()],
        format: opts.format,
        premises,
    })
}

/// Check an exported [`LeanExport`] using the `lean` binary from `$PATH`.
///
/// Returns [`LeanKernelStatus::SkippedMissingLean`] only when the `lean`
/// executable is absent; any type-checking or execution failure is returned as
/// [`LeanKernelStatus::Failed`].
pub fn check_with_lean_kernel(export: &LeanExport) -> LeanKernelStatus {
    check_lean_source_with_kernel(export.source())
}

/// Check arbitrary Lean 4 source text using `lean --stdin` from `$PATH`.
pub fn check_lean_source_with_kernel(source: &str) -> LeanKernelStatus {
    let mut child = match Command::new("lean")
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            if lean_exists_on_path() {
                return LeanKernelStatus::Failed(
                    "lean executable found in PATH but failed to launch (missing interpreter or loader?)".to_owned(),
                );
            }
            return LeanKernelStatus::SkippedMissingLean;
        }
        Err(err) => return LeanKernelStatus::Failed(format!("failed to invoke lean: {err}")),
    };
    let Some(mut stdin) = child.stdin.take() else {
        let _ = child.kill();
        let _ = child.wait();
        return LeanKernelStatus::Failed("failed to open stdin pipe for lean".to_owned());
    };
    let (write_res, output_res) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            let res = stdin.write_all(source.as_bytes());
            drop(stdin);
            res
        });
        let output_res = child.wait_with_output();
        let write_res = writer
            .join()
            .unwrap_or_else(|_| Err(io::Error::other("lean stdin writer thread panicked")));
        (write_res, output_res)
    });
    let output = match output_res {
        Ok(output) => output,
        Err(err) => return LeanKernelStatus::Failed(format!("failed to wait for lean: {err}")),
    };
    if output.status.success() {
        if let Err(err) = write_res {
            return LeanKernelStatus::Failed(format!(
                "failed to send complete Lean source to lean --stdin: {err}"
            ));
        }
        return LeanKernelStatus::Checked;
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut detail = String::new();
    if !stderr.trim().is_empty() {
        detail.push_str(stderr.trim());
    }
    if !stdout.trim().is_empty() {
        if !detail.is_empty() {
            detail.push('\n');
        }
        detail.push_str(stdout.trim());
    }
    if detail.is_empty() {
        detail = format!("lean exited with status {}", output.status);
    }
    LeanKernelStatus::Failed(detail)
}

#[cfg(all(test, unix))]
mod tests {
    use std::os::unix::fs::symlink;

    use super::*;

    #[test]
    fn dangling_lean_symlink_is_detected_on_path() {
        let dir = std::env::temp_dir().join(format!("custom_ir_lean_symlink_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir(&dir).expect("create temp dir");
        let link = dir.join("lean");
        symlink("/nonexistent/lean-target", &link).expect("create dangling symlink");
        let detected = lean_exists_in(Some(dir.as_os_str()), Path::new("/nonexistent"));
        let _ = fs::remove_dir_all(&dir);
        assert!(detected);
    }

    #[test]
    fn empty_path_searches_current_dir() {
        let dir = std::env::temp_dir().join(format!("custom_ir_lean_empty_path_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir(&dir).expect("create temp dir");
        let link = dir.join("lean");
        symlink("/nonexistent/lean-target", &link).expect("create dangling symlink");
        let detected_empty = lean_exists_in(Some(OsStr::new("")), &dir);
        let detected_leading_colon = lean_exists_in(Some(OsStr::new(":/nonexistent")), &dir);
        let _ = fs::remove_dir_all(&dir);
        assert!(detected_empty);
        assert!(detected_leading_colon);
    }
}
