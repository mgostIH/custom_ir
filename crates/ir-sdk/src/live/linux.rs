//! Linux x86-64 `ptrace` runtime orchestration (`ir-linux-adapter`).
//!
//! Launching a local ELF executable under `ptrace` is restricted at compile time
//! to [`crate::target::Elf64`] targets (`Session<Elf64, Linux>::launch_linux`),
//! never [`crate::target::Pe64`], [`crate::target::Gba`], or [`crate::target::N64`].

use std::{
    cell::OnceCell,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use arch_common::registers::x86::RFLAGS;
use ir_core::{
    ast::RegId,
    observation::ObservationContract,
    provenance::Address,
};
use ir_image::{ImageBytes, elf};
use ir_protocol::{
    AddrSpan, Coord, ImageContract, ImageDigest, MemSpanQuery, MemoryMap, ObservableMachine,
    Placement, ProbeMode, ProbeSpec, Recording, ReturnGoal, RunUntil, RuntimeError, StateQuery,
    StopReason, Trigger, TruncationReason,
};
use ir_runtime::{
    IrEvalMachine, IrUnit,
    engines::{BoundaryKind, DiffConfig, DiffSide, DifferentialReport, StackWindow, diff_exec},
};
use ir_workbench::eval_status;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use super::process::{AdapterProcess, locate_linux_adapter};
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use super::session::{admit_program_copy, build_session};
use super::{
    gdb::GdbExecSpan,
    session::{
        Linux, LiveDiffReport, MAX_ARGUMENT_BYTES, MAX_ARGUMENTS, MAX_EVENTS, MAX_STEPS,
        MAX_TIMEOUT_MS, Session,
    },
};
use crate::{
    error::{Result, SdkError},
    program::Program,
    target::Elf64,
};

/// Default per-launch timeout (milliseconds) for Linux runtime runs.
pub const DEFAULT_LINUX_TIMEOUT_MS: u64 = 5_000;
/// Default per-operation timeout (milliseconds) for interactive Linux sessions.
pub const DEFAULT_LINUX_SESSION_TIMEOUT_MS: u64 = 10_000;
/// Default stack bytes captured below RSP during `diff_exec`.
pub const DEFAULT_STACK_BYTES: u32 = 4_096;
/// Maximum stack bytes captured below RSP during `diff_exec`.
pub const MAX_STACK_BYTES: u32 = 65_536;
/// Default IR step limit during `diff_exec`.
pub const DEFAULT_LINUX_IR_STEPS: u64 = 100_000;
/// Maximum explicit memory spans accepted during `diff_exec`.
pub const MAX_DIFF_SPANS: usize = 64;

/// Options for launching an interactive [`Session<Elf64, Linux>`].
#[derive(Clone, Debug)]
pub struct LinuxLaunchConfig {
    /// Target argv elements (excluding `argv[0]`).
    pub args: Vec<String>,
    /// Maximum event count buffered by `ir-linux-adapter` (`1..=MAX_EVENTS`).
    pub max_events: usize,
    /// Per-operation IPC timeout in milliseconds (`1..=MAX_TIMEOUT_MS`).
    pub timeout_ms: u64,
    /// Optional explicit path to `ir-linux-adapter`.
    pub adapter: Option<PathBuf>,
    /// Whether to forward the adapter's rolling stderr tail on session close.
    pub forward_stderr: bool,
}

impl Default for LinuxLaunchConfig {
    fn default() -> Self {
        Self {
            args: Vec::new(),
            max_events: 1024,
            timeout_ms: DEFAULT_LINUX_SESSION_TIMEOUT_MS,
            adapter: None,
            forward_stderr: false,
        }
    }
}

/// Address interpretation for a [`DiffMemSpan`] captured during `diff_exec`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiffAddrSpace {
    /// Absolute runtime virtual address.
    Absolute,
    /// Module-relative offset translated via `placement.static_to_runtime`.
    ModuleRelative,
}

/// Named final memory span compared at return during [`linux_diff_exec`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DiffMemSpan {
    /// Starting address or module-relative offset.
    pub addr: u64,
    /// Length in bytes.
    pub len: u64,
    /// Whether `addr` is absolute or module-relative.
    pub addr_space: DiffAddrSpace,
}

/// ELF placement mode passed to [`collect_linux_recording`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ElfPlacementMode {
    /// Fixed-address `ET_EXEC` ELF (`runtime_base` must be 0).
    Fixed,
    /// Position-independent `ET_DYN` ELF relocated by the kernel.
    Pie,
}

pub use super::process::StderrPolicy;

/// Configuration for one-shot live-vs-IR differential execution on Linux x86-64.
#[derive(Clone, Debug)]
pub struct LinuxDiffConfig {
    /// Module-relative entry offset from `elf.base` (`0x...` for `ET_EXEC` or RVA for PIE).
    pub entry_offset: u64,
    /// Target argv elements passed to the launched executable.
    pub args: Vec<String>,
    /// Additional memory span queries captured at function entry.
    pub entry_mem_spans: Vec<MemSpanQuery>,
    /// Additional absolute/relocated runtime spans compared at return.
    pub final_mem_spans: Vec<DiffMemSpan>,
    /// Bytes captured below RSP (`1..=MAX_STACK_BYTES`).
    pub stack_bytes: u32,
    /// Maximum IR evaluation steps (`1..=MAX_STEPS`).
    pub max_steps: u64,
    /// Wall-clock deadline timeout in milliseconds (`1..=MAX_TIMEOUT_MS`).
    pub timeout_ms: u64,
    /// Optional explicit path to `ir-linux-adapter`.
    pub adapter: Option<PathBuf>,
    /// Whether to forward adapter stderr tail on close.
    pub forward_stderr: bool,
}

impl Default for LinuxDiffConfig {
    fn default() -> Self {
        Self {
            entry_offset: 0,
            args: Vec::new(),
            entry_mem_spans: Vec::new(),
            final_mem_spans: Vec::new(),
            stack_bytes: DEFAULT_STACK_BYTES,
            max_steps: DEFAULT_LINUX_IR_STEPS,
            timeout_ms: DEFAULT_LINUX_TIMEOUT_MS,
            adapter: None,
            forward_stderr: true,
        }
    }
}

/// Result returned by [`linux_diff_exec`].
#[derive(Clone, Debug)]
pub struct LinuxDiffOutcome {
    /// Target identity negotiated with `ir-linux-adapter`.
    pub arch: MachineTarget,
    /// Differential execution verdict.
    pub report: DifferentialReport,
}

/// Validate target command-line arguments against length, count, and NUL limits.
pub fn validate_linux_arguments(args: &[String]) -> Result<()> {
    if args.len() > MAX_ARGUMENTS
        || args
            .iter()
            .any(|arg| arg.len() > MAX_ARGUMENT_BYTES || arg.contains('\0'))
    {
        return Err(SdkError::invalid_argument(format!(
            "expected at most {MAX_ARGUMENTS} arguments of {MAX_ARGUMENT_BYTES} bytes each without NUL"
        )));
    }
    Ok(())
}

/// Parsed `PT_LOAD` mapping and file-backed executable spans of an ELF64 LE image.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Elf64LoadSpans {
    /// Non-empty `PT_LOAD` virtual memory spans (`p_memsz > 0`).
    pub mapping_spans: Vec<AddrSpan>,
    /// File-backed executable `PT_LOAD` spans (`PF_X != 0 && p_filesz > 0`).
    pub exec_spans: Vec<GdbExecSpan>,
    /// All file-backed `PT_LOAD` spans (`p_filesz > 0`).
    pub file_spans: Vec<GdbExecSpan>,
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16> {
    let end = off
        .checked_add(2)
        .ok_or_else(|| SdkError::invalid_argument("ELF64 header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| SdkError::invalid_argument("truncated ELF64 header"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32> {
    let end = off
        .checked_add(4)
        .ok_or_else(|| SdkError::invalid_argument("ELF64 header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| SdkError::invalid_argument("truncated ELF64 header"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| SdkError::invalid_argument("ELF64 header offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| SdkError::invalid_argument("truncated ELF64 header"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

/// Parse `PT_LOAD` program headers directly from a little-endian ELF64 image
/// using bounds-checked safe Rust.
pub fn parse_elf64_load_spans(bytes: &[u8]) -> Result<Elf64LoadSpans> {
    const PT_LOAD: u32 = 1;
    const PF_X: u32 = 1;
    const PN_XNUM: u16 = 0xffff;

    if bytes.len() < 64 {
        return Err(SdkError::invalid_argument("ELF64 image shorter than 64-byte header"));
    }
    if &bytes[0..4] != b"\x7fELF" {
        return Err(SdkError::invalid_argument("input is not an ELF image"));
    }
    if bytes[4] != 2 || bytes[5] != 1 {
        return Err(SdkError::invalid_argument(
            "expected little-endian ELF64 image (ELFCLASS64, ELFDATA2LSB)",
        ));
    }
    let e_phoff = usize::try_from(read_u64_le(bytes, 32)?)
        .map_err(|_| SdkError::invalid_argument("ELF64 e_phoff overflows host usize"))?;
    let e_phentsize = usize::from(read_u16_le(bytes, 54)?);
    let e_phnum = read_u16_le(bytes, 56)?;
    if e_phnum == PN_XNUM {
        return Err(SdkError::invalid_argument(
            "ELF64 extended program-header counts (PN_XNUM) are not supported",
        ));
    }
    if e_phnum > 0 && e_phentsize < 56 {
        return Err(SdkError::invalid_argument(
            "ELF64 e_phentsize smaller than 56 bytes",
        ));
    }
    let ph_table_bytes = usize::from(e_phnum)
        .checked_mul(e_phentsize)
        .ok_or_else(|| SdkError::invalid_argument("ELF64 program header table size overflow"))?;
    let ph_table_end = e_phoff
        .checked_add(ph_table_bytes)
        .ok_or_else(|| SdkError::invalid_argument("ELF64 program header table offset overflow"))?;
    if ph_table_end > bytes.len() {
        return Err(SdkError::invalid_argument(
            "ELF64 program header table extends past end of image",
        ));
    }
    let mut mapping_spans = Vec::new();
    let mut exec_spans = Vec::new();
    let mut file_spans = Vec::new();
    for idx in 0..usize::from(e_phnum) {
        let entry_off = idx
            .checked_mul(e_phentsize)
            .and_then(|d| e_phoff.checked_add(d))
            .ok_or_else(|| SdkError::invalid_argument("ELF64 program header offset overflow"))?;
        let p_type = read_u32_le(bytes, entry_off)?;
        if p_type != PT_LOAD {
            continue;
        }
        let flags_off = entry_off
            .checked_add(4)
            .ok_or_else(|| SdkError::invalid_argument("ELF64 phdr offset overflow"))?;
        let file_off_pos = entry_off
            .checked_add(8)
            .ok_or_else(|| SdkError::invalid_argument("ELF64 phdr offset overflow"))?;
        let vaddr_off = entry_off
            .checked_add(16)
            .ok_or_else(|| SdkError::invalid_argument("ELF64 phdr offset overflow"))?;
        let filesz_off = entry_off
            .checked_add(32)
            .ok_or_else(|| SdkError::invalid_argument("ELF64 phdr offset overflow"))?;
        let memsz_off = entry_off
            .checked_add(40)
            .ok_or_else(|| SdkError::invalid_argument("ELF64 phdr offset overflow"))?;
        let p_flags = read_u32_le(bytes, flags_off)?;
        let p_offset = read_u64_le(bytes, file_off_pos)?;
        let p_vaddr = read_u64_le(bytes, vaddr_off)?;
        let p_filesz = read_u64_le(bytes, filesz_off)?;
        let p_memsz = read_u64_le(bytes, memsz_off)?;
        if p_filesz > 0 && p_memsz < p_filesz {
            return Err(SdkError::invalid_argument(
                "ELF64 PT_LOAD p_memsz smaller than p_filesz",
            ));
        }
        if p_memsz > 0 {
            let span = AddrSpan::new(p_vaddr, p_memsz)
                .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
            mapping_spans.push(span);
        }
        if p_filesz > 0 {
            let file_end = p_offset
                .checked_add(p_filesz)
                .ok_or_else(|| SdkError::invalid_argument("ELF64 segment file range overflow"))?;
            if file_end > bytes.len() as u64 {
                return Err(SdkError::invalid_argument(
                    "ELF64 PT_LOAD file range extends past end of image",
                ));
            }
            let span = GdbExecSpan {
                file_offset: p_offset,
                static_va: p_vaddr,
                len: p_filesz,
            };
            file_spans.push(span.clone());
            if (p_flags & PF_X) != 0 {
                exec_spans.push(span);
            }
        }
    }
    Ok(Elf64LoadSpans {
        mapping_spans,
        exec_spans,
        file_spans,
    })
}

/// Build the expected `IRPB v8` [`ImageContract`] for an admitted [`Program<Elf64>`].
pub fn build_elf_contract(program: &Program<Elf64>) -> Result<ImageContract> {
    let sha1: ImageDigest = program
        .digest()
        .parse()
        .map_err(|e: RuntimeError| SdkError::analysis(e.to_string()))?;
    let load_spans = parse_elf64_load_spans(program.source_bytes())?;
    Ok(ImageContract {
        target: MachineTarget::X86_SYSV,
        sha1,
        placement: Placement {
            static_base: 0,
            runtime_base: 0,
            mapping_spans: load_spans.mapping_spans,
        },
    })
}

/// Verify that adapter-reported runtime mappings match expected ELF `PT_LOAD`
/// segments shifted by `actual.runtime_base`.
pub fn verify_runtime_mappings(
    expected: &ImageContract,
    actual: &Placement,
    placement_mode: ElfPlacementMode,
) -> Result<()> {
    let mut exp_spans = expected
        .placement
        .mapping_spans
        .iter()
        .map(|s| {
            Some(AddrSpan {
                start: s.start.checked_add(actual.runtime_base)?,
                len: s.len,
            })
        })
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| SdkError::analysis("runtime mapping overflows"))?;
    exp_spans.sort_unstable();
    let mut observed = actual.mapping_spans.clone();
    observed.sort_unstable();
    if exp_spans != observed || (placement_mode == ElfPlacementMode::Fixed && actual.runtime_base != 0)
    {
        return Err(SdkError::analysis(
            "adapter runtime mappings do not match ELF load segments",
        ));
    }
    Ok(())
}

/// Return the static admission base used by Linux launches (`Some(0)` for PIE
/// ELFs matching `build_elf_contract`, `None` for fixed-base `ET_EXEC` ELFs).
pub(crate) fn linux_admit_placement(program: &Program<Elf64>) -> Option<u64> {
    matches!(program.image().bytes(), ImageBytes::Elf(e) if e.pie).then_some(0)
}

/// Validate `diff-exec` entry/final memory span limits.
///
/// Permits up to [`MAX_DIFF_SPANS`] total entry queries (including multiple
/// `PointerChase` queries from SDK callers), or up to [`MAX_DIFF_SPANS`]
/// explicit non-chase spans plus one optional CLI `--chase-depth` query.
pub(crate) fn validate_diff_span_counts(
    entry_mem_spans: &[MemSpanQuery],
    final_mem_spans: &[DiffMemSpan],
) -> Result<()> {
    let explicit_entry_spans = entry_mem_spans
        .iter()
        .filter(|span| !matches!(span, MemSpanQuery::PointerChase { .. }))
        .count();
    let chase_spans = entry_mem_spans.len() - explicit_entry_spans;
    let entry_ok = entry_mem_spans.len() <= MAX_DIFF_SPANS
        || (explicit_entry_spans <= MAX_DIFF_SPANS && chase_spans <= 1);
    if !entry_ok || final_mem_spans.len() > MAX_DIFF_SPANS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_DIFF_SPANS} explicit memory spans (plus one optional pointer chase)"
        )));
    }
    Ok(())
}

impl Session<Elf64, Linux> {
    /// Launch a local x86-64 Linux ELF under `ptrace` (`ir-linux-adapter`).
    ///
    /// This constructor exists only on [`Session<Elf64, Linux>`] so Windows PE,
    /// GBA, and N64 targets cannot be passed to Linux `ptrace` at compile time.
    pub fn launch_linux(
        program: &Program<Elf64>,
        image_path: &Path,
        config: &LinuxLaunchConfig,
    ) -> Result<Self> {
        let session_id = crate::live::session::next_default_session_id()?;
        Self::launch_linux_with_id(session_id, program, image_path, config)
    }

    /// Launch a local x86-64 Linux ELF assigning an explicit journal session ID.
    pub fn launch_linux_with_id(
        session_id: u64,
        program: &Program<Elf64>,
        image_path: &Path,
        config: &LinuxLaunchConfig,
    ) -> Result<Self> {
        #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
        {
            let _ = (session_id, program, image_path, config);
            Err(SdkError::analysis(
                "local ELF execution requires Linux x86-64",
            ))
        }
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            validate_linux_arguments(&config.args)?;
            if config.max_events == 0 || config.max_events > MAX_EVENTS {
                return Err(SdkError::invalid_argument(format!(
                    "max_events must be in 1..={MAX_EVENTS}"
                )));
            }
            if config.timeout_ms == 0 || config.timeout_ms > MAX_TIMEOUT_MS {
                return Err(SdkError::invalid_argument(format!(
                    "timeout_ms must be in 1..={MAX_TIMEOUT_MS}"
                )));
            }
            let expected = build_elf_contract(program)?;
            let op_timeout = Duration::from_millis(config.timeout_ms);
            let deadline = Instant::now() + op_timeout;
            let adapter = locate_linux_adapter(config.adapter.as_deref())?;
            let placement = linux_admit_placement(program);
            let is_pie = placement.is_some();
            let admitted = admit_program_copy(program, placement)?;
            let base_copy = admit_program_copy(program, placement)?;
            let mut proc = AdapterProcess::start(
                &adapter,
                image_path,
                &config.args,
                deadline,
                config.max_events,
                &expected,
            )
            .map_err(|e| SdkError::analysis(e.to_string()))?;
            proc.set_forward_stderr(StderrPolicy::from_forward_flag(config.forward_stderr));
            let placement_mode = if is_pie {
                ElfPlacementMode::Pie
            } else {
                ElfPlacementMode::Fixed
            };
            verify_runtime_mappings(&expected, &proc.machine().contract().placement, placement_mode)?;
            build_session(
                session_id,
                proc,
                op_timeout,
                base_copy,
                admitted,
                None,
                ir_image::RevisionId::BASE,
                ir_image::PatchSet::empty(),
                None,
            )
        }
    }

    /// Perform a read-only comparison of live executable memory against the
    /// bound base ELF image.
    pub fn diff_live(&mut self, max_bytes: usize) -> Result<LiveDiffReport> {
        self.diff_live_inner(max_bytes)
    }
}

/// Run a one-shot Linux `ptrace` recording against `specs`.
#[allow(clippy::too_many_arguments)]
pub fn collect_linux_recording(
    image_path: &Path,
    expected: &ImageContract,
    placement_mode: ElfPlacementMode,
    adapter: &Path,
    specs: &[ProbeSpec],
    args: &[String],
    max_events: usize,
    deadline: Instant,
    stderr_policy: StderrPolicy,
) -> Result<Recording> {
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (
            image_path,
            expected,
            placement_mode,
            adapter,
            specs,
            args,
            max_events,
            deadline,
            stderr_policy,
        );
        Err(SdkError::analysis(
            "local ELF execution requires Linux x86-64",
        ))
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        validate_linux_arguments(args)?;
        let mut process = AdapterProcess::start(adapter, image_path, args, deadline, max_events, expected)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        process.set_forward_stderr(stderr_policy);
        verify_runtime_mappings(
            expected,
            &process.machine().contract().placement,
            placement_mode,
        )?;
        let machine = process.machine();
        let contract = machine.contract().clone();
        let objects = machine.loaded_objects().to_vec();
        for source in specs {
            let mut p = source.clone();
            if let Trigger::MemAccess { span, .. } = &mut p.trigger
                && expected.placement.contains_runtime_addr(span.start)
            {
                span.start = contract
                    .placement
                    .static_to_runtime(span.start)
                    .ok_or_else(|| SdkError::analysis("watch address overflows after relocation"))?;
            }
            machine
                .install(p)
                .map_err(|error| SdkError::analysis(format!("installing {:?}: {error}", source.trigger)))?;
        }
        let stop = match machine.run(RunUntil::Exit) {
            Ok(stop) => stop,
            Err(RuntimeError::EventQueueFull) => {
                return Err(SdkError::analysis(
                    "Linux event queue full; use fewer probes or capture fewer registers per hit",
                ));
            }
            Err(error) => return Err(SdkError::analysis(format!("Linux observation incomplete: {error}"))),
        };
        let events = machine
            .drain_events()
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let attestation = machine.attestation();
        if events.len() > max_events {
            return Err(SdkError::analysis(format!(
                "adapter exceeded the {max_events} event limit"
            )));
        }
        Ok(Recording::with_attestation(
            contract,
            attestation,
            objects,
            events,
            stop,
            TruncationReason::EventLimit,
        ))
    }
}

const PAGE: usize = 256;
type LiftPage = Box<[OnceCell<Option<Box<arch_common::Lifted>>>; PAGE]>;

struct LazyElfLifter<'a> {
    observation: ObservationContract,
    image: &'a elf::Executable,
    segments: Vec<(u64, u64, Vec<OnceCell<LiftPage>>)>,
    // IrProgram::load can only return Option. Preserve the first failure until
    // diff_exec returns, even if it reports an ordinary missing-code boundary.
    failure: OnceCell<SdkError>,
}

impl<'a> LazyElfLifter<'a> {
    fn new(image: &'a elf::Executable) -> Self {
        let segments = image
            .executable_bytes()
            .map(|(start, bytes)| {
                (
                    start,
                    start + bytes.len() as u64,
                    std::iter::repeat_with(OnceCell::new)
                        .take(bytes.len().div_ceil(PAGE))
                        .collect(),
                )
            })
            .collect();
        Self {
            observation: eval_status::replay(eval_status::X86_LAYOUT.clone()),
            image,
            segments,
            failure: OnceCell::new(),
        }
    }

    fn decode(&self, addr: u64) -> Result<Option<Box<arch_common::Lifted>>> {
        let at = Address { context: arch_common::registers::x86::LONG, pc: addr };
        let Some(mut lift) = self.image.decode(at, None, &arch_x86::X86)
            .map_err(|e| SdkError::analysis(format!("ELF decode at {addr:#x}: {e}")))?
        else {
            return Ok(None);
        };
        eval_status::guard(&mut lift)
            .map_err(|e| SdkError::analysis(format!("x86 status guard at {addr:#x}: {e}")))?;
        Ok(Some(Box::new(lift)))
    }

    fn finish(self, report: DifferentialReport) -> Result<DifferentialReport> {
        // IrEvalMachine probes a transfer's destination before recognizing
        // the ABI return. Only a code boundary actually required that lift.
        if matches!(report, DifferentialReport::StoppedAtBoundary {
            side: DiffSide::Ir,
            kind: BoundaryKind::UnmappedCode(_) | BoundaryKind::ExternalCall(_) | BoundaryKind::ExternalJump(_),
        }) && let Some(error) = self.failure.into_inner() {
            return Err(error);
        }
        Ok(report)
    }

    fn load(&self, at: Coord) -> Option<IrUnit<'_>> {
        let addr = self.image.base.checked_add(at.addr)?;
        if self.image.linkage_stub(addr) {
            return None;
        }
        let (start, _, pages) = self
            .segments
            .iter()
            .find(|&&(start, end, _)| (start..end).contains(&addr))?;
        let offset = usize::try_from(addr - start).ok()?;
        let page = pages[offset / PAGE]
            .get_or_init(|| Box::new(std::array::from_fn(|_| OnceCell::new())));
        page[offset % PAGE]
            .get_or_init(|| match self.decode(addr) {
                Ok(lift) => lift,
                Err(error) => {
                    self.failure.get_or_init(|| error);
                    None
                }
            })
            .as_deref()
            .map(|lift| IrUnit::lifted(lift, &self.observation))
    }
}

/// Compare live Linux x86-64 execution of a function against lifted IR replay
/// from the captured entry snapshot through ABI return.
pub fn linux_diff_exec(
    program: &Program<Elf64>,
    image_path: &Path,
    config: &LinuxDiffConfig,
) -> Result<LinuxDiffOutcome> {
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (program, image_path, config);
        Err(SdkError::analysis(
            "local ELF execution requires Linux x86-64",
        ))
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let start = Instant::now();
        validate_linux_arguments(&config.args)?;
        if config.timeout_ms == 0 || config.timeout_ms > MAX_TIMEOUT_MS {
            return Err(SdkError::invalid_argument(format!(
                "timeout_ms must be in 1..={MAX_TIMEOUT_MS}"
            )));
        }
        if config.max_steps == 0 || config.max_steps > MAX_STEPS {
            return Err(SdkError::invalid_argument(format!(
                "max_steps must be in 1..={MAX_STEPS}"
            )));
        }
        if config.stack_bytes == 0 || config.stack_bytes > MAX_STACK_BYTES {
            return Err(SdkError::invalid_argument(format!(
                "stack_bytes must be in 1..={MAX_STACK_BYTES}"
            )));
        }
        validate_diff_span_counts(&config.entry_mem_spans, &config.final_mem_spans)?;
        let elf_img = match program.image().bytes() {
            ImageBytes::Elf(e) => e.as_ref(),
            ImageBytes::Pe(_) | ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                return Err(SdkError::target("linux_diff_exec requires an Elf64 program"));
            }
        };
        let static_entry = config
            .entry_offset
            .checked_add(elf_img.base)
            .ok_or_else(|| SdkError::invalid_argument("entry address overflows"))?;
        if elf_img.code_end(static_entry).is_none() {
            return Err(SdkError::invalid_argument(format!(
                "entry {:#x} is outside ELF code",
                config.entry_offset
            )));
        }
        let expected = build_elf_contract(program)?;
        let deadline = start + Duration::from_millis(config.timeout_ms);
        let adapter = locate_linux_adapter(config.adapter.as_deref())?;
        let mut process = AdapterProcess::start(
            &adapter,
            image_path,
            &config.args,
            deadline,
            MAX_EVENTS,
            &expected,
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
        process.set_forward_stderr(StderrPolicy::from_forward_flag(config.forward_stderr));
        let placement_mode = if elf_img.pie {
            ElfPlacementMode::Pie
        } else {
            ElfPlacementMode::Fixed
        };
        verify_runtime_mappings(&expected, &process.machine().contract().placement, placement_mode)?;
        let machine = process.machine();
        let id = machine
            .install(ProbeSpec {
                trigger: Trigger::Exec(Coord {
                    context: 0,
                    addr: config.entry_offset,
                }),
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let stop = machine
            .run(RunUntil::Trigger(id))
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        if stop.reason != StopReason::ProbeHit(id) {
            let kind = match stop.reason {
                StopReason::Exited(code) => BoundaryKind::Exited(code),
                StopReason::Fault(fault) => BoundaryKind::Fault(fault),
                StopReason::StepLimit => BoundaryKind::StepLimit,
                StopReason::ProbeHit(_)
                | StopReason::Returned(_)
                | StopReason::ExternalBoundary(_)
                | StopReason::MissingMemorySpan(_)
                | StopReason::Interrupted
                | StopReason::SignalStop(_) => {
                    return Err(SdkError::analysis(format!(
                        "did not reach entry {:#x}: {:?}",
                        config.entry_offset, stop.reason
                    )));
                }
            };
            return Ok(LinuxDiffOutcome {
                arch: machine.contract().target,
                report: DifferentialReport::StoppedAtBoundary {
                    side: DiffSide::Live,
                    kind,
                },
            });
        }
        machine
            .remove(id)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let mut query = StateQuery {
            regs: (0..=26)
                .map(RegId)
                .chain((32..48).map(RegId))
                .chain([RFLAGS])
                .collect(),
            mem_spans: config.entry_mem_spans.clone(),
        };
        let has_ymmh = match machine.snapshot(&StateQuery {
            regs: (48..64).map(RegId).collect(),
            mem_spans: Vec::new(),
        }) {
            Ok(ps) => (48..64).all(|n| ps.regs.contains_key(&RegId(n))),
            Err(
                RuntimeError::UnknownRegister(RegId(48..=63))
                | RuntimeError::MissingRegister(RegId(48..=63))
                | RuntimeError::UnsupportedCapability(_),
            ) => false,
            Err(err) => return Err(SdkError::analysis(err.to_string())),
        };
        if has_ymmh {
            query.regs.extend((48..64).map(RegId));
        }
        let contract = machine.contract().clone();
        let spans = config
            .final_mem_spans
            .iter()
            .map(|&DiffMemSpan { addr, len, addr_space }| {
                let relocated = match addr_space {
                    DiffAddrSpace::ModuleRelative => contract
                        .placement
                        .static_to_runtime(addr)
                        .ok_or_else(|| SdkError::analysis("relocated capture overflows"))?,
                    DiffAddrSpace::Absolute => addr,
                };
                AddrSpan::new(relocated, len).map_err(|e| SdkError::analysis(e.to_string()))
            })
            .collect::<Result<Vec<_>>>()?;
        let rebased = elf_img
            .pie
            .then(|| {
                elf::Executable::load(program.source_bytes(), Some(contract.placement.runtime_base))
            })
            .transpose()
            .map_err(SdkError::analysis)?;
        let active_elf = rebased.as_ref().unwrap_or(elf_img);
        if let Some((relro_start, relro_end)) = active_elf.eval_relro {
            query.mem_spans.push(MemSpanQuery::Absolute(AddrSpan {
                start: relro_start,
                len: relro_end - relro_start,
            }));
        }
        let mut read_only_image = MemoryMap::default();
        for (addr, bytes) in ir_image::LoadedExecutable::Elf(active_elf)
            .numeric()
            .into_spans()
        {
            read_only_image
                .insert(addr, bytes.to_vec(), false)
                .map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        let sp = RegId(4);
        let mut final_regs = [0, 3, 4, 5, 12, 13, 14, 15].map(RegId).to_vec();
        if has_ymmh {
            final_regs.extend([32, 33, 48, 49].map(RegId));
        }
        let diff_cfg = DiffConfig {
            entry_query: query,
            final_regs,
            mem_spans: spans,
            stack_window: Some(StackWindow {
                sp,
                below: config.stack_bytes,
                above: config.stack_bytes.clamp(8, 256),
            }),
            read_only_image,
        };
        let lifter = LazyElfLifter::new(active_elf);
        let arch = contract.target;
        let report = diff_exec(
            machine,
            |state| {
                Ok(IrEvalMachine::new(contract, |at| lifter.load(at), state)?
                    .with_fuel(config.max_steps)
                    .with_deadline(deadline))
            },
            ReturnGoal::Abi,
            &diff_cfg,
        );
        let report = report.map_err(|e| SdkError::analysis(e.to_string()))?;
        Ok(LinuxDiffOutcome { arch, report: lifter.finish(report)? })
    }
}

#[cfg(test)]
mod tests {
    use super::{MAX_DIFF_SPANS, parse_elf64_load_spans, validate_diff_span_counts};
    use ir_core::ast::{Endian, RegId, Width};
    use ir_protocol::{ChaseMode, MemSpanQuery};

    #[test]
    fn lazy_lift_errors_only_fail_a_diff_that_needs_the_instruction() {
        use super::{Coord, DiffConfig, DifferentialReport, ImageContract, ImageDigest, IrEvalMachine,
            LazyElfLifter, MachineTarget, MemoryMap, Placement, ReturnGoal, diff_exec};
        use ir_core::ast::Bits;
        use ir_protocol::{Epoch, PartialState};

        let mut bytes = crate::eval::test_elf::image();
        bytes[0x1000] = 0xc3; // ret
        bytes[0x13ff] = 0xb8; // mov eax,imm32: the immediate is in mapped zero-fill
        bytes[104..112].copy_from_slice(&0x500u64.to_le_bytes()); // executable PT_LOAD p_memsz
        let live_image = ir_image::elf::Executable::load(&bytes, None).expect("live image");
        let live_lifter = LazyElfLifter::new(&live_image);
        let contract = ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: ImageDigest([1; 20]),
            placement: Placement { static_base: 0, runtime_base: live_image.base, mapping_spans: vec![] },
        };
        let mut mem = MemoryMap::default();
        mem.insert(0x7000, 0x4013ffu64.to_le_bytes().to_vec(), true).expect("return slot");
        let initial = PartialState {
            location: Coord { context: 0, addr: 0x401000 - live_image.base }.into(),
            epoch: Epoch(0),
            regs: [(RegId(4), Bits::from_u64(Width::B64, 0x7000)),
                   (RegId(0), Bits::from_u64(Width::B64, 0))].into(),
            mem,
            chase_ends: vec![],
        };
        let cfg = DiffConfig { final_regs: vec![RegId(0)], ..Default::default() };
        let run = |code: &[u8]| {
            let mut changed = bytes.clone();
            changed[0x1000..0x1000 + code.len()].copy_from_slice(code);
            let image = ir_image::elf::Executable::load(&changed, None).expect("replay image");
            let lifter = LazyElfLifter::new(&image);
            let mut live = IrEvalMachine::new(contract.clone(), |at| live_lifter.load(at), initial.clone())
                .expect("live machine");
            let report = diff_exec(&mut live, |state| {
                IrEvalMachine::new(contract.clone(), |at| lifter.load(at), state)
            }, ReturnGoal::Abi, &cfg).expect("diff");
            lifter.finish(report)
        };
        assert!(matches!(run(&[0xc3]), Ok(DifferentialReport::ExactMatch { .. })));
        assert!(matches!(run(&[0xb8, 1, 0, 0, 0, 0xc3]), Ok(DifferentialReport::Mismatch { .. })));
        // Jumping to that same destination without consuming the token is
        // not an ABI return. The failed lift must reach the caller.
        let error = run(&[0xe9, 0xfa, 3, 0, 0]).expect_err("invalid jump destination");
        assert!(error.to_string().contains("ELF decode at 0x4013ff"), "{error}");
        let error = run(&[0x06]).expect_err("invalid first instruction");
        assert!(error.to_string().contains("ELF decode at 0x401000"), "{error}");
    }

    #[test]
    fn lazy_lifter_distinguishes_unmapped_code_from_decode_failure() -> Result<(), String> {
        let mut bytes = crate::eval::test_elf::image();
        bytes[0x1000] = 0x06; // push es: invalid in long mode
        let image = ir_image::elf::Executable::load(&bytes, None)?;
        let lifter = super::LazyElfLifter::new(&image);
        let at = |pc| ir_protocol::Coord { context: 0, addr: pc - image.base };
        assert!(lifter.load(at(0x402000)).is_none());
        assert!(lifter.failure.get().is_none());
        assert!(lifter.load(at(0x401000)).is_none());
        let error = lifter.failure.into_inner().expect("decode failure").to_string();
        assert!(error.contains("ELF decode at 0x401000") && error.contains("invalid"), "{error}");
        Ok(())
    }

    fn chase_query() -> MemSpanQuery {
        MemSpanQuery::PointerChase {
            reg: RegId(7),
            offsets: vec![0],
            mode: ChaseMode::ReadablePrefix,
            node_len: 16,
            width: Width::B64,
            endian: Endian::Little,
            offset: 0,
            len: 16,
        }
    }

    #[test]
    fn validate_diff_span_counts_allows_multi_chase_and_cli_extra_chase() {
        let reg_span = MemSpanQuery::RegRelative {
            reg: RegId(7),
            offset: 0,
            len: 8,
        };
        // Multiple PointerChase queries within total budget remain allowed for SDK callers.
        assert!(validate_diff_span_counts(&[chase_query(), chase_query()], &[]).is_ok());

        // 64 explicit spans plus 1 CLI pointer chase remain allowed.
        let mut cli_max = vec![reg_span.clone(); MAX_DIFF_SPANS];
        cli_max.push(chase_query());
        assert!(validate_diff_span_counts(&cli_max, &[]).is_ok());

        // 65 explicit spans fail.
        let too_many_explicit = vec![reg_span.clone(); MAX_DIFF_SPANS + 1];
        assert!(validate_diff_span_counts(&too_many_explicit, &[]).is_err());

        // 64 explicit spans plus 2 pointer chases fail.
        let mut too_many_total = vec![reg_span; MAX_DIFF_SPANS];
        too_many_total.push(chase_query());
        too_many_total.push(chase_query());
        assert!(validate_diff_span_counts(&too_many_total, &[]).is_err());
    }

    fn header_with_ph(e_phoff: u64, e_phentsize: u16, e_phnum: u16) -> Vec<u8> {
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[32..40].copy_from_slice(&e_phoff.to_le_bytes());
        buf[54..56].copy_from_slice(&e_phentsize.to_le_bytes());
        buf[56..58].copy_from_slice(&e_phnum.to_le_bytes());
        buf
    }

    #[test]
    fn parse_elf64_load_spans_rejects_overflowing_and_oob_phdr_tables() {
        let overflow_phoff = header_with_ph((usize::MAX - 1) as u64, 56, 1);
        assert!(parse_elf64_load_spans(&overflow_phoff).is_err());

        let oob_table = header_with_ph(64, 56, 1);
        assert!(parse_elf64_load_spans(&oob_table).is_err());

        let mut bad_memsz = vec![0u8; 64 + 56];
        bad_memsz[..64].copy_from_slice(&header_with_ph(64, 56, 1));
        bad_memsz[64..68].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        bad_memsz[64 + 32..64 + 40].copy_from_slice(&16u64.to_le_bytes()); // p_filesz
        bad_memsz[64 + 40..64 + 48].copy_from_slice(&8u64.to_le_bytes()); // p_memsz < p_filesz
        assert!(parse_elf64_load_spans(&bad_memsz).is_err());
    }
}
