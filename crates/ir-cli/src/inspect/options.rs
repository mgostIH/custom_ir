use std::{cell::OnceCell, path::PathBuf};

use arch_common::registers::gba::{ARM, THUMB};
use ir_analysis::discover::Limits;
use ir_core::ast::ContextId;

use super::executable::Kind;
use super::{slice_view, specialize_view};
use crate::format::Format;
use crate::image_bytes::{self, RealPath};

pub(super) const USAGE: &str = "\
Inspect guest functions, follow calls and report inferred types and memory effects.
Usage: custom-ir inspect [--dossier] [SOURCE] [OPTIONS]
       custom-ir elf PATH [OPTIONS]    Same as inspect --elf PATH
       custom-ir pe PATH [OPTIONS]     Same as inspect --pe PATH
Example: custom-ir inspect --fixture thumb --format brief --root-only

Choose one source (default: all three built-in fixtures)
  --fixture [arm|thumb|x86]    Inspect one fixture or all three. Select one for an index,
                               export, directional slice or specialization.
  --elf PATH                   Linux x86-64 ELF64. Start at the loaded ELF entry (base + e_entry).
                               If e_entry is zero, the base must be executable to use it.
                               Static dispatch models protected RELRO and bound PLT imports.
  --pe PATH                    Windows x86-64 PE32+ EXE or DLL. Start at the PE entry.
                               If there is no entry, supply --symbol or --entry.
                               Eager imports use fixed synthetic addresses; delay imports do not.
  --base HEX                   Set a 4 KiB-aligned load address for a position-independent ELF
                               (default 0x555555554000) or PE (default preferred base).
                               Moving a PE requires DIR64 relocations.
  --real [PATH]                GBA: a matched cartridge ELF/ROM directory or a raw ROM file.
                               With a pair and no selected roots, use the mapped function at
                               e_entry, else the lowest mapped function. With no functions,
                               try e_entry itself. A file follows the --rom rules below.
  --rom PATH                   Raw GBA ROM at 0x08000000. Select an entry and mode or supply
                               project entries. Code starts at 0x080000c0, except for the
                               initial ARM instruction at 0x08000000. No symbol table.
  --hardware TRACE...          Replay one or more mGBA captures against a matched cartridge.
                               Each mapped first step selects its containing ELF function.
                               Project limits affect the report, not replay or bus correlation.
                               Formats: text, brief, pseudo, dossier. No index build or export.
  --checkout DIR               Use this matched directory with --real or --hardware instead
                               of the configured checkout. Do not combine with a raw file.
  --n64 PATH                   Use the N64 boot inspector. See custom-ir n64 --help for its
                               entry defaults, memory assumptions and supported options.
  -h, --help                   Show this help. After a source flag, -- ends option parsing.

Select roots (repeat --symbol or --entry for multiple functions)
  --symbol NAME                GBA pair: exact ELF function or code label. ELF64 function
                               or PE code export: exact name, then C++ scope suffix, then
                               substring. Use --entry if several addresses match.
  --entry HEX[/ctxN]           Loaded guest address, not a file offset. Include the load base.
                               x86-64: ctx0. GBA: ctx0 ARM, ctx1 Thumb. Use an even PC
                               with a context, or an odd Thumb pointer without a context.
  --arm | --thumb              Require this GBA mode. Paired images infer it from mappings.
                               Raw entries need a flag, a context or the Thumb pointer tag.
  --function NAME              Alias for --symbol only with --slice-to, --slice-from or
                               --specialize. Otherwise --function queries a saved index.
  --max-functions N            Positive discovery limit (default 256; no default function
                               cap when building an index). Up to 4096 blocks per function
                               and 128 indirect targets per site.

Reports and files
  --format text|brief|pseudo|pseudo-json|dossier|ir-json|json|ir
       text (default) reports analysis; brief includes annotated L1 intermediate code.
       pseudo and pseudo-json show pseudocode; dossier emits newline-delimited JSON.
       ir-json gives structured L1. Use json only for directional slices, ir only for
       specialization. --dossier is shorthand for --format dossier.
  --verbose                    Expand brief details or list all modeled callees in pseudocode.
  --summary-only               Brief: keep evidence and function headers, omit L1 blocks.
  --root-only                  Show only root bodies in brief, pseudo, pseudo-json or ir-json.
                               With --index, static discovery also skips non-root bodies.
  --index FILE                 Add matching index evidence to those four formats. For
                               fixtures, select arm or thumb. Does not rebuild the index.
  --emit-ir                    Text without --slice: print L1 instead of inferring types.
                               Add annotated L1 to dossier or a text report with --slice.
                               Brief already includes L1. Not for pseudo, pseudo-json or ir-json.
  --export-ir FILE             Write one canonical root as parseable ir-core text instead
                               of a report. Select one entry, symbol or fixture architecture.
                               Replaces FILE unless using --patch, which needs a new path.
  --overlay PATH               Show names and notes in brief or pseudocode (default: the
                               project's overlay.json if present). Does not change analysis.
  --allow-sha1-mismatch        Accept another image's overlay for display only. Names may
                               be wrong. Not for index builds or IR exports.
  --patch FILE                 Apply a matching patch_set v1 JSON in memory to one explicit
                               entry or symbol. No image writes, index joins or rebuild.
                               Omit --project, --trace, --receipts and --use-index-assumptions.

Analysis view and assumptions
  --view canonical|guided|clean
       canonical (default) uses discovery L1. guided simplifies with inferred facts.
       clean uses ABI and target-specific rewrites. Neither changes the discovery graph.
  --mem2reg                    Promote private stack slots to values. Assumes nonfaulting
                               RAM with no other observers. Implies clean; not with --pseudo-strict.
  --assume-aligned-loads       GBA: omit load alignment traps under a natural alignment
                               assumption. Hardware mode adds a separate static report;
                               replay does not verify alignment.
  --assume-default-mxcsr       ELF/PE: at modeled SSE operations assume exceptions masked,
                               DAZ/FTZ off and reserved bits clear. Rounding and flags vary.
  --use-index-assumptions      ELF/PE: use the MXCSR policy from --index instead of setting
                               --assume-default-mxcsr. Otherwise the policies must match.

Pseudocode (pseudo or pseudo-json)
  --pseudo-strict              Preserve the selected L1 statements and control flow.
  --smt-prune                  Try to prove dead branches and constants. Disabled with declared
                               bodies. Skips functions over 256 blocks or 4096 instructions.
  --receipts DIR               Annotate original calls with checked v5 receipt evidence
                               for ELF, PE or paired GBA. For bindings see why --l3-projection.
                               Neither --smt-prune nor --receipts supports --pseudo-strict.
  --trace FILE                 Show runtime observations from a matching trace, not all
                               possible executions. Also accepted for saved index queries.

Focus one root with --format pseudo (flat blocks, not specialization)
  --around-pc HEX[/ctxN]       Show blocks around a guest PC, or use --blocks instead.
  --blocks bbN,bbM,...         Select decimal L1 block IDs (bb prefix optional).
  --radius-blocks N            Graph distance from PC or slice seeds (0 = seeds only).
                               Default: 2 for --around-pc, unrestricted for a slice.
  --limit-blocks N             Positive block cap. Alone, start at the entry block.
                               Pseudo slices default to 24 blocks if neither limit is set.

Slices
  --slice SEED                 Mark dependencies in text, brief or dossier. Repeat for more
                               seeds: return, reg:NAME, reg:ID, mmio (GBA), site:bN:I or
                               site:bN:term. bbN also works. Reads trace forward, writes back.
  --slice-only                 Brief with --slice: print a non-executable excerpt. No matching
                               sites means no L1 blocks. Not with --summary-only.
  --slice-to SPEC              What can affect this value or event? Trace backward.
  --slice-from SPEC            What can it affect? Trace forward. Choose one direction,
                               one static root and --format text, json or pseudo.
  --strict-flat-memory         Slice without assuming ABI-private stack locals.
  --full-memory                Include precise faults in the slice memory contract.
       SPEC: return | indirect[@0xPC] | store[@0xPC] | pc:0xPC | reg:NAME
             site:bbN:I | site:bbN:term | val:%N
       Use decimal IDs and zero-based instruction indices. PC selectors need 0x.
       For a raw ROM, --symbol can name a project entry for these slices or specialization.
       Backward return includes ABI results; reg selects a register at returns backward
       or at entry forward. indirect selects jump or call targets. An index can check
       image identity but does not supply dependencies.

Specialize one canonical static root (--format text, ir, pseudo or ir-json)
  --specialize [REG=VAL]       Propagate constants and emit verified residual L1. Repeat to
                               bind more entry registers. VAL is unsigned decimal or 0xHEX.
  --include-initial-data       ELF/PE: assume initial writable image bytes at entry too.
  --closed-image               Assume flat byte RAM, inputs that do not change memory,
                               fault-free unobserved immutable reads and exact local calls.
                               Not with --project.
  --inline-leaves              ELF/PE with --closed-image: inline eligible leaf functions.
                               Assumes 4 KiB private below entry SP, disjoint from the image.
  --probe                      Replace expressions only after proving the proposed identities.
  --saturate                   Apply algebraic rewrites and --probe.

Index builds and saved queries
  Index builds use canonical L1 without display or slice options. They start at selected
  roots or known function starts, plus project entries. ELF uses executable symbols, entry,
  exports, constructors and unwind records. PE uses entry, exception records, callbacks
  and code exports. An unrestricted PE build can discover additional virtual methods;
  setting --max-functions disables that pass.
  --index-sat-indirect         Try bounded SAT on unresolved local transfers. Requires a
                               complete projection; results can include infeasible targets.
  --index-import-callbacks     ELF/PE: recover unnamed callback targets passed to curated
                               authenticated imports (SysV qsort/pthread_create; Win64
                               user32.dll!EnumWindows/kernel32.dll!CreateThread) in one
                               bounded secondary partition (default off; adds non-exhaustive
                               import-callback notes and opens whole-image coverage).
  --index-exports              ELF/PE: save export summaries and dispatch tables for --link.
                               Export names alone are recorded by default.
  --link NAME=INDEX            Repeat to bind imports to summaries built with --index-exports.
                               PE matches DLL NAME and symbol or ordinal. ELF matches the
                               symbol in one library; NAME is a label.
  --observed-vptr-stability    ELF/PE: assume installed virtual table pointers survive imports
                               and pinned non-cleanup virtual calls (slot zero only on secondary
                               subobjects). This supports candidates, not an exhaustive list.
  With an explicit live image, --root-only and no offline query, --query-index acts as --index.
  For saved queries that need image bytes, use custom-ir query instead.\n";



#[derive(Clone, Copy, Default)]
pub(crate) enum View {
    #[default]
    Canonical,
    Guided,
    Clean { private_stack: bool },
}

impl View {
    pub(crate) fn resolve(selected: Option<Self>, mem2reg: bool, strict: bool) -> Result<Self, String> {
        if !mem2reg { return Ok(selected.unwrap_or_default()); }
        if strict { return Err("--mem2reg cannot be combined with --pseudo-strict".into()); }
        if matches!(selected, Some(Self::Canonical | Self::Guided)) {
            return Err("--mem2reg requires --view clean (or omit --view)".into());
        }
        Ok(Self::Clean { private_stack: true })
    }

    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        match text {
            "canonical" => Ok(Self::Canonical),
            "guided" => Ok(Self::Guided),
            "clean" => Ok(Self::Clean { private_stack: false }),
            other => Err(format!("unknown L1 view {other:?}; expected canonical, guided or clean")),
        }
    }
}

#[derive(Default)]
pub(crate) struct Options {
    pub format: Format,
    pub pseudo_strict: bool,
    pub smt_prune: bool,
    pub receipts: Option<PathBuf>,
    pub overlay: crate::overlay::Options,
    pub trace_path: Option<String>,
    pub trace_classes: std::collections::BTreeMap<u64, String>,
    pub verbose: bool,
    pub around_pc: Option<ir_index::overlay::PcSelector>,
    pub window_blocks: Option<std::collections::BTreeSet<usize>>,
    pub window_radius: Option<usize>,
    pub window_limit: Option<usize>,
    pub view: View,
    pub symbols: Vec<String>,
    pub entries: Vec<ir_index::GuestSite>,
    pub mode: Option<ContextId>,
    pub limits: Limits,
    pub assume_aligned_loads: bool,
    pub assume_default_mxcsr: bool,
    pub use_index_assumptions: bool,
    pub emit_ir: bool,
    pub export_ir: Option<PathBuf>,
    pub pinned_export_ir: std::sync::Mutex<Option<ir_core::io::PinnedOutput>>,
    pub slices: Vec<String>,
    pub direction_slice: Option<slice_view::Query>,
    pub specialize: specialize_view::Query,
    pub slice_only: bool,
    pub summary_only: bool,
    pub root_only: bool,
    pub index: ir_index::driver::IndexOptions,
    pub index_sat_indirect: bool,
    pub index_import_callbacks: bool,
    pub observed_vptr_stability: bool,
    pub workspace_premises: Option<std::collections::BTreeSet<ir_workbench::workspace::refresh::AcceptedPremise>>,
    pub index_file: Option<PathBuf>,
    pub patch_file: Option<PathBuf>,
    pub export_exclusive: bool,
    pub project: Option<ir_analysis::project::Project>,
    /// Canonical project path captured when `project` was loaded, so symlink swaps
    /// cannot redirect digest or `--profile-out` guards onto another checkout.
    pub project_loaded_path: Option<PathBuf>,
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    pub project_loaded_dir: Option<(std::fs::File, bool, std::ffi::OsString)>,
    pub sidecar: Option<ir_index::overlay::Overlay>,
    pub trace: Option<ir_index::trace::Trace>,
    /// Built after image validation, shared by independent reports for that image.
    pub(super) declared: OnceCell<Result<super::Declarations, String>>,
    /// Explicit GBA cartridge image directory for `--real` or `--hardware`.
    pub checkout: Option<PathBuf>,
    /// Alternate load address of an `--elf` or `--pe` executable.
    pub base: Option<u64>,
    /// Input path of an `--elf` or `--pe` executable (read on demand by opt-in passes).
    pub image_path: Option<PathBuf>,
    /// `--index-exports`: record export summaries in the index.
    pub index_exports: bool,
    /// `--link NAME=INDEX`, in order.
    pub links: Vec<(String, PathBuf)>,
}

impl Options {
    pub(super) fn loaded_project_path(&self) -> Option<PathBuf> {
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
        if let Some((dir_fd, is_dir, manifest_name)) = self.project_loaded_dir.as_ref() {
            use std::os::fd::AsRawFd;
            let base = PathBuf::from(format!("/proc/self/fd/{}", dir_fd.as_raw_fd()));
            return Some(if *is_dir { base } else { base.join(manifest_name) });
        }
        self.project_loaded_path.clone().or_else(|| self.index.project.clone())
    }

    pub(super) fn bind(&mut self, identity: ir_workbench::workspace::Identity<'_>) -> Result<(), String> {
        self.bind_with_trace_base(identity, None)
    }

    pub(super) fn bind_with_trace_base(
        &mut self,
        identity: ir_workbench::workspace::Identity<'_>,
        trace_base: Option<u64>,
    ) -> Result<(), String> {
        let dir = self.index.project.as_deref();
        if self.overlay.allow_mismatch && (self.index.index_out.is_some() || self.export_ir.is_some()) {
            return Err("--allow-sha1-mismatch is for presentation only; omit it when building an index or exporting IR".into());
        }
        let loaded_path = dir
            .map(|path| std::fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display())))
            .transpose()?;
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
        let loaded_dir = loaded_path
            .as_deref()
            .map(|canon| -> Result<(std::fs::File, bool, std::ffi::OsString), String> {
                use std::os::unix::fs::OpenOptionsExt;
                #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
                const O_DIRECTORY_NOFOLLOW_CLOEXEC: i32 = 0o200000 | 0o400000 | 0o2000000;
                #[cfg(target_arch = "aarch64")]
                const O_DIRECTORY_NOFOLLOW_CLOEXEC: i32 = 0o40000 | 0o100000 | 0o2000000;
                let (root_dir, is_dir, manifest_name) = if canon.is_dir() {
                    (canon, true, std::ffi::OsString::from("manifest.json"))
                } else {
                    let root = canon
                        .parent()
                        .filter(|p| !p.as_os_str().is_empty())
                        .unwrap_or_else(|| std::path::Path::new("."));
                    let name = canon
                        .file_name()
                        .ok_or_else(|| format!("{}: expected project manifest filename", canon.display()))?;
                    (root, false, name.to_os_string())
                };
                let dir_fd = std::fs::OpenOptions::new()
                    .read(true)
                    .custom_flags(O_DIRECTORY_NOFOLLOW_CLOEXEC)
                    .open(root_dir)
                    .map_err(|e| format!("{}: {e}", root_dir.display()))?;
                Ok((dir_fd, is_dir, manifest_name))
            })
            .transpose()?;
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
        let load_target = loaded_dir.as_ref().map(|(dir_fd, is_dir, manifest_name)| {
            use std::os::fd::AsRawFd;
            let base = PathBuf::from(format!("/proc/self/fd/{}", dir_fd.as_raw_fd()));
            if *is_dir { base } else { base.join(manifest_name) }
        });
        #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
        let load_target = loaded_path.clone();
        self.project = load_target
            .as_deref()
            .map(|path| {
                if self.index.index_out.is_some() {
                    identity.load_static_project(path)
                } else {
                    identity.load_project(path)
                }
            })
            .transpose()?;
        self.project_loaded_path = loaded_path;
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
        {
            self.project_loaded_dir = loaded_dir;
        }
        if let Some(project) = self.project.as_ref() {
            let check_pin = |role: &str, pin: &std::sync::Mutex<Option<ir_core::io::PinnedOutput>>| -> Result<(), String> {
                let guard = pin.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(pinned) = guard.as_ref() {
                    for (_, link_path) in &project.linked_libraries {
                        if pinned.aliases_path(link_path) {
                            return Err(format!(
                                "{role} and project linked library must not alias the same file ({})",
                                link_path.display()
                            ));
                        }
                    }
                }
                Ok(())
            };
            check_pin("--export-ir", &self.pinned_export_ir)?;
            check_pin("--index-out", &self.index.pinned_index_out)?;
            check_pin("--profile-out", &self.index.pinned_profile_out)?;
        }
        self.declared.take();
        self.trace = self.trace_path.as_deref().map(|path| identity.trace(path.as_ref(), trace_base)).transpose()?;
        if self.index.index_out.is_none() || self.overlay.path.is_some() || self.overlay.allow_mismatch {
            self.sidecar = self.overlay.load(dir, Some(identity))?;
        }
        Ok(())
    }

    pub(crate) fn bound(format: Format, assume_default_mxcsr: bool, assume_aligned_loads: bool) -> Self {
        Self { format, assume_default_mxcsr, assume_aligned_loads, root_only: true, ..Self::default() }
    }

    pub fn queries_elf(&self) -> bool {
        !self.symbols.is_empty() || !self.entries.is_empty() || self.mode.is_some()
    }

    pub fn directional_or_specialized(&self) -> bool {
        self.direction_slice.is_some() || self.specialize.enabled()
    }
}

pub(super) enum Source {
    Fixture(Option<String>),
    Real(RealPath),
    Rom(PathBuf),
    Executable(Kind, PathBuf),
    Hardware { traces: Vec<PathBuf> },
    Help,
}

/// Singletons are checked before consuming their values. Only inspection
/// accepts multiple named or addressed roots; N64 selects one boot entry.
#[derive(Default)]
pub(crate) struct UniqueOptions(std::collections::BTreeSet<String>);

impl UniqueOptions {
    pub(crate) fn check(&mut self, flag: &str, multiple_roots: bool) -> Result<(), String> {
        if !flag.starts_with("--") || matches!(flag, "--slice" | "--specialize" | "--link" | "--immutable-boot-rodata")
            || multiple_roots && matches!(flag, "--entry" | "--symbol") { return Ok(()); }
        let key = if flag == "--dossier" { "--format" } else { flag };
        if !self.0.insert(key.to_owned()) {
            if key == "--format" { return Err("conflicting --format/--dossier options; specify only once".into()); }
            return Err(format!("specify {flag} only once"));
        }
        Ok(())
    }
}

impl Options {
    pub(super) fn validate_x86_mode(&self, flag: &str) -> Result<(), String> {
        if self.mode.is_some() || self.assume_aligned_loads {
            return Err(format!("{flag} selects x86-64; omit --arm, --thumb and --assume-aligned-loads"));
        }
        Ok(())
    }
}

pub(crate) fn parse_blocks(raw: &str) -> Result<std::collections::BTreeSet<usize>, String> {
    let mut blocks = std::collections::BTreeSet::new();
    for part in raw.split(',') {
        let trimmed = part.trim();
        let digits = trimmed.strip_prefix("bb").unwrap_or(trimmed);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid block ID {trimmed:?} in --blocks; expected bbN,bbM,..."));
        }
        let id = digits.parse::<usize>()
            .map_err(|_| format!("block ID {trimmed:?} out of range"))?;
        blocks.insert(id);
    }
    if blocks.is_empty() {
        return Err("--blocks requires at least one block ID".into());
    }
    Ok(blocks)
}

pub(crate) fn parse_window_limit(raw: &str) -> Result<usize, String> {
    raw.parse::<usize>().ok().filter(|&n| n != 0)
        .ok_or_else(|| format!("invalid --limit-blocks {raw:?}; expected a positive integer"))
}

pub(crate) fn parse_window_radius(raw: &str) -> Result<usize, String> {
    raw.parse::<usize>()
        .map_err(|_| format!("invalid --radius-blocks {raw:?}; expected a non-negative integer"))
}

pub(super) fn parse(args: impl Iterator<Item = String>, mut options: Options) -> Result<(Source, Options), String> {
    let mut entries = Vec::new();
    let mut source = None;
    let mut positional = Vec::new();
    let mut unique = UniqueOptions::default();
    let mut view = None;
    let mut mem2reg = false;
    let (mut strict_flat_memory, mut full_memory) = (false, false);
    let mut args = args.peekable();
    while let Some(arg) = args.next() {
        if arg == "--help" || arg == "-h" {
            return Ok((Source::Help, Options::default()));
        }
        unique.check(&arg, true)?;
        let mut value = || {
            if args.peek().is_none_or(|next| !image_bytes::is_value(next)) {
                return Err(format!("{arg} requires a value"));
            }
            Ok(args.next().expect("peeked argument"))
        };
        match arg.as_str() {
            "--fixture" | "--real" | "--rom" | "--elf" | "--pe" | "--hardware" => {
                if source.replace(arg).is_some() {
                    return Err("choose one inspection source: --fixture, --real, --rom, --elf, --pe or --hardware".into());
                }
            }
            "--base" => {
                let raw = value()?;
                let hex = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")).unwrap_or(&raw);
                let base = u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hexadecimal load base {raw:?} for --base; expected a 4 KiB-aligned address such as 0x400000"))?;
                options.base = Some(base);
            }
            "--format" | "--dossier" => {
                let selected = if arg == "--dossier" { Format::Dossier } else {
                    let name = value()?;
                    Format::parse(&name).ok_or_else(|| format!("unknown output format {name:?}; expected text, brief, pseudo, pseudo-json, dossier, ir-json, json or ir"))?
                };
                options.format = selected;
            }
            "--verbose" => options.verbose = true,
            "--around-pc" => {
                let raw = value()?;
                options.around_pc = Some(ir_index::overlay::PcSelector::parse(&raw)
                    .ok_or_else(|| format!("invalid hexadecimal --around-pc {raw:?}; expected a guest PC such as 0x401000 or 0x08000100/ctx1"))?);
            }
            "--blocks" => {
                options.window_blocks = Some(parse_blocks(&value()?)?);
            }
            "--radius-blocks" => {
                options.window_radius = Some(parse_window_radius(&value()?)?);
            }
            "--limit-blocks" => {
                options.window_limit = Some(parse_window_limit(&value()?)?);
            }
            "--pseudo-strict" => options.pseudo_strict = true,
            "--smt-prune" => options.smt_prune = true,
            "--receipts" => options.receipts = Some(PathBuf::from(value()?)),
            "--closed-image" => options.specialize.closed_image = true,
            "--inline-leaves" => options.specialize.inline_leaves = true,
            "--probe" => options.specialize.probe = true,
            "--saturate" => options.specialize.saturate = true,
            "--view" => view = Some(View::parse(&value()?)?),
            "--mem2reg" => mem2reg = true,
            "--strict-flat-memory" => strict_flat_memory = true,
            "--full-memory" => full_memory = true,
            "--symbol" => options.symbols.push(value()?),
            "--entry" => {
                let raw = value()?;
                entries.push(ir_index::overlay::PcSelector::parse(&raw).ok_or_else(|| format!("invalid hexadecimal entry {raw:?}; expected --entry HEX[/ctxN] in guest addresses"))?);
            }
            "--arm" | "--thumb" => {
                let mode = if arg == "--arm" { ARM } else { THUMB };
                if options.mode.replace(mode).is_some_and(|old| old != mode) {
                    return Err("--arm and --thumb are mutually exclusive".into());
                }
            }
            "--max-functions" => {
                let raw = value()?;
                options.limits.max_functions = raw.parse::<usize>().ok().filter(|&n| n != 0)
                    .ok_or_else(|| format!("invalid --max-functions {raw:?}; expected a positive integer"))?;
            }
            "--assume-aligned-loads" => options.assume_aligned_loads = true,
            "--assume-default-mxcsr" => options.assume_default_mxcsr = true,
            "--use-index-assumptions" => options.use_index_assumptions = true,
            "--index-sat-indirect" => options.index_sat_indirect = true,
            "--index-import-callbacks" => options.index_import_callbacks = true,
            "--observed-vptr-stability" => options.observed_vptr_stability = true,
            "--index-exports" => options.index_exports = true,
            "--link" => {
                let raw = value()?;
                let (name, path) = raw.split_once('=').filter(|(name, path)| !name.is_empty() && !path.is_empty())
                    .ok_or_else(|| format!("--link {raw:?}: expected NAME=INDEX"))?;
                options.links.push((name.to_owned(), path.into()));
            }
            "--index" => options.index_file = Some(value()?.into()),
            "--patch" => options.patch_file = Some(value()?.into()),
            "--checkout" => options.checkout = Some(image_bytes::checkout_path(&mut args)?.into()),
            "--emit-ir" => options.emit_ir = true,
            "--export-ir" => options.export_ir = Some(value()?.into()),
            "--slice" => options.slices.push(value()?),
            "--slice-to" | "--slice-from" => {
                if options.direction_slice.is_some() { return Err("specify only one --slice-to or --slice-from".into()); }
                let direction = if arg == "--slice-to" { slice_view::Direction::Backward } else { slice_view::Direction::Forward };
                options.direction_slice = Some(slice_view::Query::new(direction, value()?)?);
            }
            "--specialize" => {
                options.specialize.requested = true;
                if args.peek().is_some_and(|s| !s.starts_with("--") && s.contains('=')) {
                    options.specialize.add(&args.next().expect("peeked binding"))?;
                }
            }
            "--include-initial-data" => options.specialize.include_initial_data = true,
            "--slice-only" => options.slice_only = true,
            "--summary-only" => options.summary_only = true,
            "--root-only" => options.root_only = true,
            "--" if source.is_some() => {
                positional.extend(args);
                break;
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option {arg:?}\n{USAGE}")),
            _ if source.is_some() => positional.push(arg),
            _ => return Err(format!("unexpected argument {arg:?}\n{USAGE}")),
        }
    }
    if options.index_sat_indirect && options.index.index_out.is_none() {
        return Err("--index-sat-indirect requires --index-all/--index-out".into());
    }
    if options.index_import_callbacks && (options.index.index_out.is_none() || !matches!(source.as_deref(), Some("--elf" | "--pe"))) {
        return Err("--index-import-callbacks requires --elf or --pe with --index-all --index-out FILE".into());
    }
    if options.slice_only && (options.format != Format::Brief || options.slices.is_empty()) {
        return Err("--slice-only requires --format brief and an explicit --slice".into());
    }
    if options.summary_only && options.slice_only {
        return Err("--summary-only and --slice-only are mutually exclusive".into());
    }
    if options.summary_only && options.format != Format::Brief {
        return Err("--summary-only requires --format brief".into());
    }
    let presentation = options.format == Format::Brief || options.format.is_pseudo_family();
    if let Some(slice) = &mut options.direction_slice {
        if mem2reg && (strict_flat_memory || full_memory) {
            return Err("--mem2reg requires private stack locals and normal memory".into());
        }
        slice.strict_flat_memory = strict_flat_memory;
        slice.full_memory = full_memory;
    } else if strict_flat_memory || full_memory {
        return Err("--strict-flat-memory and --full-memory require --slice-to or --slice-from".into());
    }
    let directional = options.direction_slice.is_some();
    let special = options.specialize.enabled();
    validate_analysis_formats(options.format, directional, &options.specialize, options.index.index_out.is_some(), options.pseudo_strict)?;
    let has_window = options.around_pc.is_some() || options.window_blocks.is_some() || options.window_limit.is_some();
    if options.around_pc.is_some() && options.window_blocks.is_some() {
        return Err("--around-pc and --blocks are mutually exclusive".into());
    }
    if (has_window || options.window_radius.is_some())
        && options.format != Format::Pseudo
        && source.as_deref() != Some("--help")
    {
        return Err("--around-pc, --blocks, --radius-blocks, and --limit-blocks require --format pseudo".into());
    }
    if has_window && (special || options.index.index_out.is_some()) {
        return Err("--around-pc, --blocks, and --limit-blocks cannot be combined with --specialize or indexing".into());
    }
    if (options.around_pc.is_some() || options.window_blocks.is_some()) && directional {
        return Err("--around-pc and --blocks cannot be combined with --slice-to/--slice-from".into());
    }
    if options.window_radius.is_some() && options.around_pc.is_none() && !directional {
        return Err("--radius-blocks requires --around-pc, --slice-to, or --slice-from".into());
    }
    if options.directional_or_specialized() && (options.export_ir.is_some() || !options.slices.is_empty()
        || directional && options.smt_prune || options.trace_path.is_some()
        || options.overlay.path.is_some() || options.overlay.allow_mismatch
        || directional && (options.emit_ir || (options.verbose && options.format != Format::Pseudo))
        || special && options.index_file.is_some())
    {
        return Err("directional slicing and specialization require a separate inspection: omit --export-ir, --slice, --trace and overlay flags; for slices also omit --emit-ir and --smt-prune, and use --verbose only with pseudo; for specialization omit --index".into());
    }
    let live_export = presentation || options.format == Format::IrJson;
    if options.root_only && (!(live_export || options.directional_or_specialized()) || options.index.index_out.is_some()) {
        return Err("--root-only requires live inspection with --format brief, pseudo, pseudo-json or ir-json, a directional slice or specialization".into());
    }
    if options.verbose && !presentation && source.as_deref() != Some("--help") {
        return Err("--verbose requires --format brief, pseudo or pseudo-json".into());
    }
    if options.pseudo_strict && !options.format.is_pseudo_family() {
        return Err("--pseudo-strict requires --format pseudo or pseudo-json".into());
    }
    if options.smt_prune && (!options.format.is_pseudo_family() || options.pseudo_strict || options.index.index_out.is_some()) {
        return Err("--smt-prune requires --format pseudo or pseudo-json without --pseudo-strict or indexing".into());
    }
    if options.receipts.is_some() && (!options.format.is_pseudo_family() || options.pseudo_strict || options.index.index_out.is_some() || options.export_ir.is_some()) {
        return Err("--receipts requires --format pseudo or pseudo-json without --pseudo-strict, indexing, or --export-ir".into());
    }
    if options.trace_path.is_some() && (!options.format.is_pseudo_family() || options.export_ir.is_some()) {
        return Err("--trace requires --format pseudo or pseudo-json without --export-ir, or a saved query with --query-index".into());
    }
    if options.format.is_pseudo_family() && (options.emit_ir || !options.slices.is_empty()) {
        return Err("--format pseudo/pseudo-json does not take --emit-ir or --slice".into());
    }
    if options.format == Format::IrJson && (options.emit_ir || !options.slices.is_empty()) {
        return Err("--format ir-json does not take --emit-ir or --slice".into());
    }
    if options.index_file.is_some() {
        if options.index.index_out.is_some() {
            return Err("--index cannot be combined with --index-all/--index-out".into());
        }
        if source.as_deref() == Some("--help") {
            return Err("--index requires live inspection; not available with --help".into());
        }
        if !(live_export || directional) {
            return Err("--index requires --format brief, pseudo, pseudo-json or ir-json, or a directional slice".into());
        }
    }
    options.view = View::resolve(view, mem2reg, options.pseudo_strict)?;
    if special && !matches!(options.view, View::Canonical) {
        return Err("--specialize requires --view canonical".into());
    }
    let has_queries = !options.symbols.is_empty() || !entries.is_empty();
    let executable = matches!(source.as_deref(), Some("--elf" | "--pe"));
    if options.specialize.inline_leaves && !executable {
        return Err("--inline-leaves requires ELF or PE specialization".into());
    }
    if options.specialize.include_initial_data && !executable {
        return Err("--include-initial-data requires ELF or PE specialization".into());
    }
    if options.base.is_some() && !executable {
        return Err("--base places an --elf or --pe executable".into());
    }
    if options.assume_default_mxcsr && !executable && source.as_deref() != Some("--help") {
        return Err("--assume-default-mxcsr requires --elf or --pe".into());
    }
    if options.use_index_assumptions && source.as_deref() != Some("--help") {
        if !executable {
            return Err("--use-index-assumptions requires --elf or --pe".into());
        }
        if options.index_file.is_none() || options.index.index_out.is_some() {
            return Err("--use-index-assumptions requires --index FILE (not --index-all)".into());
        }
        if options.assume_default_mxcsr {
            return Err("--use-index-assumptions and --assume-default-mxcsr are mutually exclusive".into());
        }
    }
    if (options.index_exports || !options.links.is_empty()) && !executable {
        return Err("--index-exports and --link require --elf or --pe with --index-all --index-out FILE".into());
    }
    if options.observed_vptr_stability && (!executable || options.index.index_out.is_none()) {
        return Err("--observed-vptr-stability requires ELF or PE and --index-all/--index-out".into());
    }
    if options.index_exports && options.index.index_out.is_none() {
        return Err("--index-exports requires --index-all --index-out FILE; use it when building the library index for --link".into());
    }
    let abi = match source.as_deref() {
        Some("--elf") => &arch_common::abi::SYSV,
        Some("--pe") => &arch_common::abi::WIN64,
        _ => &arch_common::abi::AAPCS,
    };
    for mut entry in entries {
        if !executable && u32::try_from(entry.pc).is_err() { return Err("a GBA --entry is a 32-bit address".into()); }
        if !executable && entry.pc & 1 != 0 && options.mode == Some(ARM) {
            return Err(format!("Thumb tag conflicts with --arm for --entry {entry}"));
        }
        if !executable && let Some(mode) = options.mode {
            if entry.context.is_some_and(|ctx| ctx != mode.0) {
                return Err(format!("invalid or conflicting instruction context for --entry {entry}"));
            }
            if entry.pc & 1 == 0 { entry.context = Some(mode.0); }
        }
        options.entries.push(ir_index::GuestSite::resolve(abi, entry)?);
    }
    let mut values = positional.into_iter();
    let source = match source.as_deref() {
        Some("--help") => Source::Help,
        None | Some("--fixture") => {
            if has_queries {
                return Err("--symbol and --entry select roots only in --real, --rom, --elf or --pe mode".into());
            }
            let mut fixture = values.next();
            if let Some(mode) = options.mode {
                let required = if mode == ARM { "arm" } else { "thumb" };
                if fixture.as_deref().is_some_and(|found| found != required) {
                    return Err(format!("--{required} conflicts with the selected fixture architecture"));
                }
                fixture.get_or_insert_with(|| required.to_owned());
            }
            if options.directional_or_specialized() && fixture.is_none() {
                return Err("select one fixture architecture for directional slicing or specialization: --fixture arm, --fixture thumb or --fixture x86".into());
            }
            if options.assume_aligned_loads && fixture.as_deref() == Some("x86") {
                return Err("--assume-aligned-loads is a GBA/N64 contract, not available for the x86 fixture".into());
            }
            if options.index_file.is_some() && !matches!(fixture.as_deref(), Some("arm" | "thumb")) {
                return Err("--index requires one GBA fixture (--fixture arm|thumb)".into());
            }
            Source::Fixture(fixture)
        }
        Some("--real") => {
            if options.directional_or_specialized() && !has_queries && options.index.project.is_none() {
                return Err("with --real, select one root for slicing or specialization: --symbol NAME for a matched pair, or --entry HEX with a mode for a raw ROM".into());
            }
            if options.mode.is_some() && !has_queries {
                return Err("--arm or --thumb with --real requires --entry or --symbol".into());
            }
            let direct = values.next().map(|path| image_bytes::nonempty_path("--real", path)).transpose()?;
            Source::Real(RealPath::new(direct.map(PathBuf::from), options.checkout.take())?)
        }
        Some("--rom") => {
            if !options.symbols.is_empty() && !(options.index.project.is_some() && options.directional_or_specialized()) {
                return Err(super::rom::RAW_ROM_SYMBOL.into());
            }
            if (options.entries.is_empty() || options.mode.is_none() && options.entries.iter().any(|s| s.selector().context.is_none())) && options.index.project.is_none() {
                return Err("--rom requires an absolute --entry HEX and an explicit mode (--arm, --thumb, /ctx0 or /ctx1), an odd Thumb pointer, or --project DIR with entries".into());
            }
            Source::Rom(values.next().map(PathBuf::from).ok_or_else(|| "--rom requires a path".to_owned())?)
        }
        Some(flag @ ("--elf" | "--pe")) => {
            options.validate_x86_mode(flag)?;
            let path = values.next().map(PathBuf::from).ok_or_else(|| format!("{flag} requires a path"))?;
            options.image_path = Some(path.clone());
            Source::Executable(if flag == "--elf" { Kind::Elf } else { Kind::Pe }, path)
        }
        Some("--hardware") => {
            if options.directional_or_specialized() {
                return Err("directional slicing and specialization require static inspection".into());
            }
            let traces: Vec<_> = values.by_ref().map(PathBuf::from).collect();
            if traces.is_empty() { return Err("--hardware requires at least one mGBA capture: custom-ir inspect [--dossier] --hardware TRACE... [--checkout DIR]".into()); }
            if has_queries || options.mode.is_some() {
                return Err("--hardware uses trace entry roots and ELF mapping modes; use --real for --symbol, --entry, --arm or --thumb".into());
            }
            Source::Hardware { traces }
        }
        _ => unreachable!("recognized source option"),
    };
    if let Some(extra) = values.next() {
        return Err(format!("unexpected argument {extra:?}\n{USAGE}"));
    }
    if options.export_ir.is_some() && !matches!(options.view, View::Canonical) {
        return Err("--export-ir requires --view canonical; standalone IR cannot encode view assumptions".into());
    }
    if options.export_ir.is_some() && options.assume_default_mxcsr {
        return Err("--export-ir cannot encode the --assume-default-mxcsr analysis contract".into());
    }
    if options.export_ir.is_some() && (options.emit_ir || options.assume_aligned_loads || options.format != Format::Text || !options.slices.is_empty()
        || options.index.index_out.is_some() || match &source {
            Source::Real(_) | Source::Rom(_) | Source::Executable(..) => options.entries.len() + options.symbols.len() != 1,
            Source::Fixture(mode) => mode.is_none(),
            Source::Hardware { .. } | Source::Help => true,
        }) {
        return Err("--export-ir requires one --entry, one --symbol or one fixture architecture; use --format text without --emit-ir, --slice, --assume-aligned-loads or index building".into());
    }
    if options.checkout.is_some() && !matches!(source, Source::Hardware { .. }) {
        return Err("--checkout selects the cartridge image directory for --real or --hardware".into());
    }
    Ok((source, options))
}

pub(crate) fn validate_analysis_formats(format: Format, directional: bool, specialize: &specialize_view::Query,
    indexing: bool, strict: bool,
) -> Result<(), String> {
    if specialize.include_initial_data && !specialize.enabled() {
        return Err("--include-initial-data requires --specialize".into());
    }
    if specialize.inline_leaves && !specialize.closed_image {
        return Err("--inline-leaves requires --closed-image".into());
    }
    if specialize.probe && !specialize.enabled() { return Err("--probe requires --specialize".into()); }
    if (specialize.closed_image || specialize.saturate) && !specialize.enabled() {
        return Err("--closed-image and --saturate each require --specialize".into());
    }
    if directional && specialize.enabled() {
        return Err("--slice-to/--slice-from and --specialize are mutually exclusive".into());
    }
    if (directional || specialize.enabled()) && indexing || directional && strict {
        return Err("directional slicing and specialization cannot be combined with index building; slicing excludes --pseudo-strict".into());
    }
    if directional && !matches!(format, Format::Text | Format::Json | Format::Pseudo) || !directional && format == Format::Json {
        return Err("directional slicing takes --format text, json or pseudo; json requires --slice-to or --slice-from".into());
    }
    if specialize.enabled() && !matches!(format, Format::Text | Format::Ir | Format::Pseudo | Format::IrJson)
        || !specialize.enabled() && format == Format::Ir
    {
        return Err("specialization takes --format text, ir, pseudo or ir-json; ir requires --specialize".into());
    }
    Ok(())
}
