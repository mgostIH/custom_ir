use std::{cell::OnceCell, path::PathBuf};

use arch_common::registers::gba::{ARM, THUMB};
use ir_analysis::discover::Limits;
use ir_core::ast::ContextId;

use super::executable::Kind;
use super::{slice_view, specialize_view};
use crate::format::Format;
use crate::image_bytes::{self, RealPath};

pub(super) const USAGE: &str = "custom-ir inspect [--dossier] [--fixture [arm|thumb|x86] | --real [PATH] | --rom PATH | --elf PATH | --pe PATH | --n64 PATH | --hardware TRACE...]
  --help                        Print this help; -- ends option parsing after a source selector
  --checkout DIR                Matched GBA cartridge ELF/ROM directory for --real/--hardware
  --real [DIR]                  Select an ELF symbol or entry; otherwise inspect the ELF entry function
                                or the first mapped function if the entry has no function symbol
  --elf PATH                    A Linux x86-64 ELF64 executable (also: custom-ir elf PATH ...): executable segments
                                decodable; read-only segments and known RELRO bytes on loader-protected pages immutable;
                                PLT slots modeled as bound, each strong import given its own address above the image
  --pe PATH                     A Windows x86-64 PE32+ EXE or DLL (also: custom-ir pe PATH ...):
                                roots from the exception table, entry, exports and callbacks;
                                imports bound to distinct external addresses in immutable IAT slots;
                                unrestricted whole-image indexes also report corroborated leaf-vtable entries
  --base HEX                    Load base of a position-independent ELF (default 0x555555554000)
                                or a relocatable PE (default: its preferred image base)
  --assume-default-mxcsr         ELF/PE only: assume exception masks set, DAZ/FTZ off and reserved MXCSR
                                bits clear at each modeled SSE instruction; RC and flags stay dynamic
  --use-index-assumptions        ELF/PE with --index: explicitly adopt the matched index's MXCSR policy
                                (mutually exclusive with --assume-default-mxcsr; never silent)
  --index-exports               ELF/PE: add summaries and dispatch tables for --link
                                (export names are indexed by default)
  --link NAME=INDEX             ELF/PE only (repeatable): take the exports INDEX records for calls bound to
                                library NAME (PE: the DLL name; ELF: any name, symbols match by name)
  --format text|brief|pseudo|pseudo-json|dossier|ir-json|json|ir   Output format (default: text; json is for directional slices, ir for specialization)
  --pseudo-strict               Keep the selected L1 statements and control flow verbatim
  --receipts DIR                Annotate --format pseudo|pseudo-json with admitted v5 receipt provenance (incompatible with --pseudo-strict)
  --smt-prune                   Prove dead branches and constant values in non-strict pseudo only
  --trace FILE                   Image-bound runtime witnesses; requires --format pseudo (or --query-index)
  --verbose                     Full brief details or full pseudo modeled-callee lists
  --around-pc HEX[/ctxN]        Focus --format pseudo on a flat window around PC
  --blocks bbN,bbM,...          Focus --format pseudo on explicit flat block IDs
  --radius-blocks N             Radius around --around-pc or slice seeds (default: 2 for --around-pc)
  --limit-blocks N              Cap displayed blocks in a pseudo window or pseudo slice
  --overlay PATH                Presentation-only names and notes (default: project overlay.json)
  --patch PATH                  Apply an image-bound patch_set v1 JSON in memory (no index rebuild)
  --allow-sha1-mismatch         Explicitly accept an overlay for a different image
  --symbol NAME                 ELF function or code label (--real; repeatable); with --elf or --pe, an
                                exact function symbol/export name or the one containing NAME
  --function NAME               Alias for --symbol NAME with --slice-to, --slice-from or --specialize
  --entry HEX[/ctxN]            Absolute guest entry, not a file offset (repeatable); --elf and --pe
                                entries are loaded addresses, base included
  --arm | --thumb               Require an ISA mode; ELF entries otherwise infer it from mappings
                                An odd Thumb pointer is normalized to its even instruction address
                                Raw ROM requires --entry and an explicit mode, at base 0x08000000
  --max-functions N             Positive discovery function limit (default: 256)
  --assume-aligned-loads         Separate GBA/N64 L1 view; dynamic load alignment is a precondition
  --view canonical|guided|clean L1 for analysis; canonical by default
  --mem2reg                     Promote proved private stack locals; implies clean, incompatible with --pseudo-strict
  --index FILE                  Enrich brief/pseudo with matched index evidence (report only)
  --root-only                   Print only root bodies; with --index, do not lift nonroot bodies
  --observed-vptr-stability     ELF/PE index: assume live installed vptrs survive imports and pinned
                                non-cleanup virtual calls (slot zero only on secondary subobjects);
                                corroboration only, never exhaustive or fresh
  --index-sat-indirect           Opt in to bounded SAT closure where static index discovery gets stuck.
                                Requires a complete projection; targets may overapproximate execution
  --emit-ir                     Text: list the selected L1 before type inference. Report formats (pseudo, brief, dossier): include annotated IR
  --export-ir FILE              Write one canonical root as standalone parseable ir-core text
  --slice return|reg:r0|mmio|site:bN:I|site:bN:term   Focus a slice (text/brief/dossier; repeatable)
  --slice-only                  Show a non-executable L1 excerpt; requires --format brief and --slice
                                (no matching site: summary only, no L1 body)
  --slice-to SPEC | --slice-from SPEC   Backward/forward may-dependence slice, one root, text or json
      return | indirect[@0xPC] | site:bbN:M | site:bbN:term | pc:0xPC
      reg:NAME | store[@0xPC] | val:%N   N and M are decimal; M is a zero-based instruction index
      return includes ABI result registers backward; indirect observes the target before a call
      reg selects final values at returns backward, and the external register value forward
      --index may validate image identity but does not contribute dependencies
  --specialize [REG=VAL]        Discover internal constants; optionally bind entry registers (repeatable)
                                One canonical root, precise fault snapshots; outputs verified residual L1 (text|ir|pseudo|ir-json)
  --closed-image                Specialize flat byte RAM with nonmutating inputs and exact local calls
  --inline-leaves               ELF/PE: splice verified leaves under --closed-image; private 4 KiB below SP disjoint from image
  --probe                       Propose pure word identities and require sat-smt UNSAT before substitution
  --saturate                    Apply algebraic saturation and --probe to the specialized function
  --include-initial-data        ELF/PE specialization only: also assume the loader's initial writable bytes
  --summary-only                Brief evidence and per-function signature/effect headers, no L1
                                blocks; requires --format brief; not with --slice-only
  With --hardware, capture replay and bus correlation are separate from selected report views.
  A project can restrict report code/readonly bytes, not replay or the choice of trace roots.
  The declared-callee-contracts project contract replaces analyzed bodies (labeled declared-contract).
  For checked v5 call bindings use why --l3-projection; inspection keeps original calls.";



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
    pub observed_vptr_stability: bool,
    pub workspace_premises: Option<std::collections::BTreeSet<ir_workbench::workspace::refresh::AcceptedPremise>>,
    pub index_file: Option<PathBuf>,
    pub patch_file: Option<PathBuf>,
    pub export_exclusive: bool,
    pub project: Option<ir_analysis::project::Project>,
    pub sidecar: Option<ir_index::overlay::Overlay>,
    pub trace: Option<ir_index::trace::Trace>,
    /// Built after image validation, shared by independent reports for that image.
    pub(super) declared: OnceCell<Result<super::Declarations, String>>,
    /// Explicit GBA cartridge image directory for `--real` or `--hardware`.
    pub checkout: Option<PathBuf>,
    /// Alternate load address of an `--elf` or `--pe` executable.
    pub base: Option<u64>,
    /// `--index-exports`: record export summaries in the index.
    pub index_exports: bool,
    /// `--link NAME=INDEX`, in order.
    pub links: Vec<(String, PathBuf)>,
}

impl Options {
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
            return Err("--allow-sha1-mismatch is for presentation only".into());
        }
        self.project = dir
            .map(|path| {
                if self.index.index_out.is_some() {
                    identity.load_static_project(path)
                } else {
                    identity.load_project(path)
                }
            })
            .transpose()?;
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
            return Err(format!("--arm and --thumb require GBA; --assume-aligned-loads requires GBA or N64, not available for {flag}"));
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
                    return Err("specify only one of --fixture, --real, --rom, --elf, --pe, --hardware or --help".into());
                }
            }
            "--base" => {
                let raw = value()?;
                let hex = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")).unwrap_or(&raw);
                let base = u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hexadecimal load base {raw:?}"))?;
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
                    .ok_or_else(|| format!("invalid hexadecimal --around-pc {raw:?}"))?);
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
            "--symbol" => options.symbols.push(value()?),
            "--entry" => {
                let raw = value()?;
                entries.push(ir_index::overlay::PcSelector::parse(&raw).ok_or_else(|| format!("invalid hexadecimal entry {raw:?}"))?);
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
        return Err("directional slicing and specialization require a separate inspection from other report transformations or annotations".into());
    }
    let live_export = presentation || options.format == Format::IrJson;
    if options.root_only && (!(live_export || options.directional_or_specialized()) || options.index.index_out.is_some()) {
        return Err("--root-only requires live inspection with --format brief, pseudo or ir-json".into());
    }
    if options.verbose && !presentation && source.as_deref() != Some("--help") {
        return Err("--verbose requires --format brief or pseudo".into());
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
        return Err("--trace requires live --format pseudo or pseudo-json (or --query-index)".into());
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
            return Err("--index requires --format brief, pseudo or ir-json".into());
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
        return Err("--index-exports and --link require --elf or --pe".into());
    }
    if options.observed_vptr_stability && (!executable || options.index.index_out.is_none()) {
        return Err("--observed-vptr-stability requires ELF or PE and --index-all/--index-out".into());
    }
    if options.index_exports && options.index.index_out.is_none() {
        return Err("--index-exports requires --index-all/--index-out".into());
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
                return Err("select one fixture architecture for directional slicing or specialization".into());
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
                return Err("select a --function or --entry with --real for directional slicing or specialization".into());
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
                return Err("--rom requires at least one absolute --entry HEX and an explicit --arm or --thumb mode".into());
            }
            Source::Rom(values.next().map(PathBuf::from).ok_or_else(|| "--rom requires a path".to_owned())?)
        }
        Some(flag @ ("--elf" | "--pe")) => {
            options.validate_x86_mode(flag)?;
            let path = values.next().map(PathBuf::from).ok_or_else(|| format!("{flag} requires a path"))?;
            Source::Executable(if flag == "--elf" { Kind::Elf } else { Kind::Pe }, path)
        }
        Some("--hardware") => {
            if options.directional_or_specialized() {
                return Err("directional slicing and specialization require static inspection".into());
            }
            let traces: Vec<_> = values.by_ref().map(PathBuf::from).collect();
            if traces.is_empty() { return Err(USAGE.into()); }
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
        return Err("--export-ir requires one selected root or one fixture architecture and no other report".into());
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
        return Err("--closed-image and --saturate require --specialize".into());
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
