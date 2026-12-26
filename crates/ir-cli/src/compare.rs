//! The CLI owns paths. The MCP entry accepts only two bounded, verified IR texts.
use ir_image::ImageBytes;
use ir_workbench::claim::{self,ComparisonBody};
use std::{collections::{BTreeMap, BTreeSet}, io::Write, path::Path};

use ir_core::{ast::{Bits, Function, RegId}, text::Names};
use ir_sat::{
    compare::{self, Contract, Divergence, Fault, Observe, Proof, Side, Table, Verdict},
    equiv::{PrivateStack, RamExit, RamLimits, RamOutcome},
};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{check::{self, BoundImage, BoundOptions, CheckKind, CheckQuery, CheckRequest, ElfRoot, ProofPolicy},
    format::TextFormat, image_bytes::{self, Image}, standalone};

pub(super) const USAGE: &str = "\
Compare two functions on shared inputs, or check one property independently on each.
Usage: custom-ir compare --left-ir FILE --right-ir FILE [OPTIONS]
       custom-ir compare LEFT_IMAGE LEFT_TARGET RIGHT_IMAGE RIGHT_TARGET [OPTIONS]
       custom-ir compare --base-vs-patch --patch FILE.json IMAGE TARGET [OPTIONS]

Example: custom-ir compare --left-elf kernels.elf --left-symbol scalar_zero \\
           --right-elf kernels.elf --right-symbol vpxor_zero \\
           --init-reg rdi:0x100000 --ram 0x100000:32 --observe ram

Inputs:
  IR files must agree on parameter and return widths. Binaries must use the same ABI.
  For two images prefix each flag with left- or right-, e.g. --left-elf and --right-entry.
  IMAGE   --elf FILE (SysV x86-64) | --pe FILE (Win64) | --gba-elf FILE --gba-rom FILE
  TARGET  --symbol NAME | --entry 0xPC[/ctxN]   Select one function, not the whole image.
  --base HEX          Set ELF/PE load address. --mode arm|thumb selects GBA mode.
  --base-vs-patch     Compare one target before and after applying --patch in memory.
  --SIDE-patch FILE.json   Patch only that image. No receipts on a patched side.
  --SIDE-receipts DIR      Recheck a v5 package against that image, including paired GBA.
  --force-original         Execute bound receipt callees without projecting their effects.

Behavior (default):
  --observe return|events|ram
      return (default): exit kind, reason, target, returned values, selected registers
      on nonfault exits, trap notifications and first memory fault. events adds ordered
      host events with public snapshots. ram also compares final public RAM.
      Share parameters by position, registers by ID, RAM by address and host reads by
      ordinal and width. Immutable bytes override RAM; overlapping stores fault.
  --register REG      Repeat to select registers instead of the first ABI result
      (none by default for IR). Use regN, or an architecture name for binaries.
      Up to 64 selections in this mode.
  --check-callee-saved   With --base-vs-patch, compare callee-saved GPRs across
      versions plus the first result and any explicit registers. Not a preservation test.
  --canonical-inputs  Assume 48-bit canonical x86-64 accesses and near targets.
      SysV ELF receipts on either side retain encoded exceptions on both sides.
  --assume-default-mxcsr  Assume masked SSE exceptions, DAZ/FTZ off and reserved
      bits clear on x86-64, including receipt dependencies. Rounding and flags can vary.
  --zero-extend REG:BITS   Assume all bits above the low BITS are zero on entry.
      Repeat for up to 64 registers; use 1 to register width minus one.
  --private-stack REG:BYTES:ALIGN[:RESIDUE]
      Hide [SP-BYTES, SP) from public RAM; aliases still matter. Entry SP is REG,
      SP % ALIGN = RESIDUE (default 0, power-of-two ALIGN). [SP-BYTES, SP+8) must
      not wrap or overlap immutable bytes and on x86-64 must fit one canonical half.
  --SIDE-table ADDR:DATA   Immutable overlay at hex ADDR (1..250000 bytes).
      DATA is contiguous hex byte pairs for IR, a decimal byte count within one
      read-only span for images. Symbolic reads are limited by the segment budget.
  --max-blocks N      Block entries per path or induction segment (1..256, default 64).
      Lockstep and phased lockstep proofs do not establish termination or multi-iteration trace existence.

Fixed inputs or call assumptions (two unpatched x86-64 ELF files only):
  --ram, --init-reg or call-site axioms select a Conditional contract. No receipts,
  --canonical-inputs, --check-callee-saved, --zero-extend, tables or event mode.
  --init-reg REG:HEX  Fix a shared entry register (repeatable, at most 64 bits, not rsp).
  --ram ADDR:BYTES    Map shared writable bytes (hex address, positive decimal length;
      repeatable). Use disjoint canonical spans outside the stack and immutable data.
      Neither flag requires axioms. By default compare rax or explicit --register values,
      not RAM. --observe ram compares the final bytes of all --ram spans plus only
      explicit registers. Both runs must return to 0x409000. Default --max-blocks: 512.
      --assume-default-mxcsr requires a matching --init-reg mxcsr:0x1f80 or equivalent.
  --axioms FILE.json  Bind call-site premises on both sides. --left-axioms FILE.json
      and --right-axioms FILE.json override individual sides. Only --observe return;
      --ram also compares ordered writes. No --assume-default-mxcsr. Default blocks: 64.
  --private-stack rsp:BYTES:ALIGN[:RESIDUE]  Frame at 0x70000008 (default 256 bytes,
      minimum 16, rounded up to 16). Entry rsp follows the frame, so use e.g. 16:8
      for ALIGN:RESIDUE. Frame, 8-byte return slot and RAM share a 65536-byte limit.
      Identical read-only spans may use up to 32768 remaining bytes.

Shared property (choose one instead of behavior options; see custom-ir help check):
  --assert BLOCK:FORMULA | --bounds BLOCK:OPERAND | --reach BLOCK
      Uses byte RAM, synthesis and required reachability. Accesses must be aligned
      and nonwrapping; no canonical-address checks in the RAM model. Stores update
      only mutable bytes without faulting on immutability. Agreement is not equivalence.
      DifferentOuterBounds compares enclosures, not necessarily reachable ranges.

  --format text|json  Default text. Exit 0: Equivalent or Agreement; 1: difference
      or failed check; 2: unknown or error. An abstract countermodel is not a replay.";

const FORMAT: &str = "custom-ir-compare-v1";
pub(super) const MAX_INLINE_BLOCKS: usize = 256;
pub(super) const MAX_INLINE_INSTS: usize = 2048;

fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(deserializer: D) -> Result<Option<T>, D::Error> {
    T::deserialize(deserializer).map(Some)
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Options {
    canonical_inputs: bool,
    #[serde(skip)]
    force_original: bool,
    assume_default_mxcsr: bool,
    #[serde(deserialize_with = "present")]
    observe: Option<String>,
    registers: Vec<String>,
    #[serde(skip)]
    check_callee_saved: bool,
    zero_extend: Vec<String>,
    #[serde(deserialize_with = "present")]
    private_stack: Option<String>,
    #[serde(deserialize_with = "present")]
    left_table: Option<String>,
    #[serde(deserialize_with = "present")]
    right_table: Option<String>,
    #[serde(deserialize_with = "present")]
    assert: Option<String>,
    #[serde(deserialize_with = "present")]
    bounds: Option<String>,
    #[serde(deserialize_with = "present")]
    reach: Option<String>,
    #[serde(deserialize_with = "present")]
    max_blocks: Option<usize>,
    #[serde(skip)]
    axioms: Option<String>,
    #[serde(skip)]
    left_axioms: Option<String>,
    #[serde(skip)]
    right_axioms: Option<String>,
    #[serde(skip)]
    ram: Vec<String>,
    #[serde(skip)]
    init_reg: Vec<String>,
    pub(crate) format: TextFormat,
}

fn options_object<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<Options, D::Error> {
    let map = serde_json::Map::<String, Value>::deserialize(deserializer)?;
    serde_json::from_value(Value::Object(map)).map_err(serde::de::Error::custom)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Inline {
    left_ir: String,
    right_ir: String,
    #[serde(default, deserialize_with = "options_object")] options: Options,
}

impl Inline {
    pub(super) fn write(self, out: &mut impl Write) -> Result<(), String> {
        let parse = |field: &str, text: &str| {
            let pair = standalone::inline(text).map_err(|e| format!("{field}: {e}"))?;
            if pair.0.blocks.len() > MAX_INLINE_BLOCKS || pair.0.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > MAX_INLINE_INSTS {
                return Err(format!("{field}: inline comparison exceeds {MAX_INLINE_BLOCKS} blocks or {MAX_INLINE_INSTS} instructions"));
            }
            Ok(Source::Ir(pair))
        };
        run([parse("left_ir", &self.left_ir)?, parse("right_ir", &self.right_ir)?], self.options, out).map(|_| ())
    }
}

enum Target { Symbol(String), Entry(ir_index::overlay::PcSelector) }

impl Target {
    fn root(&self, image: &Image) -> Result<check::BoundRoot<'_>, String> {
        Ok(check::BoundRoot::Explicit(match self {
            Self::Symbol(name) => ElfRoot::Symbol(name),
            Self::Entry(pc) => ElfRoot::Entry(ir_index::GuestSite::resolve(image.abi(), *pc)?),
        }))
    }
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct BoundSideRequest {
    #[serde(default)]
    pub symbol: Option<String>,
    #[serde(default)]
    pub entry: Option<String>,
    #[serde(default)]
    pub mode: Option<String>,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct BoundOptionsRequest {
    canonical_inputs: bool,
    assume_default_mxcsr: bool,
    #[serde(deserialize_with = "present")]
    observe: Option<String>,
    registers: Vec<String>,
    check_callee_saved: bool,
    zero_extend: Vec<String>,
    #[serde(deserialize_with = "present")]
    private_stack: Option<String>,
    #[serde(deserialize_with = "present")]
    left_table: Option<String>,
    #[serde(deserialize_with = "present")]
    right_table: Option<String>,
    #[serde(deserialize_with = "present")]
    assert: Option<String>,
    #[serde(deserialize_with = "present")]
    bounds: Option<String>,
    #[serde(deserialize_with = "present")]
    reach: Option<String>,
    #[serde(deserialize_with = "present")]
    max_blocks: Option<usize>,
    #[serde(skip)]
    ram: Vec<String>,
    #[serde(skip)]
    init_reg: Vec<String>,
    pub(crate) format: TextFormat,
}

impl BoundOptionsRequest {
    fn into_options(self) -> Options {
        Options {
            canonical_inputs: self.canonical_inputs,
            force_original: false,
            assume_default_mxcsr: self.assume_default_mxcsr,
            observe: self.observe,
            registers: self.registers,
            check_callee_saved: self.check_callee_saved,
            zero_extend: self.zero_extend,
            private_stack: self.private_stack,
            left_table: self.left_table,
            right_table: self.right_table,
            assert: self.assert,
            bounds: self.bounds,
            reach: self.reach,
            max_blocks: self.max_blocks,
            axioms: None,
            left_axioms: None,
            right_axioms: None,
            ram: self.ram,
            init_reg: self.init_reg,
            format: self.format,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct BoundCompareRequest {
    pub left: BoundSideRequest,
    pub right: BoundSideRequest,
    #[serde(default, deserialize_with = "bound_options_object")]
    pub options: BoundOptionsRequest,
}

fn bound_options_object<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<BoundOptionsRequest, D::Error> {
    let map = serde_json::Map::<String, Value>::deserialize(deserializer)?;
    serde_json::from_value(Value::Object(map)).map_err(serde::de::Error::custom)
}

impl BoundSideRequest {
    fn into_source<'b, 'e>(self, bound: &'b BoundImage<'b, 'e>) -> Result<Source<'b, 'e>, String> {
        let target = match (self.symbol, self.entry) {
            (Some(s), None) => Target::Symbol(s),
            (None, Some(e)) => Target::Entry(ir_index::overlay::PcSelector::parse(&e).ok_or("expected hexadecimal entry")?),
            (None, None) => return Err("each side requires a symbol or entry".into()),
            (Some(_), Some(_)) => return Err("choose symbol or entry, not both".into()),
        };
        let mode = self.mode.as_deref().map(|m| match m {
            "arm" => Ok(arch_common::registers::gba::ARM),
            "thumb" => Ok(arch_common::registers::gba::THUMB),
            _ => Err(format!("expected arm or thumb, got {m:?}")),
        }).transpose()?;
        if mode.is_some() && bound.cartridge.is_none() {
            return Err("mode applies only to paired GBA ELF/ROM images".into());
        }
        Ok(Source::Bound(bound, target, mode))
    }
}

pub(crate) fn run_bound(bound: &BoundImage<'_, '_>, request: BoundCompareRequest, out: &mut impl Write) -> Result<u8, String> {
    if request.options.check_callee_saved {
        return Err("check_callee_saved requires revision_id (base-vs-patch comparison)".into());
    }
    let left = request.left.into_source(bound)?;
    let right = request.right.into_source(bound)?;
    let mut options = request.options.into_options();
    options.format = TextFormat::Json;
    run([left, right], options, out)
}

pub(crate) fn run_base_vs_patch(
    base: &BoundImage<'_, '_>,
    patched: &Image,
    left_req: BoundSideRequest,
    right_req: BoundSideRequest,
    opts_req: BoundOptionsRequest,
    out: &mut impl Write,
) -> Result<u8, String> {
    let patched_bound = BoundImage {
        image: patched,
        cartridge: None,
        receipts: None,
        project_data: None,
    };
    let left_target = match (left_req.symbol, left_req.entry) {
        (Some(sym), None) => Target::Symbol(sym),
        (None, Some(entry)) => {
            Target::Entry(ir_index::overlay::PcSelector::parse(&entry).ok_or("invalid left entry")?)
        }
        _ => return Err("compare requires exactly one of symbol or entry on left".into()),
    };
    let right_target = match (right_req.symbol, right_req.entry) {
        (Some(sym), None) => Target::Symbol(sym),
        (None, Some(entry)) => {
            Target::Entry(ir_index::overlay::PcSelector::parse(&entry).ok_or("invalid right entry")?)
        }
        _ => return Err("compare requires exactly one of symbol or entry on right".into()),
    };
    let parse_mode = |m: Option<String>| -> Result<Option<ir_core::ast::ContextId>, String> {
        match m.as_deref() {
            None => Ok(None),
            Some("arm") => Ok(Some(arch_common::registers::gba::ARM)),
            Some("thumb") => Ok(Some(arch_common::registers::gba::THUMB)),
            Some(other) => Err(format!("expected arm or thumb, got {other:?}")),
        }
    };
    let right_mode = parse_mode(right_req.mode)?;
    let left_mode = parse_mode(left_req.mode)?;
    let left_base_no_receipts = BoundImage {
        image: base.image,
        cartridge: base.cartridge,
        receipts: None,
        project_data: None,
    };
    let is_gba = matches!(base.image.bytes(), ImageBytes::Gba { .. })
        || matches!(patched.bytes(), ImageBytes::Gba { .. });
    if (left_mode.is_some() || right_mode.is_some()) && !is_gba {
        return Err("mode applies only to paired GBA ELF/ROM images".into());
    }
    if base.image.target_identity() != patched.target_identity() {
        let (p_isa, p_abi) = patched.target_identity();
        let (b_isa, b_abi) = base.image.target_identity();
        return Err(format!(
            "patched image target ({p_isa}/{p_abi}) does not match base image ({b_isa}/{b_abi})"
        ));
    }
    let mut options = opts_req.into_options();
    options.format = TextFormat::Json;
    if matches!(patched.bytes(), ImageBytes::Gba { .. }) {
        let right_addr = match &right_target {
            Target::Symbol(name) => resolve_patched_gba_symbol(patched, name, right_mode)?,
            Target::Entry(pc) => resolve_patched_gba_entry(patched, *pc, right_mode)?,
        };
        let resolved_right = Target::Entry(ir_index::overlay::PcSelector {
            pc: right_addr.pc,
            context: Some(right_addr.context.0),
        });
        let left_src = Source::Bound(&left_base_no_receipts, left_target, left_mode);
        let right_src = Source::Bound(&patched_bound, resolved_right, right_mode);
        return run([left_src, right_src], options, out);
    }
    let left_src = Source::Bound(&left_base_no_receipts, left_target, left_mode);
    let right_src = Source::Bound(&patched_bound, right_target, right_mode);
    run([left_src, right_src], options, out)
}

#[derive(Default)]
struct Input {
    ir: Option<String>,
    image: image_bytes::Options,
    gba_elf: Option<String>,
    gba_rom: Option<String>,
    mode: Option<ir_core::ast::ContextId>,
    target: Option<Target>,
    receipts: Option<String>,
    patch_file: Option<String>,
    keep_raw: bool,
}

impl Input {
    fn is_empty(&self) -> bool {
        self.ir.is_none()
            && !self.image.is_set()
            && self.gba_elf.is_none()
            && self.gba_rom.is_none()
            && self.mode.is_none()
            && self.target.is_none()
            && self.receipts.is_none()
            && self.patch_file.is_none()
    }

    fn load(self) -> Result<Source<'static, 'static>, String> {
        match (self.ir, self.image.is_set(), self.gba_elf, self.gba_rom, self.target) {
            (Some(path), false, None, None, None) if self.receipts.is_none() && self.mode.is_none() => {
                if self.patch_file.is_some() {
                    return Err("--patch does not apply to standalone IR input".into());
                }
                Ok(Source::Ir(standalone::load(Path::new(&path))?))
            }
            (None, true, None, None, Some(target)) if self.mode.is_none() => {
                let (image, raw) = self.image.load_for_project(self.receipts.is_some() || self.keep_raw)?;
                let mut image = image.ok_or("missing image")?;
                let mut raw = raw;
                if let Some(patch_path) = self.patch_file {
                    if self.receipts.is_some() {
                        return Err("--patch cannot be combined with --receipts".into());
                    }
                    image = crate::patch::apply_to_image(image, Path::new(&patch_path))?.0;
                    raw = None;
                }
                Ok(Source::Machine(Box::new(image), target, self.receipts, raw))
            }
            (None, false, Some(elf_path), Some(rom_path), Some(target)) => {
                let elf_bytes = ir_core::io::read_file(Path::new(&elf_path), gba_image::MAX_ELF_BYTES)
                    .map_err(|e| format!("{elf_path}: {e}"))?;
                let rom_bytes = ir_core::io::read_file(Path::new(&rom_path), gba_image::MAX_ROM_BYTES)
                    .map_err(|e| format!("{rom_path}: {e}"))?;
                let mut image = Image::cartridge(rom_path.into(), rom_bytes, elf_bytes)?;
                if let Some(patch_path) = self.patch_file {
                    if self.receipts.is_some() {
                        return Err("--patch cannot be combined with --receipts".into());
                    }
                    image = crate::patch::apply_to_image(image, Path::new(&patch_path))?.0;
                }
                Ok(Source::Gba(Box::new(image), target, self.mode, self.receipts))
            }
            _ => Err("each side needs one IR file, one ELF/PE, or one paired GBA ELF+ROM with a symbol or entry".into()),
        }
    }
}

enum Source<'b, 'e> {
    Ir((Function, Names)),
    Machine(Box<Image>, Target, Option<String>, Option<Vec<u8>>),
    Gba(Box<Image>, Target, Option<ir_core::ast::ContextId>, Option<String>),
    Bound(&'b BoundImage<'b, 'e>, Target, Option<ir_core::ast::ContextId>),
}

fn bound(image: &Image) -> BoundImage<'_, '_> {
    BoundImage { image, cartridge: None, receipts: None, project_data: None }
}

fn settings() -> BoundOptions { BoundOptions { ordinary_ram: true, ..BoundOptions::default() } }

enum QuerySide {
    Checked {
        report: Value,
        summary: Option<claim::PropertySummary>,
    },
    ReceiptRefusal(Value),
    Error(String),
}

impl QuerySide {
    fn into_report(self) -> Value {
        match self {
            Self::Checked { report, .. } | Self::ReceiptRefusal(report) => report,
            Self::Error(reason) => json!({"verdict":"error","error":reason}),
        }
    }
    fn summary(&self) -> Option<&claim::PropertySummary> {
        match self {
            Self::Checked { summary, .. } => summary.as_ref(),
            Self::ReceiptRefusal(_) | Self::Error(_) => None,
        }
    }
    fn refusal_report(&self) -> Option<&Value> {
        match self {
            Self::ReceiptRefusal(report) => Some(report),
            Self::Checked { .. } | Self::Error(_) => None,
        }
    }
}

impl<'b, 'e> Source<'b, 'e> {
    fn query(self, which: &str, query: &CheckQuery<'_>) -> Result<QuerySide, String> {
        let mut bytes = Vec::new();
        let settings = BoundOptions { synthesize: true, require_reachable: true, ..settings() };
        let request = CheckRequest::new(std::slice::from_ref(query), settings, TextFormat::Json);
        let status = match self {
            Self::Ir(pair) => {
                let request = request.validate_inline(ProofPolicy::Local)?;
                check::check_inline(&mut bytes, pair, request)?
            }
            Self::Machine(img, target, receipts, raw) => {
                let package = receipts.zip(raw);
                let session = match package.as_ref().map(|(dir,raw)|check::Session::load(Path::new(dir),&img,Some(raw),None,false)).transpose() {
                    Ok(session) => session,
                    Err(why) => return Ok(QuerySide::ReceiptRefusal(receipt_refusal(which, &why))),
                };
                let mut bound = bound(&img);
                bound.receipts = session.as_ref();
                let request = request.validate_image(&bound, ProofPolicy::Local)?;
                match BoundImage::check(&mut bytes, target.root(&img)?, request, None) {
                    Ok(result) => result,
                    Err(check::AnalysisError::Receipt(why)) => return Ok(QuerySide::ReceiptRefusal(receipt_refusal(which, &why))),
                    Err(check::AnalysisError::Message(reason)) => return Err(reason),
                }
            }
            Self::Gba(img, target, mode, receipts) => {
                let ImageBytes::Gba { rom, symbols: Some(elf_bytes) } = img.bytes() else {
                    return Err("missing GBA ELF/ROM".into());
                };
                if img.is_patched() {
                    let bound = bound(&img);
                    let root = resolve_patched_gba_root(&img, &target, mode)?;
                    let request = request.validate_image(&bound, ProofPolicy::Local)?;
                    return match BoundImage::check(&mut bytes, root, request, None) {
                        Ok(status) => {
                            let summary = match status { check::ReportStatus::Verdict(_, s) => s, check::ReportStatus::QueryError(_) => None };
                            Ok(QuerySide::Checked { report: serde_json::from_slice(&bytes).map_err(|e| e.to_string())?, summary })
                        }
                        Err(check::AnalysisError::Receipt(why)) => Ok(QuerySide::ReceiptRefusal(receipt_refusal(which, &why))),
                        Err(check::AnalysisError::Message(reason)) => Err(reason),
                    };
                }
                let parsed = gba_image::parse_elf(elf_bytes)?;
                let cart = gba_image::ExecutableRom::new(&parsed, rom)?;
                let session = match receipts.as_ref().map(|dir| check::Session::load(Path::new(dir), &img, None, None, false)).transpose() {
                    Ok(session) => session,
                    Err(why) => return Ok(QuerySide::ReceiptRefusal(receipt_refusal(which, &why))),
                };
                let mut bound = bound(&img);
                bound.cartridge = Some(&cart);
                bound.receipts = session.as_ref();
                let root = resolve_gba_root(&cart, &target, mode)?;
                let request = request.validate_image(&bound, ProofPolicy::Local)?;
                match BoundImage::check(&mut bytes, root, request, None) {
                    Ok(result) => result,
                    Err(check::AnalysisError::Receipt(why)) => return Ok(QuerySide::ReceiptRefusal(receipt_refusal(which, &why))),
                    Err(check::AnalysisError::Message(reason)) => return Err(reason),
                }
            }
            Self::Bound(bound, target, mode) => {
                let root = match bound.cartridge {
                    Some(cart) => resolve_gba_root(cart, &target, mode)?,
                    None => target.root(bound.image)?,
                };
                let request = request.validate_image(bound, ProofPolicy::Local)?;
                match BoundImage::check(&mut bytes, root, request, None) {
                    Ok(result) => result,
                    Err(check::AnalysisError::Receipt(why)) => return Ok(QuerySide::ReceiptRefusal(receipt_refusal(which, &why))),
                    Err(check::AnalysisError::Message(reason)) => return Err(reason),
                }
            }
        };
        let summary = match status { check::ReportStatus::Verdict(_,summary)=>summary,check::ReportStatus::QueryError(_)=>None };
        Ok(QuerySide::Checked { report: serde_json::from_slice(&bytes).map_err(|e| e.to_string())?, summary })
    }

    fn with_prepared(self, which: &str, table: Option<&str>, x86: BoundOptions, contract: Contract<'static>,
        f: impl FnOnce(Subject<'_, '_>, Contract<'static>) -> Result<claim::Comparison, String>) -> Result<claim::Comparison, String> {
        match self {
            Self::Ir((function, _)) => {
                let label = format!("standalone IR (@{})", function.name);
                let side = Side { table: overlay(table, None)?, ..Side::default() };
                f(Subject { label: &label, body:ComparisonBody::Ir(&function),side, applications:json!([]) },contract)
            }
            Self::Machine(img, target, receipts, raw) => {
                let package = receipts.zip(raw);
                let image = bound(&img);
                image.with_subject(target.root(&img)?, x86, ir_core::observation::CommitPoint::Exit, |subject, _, _| {
                    let readonly = subject.prepared.readonly();
                    let side = Side { table: overlay(table, Some((image.abi(), readonly)))?, image: readonly.into() };
                    if let Some((dir,raw)) = package {
                        let entry = subject.entry.ok_or("missing machine entry")?;
                        let (calls,applications) = match check::Session::load(Path::new(&dir),&img,Some(&raw),None,x86.mxcsr)
                            .and_then(|session| session.ram(&img,entry,ir_sat::receipt::RamHost::Comparison(&contract,&side))) {
                            Ok(value) => value,
                            Err(reason) => return Ok(claim::Comparison::new(claim::CompareVerdict::Unknown, receipt_refusal(which, &reason))),
                        };
                        f(Subject { label:&subject.label, body:ComparisonBody::Originals(&calls),side, applications },contract)
                    } else {
                        f(Subject { label:&subject.label, body:ComparisonBody::Machine(subject),side, applications:json!([]) },contract)
                    }
                })
            }
            Self::Gba(img, target, mode, receipts) => {
                let ImageBytes::Gba { rom, symbols: Some(elf_bytes) } = img.bytes() else {
                    return Err("missing GBA ELF/ROM".into());
                };
                if img.is_patched() {
                    let image = bound(&img);
                    let root = resolve_patched_gba_root(&img, &target, mode)?;
                    return image.with_subject(root, settings(), ir_core::observation::CommitPoint::Exit, |subject, _, _| {
                        let readonly = subject.prepared.readonly();
                        let side = Side { table: overlay(table, Some((image.abi(), readonly)))?, image: readonly.into() };
                        f(Subject { label: &subject.label, body: ComparisonBody::Machine(subject), side, applications: json!([]) }, contract)
                    });
                }
                let parsed = gba_image::parse_elf(elf_bytes)?;
                let cart = gba_image::ExecutableRom::new(&parsed, rom)?;
                let mut image = bound(&img);
                image.cartridge = Some(&cart);
                let root = resolve_gba_root(&cart, &target, mode)?;
                image.with_subject(root, settings(), ir_core::observation::CommitPoint::Exit, |subject, _, _| {
                    let readonly = subject.prepared.readonly();
                    let side = Side { table: overlay(table, Some((image.abi(), readonly)))?, image: readonly.into() };
                    if let Some(dir) = receipts {
                        let entry = subject.entry.ok_or("missing GBA entry")?;
                        let (calls, applications) = match check::Session::load(Path::new(&dir), &img, None, None, false)
                            .and_then(|session| session.ram(&img, entry, ir_sat::receipt::RamHost::Comparison(&contract, &side))) {
                            Ok(value) => value,
                            Err(reason) => return Ok(claim::Comparison::new(claim::CompareVerdict::Unknown, receipt_refusal(which, &reason))),
                        };
                        f(Subject { label: &subject.label, body:ComparisonBody::Originals(&calls),side, applications }, contract)
                    } else {
                        f(Subject { label: &subject.label, body:ComparisonBody::Machine(subject),side, applications: json!([]) }, contract)
                    }
                })
            }
            Self::Bound(bound, target, mode) => {
                let root = match bound.cartridge {
                    Some(cart) => resolve_gba_root(cart, &target, mode)?,
                    None => target.root(bound.image)?,
                };
                let is_x86 = matches!(bound.image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_));
                let settings = if is_x86 { x86 } else { settings() };
                bound.with_subject(root, settings, ir_core::observation::CommitPoint::Exit, |subject, _, _| {
                    let readonly = subject.prepared.readonly();
                    let side = Side { table: overlay(table, Some((bound.abi(), readonly)))?, image: readonly.into() };
                    if let Some(session) = bound.receipts {
                        let entry = subject.entry.ok_or("missing machine entry")?;
                        let (calls, applications) = match session.ram(bound.image, entry, ir_sat::receipt::RamHost::Comparison(&contract, &side)) {
                            Ok(value) => value,
                            Err(reason) => return Ok(claim::Comparison::new(claim::CompareVerdict::Unknown, receipt_refusal(which, &reason))),
                        };
                        f(Subject { label: &subject.label, body: ComparisonBody::Originals(&calls), side, applications }, contract)
                    } else {
                        f(Subject { label: &subject.label, body: ComparisonBody::Machine(subject), side, applications: json!([]) }, contract)
                    }
                })
            }
        }
    }
}

fn resolve_gba_root<'a>(
    cart: &gba_image::ExecutableRom<'_, '_>,
    target: &Target,
    mode: Option<ir_core::ast::ContextId>,
) -> Result<check::BoundRoot<'a>, String> {
    let address = match target {
        Target::Symbol(name) => cart.select(std::slice::from_ref(name), &[], mode)?.roots[0],
        Target::Entry(pc) => {
            if let Some(m) = mode && pc.context.is_some_and(|c| c != m.0) {
                return Err("--mode disagrees with --entry context".into());
            }
            let selected = cart.select(&[], &[pc.pc], pc.context.map(ir_core::ast::ContextId).or(mode))?;
            selected.roots[0]
        }
    };
    Ok(check::BoundRoot::Explicit(ElfRoot::Entry(ir_index::GuestSite::resolve(
        &arch_common::abi::AAPCS,
        ir_index::overlay::PcSelector { pc: address.pc, context: Some(address.context.0) },
    )?)))
}

struct Subject<'a, 'i> {
    label: &'a str,
    body: ComparisonBody<'a, 'i>,
    side: Side<'a>,
    applications: Value,
}

fn overlay(text: Option<&str>, image: Option<(&arch_common::Abi<'_>, &ir_passes::ReadOnlyImage<'_>)>) -> Result<Option<Table>, String> {
    let Some(text) = text else { return Ok(None); };
    let (address, data) = text.split_once(':').ok_or("expected ADDR:DATA for --left-table or --right-table")?;
    let mut base = image_bytes::parse_address(address).ok_or_else(|| format!("expected a hexadecimal table address, got {address:?}"))?;
    let bytes = if let Some((abi, image)) = image {
        let n = data.parse::<usize>().ok().filter(|n| (1..=compare::SEGMENT_WORK).contains(n))
            .ok_or_else(|| format!("image table length must be 1..={} decimal bytes, got {data:?}", compare::SEGMENT_WORK))?;
        base = ir_index::GuestDataAddr::span(abi, base, n as u64)?.get();
        image.ranges().iter().find_map(|&(at, bytes)| {
            let start = usize::try_from(base.checked_sub(at)?).ok()?;
            bytes.get(start..)?.get(..n)
        }).ok_or("table is not wholly in a loader read-only span")?.to_vec()
    } else {
        if data.is_empty() || data.len() > 2 * compare::SEGMENT_WORK || !data.len().is_multiple_of(2)
            || !data.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("IR table data must be 1..={} contiguous hexadecimal byte pairs without 0x", compare::SEGMENT_WORK));
        }
        (0..data.len()).step_by(2).map(|i| u8::from_str_radix(&data[i..i+2], 16).expect("hex byte")).collect()
    };
    Ok(Some(Table { base, bytes }))
}

fn set(slot: &mut Option<Target>, value: Target, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() { return Err(format!("repeated or conflicting {flag}")); }
    Ok(())
}

fn resolve_patched_gba_entry(
    img: &Image,
    pc: ir_index::overlay::PcSelector,
    mode: Option<ir_core::ast::ContextId>,
) -> Result<ir_core::provenance::Address, String> {
    let explicit = match (pc.context.map(ir_core::ast::ContextId), mode) {
        (Some(a), Some(b)) if a != b => {
            return Err(format!("conflicting GBA entry context {a:?} and --mode {b:?}"));
        }
        (a, b) => a.or(b),
    };
    let ctx = if let Some(c) = explicit {
        c
    } else if pc.pc & 1 != 0 {
        arch_common::registers::gba::THUMB
    } else {
        let mut found = BTreeSet::new();
        for r in img.executable().ranges() {
            if (r.start..r.end).contains(&pc.pc) {
                found.insert(r.context);
            }
        }
        if found.len() != 1 {
            return Err(format!(
                "patched GBA entry {:#x} requires explicit ARM/Thumb mode ({} matching ranges)",
                pc.pc,
                found.len()
            ));
        }
        ir_core::ast::ContextId(*found.iter().next().expect("one range"))
    };
    let norm_pc = if ctx == arch_common::registers::gba::THUMB { pc.pc & !1 } else { pc.pc };
    let canonical = img.target().pc(ctx, norm_pc).map_err(|e| e.to_string())?.address();
    Ok(canonical)
}

fn resolve_patched_gba_symbol(
    img: &Image,
    name: &str,
    mode: Option<ir_core::ast::ContextId>,
) -> Result<ir_core::provenance::Address, String> {
    let hits: Vec<_> = img
        .symbols()
        .functions()
        .iter()
        .filter(|(_, (n, _))| n == name)
        .map(|(&addr, _)| addr)
        .collect();
    let addr = match hits.as_slice() {
        &[addr] => addr,
        [] => return Err(format!("unknown patched GBA symbol {name:?}")),
        _ => return Err(format!("ambiguous patched GBA symbol {name:?}")),
    };
    if let Some(m) = mode
        && addr.context != m
    {
        return Err(format!(
            "patched GBA symbol {name:?} has context {}, conflicting with requested mode {}",
            addr.context.0, m.0
        ));
    }
    Ok(addr)
}

fn resolve_patched_gba_root(img: &Image, target: &Target, mode: Option<ir_core::ast::ContextId>) -> Result<check::BoundRoot<'static>, String> {
    let address = match target {
        Target::Symbol(name) => resolve_patched_gba_symbol(img, name, mode)?,
        Target::Entry(pc) => resolve_patched_gba_entry(img, *pc, mode)?,
    };
    Ok(check::BoundRoot::Explicit(ElfRoot::Entry(ir_index::GuestSite::resolve(
        &arch_common::abi::AAPCS,
        ir_index::overlay::PcSelector { pc: address.pc, context: Some(address.context.0) },
    )?)))
}

pub(super) fn cli(args: Vec<String>, out: &mut impl Write) -> Result<u8, String> {
    let mut inputs = [Input::default(), Input::default()];
    let mut o = Options::default();
    let mut base_vs_patch = false;
    let mut single_patch: Option<String> = None;
    let mut single_image = image_bytes::Options::default();
    let mut single_gba_elf: Option<String> = None;
    let mut single_gba_rom: Option<String> = None;
    let mut single_mode: Option<ir_core::ast::ContextId> = None;
    let mut single_target: Option<Target> = None;
    let mut args = args.into_iter();
    let mut seen = BTreeSet::new();
    while let Some(flag) = args.next() {
        if !matches!(flag.as_str(), "--register" | "--zero-extend" | "--ram" | "--init-reg") && !seen.insert(flag.clone()) { return Err(format!("repeated {flag}")); }
        if flag == "--canonical-inputs" { o.canonical_inputs = true; continue; }
        if flag == "--force-original" { o.force_original = true; continue; }
        if flag == "--assume-default-mxcsr" { o.assume_default_mxcsr = true; continue; }
        if flag == "--base-vs-patch" { base_vs_patch = true; continue; }
        if flag == "--check-callee-saved" { o.check_callee_saved = true; continue; }
        let value = image_bytes::value(&flag, &mut args)?;
        match flag.as_str() {
            "--patch" => single_patch = Some(value),
            "--elf" | "--pe" | "--base" => {
                single_image.take(&flag, &mut std::iter::once(value).peekable())?;
            }
            "--gba-elf" => single_gba_elf = Some(value),
            "--gba-rom" => single_gba_rom = Some(value),
            "--mode" => {
                single_mode = Some(match value.as_str() {
                    "arm" => arch_common::registers::gba::ARM,
                    "thumb" => arch_common::registers::gba::THUMB,
                    _ => return Err(format!("expected arm or thumb, got {value:?}")),
                });
            }
            "--symbol" => set(&mut single_target, Target::Symbol(value), &flag)?,
            "--entry" => {
                let pc = ir_index::overlay::PcSelector::parse(&value).ok_or("expected hexadecimal entry")?;
                set(&mut single_target, Target::Entry(pc), &flag)?;
            }
            "--format" => o.format = match value.as_str() {
                "text" => TextFormat::Text, "json" => TextFormat::Json, _ => return Err("--format expects text or json".into()),
            },
            "--observe" => o.observe = Some(value),
            "--register" => o.registers.push(value),
            "--zero-extend" => o.zero_extend.push(value),
            "--private-stack" => o.private_stack = Some(value),
            "--left-table" => o.left_table = Some(value),
            "--right-table" => o.right_table = Some(value),
            "--assert" => o.assert = Some(value),
            "--reach" => o.reach = Some(value),
            "--bounds" => o.bounds = Some(value),
            "--max-blocks" => o.max_blocks = Some(value.parse().map_err(|_| format!("--max-blocks expects a decimal count, got {value:?}"))?),
            "--axioms" => o.axioms = Some(value),
            "--left-axioms" => o.left_axioms = Some(value),
            "--right-axioms" => o.right_axioms = Some(value),
            "--ram" => o.ram.push(value),
            "--init-reg" => o.init_reg.push(value),
            _ => {
                let (input, field) = if let Some(field) = flag.strip_prefix("--left-") { (&mut inputs[0], field) }
                    else if let Some(field) = flag.strip_prefix("--right-") { (&mut inputs[1], field) }
                    else { return Err(format!("unknown option {flag}")); };
                match field {
                    "ir" => input.ir = Some(value),
                    "gba-elf" => input.gba_elf = Some(value),
                    "gba-rom" => input.gba_rom = Some(value),
                    "mode" => input.mode = Some(match value.as_str() {
                        "arm" => arch_common::registers::gba::ARM,
                        "thumb" => arch_common::registers::gba::THUMB,
                        _ => return Err(format!("expected arm or thumb, got {value:?}")),
                    }),
                    "receipts" => input.receipts = Some(value),
                    "patch" => input.patch_file = Some(value),
                    "symbol" => set(&mut input.target, Target::Symbol(value), &flag)?,
                    "entry" => {
                        let pc = ir_index::overlay::PcSelector::parse(&value).ok_or("expected hexadecimal entry")?;
                        set(&mut input.target, Target::Entry(pc), &flag)?;
                    }
                    "elf" | "pe" | "base" => { input.image.take(&format!("--{field}"), &mut std::iter::once(value).peekable())?; }
                    _ => return Err(format!("unknown option {flag}")),
                }
            }
        }
    }
    if o.check_callee_saved && !base_vs_patch {
        return Err("--check-callee-saved requires --base-vs-patch".into());
    }
    if base_vs_patch || single_patch.is_some() {
        if !inputs[0].is_empty() || !inputs[1].is_empty() {
            return Err("--base-vs-patch/--patch uses one image and target; remove side-specific inputs or use --left-patch or --right-patch instead".into());
        }
        let patch_path = single_patch.ok_or("--base-vs-patch requires --patch PATH")?;
        let target = single_target.ok_or("--base-vs-patch requires --symbol NAME or --entry ADDR")?;
        let (base_img, is_gba) = match (single_image.is_set(), single_gba_elf, single_gba_rom) {
            (true, None, None) => (single_image.load()?.ok_or("missing image")?, false),
            (false, Some(elf_path), Some(rom_path)) => {
                let elf_bytes = ir_core::io::read_file(Path::new(&elf_path), gba_image::MAX_ELF_BYTES)
                    .map_err(|e| format!("{elf_path}: {e}"))?;
                let rom_bytes = ir_core::io::read_file(Path::new(&rom_path), gba_image::MAX_ROM_BYTES)
                    .map_err(|e| format!("{rom_path}: {e}"))?;
                (Image::cartridge(rom_path.into(), rom_bytes, elf_bytes)?, true)
            }
            _ => return Err("--base-vs-patch requires --elf, --pe, or --gba-elf + --gba-rom".into()),
        };
        let rev = crate::patch::load_and_bind(Path::new(&patch_path), &base_img)?;
        let patched_img = Image::from_admitted(base_img.path.clone(), rev.into_admitted());
        let left_t = match &target {
            Target::Symbol(s) => Target::Symbol(s.clone()),
            Target::Entry(p) => Target::Entry(*p),
        };
        let sources = if is_gba {
            [
                Source::Gba(Box::new(base_img), left_t, single_mode, None),
                Source::Gba(Box::new(patched_img), target, single_mode, None),
            ]
        } else {
            [
                Source::Machine(Box::new(base_img), left_t, None, None),
                Source::Machine(Box::new(patched_img), target, None, None),
            ]
        };
        return run(sources, o, out);
    }
    if single_image.is_set()
        || single_gba_elf.is_some()
        || single_gba_rom.is_some()
        || single_mode.is_some()
        || single_target.is_some()
    {
        return Err(
            "unprefixed image/target options (--elf, --pe, --base, --gba-elf, --gba-rom, --mode, --symbol, --entry) require --base-vs-patch --patch FILE.json; use --left-* and --right-* for two-sided comparisons".into(),
        );
    }
    let [mut l, mut r] = inputs;
    let any_ax = o.left_axioms.is_some()
        || o.right_axioms.is_some()
        || o.axioms.is_some()
        || !o.ram.is_empty()
        || !o.init_reg.is_empty();
    l.keep_raw = any_ax;
    r.keep_raw = any_ax;
    run([l.load()?, r.load()?], o, out)
}

pub(crate) fn run_to(args: &[String], out: &mut impl Write) -> Result<u8, String> {
    cli(args.to_vec(), out)
}

fn receipt_refusal(side: &str, why: &ir_sat::receipt::Refusal) -> Value {
    json!({"verdict":"Unknown","blocker":{"kind":"receipt","side":side,
        "refusal":crate::verify::evidence::refusal(Some(why),&why.to_string())}})
}

fn unknown(kind: &str, reason: &str) -> Value {
    json!({"verdict":"Unknown","blocker":{"kind":kind,"reason":reason}})
}

fn run(sources: [Source<'_, '_>; 2], o: Options, out: &mut impl Write) -> Result<u8, String> {
    let mut queries = [(CheckKind::Assert, &o.assert), (CheckKind::Bounds, &o.bounds), (CheckKind::Reach, &o.reach)].into_iter()
        .filter_map(|(kind, query)| query.as_deref().map(|query| (kind, query)));
    let property = queries.next();
    if queries.next().is_some() || property.is_some() && (o.private_stack.is_some() || !o.registers.is_empty() || o.check_callee_saved
        || !o.zero_extend.is_empty() || o.left_table.is_some() || o.right_table.is_some() || o.max_blocks.is_some() || o.observe.is_some()
        || o.axioms.is_some() || o.left_axioms.is_some() || o.right_axioms.is_some()
        || !o.ram.is_empty() || !o.init_reg.is_empty()) {
        return Err("choose one of --assert, --bounds or --reach without behavior options, or omit all three to compare behavior".into());
    }
    let left_ax = o.left_axioms.as_deref().or(o.axioms.as_deref());
    let right_ax = o.right_axioms.as_deref().or(o.axioms.as_deref());
    let matched = match &sources {
        [Source::Ir((a, _)), Source::Ir((b, _))] => a.params.iter().map(|p| p.width).eq(b.params.iter().map(|p| p.width)) && a.returns == b.returns,
        [Source::Machine(a, ..), Source::Machine(b, ..)] => bound(a).abi().name == bound(b).abi().name,
        [Source::Gba(..), Source::Gba(..)] | [Source::Bound(..), Source::Bound(..)] => true,
        _ => false,
    };
    let x86_machine = matches!(sources, [Source::Machine(..), Source::Machine(..)])
        || sources.iter().all(|s| matches!(s, Source::Bound(b, ..) if matches!(b.image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_))));
    if (o.canonical_inputs || o.assume_default_mxcsr)
        && (property.is_some()
            || left_ax.is_some()
            || right_ax.is_some()
            || (o.canonical_inputs && (!o.ram.is_empty() || !o.init_reg.is_empty()))
            || !x86_machine)
    {
        return Err("x86 lift policies require an ELF/PE behavioral comparison without axioms (and --canonical-inputs is not supported with --ram/--init-reg)".into());
    }
    let has_receipts = sources.iter().any(|s| match s {
        Source::Machine(_, _, receipts, _) | Source::Gba(_, _, _, receipts) => receipts.is_some(),
        Source::Bound(b, ..) => b.receipts.is_some(),
        Source::Ir(_) => false,
    });
    if has_receipts && o.canonical_inputs && !sources.iter().all(|s| match s {
        Source::Machine(image, ..) => matches!(image.bytes(), ImageBytes::Elf(_)) && bound(image).abi().name == "sysv",
        Source::Bound(b, ..) => matches!(b.image.bytes(), ImageBytes::Elf(_)) && b.abi().name == "sysv",
        Source::Ir(_) | Source::Gba(..) => false,
    }) {
        return Err("only SysV ELF receipt packages support --canonical-inputs".into());
    }
    if o.force_original && (!has_receipts || property.is_some() || left_ax.is_some() || right_ax.is_some()
        || !o.ram.is_empty() || !o.init_reg.is_empty())
    {
        return Err("--force-original requires a behavioral comparison with receipts".into());
    }
    if o.check_callee_saved && (left_ax.is_some() || right_ax.is_some() || !o.ram.is_empty() || !o.init_reg.is_empty()) {
        return Err("--check-callee-saved is not supported with --axioms/--ram/--init-reg".into());
    }
    let has_axioms = left_ax.is_some() || right_ax.is_some();
    let has_pinned_ram = !o.ram.is_empty() || !o.init_reg.is_empty();
    let comparison = if !matched {
        claim::Comparison::new(claim::CompareVerdict::Unknown, unknown("contract", "subject kind, ABI or signature mismatch"))
    } else if let Some((kind, expression)) = property {
        property_report(sources, kind, expression)
    } else if has_axioms || has_pinned_ram {
        compare_with_axioms_cli(sources, &o, left_ax, right_ax)?
    } else {
        // Both sides constrain one domain. Specializing just the unbound
        // peer could exclude an encoded trap in the checked body.
        let x86 = BoundOptions {
            mxcsr: o.assume_default_mxcsr,
            include_exceptions: has_receipts || !o.canonical_inputs,
            ..settings()
        };
        behavioral(sources, &o, x86)?
    };
    let stage = if property.is_some() { "property" } else { "behavior" };
    let verdict = comparison.verdict;
    let mut report = comparison.report;
    if o.assume_default_mxcsr {
        report["mxcsr_premise"] = crate::verify::evidence::DEFAULT_MXCSR.into();
    }
    report["verdict"] = verdict.as_str().into();
    report["format"] = FORMAT.into();
    report["stage"] = stage.into();
    let code = verdict.exit_code();
    if o.format == TextFormat::Json {
        serde_json::to_writer(&mut *out, &report).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())?;
    } else {
        writeln!(out, "{} ({stage})", verdict.as_str()).map_err(|e| e.to_string())?;
        if let Some(obj) = report.as_object() {
            for (k, v) in obj {
                if !matches!(k.as_str(), "format" | "stage" | "verdict") {
                    writeln!(out, "{k}: {v}").map_err(|e| e.to_string())?;
                }
            }
        }
    }
    Ok(code)
}

fn property_report(sources: [Source<'_, '_>; 2], kind: CheckKind, expression: &str) -> claim::Comparison {
    let widths = match &sources {
        [Source::Ir((a, _)), Source::Ir((b, _))] => match compare::register_widths([a, b]) {
            Ok(bank) => Some(bank),
            Err(reason) => return claim::Comparison::new(claim::CompareVerdict::Unknown, unknown("contract", &reason)),
        },
        _ => None, // Machine subjects already share one architectural ABI.
    };
    let [left_side, right_side] = match kind.parse(None, expression) {
        Ok(query) => {
            let [left, right] = sources;
            [("left", left), ("right", right)].map(|(side, source)| {
                source.query(side, &query).unwrap_or_else(QuerySide::Error)
            })
        }
        Err(reason) => [QuerySide::Error(reason.clone()), QuerySide::Error(reason)],
    };
    let mut comparison = left_side
        .refusal_report()
        .or_else(|| right_side.refusal_report())
        .map(|refusal| claim::Comparison::new(claim::CompareVerdict::Unknown, refusal.clone()))
        .unwrap_or_else(|| claim::compare_properties(kind, left_side.summary(), right_side.summary()));
    let query_name = match kind {
        CheckKind::Reach => "--reach",
        CheckKind::Bounds => "--bounds",
        CheckKind::Assert => "--assert",
        CheckKind::DependsOn | CheckKind::Sink => unreachable!("compare supports reach, bounds, and assertions"),
    };
    let report = &mut comparison.report;
    report["contract"] = json!({
        "query":query_name, "expression":expression, "scope":"independent check verdicts only; no relational claim",
        "host":{"model":"check_byte_ram","canonical_48":false,
            "access":"aligned, nonwrapping byte RAM; no canonical-address check for memory or near targets",
            "immutable_store":"immutable bytes unchanged without faulting on immutability; other bytes updated"}
    });
    if let Some(bank) = widths { report["contract"]["register_widths"] = json!(bank); }
    report["left"] = left_side.into_report();
    report["right"] = right_side.into_report();
    comparison
}

fn compare_with_axioms_cli(
    sources: [Source<'_, '_>; 2],
    o: &Options,
    left_ax: Option<&str>,
    right_ax: Option<&str>,
) -> Result<claim::Comparison, String> {
    use ir_core::ast::{Bits, Endian, Width};
    use ir_sat::spec::{
        BinaryExit, Bus, Byte, Contract as SpecContract, ExactLimits, MemoryWord,
        Output, Region, RegionKind, WordInit,
        axioms::{AxiomVerdict, compare_with_axioms},
    };
    let has_axioms = left_ax.is_some() || right_ax.is_some();
    let mode_label = if has_axioms { "--axioms" } else { "--ram/--init-reg" };
    type LoadedAxiomSide = (claim::AxiomSubject, Option<std::sync::Arc<ir_sat::spec::SiteAxiomPlan>>, Vec<(u64, Vec<u8>)>, Vec<(u64, u64)>, ir_sat::receipt::Program);
    let [left_src, right_src] = sources;
    let mxcsr = o.assume_default_mxcsr;
    let load_side = |src: Source, ax_path: Option<&str>| -> Result<LoadedAxiomSide, String> {
        let Source::Machine(img, target, receipts, raw_opt) = src else {
            return Err(format!("{mode_label} requires two unpatched x86-64 ELF64 inputs (--left-elf and --right-elf), not IR or other images"));
        };
        if receipts.is_some() {
            return Err(format!("{mode_label} cannot be combined with --left-receipts or --right-receipts"));
        }
        let ImageBytes::Elf(elf_img) = img.bytes() else {
            return Err(format!("{mode_label} requires two x86-64 ELF64 inputs (--left-elf and --right-elf), not PE"));
        };
        let raw = raw_opt.ok_or_else(|| format!("{mode_label} requires original ELF64 bytes; use two unpatched --left-elf and --right-elf inputs"))?;
        let mut all_ro_ranges = Vec::new();
        let mut ro = Vec::new();
        for (base, bytes) in img.numeric().into_spans() {
            if bytes.is_empty() {
                continue;
            }
            let Some(end) = base.checked_add(bytes.len() as u64 - 1) else {
                continue;
            };
            all_ro_ranges.push((base, end));
            if bytes.len() <= 65536 {
                ro.push((base, bytes.to_vec()));
            }
        }
        let at = match target {
            Target::Symbol(name) => crate::inspect::executable::elf_symbol(elf_img, &name)?,
            Target::Entry(sel) => ir_index::GuestSite::resolve(bound(&img).abi(), sel)?.code().address(),
        };
        let lift = |pc| crate::verify::x86_program(elf_img, &raw, pc, mxcsr, 4096);
        let root_prog = lift(at).map_err(|e| e.to_string())?;
        let plan = if let Some(p) = ax_path {
            Some(crate::proof::load_site_axioms(Path::new(p), &root_prog, elf_img, lift)?.0)
        } else {
            None
        };
        let program = claim::AxiomSubject::elf(img.into_admitted(), raw, at)?;
        Ok((program, plan, ro, all_ro_ranges, root_prog))
    };
    let (l_prog, l_plan, l_ro, l_ro_ranges, l_mxcsr_prog) = load_side(left_src, left_ax)?;
    let (r_prog, r_plan, r_ro, r_ro_ranges, r_mxcsr_prog) = load_side(right_src, right_ax)?;
    let abi = &arch_common::abi::SYSV;
    let lifter = &arch_x86::X86 as &dyn arch_common::Lifter;
    let mut registers = std::collections::BTreeMap::new();
    for r in abi.args.iter().chain(abi.results).chain(abi.callee_saved) {
        if let Some(desc) = lifter.register(*r) {
            let w = desc.width;
            registers.insert(*r, WordInit::Full(w));
        }
    }
    // Seed any other architectural register read by the unsimplified lifted IR
    // (such as r10/r11, xmm*, ymm*h, flags) as a shared unconstrained entry value so
    // idioms like `vpxor ymm1, ymm1, ymm1` or `xor r10d, r10d` do not cut the path.
    let mut seed_reads = |func: &ir_core::ast::Function| {
        for block in &func.blocks {
            for inst in &block.insts {
                if let ir_core::ast::Op::ReadReg(r, _) = inst.op
                    && r != arch_common::registers::x86::RIP
                    && !registers.contains_key(&r)
                    && let Some(desc) = lifter.register(r)
                {
                    registers.insert(r, WordInit::Full(desc.width));
                }
            }
        }
    };
    seed_reads(l_mxcsr_prog.original().function());
    seed_reads(r_mxcsr_prog.original().function());
    for plan in [l_plan.as_deref(), r_plan.as_deref()].into_iter().flatten() {
        for body in plan.callee_bodies.values() {
            seed_reads(body);
        }
        for site in plan.sites.values() {
            if let ir_sat::spec::SiteAxiom::ConditionalDispatch { targets, .. } = site {
                for (_, body) in targets {
                    seed_reads(body);
                }
            }
        }
    }
    let observe_mode = o.observe.as_deref().unwrap_or("return");
    if has_axioms && observe_mode != "return" {
        return Err("call-site axioms support --observe return only; --ram spans already compare ordered writes in this mode".into());
    }
    if !matches!(observe_mode, "return" | "ram") {
        return Err(format!("{mode_label} in compare supports --observe return or ram, got {observe_mode:?}"));
    }
    if !o.zero_extend.is_empty() || o.left_table.is_some() || o.right_table.is_some() {
        return Err(format!("{mode_label} cannot be combined with --zero-extend, --left-table or --right-table"));
    }
    if o.check_callee_saved {
        return Err(format!("--check-callee-saved is not supported with {mode_label}"));
    }
    let limits = ExactLimits {
        max_blocks: o.max_blocks.unwrap_or(if has_axioms { 64 } else { ExactLimits::default().max_blocks }),
        ..ExactLimits::default()
    };
    // Align stack_base to 8 mod 16 so `frame_bytes` bytes lie strictly below `sp_entry`
    // while keeping SysV `sp_entry % 16 == 8` and reserving the 8-byte return slot separately.
    let stack_base = 0x7000_0008_u64;
    let (raw_stack_size, align_check) = if let Some(spec) = o.private_stack.as_deref() {
        let mut parts = spec.split(':');
        let sp_name = parts.next().ok_or("expected REG:BYTES:ALIGN[:RESIDUE]")?;
        let sp = check::register(sp_name, Some(lifter))?;
        if sp != arch_common::registers::x86::RSP {
            return Err(format!("{mode_label} requires rsp for --private-stack, for example rsp:256:16:8"));
        }
        let bytes = parts.next().and_then(|v| v.parse::<usize>().ok()).ok_or("invalid --private-stack frame size")?;
        let align = parts.next().and_then(|v| v.parse::<u64>().ok()).ok_or("invalid --private-stack alignment")?;
        let residue = match parts.next() {
            Some(v) => v.parse::<u64>().map_err(|_| "invalid --private-stack residue")?,
            None => 0,
        };
        if parts.next().is_some() {
            return Err("expected REG:BYTES:ALIGN[:RESIDUE]".into());
        }
        if !align.is_power_of_two() || residue >= align {
            return Err("--private-stack requires a power-of-two alignment and a smaller residue, for example rsp:256:16:8".into());
        }
        if (align < 16 && (8 % align) != residue) || (align >= 16 && (residue & 15) != 8) {
            return Err(format!("{mode_label}: --private-stack alignment and residue are incompatible with SysV entry rsp % 16 = 8; use ALIGN:RESIDUE 16:8"));
        }
        (bytes, Some((align, residue)))
    } else {
        (256, None)
    };
    if raw_stack_size < 16 {
        return Err(format!("{mode_label} stack size must be at least 16 bytes"));
    }
    let frame_bytes = raw_stack_size
        .checked_next_multiple_of(16)
        .ok_or_else(|| format!("{mode_label} --private-stack size overflows"))?;
    let stack_size = frame_bytes
        .checked_add(8)
        .ok_or_else(|| format!("{mode_label} --private-stack size overflows"))?;
    if stack_size > limits.max_bytes {
        return Err(format!(
            "{mode_label} stack size {stack_size} (frame {frame_bytes} + 8 return slot) exceeds mapped byte limit {}",
            limits.max_bytes
        ));
    }
    let stack_end = stack_base
        .checked_add(stack_size as u64)
        .ok_or_else(|| format!("{mode_label} stack address overflows"))?;
    let sp_entry = stack_base
        .checked_add(frame_bytes as u64)
        .ok_or_else(|| format!("{mode_label} stack entry pointer overflows"))?;
    if let Some((align, residue)) = align_check
        && (sp_entry % align) != residue
    {
        return Err(format!("{mode_label}: entry rsp {sp_entry:#x} is incompatible with --private-stack {align}:{residue}; use ALIGN:RESIDUE 16:8"));
    }
    let token = 0x0000_0000_0040_9000_u64;
    registers.insert(arch_common::registers::x86::RSP, WordInit::Fixed(Bits::from_u64(Width::B64, sp_entry)));
    let mut init_reg_records = Vec::with_capacity(o.init_reg.len());
    let mut seen_init_regs = BTreeSet::new();
    let mut saw_mxcsr = false;
    for spec in &o.init_reg {
        let (name, val_str) = spec.split_once(':').ok_or("expected REG:HEX for --init-reg")?;
        let reg = check::register(name, Some(lifter))?;
        if reg == arch_common::registers::x86::RSP {
            return Err(format!("--init-reg cannot override rsp under {mode_label} (return token is bound to entry rsp)"));
        }
        if !seen_init_regs.insert(reg) {
            return Err(format!("duplicate --init-reg for {name}"));
        }
        let w = lifter.register(reg).ok_or_else(|| format!("unknown register width for {name}"))?.width;
        if w.bits() > 64 {
            return Err(format!("--init-reg {name} width {w} exceeds 64 bits"));
        }
        let hex = val_str.strip_prefix("0x").or_else(|| val_str.strip_prefix("0X")).unwrap_or(val_str);
        let val = u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex value in --init-reg {spec}"))?;
        let max = u64::MAX >> (64 - w.bits());
        if val > max {
            return Err(format!("--init-reg {name} value {val:#x} exceeds {w} bits"));
        }
        if reg == arch_common::registers::x86::MXCSR {
            if mxcsr && (val & !0x603f) != 0x1f80 {
                return Err(format!(
                    "--init-reg mxcsr:{val:#x} conflicts with --assume-default-mxcsr (expected MXCSR & !0x603f == 0x1f80)"
                ));
            }
            saw_mxcsr = true;
        }
        registers.insert(reg, WordInit::Fixed(Bits::from_u64(w, val)));
        init_reg_records.push(json!({"reg": name, "value": format!("{val:#x}")}));
    }
    if mxcsr && !saw_mxcsr {
        return Err(
            "--assume-default-mxcsr with --ram/--init-reg requires an explicit --init-reg mxcsr:HEX matching MXCSR & !0x603f == 0x1f80 (e.g. mxcsr:0x1f80)".into(),
        );
    }
    let canonical_half = |lo: u64, hi: u64| {
        const LOW_MAX: u64 = 0x0000_7fff_ffff_ffff;
        const HIGH_MIN: u64 = 0xffff_8000_0000_0000;
        lo <= hi && (hi <= LOW_MAX || lo >= HIGH_MIN)
    };
    let mut total_mapped_bytes = stack_size;
    let mut parsed_ram = Vec::with_capacity(o.ram.len());
    let stack_last = stack_end - 1;
    for spec in &o.ram {
        let (addr_str, len_str) = spec.split_once(':').ok_or("expected ADDR:BYTES for --ram")?;
        let hex = addr_str.strip_prefix("0x").or_else(|| addr_str.strip_prefix("0X")).unwrap_or(addr_str);
        let base = u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex address in --ram {spec}"))?;
        let len = len_str.parse::<usize>().map_err(|_| format!("invalid byte length in --ram {spec}"))?;
        if len == 0 || len > limits.max_bytes {
            return Err(format!("--ram length {len} must be in 1..={}", limits.max_bytes));
        }
        let next_total = total_mapped_bytes
            .checked_add(len)
            .filter(|&sum| sum <= limits.max_bytes)
            .ok_or_else(|| format!("{mode_label} mapped bytes exceed limit {}", limits.max_bytes))?;
        let end = base.checked_add(len as u64 - 1).ok_or_else(|| format!("--ram region {spec} wraps"))?;
        if !canonical_half(base, end) {
            return Err(format!("--ram region {spec} crosses or lies in the noncanonical 48-bit hole"));
        }
        if base <= stack_last && stack_base <= end {
            return Err(format!("--ram region {spec} overlaps private stack {stack_base:#x}..={stack_last:#x}"));
        }
        if !has_axioms && parsed_ram.iter().any(|&(p_base, p_end, _)| base <= p_end && p_base <= end) {
            return Err(format!("--ram region {spec} overlaps another --ram span"));
        }
        total_mapped_bytes = next_total;
        parsed_ram.push((base, end, len));
    }
    if !has_axioms {
        // Never allow user-supplied mutable RAM (or the synthetic stack) to shadow immutable
        // loader bytes on either side (regardless of span size), which could hide differing bytes.
        for (side_name, ro_ranges) in [("left", &l_ro_ranges), ("right", &r_ro_ranges)] {
            for &(ro_base, ro_end) in ro_ranges {
                if ro_base <= stack_last && stack_base <= ro_end {
                    return Err(format!(
                        "private stack {stack_base:#x}..={stack_last:#x} overlaps {side_name} immutable span {ro_base:#x}..={ro_end:#x}"
                    ));
                }
                for &(r_base, r_end, _) in &parsed_ram {
                    if ro_base <= r_end && r_base <= ro_end {
                        return Err(format!(
                            "--ram region {r_base:#x}..={r_end:#x} overlaps {side_name} immutable span {ro_base:#x}..={ro_end:#x}"
                        ));
                    }
                }
            }
        }
    }
    if observe_mode == "ram" && parsed_ram.is_empty() {
        return Err("--observe ram with --init-reg requires at least one --ram ADDR:BYTES span".into());
    }
    let mut stack_bytes = vec![Byte::ANY; stack_size];
    stack_bytes[stack_size - 8..].copy_from_slice(&token.to_le_bytes().map(Byte::fixed));
    let mut regions = vec![Region::absolute(stack_base, stack_bytes, RegionKind::Ram)?];
    let ram_kind = if has_axioms { RegionKind::ObservedRam } else { RegionKind::Ram };
    for &(base, _, len) in &parsed_ram {
        regions.push(Region::absolute(base, vec![Byte::ANY; len], ram_kind)?);
    }
    const MAX_AUTO_RO_BYTES: usize = 32_768;
    let auto_ro_budget = MAX_AUTO_RO_BYTES.min(limits.max_bytes.saturating_sub(total_mapped_bytes));
    let mut auto_ro_used = 0usize;
    let r_ro_map: std::collections::BTreeMap<u64, &[u8]> = r_ro.iter().map(|(b, v)| (*b, v.as_slice())).collect();
    for (base, bytes) in l_ro {
        if bytes.is_empty() || r_ro_map.get(&base).copied() != Some(bytes.as_slice()) {
            continue;
        }
        let Some(end) = base.checked_add(bytes.len() as u64 - 1) else { continue };
        if !canonical_half(base, end) || auto_ro_used.saturating_add(bytes.len()) > auto_ro_budget {
            continue;
        }
        let overlaps = regions.iter().any(|r| {
            let start = r.absolute_base().expect("absolute comparison region");
            let r_end = start.saturating_add(r.bytes.len() as u64 - 1);
            base <= r_end && start <= end
        });
        if !overlaps {
            auto_ro_used += bytes.len();
            regions.push(Region::absolute(base, bytes.into_iter().map(Byte::fixed).collect(), RegionKind::ReadOnly)?);
        }
    }
    let mut obs_regs = std::collections::BTreeSet::new();
    for name in &o.registers {
        obs_regs.insert(check::register(name, Some(lifter))?);
    }
    if obs_regs.is_empty() && observe_mode == "return" {
        obs_regs.extend(abi.results.first().copied());
    }
    let observed_reg_names: Vec<String> = obs_regs
        .iter()
        .map(|&r| lifter.register(r).map_or_else(|| format!("r{}", r.0), |d| d.name.to_owned()))
        .collect();
    let mut outputs: Vec<(Output, Output)> = obs_regs
        .into_iter()
        .map(|r| (Output::Register(r), Output::Register(r)))
        .collect();
    if observe_mode == "ram" {
        for &(base, _, len) in &parsed_ram {
            let mut off = 0usize;
            while off < len {
                let rem = len - off;
                let (w, step) = if rem >= 8 { (Width::B64, 8) } else { (Width::B8, 1) };
                let word = MemoryWord::absolute(base + off as u64, w, Endian::Little)?;
                outputs.push((Output::Memory(word), Output::Memory(word)));
                off += step;
            }
        }
    }
    let contract = SpecContract {
        registers,
        regions,
        outputs,
        binary_exit: BinaryExit::Indirect(ir_core::provenance::Address { context: arch_common::registers::x86::LONG, pc: token }),
        binary_bus: Bus::Flat,
        spec_bus: Bus::Flat,
        site_axioms: l_plan,
        symbolic_undefined_flags: true,
        ..SpecContract::default()
    };
    if has_axioms {
        return claim::compare_axioms(&l_prog, &r_prog, &contract, r_plan, limits);
    }
    let ram_records: Vec<Value> = parsed_ram
        .iter()
        .map(|&(base, _, len)| json!({"base": format!("{base:#x}"), "bytes": len}))
        .collect();
    let mut premises = vec![
        format!("private_stack: {stack_base:#x}..={stack_last:#x} (frame={frame_bytes}B below entry rsp={sp_entry:#x})"),
        format!("return_slot: [{sp_entry:#x}]={token:#x} (required exit ctx=0 pc={token:#x})"),
    ];
    if mxcsr {
        premises.push("assume_default_mxcsr".to_owned());
    }
    for r in &init_reg_records {
        premises.push(format!("init_reg: {}={}", r["reg"].as_str().unwrap_or(""), r["value"].as_str().unwrap_or("")));
    }
    for &(base, _, len) in &parsed_ram {
        premises.push(format!("ram: {base:#x}:{len}"));
    }
    let contract_json = json!({
        "scope": "machine_pinned_ram",
        "observe": observe_mode,
        "observed_registers": observed_reg_names,
        "ram_spans": ram_records,
        "init_regs": init_reg_records,
        "private_stack": {"base": format!("{stack_base:#x}"), "frame_bytes": frame_bytes, "bytes": stack_size, "entry_rsp": format!("{sp_entry:#x}")},
        "return_slot": {"addr": format!("{sp_entry:#x}"), "value": format!("{token:#x}"), "exit_context": 0, "exit_pc": format!("{token:#x}")},
        "assume_default_mxcsr": mxcsr,
        "premises": premises,
        "limits": {"blocks": limits.max_blocks, "bytes": limits.max_bytes},
    });
    match compare_with_axioms(
        l_mxcsr_prog.original().function(),
        r_mxcsr_prog.original().function(),
        &contract,
        None,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, .. } => Ok(claim::Comparison::new(
            claim::CompareVerdict::Equivalent,
            json!({
                "verdict": "Equivalent",
                "trust": "Conditional",
                "status": "conditional",
                "scope": "machine_pinned_ram",
                "premises": premises,
                "contract": contract_json,
                "certificate": format!("{certificate:?}"),
            }),
        )),
        AxiomVerdict::ReplayedCounterexample(cex) => Ok(claim::Comparison::new(
            claim::CompareVerdict::Divergent,
            json!({
                "verdict": "Divergent",
                "status": "witnessed",
                "scope": "original_body_replay",
                "witness_provenance": "ReplayedOriginalBodies",
                "failure_kind": "ReplayedCounterexample",
                "binary_outputs": format!("{:?}", cex.binary_outputs),
                "spec_outputs": format!("{:?}", cex.spec_outputs),
                "contract": contract_json,
            }),
        )),
        AxiomVerdict::AbstractCountermodel {
            reasons,
            assignments,
            dispatched_target,
        } => Ok(claim::Comparison::new(
            claim::CompareVerdict::Unknown,
            json!({
                "verdict": "Unknown",
                "status": "unknown",
                "scope": "machine_pinned_ram",
                "witness_provenance": "Abstract",
                "failure_kind": "AbstractCountermodel",
                "reasons": reasons.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>(),
                "assignments": assignments.into_iter().map(|(k, v)| {
                    let text = match v.as_biguint() {
                        Some(u) => format!("0x{u:x}"),
                        None => format!("{:#x}", v.low_u64()),
                    };
                    (k, json!(text))
                }).collect::<serde_json::Map<_, _>>(),
                "dispatched_target": dispatched_target.map(|t| format!("{:#x}", t.pc)),
                "contract": contract_json,
            }),
        )),
    }
}

fn behavioral(sources: [Source<'_, '_>; 2], o: &Options, x86: BoundOptions) -> Result<claim::Comparison, String> {
    if !o.ram.is_empty() || !o.init_reg.is_empty() {
        return Err("--ram and --init-reg require a fixed-input comparison of two unpatched x86-64 ELF64 files".into());
    }
    let abi = match &sources[0] {
        Source::Ir(_) => None,
        Source::Machine(img, ..) => Some(bound(img).abi()),
        Source::Gba(..) => Some(&arch_common::abi::AAPCS),
        Source::Bound(bound, ..) => Some(bound.abi()),
    };
    let arch = abi.map(|a| if a.name == "aapcs" { &arch_gba::Gba as &dyn arch_common::Lifter } else { &arch_x86::X86 as &dyn arch_common::Lifter });
    let reg = |name| check::register(name, arch);
    let registers = observed_registers(abi, &o.registers, o.check_callee_saved, arch)?;
    if o.zero_extend.len() > 64 { return Err("at most 64 register premises".into()); }
    let mut zero_extend = BTreeMap::new();
    for spec in &o.zero_extend {
        let (name, bits) = spec.split_once(':').ok_or("--zero-extend expects REG:BITS")?;
        let bits = bits.parse::<u16>().map_err(|_| format!("--zero-extend expects a decimal bit count, got {bits:?}"))?;
        if zero_extend.insert(reg(name)?, bits).is_some() { return Err(format!("duplicate zero-extension for {name}")); }
    }
    let (private_stack, entry_stack_residue) = if let Some(stack) = &o.private_stack {
        let mut parts = stack.split(':');
        let sp = reg(parts.next().expect("register"))?;
        let frame = parts.next().and_then(|v| v.parse().ok()).ok_or("--private-stack expects REG:BYTES:ALIGN[:RESIDUE] with a decimal byte count")?;
        let alignment = parts.next().and_then(|v| v.parse().ok()).ok_or("--private-stack requires a decimal power-of-two alignment")?;
        let residue = match parts.next() {
            Some(v) => v.parse().map_err(|_| "--private-stack expects a decimal residue smaller than the alignment")?,
            None => 0,
        };
        if parts.next().is_some() { return Err("expected REG:BYTES:ALIGN[:RESIDUE]".into()); }
        (Some(PrivateStack { sp, frame, alignment }), residue)
    } else { (None, 0) };
    let entry_widths = registers.iter().chain(zero_extend.keys()).copied().chain(private_stack.map(|p| p.sp))
        .filter_map(|id| arch?.register(id).map(|desc| (id, desc.width))).collect();
    let mode = o.observe.as_deref().unwrap_or("return");
    let observe = match mode { "return" => Observe::Return, "events" => Observe::Events, "ram" => Observe::Ram,
        _ => return Err("--observe expects return, events or ram".into()) };
    let max_blocks = o.max_blocks.unwrap_or(64);
    if !(1..=256).contains(&max_blocks) { return Err("--max-blocks must be in 1..=256 for a relational comparison".into()); }
    let limits = RamLimits { max_blocks, ..RamLimits::default() };
    let [left, right] = sources;
    let c = Contract { registers, observe, private_stack, entry_stack_residue, entry_widths, zero_extend,
        canonical_48: o.canonical_inputs, canonical_stack: abi.is_some_and(|a| a.name != "aapcs"),
        force_original: o.force_original, ..Contract::default() };
    left.with_prepared("left",o.left_table.as_deref(),x86,c, |l,c| right.with_prepared("right",o.right_table.as_deref(),x86,c, |r,c| {
        compare_subjects(l, r, c, abi.map(|a| a.name), mode, limits)
    }))
}

fn projection_telemetry(t: &compare::ProjectionTelemetry) -> Value {
    let address = |a: ir_core::provenance::Address| json!({"context": a.context.0, "pc": format!("{:#x}", a.pc)});
    let counts = |c: &compare::ProjectionCounts| json!({
        "attempted": c.attempted, "failed_attempts": c.failed_attempts(),
        "projected_activations": c.projected_activations, "original_activations": c.original_activations,
        "refusals": c.refusals,
    });
    let mut report = counts(&t.totals());
    let mut sites = Vec::new();
    for (side, entries) in ["left", "right"].into_iter().zip(&t.sides) {
        for (&(caller, block, target), c) in entries {
            let mut row = counts(c);
            row["side"] = side.into();
            row["caller"] = address(caller);
            row["call_block"] = block.0.into();
            row["entry"] = address(target);
            sites.push(row);
        }
    }
    report["sites"] = sites.into();
    report
}

fn compare_subjects<'a>(l: Subject<'a, '_>, r: Subject<'a, '_>, mut c: Contract<'a>, abi: Option<&str>, mode: &str, limits: RamLimits) -> Result<claim::Comparison, String> {
    let describe = |s:&Subject<'_, '_>| json!({"label":s.label,
        "applications":s.applications,
        "l1_sha1":crate::inspect::target::hex_digest(arch_common::image_sha1(s.body.function().to_string().as_bytes())),
        "immutable_overlay":s.side.table.as_ref().map(|t| json!({"base":format!("{:#x}",t.base),"bytes":t.bytes}))});
    let subjects = [describe(&l),describe(&r)];
    c.sides = [l.side, r.side];
    let (outcome, stats) = l.body.compare_with_stats(r.body, &mut c, limits)?;
    let (verdict, mut report) = match outcome {
            Verdict::Equivalent(proof) => {
                fn describe(proof: Proof) -> Value {
                    match proof {
                        Proof::Complete => json!({"method":"complete_paths"}),
                        Proof::Specialized { residual_blocks } => json!({"method":"specialized_complete_paths","residual_blocks":residual_blocks}),
                        Proof::Lockstep { headers, equalities } => json!({"method":"lockstep_induction","headers":headers,"equalities":equalities}),
                        Proof::PhasedLockstep { headers, strides, equalities } => json!({"method":"phased_lockstep_induction","headers":headers,"strides":strides,"equalities":equalities}),
                        Proof::Conditional { premise, proof } => {
                            let mut value = describe(*proof);
                            value["premises"] = "Conditional".into();
                            value["premise_ids"] = json!([crate::verify::evidence::hex(premise.key().bytes())]);
                            value
                        }
                    }
                }
                let proof = describe(proof);
                (claim::CompareVerdict::Equivalent, json!({"verdict":"Equivalent","proof":proof}))
            }
            Verdict::Divergent(w) => {
                let mut report = divergence(&w, abi.map(|a| if a == "aapcs" { &arch_gba::Gba as &dyn arch_common::Lifter } else { &arch_x86::X86 as &dyn arch_common::Lifter }));
                if c.canonical_stack && !c.canonical_48 {
                    let has_trap = matches!(w.replay.left.exit, RamExit::Trap(_))
                        || matches!(w.replay.right.exit, RamExit::Trap(_))
                        || w.replay.left.events.iter().any(|(k, _)| format!("{k:?}").contains("Trap"))
                        || w.replay.right.events.iter().any(|(k, _)| format!("{k:?}").contains("Trap"));
                    if has_trap {
                        report["hint"] = "default x86-64 comparison is exception-inclusive (non-canonical rsp and undefined-flag traps retained); pass --canonical-inputs to compare under canonical inputs".into();
                    }
                }
                (claim::CompareVerdict::Divergent, report)
            }
            Verdict::Unknown { kind, reason } => {
                let mut report = unknown(kind, &reason);
                if abi.is_some_and(|a| a != "aapcs") && reason.contains("synthetic lift exit") {
                    report["hint"] = "inspect the reported PC with `custom-ir disasm --address 0xPC`; if an SSE/AVX instruction requires default MXCSR controls, pass --assume-default-mxcsr".into();
                }
                (claim::CompareVerdict::Unknown, report)
            }
    };
    report["subjects"] = subjects.into();
    report["projection_telemetry"] = projection_telemetry(&stats.projection_telemetry);
    report["contract"] = json!({
        "scope":match abi {
            Some("aapcs") => "GBA paired ELF/ROM L1 (flat-RAM replay, not cartridge bus alignment rounding); loader immutable bytes override mutable RAM",
            Some(_) if c.canonical_48 => "canonical-input x86-64 L1; nonwrapping access ranges and near targets sign-extended from bit 47",
            Some(_) => "exception-inclusive x86-64 L1; architectural address and near-target traps retained",
            None => "supplied L1; indirect jumps are terminal",
        },
        "abi":abi, "observe":mode, "abi_register_widths":c.entry_widths,
        "x86_domain":c.canonical_stack.then_some(if c.canonical_48 { "canonical_inputs" } else { "exception_inclusive" }),
        "zero_extended_from_bits":c.zero_extend,
        "inputs":"shared parameters by position, registers by id, mutable RAM by address, host reads by ordinal and width; devices/barriers replace registers by ordinal",
        "parameter_widths":l.body.function().params.iter().map(|p|p.width).collect::<Vec<_>>(),
        "return_widths":l.body.function().returns, "registers":c.registers.iter().map(|r|r.0).collect::<Vec<_>>(),
        "exit":"kind, trap reason, control target, returned values, selected nonfault registers, first fault address and access; no termination or multi-iteration canonical-trace existence claim for lockstep or phased lockstep proofs",
        "events":if c.observe == Observe::Return { "trap notifications at host ordinals" } else { "ordered notifications/inputs/devices/barriers with public RAM; devices/barriers also see all registers" },
        "memory":"flat 64-bit byte RAM; misalignment, wrapped accesses and writes overlapping side-local immutable overlays fault",
        "final_public_ram":c.observe == Observe::Ram,
        "private_stack":c.private_stack.map(|p|json!({"register":p.sp.0,"bytes":p.frame,"alignment":p.alignment,"residue":c.entry_stack_residue,
            "single_canonical_half":c.canonical_stack,
            "premise":if c.canonical_stack {
                "[SP-bytes,SP+8) nonwrapping and disjoint from immutable bytes on both sides; [SP-bytes,SP) hidden; aliases modeled"
            } else {
                "[SP-bytes,SP) nonwrapping and disjoint from immutable bytes on both sides; [SP-bytes,SP) hidden; aliases modeled"
            }})),
        "limits":{"blocks_per_segment":limits.max_blocks,"states_per_segment":limits.max_states,"ticks":limits.max_ticks,"gates":limits.max_gates}
    });
    Ok(claim::Comparison::new(verdict, report))
}

fn observed_registers(
    abi: Option<&arch_common::Abi<'_>>,
    explicit: &[String],
    check_callee_saved: bool,
    arch: Option<&dyn arch_common::Lifter>,
) -> Result<BTreeSet<RegId>, String> {
    if explicit.len() > 64 {
        return Err("at most 64 observed registers".into());
    }
    let mut registers = explicit
        .iter()
        .map(|name| check::register(name, arch))
        .collect::<Result<BTreeSet<_>, _>>()?;
    if (registers.is_empty() || check_callee_saved)
        && let Some(abi) = abi
    {
        registers.extend(abi.results.first());
    }
    if check_callee_saved {
        let abi = abi.ok_or("--check-callee-saved is not supported for standalone IR")?;
        registers.extend(callee_saved_gprs(abi)?);
    }
    Ok(registers)
}

fn callee_saved_gprs(abi: &arch_common::Abi<'_>) -> Result<Vec<RegId>, String> {
    match abi.name {
        "sysv" | "win64" | "aapcs" => Ok(abi.callee_saved.iter().copied().filter(|r| r.0 < 16).collect()),
        other => Err(format!("--check-callee-saved is not supported for ABI {other:?}")),
    }
}

fn bits(b: &Bits) -> Value { json!({"width_bits":b.width(),"value":b.to_string()}) }

fn registers(bank: &BTreeMap<RegId, Bits>) -> Value {
    Value::Object(bank.iter().map(|(r, b)| (format!("reg{}", r.0), bits(b))).collect())
}

fn execution(o: &RamOutcome, fault: Option<Fault>) -> Value {
    let exit = match &o.exit {
        RamExit::Return(values) => json!({"kind":"return","values":values.iter().map(bits).collect::<Vec<_>>()}),
        RamExit::IndirectJump(a) => json!({"kind":"indirect_jump","target":format!("{:#x}",a.pc),"context":a.context.0}),
        RamExit::Trap(reason) => json!({"kind":"trap","reason":format!("{reason:?}")}),
        RamExit::Fault => {
            let f = fault.expect("memory fault recorded by replay");
            json!({"kind":"fault","address":format!("{:#x}",f.address),"write":f.write,"access":f.access})
        }
    };
    let events: Vec<_> = o.events.iter().enumerate().map(|(i, (kind, value))| {
        let state = &o.host_state[&i];
        json!({"kind":format!("{kind:?}"),"value":value.as_ref().map(bits),"registers":registers(&state.registers),"public_ram":state.memory})
    }).collect();
    json!({"replayed_by":"ir-eval","exit":exit,"registers":registers(&o.registers),"events":events,"public_ram":o.memory})
}

fn divergence(d: &Divergence, arch: Option<&dyn arch_common::Lifter>) -> Value {
    let w = &d.replay;
    let describe = |bank: &BTreeMap<RegId, Bits>, values: &[Bits]| {
        bank.iter().map(|(&id, b)| format!("{} = {}", check::register_name(arch, id), check::hex(b)))
            .chain(values.iter().enumerate().map(|(i, b)| format!("[{i}] = {}", check::hex(b))))
            .collect::<Vec<_>>().join(", ")
    };
    let result = |o: &RamOutcome| match &o.exit {
        RamExit::Trap(reason) => format!("trap {reason:?}: {}", describe(&o.registers, &[])),
        RamExit::Return(v) => describe(&o.registers, v),
        RamExit::IndirectJump(_) | RamExit::Fault => describe(&o.registers, &[]),
    };
    json!({"verdict":"Divergent","first_difference":d.first,"witness_provenance":"original_body_replay","counterexample_kind":"ReplayedCounterexample",
        "witness":{"input":describe(&w.registers, &w.inputs),"left":result(&w.left),"right":result(&w.right)},
        "input":{"parameters":w.inputs.iter().map(bits).collect::<Vec<_>>(),"registers":registers(&w.registers),
            "ram":w.memory,"default_byte":w.default_byte,
            "host_reads":w.host_reads.iter().map(|(&(i,_),v)|json!({"ordinal":i,"bits":bits(v)})).collect::<Vec<_>>(),
            "host_registers":w.host_registers.iter().map(|(i,r)|json!({"ordinal":i,"registers":registers(r)})).collect::<Vec<_>>()},
        "left":execution(&w.left,d.faults[0]),"right":execution(&w.right,d.faults[1])})
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projection_sites_preserve_adjacent_high_half_pcs_and_contexts() {
        use ir_core::{ast::{BlockId, ContextId}, provenance::Address};
        let caller = Address { context: ContextId(3), pc: 0xffff_ffff_8000_1000 };
        let target = Address { context: ContextId(7), pc: caller.pc + 1 };
        let mut t = compare::ProjectionTelemetry::default();
        t.sides[1].entry((caller, BlockId(9), target)).or_default().attempted = 1;
        let row = &projection_telemetry(&t)["sites"][0];
        assert_eq!(row["caller"], json!({"context": 3, "pc": "0xffffffff80001000"}));
        assert_eq!(row["entry"], json!({"context": 7, "pc": "0xffffffff80001001"}));
    }

    #[test]
    fn callee_saved_gprs_match_abi_and_reject_unsupported() {
        let sysv = callee_saved_gprs(&arch_common::abi::SYSV).expect("sysv");
        assert_eq!(sysv, vec![RegId(3), RegId(4), RegId(5), RegId(12), RegId(13), RegId(14), RegId(15)]);
        assert!(!sysv.contains(&arch_common::registers::x86::FS_BASE));

        let win64 = callee_saved_gprs(&arch_common::abi::WIN64).expect("win64");
        assert_eq!(
            win64,
            vec![RegId(3), RegId(4), RegId(5), RegId(6), RegId(7), RegId(12), RegId(13), RegId(14), RegId(15)]
        );
        assert!(!win64.contains(&arch_common::registers::x86::GS_BASE));
        assert!(win64.iter().all(|r| r.0 < 16));

        let aapcs = callee_saved_gprs(&arch_common::abi::AAPCS).expect("aapcs");
        assert_eq!(
            aapcs,
            vec![RegId(4), RegId(5), RegId(6), RegId(7), RegId(8), RegId(9), RegId(10), RegId(11), RegId(13)]
        );

        let err = callee_saved_gprs(&arch_common::abi::O32).expect_err("o32 unsupported");
        assert!(err.contains("o32"), "{err}");

        let mut out = Vec::new();
        let cli_err = cli(
            vec!["--check-callee-saved".into(), "--left-ir".into(), "a".into(), "--right-ir".into(), "b".into()],
            &mut out,
        )
        .expect_err("must require --base-vs-patch");
        assert!(cli_err.contains("--base-vs-patch"), "{cli_err}");

        // Exercise the production register-selection helper directly.
        let with_flag = observed_registers(
            Some(&arch_common::abi::SYSV),
            &["rbx".into()],
            true,
            Some(&arch_x86::X86),
        )
        .expect("observed registers with check_callee_saved");
        assert!(with_flag.contains(&RegId(0)), "rax must remain observed when --check-callee-saved is set");
        assert!(with_flag.contains(&RegId(3)), "rbx must remain observed");
        for r in &sysv {
            assert!(with_flag.contains(r), "missing callee-saved reg {r:?}");
        }
        let without_flag = observed_registers(
            Some(&arch_common::abi::SYSV),
            &["rbx".into()],
            false,
            Some(&arch_x86::X86),
        )
        .expect("observed registers without check_callee_saved");
        assert_eq!(without_flag, BTreeSet::from([RegId(3)]));

        // Early --axioms rejection fires before loading sides.
        let ax_err = run(
            [
                Source::Ir(standalone::inline("fn @a() -> () { entry: ret }").expect("a")),
                Source::Ir(standalone::inline("fn @b() -> () { entry: ret }").expect("b")),
            ],
            Options {
                check_callee_saved: true,
                axioms: Some("unused.json".into()),
                ..Options::default()
            },
            &mut out,
        )
        .expect_err("must reject --check-callee-saved with --axioms before loading sides");
        assert_eq!(ax_err, "--check-callee-saved is not supported with --axioms/--ram/--init-reg");
    }
}
