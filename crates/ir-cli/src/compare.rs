//! The CLI owns paths. The MCP entry accepts only two bounded, verified IR texts.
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
Usage: custom-ir compare --left-ir FILE --right-ir FILE [OPTIONS]
       custom-ir compare --left-elf FILE --left-symbol NAME --right-elf FILE --right-symbol NAME [OPTIONS]
       custom-ir compare --left-gba-elf FILE --left-gba-rom FILE --left-symbol NAME --right-gba-elf FILE --right-gba-rom FILE --right-symbol NAME [OPTIONS]
Each side also accepts --SIDE-pe FILE, --SIDE-entry 0xPC instead of a symbol, --SIDE-mode arm|thumb (GBA), and --SIDE-base HEX.
Compare supplied L1, closed canonical x86-64 discovery L1, or GBA paired ELF/ROM L1 of one ABI, not whole images.
Stage 1: independent properties (check host)
  --assert BLOCK:FORMULA | --bounds BLOCK:OPERAND | --reach BLOCK
      Independent check queries with byte RAM, synthesis and required site witnesses.
      No 48-bit canonical-address checks on memory or near targets. Accesses must
      be aligned and nonwrapping. Stores leave immutable bytes unchanged without
      faulting on immutability; other bytes in the same store are updated.
      Agreement concerns only this property, not behavioral equivalence.
      DifferentOuterBounds compares enclosures only, not exact reachable ranges.
Stage 2: relational behavior
  --left-receipts DIR            Recheck a v3 package against the left ELF/PE.
  --right-receipts DIR           Independently recheck against the right ELF/PE.
  For binaries, nonwrapping access ranges and near targets must be 48-bit
  canonical. Wrapping accesses fault. Immutable loader bytes override shared
  mutable RAM on each side; any store overlapping immutable bytes faults.
  --observe return|events|ram     Cumulative: exit including target, returned values,
      selected registers and first memory fault; then ordered host events with public
      snapshots; then final public RAM. Default return. Host reads match by (ordinal, width).
  --register REG                 Repeatable; defaults to first ABI result for binaries,
      no registers for standalone IR. Use regN or an architectural name for binaries.
  --zero-extend REG:BITS         Repeatable entry premise: bits above the low BITS are zero.
      For narrow arguments only when guaranteed by the caller, never inferred.
  --private-stack REG:BYTES:ALIGN[:RESIDUE] Hide [entry SP - BYTES, SP); SP % ALIGN == RESIDUE (default 0)
      with room for that frame and 8 bytes above it, disjoint from immutable bytes. Aliases still modeled.
      For binaries [SP - BYTES, SP + 8) must lie in one 48-bit canonical half.
  --left-table ADDR:DATA         Immutable overlay at hexadecimal ADDR. DATA: hex bytes
  --right-table ADDR:DATA        for IR, decimal byte count from loader read-only ranges
      for ELF/PE. Symbolic reads use exact bytes within the segment work budget.
  --max-blocks N                 Per path or induction segment, 1..256 (default 64)
  --axioms FILE.json             Bind typed Axiom/ConditionalDispatch premises to both sides
  --left-axioms FILE.json        Bind typed Axiom/ConditionalDispatch premises to the left side
  --right-axioms FILE.json       Bind typed Axiom/ConditionalDispatch premises to the right side
  --ram ADDR:BYTES               Repeatable writable observed RAM span for --axioms comparisons
  --init-reg REG:HEX             Repeatable fixed entry register value for --axioms comparisons
  --format text|json             Default text. Status 0 proof/agreement, 1 difference or
      failed assertion, 2 unknown/error. No termination or multi-iteration
      canonical-trace existence claim for lockstep proofs.";

const FORMAT: &str = "custom-ir-compare-v1";
pub(super) const MAX_INLINE_BLOCKS: usize = 256;
pub(super) const MAX_INLINE_INSTS: usize = 2048;

fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(deserializer: D) -> Result<Option<T>, D::Error> {
    T::deserialize(deserializer).map(Some)
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Options {
    #[serde(deserialize_with = "present")]
    observe: Option<String>,
    registers: Vec<String>,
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
    #[serde(deserialize_with = "present")]
    axioms: Option<String>,
    #[serde(deserialize_with = "present")]
    left_axioms: Option<String>,
    #[serde(deserialize_with = "present")]
    right_axioms: Option<String>,
    ram: Vec<String>,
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
pub(crate) struct SideRequest {
    #[serde(default)]
    pub ir: Option<String>,
    #[serde(default)]
    pub elf: Option<String>,
    #[serde(default)]
    pub pe: Option<String>,
    #[serde(default)]
    pub base: Option<String>,
    #[serde(default)]
    pub gba_elf: Option<String>,
    #[serde(default)]
    pub gba_rom: Option<String>,
    #[serde(default)]
    pub mode: Option<String>,
    #[serde(default)]
    pub symbol: Option<String>,
    #[serde(default)]
    pub entry: Option<String>,
    #[serde(default)]
    pub receipts: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CompareRequest {
    pub left: SideRequest,
    pub right: SideRequest,
    #[serde(default, deserialize_with = "options_object")]
    pub options: Options,
}

impl SideRequest {
    fn into_input(self) -> Result<Input, String> {
        let mut image = image_bytes::Options::default();
        if let Some(elf) = self.elf { image.take("--elf", &mut std::iter::once(elf).peekable())?; }
        if let Some(pe) = self.pe { image.take("--pe", &mut std::iter::once(pe).peekable())?; }
        if let Some(base) = self.base { image.take("--base", &mut std::iter::once(base).peekable())?; }
        let target = match (self.symbol, self.entry) {
            (Some(s), None) => Some(Target::Symbol(s)),
            (None, Some(e)) => Some(Target::Entry(ir_index::overlay::PcSelector::parse(&e).ok_or("expected hexadecimal entry")?)),
            (None, None) => None,
            (Some(_), Some(_)) => return Err("choose symbol or entry, not both".into()),
        };
        let mode = self.mode.as_deref().map(|m| match m {
            "arm" => Ok(arch_common::registers::gba::ARM),
            "thumb" => Ok(arch_common::registers::gba::THUMB),
            _ => Err(format!("expected arm or thumb, got {m:?}")),
        }).transpose()?;
        Ok(Input { ir: self.ir, image, gba_elf: self.gba_elf, gba_rom: self.gba_rom, mode, target, receipts: self.receipts, keep_raw: false })
    }
}

pub(crate) fn run_request(request: CompareRequest, out: &mut impl Write) -> Result<u8, String> {
    let any_ax = request.options.left_axioms.is_some()
        || request.options.right_axioms.is_some()
        || request.options.axioms.is_some();
    let mut l_in = request.left.into_input()?;
    let mut r_in = request.right.into_input()?;
    l_in.keep_raw = any_ax;
    r_in.keep_raw = any_ax;
    run([l_in.load()?, r_in.load()?], request.options, out)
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
    keep_raw: bool,
}

impl Input {
    fn load(self) -> Result<Source, String> {
        match (self.ir, self.image.is_set(), self.gba_elf, self.gba_rom, self.target) {
            (Some(path), false, None, None, None) if self.receipts.is_none() && self.mode.is_none() => {
                Ok(Source::Ir(standalone::load(Path::new(&path))?))
            }
            (None, true, None, None, Some(target)) if self.mode.is_none() => {
                let (image, raw) = self.image.load_for_project(self.receipts.is_some() || self.keep_raw)?;
                Ok(Source::Machine(Box::new(image.ok_or("missing image")?), target, self.receipts, raw))
            }
            (None, false, Some(elf_path), Some(rom_path), Some(target)) => {
                let elf_bytes = ir_core::io::read_file(Path::new(&elf_path), gba_image::MAX_ELF_BYTES)
                    .map_err(|e| format!("{elf_path}: {e}"))?;
                let rom_bytes = ir_core::io::read_file(Path::new(&rom_path), gba_image::MAX_ROM_BYTES)
                    .map_err(|e| format!("{rom_path}: {e}"))?;
                let parsed = gba_image::parse_elf(&elf_bytes)?;
                let _ = gba_image::ExecutableRom::new(&parsed, &rom_bytes)?;
                let digest = crate::inspect::target::hex_digest(arch_common::image_sha1(&rom_bytes));
                let image = Image::Real { digest, bytes: rom_bytes, elf: Some(elf_bytes), path: std::path::PathBuf::from(&rom_path) };
                Ok(Source::Gba(Box::new(image), target, self.mode, self.receipts))
            }
            _ => Err("each side needs one IR file, one ELF/PE, or one paired GBA ELF+ROM with a symbol or entry".into()),
        }
    }
}

enum Source {
    Ir((Function, Names)),
    Machine(Box<Image>, Target, Option<String>, Option<Vec<u8>>),
    Gba(Box<Image>, Target, Option<ir_core::ast::ContextId>, Option<String>),
}

fn bound(image: &Image) -> BoundImage<'_, '_> {
    BoundImage { image, readonly: None, cartridge: None, receipts: None, project_data: None }
}

fn settings() -> BoundOptions { BoundOptions { ordinary_ram: true, ..BoundOptions::default() } }

impl Source {
    fn query(self, which: &str, query: &CheckQuery<'_>) -> Result<Value, String> {
        let mut bytes = Vec::new();
        let settings = BoundOptions { synthesize: true, require_reachable: true, ..settings() };
        let request = CheckRequest::new(std::slice::from_ref(query), settings, TextFormat::Json);
        match self {
            Self::Ir(pair) => {
                let request = request.validate_inline(ProofPolicy::Local)?;
                check::check_inline(&mut bytes, pair, request)?
            }
            Self::Machine(img, target, receipts, raw) => {
                let package = receipts.zip(raw);
                let session = match package.as_ref().map(|(dir,raw)|check::Session::load(Path::new(dir),&img,None,Some(raw),None)).transpose() {
                    Ok(session) => session,
                    Err(why) => return Ok(receipt_refusal(which, &why)),
                };
                let mut bound = bound(&img);
                bound.receipts = session.as_ref();
                let request = request.validate_image(&bound, ProofPolicy::Local)?;
                match BoundImage::check(&mut bytes, target.root(&img)?, request, None) {
                    Ok(result) => result,
                    Err(check::AnalysisError::Receipt(why)) => return Ok(receipt_refusal(which, &why)),
                    Err(check::AnalysisError::Message(reason)) => return Err(reason),
                }
            }
            Self::Gba(img, target, mode, receipts) => {
                let Image::Real { bytes: rom, elf: Some(elf_bytes), .. } = img.as_ref() else {
                    return Err("missing GBA ELF/ROM".into());
                };
                let parsed = gba_image::parse_elf(elf_bytes)?;
                let cart = gba_image::ExecutableRom::new(&parsed, rom)?;
                let session = match receipts.as_ref().map(|dir| check::Session::load(Path::new(dir), &img, Some(&cart), None, None)).transpose() {
                    Ok(session) => session,
                    Err(why) => return Ok(receipt_refusal(which, &why)),
                };
                let mut bound = bound(&img);
                bound.cartridge = Some(&cart);
                bound.receipts = session.as_ref();
                let root = resolve_gba_root(&cart, &target, mode)?;
                let request = request.validate_image(&bound, ProofPolicy::Local)?;
                match BoundImage::check(&mut bytes, root, request, None) {
                    Ok(result) => result,
                    Err(check::AnalysisError::Receipt(why)) => return Ok(receipt_refusal(which, &why)),
                    Err(check::AnalysisError::Message(reason)) => return Err(reason),
                }
            }
        };
        serde_json::from_slice(&bytes).map_err(|e| e.to_string())
    }

    fn with_prepared(self, which: &str, table: Option<&str>, contract: Contract<'static>,
        f: impl FnOnce(Subject<'_>, Contract<'static>) -> Result<Value, String>) -> Result<Value, String> {
        match self {
            Self::Ir((function, _)) => {
                let label = format!("standalone IR (@{})", function.name);
                let side = Side { table: overlay(table, None)?, ..Side::default() };
                f(Subject { label: &label, function: &function, side, open: None, calls:None, applications:json!([]) },contract)
            }
            Self::Machine(img, target, receipts, raw) => {
                let package = receipts.zip(raw);
                let image = bound(&img);
                image.with_subject(target.root(&img)?, settings(), false, |subject, _, _| {
                    let readonly = subject.prepared.readonly();
                    let side = Side { table: overlay(table, Some((image.abi(), readonly)))?, image: readonly.into() };
                    if let Some((dir,raw)) = package {
                        let entry = subject.entry.ok_or("missing machine entry")?;
                        let (calls,applications) = match check::Session::load(Path::new(&dir),&img,None,Some(&raw),None)
                            .and_then(|session| session.ram(&img,None,entry,ir_sat::receipt::RamHost::Comparison(&contract,&side))) {
                            Ok(value) => value,
                            Err(reason) => return Ok(receipt_refusal(which, &reason)),
                        };
                        // Check transfers on the same relifted, unexpanded originals
                        // used for dispatch. Discovery block numbers are not site IDs.
                        if let Err(why) = calls.check_call_coverage() { return Ok(receipt_refusal(which, &why)); }
                        f(Subject { label:&subject.label, function:calls.original(), open:None, side, calls:Some(&calls), applications },contract)
                    } else {
                        let open = check::open_transfer(subject, image.abi())?.map(|issue| issue.to_string());
                        f(Subject { label:&subject.label, function:subject.prepared.function(), open, side, calls:None, applications:json!([]) },contract)
                    }
                })
            }
            Self::Gba(img, target, mode, receipts) => {
                let Image::Real { bytes: rom, elf: Some(elf_bytes), .. } = img.as_ref() else {
                    return Err("missing GBA ELF/ROM".into());
                };
                let parsed = gba_image::parse_elf(elf_bytes)?;
                let cart = gba_image::ExecutableRom::new(&parsed, rom)?;
                let mut image = bound(&img);
                image.cartridge = Some(&cart);
                let root = resolve_gba_root(&cart, &target, mode)?;
                image.with_subject(root, settings(), false, |subject, _, _| {
                    let readonly = subject.prepared.readonly();
                    let side = Side { table: overlay(table, Some((image.abi(), readonly)))?, image: readonly.into() };
                    if let Some(dir) = receipts {
                        let entry = subject.entry.ok_or("missing GBA entry")?;
                        let (calls, applications) = match check::Session::load(Path::new(&dir), &img, Some(&cart), None, None)
                            .and_then(|session| session.ram(&img, Some(&cart), entry, ir_sat::receipt::RamHost::Comparison(&contract, &side))) {
                            Ok(value) => value,
                            Err(reason) => return Ok(receipt_refusal(which, &reason)),
                        };
                        if let Err(why) = calls.check_call_coverage() { return Ok(receipt_refusal(which, &why)); }
                        f(Subject { label: &subject.label, function: calls.original(), open: None, side, calls: Some(&calls), applications }, contract)
                    } else {
                        let open = check::open_transfer(subject, image.abi())?.map(|issue| issue.to_string());
                        f(Subject { label: &subject.label, function: subject.prepared.function(), open, side, calls: None, applications: json!([]) }, contract)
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

struct Subject<'a> {
    label: &'a str,
    function: &'a Function,
    open: Option<String>,
    side: Side<'a>,
    calls: Option<&'a ir_sat::receipt::RamPlan>,
    applications: Value,
}

fn overlay(text: Option<&str>, image: Option<(&arch_common::Abi<'_>, &ir_passes::ReadOnlyImage<'_>)>) -> Result<Option<Table>, String> {
    let Some(text) = text else { return Ok(None); };
    let (address, data) = text.split_once(':').ok_or("expected table ADDR:DATA")?;
    let mut base = image_bytes::parse_address(address).ok_or("invalid table address")?;
    let bytes = if let Some((abi, image)) = image {
        let n = data.parse::<usize>().ok().filter(|n| (1..=compare::SEGMENT_WORK).contains(n)).ok_or("invalid table length")?;
        base = ir_index::GuestDataAddr::span(abi, base, n as u64)?.get();
        image.ranges().iter().find_map(|&(at, bytes)| {
            let start = usize::try_from(base.checked_sub(at)?).ok()?;
            bytes.get(start..)?.get(..n)
        }).ok_or("table is not wholly in a loader read-only span")?.to_vec()
    } else {
        if data.is_empty() || data.len() > 2 * compare::SEGMENT_WORK || !data.len().is_multiple_of(2)
            || !data.bytes().all(|b| b.is_ascii_hexdigit()) { return Err("invalid hexadecimal table bytes".into()); }
        (0..data.len()).step_by(2).map(|i| u8::from_str_radix(&data[i..i+2], 16).expect("hex byte")).collect()
    };
    Ok(Some(Table { base, bytes }))
}

fn set(slot: &mut Option<Target>, value: Target, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() { return Err(format!("repeated or conflicting {flag}")); }
    Ok(())
}

pub(super) fn cli(args: Vec<String>, out: &mut impl Write) -> Result<u8, String> {
    let mut inputs = [Input::default(), Input::default()];
    let mut o = Options::default();
    let mut args = args.into_iter();
    let mut seen = BTreeSet::new();
    while let Some(flag) = args.next() {
        if !matches!(flag.as_str(), "--register" | "--zero-extend" | "--ram" | "--init-reg") && !seen.insert(flag.clone()) { return Err(format!("repeated {flag}")); }
        let value = image_bytes::value(&flag, &mut args)?;
        match flag.as_str() {
            "--format" => o.format = match value.as_str() {
                "text" => TextFormat::Text, "json" => TextFormat::Json, _ => return Err("expected text or json".into()),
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
            "--max-blocks" => o.max_blocks = Some(value.parse().map_err(|_| "invalid block limit")?),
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
    let [mut l, mut r] = inputs;
    let any_ax = o.left_axioms.is_some() || o.right_axioms.is_some() || o.axioms.is_some();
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

fn run(sources: [Source; 2], o: Options, out: &mut impl Write) -> Result<u8, String> {
    let mut queries = [(CheckKind::Assert, &o.assert), (CheckKind::Bounds, &o.bounds), (CheckKind::Reach, &o.reach)].into_iter()
        .filter_map(|(kind, query)| query.as_deref().map(|query| (kind, query)));
    let property = queries.next();
    if queries.next().is_some() || property.is_some() && (o.private_stack.is_some() || !o.registers.is_empty()
        || !o.zero_extend.is_empty() || o.left_table.is_some() || o.right_table.is_some() || o.max_blocks.is_some() || o.observe.is_some()
        || o.axioms.is_some() || o.left_axioms.is_some() || o.right_axioms.is_some()
        || !o.ram.is_empty() || !o.init_reg.is_empty()) {
        return Err("select a single shared query or a behavioral contract, not both".into());
    }
    let left_ax = o.left_axioms.as_deref().or(o.axioms.as_deref());
    let right_ax = o.right_axioms.as_deref().or(o.axioms.as_deref());
    let matched = match &sources {
        [Source::Ir((a, _)), Source::Ir((b, _))] => a.params.iter().map(|p| p.width).eq(b.params.iter().map(|p| p.width)) && a.returns == b.returns,
        [Source::Machine(a, ..), Source::Machine(b, ..)] => bound(a).abi().name == bound(b).abi().name,
        [Source::Gba(..), Source::Gba(..)] => true,
        _ => false,
    };
    let mut report = if !matched { unknown("contract", "subject kind, ABI or signature mismatch") }
        else if let Some((kind, expression)) = property { property_report(sources, kind, expression) }
        else if left_ax.is_some() || right_ax.is_some() { compare_with_axioms_cli(sources, &o, left_ax, right_ax)? }
        else { behavioral(sources, &o)? };
    report["format"] = FORMAT.into();
    report["stage"] = if property.is_some() { "property" } else { "behavior" }.into();
    let verdict = report["verdict"].as_str().expect("verdict");
    let code = match verdict { "Equivalent" | "Agreement" => 0, "Unknown" => 2, _ => 1 };
    if o.format == TextFormat::Json {
        serde_json::to_writer(&mut *out, &report).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())?;
    } else {
        writeln!(out, "{verdict} ({})", report["stage"].as_str().expect("stage")).map_err(|e| e.to_string())?;
        for (k, v) in report.as_object().expect("report") {
            if !matches!(k.as_str(), "format" | "stage" | "verdict") { writeln!(out, "{k}: {v}").map_err(|e| e.to_string())?; }
        }
    }
    Ok(code)
}

fn property_report(sources: [Source; 2], kind: CheckKind, expression: &str) -> Value {
    let widths = match &sources {
        [Source::Ir((a, _)), Source::Ir((b, _))] => match compare::register_widths([a, b]) {
            Ok(bank) => Some(bank),
            Err(reason) => return unknown("contract", &reason),
        },
        _ => None, // Machine subjects already share one architectural ABI.
    };
    let error = |reason: &str| json!({"verdict":"error","error":reason});
    let [l, r] = match kind.parse(None, expression) {
        Ok(query) => {
            let [left, right] = sources;
            [("left", left), ("right", right)].map(|(side,source)| source.query(side,&query).unwrap_or_else(|reason| error(&reason)))
        }
        Err(reason) => [error(&reason), error(&reason)],
    };
    let mut report = [&l,&r].into_iter().find(|v| v["blocker"]["kind"] == "receipt")
        .cloned().unwrap_or_else(|| property_verdict(kind, &l, &r));
    let query_name = match kind {
        CheckKind::Reach => "--reach",
        CheckKind::Bounds => "--bounds",
        CheckKind::Assert => "--assert",
        CheckKind::DependsOn | CheckKind::Sink => unreachable!("compare supports reach, bounds, and assertions"),
    };
    report["contract"] = json!({
        "query":query_name, "expression":expression, "scope":"independent check verdicts only; no relational claim",
        "host":{"model":"check_byte_ram","canonical_48":false,
            "access":"aligned, nonwrapping byte RAM; no canonical-address check for memory or near targets",
            "immutable_store":"immutable bytes unchanged without faulting on immutability; other bytes updated"}
    });
    if let Some(bank) = widths { report["contract"]["register_widths"] = json!(bank); }
    report["left"] = l;
    report["right"] = r;
    report
}

fn property_verdict(kind: CheckKind, l: &Value, r: &Value) -> Value {
    let a = &l["observations"][0];
    let b = &r["observations"][0];
    let status = |side: &Value| match side["verdict"].as_str() {
        Some("holds") => Some(true), Some("refuted") => Some(false), _ => None,
    };
    match (status(l), status(r)) {
        (Some(_), Some(_)) if !matches!(kind, CheckKind::Reach) && (a["site_reachability"] != "witnessed" || b["site_reachability"] != "witnessed") =>
            unknown("reachability", "both observation sites require concrete witnesses"),
        (Some(true), Some(true)) if matches!(kind, CheckKind::Bounds) && a["outer"] != b["outer"] => {
            if [a, b].iter().all(|row| row["projection_exact"] == true && row["verdict"] == "complete_bounds") {
                json!({"verdict":"DifferentBounds"})
            } else {
                json!({"verdict":"DifferentOuterBounds","note":"Unequal outer enclosures do not establish different reachable ranges."})
            }
        }
        (Some(true), Some(true)) => json!({"verdict":"Agreement"}),
        (Some(false), Some(false)) => json!({"verdict":"BothFailed"}),
        (Some(false), Some(true)) => json!({"verdict":"LeftFailed"}),
        (Some(true), Some(false)) => json!({"verdict":"RightFailed"}),
        _ => unknown("property", "at least one independent check was inconclusive"),
    }
}

fn compare_with_axioms_cli(
    sources: [Source; 2],
    o: &Options,
    left_ax: Option<&str>,
    right_ax: Option<&str>,
) -> Result<Value, String> {
    use ir_core::ast::{Bits, Width};
    use ir_sat::spec::{
        BinaryExit, Bus, Byte, Contract as SpecContract, ExactLimits, Output, Region, RegionKind, WordInit,
        axioms::{AxiomVerdict, compare_with_axioms},
    };
    type LoadedAxiomSide = (ir_sat::receipt::Program, Option<std::sync::Arc<ir_sat::spec::SiteAxiomPlan>>, Vec<Value>, Vec<(u64, Vec<u8>)>);
    let [left_src, right_src] = sources;
    let load_side = |src: Source, ax_path: Option<&str>| -> Result<LoadedAxiomSide, String> {
        let Source::Machine(img, target, _, raw_opt) = src else {
            return Err("--axioms in compare requires x86-64 ELF64 sides".into());
        };
        let Image::Elf(elf_img) = img.as_ref() else {
            return Err("--axioms in compare currently requires x86-64 ELF64 sides".into());
        };
        let raw = raw_opt.ok_or("missing ELF64 image bytes for axiom binding")?;
        let ro: Vec<(u64, Vec<u8>)> = elf_img
            .readonly(crate::image_bytes::ReadonlyPurpose::EvalNumeric)
            .into_iter()
            .filter(|&(base, bytes)| !bytes.is_empty() && bytes.len() <= 65536 && base.checked_add(bytes.len() as u64 - 1).is_some())
            .map(|(base, bytes)| (base, bytes.to_vec()))
            .collect();
        let at = match target {
            Target::Symbol(name) => crate::inspect::executable::elf_symbol(elf_img, &name)?,
            Target::Entry(sel) => ir_index::GuestSite::resolve(bound(&img).abi(), sel)?.code().address(),
        };
        let lift = |pc| crate::verify::x86_program(elf_img, &raw, pc, 4096);
        let program = lift(at).map_err(|e| e.to_string())?;
        let (plan, descs) = if let Some(p) = ax_path {
            let (plan, descs) = crate::proof::load_site_axioms(Path::new(p), &program, lift)?;
            (Some(plan), descs)
        } else {
            (None, Vec::new())
        };
        Ok((program, plan, descs, ro))
    };
    let (l_prog, l_plan, l_descs, l_ro) = load_side(left_src, left_ax)?;
    let (r_prog, r_plan, r_descs, r_ro) = load_side(right_src, right_ax)?;
    let abi = &arch_common::abi::SYSV;
    let lifter = &arch_x86::X86 as &dyn arch_common::Lifter;
    let mut registers = std::collections::BTreeMap::new();
    for r in abi.args.iter().chain(abi.results).chain(abi.callee_saved) {
        if let Some(desc) = lifter.register(*r) {
            let w = desc.width;
            registers.insert(*r, WordInit::Range { width: w, lo: 0, hi: u64::MAX >> (64 - w.bits()) });
        }
    }
    if !matches!(o.observe.as_deref(), None | Some("return")) {
        return Err("--axioms in compare currently supports --observe return only".into());
    }
    if !o.zero_extend.is_empty() || o.left_table.is_some() || o.right_table.is_some() {
        return Err("--axioms in compare does not support --zero-extend or --left-table/--right-table yet".into());
    }
    let stack_base = 0x7000_0000_u64;
    let raw_stack_size = if let Some(spec) = o.private_stack.as_deref() {
        let mut parts = spec.split(':');
        let sp_name = parts.next().ok_or("expected REG:BYTES:ALIGN[:RESIDUE]")?;
        let sp = check::register(sp_name, Some(lifter))?;
        if sp != arch_common::registers::x86::RSP {
            return Err("--axioms in compare currently requires rsp as the --private-stack register".into());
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
            return Err("invalid --private-stack alignment or residue".into());
        }
        // The fixed SysV layout places entry_rsp at `8 mod 16`; reject incompatible requests.
        if (align < 16 && (8 % align) != residue) || (align >= 16 && (residue & 15) != 8) {
            return Err("--axioms in compare uses SysV entry_rsp % 16 == 8; incompatible --private-stack congruence".into());
        }
        bytes
    } else {
        256
    };
    if raw_stack_size < 16 {
        return Err("--axioms stack size must be at least 16 bytes".into());
    }
    // Round up to a multiple of 16 so `sp_entry = stack_base + stack_size - 8`
    // always satisfies SysV x86-64 `entry_rsp % 16 == 8`.
    let stack_size = raw_stack_size.next_multiple_of(16);
    let sp_entry = stack_base + stack_size as u64 - 8;
    // Must be a valid 48-bit canonical address (bit 47 == 0).
    let token = 0x0000_0000_0040_9000_u64;
    registers.insert(arch_common::registers::x86::RSP, WordInit::Fixed(Bits::from_u64(Width::B64, sp_entry)));
    for spec in &o.init_reg {
        let (name, val_str) = spec.split_once(':').ok_or("expected REG:HEX for --init-reg")?;
        let reg = check::register(name, Some(lifter))?;
        if reg == arch_common::registers::x86::RSP {
            return Err("--init-reg cannot override rsp under --axioms (return token is bound to entry rsp)".into());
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
        registers.insert(reg, WordInit::Fixed(Bits::from_u64(w, val)));
    }
    let canonical_half = |lo: u64, hi: u64| {
        const LOW_MAX: u64 = 0x0000_7fff_ffff_ffff;
        const HIGH_MIN: u64 = 0xffff_8000_0000_0000;
        lo <= hi && (hi <= LOW_MAX || lo >= HIGH_MIN)
    };
    let mut stack_bytes = vec![Byte::ANY; stack_size];
    stack_bytes[stack_size - 8..].copy_from_slice(&token.to_le_bytes().map(Byte::fixed));
    let mut regions = vec![Region { base: stack_base, bytes: stack_bytes, kind: RegionKind::Ram }];
    for spec in &o.ram {
        let (addr_str, len_str) = spec.split_once(':').ok_or("expected ADDR:BYTES for --ram")?;
        let hex = addr_str.strip_prefix("0x").or_else(|| addr_str.strip_prefix("0X")).unwrap_or(addr_str);
        let base = u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex address in --ram {spec}"))?;
        let len = len_str.parse::<usize>().map_err(|_| format!("invalid byte length in --ram {spec}"))?;
        if len == 0 || len > 1024 * 1024 {
            return Err(format!("--ram length {len} must be in 1..=1048576"));
        }
        let end = base.checked_add(len as u64 - 1).ok_or_else(|| format!("--ram region {spec} wraps"))?;
        if !canonical_half(base, end) {
            return Err(format!("--ram region {spec} crosses or lies in the noncanonical 48-bit hole"));
        }
        regions.push(Region { base, bytes: vec![Byte::ANY; len], kind: RegionKind::ObservedRam });
    }
    // Map matching immutable read-only spans individually (within an aggregate
    // byte budget so stack + `.rodata` stay inside default `max_bytes`), using
    // inclusive endpoints to avoid overflow at `u64::MAX`.
    const MAX_AUTO_RO_BYTES: usize = 32_768;
    let mut auto_ro_used = 0usize;
    let r_ro_map: std::collections::BTreeMap<u64, &[u8]> = r_ro.iter().map(|(b, v)| (*b, v.as_slice())).collect();
    for (base, bytes) in l_ro {
        if r_ro_map.get(&base).copied() != Some(bytes.as_slice()) {
            continue;
        }
        let Some(end) = base.checked_add(bytes.len() as u64 - 1) else { continue };
        if !canonical_half(base, end) || auto_ro_used.saturating_add(bytes.len()) > MAX_AUTO_RO_BYTES {
            continue;
        }
        let overlaps = regions.iter().any(|r| {
            let r_end = r.base.saturating_add(r.bytes.len() as u64 - 1);
            base <= r_end && r.base <= end
        });
        if !overlaps {
            auto_ro_used += bytes.len();
            regions.push(Region {
                base,
                bytes: bytes.into_iter().map(Byte::fixed).collect(),
                kind: RegionKind::ReadOnly,
            });
        }
    }
    let mut obs_regs = std::collections::BTreeSet::new();
    for name in &o.registers {
        obs_regs.insert(check::register(name, Some(lifter))?);
    }
    if obs_regs.is_empty() {
        obs_regs.extend(abi.results.first().copied());
    }
    let outputs = obs_regs.into_iter().map(|r| (Output::Register(r), Output::Register(r))).collect();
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
    let limits = ExactLimits { max_blocks: o.max_blocks.unwrap_or(64), ..ExactLimits::default() };
    let mut all_descs = l_descs;
    all_descs.extend(r_descs);
    match compare_with_axioms(l_prog.original().function(), r_prog.original().function(), &contract, r_plan, limits)? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            let premise_ids: Vec<String> = premises
                .iter()
                .map(|p| crate::verify::evidence::hex(p.key().bytes()))
                .collect();
            Ok(json!({
                "verdict": "Equivalent",
                "trust": "Conditional",
                "premises": "Conditional",
                "premise_ids": premise_ids,
                "axioms": all_descs,
                "certificate": format!("{certificate:?}"),
            }))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok(json!({
            "verdict": "Divergent",
            "witness_provenance": "ReplayedOriginalBodies",
            "failure_kind": "ReplayedCounterexample",
            "binary_outputs": format!("{:?}", cex.binary_outputs),
            "spec_outputs": format!("{:?}", cex.spec_outputs),
            "axioms": all_descs,
        })),
        AxiomVerdict::AbstractCountermodel { reasons, assignments, dispatched_target } => Ok(json!({
            "verdict": "Unknown",
            "witness_provenance": "Abstract",
            "failure_kind": "AbstractCountermodel",
            "reasons": reasons.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>(),
            "assignments": assignments.into_iter().map(|(k, v)| (k, json!(format!("{:#x}", v.low_u64())))).collect::<serde_json::Map<_, _>>(),
            "dispatched_target": dispatched_target.map(|t| format!("{:#x}", t.pc)),
            "axioms": all_descs,
        })),
    }
}

fn behavioral(sources: [Source; 2], o: &Options) -> Result<Value, String> {
    if !o.ram.is_empty() || !o.init_reg.is_empty() {
        return Err("--ram and --init-reg are currently supported with --axioms comparisons only".into());
    }
    let abi = match &sources[0] {
        Source::Ir(_) => None,
        Source::Machine(img, ..) => Some(bound(img).abi()),
        Source::Gba(..) => Some(&arch_common::abi::AAPCS),
    };
    let arch = abi.map(|a| if a.name == "aapcs" { &arch_gba::Gba as &dyn arch_common::Lifter } else { &arch_x86::X86 as &dyn arch_common::Lifter });
    let reg = |name| check::register(name, arch);
    if o.registers.len() > 64 { return Err("at most 64 observed registers".into()); }
    let mut registers = o.registers.iter().map(|name| reg(name)).collect::<Result<BTreeSet<_>, _>>()?;
    if registers.is_empty() && let Some(abi) = abi { registers.extend(abi.results.first()); }
    if o.zero_extend.len() > 64 { return Err("at most 64 register premises".into()); }
    let mut zero_extend = BTreeMap::new();
    for spec in &o.zero_extend {
        let (name, bits) = spec.split_once(':').ok_or("expected REG:BITS")?;
        let bits = bits.parse::<u16>().map_err(|_| "invalid zero-extension width")?;
        if zero_extend.insert(reg(name)?, bits).is_some() { return Err(format!("duplicate zero-extension for {name}")); }
    }
    let (private_stack, entry_stack_residue) = if let Some(stack) = &o.private_stack {
        let mut parts = stack.split(':');
        let sp = reg(parts.next().expect("register"))?;
        let frame = parts.next().and_then(|v| v.parse().ok()).ok_or("invalid frame size")?;
        let alignment = parts.next().and_then(|v| v.parse().ok()).ok_or("invalid alignment")?;
        let residue = match parts.next() {
            Some(v) => v.parse().map_err(|_| "invalid stack residue")?,
            None => 0,
        };
        if parts.next().is_some() { return Err("expected REG:BYTES:ALIGN[:RESIDUE]".into()); }
        (Some(PrivateStack { sp, frame, alignment }), residue)
    } else { (None, 0) };
    let entry_widths = registers.iter().chain(zero_extend.keys()).copied().chain(private_stack.map(|p| p.sp))
        .filter_map(|id| arch?.register(id).map(|desc| (id, desc.width))).collect();
    let mode = o.observe.as_deref().unwrap_or("return");
    let observe = match mode { "return" => Observe::Return, "events" => Observe::Events, "ram" => Observe::Ram,
        _ => return Err("expected return, events or ram".into()) };
    let max_blocks = o.max_blocks.unwrap_or(64);
    if !(1..=256).contains(&max_blocks) { return Err("expected 1..256 blocks".into()); }
    let limits = RamLimits { max_blocks, ..RamLimits::default() };
    let [left, right] = sources;
    let c = Contract { registers, observe, private_stack, entry_stack_residue, entry_widths, zero_extend, canonical_48: abi.is_some_and(|a| a.name != "aapcs"), ..Contract::default() };
    left.with_prepared("left",o.left_table.as_deref(),c, |l,c| right.with_prepared("right",o.right_table.as_deref(),c, |r,c| {
        compare_subjects(l, r, c, abi.map(|a| a.name), mode, limits)
    }))
}

fn compare_subjects<'a>(l: Subject<'a>, r: Subject<'a>, mut c: Contract<'a>, abi: Option<&str>, mode: &str, limits: RamLimits) -> Result<Value, String> {
    let subjects = [&l, &r].map(|s| json!({"label":s.label,
        "applications":s.applications,
        "l1_sha1":crate::inspect::target::hex_digest(arch_common::image_sha1(s.function.to_string().as_bytes())),
        "immutable_overlay":s.side.table.as_ref().map(|t| json!({"base":format!("{:#x}",t.base),"bytes":t.bytes}))}));
    c.sides = [l.side, r.side];
    c.calls = [l.calls,r.calls];
    let mut report = if let Some(reason) = l.open.or(r.open) { unknown("open_cfg", &reason) } else {
        match compare::compare(l.function, r.function, &c, limits) {
            Verdict::Equivalent(proof) => {
                let proof = match proof {
                    Proof::Complete => json!({"method":"complete_paths"}),
                    Proof::Specialized { residual_blocks } => json!({"method":"specialized_complete_paths","residual_blocks":residual_blocks}),
                    Proof::Lockstep { headers, equalities } => json!({"method":"lockstep_induction","headers":headers,"equalities":equalities}),
                };
                json!({"verdict":"Equivalent","proof":proof})
            }
            Verdict::Divergent(w) => divergence(&w, abi.map(|a| if a == "aapcs" { &arch_gba::Gba as &dyn arch_common::Lifter } else { &arch_x86::X86 as &dyn arch_common::Lifter })),
            Verdict::Unknown { kind, reason } => unknown(kind, &reason),
        }
    };
    report["subjects"] = subjects.into();
    report["contract"] = json!({
        "scope":match abi {
            Some("aapcs") => "closed GBA paired ELF/ROM L1 (flat-RAM replay, not cartridge bus alignment rounding); loader immutable bytes override mutable RAM",
            Some(_) => "closed canonical x86-64 discovery L1; loader immutable bytes override mutable RAM; nonwrapping access ranges and near targets sign-extended from bit 47",
            None => "supplied L1; indirect jumps are terminal",
        },
        "abi":abi, "observe":mode, "abi_register_widths":c.entry_widths,
        "zero_extended_from_bits":c.zero_extend,
        "inputs":"shared parameters by position, registers by id, mutable RAM by address, host reads by ordinal and width; devices/barriers replace registers by ordinal",
        "parameter_widths":l.function.params.iter().map(|p|p.width).collect::<Vec<_>>(),
        "return_widths":l.function.returns, "registers":c.registers.iter().map(|r|r.0).collect::<Vec<_>>(),
        "exit":"kind, control target, returned values, selected nonfault registers, first fault address and access; no termination or multi-iteration canonical-trace existence claim for lockstep proofs",
        "events":if c.observe == Observe::Return { "hidden" } else { "ordered inputs/devices/barriers with public RAM; devices/barriers also see all registers" },
        "memory":"flat 64-bit byte RAM; misalignment, wrapped accesses and writes overlapping side-local immutable overlays fault",
        "final_public_ram":c.observe == Observe::Ram,
        "private_stack":c.private_stack.map(|p|json!({"register":p.sp.0,"bytes":p.frame,"alignment":p.alignment,"residue":c.entry_stack_residue,
            "single_canonical_half":c.canonical_48,
            "premise":if c.canonical_48 {
                "[SP-bytes,SP+8) nonwrapping and disjoint from immutable bytes on both sides; [SP-bytes,SP) hidden; aliases modeled"
            } else {
                "[SP-bytes,SP) nonwrapping and disjoint from immutable bytes on both sides; [SP-bytes,SP) hidden; aliases modeled"
            }})),
        "limits":{"blocks_per_segment":limits.max_blocks,"states_per_segment":limits.max_states,"ticks":limits.max_ticks,"gates":limits.max_gates}
    });
    Ok(report)
}

fn bits(b: &Bits) -> Value { json!({"width_bits":b.width(),"value":b.to_string()}) }

fn registers(bank: &BTreeMap<RegId, Bits>) -> Value {
    Value::Object(bank.iter().map(|(r, b)| (format!("reg{}", r.0), bits(b))).collect())
}

fn execution(o: &RamOutcome, fault: Option<Fault>) -> Value {
    let exit = match &o.exit {
        RamExit::Return(values) => json!({"kind":"return","values":values.iter().map(bits).collect::<Vec<_>>()}),
        RamExit::IndirectJump(a) => json!({"kind":"indirect_jump","target":format!("{:#x}",a.pc),"context":a.context.0}),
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
    let result = |o: &RamOutcome| describe(&o.registers, match &o.exit {
        RamExit::Return(v) => v, RamExit::IndirectJump(_) | RamExit::Fault => &[],
    });
    json!({"verdict":"Divergent","first_difference":d.first,"witness_provenance":"original_body_replay","counterexample_kind":"ReplayedCounterexample",
        "witness":{"input":describe(&w.registers, &w.inputs),"left":result(&w.left),"right":result(&w.right)},
        "input":{"parameters":w.inputs.iter().map(bits).collect::<Vec<_>>(),"registers":registers(&w.registers),
            "ram":w.memory,"default_byte":w.default_byte,
            "host_reads":w.host_reads.iter().map(|(&(i,_),v)|json!({"ordinal":i,"bits":bits(v)})).collect::<Vec<_>>(),
            "host_registers":w.host_registers.iter().map(|(i,r)|json!({"ordinal":i,"registers":registers(r)})).collect::<Vec<_>>()},
        "left":execution(&w.left,d.faults[0]),"right":execution(&w.right,d.faults[1])})
}
