//! Image-bound runtime witnesses. Neither a missing edge nor a recorded range is a proof.
pub mod audit;
pub mod diff;

/// Unplaced x86 modules require an explicit load bias. Cartridge and boot
/// coordinates already use the native address space.
pub fn static_base(isa:&str,placement:crate::ImagePlacement) -> Option<u64> {
    (placement != crate::ImagePlacement::Unmapped || isa != "x86").then(||placement.load_base())
}

use crate::IndirectReason;
use std::{
    collections::{BTreeMap, BTreeSet}, fs, io::Read, path::Path,
};

use serde::{Deserialize, de::IgnoredAny};
use crate::Pc;

pub type ComputedArgs = (u32, Vec<(u16, u64)>);

/// Computed arguments key on canonical block, not callee. Each redirect
/// records (source, analysis destination, encoded machine destination).
#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallFacts {
    pub computed: Vec<ComputedArgs>,
    pub redirects: Vec<(Pc, Pc, Pc)>,
    /// Canonical direct terminators (block, destination, unique PC if known).
    /// A source-less hop must still name a genuine block and destination.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub direct: Vec<(u32, Pc, Option<Pc>)>,
}

impl CallFacts {
    pub(crate) fn is_empty(&self) -> bool { self.computed.is_empty() && self.redirects.is_empty() && self.direct.is_empty() }

    fn blocks(sites: &[crate::IndirectRecord]) -> BTreeSet<u32> {
        sites.iter().filter(|s| s.kind == crate::SiteKind::ComputedCall).filter_map(|s| s.block).collect()
    }

    /// Keep component evidence immutable. The common case needs no copy:
    /// the component's inventory already equals its visible projection.
    pub(crate) fn project(&self, sites: &[crate::IndirectRecord], calls: &[crate::CallEdge]) -> Option<Self> {
        let blocks = (!self.computed.is_empty()).then(|| Self::blocks(sites));
        let direct = (!self.redirects.is_empty()).then(|| calls.iter().filter(|e| e.kind.is_direct())
            .map(|e| (e.source, e.target)).collect::<BTreeSet<_>>());
        let computed = |(b, _): &ComputedArgs| blocks.as_ref().is_some_and(|known| known.contains(b));
        let redirect = |&(s, t, _): &(Pc, Pc, Pc)| direct.as_ref().is_some_and(|known| known.contains(&(s, t)));
        if self.computed.iter().all(computed) && self.redirects.iter().all(redirect) { return None; }
        Some(Self { direct: self.direct.clone(), computed: self.computed.iter().filter(|a| computed(a)).cloned().collect(),
            redirects: self.redirects.iter().filter(|a| redirect(a)).copied().collect() })
    }

    pub(crate) fn validate<'a>(&self, row: &crate::ComponentSummary,
        model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>,
        calls: impl IntoIterator<Item=&'a crate::CallEdge>, joined: Option<&[crate::IndirectRecord]>) -> Result<(), String> {
        if self.is_empty() { return Ok(()); }
        let error = || format!("invalid machine call facts in {}", row.entry);
        let direct: BTreeSet<_> = calls.into_iter().filter(|e| e.kind.is_direct()).map(|e| (e.source, e.target)).collect();
        if !self.direct.is_sorted_by(|a,b| a.0 < b.0) || self.direct.iter().any(|&(block,target,source)|
            block >= row.blocks || source.is_some_and(|pc| !direct.contains(&(pc,target)))) { return Err(error()); }
        // Folds get first claim on the target budget, in block order. Only
        // a function with more folds than the entire budget can have an
        // empty capped companion row. Such a row proves no crossing.
        let mut folds = 0;
        if !self.direct.is_empty() && joined.unwrap_or_default().iter().any(|site| {
            if site.kind != crate::SiteKind::ComputedCall { return false; }
            let Some(block) = site.block else { return false };
            let Ok(i) = self.direct.binary_search_by_key(&block, |s| s.0) else { return false };
            let (_,target,source) = self.direct[i];
            if site.source != source || site.origin != crate::SiteOrigin::Constant { return true; }
            if folds == crate::whole::MAX_FUNCTION_EDGES {
                return site.completeness != crate::Completeness::Open || !site.targets.is_empty()
                    || site.evidence.derivation.is_some() || site.reason != Some(IndirectReason::TargetBudgetCapped);
            }
            folds += 1;
            site.evidence.derivation != Some(crate::TargetDerivation::FoldedCall) || site.targets != [target]
        }) { return Err(error()); }
        // Once folds occupy the whole budget, no other site (including
        // an installed load) can retain an edge.
        if folds == crate::whole::MAX_FUNCTION_EDGES && joined.unwrap_or_default().iter().any(|site|
            !site.targets.is_empty() && site.evidence.derivation != Some(crate::TargetDerivation::FoldedCall)) {
            return Err(error());
        }
        if self.computed.is_empty() && self.redirects.is_empty() { return Ok(()); }
        let (arch, abi) = model.ok_or_else(error)?;
        let blocks = joined.filter(|_| !self.computed.is_empty()).map(Self::blocks);
        if row.failure().is_some() || !self.computed.is_sorted_by(|a,b| a.0 < b.0)
            || self.computed.iter().any(|(b, args)| *b >= row.blocks || blocks.as_ref().is_some_and(|s| !s.contains(b))
                || args.is_empty() || args.len() > crate::MAX_CALL_SITE_ARGS || !args.is_sorted_by(|a,b| a.0 < b.0)
                || args.iter().any(|&(r,v)| {
                    let reg = ir_core::ast::RegId(r);
                    !abi.is_arg_register(reg) || arch.register(reg).is_none_or(|d| u128::from(v) >> d.width.bits().min(64) != 0)
                })) { return Err(error()); }
        if !self.redirects.is_sorted_by(|a,b| a.0 < b.0)
            || self.redirects.iter().any(|&(s,t,m)| t == m || !direct.contains(&(s,t))
                || abi.code_pointer.decode(m.1).is_none_or(|a| Pc::from(a) != m)) { return Err(error()); }
        Ok(())
    }
}

pub const VERSION: u32 = 2;
pub const PROVENANCE: &str = "observed-trace";
const MAX_FILE: usize = 16 << 20;
const MAX_RECORD: usize = 3 << 20;
const MAX_RECORDS: usize = 1 << 17;
const MAX_SNAPSHOT_BYTES: usize = 1 << 20;
const MAX_TOTAL_MEMORY: usize = 4 << 20;
const MAX_REGS: usize = 64;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Deserialize, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EdgeKind { IndirectCall, IndirectJump, DirectCall }

impl EdgeKind {
    pub fn matches(self, kind: crate::SiteKind) -> bool {
        matches!((self, kind), (Self::IndirectCall, crate::SiteKind::ComputedCall | crate::SiteKind::TrampolineCall)
            | (Self::IndirectJump, crate::SiteKind::IndirectJump))
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Edge {
    pub dst: u64,
    pub kind: EdgeKind,
    pub vptr: Option<u64>,
    pub src_context: Option<u32>,
    pub dst_context: Option<u32>,
    pub vptr_offset: Option<i64>,
    pub vptr_at_load: bool,
    pub owner: Option<u64>,
    pub owner_context: Option<u32>,
}

#[derive(Debug)]
pub struct Snapshot {
    pub entry: u64,
    pub regs: BTreeMap<String, String>,
    pub memory: Vec<Memory>,
    pub note: Option<String>,
}

impl Snapshot {
    pub(crate) fn register_word(&self, name: &str) -> Option<u64> {
        u64::from_str_radix(self.regs.get(name)?.strip_prefix("0x")?, 16).ok()
    }
}

#[derive(Debug)]
pub struct Memory {
    pub addr: u64,
    pub bytes: Vec<u8>,
    pub writable: bool,
}

#[derive(Debug)]
pub struct Observation {
    pub entry: u64,
    pub site: Option<u64>,
    pub reg_ranges: BTreeMap<String, [u64; 2]>,
    pub non_null_regs: BTreeSet<String>,
    payload: Box<str>,
}

impl Observation {
    /// The original observation record, without normalizing its addresses or spelling.
    pub fn payload(&self) -> Result<serde_json::Value, String> {
        serde_json::from_str(&self.payload).map_err(|error| error.to_string())
    }
}

#[derive(Debug, serde::Serialize)]
pub struct CallSample {
    pub callee: u64,
    pub regs: BTreeMap<String, u64>,
    pub return_reg: Option<u64>,
    pub site_context: Option<u32>,
    pub callee_context: Option<u32>,
    pub owner: Option<u64>,
    pub owner_context: Option<u32>,
}

impl CallSample {
    /// Only actual arguments at this exact call are comparable. The callee's
    /// `caller_arguments` join describes known direct calls, not every caller.
    pub fn check(&self, header: &crate::Header, trace: &Trace, args: impl Iterator<Item=(u16, u64)>,
        callee: Option<&crate::PublishedSummary>, issues: &mut Vec<String>) {
        // Indexed constants and bounds carry no relocation provenance.
        if trace.module_base != trace.image_base { return; }
        let Some((arch, abi)) = crate::query::register_model(header) else { return };
        for (register, v) in args {
            let Some(reg) = arch.register(ir_core::ast::RegId(register)) else { continue };
            if let Some(&actual) = self.regs.get(reg.name) && actual != v {
                issues.push(format!("argument {}={actual:#x} disagrees with site constant {v:#x}", reg.name));
            }
        }
        if let (Some(value), Some(result), Some(callee)) = (self.return_reg, abi.results.first(), callee)
            && callee.transfers().returns_mode.is_none()
            && let Some(fact) = callee.transfers().returns.iter().find(|f| f.register == result.0)
            && !fact.admits(value)
        {
            issues.push(format!("return {value:#x} disagrees with callee register bound {fact:?}"));
        }
    }
}

#[derive(Debug, serde::Serialize)]
pub struct MemRange {
    pub min_addr: u64,
    pub max_addr: u64,
    pub stride: Option<u64>,
    pub write: bool,
    pub context: Option<u32>,
}

/// Module coordinates have already been normalized. External values have no
/// static image coordinate, even if they alias a static address numerically.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Vptr { Module(u64), External(u64) }

impl Vptr {
    /// The table prefix may be absent, or too short. Absence isn't exclusion.
    pub fn recorded_target(self, index: &crate::Index, slot: crate::DispatchSlot) -> Option<crate::Pc> {
        let Self::Module(base) = self else { return None };
        crate::dispatch::layout(&index.linked_dispatch, base)
            .or_else(|| crate::dispatch::layout(&index.exports.as_ref()?.tables, base))?.slot(slot.offset)
    }
}

#[derive(Debug, serde::Serialize)]
pub struct VptrSample {
    pub receiver_addr: u64,
    pub vptr: Vptr,
    pub site_context: Option<u32>,
    pub vptr_offset: Option<i64>,
    pub vptr_at_load: bool,
    pub owner: Option<u64>,
    pub owner_context: Option<u32>,
}

#[derive(Debug)]
pub struct Trace {
    isa: &'static str,
    rvas: bool,
    pub trace_version: u32,
    pub image_sha1: String,
    /// Runtime origin used by the producer. Memory and registers are not rebased.
    pub module_base: u64,
    pub image_base: u64,
    pub truncated: bool,
    // Only consumers of the supplemental memory depend on its completeness.
    pub(crate) supplement_truncated: bool,
    layout_snapshots: BTreeMap<String, Snapshot>,
    pub edges: BTreeMap<u64, BTreeMap<Edge, u64>>,
    pub hits: BTreeMap<u64, u64>,
    pub contextual_hits: BTreeMap<Pc, u64>,
    pub snapshots: BTreeMap<String, Snapshot>,
    /// Observation rows keyed by their zero-based index in the trace records.
    pub observations: BTreeMap<usize, Observation>,
    /// Keyed by static source PC, retaining capture order within each site.
    pub call_samples: BTreeMap<u64, Vec<CallSample>>,
    pub mem_ranges: BTreeMap<u64, Vec<MemRange>>,
    pub vptr_samples: BTreeMap<u64, Vec<VptrSample>>,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum TraceBindError {
    DigestMismatch { expected: String, actual: String },
    BaseMismatch { expected: u64, actual: u64 },
    IsaMismatch { expected: String, actual: String },
    RvaMode,
    InvalidTrace(String),
}

impl std::fmt::Display for TraceBindError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::DigestMismatch { expected, actual } =>
                write!(out, "trace image_sha1 mismatch: trace {actual}, active image {expected}"),
            Self::BaseMismatch { expected, actual } =>
                write!(out, "trace image_base mismatch: trace {actual:#x}, active image {expected:#x}"),
            Self::IsaMismatch { expected, actual } =>
                write!(out, "trace architecture mismatch: {actual} vs {expected}"),
            Self::RvaMode => out.write_str("RVA-mode trace cannot bind to an image's static coordinates"),
            Self::InvalidTrace(reason) => out.write_str(reason),
        }
    }
}

impl std::error::Error for TraceBindError {}

/// A trace checked against an index's digest, ISA and static load base.
#[derive(Debug)]
pub struct BoundTrace<'t> {
    trace: BoundCapture<'t>,
}

#[derive(Debug)]
enum BoundCapture<'t> {
    Borrowed(&'t Trace),
    Owned(Box<Trace>),
}

impl<'t> BoundTrace<'t> {
    /// Borrow an already ISA-tagged, normalized trace.
    pub fn bind(trace: &'t Trace, header: &crate::Header) -> Result<Self, TraceBindError> {
        trace.check_static_identity(header)?;
        trace.check_base(header.semantic_contract.placement.load_base())?;
        trace.check_normalized()?;
        Ok(Self { trace: BoundCapture::Borrowed(trace) })
    }

    pub fn trace(&self) -> &Trace {
        match &self.trace {
            BoundCapture::Borrowed(trace) => trace,
            BoundCapture::Owned(trace) => trace,
        }
    }
}

impl BoundTrace<'static> {
    /// Bind an ISA-tagged trace, normalizing module coordinates in place.
    pub fn bind_owned(trace: Trace, header: &crate::Header) -> Result<Self, TraceBindError> {
        trace.check_static_identity(header)?;
        trace.check_base(header.semantic_contract.placement.load_base())?;
        let trace = trace.bind_isa(&header.semantic_contract.isa).map_err(TraceBindError::InvalidTrace)?;
        Ok(Self { trace: BoundCapture::Owned(Box::new(trace)) })
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Address { Number(u64), Hex(String) }

impl Address {
    fn get(self) -> Result<u64, String> {
        match self {
            Self::Number(value) => Ok(value),
            Self::Hex(text) => crate::overlay::parse_address(&text).ok_or_else(|| "invalid hexadecimal trace address or range endpoint".into()),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    trace_version: u32,
    image_sha1: String,
    module_base: Address,
    #[serde(default)]
    truncated: bool,
    #[serde(default, alias = "isa", alias = "architecture")]
    arch: Architecture,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    trace_version: u32,
    image_sha1: String,
    module_base: Address,
    #[serde(rename = "records")]
    _records: IgnoredAny,
    #[serde(default)]
    truncated: bool,
    #[serde(default, alias = "isa", alias = "architecture")]
    arch: Architecture,
}

#[derive(Default, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Architecture {
    #[default]
    #[serde(skip)]
    Unspecified,
    #[serde(alias = "x86_64", alias = "x86-64", alias = "amd64")]
    X86,
    Gba,
    Mips,
}

/// The validated document's only possible top-level array is `records`.
fn record_array(text: &str) -> Option<&str> {
    let (mut depth, mut quoted, mut escaped) = (0, false, false);
    for (i, b) in text.bytes().enumerate() {
        if quoted {
            if escaped { escaped = false; }
            else if b == b'\\' { escaped = true; }
            else if b == b'"' { quoted = false; }
        } else {
            match b {
                b'"' => quoted = true,
                b'[' if depth == 1 => return Some(&text[i + 1..]),
                b'{' | b'[' => depth += 1,
                b'}' | b']' => depth -= 1,
                _ => {}
            }
        }
    }
    None
}

fn document_records(mut input: &str, mut record: impl FnMut(usize, &str, Record) -> Result<(), String>) -> Result<(), String> {
    for i in 0..=MAX_RECORDS {
        input = input.trim_start();
        if input.starts_with(']') { return Ok(()); }
        if i == MAX_RECORDS { return Err("trace record count exceeds cap".into()); }
        let mut raw = serde_json::Deserializer::from_str(input).into_iter::<IgnoredAny>();
        raw.next().ok_or("missing trace record")?.map_err(|e| e.to_string())?;
        let len = raw.byte_offset();
        if len > MAX_RECORD { return Err(format!("trace record {} exceeds record size cap", i + 1)); }
        record(i, &input[..len], serde_json::from_str(&input[..len]).map_err(|e| e.to_string())?)?;
        let tail = input[len..].trim_start();
        if tail.starts_with(']') { return Ok(()); }
        input = tail.strip_prefix(',').ok_or("missing trace record separator")?;
    }
    unreachable!("record limit checked in loop")
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Record {
    Edge { src_rva: Address, dst_rva: Address, edge_kind: EdgeKind, count: u64, vptr_rva: Option<Address>,
        src_context: Option<u32>, dst_context: Option<u32>, vptr_offset: Option<i64>,
        owner_rva: Option<Address>, owner_context: Option<u32>, vptr_at_load: Option<bool> },
    Hit { rva: Address, count: u64, context: Option<u32> },
    Snapshot { id: String, entry_rva: Address, regs: BTreeMap<String, String>, memory: Vec<MemoryRow>, note: Option<String> },
    Observation { entry_rva: Address, site_rva: Option<Address>, reg_ranges: BTreeMap<String, [Address; 2]>, non_null_regs: BTreeSet<String> },
    CallSample { site_rva: Address, callee_rva: Address, regs: SampleRegs, return_reg: Option<Address>,
        site_context: Option<u32>, callee_context: Option<u32>, owner_rva: Option<Address>, owner_context: Option<u32> },
    MemRange { pc_rva: Address, min_addr: Address, max_addr: Address, stride: Option<Address>, write: bool, context: Option<u32> },
    VptrSample { site_rva: Address, receiver_addr: Address, vptr_rva: Option<Address>, vptr_value: Option<Address>,
        site_context: Option<u32>, vptr_offset: Option<i64>, owner_rva: Option<Address>, owner_context: Option<u32>,
        #[serde(default)] vptr_at_load: bool },
}

struct SampleRegs(BTreeMap<String, u64>);

impl<'de> Deserialize<'de> for SampleRegs {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        use serde::de::{Error, MapAccess, Visitor};
        struct Regs;
        impl<'de> Visitor<'de> for Regs {
            type Value = SampleRegs;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("sample registers") }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<SampleRegs, M::Error> {
                let mut regs = BTreeMap::new();
                while let Some((reg, value)) = map.next_entry::<String, Address>()? {
                    if regs.len() == MAX_REGS || !name(&reg) || regs.insert(reg, value.get().map_err(M::Error::custom)?).is_some() {
                        return Err(M::Error::custom("invalid, duplicate or excessive call sample registers"));
                    }
                }
                if regs.is_empty() { return Err(M::Error::custom("empty call sample registers")); }
                Ok(SampleRegs(regs))
            }
        }
        d.deserialize_map(Regs)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MemoryRow { addr: Address, bytes_hex: String, writable: bool }

fn check_digest(digest: &str, expected: &str) -> Result<(), TraceBindError> {
    if !digest.eq_ignore_ascii_case(expected) {
        return Err(TraceBindError::DigestMismatch { expected: expected.into(), actual: digest.into() });
    }
    Ok(())
}

fn canonical_mips(n: u64) -> u64 { n as i32 as i64 as u64 }

/// A machine PC with optional execution context. A missing context is not
/// evidence for either mode when resolving a unique indexed destination.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Code(pub u64, pub Option<u32>);

impl Code {
    pub fn selector(isa: &str, pc: u64) -> Result<Self,String> {
        let selector = crate::overlay::PcSelector { pc, context: None }.normalize(isa)?;
        Ok(Self(selector.pc, selector.context))
    }

    fn new(isa: &str, pc: u64, context: Option<u32>) -> Self {
        match isa {
            "gba" if pc & 1 != 0 => Self(pc & !1, Some(arch_common::registers::gba::THUMB.0)),
            "mips" => Self(canonical_mips(pc), context),
            _ => Self(pc, context),
        }
    }

    pub fn matches(self, p: Pc) -> bool { self.0 == p.1 && self.1.is_none_or(|id| id == p.0) }
}

impl Trace {
    /// Check both coordinate systems before any architecture-specific cast.
    pub fn bind_isa(mut self, isa: &str) -> Result<Self, String> {
        if !self.isa.is_empty() && self.isa != isa {
            return Err(format!("trace architecture mismatch: {} vs {isa}", self.isa));
        }
        self.isa = match isa {
            "gba" => "gba", "mips" => "mips", "x86" => "x86",
            _ => return Err(format!("unsupported trace architecture {isa}")),
        };
        self.validate_coordinates(isa)?;
        self.normalize_coordinates()?;
        Ok(self)
    }

    fn validate_coordinates(&self, isa: &str) -> Result<(), String> {
        // A typed caller can edit observations after parsing. Recheck wire
        // invariants here so zero-count records cannot become witnesses.
        if !(1..=VERSION).contains(&self.trace_version) {
            return Err(format!("unsupported trace_version {}; expected 1 or {VERSION}", self.trace_version));
        }
        let legacy = self.trace_version == 1;
        if legacy && !(self.call_samples.is_empty() && self.mem_ranges.is_empty()
            && self.vptr_samples.is_empty() && self.contextual_hits.is_empty()) {
            return Err("samples and contextual hits require trace_version 2".into());
        }
        let word = |n: u64| isa != "gba" || u32::try_from(n).is_ok();
        let coordinate = |n: u64| match isa {
            "mips" => Code::selector(isa,n).is_ok(),
            _ => word(n),
        };
        let pc = |n: u64| (self.rvas && isa == "mips" || coordinate(n))
            && n.checked_sub(self.image_base).and_then(|rva| self.module_base.checked_add(rva)).is_some_and(coordinate);
        let context = |c: Option<u32>| c.is_none_or(|c| c == 0 || isa != "x86" && c == 1);
        let code = |n, c| pc(n) && context(c) && !(isa == "gba" && n & 1 != 0 && c == Some(0));
        let owner = |o: Option<u64>, c: Option<u32>| o.map_or(c.is_none(), |n| code(n,c));
        let range = |min, max| word(min) && word(max) && min <= max;
        if !coordinate(self.module_base) || !coordinate(self.image_base)
            || self.hits.iter().any(|(&n, &count)| count == 0 || !pc(n))
            || self.contextual_hits.iter().any(|(&Pc(c,n), &count)| count == 0 || !code(n,Some(c)))
            || self.edges.iter().any(|(&s, edges)| edges.iter().any(|(e, &count)| count == 0
                || legacy && (e.src_context.is_some() || e.dst_context.is_some() || e.owner.is_some() || e.vptr_offset.is_some() || e.vptr_at_load)
                || (e.vptr_offset.is_some() || e.vptr_at_load) && e.vptr.is_none()
                || !code(s,e.src_context) || !code(e.dst,e.dst_context) || !e.vptr.is_none_or(pc) || !owner(e.owner,e.owner_context)))
            || self.call_samples.iter().any(|(&s, samples)| samples.iter().any(|c| !code(s,c.site_context)
                || !code(c.callee,c.callee_context) || !owner(c.owner,c.owner_context) || !c.return_reg.is_none_or(word)
                || c.regs.is_empty() || c.regs.len() > MAX_REGS || c.regs.iter().any(|(reg, &v)| !name(reg) || !word(v))))
            || self.vptr_samples.iter().any(|(&s, samples)| samples.iter().any(|v| !code(s,v.site_context)
                || !owner(v.owner,v.owner_context) || !word(v.receiver_addr) || !match v.vptr { Vptr::Module(p) => pc(p), Vptr::External(p) => word(p) }))
            || self.mem_ranges.iter().any(|(&s, ranges)| ranges.iter().any(|m| !code(s,m.context)
                || !range(m.min_addr, m.max_addr) || !m.stride.is_none_or(word)))
            || self.observations.values().any(|o| !pc(o.entry) || !o.site.is_none_or(pc)
                || o.reg_ranges.len() > MAX_REGS || o.non_null_regs.len() > MAX_REGS
                || o.non_null_regs.iter().any(|reg| !name(reg))
                || o.reg_ranges.iter().any(|(reg, &[min, max])| !name(reg) || !range(min, max)))
            || self.layout_snapshots().any(|(_, s)| !pc(s.entry) || !valid_snapshot_regs(&s.regs)
                || matches!(isa,"gba"|"mips") && (s.regs.values().any(|v|
                v.strip_prefix("0x").and_then(|v| u64::from_str_radix(v, 16).ok()).is_none_or(|v| !word(v)))
                || s.memory.iter().any(|m| m.bytes.len().checked_sub(1)
                    .and_then(|last| m.addr.checked_add(last as u64)).is_none_or(|end| !word(end))))) {
            return Err(format!("invalid trace context, count, range or out-of-width coordinate/register for {isa}"));
        }
        Ok(())
    }

    fn check_normalized(&self) -> Result<(), TraceBindError> {
        self.validate_coordinates(self.isa).map_err(TraceBindError::InvalidTrace)?;
        if self.isa == "mips" && !self.rvas {
            let noncanonical = |n| canonical_mips(n) != n;
            if self.vptr_samples.values().flatten().any(|v| matches!(v.vptr, Vptr::Module(n) if noncanonical(n)))
                || self.edges.values().flat_map(|edges| edges.keys()).any(|e| e.vptr.is_some_and(noncanonical))
            {
                return Err(TraceBindError::InvalidTrace("MIPS trace requires module-data normalization".into()));
            }
        }
        Ok(())
    }

    fn normalize_coordinates(&mut self) -> Result<(), String> {
        // No instruction tags apply to data or to raw receiver addresses.
        if self.isa == "mips" && !self.rvas {
            for sample in self.vptr_samples.values_mut().flatten() {
                if let Vptr::Module(n) = &mut sample.vptr { *n = canonical_mips(*n); }
            }
            for edges in self.edges.values_mut() {
                if !edges.keys().any(|e| e.vptr.is_some_and(|n| n != canonical_mips(n))) { continue; }
                for (mut e,count) in std::mem::take(edges) {
                    e.vptr = e.vptr.map(canonical_mips);
                    add(edges.entry(e).or_default(),count)?;
                }
            }
        }
        Ok(())
    }

    pub fn code(&self, pc: u64, context: Option<u32>) -> Code {
        if self.rvas && self.isa == "mips" { Code(pc, context) } else { Code::new(self.isa, pc, context) }
    }

    /// An absent mode is exact only when the capture identifies x86.
    pub fn exact(&self, code: Code) -> Option<Pc> {
        let ctx = code.1.or_else(|| (self.isa == "x86").then_some(0))?;
        Some(Pc(ctx,code.0))
    }

    pub fn snapshot_pc(&self, s: &Snapshot) -> Code {
        let mode = if self.isa == "gba" {
            s.register_word("t").filter(|&v| v <= 1).map(|v| v as u32)
        } else { None };
        // Snapshot replay gives the architectural T bit precedence over
        // a tagged entry pointer. Preserve the tag only when T is absent.
        self.code(if mode.is_some() { s.entry & !1 } else { s.entry },mode)
    }

    fn spellings(&self, at: Pc) -> impl Iterator<Item=u64> {
        let other = match self.isa {
            "gba" if at.0 == arch_common::registers::gba::THUMB.0 => Some(at.1 | 1),
            "mips" if !self.rvas => Some(u64::from(at.1 as u32)),
            _ => None,
        };
        std::iter::once(at.1).chain(other.filter(|&n| n != at.1))
    }

    pub fn hits_at(&self, at: Pc) -> Option<u64> {
        self.spellings(at).flat_map(|n| {
            let untagged = self.hits.get(&n).filter(|_| self.exact(self.code(n,None)) == Some(at));
            untagged.into_iter().chain(self.contextual_hits.get(&Pc(at.0,n))).copied()
        }).reduce(u64::saturating_add)
    }

    pub fn edges_at(&self, at: Pc, owner: Pc) -> impl Iterator<Item=(&Edge, &u64)> {
        self.spellings(at).flat_map(move |n| self.edges.get(&n).into_iter().flatten().filter(move |(edge, _)|
            self.exact(self.code(n,edge.src_context)) == Some(at) && edge.owner.is_none_or(|o| self.code(o,edge.owner_context).matches(owner))))
    }

    pub fn load(path: &Path, image_sha1: &str, image_base: u64) -> Result<Self, String> {
        Self::load_with_binding(path, image_sha1, Some(image_base))
    }

    /// Validate the image binding and load snapshot coordinates at their runtime base.
    pub fn load_runtime(path: &Path, image_sha1: &str) -> Result<Self, String> {
        Self::load_with_binding(path, image_sha1, None)
    }

    fn load_with_binding(path: &Path, image_sha1: &str, image_base: Option<u64>) -> Result<Self, String> {
        Self::read_text(path).and_then(|text| Self::parse_with_binding(&text, Some(image_sha1), image_base))
            .map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn read_text(path: &Path) -> Result<String, String> {
        let meta = fs::metadata(path).map_err(|e| e.to_string())?;
        if !meta.is_file() || meta.len() > MAX_FILE as u64 { return Err("expected a regular trace file of at most 16 MiB".into()); }
        let mut text = String::new();
        fs::File::open(path).map_err(|e| e.to_string())?.take(MAX_FILE as u64 + 1)
            .read_to_string(&mut text).map_err(|e| e.to_string())?;
        Ok(text)
    }

    pub fn parse(text: &str, image_sha1: &str, image_base: u64) -> Result<Self, String> {
        Self::parse_with_binding(text, Some(image_sha1), Some(image_base))
    }

    /// Without an index, compare in RVA space. A missing architecture is not
    /// permission to assume x86, or to merge with an explicitly typed capture.
    pub fn parse_rvas(text: &str) -> Result<Self, String> {
        let mut trace = Self::parse_with_binding(text, None, Some(0))?;
        trace.rvas = true;
        trace.validate_coordinates(trace.isa)?;
        Ok(trace)
    }

    pub fn architecture(&self) -> Option<&'static str> {
        (!self.isa.is_empty()).then_some(self.isa)
    }

    pub(crate) fn layout_snapshots(&self) -> impl Iterator<Item = (&String, &Snapshot)> {
        self.snapshots.iter().chain(&self.layout_snapshots)
    }

    pub(crate) fn layout_snapshot_count(&self) -> usize {
        self.snapshots.len() + self.layout_snapshots.len()
    }

    pub fn attach_snapshots(&mut self, path: &Path) -> Result<(), String> {
        let other = Self::load(path, &self.image_sha1, self.image_base)?.bind_isa(self.isa)?;
        if self.module_base != other.module_base { return Err("snapshot module_base mismatch".into()); }
        if other.trace_version != VERSION || other.snapshots.is_empty() {
            return Err("--snapshot requires an ir-trace v2 file with snapshot records".into());
        }
        if other.snapshots.keys().any(|id| self.snapshots.contains_key(id) || self.layout_snapshots.contains_key(id)) {
            return Err("duplicate trace snapshot id".into());
        }
        if self.layout_snapshot_count() + other.snapshots.len() > MAX_RECORDS ||
            self.layout_snapshots().chain(&other.snapshots).flat_map(|(_, s)| &s.memory)
                .map(|m| m.bytes.len()).sum::<usize>() > MAX_TOTAL_MEMORY {
            return Err("combined snapshots exceed trace caps".into());
        }
        self.supplement_truncated |= other.truncated;
        self.layout_snapshots.extend(other.snapshots);
        Ok(())
    }

    fn parse_with_binding(text: &str, expected: Option<&str>, image_base: Option<u64>) -> Result<Self, String> {
        if text.len() > MAX_FILE { return Err("trace exceeds 16 MiB".into()); }
        let mut lines = text.lines().enumerate().filter(|(_, line)| !line.trim().is_empty());
        let (_, first) = lines.next().ok_or("empty trace")?;
        let mut memory_left = MAX_TOTAL_MEMORY;
        if let Ok(header) = serde_json::from_str::<Header>(first) {
            let mut trace = Self::new(header, expected, image_base)?;
            for (i, (line_no, line)) in lines.enumerate() {
                if i == MAX_RECORDS || line.len() > MAX_RECORD {
                    return Err(format!("trace line {} exceeds record size or count cap", line_no + 1));
                }
                let error = |e| format!("trace line {}: {e}", line_no + 1);
                let row = serde_json::from_str(line).map_err(|e| error(e.to_string()))?;
                trace.push(i, line, row, &mut memory_left).map_err(error)?;
            }
            Ok(trace)
        } else {
            let Document { trace_version, image_sha1, module_base, truncated, arch, .. } =
                serde_json::from_str(text).map_err(|e| format!("invalid trace JSON or NDJSON header: {e}"))?;
            let mut trace = Self::new(Header { trace_version, image_sha1, module_base, truncated, arch }, expected, image_base)?;
            document_records(record_array(text).ok_or("trace records must be an array")?,
                |i, raw, row| trace.push(i, raw, row, &mut memory_left))?;
            Ok(trace)
        }
    }

    pub fn check_image(&self, expected: &str) -> Result<(), String> {
        check_digest(&self.image_sha1, expected).map_err(|error| error.to_string())
    }

    /// Validate that this trace matches the given image digest, ISA, and static base.
    pub fn check_static_image(
        &self,
        expected_sha1: &str,
        isa: &str,
        expected_base: Option<u64>,
    ) -> Result<(), String> {
        if self.rvas {
            return Err("trace uses unnormalized RVAs; bind it to the image base before inspection".into());
        }
        check_digest(&self.image_sha1, expected_sha1).map_err(|error| error.to_string())?;
        if self.architecture() != Some(isa) {
            return Err(format!(
                "trace architecture {} does not match image ISA {isa}",
                self.isa
            ));
        }
        if let Some(base) = expected_base {
            self.check_base(base).map_err(|error| error.to_string())?;
        }
        self.check_normalized().map_err(|error| error.to_string())?;
        Ok(())
    }

    fn check_static_identity(&self, header: &crate::Header) -> Result<(), TraceBindError> {
        if self.rvas { return Err(TraceBindError::RvaMode); }
        let contract = &header.semantic_contract;
        check_digest(&self.image_sha1, &contract.sha1)?;
        if self.architecture() != Some(contract.isa.as_str()) {
            return Err(TraceBindError::IsaMismatch { expected: contract.isa.clone(), actual: self.isa.into() });
        }
        Ok(())
    }

    fn check_base(&self, expected: u64) -> Result<(), TraceBindError> {
        if self.image_base != expected {
            return Err(TraceBindError::BaseMismatch { expected, actual: self.image_base });
        }
        Ok(())
    }

    pub(crate) fn check_query_header(&self, header: &crate::Header) -> Result<(), TraceBindError> {
        let contract = &header.semantic_contract;
        // Observation-only queries retain CLI --trace-base for unplaced x86
        // snapshots. This explicit placement does not grant a BoundTrace.
        if contract.placement == crate::ImagePlacement::Unmapped && contract.isa == "x86" {
            self.check_static_identity(header)?;
            return self.check_normalized();
        }
        BoundTrace::bind(self, header).map(|_| ())
    }

    fn new(header: Header, expected: Option<&str>, image_base: Option<u64>) -> Result<Self, String> {
        if !(1..=VERSION).contains(&header.trace_version) { return Err(format!("unsupported trace_version {}; expected 1 or {VERSION}", header.trace_version)); }
        if !crate::is_sha1(&header.image_sha1) { return Err("trace image_sha1 must be 40 hexadecimal digits".into()); }
        if let Some(expected) = expected { check_digest(&header.image_sha1, expected).map_err(|error| error.to_string())?; }
        let isa = match header.arch {
            Architecture::Unspecified => "",
            _ if header.trace_version != VERSION => return Err("trace architecture requires version 2".into()),
            Architecture::X86 => "x86", Architecture::Gba => "gba", Architecture::Mips => "mips",
        };
        let module_base = header.module_base.get()?;
        let trace = Self { isa, rvas: false, image_sha1: header.image_sha1.to_ascii_lowercase(), module_base, image_base: image_base.unwrap_or(module_base),
            trace_version: header.trace_version, call_samples: BTreeMap::new(), mem_ranges: BTreeMap::new(), vptr_samples: BTreeMap::new(),
            truncated: header.truncated, supplement_truncated: false, layout_snapshots: BTreeMap::new(),
            contextual_hits: BTreeMap::new(),
            edges: BTreeMap::new(), hits: BTreeMap::new(), snapshots: BTreeMap::new(), observations: BTreeMap::new() };
        Ok(trace)
    }

    fn push(&mut self, index: usize, raw: &str, row: Record, memory_left: &mut usize) -> Result<(), String> {
        let (image, runtime) = (self.image_base, self.module_base);
        let addr = |rva: Address| -> Result<u64, String> {
            let rva = rva.get()?;
            runtime.checked_add(rva).ok_or("trace RVA overflows runtime address space")?;
            image.checked_add(rva).ok_or_else(|| "trace RVA overflows static address space".into())
        };
        match row {
            Record::CallSample { .. } | Record::MemRange { .. } | Record::VptrSample { .. } if self.trace_version < 2 =>
                return Err("sample records require trace_version 2".into()),
            Record::CallSample { site_rva, callee_rva, regs, return_reg, site_context, callee_context, owner_rva, owner_context } => {
                self.call_samples.entry(addr(site_rva)?).or_default().push(CallSample {
                    callee: addr(callee_rva)?, regs: regs.0, return_reg: return_reg.map(Address::get).transpose()?,
                    site_context, callee_context, owner: owner_rva.map(addr).transpose()?, owner_context,
                });
            }
            Record::MemRange { pc_rva, min_addr, max_addr, stride, write, context } => {
                let (min_addr, max_addr) = (min_addr.get()?, max_addr.get()?);
                if min_addr > max_addr { return Err("memory range has min_addr > max_addr".into()); }
                self.mem_ranges.entry(addr(pc_rva)?).or_default().push(MemRange {
                    min_addr, max_addr, stride: stride.map(Address::get).transpose()?, write, context,
                });
            }
            Record::VptrSample { site_rva, receiver_addr, vptr_rva, vptr_value, vptr_offset, site_context, owner_rva, owner_context, vptr_at_load } => {
                let vptr = match (vptr_rva, vptr_value) {
                    (Some(rva), None) => Vptr::Module(addr(rva)?),
                    (None, Some(value)) => Vptr::External(value.get()?),
                    _ => return Err("vptr sample requires exactly one of vptr_rva or vptr_value".into()),
                };
                self.vptr_samples.entry(addr(site_rva)?).or_default().push(VptrSample {
                    receiver_addr: receiver_addr.get()?, vptr, vptr_offset, site_context, vptr_at_load, owner: owner_rva.map(addr).transpose()?, owner_context,
                });
            }
            Record::Edge { src_rva, dst_rva, edge_kind, count, vptr_rva, src_context, dst_context, vptr_offset, owner_rva, owner_context, vptr_at_load } => {
                if self.trace_version == 1 && (src_context.is_some() || dst_context.is_some() || vptr_offset.is_some()
                    || owner_rva.is_some() || owner_context.is_some() || vptr_at_load.is_some())
                    || (vptr_offset.is_some() || vptr_at_load.is_some()) && vptr_rva.is_none() {
                    return Err("invalid edge context, owner or vptr evidence".into());
                }
                let key = Edge { dst: addr(dst_rva)?, kind: edge_kind, vptr: vptr_rva.map(addr).transpose()?,
                    src_context, dst_context, vptr_offset, owner: owner_rva.map(addr).transpose()?, owner_context, vptr_at_load: vptr_at_load.unwrap_or(false) };
                add(self.edges.entry(addr(src_rva)?).or_default().entry(key).or_default(), count)?;
            }
            Record::Hit { rva, count, context } => {
                let pc = addr(rva)?;
                let total = if let Some(ctx) = context {
                    if self.trace_version < 2 { return Err("hit context requires trace_version 2".into()); }
                    self.contextual_hits.entry(Pc(ctx,pc)).or_default()
                } else { self.hits.entry(pc).or_default() };
                add(total,count)?;
            }
            Record::Snapshot { id, entry_rva, regs, memory, note } => {
                if !name(&id) || note.as_ref().is_some_and(|s| s.len() > 4096) || memory.len() > 256
                    || !valid_snapshot_regs(&regs) {
                    return Err("invalid snapshot id, note, registers or memory region count".into());
                }
                let mut left = MAX_SNAPSHOT_BYTES;
                let mut regions = Vec::with_capacity(memory.len());
                for MemoryRow { addr, bytes_hex, writable } in memory {
                    let addr = addr.get()?;
                    let len = bytes_hex.len() / 2;
                    if len == 0 || !bytes_hex.len().is_multiple_of(2) || !bytes_hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                        return Err("snapshot bytes_hex must contain complete hexadecimal byte pairs".into());
                    }
                    addr.checked_add(len as u64).ok_or("snapshot memory range overflows")?;
                    left = left.checked_sub(len).ok_or("snapshot exceeds 1 MiB memory cap")?;
                    *memory_left = memory_left.checked_sub(len).ok_or("trace exceeds 4 MiB snapshot memory cap")?;
                    let bytes = bytes_hex.as_bytes().as_chunks::<2>().0.iter().map(|&[hi, lo]| {
                        let nibble = |b| if b <= b'9' { b - b'0' } else { (b | 32) - b'a' + 10 };
                        nibble(hi) << 4 | nibble(lo)
                    }).collect();
                    regions.push(Memory { addr, bytes, writable });
                }
                regions.sort_unstable_by_key(|r| r.addr);
                if regions.windows(2).any(|w| w[0].addr + w[0].bytes.len() as u64 > w[1].addr) {
                    return Err("overlapping snapshot memory regions".into());
                }
                let entry = addr(entry_rva)?;
                if self.snapshots.insert(id, Snapshot { entry, regs, memory: regions, note }).is_some() {
                    return Err("duplicate trace snapshot id".into());
                }
            }
            Record::Observation { entry_rva, site_rva, reg_ranges, non_null_regs } => {
                if reg_ranges.len() > MAX_REGS || non_null_regs.len() > MAX_REGS
                    || reg_ranges.keys().chain(&non_null_regs).any(|s| !name(s)) {
                    return Err("invalid observation register names or count".into());
                }
                let mut ranges = BTreeMap::new();
                for (reg, [lo, hi]) in reg_ranges {
                    let (lo, hi) = (lo.get()?, hi.get()?);
                    if lo > hi { return Err("observation range has min > max".into()); }
                    ranges.insert(reg, [lo, hi]);
                }
                self.observations.insert(index, Observation {
                    entry: addr(entry_rva)?, site: site_rva.map(addr).transpose()?,
                    reg_ranges: ranges, non_null_regs, payload: raw.into(),
                });
            }
        }
        Ok(())
    }
}

fn add(total: &mut u64, count: u64) -> Result<(), String> {
    if count == 0 { return Err("trace count must be positive".into()); }
    *total = total.checked_add(count).ok_or("trace count overflow")?;
    Ok(())
}

fn name(s: &str) -> bool { !s.is_empty() && s.len() <= 128 && s.bytes().all(|b| b.is_ascii_graphic()) }

fn valid_snapshot_regs(regs: &BTreeMap<String, String>) -> bool {
    regs.len() <= MAX_REGS && regs.iter().all(|(reg, value)| name(reg) && value.strip_prefix("0x")
        .is_some_and(|digits| (1..=128).contains(&digits.len()) && digits.bytes().all(|b| b.is_ascii_hexdigit())))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SHA: &str = "0123456789abcdef0123456789abcdef01234567";

    #[test]
    fn binds_static_base_not_the_runtime_base() -> Result<(), String> {
        let capture = format!(r#"{{"trace_version":1,"image_sha1":"{SHA}","module_base":36864}}"#);
        let trace = Trace::parse(&capture, SHA, 0x8000)?.bind_isa("gba")?;
        let mut header = crate::Header {
            semantic_contract: crate::SemanticContract::new(SHA, "gba", "aapcs",
                crate::ImagePlacement::Cartridge { load_base: 0x8000 }),
            ..Default::default()
        };
        let bound = BoundTrace::bind(&trace, &header).map_err(|error| error.to_string())?;
        assert!(std::ptr::eq(bound.trace(), &trace));

        header.semantic_contract.placement = crate::ImagePlacement::Cartridge { load_base: 0x9000 };
        assert_eq!(BoundTrace::bind(&trace, &header).expect_err("wrong static base"),
            TraceBindError::BaseMismatch { expected: 0x9000, actual: 0x8000 });

        header.semantic_contract.placement = crate::ImagePlacement::Unmapped;
        assert_eq!(BoundTrace::bind(&trace, &header).expect_err("unmapped base must be zero"),
            TraceBindError::BaseMismatch { expected: 0, actual: 0x8000 });
        let zero = Trace::parse(&capture, SHA, 0)?.bind_isa("gba")?;
        BoundTrace::bind(&zero, &header).map_err(|error| error.to_string())?;
        Ok(())
    }

    #[test]
    fn binds_matching_digest_regardless_of_hex_case_and_rejects_mismatched_isa() -> Result<(), String> {
        let capture = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":0,"arch":"x86"}}"#);
        let trace = Trace::parse(&capture, SHA, 0)?;
        let mut header = crate::Header {
            semantic_contract: crate::SemanticContract::new(SHA, "x86", "sysv", crate::ImagePlacement::Unmapped),
            ..Default::default()
        };
        header.semantic_contract.sha1 = SHA.to_ascii_uppercase();
        BoundTrace::bind(&trace, &header).map_err(|error| error.to_string())?;

        header.semantic_contract.isa = "mips".into();
        assert_eq!(BoundTrace::bind(&trace, &header).expect_err("wrong ISA"),
            TraceBindError::IsaMismatch { expected: "mips".into(), actual: "x86".into() });
        header.semantic_contract.isa = "x86".into();
        header.semantic_contract.sha1 = "b".repeat(40);
        assert_eq!(BoundTrace::bind(&trace, &header).expect_err("wrong digest"),
            TraceBindError::DigestMismatch { expected: "b".repeat(40), actual: SHA.into() });
        Ok(())
    }

    #[test]
    fn untyped_hits_are_ambiguous_and_index_binding_requires_an_explicit_isa() -> Result<(), String> {
        let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":0,"records":[
            {{"kind":"hit","rva":4,"count":1}}, {{"kind":"hit","rva":8,"context":0,"count":1}}
        ]}}"#);
        let trace = Trace::parse(&text, SHA, 0)?;
        let header = crate::Header { semantic_contract: crate::SemanticContract::new(SHA, "gba", "aapcs",
            crate::ImagePlacement::Cartridge { load_base: 0 }), ..Default::default() };
        assert_eq!(trace.hits_at(Pc(0, 4)), None);
        assert_eq!(trace.hits_at(Pc(0, 8)), Some(1));
        let mismatch = TraceBindError::IsaMismatch { expected: "gba".into(), actual: String::new() };
        assert_eq!(BoundTrace::bind(&trace, &header).expect_err("missing ISA on borrowed trace"), mismatch);
        assert_eq!(BoundTrace::bind_owned(trace, &header).expect_err("missing ISA on owned trace"), mismatch);
        assert_eq!(Trace::parse(&text, SHA, 0)?.bind_isa("x86")?.hits_at(Pc(0, 4)), Some(1));

        let gba = Trace::parse(&text, SHA, 0)?.bind_isa("gba")?;
        let bound = BoundTrace::bind_owned(gba, &header).map_err(|error| error.to_string())?;
        let trace = bound.trace();
        assert_eq!(trace.exact(trace.code(4, None)), None);
        assert_eq!(trace.hits_at(Pc(0, 4)), None);
        assert_eq!(trace.hits_at(Pc(0, 8)), Some(1));
        Ok(())
    }

    #[test]
    fn mips_static_binding_rejects_rvas_even_at_zero_base() -> Result<(), String> {
        let header = crate::Header { semantic_contract: crate::SemanticContract::new(SHA, "mips", "o32",
            crate::ImagePlacement::MappedBoot { entry: 0xffff_ffff_8000_0000, memory: crate::BootMemory::Mutable }),
            ..Default::default() };
        for (module_base, vptr) in [(0, "0x80006000"), (0x1000, "0xffffffff7ffff000")] {
            let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":{module_base},"arch":"mips","records":[
                {{"kind":"vptr_sample","site_rva":8,"receiver_addr":4,"vptr_rva":"{vptr}"}}
            ]}}"#);
            let trace = Trace::parse_rvas(&text)?;
            assert_eq!(BoundTrace::bind(&trace, &header).expect_err("borrowed RVA trace"), TraceBindError::RvaMode);
            assert_eq!(BoundTrace::bind_owned(trace, &header).expect_err("owned RVA trace"), TraceBindError::RvaMode);
        }
        Ok(())
    }

    #[test]
    fn x86_binding_rechecks_mutated_registers_without_narrowing_vector_values() -> Result<(), String> {
        let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":0,"arch":"x86","records":[
            {{"kind":"snapshot","id":"s","entry_rva":0,"regs":{{"rdi":"0x10","xmm0":"0x10000000000000000"}},"memory":[]}},
            {{"kind":"call_sample","site_rva":4,"callee_rva":0,"regs":{{"rdi":16}}}},
            {{"kind":"observation","entry_rva":0,"reg_ranges":{{"rdi":[1,16]}},"non_null_regs":["rdi"]}}
        ]}}"#);
        let header = crate::Header { semantic_contract: crate::SemanticContract::new(SHA, "x86", "sysv",
            crate::ImagePlacement::Unmapped), ..Default::default() };
        let parse = || Trace::parse(&text, SHA, 0)?.bind_isa("x86");
        let trace = parse()?;
        trace.check_static_image(SHA, "x86", Some(0))?;
        assert_eq!(trace.snapshots["s"].register_word("rdi"), Some(16));
        for (reg, value) in [("", "0x1"), ("r di", "0x1"), ("rdi", ""), ("rdi", "0"), ("rdi", "0x"),
            ("rdi", "€1"), ("rdi", "ab10"), ("rdi", "0x+1"), ("rdi", "0xgg")] {
            let mut trace = parse()?;
            trace.snapshots.get_mut("s").expect("snapshot").regs.insert(reg.into(), value.into());
            assert!(matches!(trace.check_query_header(&header), Err(TraceBindError::InvalidTrace(_))));
            assert!(matches!(BoundTrace::bind_owned(trace, &header), Err(TraceBindError::InvalidTrace(_))));
        }
        let mut trace = parse()?;
        trace.call_samples.get_mut(&4).expect("calls")[0].regs.insert("bad name".into(), 1);
        assert!(matches!(BoundTrace::bind(&trace, &header), Err(TraceBindError::InvalidTrace(_))));
        let mut trace = parse()?;
        trace.observations.get_mut(&2).expect("observation").non_null_regs.insert(String::new());
        assert!(trace.check_static_image(SHA, "x86", Some(0)).is_err());
        Ok(())
    }

    #[test]
    fn binding_rechecks_mutated_range_endpoints_and_order() -> Result<(), String> {
        let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":0,"arch":"gba","records":[
            {{"kind":"mem_range","pc_rva":0,"min_addr":1,"max_addr":4,"write":false}},
            {{"kind":"observation","entry_rva":0,"reg_ranges":{{"r0":[1,4]}},"non_null_regs":[]}}
        ]}}"#);
        let header = crate::Header { semantic_contract: crate::SemanticContract::new(SHA, "gba", "aapcs",
            crate::ImagePlacement::Cartridge { load_base: 0 }), ..Default::default() };
        BoundTrace::bind_owned(Trace::parse(&text, SHA, 0)?, &header).map_err(|error| error.to_string())?;
        for (min, max) in [(1 << 32, 4), (1, 1 << 32), (3, 2)] {
            let mut trace = Trace::parse(&text, SHA, 0)?;
            let range = &mut trace.mem_ranges.get_mut(&0).expect("memory ranges")[0];
            (range.min_addr, range.max_addr) = (min, max);
            assert!(matches!(BoundTrace::bind(&trace, &header), Err(TraceBindError::InvalidTrace(_))));
            let mut trace = Trace::parse(&text, SHA, 0)?;
            trace.observations.get_mut(&1).expect("observation").reg_ranges.insert("r0".into(), [min, max]);
            assert!(matches!(BoundTrace::bind_owned(trace, &header), Err(TraceBindError::InvalidTrace(_))));
        }
        Ok(())
    }

    #[test]
    fn index_binding_rejects_bad_contexts_and_coordinates_even_with_an_isa_tag() -> Result<(), String> {
        for (isa, abi) in [("gba", "aapcs"), ("mips", "o32")] {
            let header = crate::Header { semantic_contract: crate::SemanticContract::new(SHA, isa, abi,
                crate::ImagePlacement::Unmapped), ..Default::default() };
            for row in [r#"{"kind":"hit","rva":4,"context":7,"count":1}"#,
                r#"{"kind":"hit","rva":"0x100000004","count":1}"#]
            {
                let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":0,"arch":"{isa}","records":[{row}]}}"#);
                let trace = Trace::parse(&text, SHA, 0)?;
                assert!(matches!(BoundTrace::bind(&trace, &header), Err(TraceBindError::InvalidTrace(_))), "{isa}: {row}");
                assert!(matches!(BoundTrace::bind_owned(trace, &header), Err(TraceBindError::InvalidTrace(_))), "{isa}: {row}");
            }
        }
        Ok(())
    }

    #[test]
    fn mips_index_binding_canonicalizes_module_data() -> Result<(), String> {
        let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":0,"arch":"mips","records":[
            {{"kind":"vptr_sample","site_rva":8,"receiver_addr":4,"vptr_rva":"0x80006000"}}
        ]}}"#);
        let trace = Trace::parse(&text, SHA, 0)?;
        let header = crate::Header { semantic_contract: crate::SemanticContract::new(SHA, "mips", "o32",
            crate::ImagePlacement::Unmapped), ..Default::default() };
        assert!(matches!(BoundTrace::bind(&trace, &header), Err(TraceBindError::InvalidTrace(_))));
        let bound = BoundTrace::bind_owned(trace, &header).map_err(|error| error.to_string())?;
        let trace = bound.trace();
        assert_eq!(trace.vptr_samples[&8][0].vptr, Vptr::Module(0xffff_ffff_8000_6000));
        BoundTrace::bind(trace, &header).map_err(|error| error.to_string())?;
        Ok(())
    }

    #[test]
    fn narrow_bindings_check_raw_and_rebased_words() {
        for record in [
            r#"{"kind":"hit","rva":4294967295,"count":1}"#,
            r#"{"kind":"edge","src_rva":4,"dst_rva":4294967296,"edge_kind":"indirect_call","count":1}"#,
            r#"{"kind":"call_sample","site_rva":4,"callee_rva":8,"regs":{"r0":"0x100000000"}}"#,
            r#"{"kind":"call_sample","site_rva":4,"callee_rva":8,"regs":{"r0":1},"return_reg":4294967296}"#,
            r#"{"kind":"vptr_sample","site_rva":4,"receiver_addr":4294967296,"vptr_rva":12}"#,
            r#"{"kind":"mem_range","pc_rva":4,"min_addr":4,"max_addr":4294967296,"write":false}"#,
            r#"{"kind":"snapshot","id":"x","entry_rva":4,"regs":{"r0":"0x100000000"},"memory":[]}"#,
        ] {
            let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":16,"records":[{record}]}}"#);
            for isa in ["gba", "x86"] {
                assert_eq!(Trace::parse(&text,SHA,0).expect("wire").bind_isa(isa).is_ok(),isa=="x86","{record}");
            }
        }
    }

    #[test]
    fn mips_registers_are_wide_but_code_is_canonical_and_context_sensitive() {
        let text = format!(r#"{{"trace_version":2,"image_sha1":"{SHA}","module_base":0,"records":[
            {{"kind":"call_sample","site_rva":"0x80004200","callee_rva":"0xffffffff80004210","regs":{{"$sp":"0xffffffff803ff000"}},"return_reg":"0xffffffffffffffff","site_context":1}},
            {{"kind":"edge","src_rva":"0x80004200","src_context":1,"dst_rva":4,"edge_kind":"indirect_call","count":1,"vptr_rva":"0x80006000"}},
            {{"kind":"vptr_sample","site_rva":8,"receiver_addr":4,"vptr_rva":"0x80006000"}}
        ]}}"#);
        let load = |s: &str| Trace::parse(s,SHA,0).expect("wire").bind_isa("mips");
        let trace = load(&text).expect("valid O32");
        let at = Pc(1,0xffff_ffff_8000_4200);
        assert_eq!(trace.edges_at(at,at).count(),1);
        assert_eq!(trace.edges_at(Pc(0,at.1),at).count(),0);
        assert_eq!(trace.edges_at(at,at).next().expect("edge").0.vptr,Some(0xffff_ffff_8000_6000));
        assert_eq!(trace.vptr_samples[&8][0].vptr,Vptr::Module(0xffff_ffff_8000_6000));
        let raw = text.replace("0xffffffff803ff000", "0x803ff000").replace("0xffffffffffffffff", "0x803ff004");
        let parsed = load(&raw).expect("raw arguments");
        let sample = &parsed.call_samples[&0x8000_4200][0];
        assert_eq!(sample.regs["$sp"], 0x803f_f000);
        assert_eq!(sample.return_reg, Some(0x803f_f004));
        let rvas = Trace::parse_rvas(&raw.replace("\"module_base\"", "\"arch\":\"mips\",\"module_base\"")).expect("raw RVAs");
        assert_eq!(rvas.code(0x8000_4200, None).0, 0x8000_4200);
        assert_eq!(rvas.vptr_samples[&8][0].vptr, Vptr::Module(0x8000_6000));
        assert!(Code::selector("mips",0x1_8000_4200).is_err());
        assert!(load(&text.replace("0x80004200","0x180004200")).is_err());
    }

    #[test]
    fn computed_facts_require_an_existing_call_and_unique_abi_arguments() {
        let mut f = {
            let mut fixture = crate::PublishedSummary::fixture();
            fixture.edit_identity().blocks = 1;
            fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
            fixture
        };
        let header = crate::Header { semantic_contract:crate::SemanticContract::new(SHA,"gba",arch_common::abi::AAPCS.name,
            crate::ImagePlacement::Cartridge { load_base:0x0800_0000 }), ..Default::default() };
        f.edit_call_facts().computed.push((0,vec![(0,42)]));
        assert!(f.validate_row(&header).is_err());
        f.edit_joined().indirect_sites = Some(vec![crate::IndirectRecord { source:Some(Pc(0,0x0800_0000)),block:Some(0),
            kind:crate::SiteKind::ComputedCall,completeness:crate::Completeness::Open,origin:crate::SiteOrigin::Field,
            location:None,reason:None,targets:Vec::new(),evidence:Default::default() }]);
        f.validate_row(&header).expect("call facts");
        for bad in [vec![(0,1),(0,2)],vec![(0,1<<32)],vec![(u16::MAX,0)],vec![]] {
            f.edit_call_facts().computed[0].1 = bad;
            assert!(f.validate_row(&header).is_err());
        }
    }

    #[test]
    fn json_and_ndjson_rebase_non_memory_coordinates_and_merge_counts() {
        let h = format!(r#""trace_version":1,"image_sha1":"{SHA}","module_base":"0x9000""#);
        let a = r#"{"kind":"edge","src_rva":4,"dst_rva":"0x10","edge_kind":"indirect_call","count":2,"vptr_rva":20}"#;
        let b = r#"{"kind":"snapshot","id":"capture","entry_rva":4,"regs":{"r0":"0x42"},"memory":[{"addr":"0x9100","bytes_hex":"a1B2","writable":true}]}"#;
        for input in [format!("{{{h},\n\"records\":[{a},{b},{a}]}}"), format!("{{{h}}}\n{a}\n{b}\n{a}\n")] {
            let trace = Trace::parse(&input, SHA, 0x1000).expect("valid trace");
            assert!(!trace.truncated);
            assert_eq!(trace.edges[&0x1004][&Edge { dst: 0x1010, kind: EdgeKind::IndirectCall, vptr: Some(0x1014),
                src_context: None, dst_context: None, vptr_offset: None, owner: None, owner_context: None, vptr_at_load: false }], 4);
            assert_eq!(trace.snapshots["capture"].entry, 0x1004);
            assert_eq!(trace.snapshots["capture"].memory[0].addr, 0x9100);
            assert_eq!(trace.snapshots["capture"].memory[0].bytes, [0xa1, 0xb2]);
        }
    }

    #[test]
    fn samples_are_v2_only_and_only_module_coordinates_move() {
        let rows = [
            r#"{"kind":"call_sample","site_rva":4,"callee_rva":"0x10","regs":{"rdi":"0x9000"},"return_reg":3}"#,
            r#"{"kind":"mem_range","pc_rva":4,"min_addr":16,"max_addr":"0x20","stride":0,"write":false}"#,
            r#"{"kind":"vptr_sample","site_rva":4,"receiver_addr":42,"vptr_rva":"0x20"}"#,
            r#"{"kind":"vptr_sample","site_rva":4,"receiver_addr":42,"vptr_value":"0x20"}"#,
        ];
        let h = format!(r#""trace_version":2,"image_sha1":"{SHA}","module_base":"0x9000""#);
        for text in [format!("{{{h},\"records\":[{}]}}", rows.join(",")), format!("{{{h}}}\n{}", rows.join("\n"))] {
            let t = Trace::parse(&text, SHA, 0x1000).expect("v2");
            let call = &t.call_samples[&0x1004][0];
            assert_eq!((call.callee, call.regs["rdi"], call.return_reg), (0x1010, 0x9000, Some(3)));
            let m = &t.mem_ranges[&0x1004][0];
            assert_eq!((m.min_addr, m.max_addr, m.stride, m.write), (16, 32, Some(0), false));
            let v = &t.vptr_samples[&0x1004];
            assert_eq!((v[0].receiver_addr, v[0].vptr, v[1].vptr), (42, Vptr::Module(0x1020), Vptr::External(32)));
        }
        for row in rows {
            assert!(Trace::parse(&format!("{{{h}}}\n{row}").replace("version\":2", "version\":1"), SHA, 0).is_err());
            assert!(Trace::parse(&format!("{{{h}}}\n{}", row.replacen('{', "{\"extra\":1,", 1)), SHA, 0).is_err());
            assert!(Trace::parse(&format!("{{{h}}}\n{row}"), SHA, u64::MAX).is_err());
        }
        let registers = (0..=MAX_REGS).map(|i| format!(r#""r{i}":1"#)).collect::<Vec<_>>().join(",");
        for row in [
            rows[0].replace(r#""rdi":"0x9000""#, &registers), rows[0].replace(r#""rdi":"0x9000""#, ""),
            rows[0].replace(r#""rdi":"0x9000""#, r#""a":1,"a":2"#), rows[0].replace("0x10", "0xffffffffffffffff"),
            rows[1].replace(":16", ":33"), rows[1].replace(":0,", ":-1,"),
            rows[2].replace("0x20", "0xffffffffffffffff"), rows[2].replace(":42", ":42,\"vptr_value\":2"),
            rows[2].replace(r#","vptr_rva":"0x20""#, ""),
        ] {
            assert!(Trace::parse(&format!("{{{h}}}\n{row}"), SHA, 0).is_err(), "{row}");
        }
    }

    #[test]
    fn truncated_headers_preserve_rows_in_both_formats() {
        let header = format!(r#""trace_version":1,"image_sha1":"{SHA}","module_base":0,"truncated":true"#);
        let row = r#"{"kind":"hit","rva":4,"count":3}"#;
        for text in [format!("{{{header},\"records\":[{row}]}}"), format!("{{{header}}}\n{row}\n")] {
            let trace = Trace::parse(&text, SHA, 0x1000).expect("truncated trace");
            assert!(trace.truncated);
            assert_eq!(trace.hits[&0x1004], 3);
            assert!(Trace::parse(&text.replace("\"truncated\"", "\"unknown\""), SHA, 0x1000).is_err());
        }
    }

    #[test]
    fn positional_v1_documents_keep_records_as_the_fourth_field() {
        let trace = Trace::parse(&format!(r#"[1,"{SHA}",0,[]]"#), SHA, 0).expect("positional v1 document");
        assert!(!trace.truncated);
        let trace = Trace::parse(&format!(r#"[1,"{SHA}",0,[{{"kind":"hit","rva":4,"count":3}}],true]"#), SHA, 0)
            .expect("positional truncated document");
        assert!(trace.truncated);
        assert_eq!(trace.hits[&4], 3);
    }

    #[test]
    fn bad_binding_or_record_is_not_accepted() {
        let h = format!(r#"{{"trace_version":1,"image_sha1":"{SHA}","module_base":0}}"#);
        assert!(Trace::parse(&h, &"0".repeat(40), 0).expect_err("wrong image").contains("image_sha1 mismatch"));
        for record in [r#"{"kind":"hit","rva":1,"count":1,"extra":0}"#, r#"{"kind":"hit","rva":1,"count":0}"#,
            r#"{"kind":"hit","rva":"ffffffffffffffff","count":1}"#,
            r#"{"kind":"snapshot","id":"x","entry_rva":0,"regs":{},"memory":[{"addr":2,"bytes_hex":"aabb","writable":true},{"addr":3,"bytes_hex":"cc","writable":false}]}"#] {
            assert!(Trace::parse(&format!("{h}\n{record}"), SHA, 1).is_err(), "accepted {record}");
        }
    }

    #[test]
    fn escaped_record_bytes_count_toward_the_limit_in_both_formats() {
        let header = format!(r#""trace_version":1,"image_sha1":"{SHA}","module_base":0"#);
        let snapshot = |n: usize| format!(r#"{{"kind":"snapshot","id":"s","entry_rva":0,"regs":{{}},"memory":[{{"addr":1,"bytes_hex":"{}","writable":true}}]}}"#,
            r"\u0030\u0030".repeat(n));
        for n in [MAX_RECORD / 12 - 100, MAX_RECORD / 12] {
            let row = snapshot(n);
            for text in [format!("{{{header},\"rec\\u006frds\":[{row}]}}"), format!("{{{header}}}\n{row}")] {
                let result = Trace::parse(&text, SHA, 0);
                if row.len() <= MAX_RECORD {
                    assert_eq!(result.expect("within wire limit").snapshots["s"].memory[0].bytes.len(), n);
                } else {
                    assert!(result.expect_err("oversize on the wire").contains("record size"));
                }
            }
        }
    }

    #[test]
    fn check_static_image_rejects_mutated_zero_count_trace() {
        let header = format!(r#"{{"trace_version":1,"image_sha1":"{SHA}","module_base":0}}"#);
        let row = r#"{"kind":"hit","rva":4,"count":3}"#;
        let mut trace = Trace::parse(&format!("{header}\n{row}\n"), SHA, 0x1000)
            .expect("valid trace")
            .bind_isa("x86")
            .expect("bind isa");
        assert!(trace.check_static_image(SHA, "x86", Some(0x1000)).is_ok());
        trace.hits.insert(0x1004, 0);
        let err = trace
            .check_static_image(SHA, "x86", Some(0x1000))
            .expect_err("zero-count hit must be rejected");
        assert!(err.contains("invalid trace"), "{err}");
    }
}
