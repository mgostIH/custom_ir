//! Image-bound runtime witnesses. Neither a missing edge nor a recorded range is a proof.
use std::{
    collections::{BTreeMap, BTreeSet}, fs, io::Read, path::Path,
};

use serde::{Deserialize, de::IgnoredAny};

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
}

#[derive(Debug)]
pub struct Snapshot {
    pub entry: u64,
    pub regs: BTreeMap<String, String>,
    pub memory: Vec<Memory>,
    pub note: Option<String>,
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
}

impl CallSample {
    /// Only actual arguments at this exact call are comparable. The callee's
    /// `caller_arguments` join describes known direct calls, not every caller.
    pub fn check(&self, header: &crate::Header, owner: &crate::FunctionSummary, pc: crate::Pc,
        target: crate::Pc, callee: Option<&crate::FunctionSummary>, issues: &mut Vec<String>) {
        let Some((arch, abi)) = crate::query::register_model(header) else { return };
        for edge in owner.calls.iter().filter(|e| e.source == pc && e.target == target) {
            for arg in &edge.args {
                let crate::CallArgValue::Const { v } = arg.value else { continue };
                let Some(reg) = arch.register(ir_core::ast::RegId(arg.register)) else { continue };
                if let Some(&actual) = self.regs.get(reg.name) && actual != v {
                    issues.push(format!("argument {}={actual:#x} disagrees with site constant {v:#x}", reg.name));
                }
            }
        }
        if let (Some(value), Some(result), Some(callee)) = (self.return_reg, abi.results.first(), callee)
            && callee.returns_mode.is_none()
            && let Some(fact) = callee.returns.iter().find(|f| f.register == result.0)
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
}

/// Module coordinates have already been normalized. External values have no
/// static image coordinate, even if they alias a static address numerically.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Vptr { Module(u64), External(u64) }

impl Vptr {
    /// The table prefix may be absent, or too short. Absence isn't exclusion.
    pub fn recorded_target(self, index: &crate::Index, slot: crate::DispatchSlot) -> Option<crate::Pc> {
        let Self::Module(base) = self else { return None };
        crate::dispatch::layout(&index.exports.as_ref()?.tables, base)?.slot(slot.offset)
    }
}

#[derive(Debug, serde::Serialize)]
pub struct VptrSample {
    pub receiver_addr: u64,
    pub vptr: Vptr,
}

#[derive(Debug)]
pub struct Trace {
    pub trace_version: u32,
    pub image_sha1: String,
    /// Runtime origin used by the producer. Memory and registers are not rebased.
    pub module_base: u64,
    pub image_base: u64,
    pub truncated: bool,
    pub edges: BTreeMap<u64, BTreeMap<Edge, u64>>,
    pub hits: BTreeMap<u64, u64>,
    pub snapshots: BTreeMap<String, Snapshot>,
    /// Observation rows keyed by their zero-based index in the trace records.
    pub observations: BTreeMap<usize, Observation>,
    /// Keyed by static source PC, retaining capture order within each site.
    pub call_samples: BTreeMap<u64, Vec<CallSample>>,
    pub mem_ranges: BTreeMap<u64, Vec<MemRange>>,
    pub vptr_samples: BTreeMap<u64, Vec<VptrSample>>,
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
    Edge { src_rva: Address, dst_rva: Address, edge_kind: EdgeKind, count: u64, vptr_rva: Option<Address> },
    Hit { rva: Address, count: u64 },
    Snapshot { id: String, entry_rva: Address, regs: BTreeMap<String, String>, memory: Vec<MemoryRow>, note: Option<String> },
    Observation { entry_rva: Address, site_rva: Option<Address>, reg_ranges: BTreeMap<String, [Address; 2]>, non_null_regs: BTreeSet<String> },
    CallSample { site_rva: Address, callee_rva: Address, regs: SampleRegs, return_reg: Option<Address> },
    MemRange { pc_rva: Address, min_addr: Address, max_addr: Address, stride: Option<Address>, write: bool },
    VptrSample { site_rva: Address, receiver_addr: Address, vptr_rva: Option<Address>, vptr_value: Option<Address> },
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

fn check_digest(digest: &str, expected: &str) -> Result<(), String> {
    if !digest.eq_ignore_ascii_case(expected) {
        return Err(format!("trace image_sha1 mismatch: trace {digest}, active image {expected}"));
    }
    Ok(())
}

impl Trace {
    pub fn load(path: &Path, image_sha1: &str, image_base: u64) -> Result<Self, String> {
        Self::load_with_binding(path, image_sha1, Some(image_base))
    }

    /// Validate the image binding and load snapshot coordinates at their runtime base.
    pub fn load_runtime(path: &Path, image_sha1: &str) -> Result<Self, String> {
        Self::load_with_binding(path, image_sha1, None)
    }

    fn load_with_binding(path: &Path, image_sha1: &str, image_base: Option<u64>) -> Result<Self, String> {
        let load = || -> Result<Self, String> {
            let meta = fs::metadata(path).map_err(|e| e.to_string())?;
            if !meta.is_file() || meta.len() > MAX_FILE as u64 { return Err("expected a regular trace file of at most 16 MiB".into()); }
            let mut text = String::new();
            fs::File::open(path).map_err(|e| e.to_string())?.take(MAX_FILE as u64 + 1)
                .read_to_string(&mut text).map_err(|e| e.to_string())?;
            Self::parse_with_binding(&text, image_sha1, image_base)
        };
        load().map_err(|e| format!("{}: {e}", path.display()))
    }

    pub fn parse(text: &str, image_sha1: &str, image_base: u64) -> Result<Self, String> {
        Self::parse_with_binding(text, image_sha1, Some(image_base))
    }

    fn parse_with_binding(text: &str, expected: &str, image_base: Option<u64>) -> Result<Self, String> {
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
            let Document { trace_version, image_sha1, module_base, truncated, .. } =
                serde_json::from_str(text).map_err(|e| format!("invalid trace JSON or NDJSON header: {e}"))?;
            let mut trace = Self::new(Header { trace_version, image_sha1, module_base, truncated }, expected, image_base)?;
            document_records(record_array(text).ok_or("trace records must be an array")?,
                |i, raw, row| trace.push(i, raw, row, &mut memory_left))?;
            Ok(trace)
        }
    }

    pub fn check_image(&self, expected: &str) -> Result<(), String> {
        check_digest(&self.image_sha1, expected)
    }

    fn new(header: Header, expected: &str, image_base: Option<u64>) -> Result<Self, String> {
        if !(1..=VERSION).contains(&header.trace_version) { return Err(format!("unsupported trace_version {}; expected 1 or {VERSION}", header.trace_version)); }
        if !crate::is_sha1(&header.image_sha1) { return Err("trace image_sha1 must be 40 hexadecimal digits".into()); }
        check_digest(&header.image_sha1, expected)?;
        let module_base = header.module_base.get()?;
        let trace = Self { image_sha1: header.image_sha1.to_ascii_lowercase(), module_base, image_base: image_base.unwrap_or(module_base),
            trace_version: header.trace_version, call_samples: BTreeMap::new(), mem_ranges: BTreeMap::new(), vptr_samples: BTreeMap::new(),
            truncated: header.truncated,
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
            Record::CallSample { site_rva, callee_rva, regs, return_reg } => {
                self.call_samples.entry(addr(site_rva)?).or_default().push(CallSample {
                    callee: addr(callee_rva)?, regs: regs.0, return_reg: return_reg.map(Address::get).transpose()?,
                });
            }
            Record::MemRange { pc_rva, min_addr, max_addr, stride, write } => {
                let (min_addr, max_addr) = (min_addr.get()?, max_addr.get()?);
                if min_addr > max_addr { return Err("memory range has min_addr > max_addr".into()); }
                self.mem_ranges.entry(addr(pc_rva)?).or_default().push(MemRange {
                    min_addr, max_addr, stride: stride.map(Address::get).transpose()?, write,
                });
            }
            Record::VptrSample { site_rva, receiver_addr, vptr_rva, vptr_value } => {
                let vptr = match (vptr_rva, vptr_value) {
                    (Some(rva), None) => Vptr::Module(addr(rva)?),
                    (None, Some(value)) => Vptr::External(value.get()?),
                    _ => return Err("vptr sample requires exactly one of vptr_rva or vptr_value".into()),
                };
                self.vptr_samples.entry(addr(site_rva)?).or_default().push(VptrSample { receiver_addr: receiver_addr.get()?, vptr });
            }
            Record::Edge { src_rva, dst_rva, edge_kind, count, vptr_rva } => {
                let key = Edge { dst: addr(dst_rva)?, kind: edge_kind, vptr: vptr_rva.map(addr).transpose()? };
                add(self.edges.entry(addr(src_rva)?).or_default().entry(key).or_default(), count)?;
            }
            Record::Hit { rva, count } => add(self.hits.entry(addr(rva)?).or_default(), count)?,
            Record::Snapshot { id, entry_rva, regs, memory, note } => {
                if !name(&id) || note.as_ref().is_some_and(|s| s.len() > 4096) || memory.len() > 256
                    || regs.len() > MAX_REGS || regs.iter().any(|(reg, value)| !name(reg) || !reg_hex(value)) {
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

fn reg_hex(value: &str) -> bool {
    value.strip_prefix("0x").is_some_and(|digits| (1..=128).contains(&digits.len()) && digits.bytes().all(|b| b.is_ascii_hexdigit()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SHA: &str = "0123456789abcdef0123456789abcdef01234567";

    #[test]
    fn json_and_ndjson_rebase_non_memory_coordinates_and_merge_counts() {
        let h = format!(r#""trace_version":1,"image_sha1":"{SHA}","module_base":"0x9000""#);
        let a = r#"{"kind":"edge","src_rva":4,"dst_rva":"0x10","edge_kind":"indirect_call","count":2,"vptr_rva":20}"#;
        let b = r#"{"kind":"snapshot","id":"capture","entry_rva":4,"regs":{"r0":"0x42"},"memory":[{"addr":"0x9100","bytes_hex":"a1B2","writable":true}]}"#;
        for input in [format!("{{{h},\n\"records\":[{a},{b},{a}]}}"), format!("{{{h}}}\n{a}\n{b}\n{a}\n")] {
            let trace = Trace::parse(&input, SHA, 0x1000).expect("valid trace");
            assert!(!trace.truncated);
            assert_eq!(trace.edges[&0x1004][&Edge { dst: 0x1010, kind: EdgeKind::IndirectCall, vptr: Some(0x1014) }], 4);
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
}
