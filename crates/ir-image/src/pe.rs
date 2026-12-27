//! A PE32+ x86-64 EXE or DLL as one guest address space.
//!
//! Headers are read-only; section raw bytes (excluding file-alignment padding)
//! are followed by zero fill to VirtualSize. Only executable sections admit
//! code. Read-only sections are immutable after DIR64 fixups and eager imports
//! are bound to distinct synthetic addresses above the image, never rebound.
//! Delay imports are not bound here; their IAT and module handles stay mutable,
//! as do load-config pointer slots, the security cookie and the TLS index.
//! Bound-import hints are ignored. Unsupported loader fixups, inconsistent or
//! overlapping tables, and overlaps between eager IAT slots and other loader
//! writes are refused. Metadata must fit in file-backed bytes.
//! Pdata primaries bound discovery to their own range and their chained ranges,
//! not to the gaps between them. The entry, unwind handlers, TLS callbacks and
//! code exports also seed roots. Forwarders and data exports do not admit code.
use std::{collections::{BTreeMap, BTreeSet}, sync::Mutex};

use arch_common::{ByteSpan, FileOffset, ImagePlacement, Lifted, Lifter, RuntimeVa, StaticVa, TargetProfile, Window, image_sha1};
use arch_common::registers::x86::LONG;
use crate::ReadonlyPurpose;
use ir_core::provenance::Address;

use ir_analysis::geometry::SegmentGeometry;
use ir_analysis::pe::{self as geometry, EXECUTE, PAGE, WRITE, canonical_span, insert_slot, u16_at, u32_at, u64_at};
const IMPORT_STRIDE: u64 = 16;
const ORDINAL: u64 = 1 << 63;
const EXPORT: usize = 0;
const IMPORT: usize = 1;
const EXCEPTION: usize = 3;
const CERTIFICATE: usize = 4;
const RELOC: usize = 5;
const TLS: usize = 9;
const CONFIG: usize = 10;
const IAT: usize = 12;
const DELAY: usize = 13;

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Rva(u32);

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct VAddr(u64);

type Span = (Rva, Rva);

impl Rva {
    fn checked_add(self, bytes: u32) -> Option<Self> { self.0.checked_add(bytes).map(Self) }
    fn checked_sub(self, start: Self) -> Option<u32> { self.0.checked_sub(start.0) }
    fn saturating_sub(self, bytes: u32) -> Self { Self(self.0.saturating_sub(bytes)) }
    fn is_multiple_of(self, alignment: u32) -> bool { self.0.is_multiple_of(alignment) }
}

// Only validated spans use unchecked arithmetic. Subtracting two RVAs gives a byte count.
impl std::ops::Add<u32> for Rva {
    type Output = Self;
    fn add(self, bytes: u32) -> Self { Self(self.0 + bytes) }
}

impl std::ops::Sub for Rva {
    type Output = u32;
    fn sub(self, start: Self) -> u32 { self.0 - start.0 }
}

impl std::fmt::LowerHex for Rva {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::LowerHex::fmt(&self.0, out) }
}

fn rva_to_va(base: u64, rva: Rva) -> Option<VAddr> { base.checked_add(u64::from(rva.0)).map(VAddr) }

fn va_to_rva(base: u64, va: VAddr) -> Option<Rva> { u32::try_from(va.0.checked_sub(base)?).ok().map(Rva) }

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ImportName {
    Name(String),
    Ordinal(u16),
}

/// One eager import, including its guest IAT slot and synthetic binding.
#[derive(Clone, Debug)]
pub struct Import {
    pub dll: String,
    pub name: ImportName,
    pub slot: u64,
    pub address: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExportTarget {
    Address(u64),
    Forwarder(String),
}

/// One export name (or an ordinal-only export), including data and forwarders.
#[derive(Clone, Debug)]
pub struct Export {
    pub name: Option<String>,
    pub ordinal: u32,
    pub target: ExportTarget,
}

#[derive(Clone)]
struct Section {
    name: [u8; 8],
    start: Rva,
    offset: u32,
    backed: u32,
    flags: u32,
    rdata: bool,
    geometry: SegmentGeometry,
    bytes: Vec<u8>,
}

impl Section {
    fn end(&self) -> Rva { self.start + self.bytes.len() as u32 }
}

/// Union of decoded instruction ranges outside pdata, keyed by RVA.
#[derive(Default)]
struct DecodedCode(BTreeMap<Rva, Rva>);

impl DecodedCode {
    fn insert(&mut self, mut start: Rva, mut end: Rva) {
        if let Some((&lo, &hi)) = self.0.range(..=start).next_back() && start <= hi {
            if end <= hi { return; }
            start = lo;
        }
        while let Some((&lo, &hi)) = self.0.range((std::ops::Bound::Excluded(start), std::ops::Bound::Included(end))).next() {
            end = end.max(hi);
            self.0.remove(&lo);
        }
        self.0.insert(start, end);
    }
}

/// Per-discovery boundary evidence. A second build over the same admitted image
/// must not inherit boundaries recorded by the first build's secondary passes.
pub struct LeafCatalog<'a> {
    image: &'a Executable,
    decoded: Mutex<DecodedCode>,
}

impl<'a> LeafCatalog<'a> {
    pub fn new(image: &'a Executable) -> Self {
        Self { image, decoded: Mutex::default() }
    }

    pub fn decode(&self, root: Address, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        crate::guard_instruction(|len| self.image.overlaps_import_slot(address.pc, len),
            || self.image.decode_tracking(root, address, lifter, Some(&self.decoded)), crate::reject_unverified)
    }

    pub fn leaf_end(&self, entry: Address) -> Option<u64> {
        self.image.tracked_leaf_end(entry, &self.decoded)
    }
}

/// One loaded executable, using RVAs internally and guest addresses at its API.
/// ```compile_fail
/// fn move_slots(image: &mut ir_image::pe::Executable) { image.base -= 8; }
/// ```
pub struct Executable {
    pub digest: String,
    base: u64,
    pub preferred: u64,
    pub entry: Option<Address>,
    pub functions: std::sync::Arc<crate::Functions>,
    pub roots: BTreeSet<Address>,
    pub imports: BTreeMap<u64, String>,
    import_table: Vec<Import>,
    import_slots: Vec<Span>,
    pub import_counts: BTreeMap<String, usize>,
    pub exports: Vec<Export>,
    pub delay_imports: usize,
    sections: Vec<Section>,
    readonly: Vec<Span>,
    initial_data: Vec<Span>,
    /// All pdata ranges, indexed by start: (end, owning primary start).
    ranges: BTreeMap<Rva, Span>,
    /// Populated by catalog discovery only when structural leaf recovery is enabled.
    decoded_code: std::sync::OnceLock<Mutex<DecodedCode>>,
    relocations: usize,
    /// File-backed, aligned DIR64 words in immutable non-executable sections.
    table_fixups: Vec<Rva>,
    /// All validated DIR64 relocation RVAs across mapped sections (for runtime attestation).
    dir64_rvas: Vec<Rva>,
    config_slots: usize,
    pub guard_dispatch: Option<u64>,
    /// Structural header/directory/relocation spans (guest VAs) refused by `ImageRevision` patching.
    structural_spans: Vec<(u64, u64, &'static str)>,
    /// Merged, sorted `[lo, hi)` byte spans written by `clone_with_patches` (empty when unpatched).
    patch_spans: Vec<(u64, u64)>,
}


fn rva_at(data: &[u8], at: usize) -> Rva { Rva(u32_at(data, at)) }

// The loader has already checked base + SizeOfImage for mapped RVAs.
fn at(base: u64, rva: Rva) -> Address {
    Address { context: LONG, pc: rva_to_va(base, rva).expect("validated PE image span").0 }
}


fn overlap(a: Span, b: Span) -> bool { a.0 < b.1 && b.0 < a.1 }


pub fn analysis_lifter(assume_default_mxcsr: bool) -> impl Lifter {
    crate::elf::analysis_lifter(assume_default_mxcsr)
}

impl Executable {
    pub fn load(bytes: &[u8], base: Option<u64>) -> Result<Self, String> {
        Self::load_bound(bytes, base, false, None)
    }

    pub(super) fn load_bound(bytes: &[u8], base: Option<u64>, auto: bool,
        bind: Option<crate::SnapshotBinding<'_>>,
    ) -> Result<Self, String> {
        let geometry::Layout { preferred, base: layout_base, image_size, flags, opt, directories, raw, sections } = geometry::layout(bytes, base)?;
        let directory_count = directories.len() / 8;
        let sections: Vec<Section> = sections.into_iter().map(|s| {
            let mut mapped = vec![0; s.size as usize];
            mapped[..s.data.len()].copy_from_slice(s.data);
            Section { name:s.name, start:Rva(s.start), offset:s.offset, backed:s.data.len() as u32, flags:s.flags,
                rdata: &s.name == b".rdata\0\0" && s.flags & (EXECUTE | WRITE) == 0, geometry:s.geometry, bytes:mapped }
        }).collect();
        let mut image = Self {
            digest: String::new(), base: preferred, preferred, entry: None,
            functions: Default::default(), roots: BTreeSet::new(), imports: BTreeMap::new(), import_table: Vec::new(),
            import_slots: Vec::new(),
            import_counts: BTreeMap::new(), exports: Vec::new(), delay_imports: 0, sections,
            readonly: Vec::new(), ranges: BTreeMap::new(), relocations: 0, table_fixups: Vec::new(), dir64_rvas: Vec::new(), config_slots: 0,
            guard_dispatch: None,
            decoded_code: Default::default(),
            initial_data: Vec::new(),
            structural_spans: Vec::new(),
            patch_spans: Vec::new(),
        };
        let mut dirs = [None; 16];
        let mut directory_spans = BTreeMap::new();
        for (i, dst) in dirs.iter_mut().enumerate().take(directory_count) {
            let start = u32_at(opt, 112 + i * 8);
            let size = u32_at(opt, 116 + i * 8);
            if (start, size) == (0, 0) { continue; }
            let end = start.checked_add(size).ok_or("PE data-directory bounds overflow")?;
            if i == 14 && start != 0 && size != 0 {
                return Err("unsupported .NET/CLR managed PE executable (data directory 14 present); only native x86-64 PE32+ is supported".into());
            }
            if start == 0 || size == 0 || matches!(i, 7 | 8 | 14 | 15) {
                return Err(format!("malformed or unsupported PE data directory {i}"));
            }
            if i == CERTIFICATE {
                if !start.is_multiple_of(8) || end as usize > bytes.len()
                    || raw.range(..end).next_back().is_some_and(|(_, &raw_end)| raw_end > start) {
                    return Err("PE certificate table is unaligned, out of file or overlaps mapped data".into());
                }
                continue;
            }
            let (start, end) = (Rva(start), Rva(end));
            image.backed(start, size).ok_or_else(|| format!("PE data directory {i} is not file-backed"))?;
            insert_slot(&mut directory_spans, start, end, "PE data directories")?;
            *dst = Some((start, end));
        }
        let fixups = image.dir64_fixups(&dirs, flags & 1 != 0)?;
        let validate_rebase = |base| {
            if fixups.is_empty() {
                if auto { return Err("--base auto requires a relocatable image with DIR64 relocations".to_string()); }
                if base != preferred {
                    return Err(if dirs[RELOC].is_none() { "cannot rebase PE image without base relocations" }
                        else { "cannot rebase PE image without DIR64 relocations" }.into());
                }
            }
            Ok(())
        };
        validate_rebase(base.unwrap_or(preferred))?;
        let hash = || crate::hex_digest(image_sha1(bytes));
        if let Some(bind) = bind {
            image.digest = hash();
            let snapshot_base = bind(&image.digest)?;
            if base.is_none() {
                geometry::validate_base(snapshot_base, u64::from(PAGE), image_size)?;
                validate_rebase(snapshot_base)?;
            }
            image.base = base.unwrap_or(snapshot_base);
        } else {
            image.base = base.unwrap_or(preferred);
        }
        if image.base != layout_base {
            for section in &mut image.sections {
                section.geometry = section
                    .geometry
                    .rebase(TargetProfile::x86_64_pe(), layout_base, image.base)
                    .map_err(|e| format!("PE section at RVA {:#x} does not fit base {:#x}: {e}", section.start, image.base))?;
            }
        }
        image.apply_fixups(preferred, &fixups);
        let headers_size = u32_at(opt, 60);
        if headers_size > 0 {
            image.structural_spans.push((
                image.base,
                image.base.saturating_add(u64::from(headers_size)),
                "PE header/section table",
            ));
        }
        for (i, dir) in dirs.iter().enumerate() {
            if let Some((start, end)) = dir {
                let region = match i {
                    EXPORT => "PE export directory",
                    IMPORT => "PE import directory",
                    EXCEPTION => "PE exception (.pdata) directory",
                    RELOC => "PE base-relocation directory",
                    TLS => "PE TLS directory",
                    CONFIG => "PE load-config directory",
                    IAT => "PE IAT directory",
                    _ => "PE data directory",
                };
                image.structural_spans.push((
                    image.base.saturating_add(u64::from(start.0)),
                    image.base.saturating_add(u64::from(end.0)),
                    region,
                ));
            }
        }
        for &rva in fixups.keys() {
            let va = image.base.saturating_add(u64::from(rva.0));
            image.structural_spans.push((va, va.saturating_add(8), "PE DIR64 relocation slot"));
        }
        image.finish(&dirs, rva_at(opt, 16), fixups, image_size, image.base != preferred)?;
        if image.digest.is_empty() { image.digest = hash(); }
        Ok(image)
    }

    fn section(&self, rva: Rva) -> Option<&Section> {
        let i = self.sections.partition_point(|section| section.start <= rva);
        self.sections.get(i.checked_sub(1)?).filter(|section| rva < section.end())
    }

    fn backed(&self, rva: Rva, len: u32) -> Option<&[u8]> {
        let section = self.section(rva)?;
        let start = rva - section.start;
        let end = start.checked_add(len)?;
        (end <= section.backed).then(|| &section.bytes[start as usize..end as usize])
    }

    fn mapped(&self, rva: Rva, len: u32) -> bool {
        self.section(rva).is_some_and(|s| len <= s.end() - rva)
    }

    fn code_rva_end(&self, rva: Rva) -> Option<Rva> {
        self.section(rva).filter(|section| section.flags & EXECUTE != 0).map(Section::end)
    }

    fn write_word(&mut self, rva: Rva, word: u64) {
        let index = self.sections.partition_point(|s| s.start <= rva) - 1;
        let section = &mut self.sections[index];
        let start = (rva - section.start) as usize;
        section.bytes[start..start + 8].copy_from_slice(&word.to_le_bytes());
    }

    pub fn code_end(&self, pc: u64) -> Option<u64> {
        let rva = va_to_rva(self.base, VAddr(pc))?;
        Some(at(self.base, self.code_rva_end(rva)?).pc)
    }

    pub fn code_bytes(&self, address: Address, len: u64) -> Option<&[u8]> {
        if address.context != LONG { return None; }
        let rva = va_to_rva(self.base, VAddr(address.pc))?;
        let section = self.section(rva).filter(|s| s.flags & EXECUTE != 0)?;
        let start = (rva - section.start) as usize;
        section.bytes.get(start..start.checked_add(usize::try_from(len).ok()?)?)
    }

    pub fn synthetic_import(&self, address: u64) -> bool {
        self.imports.range(..=address).next_back().is_some_and(|(&start, _)| address - start < IMPORT_STRIDE)
    }

    pub fn decode(&self, address: Address, limit: Option<u64>, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        if address.context != LONG { return Ok(None); }
        let Some(rva) = va_to_rva(self.base, VAddr(address.pc)) else { return Ok(None) };
        let Some(section) = self.section(rva).filter(|s| s.flags & EXECUTE != 0) else { return Ok(None) };
        let size = limit.map_or(u64::MAX, |end| end.saturating_sub(address.pc)).min(u64::from(section.end() - rva));
        if size == 0 { return Ok(None); }
        let start = (rva - section.start) as usize;
        lifter.lift(Window { address, bytes: &section.bytes[start..start + size as usize] }).map(Some)
    }

    /// Exact primary pdata extent. Export names are optional, and a chained
    /// fragment cannot independently authorize a receipt.
    pub fn extent(&self, entry: Address) -> Option<u64> {
        if entry.context != LONG { return None; }
        let start = va_to_rva(self.base, VAddr(entry.pc))?;
        let &(end, owner) = self.ranges.get(&start)?;
        (owner == start).then(|| u64::from(end - start))
    }

    /// Primary `.pdata` owner VA if `entry` lies inside any `.pdata` range.
    pub fn owner_of(&self, entry: Address) -> Option<u64> {
        if entry.context != LONG { return None; }
        let rva = va_to_rva(self.base, VAddr(entry.pc))?;
        let (_, owner) = self.function_range(rva)?;
        Some(at(self.base, owner).pc)
    }

    /// `(start_va, end_va, owner_va)` for the `.pdata` range containing `address`.
    pub fn range_of(&self, address: Address) -> Option<(u64, u64, u64)> {
        if address.context != LONG { return None; }
        let rva = va_to_rva(self.base, VAddr(address.pc))?;
        let (&start, &(end, owner)) = self.ranges.range(..=rva).next_back()?;
        (rva < end).then(|| (at(self.base, start).pc, at(self.base, end).pc, at(self.base, owner).pc))
    }

    /// File-backed prefix of the executable section containing `address`.
    pub fn executable_backing_slice(&self, address: Address) -> Option<(u64, &[u8])> {
        if address.context != LONG { return None; }
        let rva = va_to_rva(self.base, VAddr(address.pc))?;
        let section = self.section(rva)?;
        let (backed, _) = section.geometry.executable_backing_span()?;
        if !backed.contains(StaticVa(address.pc)) { return None; }
        Some((backed.start().get(), &section.bytes[..backed.len() as usize]))
    }

    fn function_range(&self, rva: Rva) -> Option<Span> {
        self.ranges.range(..=rva).next_back().and_then(|(_, &(end, owner))| (rva < end).then_some((end, owner)))
    }

    /// Even a partially patched immediate is not instruction evidence.
    pub fn decode_admitted(&self, root: Address, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        crate::guard_instruction(|len| self.overlaps_import_slot(address.pc, len),
            || self.decode_scoped(root, address, lifter), crate::reject_unverified)
    }

    fn patched_limit(&self, frag_start: Rva, frag_end: Rva, addr: u64) -> u64 {
        let base_start = at(self.base, frag_start).pc;
        let base_end = at(self.base, frag_end).pc;
        if self.patch_spans.is_empty() {
            return base_end;
        }
        let mut end = base_end;
        let mut anchored = false;
        for &(lo, hi) in &self.patch_spans {
            if lo >= base_start && (lo < end || (anchored && lo == end)) && hi >= end {
                anchored = true;
                end = hi;
            }
        }
        if end == base_end {
            return base_end;
        }
        let Some(code_limit) = self.code_end(addr) else {
            return base_end;
        };
        let next_frag = self.ranges.range(frag_end..).next().map(|(&start, _)| at(self.base, start).pc);
        let next_export = self
            .exports
            .iter()
            .filter_map(|e| match e.target {
                ExportTarget::Address(s) if s >= base_end => Some(s),
                ExportTarget::Address(_) | ExportTarget::Forwarder(_) => None,
            })
            .min();
        let next_fn = match (next_frag, next_export) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        let limit = next_fn.map_or(code_limit, |next| code_limit.min(next));
        end.min(limit).max(base_end)
    }

    pub fn decode_scoped(&self, root: Address, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        self.decode_tracking(root, address, lifter, self.decoded_code.get())
    }

    fn decode_tracking(&self, root: Address, address: Address, lifter: &dyn Lifter,
        decoded: Option<&Mutex<DecodedCode>>) -> Result<Option<Lifted>, String> {
        let owner = va_to_rva(self.base, VAddr(root.pc)).and_then(|rva| self.function_range(rva)).map(|(_, owner)| owner);
        let rva = va_to_rva(self.base, VAddr(address.pc));
        let range = rva.and_then(|rva| self.function_range(rva));
        match (owner, range) {
            (Some(owner), Some((end, actual))) if owner == actual => {
                let frag_start = rva
                    .and_then(|r| self.ranges.range(..=r).next_back().map(|(&s, _)| s))
                    .unwrap_or(Rva(0));
                let limit = self.patched_limit(frag_start, end, address.pc);
                self.decode(address, Some(limit), lifter)
            }
            (Some(owner), None) if !self.patch_spans.is_empty() => {
                let Some(addr_rva) = rva else { return Ok(None); };
                let Some((&frag_start, &(frag_end, frag_owner))) = self.ranges.range(..=addr_rva).next_back() else {
                    return Ok(None);
                };
                if frag_owner != owner {
                    return Ok(None);
                }
                let limit = self.patched_limit(frag_start, frag_end, at(self.base, frag_start).pc);
                if address.pc < limit {
                    self.decode(address, Some(limit), lifter)
                } else {
                    Ok(None)
                }
            }
            // A leaf not represented in pdata must not swallow a known body.
            (None, None) => {
                let unit = self.decode(address, rva.and_then(|rva| self.ranges.range(rva..).next())
                    .map(|(&start, _)| at(self.base, start).pc), lifter)?;
                if let (Some(decoded), Some(unit), Some(start)) = (decoded, &unit, rva)
                    && unit.len != 0
                {
                    // The decoder consumes bytes from this mapped section, smaller than MAX_IMAGE.
                    decoded.lock().expect("decoded code ranges").insert(start, start + unit.len as u32);
                }
                Ok(unit)
            }
            _ => Ok(None),
        }
    }

    pub fn base(&self) -> u64 { self.base }

    pub fn import_table(&self) -> &[Import] { &self.import_table }

    pub(crate) fn readonly(&self, purpose: ReadonlyPurpose) -> Vec<(u64, &[u8])> {
        if purpose == ReadonlyPurpose::StaticDispatch {
            return self.memory_spans(self.readonly.iter().copied());
        }
        let mut spans = Vec::new();
        for span in self.readonly.iter().copied().filter(|&(start, _)| {
            self.section(start).is_some_and(|section| section.flags & WRITE == 0)
        }) {
            append_without_holes(&mut spans, span, &self.import_slots);
        }
        self.memory_spans(spans.into_iter())
    }

    pub fn executable_bytes(&self) -> impl Iterator<Item = (u64, &[u8])> + '_ {
        self.sections.iter().filter(|section| section.flags & EXECUTE != 0)
            .map(|section| (at(self.base, section.start).pc, section.bytes.as_slice()))
    }

    pub fn initial_data_spans(&self) -> Vec<(u64, &[u8])> {
        self.memory_spans(self.initial_data.iter().copied())
    }

    fn memory_spans(&self, spans: impl Iterator<Item = Span>) -> Vec<(u64, &[u8])> {
        spans.map(|(start, end)| {
            let section = self.section(start).expect("immutable spans lie in a section");
            (at(self.base, start).pc, &section.bytes[(start - section.start) as usize..(end - section.start) as usize])
        }).collect()
    }

    pub fn dispatch_data(&self) -> Vec<(u64, u64)> {
        self.sections.iter().filter(|section| section.rdata).map(|section| {
            (at(self.base, section.start).pc, at(self.base, section.end()).pc)
        }).collect()
    }

    pub fn data_ranges(&self) -> Vec<(u64, u64)> {
        self.sections.iter().filter(|s| s.start != Rva(0) && s.flags & EXECUTE == 0)
            .map(|s| (at(self.base, s.start).pc, at(self.base, s.end()).pc)).collect()
    }

    pub fn initial_data(&self, address: u64) -> Option<&[u8]> {
        let rva = va_to_rva(self.base, VAddr(address))?;
        let s = self.section(rva).filter(|s| s.start != Rva(0) && s.flags & EXECUTE == 0)?;
        let offset = rva - s.start;
        s.bytes.get(offset as usize..s.backed as usize)
    }

    pub(crate) fn image_spans(&self, scope: crate::SpanScope) -> Vec<crate::ImageSpan<'_>> {
        fn section_name(s: &Section) -> &str {
            let len = s.name.iter().position(|&b| b == 0).unwrap_or(s.name.len());
            std::str::from_utf8(&s.name[..len]).ok().filter(|name| {
                !name.is_empty() && name.bytes().all(|b| matches!(b, b' '..=b'~'))
            }).unwrap_or("PE section")
        }
        let mut out = Vec::new();
        match scope {
            crate::SpanScope::ConcreteReadonly => {
                for (start_va, bytes) in self.readonly(ReadonlyPurpose::EvalNumeric) {
                    if bytes.is_empty() { continue; }
                    let Some(rva) = va_to_rva(self.base, VAddr(start_va)) else { continue };
                    let Some(section) = self.section(rva) else { continue };
                    if section.start == Rva(0) || section.bytes.is_empty() { continue; }
                    out.push(crate::ImageSpan {
                        start: start_va,
                        end: start_va + bytes.len() as u64,
                        name: section_name(section),
                        bytes,
                        immutable: true,
                        initial_only: false,
                        executable: section.flags & EXECUTE != 0,
                        excluded_note: (!self.import_slots.is_empty()).then_some("synthetic import slots excluded"),
                    });
                }
            }
            crate::SpanScope::InitialMapped => {
                for section in &self.sections {
                    if section.start == Rva(0) || section.bytes.is_empty() { continue; }
                    let section_end = section.end();
                    let mut spans = Vec::new();
                    append_without_holes(&mut spans, (section.start, section_end), &self.import_slots);
                    let had_hole = spans.len() != 1 || spans[0] != (section.start, section_end);
                    for (lo, hi) in spans {
                        let mut cursor = lo;
                        let start_idx = self.readonly.partition_point(|&(_, r_hi)| r_hi <= lo);
                        let mut emit = |a: Rva, b: Rva, immutable: bool| {
                            if a >= b { return; }
                            let start_va = at(self.base, a).pc;
                            let bytes = &section.bytes[(a - section.start) as usize..(b - section.start) as usize];
                            if bytes.is_empty() { return; }
                            out.push(crate::ImageSpan {
                                start: start_va,
                                end: start_va + bytes.len() as u64,
                                name: section_name(section),
                                bytes,
                                immutable,
                                initial_only: !immutable,
                                executable: section.flags & EXECUTE != 0,
                                excluded_note: had_hole.then_some("synthetic import slots excluded"),
                            });
                        };
                        for &(r_lo, r_hi) in &self.readonly[start_idx..] {
                            if r_lo >= hi { break; }
                            if r_lo > cursor {
                                emit(cursor, r_lo.min(hi), false);
                            }
                            let imm_lo = r_lo.max(cursor);
                            let imm_hi = r_hi.min(hi);
                            emit(imm_lo, imm_hi, true);
                            cursor = imm_hi;
                        }
                        if cursor < hi {
                            emit(cursor, hi, false);
                        }
                    }
                }
            }
        }
        out
    }

    pub(crate) fn file_backed_mappings(&self) -> Vec<crate::ImageMapping> {
        self.sections
            .iter()
            .filter(|s| s.backed > 0)
            .map(|s| crate::ImageMapping {
                guest: at(self.base, s.start),
                file_offset: u64::from(s.offset),
                len: u64::from(s.backed),
            })
            .collect()
    }

    pub(crate) fn structural_region(&self, addr: u64, len: u64) -> Option<&'static str> {
        let Some(end) = addr.checked_add(len) else {
            return Some("address overflow");
        };
        self.structural_spans
            .iter()
            .find(|&&(lo, hi, _)| addr < hi && lo < end)
            .map(|&(_, _, region)| region)
    }

    pub(crate) fn overlaps_synthetic_import(&self, addr: u64, len: u64) -> bool {
        let Ok(len) = usize::try_from(len) else {
            return true;
        };
        self.overlaps_import_slot(addr, len)
    }

    pub(crate) fn clone_with_patches(&self, edits: &[(u64, &[u8])], effective_digest: String) -> Self {
        let mut sections = self.sections.clone();
        let mut raw_spans: Vec<(u64, u64)> = Vec::with_capacity(edits.len());
        for &(addr, bytes) in edits {
            let rva = va_to_rva(self.base, VAddr(addr)).expect("validated PE patch edit RVA");
            let idx = sections.partition_point(|s| s.start <= rva) - 1;
            let section = &mut sections[idx];
            let off = (rva - section.start) as usize;
            section.bytes[off..off + bytes.len()].copy_from_slice(bytes);
            if !bytes.is_empty() {
                raw_spans.push((addr, addr.saturating_add(bytes.len() as u64)));
            }
        }
        // Keep individual sorted edit spans unmerged so an edit ending exactly at a
        // function entry cannot absorb a distinct edit starting inside the function.
        raw_spans.sort_unstable();
        let patch_spans = raw_spans;
        Self {
            digest: effective_digest,
            base: self.base,
            preferred: self.preferred,
            entry: self.entry,
            functions: self.functions.clone(),
            roots: self.roots.clone(),
            imports: self.imports.clone(),
            import_table: self.import_table.clone(),
            import_slots: self.import_slots.clone(),
            import_counts: self.import_counts.clone(),
            exports: self.exports.clone(),
            delay_imports: self.delay_imports,
            sections,
            readonly: self.readonly.clone(),
            initial_data: self.initial_data.clone(),
            ranges: self.ranges.clone(),
            decoded_code: Default::default(),
            relocations: self.relocations,
            table_fixups: self.table_fixups.clone(),
            dir64_rvas: self.dir64_rvas.clone(),
            config_slots: self.config_slots,
            guard_dispatch: self.guard_dispatch,
            structural_spans: self.structural_spans.clone(),
            patch_spans,
        }
    }

    pub fn byte_span(&self, address: u64) -> Option<crate::Span<'_>> {
        let rva = va_to_rva(self.base, VAddr(address))?;
        let s = self.section(rva)?;
        let len = s.name.iter().position(|&b| b == 0).unwrap_or(s.name.len());
        let name = std::str::from_utf8(&s.name[..len]).ok().filter(|name| {
            !name.is_empty() && name.bytes().all(|b| matches!(b, b' '..=b'~'))
        }).unwrap_or("PE section");
        Some(crate::Span {
            name, start: at(self.base, s.start).pc, end: at(self.base, s.end()).pc,
            bytes: &s.bytes[(rva - s.start) as usize..],
        })
    }

    pub fn overlaps_import_slot(&self, address: u64, len: usize) -> bool {
        let Some(end) = address.checked_add(len as u64) else { return true };
        let start = address.saturating_sub(self.base);
        let past = self.import_slots.partition_point(|&(_, hi)| u64::from(hi.0) <= start);
        self.import_slots.get(past).is_some_and(|&(lo, _)| u64::from(lo.0) < end.saturating_sub(self.base))
    }

    pub(crate) fn concrete_prefix(&self, address: u64, len: usize) -> Option<usize> {
        let start = u64::from(va_to_rva(self.base, VAddr(address))?.0);
        let end = start.checked_add(len as u64)?;
        let past = self.import_slots.partition_point(|&(_, hi)| u64::from(hi.0) <= start);
        match self.import_slots.get(past) {
            Some(&(lo, _)) if u64::from(lo.0) <= start => None,
            Some(&(lo, _)) if u64::from(lo.0) < end => Some((u64::from(lo.0) - start) as usize),
            _ => Some(len),
        }
    }

    pub fn immutable_bytes(&self, address: u64, len: usize) -> bool {
        let Some(rva) = va_to_rva(self.base, VAddr(address)) else { return false; };
        let Some(end) = u64::from(rva.0).checked_add(len as u64) else { return false };
        if !self.section(rva).is_some_and(|s| s.flags & WRITE == 0 && end <= u64::from(s.end().0)) { return false; }
        if self.overlaps_import_slot(address, len) { return false; }
        self.readonly.partition_point(|&(start, _)| start <= rva).checked_sub(1)
            .is_some_and(|i| end <= u64::from(self.readonly[i].1.0))
    }

    pub fn writable_ram_region(&self, address: u64) -> Option<&'static str> {
        let rva = va_to_rva(self.base, VAddr(address))?;
        let section = self.section(rva)?;
        (section.start != Rva(0) && section.flags & WRITE != 0 && section.flags & EXECUTE == 0).then_some("writable_section")
    }

    fn immutable_word(&self, rva: Rva) -> Option<u64> {
        let i = self.readonly.partition_point(|&(start, _)| start <= rva).checked_sub(1)?;
        (rva.checked_add(8)? <= self.readonly[i].1).then_some(())?;
        Some(u64_at(self.backed(rva, 8)?, 0))
    }

    fn backed_code(&self, rva: Rva) -> Option<&Section> {
        self.section(rva).filter(|s| s.flags & (EXECUTE | WRITE) == EXECUTE && rva - s.start < s.backed)
    }

    /// Necessary (not sufficient) for a structural table word. In-place
    /// patches cannot add a DIR64 slot or change loader section permissions.
    pub fn has_table_fixups(&self) -> bool {
        !self.table_fixups.is_empty()
    }

    pub fn table_word(&self, pc: u64) -> Option<Address> {
        let rva = va_to_rva(self.base, VAddr(pc))?;
        self.table_fixups.binary_search(&rva).ok()?;
        let target = va_to_rva(self.base, VAddr(self.immutable_word(rva)?))?;
        self.backed_code(target)?;
        Some(at(self.base, target))
    }

    pub fn track_leaf_boundaries(&self) {
        self.decoded_code.get_or_init(Mutex::default);
    }

    pub fn initial_thunk_pair(&self, stub: u64, slot: u64) -> bool {
        va_to_rva(self.base, VAddr(stub)).is_some_and(|rva| self.backed_code(rva).is_some() && self.backed(rva,6).is_some())
            && va_to_rva(self.base, VAddr(slot)).is_some_and(|rva| self.section(rva).is_some_and(|s| s.flags & WRITE == 0)
                && self.backed(rva,8).is_some())
    }

    pub fn eager_binding(&self, slot: u64) -> Option<u64> {
        let index = self.import_table.binary_search_by_key(&slot, |import| import.slot).ok()?;
        Some(self.import_table[index].address)
    }

    pub fn leaf_end(&self, entry: Address) -> Option<u64> {
        self.tracked_leaf_end(entry, self.decoded_code.get()?)
    }

    fn tracked_leaf_end(&self, entry: Address, decoded: &Mutex<DecodedCode>) -> Option<u64> {
        use arch_x86::LeafExit;
        if entry.context != LONG || self.roots.contains(&entry) { return None; }
        let decoded = decoded.lock().expect("decoded code ranges");
        let mut pc = entry.pc;
        let mut entry_end = None;
        // A tail does not make its destination a vtable root. Validate a
        // bounded chain only until an ABI return, an image root or an eager IAT.
        // A receiver-dependent tail is admissible only as the entry's own body.
        for _ in 0..4 {
            let rva = va_to_rva(self.base, VAddr(pc))?;
            let section = self.backed_code(rva)?;
            if self.roots.contains(&at(self.base, rva)) { return entry_end; }
            if self.function_range(rva).is_some() { return None; }
            let boundary = self.ranges.range(..rva).next_back().map_or(section.start, |(_, &(end, _))| end.max(section.start));
            if rva - boundary > 4096 { return None; }
            if decoded.0.range(..=rva).next_back().is_some_and(|(_, &end)| rva < end) { return None; }
            let mut limit = section.start + section.backed;
            if let Some((&start, _)) = self.ranges.range(rva..).next() { limit = limit.min(start); }
            if let Some((&start, _)) = decoded.0.range(rva..).next() { limit = limit.min(start); }
            if let Some(root) = self.roots.range(at(self.base, rva)..).next() {
                limit = limit.min(va_to_rva(self.base, VAddr(root.pc))?);
            }
            // The forward scan establishes the instruction boundary as well
            // as the body. Neither part may consume a loader-patched byte.
            let start = at(self.base, boundary).pc;
            let (end, exit) = arch_x86::win64_leaf(self.backed(boundary, limit - boundary)?, start, pc)?;
            if self.overlaps_import_slot(start, (end - start) as usize) { return None; }
            match exit {
                LeafExit::Return => return entry_end.or(Some(end)),
                LeafExit::Tail(target) => {
                    entry_end.get_or_insert(end);
                    pc = target;
                }
                LeafExit::ImportSlot(slot) => return self.eager_binding(slot).map(|_| entry_end.unwrap_or(end)),
                LeafExit::VirtualTail => return entry_end.is_none().then_some(end),
            }
        }
        None
    }

    /// The loaded image's own addresses: its headers and every section.
    pub fn image(&self) -> (u64, u64) {
        (self.base, at(self.base, self.sections.iter().map(Section::end).max().unwrap_or(Rva(PAGE)).max(Rva(PAGE))).pc)
    }

    pub fn mappings(&self) -> Vec<crate::ImageMapping> {
        self.sections.iter().filter(|s| s.flags & EXECUTE != 0 && s.backed != 0).map(|s| crate::ImageMapping {
            guest: at(self.base, s.start), file_offset: u64::from(s.offset), len: u64::from(s.backed),
        }).collect()
    }

    /// All mapped section virtual intervals `(static_va, len)`, including `.rdata`/`.data`.
    pub fn section_spans(&self) -> Vec<(u64, u64)> {
        self.sections
            .iter()
            .filter(|s| !s.bytes.is_empty())
            .map(|s| (at(self.base, s.start).pc, s.bytes.len() as u64))
            .collect()
    }

    pub fn decode_ranges(&self) -> Vec<ir_analysis::project::CodeRange> {
        self.sections.iter().filter(|section| section.flags & EXECUTE != 0).map(|section| ir_analysis::project::CodeRange {
            context: LONG.0, start: at(self.base, section.start).pc, end: at(self.base, section.end()).pc,
        }).collect()
    }

    pub fn decode_scopes(&self) -> Vec<(ir_analysis::Pc, u64, u64)> {
        self.ranges.iter().map(|(&start, &(end, owner))| {
            (ir_analysis::Pc(LONG.0, at(self.base, owner).pc), at(self.base, start).pc, at(self.base, end).pc)
        }).collect()
    }

    pub const fn profile(&self) -> TargetProfile { TargetProfile::x86_64_pe() }

    /// The analysis mapping before any runtime relocation is known.
    pub fn placement(&self) -> ImagePlacement {
        let spans = self.sections.iter().map(|section|
            ByteSpan::new(RuntimeVa(at(self.base, section.start).pc), section.bytes.len() as u64)
                .expect("validated section extent")).collect();
        ImagePlacement::new(StaticVa(self.base), RuntimeVa(self.base), spans)
    }

    /// Locate the original file byte, excluding zero fill and file alignment padding.
    pub fn file_offset_of(&self, addr: StaticVa) -> Option<FileOffset> {
        let rva = va_to_rva(self.base, VAddr(addr.get()))?;
        self.section(rva)?.geometry.file_offset_of(addr)
    }

    pub fn placement_model(&self) -> crate::Placement {
        crate::Placement::Pe { preferred: self.preferred, load_base: self.base }
    }

    pub fn origin(&self, assume_default_mxcsr: bool) -> String {
        let primary = self.ranges.iter().filter(|&(&start, &(_, owner))| start == owner).count();
        let named = self.exports.iter().filter(|export| export.name.is_some()).count();
        let forwarded = self.exports.iter().filter(|export| matches!(export.target, ExportTarget::Forwarder(_))).count();
        let modules = self.import_counts.iter().map(|(dll, count)| format!("{dll}={count}")).collect::<Vec<_>>().join(", ");
        let guard = self.guard_dispatch.map_or_else(String::new, |slot|
            format!(" CFG dispatch slot {slot:#x} initially jumps through RAX; forwarding assumes loader preservation (corroboration only);"));
        let mxcsr = if assume_default_mxcsr { "; assumes default MXCSR controls at modeled scalar SSE instructions (exceptions masked, DAZ, FTZ and reserved bits clear; MXCSR.RC and sticky flags remain dynamic)" } else { "" };
        format!("Windows x86-64 PE32+ at base {:#x}: read-only headers and non-writable sections immutable after {} DIR64 relocations; \
            {} imports in {} IAT slots ({modules}), bound at load to distinct synthetic addresses and not rebound; calls through immutable RIP-relative IAT jump thunks target those bindings; {} delay-load IAT slots and module handles mutable, \
            {} load-config slots (CFG/XFG and other loader pointer slots, security cookie) and the TLS index mutable;{guard} \
            {} pdata entries, {} chained fragments admitted only in their primary's range set; exports: {named} named, {} ordinal-only, {forwarded} forwarded; \
            roots from pdata primaries, executable exports, entry, unwind handlers and TLS callbacks; assumes 48-bit canonical dynamic data spans and near control targets{mxcsr}",
            self.base, self.relocations, self.imports.len(), self.import_table.len(), self.delay_imports, self.config_slots,
            self.ranges.len(), self.ranges.len() - primary, self.exports.len() - named)
    }
}

/// File-backed metadata read during loading. Its spans cannot be overwritten
/// by an import binding or by a slot whose first value the loader supplies.
struct Metadata<'a> {
    image: &'a Executable,
    spans: Vec<Span>,
    /// Conservative patch-only exclusions kept separate from `spans` so
    /// unpatched base-image IAT/hole validation never changes.
    patch_only_spans: Vec<Span>,
    fixups: &'a BTreeMap<Rva, Rva>,
}

impl<'a> Metadata<'a> {
    fn read(&mut self, rva: Rva, len: u32, name: &str) -> Result<&'a [u8], String> {
        let bytes = self.image.backed(rva, len).ok_or_else(|| format!("{name} at RVA {rva:#x} is not file-backed"))?;
        if self.fixups.range(..rva + len).next_back().is_some_and(|(_, &end)| end > rva) {
            return Err(format!("DIR64 relocation overlaps {name} at RVA {rva:#x}"));
        }
        if len != 0 { self.spans.push((rva, rva + len)); }
        Ok(bytes)
    }

    fn text(&mut self, rva: Rva, limit: Rva, name: &str) -> Result<&'a str, String> {
        let section = self.image.section(rva).ok_or_else(|| format!("unmapped {name} at RVA {rva:#x}"))?;
        let end = limit.min(section.start + section.backed);
        let bytes = end.checked_sub(rva).and_then(|len| self.image.backed(rva, len)).unwrap_or_default();
        let len = bytes.iter().position(|&b| b == 0).filter(|&len| len != 0)
            .ok_or_else(|| format!("empty or unterminated {name} at RVA {rva:#x}"))?;
        let terminated = self.read(rva, len as u32 + 1, name)?;
        // PE symbol and module names are ASCII. Reject control characters so
        // labels and the loader contract remain unambiguous in text reports.
        if !terminated[..len].iter().all(u8::is_ascii_graphic) {
            return Err(format!("non-ASCII or non-printing {name} at RVA {rva:#x}"));
        }
        std::str::from_utf8(&terminated[..len]).map_err(|error| error.to_string())
    }

    fn directory(&mut self, dir: Span, stride: u32, name: &str) -> Result<&'a [u8], String> {
        let len = dir.1 - dir.0;
        if !len.is_multiple_of(stride) { return Err(format!("invalid {name} directory size")); }
        self.read(dir.0, len, name)
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct RuntimeFunction {
    begin: Rva,
    end: Rva,
    unwind: Rva,
}

impl RuntimeFunction {
    fn read(record: &[u8]) -> Self {
        Self { begin: rva_at(record, 0), end: rva_at(record, 4), unwind: rva_at(record, 8) }
    }
}

struct ImportSlot {
    dll: String,
    name: ImportName,
    rva: Rva,
}

/// `slots` includes eager terminators, so no other write can alias them.
#[derive(Default)]
struct Imports {
    slots: BTreeMap<Rva, Rva>,
    eager: Vec<ImportSlot>,
    holes: Vec<Span>,
    delayed: usize,
}

impl Executable {
    /// File offsets, zero-padded original 8-byte LE words, and file-backed byte
    /// lengths (`1..=8`) of validated DIR64 relocation slots overlapping
    /// `[static_va, static_va + len)`, including slots straddling zero-fill.
    pub fn dir64_relocs_in(&self, static_va: u64, len: u64) -> Vec<(u64, u64, u8)> {
        self.dir64_relocs_inner(static_va, len, false)
    }

    /// Like [`Self::dir64_relocs_in`], returning guest virtual addresses `(slot_va, orig_word, backed_avail)`.
    pub fn dir64_va_relocs_in(&self, static_va: u64, len: u64) -> Vec<(u64, u64, u8)> {
        self.dir64_relocs_inner(static_va, len, true)
    }

    fn dir64_relocs_inner(&self, static_va: u64, len: u64, return_va: bool) -> Vec<(u64, u64, u8)> {
        let Some(end_va) = static_va.checked_add(len) else { return Vec::new(); };
        let mut relocs = Vec::new();
        for &rva in &self.dir64_rvas {
            let slot_va = at(self.base, rva).pc;
            let Some(slot_end) = slot_va.checked_add(8) else { continue; };
            if slot_va >= end_va || slot_end <= static_va {
                continue;
            }
            if let Some(sec) = self.section(rva) {
                let delta = rva.0.saturating_sub(sec.start.0);
                if delta < sec.backed {
                    let mut word = [0u8; 8];
                    let backed_avail = (sec.backed - delta).min(8) as usize;
                    let src_start = delta as usize;
                    word[..backed_avail].copy_from_slice(&sec.bytes[src_start..src_start + backed_avail]);
                    let orig_word = u64::from_le_bytes(word);
                    let loc = if return_va { slot_va } else { u64::from(sec.offset) + u64::from(delta) };
                    relocs.push((loc, orig_word, backed_avail as u8));
                } else if return_va {
                    // Zero-fill mapped DIR64 slots have no backed file bytes, yet are still
                    // loader-owned at runtime and must never be overwritten from static bytes.
                    relocs.push((slot_va, 0, 0));
                }
            }
        }
        relocs.sort_unstable();
        relocs.dedup();
        relocs
    }

    fn finish(&mut self, dirs: &[Option<Span>; 16], entry: Rva, fixups: BTreeMap<Rva, Rva>, size: u32, rebased: bool) -> Result<(), String> {
        self.relocations = fixups.len();
        self.dir64_rvas = fixups.keys().copied().collect();
        let mut metadata = Metadata {
            image: self, fixups: &fixups,
            spans: dirs.iter().enumerate().filter(|(i, _)| *i != IAT).filter_map(|(_, &span)| span)
                .chain([(Rva(0), self.sections[0].end())]).collect(),
            patch_only_spans: Vec::new(),
        };
        let mut additional = BTreeSet::new();
        if entry != Rva(0) { additional.insert(entry); }
        let ranges = if let Some(dir) = dirs[EXCEPTION] { metadata.unwind(dir, &mut additional)? } else { BTreeMap::new() };
        let exports = if let Some(dir) = dirs[EXPORT] { metadata.exports(dir)? } else { Vec::new() };
        let Imports { slots, eager, mut holes, delayed } = metadata.imports(dirs)?;
        let (config_slots, guard_dispatch) = if let Some(dir) = dirs[CONFIG] { metadata.config(dir, &mut holes)? } else { (0, None) };
        if let Some(dir) = dirs[TLS] { metadata.tls(dir, &mut additional, &mut holes)?; }
        let patch_only_spans = metadata.patch_only_spans;
        let protected = merge(metadata.spans);
        for (&start, &end) in &slots {
            if touches(&protected, (start, end)) {
                return Err(format!("eager IAT slot at RVA {start:#x} overlaps PE metadata"));
            }
        }
        for &(start, end) in &holes {
            if touches(&protected, (start, end))
                || slots.range(..end).next_back().is_some_and(|(_, &limit)| limit > start)
                || self.code_rva_end(start).is_some() {
                return Err(format!("mutable loader slot at RVA {start:#x} overlaps metadata, eager IAT or executable bytes"));
            }
        }
        let holes = merge(holes);
        self.readonly = self.immutable(&eager, &holes);
        // Eager IAT bindings remain useful to analysis, but a writable section
        // must never become part of the default runtime memory contract.
        let concrete_holes = merge(holes.iter().copied().chain(eager.iter().map(|slot| (slot.rva, slot.rva + 8))).collect());
        for section in self.sections.iter().filter(|s| s.flags & (WRITE | EXECUTE) == WRITE) {
            append_without_holes(&mut self.initial_data, (section.start, section.end()), &concrete_holes);
        }
        self.bind(eager, size)?;
        self.delay_imports = delayed;
        self.config_slots = config_slots;
        // Check the final image: an eager IAT can itself be in executable
        // bytes. The pointer cell is a loader hole, not immutable evidence.
        let iat = |span: Span| dirs[IAT].is_some_and(|dir| overlap(dir,span))
            || slots.range(..span.1).next_back().is_some_and(|(_, &end)| end > span.0);
        self.guard_dispatch = guard_dispatch.filter(|&va| {
            let Some(slot) = va_to_rva(self.base, VAddr(va)) else { return false };
            let Some(pointer) = self.backed(slot,8) else { return false };
            let Some(stub) = va_to_rva(self.base, VAddr(u64_at(pointer,0))) else { return false };
            let cell = (slot,slot+8);
            slot.is_multiple_of(8) && self.section(slot).is_some_and(|s| s.flags & WRITE == 0)
                && !iat(cell) && !touches(&protected,cell)
                && (!rebased || fixups.contains_key(&slot))
                && fixups.range(slot.saturating_sub(7)..cell.1).all(|(&start,&end)| (start,end) == cell)
                && self.backed_code(stub).is_some() && self.backed(stub,2) == Some(&[0xff,0xe0])
                && !iat((stub,stub+2)) && !touches(&holes,(stub,stub+2))
        });
        for (&lo, &hi) in &slots {
            self.structural_spans.push((
                self.base.saturating_add(u64::from(lo.0)),
                self.base.saturating_add(u64::from(hi.0)),
                "PE eager IAT slot/terminator",
            ));
        }
        for &(lo, hi) in &protected {
            self.structural_spans.push((
                self.base.saturating_add(u64::from(lo.0)),
                self.base.saturating_add(u64::from(hi.0)),
                "PE loader metadata",
            ));
        }
        for &(lo, hi) in &patch_only_spans {
            self.structural_spans.push((
                self.base.saturating_add(u64::from(lo.0)),
                self.base.saturating_add(u64::from(hi.0)),
                "PE GuardCF/unwind metadata",
            ));
        }
        for &(lo, hi) in &holes {
            self.structural_spans.push((
                self.base.saturating_add(u64::from(lo.0)),
                self.base.saturating_add(u64::from(hi.0)),
                "PE mutable loader slot",
            ));
        }
        if let Some(va) = self.guard_dispatch {
            self.structural_spans.push((va, va.saturating_add(8), "PE Control Flow Guard dispatch slot"));
            if let Some(slot) = va_to_rva(self.base, VAddr(va))
                && let Some(pointer) = self.backed(slot, 8)
            {
                let stub_va = u64_at(pointer, 0);
                self.structural_spans.push((stub_va, stub_va.saturating_add(2), "PE Control Flow Guard dispatch stub"));
            }
        }
        self.ranges = ranges;
        self.table_fixups = fixups.into_keys().filter(|&rva| {
            rva.is_multiple_of(8) && !touches(&protected, (rva, rva + 8))
                && self.section(rva).is_some_and(|s| s.flags & (EXECUTE | WRITE) == 0)
                && self.immutable_word(rva).is_some()
        }).collect();
        self.roots.extend(self.ranges.iter().filter(|&(&start, &(_, owner))| start == owner).map(|(&start, _)| at(self.base, start)));
        for export in exports.iter().filter(|e| e.name.is_some()).chain(exports.iter().filter(|e| e.name.is_none())) {
            if let ExportTarget::Address(pc) = export.target && self.code_end(pc).is_some() {
                let rva = va_to_rva(self.base, VAddr(pc)).expect("export in executable section");
                additional.insert(rva);
                let length = self.ranges.get(&rva).map_or(0, |&(end, _)| u64::from(end - rva));
                let name = export.name.clone().unwrap_or_else(|| format!("#{}", export.ordinal));
                std::sync::Arc::make_mut(&mut self.functions).entry(at(self.base, rva)).or_insert((name, length));
            }
        }
        for rva in additional {
            if self.code_rva_end(rva).is_none() {
                return Err(format!("PE function root at RVA {rva:#x} is not executable"));
            }
            if self.function_range(rva).is_some_and(|(_, owner)| {
                self.ranges.range(..=rva).next_back().is_some_and(|(&start, _)| start != owner)
            }) {
                return Err(format!("PE root at RVA {rva:#x} lands in a chained fragment"));
            }
            self.roots.insert(at(self.base, rva));
        }
        self.entry = (entry != Rva(0)).then(|| at(self.base, entry));
        self.exports = exports;
        Ok(())
    }

    fn dir64_fixups(&self, dirs: &[Option<Span>; 16], stripped: bool) -> Result<BTreeMap<Rva, Rva>, String> {
        let mut targets = BTreeMap::new();
        let Some((start, end)) = dirs[RELOC] else {
            return Ok(targets);
        };
        if stripped { return Err("PE base relocation directory contradicts RELOCS_STRIPPED".into()); }
        let mut table = self.backed(start, end - start).expect("validated relocation directory");
        let forbidden = dirs.iter().enumerate().filter(|(i, _)| !matches!(*i, TLS | CONFIG))
            .filter_map(|(_, &dir)| dir).chain([(Rva(0), self.sections[0].end())]).collect::<Vec<_>>();
        let mut previous_page = None;
        while !table.is_empty() {
            if table.len() < 8 { return Err("truncated PE base relocation block".into()); }
            let page = rva_at(table, 0);
            let size = u32_at(table, 4) as usize;
            if !page.is_multiple_of(PAGE) || previous_page.is_some_and(|last| page <= last)
                || size < 8 || !size.is_multiple_of(4) || size > table.len() {
                return Err("malformed or unsorted PE base relocation block".into());
            }
            previous_page = Some(page);
            for entry in table[8..size].as_chunks::<2>().0 {
                let value = u16_at(entry, 0);
                match value >> 12 {
                    0 => continue,
                    10 => {}
                    kind => return Err(format!("unsupported PE base relocation type {kind}")),
                }
                let rva = page + u32::from(value & 0x0fff);
                if !self.mapped(rva, 8) || forbidden.iter().any(|&span| overlap(span, (rva, rva + 8))) {
                    return Err(format!("PE DIR64 relocation at RVA {rva:#x} is unmapped or overlaps a protected data directory (including IAT)"));
                }
                insert_slot(&mut targets, rva, rva + 8, "PE DIR64 relocations")?;
            }
            table = &table[size..];
        }
        Ok(targets)
    }

    fn apply_fixups(&mut self, preferred: u64, targets: &BTreeMap<Rva, Rva>) {
        if self.base != preferred {
            let delta = self.base.wrapping_sub(preferred);
            for &rva in targets.keys() {
                let section = self.section(rva).expect("validated DIR64 target");
                self.write_word(rva, u64_at(&section.bytes, (rva - section.start) as usize).wrapping_add(delta));
            }
        }
    }

    fn bind(&mut self, eager: Vec<ImportSlot>, size: u32) -> Result<(), String> {
        let mut symbols = BTreeMap::new();
        let mut next = at(self.base, Rva(size)).pc;
        self.import_slots.reserve(eager.len());
        for ImportSlot { dll, name, rva } in eager {
            let address = match symbols.entry((dll.clone(), name.clone())) {
                std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    if !canonical_span(next, IMPORT_STRIDE) {
                        return Err("PE synthetic imports exceed the canonical address space".into());
                    }
                    let label = match &name {
                        ImportName::Name(name) => format!("{dll}!{name}"),
                        ImportName::Ordinal(ordinal) => format!("{dll}!#{ordinal}"),
                    };
                    self.imports.insert(next, label);
                    let value = *entry.insert(next);
                    next += IMPORT_STRIDE;
                    value
                }
            };
            *self.import_counts.entry(dll.clone()).or_default() += 1;
            self.write_word(rva, address);
            self.import_slots.push((rva, rva + 8));
            self.import_table.push(Import { dll, name, slot: at(self.base, rva).pc, address });
        }
        self.import_slots.sort_unstable();
        self.import_table.sort_unstable_by_key(|import| import.slot);
        Ok(())
    }

    fn immutable(&self, eager: &[ImportSlot], holes: &[Span]) -> Vec<Span> {
        let mut spans = Vec::new();
        for section in self.sections.iter().filter(|s| s.flags & WRITE == 0) {
            append_without_holes(&mut spans, (section.start, section.end()), holes);
        }
        spans.extend(eager.iter().filter(|slot| self.section(slot.rva).expect("validated IAT slot").flags & WRITE != 0)
            .map(|slot| (slot.rva, slot.rva + 8)));
        spans.sort_unstable();
        spans
    }
}

fn append_without_holes(spans: &mut Vec<Span>, (mut start, end): Span, holes: &[Span]) {
    let first = holes.partition_point(|&(_, hi)| hi <= start);
    for &(lo, hi) in &holes[first..] {
        if lo >= end { break; }
        if lo > start { spans.push((start, lo)); }
        start = start.max(hi);
    }
    if start < end { spans.push((start, end)); }
}

fn merge(mut spans: Vec<Span>) -> Vec<Span> {
    spans.sort_unstable();
    let mut merged: Vec<Span> = Vec::new();
    for (start, end) in spans {
        match merged.last_mut() {
            Some(last) if start <= last.1 => last.1 = last.1.max(end),
            _ => merged.push((start, end)),
        }
    }
    merged
}

fn touches(spans: &[Span], span: Span) -> bool {
    spans.get(spans.partition_point(|&(_, end)| end <= span.0)).is_some_and(|&other| overlap(span, other))
}

impl Metadata<'_> {
    fn unwind(&mut self, dir: Span, roots: &mut BTreeSet<Rva>) -> Result<BTreeMap<Rva, Span>, String> {
        let data = self.directory(dir, 12, "PE exception")?;
        if !dir.0.is_multiple_of(4) { return Err("unaligned PE exception directory".into()); }
        let records: Vec<_> = data.as_chunks::<12>().0.iter().map(|record| RuntimeFunction::read(record)).collect();
        let mut last_end = Rva(0);
        let mut chain = Vec::with_capacity(records.len());
        let mut unwind_starts = Vec::with_capacity(records.len());
        let mut handler_data_starts = Vec::new();
        for record in &records {
            let RuntimeFunction { begin, end, unwind } = *record;
            if begin < last_end || begin >= end || self.image.code_rva_end(begin).is_none_or(|limit| end > limit) {
                return Err(format!("invalid, unsorted or overlapping PE RUNTIME_FUNCTION at RVA {begin:#x}"));
            }
            last_end = end;
            if unwind == Rva(0) || !unwind.is_multiple_of(4) {
                return Err(format!("invalid PE UNWIND_INFO RVA {unwind:#x}"));
            }
            unwind_starts.push(unwind);
            let header = self.read(unwind, 4, "PE UNWIND_INFO")?;
            let version = header[0] & 7;
            let flags = header[0] >> 3;
            if !matches!(version, 1 | 2) || flags & !7 != 0 || (flags & 4 != 0 && flags & 3 != 0) {
                return Err(format!("unsupported PE UNWIND_INFO version or flags at RVA {unwind:#x}"));
            }
            let trailer = 4 + 2 * u32::from(header[2]).next_multiple_of(2);
            let extra = if flags & 4 != 0 { 12 } else if flags & 3 != 0 { 4 } else { 0 };
            let info = self.read(unwind, trailer + extra, "PE UNWIND_INFO")?;
            let offset = trailer as usize;
            if flags & 4 != 0 {
                let parent = RuntimeFunction::read(&info[offset..]);
                let index = records.binary_search_by_key(&parent.begin, |record| record.begin).ok()
                    .filter(|&i| records[i] == parent)
                    .ok_or_else(|| format!("PE unwind chain at RVA {unwind:#x} does not name a pdata entry"))?;
                chain.push(Some(index));
            } else {
                chain.push(None);
                if flags & 3 != 0 {
                    let handler = rva_at(info, offset);
                    if self.image.code_rva_end(handler).is_some() { roots.insert(handler); }
                    else if handler == Rva(0) || !self.image.mapped(handler, 1) {
                        return Err(format!("unmapped PE unwind handler at RVA {handler:#x}"));
                    }
                    handler_data_starts.push(unwind + trailer + 4);
                }
            }
        }
        unwind_starts.sort_unstable();
        unwind_starts.dedup();
        for hd_start in handler_data_starts {
            if let Some(sec) = self.image.section(hd_start) {
                let next_idx = unwind_starts.partition_point(|&u| u <= hd_start);
                let next_unwind = unwind_starts
                    .get(next_idx)
                    .copied()
                    .filter(|&u| u <= sec.end());
                let hd_end = next_unwind.unwrap_or_else(|| sec.end());
                if hd_start < hd_end {
                    self.patch_only_spans.push((hd_start, hd_end));
                }
            }
        }
        let mut owners = vec![None; records.len()];
        let mut ranges = BTreeMap::new();
        for (i, record) in records.iter().enumerate() {
            let mut cursor = i;
            let mut path = Vec::new();
            let owner = loop {
                if let Some(owner) = owners[cursor] { break owner; }
                let Some(next) = chain[cursor] else { break records[cursor].begin };
                if path.len() == 32 || path.contains(&cursor) {
                    return Err(format!("cyclic or excessive PE unwind chain at RVA {:#x}", record.begin));
                }
                path.push(cursor);
                cursor = next;
            };
            owners[cursor] = Some(owner);
            for index in path { owners[index] = Some(owner); }
            ranges.insert(record.begin, (record.end, owner));
        }
        Ok(ranges)
    }

    fn exports(&mut self, dir: Span) -> Result<Vec<Export>, String> {
        if dir.1 - dir.0 < 40 { return Err("truncated PE export directory".into()); }
        let header = self.read(dir.0, 40, "PE export header")?;
        self.text(rva_at(header, 12), dir.1, "PE export DLL name")?;
        let base = u32_at(header, 16);
        let functions = u32_at(header, 20);
        let names = u32_at(header, 24);
        let read_table = |metadata: &mut Self, field, count: u32, width, what| {
            if count == 0 { return Ok(&[][..]); }
            let rva = rva_at(header, field);
            let size = count.checked_mul(width).ok_or("PE export table size overflow")?;
            if rva < dir.0 || dir.1.checked_sub(rva).is_none_or(|remaining| size > remaining) {
                return Err(format!("{what} extends outside the PE export directory"));
            }
            metadata.read(rva, size, what)
        };
        let addresses = read_table(self, 28, functions, 4, "PE export address table")?;
        let pointers = read_table(self, 32, names, 4, "PE export name pointers")?;
        let ordinals = read_table(self, 36, names, 2, "PE export ordinals")?;
        let mut by_index = BTreeMap::<u32, Vec<String>>::new();
        let mut previous = None;
        for (ptr, ordinal) in pointers.as_chunks::<4>().0.iter().zip(ordinals.as_chunks::<2>().0) {
            let i = u32::from(u16_at(ordinal, 0));
            if i >= functions || u32_at(addresses, i as usize * 4) == 0 {
                return Err("PE export name refers to a missing ordinal".into());
            }
            let rva = rva_at(ptr, 0);
            if rva < dir.0 { return Err("PE export name lies outside the export directory".into()); }
            let name = self.text(rva, dir.1, "PE export name")?;
            if previous.is_some_and(|last| last >= name) { return Err("unsorted or duplicate PE export names".into()); }
            previous = Some(name);
            by_index.entry(i).or_default().push(name.to_owned());
        }
        let mut exports = Vec::new();
        for (i, row) in addresses.as_chunks::<4>().0.iter().enumerate() {
            let rva = rva_at(row, 0);
            if rva == Rva(0) { continue; }
            let ordinal = base.checked_add(i as u32).ok_or("PE export ordinal overflow")?;
            let target = if (dir.0..dir.1).contains(&rva) {
                let forwarder = self.text(rva, dir.1, "PE forwarded export")?;
                let Some((module, symbol)) = forwarder.rsplit_once('.') else { return Err("invalid PE export forwarder".into()); };
                if module.is_empty() || symbol.is_empty()
                    || symbol.strip_prefix('#').is_some_and(|ordinal| ordinal.parse::<u16>().is_err()) {
                    return Err("invalid PE export forwarder".into());
                }
                ExportTarget::Forwarder(forwarder.to_owned())
            } else if self.image.mapped(rva, 1) {
                ExportTarget::Address(at(self.image.base, rva).pc)
            } else {
                return Err(format!("PE export ordinal {ordinal} is unmapped at RVA {rva:#x}"));
            };
            if let Some(names) = by_index.remove(&(i as u32)) {
                for name in names {
                    let target = match &target {
                        ExportTarget::Address(address) => ExportTarget::Address(*address),
                        ExportTarget::Forwarder(name) => ExportTarget::Forwarder(name.clone()),
                    };
                    exports.push(Export { name: Some(name), ordinal, target });
                }
            } else {
                exports.push(Export { name: None, ordinal, target });
            }
        }
        Ok(exports)
    }

    fn imports(&mut self, dirs: &[Option<Span>; 16]) -> Result<Imports, String> {
        let mut imports = Imports::default();
        for (is_delay, dir, stride, what) in [
            (false, dirs[IMPORT], 20, "PE import"),
            (true, dirs[DELAY], 32, "PE delay-import"),
        ] {
            let Some(dir) = dir else { continue };
            let data = self.directory(dir, stride, what)?;
            let mut terminated = false;
            for record in data.chunks_exact(stride as usize) {
                if record.iter().all(|&b| b == 0) {
                    terminated = true;
                    continue;
                }
                if terminated { return Err(format!("nonzero descriptor after {what} terminator")); }
                let (name, lookup, iat) = if is_delay {
                    if u32_at(record, 0) != 1 { return Err("unsupported PE delay-import descriptor attributes (expected RVAs)".into()); }
                    let handle = rva_at(record, 8);
                    self.hole(handle, 8, "PE delay-import module handle", &mut imports.holes)?;
                    (rva_at(record, 4), rva_at(record, 16), rva_at(record, 12))
                } else {
                    (rva_at(record, 12), rva_at(record, 0), rva_at(record, 16))
                };
                if name == Rva(0) || iat == Rva(0) || !iat.is_multiple_of(8) || is_delay && (lookup == Rva(0) || lookup == iat) {
                    return Err(format!("invalid {what} descriptor"));
                }
                let dll = self.text(name, Rva(u32::MAX), "PE import DLL name")?.to_ascii_lowercase();
                let lookup = if lookup == Rva(0) { iat } else { lookup };
                if !lookup.is_multiple_of(8) { return Err(format!("unaligned {what} lookup table")); }
                let mut offset = 0;
                loop {
                    let slot = iat.checked_add(offset).ok_or("PE IAT overflow")?;
                    let source = lookup.checked_add(offset).ok_or("PE ILT overflow")?;
                    let slot_bytes = self.image.backed(slot, 8).ok_or_else(|| format!("{what} IAT slot at RVA {slot:#x} is not file-backed"))?;
                    if !is_delay {
                        if let Some((begin, end)) = dirs[IAT] && (slot < begin || slot + 8 > end) {
                            return Err(format!("PE import IAT slot at RVA {slot:#x} lies outside the IAT directory"));
                        }
                        if self.fixups.range(..slot + 8).next_back().is_some_and(|(_, &end)| end > slot) {
                            return Err(format!("PE DIR64 relocation overlaps IAT slot at RVA {slot:#x}"));
                        }
                        insert_slot(&mut imports.slots, slot, slot + 8, "PE IAT slots")?;
                    }
                    let lookup_bytes = if slot == source { slot_bytes } else { self.read(source, 8, "PE import lookup entry")? };
                    let entry = u64_at(lookup_bytes, 0);
                    if entry == 0 {
                        if u64_at(slot_bytes, 0) != 0 { return Err(format!("nonzero {what} IAT terminator")); }
                        if is_delay {
                            imports.holes.push((iat, slot + 8));
                            for field in [20, 24] {
                                let rva = rva_at(record, field);
                                if rva != Rva(0) { self.read(rva, offset + 8, "PE delay bound/unload IAT")?; }
                            }
                        }
                        break;
                    }
                    let name = if entry & ORDINAL != 0 {
                        if entry & !(ORDINAL | 0xffff) != 0 { return Err("reserved bits set in PE ordinal import".into()); }
                        ImportName::Ordinal(entry as u16)
                    } else {
                        let rva = Rva(u32::try_from(entry).map_err(|_| "invalid PE hint/name RVA")?);
                        self.read(rva, 2, "PE import hint")?;
                        ImportName::Name(self.text(rva + 2, Rva(u32::MAX), "PE import symbol")?.to_owned())
                    };
                    if is_delay { imports.delayed += 1; }
                    else { imports.eager.push(ImportSlot { dll: dll.clone(), name, rva: slot }); }
                    offset += 8;
                }
            }
            if !terminated { return Err(format!("unterminated {what} descriptors")); }
        }
        Ok(imports)
    }

    fn hole(&self, rva: Rva, width: u32, what: &str, holes: &mut Vec<Span>) -> Result<(), String> {
        if rva == Rva(0) || !self.image.mapped(rva, width) {
            return Err(format!("{what} slot at RVA {rva:#x} is not mapped"));
        }
        holes.push((rva, rva + width));
        Ok(())
    }

    fn va(&self, pointer: VAddr, what: &str) -> Result<Rva, String> {
        va_to_rva(self.image.base, pointer).ok_or_else(|| format!("{what} VA {:#x} lies outside the PE image", pointer.0))
    }

    /// VA-bearing metadata may contain DIR64 entries, but the loader must
    /// not reinterpret sizes, RVA fields or flags modified by a fixup.
    fn va_fixups(&self, span: Span, fields: &[u32], what: &str) -> Result<(), String> {
        for (&start, &end) in self.fixups.range(span.0.saturating_sub(7)..span.1) {
            if end > span.0 && (start < span.0 || end > span.1 || !fields.contains(&(start - span.0))) {
                return Err(format!("DIR64 relocation at RVA {start:#x} overlaps a non-VA field of {what}"));
            }
        }
        Ok(())
    }

    fn config(&mut self, dir: Span, holes: &mut Vec<Span>) -> Result<(usize, Option<u64>), String> {
        self.va_fixups(dir, &[40, 80, 88, 96, 112, 120, 128, 160, 176, 192, 200, 208, 216, 232,
            248, 256, 264, 280, 288, 296, 304, 312], "PE load-config")?;
        let all = self.image.backed(dir.0, dir.1 - dir.0).expect("validated load-config directory");
        if all.len() < 4 { return Err("truncated PE load-config directory".into()); }
        let size = u32_at(all, 0) as usize;
        let data = all.get(..size).filter(|data| (4..=320).contains(&data.len()))
            .ok_or("invalid or unsupported PE load-config declared size")?;
        let unsupported = [(192, 8), (200, 8), (224, 6), (240, 4), (248, 8)];
        for (offset, width) in unsupported {
            if data.get(offset..offset + width).is_some_and(|bytes| bytes.iter().any(|&b| b != 0)) {
                return Err("unsupported PE dynamic relocations, hybrid image, hot patch or enclave load-config".into());
            }
        }
        let guard_flags = data.get(144..148).map_or(0, |b| u32_at(b, 0));
        let stride = 4u64.saturating_add(u64::from((guard_flags >> 28) & 0x0f));
        for (tbl_off, cnt_off) in [(128, 136), (160, 168), (176, 184), (264, 272)] {
            if let (Some(tbl_b), Some(cnt_b)) = (data.get(tbl_off..tbl_off + 8), data.get(cnt_off..cnt_off + 8)) {
                let tbl_va = u64_at(tbl_b, 0);
                let count = u64_at(cnt_b, 0);
                if tbl_va != 0 && count != 0
                    && let Ok(tbl_rva) = self.va(VAddr(tbl_va), "PE GuardCF table")
                {
                    let len = count.checked_mul(stride).and_then(|v| u32::try_from(v).ok());
                    if let Some(len) = len && self.image.mapped(tbl_rva, len) {
                        self.patch_only_spans.push((tbl_rva, tbl_rva + len));
                    } else if let Some(sec) = self.image.section(tbl_rva) {
                        self.patch_only_spans.push((tbl_rva, sec.end()));
                    }
                }
            }
        }
        let mut count = 0;
        // SecurityCookie, CF check/dispatch, RF failure/stack check,
        // XFG check/dispatch/table dispatch, CastGuard, GuardMemcpy.
        for offset in [88, 112, 120, 216, 232, 280, 288, 296, 304, 312] {
            if let Some(bytes) = data.get(offset..offset + 8) {
                let pointer = u64_at(bytes, 0);
                if pointer != 0 {
                    self.hole(self.va(VAddr(pointer), "PE load-config slot")?, 8, "PE load-config", holes)?;
                    count += 1;
                }
            }
        }
        // Both pointer words are VAs in the relocated image. Neither the
        // initial stub nor the instrumentation flag makes the slot immutable.
        let dispatch = (data.len() >= 148 && guard_flags & 0x100 != 0).then(|| u64_at(data, 120))
            .filter(|&slot| slot != 0);
        Ok((count, dispatch))
    }

    fn tls(&mut self, dir: Span, roots: &mut BTreeSet<Rva>, holes: &mut Vec<Span>) -> Result<(), String> {
        if dir.1 - dir.0 != 40 { return Err("invalid PE TLS directory size".into()); }
        self.va_fixups(dir, &[0, 8, 16, 24], "PE TLS directory")?;
        let data = self.image.backed(dir.0, 40).expect("validated TLS directory");
        let start = u64_at(data, 0);
        let end = u64_at(data, 8);
        if start != 0 || end != 0 {
            let rva = self.va(VAddr(start), "PE TLS template")?;
            let len = self.va(VAddr(end), "PE TLS template end")?.checked_sub(rva).ok_or("invalid PE TLS template range")?;
            if !self.image.mapped(rva, len) { return Err("unmapped PE TLS template".into()); }
        }
        self.hole(self.va(VAddr(u64_at(data, 16)), "PE TLS index")?, 4, "PE TLS index", holes)?;
        let callbacks = u64_at(data, 24);
        if callbacks == 0 { return Ok(()); }
        let mut rva = self.va(VAddr(callbacks), "PE TLS callbacks")?;
        if !rva.is_multiple_of(8) { return Err("unaligned PE TLS callback array".into()); }
        loop {
            let bytes = self.image.backed(rva, 8).ok_or("unterminated PE TLS callback array")?;
            self.va_fixups((rva, rva + 8), &[0], "PE TLS callback array")?;
            self.spans.push((rva, rva + 8));
            let callback = u64_at(bytes, 0);
            if callback == 0 { return Ok(()); }
            roots.insert(self.va(VAddr(callback), "PE TLS callback")?);
            rva = rva + 8;
        }
    }
}

#[cfg(test)]
#[path = "../tests/support/pe_fixture.rs"]
mod pe_fixture;

#[cfg(test)]
mod tests {
    use super::*;
    use pe_fixture::{CFG_SLOT_RVA, DELAY_IAT_RVA, ENTRY_END_RVA, ENTRY_RVA, FRAGMENT_RVA, IMAGE_BASE, NAMED_IAT_RVA,
        ORDINAL_IAT_RVA, PDATA_RVA, PRIMARY_RVA, RELOC_RVA, RELOCATED_POINTER_RVA, THUNK_RVA, file_offset, fixture};

    #[test]
    fn rva_conversions_refuse_wraparound_and_truncation() {
        let base = 1 << 33;
        let last = VAddr(base + u64::from(u32::MAX));
        assert_eq!(rva_to_va(base, Rva(u32::MAX)), Some(last));
        assert_eq!(va_to_rva(base, last), Some(Rva(u32::MAX)));
        assert_eq!(va_to_rva(base, VAddr(last.0 + 1)), None);
        assert_eq!(va_to_rva(base, VAddr(base - 1)), None);
        assert_eq!(rva_to_va(u64::MAX, Rva(1)), None);
    }

    #[test]
    fn target_coordinates_exclude_pe_zero_fill_gaps_and_rva_overflow() -> Result<(), String> {
        let mut pe = pe_fixture::PeBuilder::new(false);
        pe.entry = ENTRY_RVA;
        pe.section(".text", ENTRY_RVA, 0x300, pe_fixture::CODE, vec![0xc3]);
        let raw = pe.build();
        let loaded = Executable::load(&raw, None)?;
        let base = loaded.base;
        let entry = base + u64::from(ENTRY_RVA);
        assert_eq!(loaded.placement().static_to_rva(StaticVa(entry)), Some(arch_common::Rva(ENTRY_RVA)));
        assert_eq!(loaded.file_offset_of(StaticVa(base)), Some(FileOffset(0)));
        assert_eq!(loaded.file_offset_of(StaticVa(entry)), Some(FileOffset(file_offset(&raw, ENTRY_RVA) as u64)));
        assert_eq!(loaded.file_offset_of(StaticVa(entry - 1)), None);
        assert_eq!(loaded.file_offset_of(StaticVa(entry + 0x200)), None);
        assert_eq!(loaded.placement().classify(RuntimeVa(entry + 0x300)), arch_common::MappedAddress::External(RuntimeVa(entry + 0x300)));
        assert_eq!(loaded.file_offset_of(StaticVa(base - 1)), None);
        assert_eq!(loaded.file_offset_of(StaticVa(base + (1 << 32))), None);
        Ok(())
    }

    fn error(bytes: &[u8], base: Option<u64>) -> String {
        Executable::load(bytes, base).err().expect("malformed image must be refused")
    }

    #[test]
    fn entry_outside_high_image_is_rejected_before_va_conversion() {
        let mut pe = pe_fixture::PeBuilder::new(false);
        pe.base = u64::MAX - 0xffff;
        pe.entry = 0x1_0000;
        pe.section(".text", ENTRY_RVA, 0x200, pe_fixture::CODE, vec![0xc3]);
        let diagnostic = error(&pe.build(), None);
        assert!(diagnostic.contains("function root at RVA 0x10000 is not executable"), "{diagnostic}");
    }

    #[test]
    fn refuses_wrong_machine_magic_and_base() {
        let mut bytes = fixture(false);
        assert!(error(&bytes, Some(IMAGE_BASE + 1)).contains("unaligned"));
        assert!(error(&bytes, Some(0x0000_8000_0000_0000)).contains("canonical"));
        bytes[0x98..0x9a].copy_from_slice(&0x10bu16.to_le_bytes());
        assert!(error(&bytes, None).contains("magic"));
        bytes[0x84..0x86].copy_from_slice(&0x14cu16.to_le_bytes());
        assert!(error(&bytes, None).contains("Machine"));
    }

    #[test]
    fn auto_base_rejects_relocation_padding_without_dir64_fixups() -> Result<(), String> {
        let mut pe = pe_fixture::PeBuilder::new(false);
        pe.entry = ENTRY_RVA;
        pe.section(".text", ENTRY_RVA, 0x200, pe_fixture::CODE, vec![0xc3]);
        pe.section(".data", RELOCATED_POINTER_RVA, 0x200, pe_fixture::READ_WRITE, IMAGE_BASE.to_le_bytes().to_vec());
        pe.dir64.push(RELOCATED_POINTER_RVA);
        let mut bytes = pe.build();
        let mut binding = |_: &str| Ok(IMAGE_BASE);
        assert_eq!(Executable::load_bound(&bytes, None, true, Some(&mut binding))?.relocations, 1);
        let entry = file_offset(&bytes, RELOC_RVA + 8);
        bytes[entry..entry + 2].fill(0);
        assert_eq!(Executable::load(&bytes, None)?.relocations, 0);
        let mut must_not_bind = |_: &str| panic!("snapshot binding ran before DIR64 validation");
        let error = Executable::load_bound(&bytes, Some(IMAGE_BASE + 0x10000), false, Some(&mut must_not_bind))
            .err().expect("padding-only image cannot be rebased");
        assert!(error.contains("cannot rebase PE image without DIR64 relocations"), "{error}");
        let error = Executable::load_bound(&bytes, None, true, Some(&mut must_not_bind)).err().expect("padding-only image");
        assert!(error.contains("--base auto requires a relocatable image with DIR64 relocations"), "{error}");
        Ok(())
    }

    #[test]
    fn snapshot_binding_does_not_run_on_invalid_pe_headers() {
        let mut bytes = fixture(false);
        bytes[0x84..0x86].copy_from_slice(&0x14cu16.to_le_bytes());
        let error = Executable::load_bound(&bytes, None, false, Some(&mut |_| panic!("binding before header validation")))
            .err().expect("unsupported machine");
        assert!(error.contains("Machine"), "{error}");
    }

    #[test]
    fn snapshot_rebase_updates_geometry_file_offsets_and_backing() -> Result<(), String> {
        let bytes = fixture(false);
        let rebased = IMAGE_BASE + 0x20000;
        let expected_digest = crate::hex_digest(image_sha1(&bytes));
        let mut bind = |actual: &str| {
            assert_eq!(actual, expected_digest);
            Ok(rebased)
        };
        let image = Executable::load_bound(&bytes, None, false, Some(&mut bind))?;
        assert_eq!(image.base(), rebased);
        let text_va = rebased + u64::from(ENTRY_RVA);
        let text_off = file_offset(&bytes, ENTRY_RVA) as u64;
        assert_eq!(image.file_offset_of(StaticVa(text_va)), Some(FileOffset(text_off)));
        let (slice_va, slice) = image
            .executable_backing_slice(Address { context: LONG, pc: text_va })
            .expect("backed executable section after snapshot rebase");
        assert_eq!(slice_va, text_va);
        let backed = slice.len() as u64;
        assert_eq!(image.file_offset_of(StaticVa(text_va + backed - 1)), Some(FileOffset(text_off + backed - 1)));
        assert_eq!(image.file_offset_of(StaticVa(text_va + backed)), None);
        assert_eq!(image.file_offset_of(StaticVa(text_va - 1)), None);
        assert_eq!(image.file_offset_of(StaticVa(IMAGE_BASE + u64::from(ENTRY_RVA))), None);
        Ok(())
    }

    #[test]
    fn guard_dispatch_needs_complete_config_and_executable_forwarder() -> Result<(),String> {
        let mut bytes = fixture(false);
        let config = file_offset(&bytes,0x2200);
        let cell = file_offset(&bytes,CFG_SLOT_RVA);
        bytes[config+144..config+148].copy_from_slice(&0x100u32.to_le_bytes());
        for (size,target,expected) in [(144u32,THUNK_RVA,None),(148,0x2080,None),
            (148,THUNK_RVA,Some(IMAGE_BASE+u64::from(CFG_SLOT_RVA)))] {
            let at = file_offset(&bytes,target);
            bytes[at..at+2].copy_from_slice(&[0xff,0xe0]);
            bytes[config..config+4].copy_from_slice(&size.to_le_bytes());
            bytes[cell..cell+8].copy_from_slice(&(IMAGE_BASE+u64::from(target)).to_le_bytes());
            let image = Executable::load(&bytes,None)?;
            assert_eq!(image.guard_dispatch,expected);
            assert!(!image.immutable_bytes(IMAGE_BASE+u64::from(CFG_SLOT_RVA),8));
        }
        Ok(())
    }

    #[test]
    fn guard_dispatch_rejects_writable_slots_and_rebound_stub_bytes() -> Result<(),String> {
        let mut bytes = fixture(false);
        let config = file_offset(&bytes,0x2200);
        let stub = file_offset(&bytes,THUNK_RVA);
        bytes[config+144..config+148].copy_from_slice(&0x100u32.to_le_bytes());
        bytes[stub..stub+2].copy_from_slice(&[0xff,0xe0]);
        for slot in [RELOCATED_POINTER_RVA, CFG_SLOT_RVA] {
            let cell = file_offset(&bytes,slot);
            bytes[config+120..config+128].copy_from_slice(&(IMAGE_BASE+u64::from(slot)).to_le_bytes());
            bytes[cell..cell+8].copy_from_slice(&(IMAGE_BASE+u64::from(THUNK_RVA)).to_le_bytes());
            assert_eq!(Executable::load(&bytes,None)?.guard_dispatch.is_some(),slot == CFG_SLOT_RVA);
        }
        // Move the first IAT onto the apparently valid forwarding bytes.
        // Leave the lookup table independent so binding overwrites the stub.
        let dirs = 0x98+112;
        let descriptors = file_offset(&bytes,u32_at(&bytes,dirs+IMPORT*8));
        bytes[descriptors+16..descriptors+20].copy_from_slice(&THUNK_RVA.to_le_bytes());
        bytes[dirs+IAT*8..dirs+IAT*8+8].fill(0);
        bytes[stub+8..stub+16].fill(0);
        let image = Executable::load(&bytes,None)?;
        assert_ne!(image.backed(Rva(THUNK_RVA),2),Some([0xff,0xe0].as_slice()));
        assert_eq!(image.guard_dispatch,None);
        Ok(())
    }

    #[test]
    fn initializer_thunk_requires_nonwritable_code_and_iat() -> Result<(),String> {
        let mut image = Executable::load(&fixture(false),None)?;
        let (stub,slot) = (IMAGE_BASE+u64::from(THUNK_RVA),IMAGE_BASE+u64::from(ORDINAL_IAT_RVA));
        assert!(image.initial_thunk_pair(stub,slot));
        for rva in [Rva(THUNK_RVA), Rva(ORDINAL_IAT_RVA)] {
            let i = image.sections.partition_point(|s| s.start <= rva)-1;
            image.sections[i].flags |= WRITE;
            assert!(!image.initial_thunk_pair(stub,slot));
            image.sections[i].flags &= !WRITE;
        }
        Ok(())
    }

    #[test]
    fn sections_and_loader_mutability() -> Result<(), String> {
        let image = Executable::load(&fixture(true), None)?;
        let readonly = image.readonly(ReadonlyPurpose::StaticDispatch);
        let immutable = |rva: u32| {
            let pc = IMAGE_BASE + u64::from(rva);
            readonly.iter().any(|&(start, bytes)| (start..start + bytes.len() as u64).contains(&pc))
        };
        assert!(immutable(0));
        assert!(immutable(ENTRY_RVA));
        assert!(immutable(NAMED_IAT_RVA));
        assert!(immutable(ORDINAL_IAT_RVA));
        assert!(immutable(CFG_SLOT_RVA + 8));
        assert!(!immutable(CFG_SLOT_RVA));
        assert!(!immutable(DELAY_IAT_RVA));
        assert!(!immutable(RELOCATED_POINTER_RVA));
        assert_eq!(image.delay_imports, 1);
        assert_eq!(image.config_slots, 1);
        assert_eq!(image.mappings().len(), 1);
        assert_eq!(image.mappings()[0].guest, at(IMAGE_BASE, Rva(ENTRY_RVA)));
        assert!(image.code_end(IMAGE_BASE + u64::from(THUNK_RVA)).is_some());
        assert!(image.code_end(IMAGE_BASE + u64::from(NAMED_IAT_RVA)).is_none());
        let data = image.section(Rva(RELOCATED_POINTER_RVA)).expect("fixture data section");
        assert_eq!(data.bytes.len(), 0x800);
        assert!(data.bytes[8..].iter().all(|&byte| byte == 0));
        Ok(())
    }

    #[test]
    fn refuses_overlapping_directories_and_truncated_section_data() {
        const DIRECTORIES: usize = 0x98 + 112;
        const SECTION_TABLE: usize = 0x98 + 0xf0;
        let mut bytes = fixture(false);
        bytes.copy_within(DIRECTORIES + IMPORT * 8..DIRECTORIES + IMPORT * 8 + 8, DIRECTORIES + DELAY * 8);
        assert!(error(&bytes, None).contains("overlapping PE data directories"));
        bytes[DIRECTORIES + DELAY * 8..DIRECTORIES + DELAY * 8 + 8].fill(0);
        let eof = bytes.len() as u32;
        bytes[SECTION_TABLE + 20..SECTION_TABLE + 24].copy_from_slice(&eof.to_le_bytes());
        assert!(error(&bytes, None).contains("raw data exceeds the file"));
    }

    fn executable_iat() -> Result<Executable, String> {
        use pe_fixture::{CODE, ImportModule, ImportSymbol, PeBuilder};
        let mut builder = PeBuilder::new(true);
        builder.imports.push(ImportModule { name:"external.dll", symbols:&[ImportSymbol::Name("visit")] });
        let mut text = vec![0xcc; 0x40];
        text[0] = 0xc3;
        text[0x10..0x12].copy_from_slice(&[0xeb, 0x0c]); // tail to mov
        text[0x1e..0x20].copy_from_slice(&[0x48, 0xb8]); // mov rax,imm64
        text[0x20..0x30].fill(0); // IAT slot and terminator
        text[0x30] = 0xc3;
        text[0x38] = 0xc3;
        builder.section(".text", ENTRY_RVA, text.len() as u32, CODE, text);
        let mut bytes = builder.build();
        const DIRECTORIES: usize = 0x98 + 112;
        let descriptor = file_offset(&bytes, u32_at(&bytes, DIRECTORIES + IMPORT * 8));
        for offset in [descriptor + 16, DIRECTORIES + IAT * 8] {
            bytes[offset..offset+4].copy_from_slice(&(ENTRY_RVA + 0x20).to_le_bytes());
        }
        Executable::load(&bytes, None)
    }

    #[test]
    fn leaf_evidence_requires_a_concrete_boundary_body_and_tail_chain() -> Result<(), String> {
        let image = executable_iat()?;
        image.track_leaf_boundaries();
        let site = |offset| at(image.base, Rva(ENTRY_RVA + offset));
        assert_eq!(image.leaf_end(site(0)), Some(site(1).pc)); // ends before slot
        let text = image.backed(Rva(ENTRY_RVA), 0x40).expect("fixture code section");
        for offset in [0x1e, 0x38, 0x10] {
            // Each is structurally decodable without the loader restriction.
            assert!(arch_x86::win64_leaf(text, site(0).pc, site(offset).pc).is_some());
            assert_eq!(image.leaf_end(site(offset)), None, "offset {offset:#x}");
        }
        Ok(())
    }

    #[test]
    fn patched_instruction_immediate_is_not_code_in_either_view() -> Result<(), String> {
        let image = executable_iat()?;
        let at = at(image.base, Rva(ENTRY_RVA + 0x1e));
        let lifter = analysis_lifter(false);
        let error = image.decode_admitted(at, at, &lifter).expect_err("overlapping instruction");
        assert!(error.contains("unverified loader bytes"), "{error}");
        Ok(())
    }

    #[test]
    fn rebased_iat_excluded_byte_for_byte_from_numeric_view() -> Result<(), String> {
        let base = IMAGE_BASE + 0x10000;
        let image = Executable::load(&fixture(false), Some(base))?;
        let view = crate::LoadedExecutable::Pe(&image).numeric();
        let slot = base + u64::from(NAMED_IAT_RVA);
        assert_eq!(image.base(), base);
        for pc in slot - 1..slot + 8 {
            let numeric = view.spans().iter().any(|(start, bytes)| (*start..*start + bytes.len() as u64).contains(&pc));
            assert_eq!(numeric, pc < slot);
            assert_eq!(image.immutable_bytes(pc, 1), numeric);
        }
        assert!(!image.immutable_bytes(slot - 1, 2));
        Ok(())
    }

    #[test]
    fn eager_imports_are_only_immutable_in_static_analysis() -> Result<(), String> {
        const SECTION_TABLE: usize = 0x98 + 0xf0;
        let mut bytes = fixture(false);
        let flags = bytes[SECTION_TABLE..].as_chunks::<40>().0.iter().position(|section| &section[..8] == b".rdata\0\0")
            .expect("fixture .rdata section") * 40 + SECTION_TABLE + 36;
        let slot = IMAGE_BASE + u64::from(NAMED_IAT_RVA);
        let readonly_image = Executable::load(&bytes, None)?;
        assert!(readonly_image.readonly(ReadonlyPurpose::StaticDispatch).iter().any(|(start, bytes)| (*start..*start + bytes.len() as u64).contains(&slot)));
        assert!(!readonly_image.immutable_bytes(slot, 8));
        assert!(readonly_image.readonly(ReadonlyPurpose::EvalNumeric).iter().all(|(start, bytes)| !(*start..*start + bytes.len() as u64).contains(&slot)));
        let writable = u32_at(&bytes, flags) | WRITE;
        bytes[flags..flags + 4].copy_from_slice(&writable.to_le_bytes());
        let image = Executable::load(&bytes, None)?;
        assert!(image.readonly.iter().any(|&(start, end)| start == Rva(NAMED_IAT_RVA) && end == start + 8));
        assert!(!image.readonly.iter().any(|&(start, end)| (start..end).contains(&Rva(NAMED_IAT_RVA + 8))));
        assert!(!image.immutable_bytes(IMAGE_BASE + u64::from(NAMED_IAT_RVA), 8));
        assert!(image.readonly(ReadonlyPurpose::EvalNumeric).iter().all(|(start, bytes)| !(*start..*start + bytes.len() as u64).contains(&slot)));
        assert!(image.initial_data_spans().iter().all(|(start, bytes)| !(*start..*start + bytes.len() as u64).contains(&slot)));
        Ok(())
    }

    #[test]
    fn validates_and_applies_dir64_even_for_default_placement() -> Result<(), String> {
        let mut bytes = fixture(false);
        let base = IMAGE_BASE - 0x1_0000;
        let image = Executable::load(&bytes, Some(base))?;
        assert_eq!(image.entry, Some(at(base, Rva(ENTRY_RVA))));
        assert_eq!(u64_at(image.backed(Rva(RELOCATED_POINTER_RVA), 8).expect("fixture data pointer"), 0), base + u64::from(ENTRY_RVA));
        let first = file_offset(&bytes, RELOC_RVA + 8);
        let fixup = u16_at(&bytes, first);
        bytes[first..first + 2].copy_from_slice(&((fixup & 0x0fff) | 0x3000).to_le_bytes());
        assert!(error(&bytes, None).contains("relocation type 3"));
        bytes[first..first + 2].copy_from_slice(&(0xa000 | (NAMED_IAT_RVA & 0x0fff) as u16).to_le_bytes());
        assert!(error(&bytes, None).contains("including IAT"));
        let reloc_dir = 0x98 + 112 + RELOC * 8;
        bytes[reloc_dir..reloc_dir + 8].fill(0);
        assert!(error(&bytes, Some(base)).contains("without base relocations"));
        Ok(())
    }

    #[test]
    fn chained_ranges_belong_to_the_primary_and_cycles_are_refused() -> Result<(), String> {
        let mut bytes = fixture(false);
        let image = Executable::load(&bytes, None)?;
        let entry = at(IMAGE_BASE, Rva(ENTRY_RVA));
        let owner = at(IMAGE_BASE, Rva(PRIMARY_RVA));
        let fragment = at(IMAGE_BASE, Rva(FRAGMENT_RVA));
        assert_eq!(image.ranges[&Rva(ENTRY_RVA)], (Rva(ENTRY_END_RVA), Rva(ENTRY_RVA)));
        assert_eq!(image.ranges[&Rva(PRIMARY_RVA)], (Rva(PRIMARY_RVA + 2), Rva(PRIMARY_RVA)));
        assert_eq!(image.ranges[&Rva(FRAGMENT_RVA)], (Rva(FRAGMENT_RVA + 5), Rva(PRIMARY_RVA)));
        assert_eq!(image.roots, BTreeSet::from([entry, owner]));
        let lifter = analysis_lifter(false);
        assert!(image.decode_scoped(owner, fragment, &lifter)?.is_some());
        assert!(image.decode_scoped(owner, at(IMAGE_BASE, Rva(PRIMARY_RVA + 2)), &lifter)?.is_none());
        assert!(image.decode_scoped(entry, fragment, &lifter)?.is_none());
        let record = file_offset(&bytes, PDATA_RVA + 24);
        let record_bytes: [u8; 12] = bytes[record..record + 12].try_into().expect("fixture unwind record");
        let info = file_offset(&bytes, u32_at(&record_bytes, 8));
        bytes[info + 4..info + 16].copy_from_slice(&record_bytes);
        assert!(error(&bytes, None).contains("cyclic"));
        bytes[record..record + 4].copy_from_slice(&PRIMARY_RVA.to_le_bytes());
        assert!(error(&bytes, None).contains("overlapping PE RUNTIME_FUNCTION"));
        Ok(())
    }

    #[test]
    fn imports_exports_and_bad_descriptor_bounds() -> Result<(), String> {
        let mut bytes = fixture(false);
        let image = Executable::load(&bytes, None)?;
        let named = &image.import_table[0];
        let ordinal = &image.import_table[1];
        assert_ne!(named.address, ordinal.address);
        assert_eq!(image.imports[&named.address], "fixture-a.dll!Acquire");
        assert_eq!(image.imports[&ordinal.address], "fixture-b.dll!#17");
        assert_eq!(image.import_counts, BTreeMap::from([("fixture-a.dll".into(), 1), ("fixture-b.dll".into(), 1)]));
        assert_eq!(named.name, ImportName::Name("Acquire".into()));
        assert_eq!(ordinal.name, ImportName::Ordinal(17));
        assert_eq!(u64_at(image.backed(Rva(NAMED_IAT_RVA), 8).expect("fixture named IAT slot"), 0), named.address);
        assert_eq!(u64_at(image.backed(Rva(ORDINAL_IAT_RVA), 8).expect("fixture ordinal IAT slot"), 0), ordinal.address);
        assert_eq!(image.exports[1].target, ExportTarget::Forwarder("other_module.Forwarded".into()));
        assert_eq!(image.exports[2].name, None);
        assert_eq!(image.exports[2].ordinal, 3);
        let dir = 0x98 + 112 + IMPORT * 8;
        let descriptor = file_offset(&bytes, u32_at(&bytes, dir));
        bytes[descriptor + 16..descriptor + 20].copy_from_slice(&0xcafe_0000u32.to_le_bytes());
        assert!(error(&bytes, None).contains("IAT slot"));
        bytes[dir..dir + 4].copy_from_slice(&0xcafe_0000u32.to_le_bytes());
        assert!(error(&bytes, None).contains("directory 1 is not file-backed"));
        Ok(())
    }

    #[test]
    fn leaf_candidates_cannot_overlap_instructions_decoded_from_non_pdata_roots() -> Result<(), String> {
        use pe_fixture::{CODE, Export, ExportTarget, PeBuilder};

        let mut builder = PeBuilder::new(false);
        builder.exports = vec![
            Export { ordinal: 1, name: None, target: ExportTarget::Code(ENTRY_RVA + 0x11) },
            Export { ordinal: 2, name: None, target: ExportTarget::Code(ENTRY_RVA + 0x40) },
        ];
        let mut text = vec![0xcc; 0x50];
        text[..3].copy_from_slice(&[0x31, 0xc0, 0xc3]); // valid independent leaf
        // A sweep decodes the data byte e9 as a jump over the movabs opcode
        // and lands on `xor eax,eax; ret` in the known instruction's immediate.
        text[0x10..0x1c].copy_from_slice(&[0xe9, 0x48, 0xb8, 0, 0, 0x31, 0xc0, 0xc3, 0, 0, 0, 0xc3]);
        // The apparent leaf starts outside the known body, but its first
        // instruction overlaps a movabs reached as an unexported catalog root.
        // The metadata roots do not include this direct callee.
        text[0x20..0x2c].copy_from_slice(&[0xb8, 0x48, 0xb8, 0, 0, 0xc3, 0, 0, 0, 0, 0, 0xc3]);
        text[0x40..0x46].copy_from_slice(&[0xe8, 0xdc, 0xff, 0xff, 0xff, 0xc3]); // call +0x21
        builder.section(".text", ENTRY_RVA, text.len() as u32, CODE, text);
        let image = Executable::load(&builder.build(), None)?;
        image.track_leaf_boundaries();
        let site = |offset| at(image.base, Rva(ENTRY_RVA + offset));
        let decode = |root, addr| image.decode_scoped(root, addr, &analysis_lifter(false));
        assert_eq!(decode(site(0x11), site(0x11))?.expect("first export").len, 10);
        assert_eq!(decode(site(0x40), site(0x40))?.expect("second export").len, 5);
        assert!(!image.roots.contains(&site(0x21)));
        assert_eq!(decode(site(0x21), site(0x21))?.expect("direct callee").len, 10);
        assert_eq!(image.leaf_end(site(0)), Some(site(3).pc));
        assert_eq!(image.leaf_end(site(0x15)), None);
        assert_eq!(image.leaf_end(site(0x20)), None);
        Ok(())
    }

    #[test]
    fn a_leaf_import_tail_requires_the_eager_iat_slot_not_its_value() -> Result<(), String> {
        use pe_fixture::{CODE, ImportModule, ImportSymbol, PeBuilder, READ_ONLY};

        let mut builder = PeBuilder::new(false);
        builder.imports = vec![ImportModule { name: "fixture.dll", symbols: &[ImportSymbol::Name("import")] }];
        let mut text = vec![0xcc; 0x30];
        for (start, slot) in [(0x10, NAMED_IAT_RVA), (0x20, RELOCATED_POINTER_RVA)] {
            text[start..start + 2].copy_from_slice(&[0xff, 0x25]); // jmp qword ptr [rip+disp32]
            let disp = slot as i32 - (ENTRY_RVA as i32 + start as i32 + 6);
            text[start + 2..start + 6].copy_from_slice(&disp.to_le_bytes());
        }
        builder.section(".text", ENTRY_RVA, text.len() as u32, CODE, text);
        builder.section(".const", RELOCATED_POINTER_RVA, 8, READ_ONLY, vec![0; 8]);
        let mut image = Executable::load(&builder.build(), None)?;
        let binding = image.import_table[0].address;
        image.write_word(Rva(RELOCATED_POINTER_RVA), binding);
        assert_eq!(image.immutable_word(Rva(RELOCATED_POINTER_RVA)), Some(binding));
        image.track_leaf_boundaries();
        let site = |offset| at(image.base, Rva(ENTRY_RVA + offset));
        assert_eq!(image.leaf_end(site(0x10)), Some(site(0x16).pc));
        assert_eq!(image.leaf_end(site(0x20)), None);
        Ok(())
    }

    #[test]
    fn virtual_leaf_lifts_within_its_extent_without_resolving_the_tail() -> Result<(), String> {
        use ir_analysis::discover::{Diagnostic, DiagnosticKind, Limits, Tails, discover_scoped};
        use ir_core::ast::Term;
        use pe_fixture::{CODE, Export, ExportTarget, PeBuilder};

        let mut builder = PeBuilder::new(false);
        builder.exports = vec![Export { ordinal: 1, name: None, target: ExportTarget::Code(ENTRY_RVA + 0x25) }];
        let mut text = vec![0xcc; 0x40];
        let thunk = [0x48, 0x8b, 0x01, 0x48, 0xff, 0x60, 0x18]; // mov rax,[rcx]; jmp [rax+24]
        text[0x10..0x17].copy_from_slice(&thunk);
        text[0x20..0x27].copy_from_slice(&thunk); // indirect jump straddles the export
        text[0x30..0x32].copy_from_slice(&[0xeb, 0xde]); // direct backward tail to the thunk
        text[0x39..0x3b].copy_from_slice(&[0xeb, 0x05]); // direct tail outside backed code
        builder.section(".text", ENTRY_RVA, text.len() as u32, CODE, text);
        let image = Executable::load(&builder.build(), None)?;
        image.track_leaf_boundaries();
        let site = |offset| at(image.base, Rva(ENTRY_RVA + offset));
        let root = site(0x10);
        let end = image.leaf_end(root).ok_or("virtual leaf was refused")?;
        assert_eq!(end, site(0x17).pc);
        for offset in [0x11, 0x20, 0x25, 0x30, 0x39] {
            assert_eq!(image.leaf_end(site(offset)), None, "{offset:#x}");
        }

        let lifter = analysis_lifter(false);
        let mut decoded = Vec::new();
        let discovery = discover_scoped(&[root], &arch_common::abi::WIN64, &[], Limits::default(), |scope, at| {
            if at.context != root.context || !(root.pc..end).contains(&at.pc) { return Ok(None); }
            decoded.push(at);
            image.decode_scoped(scope, at, &lifter)
        }, None, Tails::REFUSED)?;
        assert_eq!(decoded, [root, site(0x13)]);
        assert_eq!(discovery.graph.diagnostics, [Diagnostic {
            function: root, source: site(0x13), target: None, kind: DiagnosticKind::ResidualIndirect,
        }]);
        assert_eq!(discovery.bodies.len(), 1);
        let body = discovery.bodies[&root].function();
        assert_eq!(body.blocks.len(), 1);
        assert!(matches!(body.blocks[0].term, Term::IndirectJump { .. }));
        let [jump] = discovery.indirect_jumps(root) else { return Err("expected one virtual tail".into()); };
        assert_eq!(jump.source, Some(site(0x13)));
        assert!(jump.residual.is_some());
        assert!(jump.exhaustive_targets.is_none());
        Ok(())
    }
}
