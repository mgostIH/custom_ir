//! Recognize loaded x86-64 C++ vtable address points without guest source or debug data.
use ir_core::ast::{Access, Endian, Width};
use std::collections::BTreeSet;
use ir_passes::ReadOnlyImage;

use crate::{ObjectName, ObjectProvenance, symbol};

const MAX_NAME_BYTES: usize = 256;
const MAX_RTTI_OBJECTS: usize = 16_384;
const MAX_RTTI_WORDS: usize = 1 << 24;
const MAX_RTTI_CANDIDATES: usize = 1 << 18;
const MAX_LOCAL_VTABLE_WORDS: usize = 256;
pub const TRUNCATED_NOTE: &str = "RTTI search incomplete: candidate or object budget exhausted";
pub(super) const MAX_HIERARCHY: u32 = 256;

pub(super) fn integer(image: &ReadOnlyImage<'_>, at: u64, width: Width) -> Option<u64> {
    image.read(at, Access { width, endian: Endian::Little, align: width.bits() / 8 }).map(|bits| bits.low_u64())
}

pub(super) struct Locator {
    at: u64,
    table: u64,
    pub image_base: u64,
    pub offset: u32,
    pub primary: bool,
    pub constructor_offset: u32,
    pub class: u64,
    pub hierarchy: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BasePmd {
    pub mdisp: i32,
    pub pdisp: i32,
    pub vdisp: i32,
}

pub(super) struct SecondaryMeta {
    pub image_base: u64,
    pub offset: u32,
    pub class: u64,
    pub hierarchy: u64,
    pub bases: BTreeSet<u64>,
    pub base_pmds: Vec<(u64, BasePmd)>,
}

// The rev-1 locator contains its own RVA, so the base calculation also works
// on relocated images. Keep this parser shared with receiver scope analysis.
pub(super) fn locator(image: &ReadOnlyImage<'_>, table: u64) -> Option<Locator> {
    let at = integer(image, table.checked_sub(8)?, Width::B64)?;
    let field = |off| u32::try_from(integer(image, at.checked_add(off)?, Width::B32)?).ok();
    if field(0)? != 1 { return None; }
    let image_base = at.checked_sub(u64::from(field(20)?))?;
    if !image_base.is_multiple_of(4096) { return None; }
    let rva = |off| image_base.checked_add(u64::from(field(off)?));
    let offset = field(4)?;
    Some(Locator { at, table, image_base, offset, primary: offset == 0, constructor_offset: field(8)?, class: rva(12)?, hierarchy: rva(16)? })
}

/// Validate rev-1 hierarchy metadata including the first (self) base entry.
pub(super) fn visit_bases(
    image: &ReadOnlyImage<'_>, locator: &Locator, class_len: u64, mut visit: impl FnMut(u64),
) -> Option<()> {
    visit_bases_with_pmd(image, locator, class_len, |member, _| visit(member))
}

pub(super) fn visit_bases_with_pmd(
    image: &ReadOnlyImage<'_>, locator: &Locator, class_len: u64, mut visit: impl FnMut(u64, BasePmd),
) -> Option<()> {
    let word = |at: u64, off: u64| u32::try_from(integer(image, at.checked_add(off)?, Width::B32)?).ok();
    let rva = |at, off| locator.image_base.checked_add(u64::from(word(at, off)?));
    let desc = locator.hierarchy;
    if word(desc, 0)? != 0 { return None; }
    let count = word(desc, 8)?;
    if !(1..=MAX_HIERARCHY).contains(&count) { return None; }
    let array = rva(desc, 12)?;
    let mut spans = [(0, 0, 0); 4 + MAX_HIERARCHY as usize * 2];
    let span = |at: u64, size, kind| Some((at, at.checked_add(size)?, kind));
    spans[0] = span(locator.at, 24, 0)?;
    spans[1] = span(desc, 16, 1)?;
    spans[2] = span(array, u64::from(count) * 4, 2)?;
    spans[3] = span(locator.table.checked_sub(8)?, 16, 5)?;
    for i in 0..count {
        let entry = rva(array, u64::from(i) * 4)?;
        let member = rva(entry, 0)?;
        let descendants = word(entry, 4)?;
        if member == locator.image_base || descendants >= count - i
            || i == 0 && (member != locator.class || descendants != count - 1) { return None; }
        let pmd = BasePmd {
            mdisp: word(entry, 8)? as i32,
            pdisp: word(entry, 12)? as i32,
            vdisp: word(entry, 16)? as i32,
        };
        let i = i as usize * 2 + 4;
        spans[i] = span(entry, 28, 3)?;
        spans[i + 1] = span(member, if member == locator.class { class_len } else { 16 }, 4)?;
        visit(member, pmd);
    }
    let spans = &mut spans[..4 + count as usize * 2];
    spans.sort_unstable();
    if spans.windows(2).any(|p| p[0] != p[1] && p[0].1 > p[1].0) { return None; }
    Some(())
}

/// Parse complete-object MSVC rev-1 RTTI metadata including PMD displacements
/// for additive secondary-vptr corroboration. Returns `None` for construction
/// tables (`constructor_offset != 0`) or malformed metadata.
pub(super) fn secondary_metadata(image: &ReadOnlyImage<'_>, table: u64) -> Option<SecondaryMeta> {
    let loc = locator(image, table)?;
    if loc.constructor_offset != 0 || loc.class == 0 || loc.class == loc.image_base || !loc.class.is_multiple_of(8) {
        return None;
    }
    let mut bases = BTreeSet::new();
    let mut base_pmds = Vec::new();
    visit_bases_with_pmd(image, &loc, 16, |member, pmd| {
        bases.insert(member);
        base_pmds.push((member, pmd));
    })?;
    // Require a zero-displacement self descriptor at index 0.
    if base_pmds.first().copied() != Some((loc.class, BasePmd { mdisp: 0, pdisp: -1, vdisp: 0 })) {
        return None;
    }
    Some(SecondaryMeta { image_base: loc.image_base, offset: loc.offset, class: loc.class, hierarchy: loc.hierarchy, bases, base_pmds })
}

fn readonly_bytes<'a>(image: &ReadOnlyImage<'a>, at: u64) -> Option<&'a [u8]> {
    let ranges = image.ranges();
    let i = ranges.partition_point(|&(base, _)| base <= at).checked_sub(1)?;
    let (base, bytes) = ranges[i];
    bytes.get(usize::try_from(at - base).ok()?..)
}

fn printable_name(bytes: &[u8]) -> Option<&str> {
    let bytes = &bytes[..bytes.len().min(MAX_NAME_BYTES)];
    let nul = bytes.iter().position(|&b| b == 0)?;
    let text = &bytes[..nul];
    (!text.is_empty() && text.iter().all(|b| matches!(b, b' '..=b'~'))).then_some(())?;
    std::str::from_utf8(text).ok()
}

fn msvc_name<'a>(image: &ReadOnlyImage<'_>, table: u64, base: u64, initial_bytes: &impl Fn(u64) -> Option<&'a [u8]>) -> Option<String> {
    let locator = locator(image, table)?;
    if locator.image_base != base { return None; }
    // The TypeDescriptor can reside in writable data. Only its initial,
    // file-backed name is used as a label; this is not runtime load evidence.
    let descriptor = locator.class;
    let bytes = initial_bytes(descriptor)?.get(16..)?;
    let text = printable_name(bytes)?;
    visit_bases(image, &locator, 17 + text.len() as u64, |_| {})?;
    symbol::msvc_rtti(text)
}

fn itanium_name(
    image: &ReadOnlyImage<'_>, table: u64, is_code: &impl Fn(u64) -> bool, imported_vptr: &impl Fn(u64, u64) -> bool,
) -> Option<String> {
    let prefix = table.checked_sub(16)?;
    i32::try_from(integer(image, prefix, Width::B64)? as i64).ok()?;
    let typeinfo = integer(image, table - 8, Width::B64)?;
    let typeinfo_end = typeinfo.checked_add(16)?;
    let table_end = table.checked_add(8)?;
    if typeinfo == 0 || !typeinfo.is_multiple_of(8) || typeinfo < table_end && prefix < typeinfo_end { return None; }
    let vptr = integer(image, typeinfo, Width::B64)?;
    let name = integer(image, typeinfo + 8, Width::B64)?;
    let text = printable_name(readonly_bytes(image, name)?)?;
    let name_end = name.checked_add(text.len() as u64 + 1)?;
    if name < typeinfo_end && typeinfo < name_end || name < table_end && prefix < name_end
        || vptr == 0 || !vptr.is_multiple_of(8) || (typeinfo..typeinfo_end).contains(&vptr)
        || (prefix..table_end).contains(&vptr) || (name..name_end).contains(&vptr) { return None; }
    if !imported_vptr(typeinfo, vptr) {
        if !is_code(integer(image, vptr, Width::B64)?) { return None; }
        // A later slot in the same contiguous run is not another vtable.
        // For a long run, also look immediately before the proposed address
        // point: its metadata can separate it even beyond the prefix budget.
        if let Some(distance) = vptr.checked_sub(table) {
            let words = distance / 8;
            let half = MAX_LOCAL_VTABLE_WORDS as u64 / 2;
            let prefix = words.min(half);
            let suffix = words.saturating_sub(half).max(prefix);
            let mut separated = false;
            for i in (0..prefix).chain(suffix..words) {
                // A failed read (including a word straddling adjacent
                // mappings) is not evidence that the run ended.
                let at = integer(image, table + i * 8, Width::B64)?;
                separated |= at != 0 && !is_code(at);
            }
            if !separated { return None; }
        }
    }
    symbol::itanium_rtti(text)
}

#[derive(Default)]
pub struct RttiObjects {
    pub objects: Vec<ObjectName>,
    /// Valid candidates may remain unexamined, or an additional result did not fit.
    pub truncated: bool,
}

#[derive(Clone, Copy)]
struct ScanLimits { words: usize, candidates: usize, objects: usize }

const SCAN_LIMITS: ScanLimits = ScanLimits { words: MAX_RTTI_WORDS, candidates: MAX_RTTI_CANDIDATES, objects: MAX_RTTI_OBJECTS };

fn scan(
    image: &ReadOnlyImage<'_>, data: &[(u64, u64)], code: impl Fn(u64) -> bool, name: impl Fn(u64) -> Option<String>,
    mut limits: ScanLimits,
) -> RttiObjects {
    let mut objects = BTreeSet::new();
    let mut truncated = false;
    'ranges: for &(base, bytes) in image.ranges() {
        let end = base.saturating_add(bytes.len() as u64);
        let start = data.partition_point(|&(_, end)| end <= base);
        for &(lo, hi) in data[start..].iter().take_while(|&&(lo, _)| lo < end) {
            let start = lo.max(base);
            let Some(start) = start.checked_add(start.wrapping_neg() & 7) else { continue };
            let end = hi.min(end);
            if start >= end { continue; }
            for (i, word) in bytes[(start - base) as usize..(end - base) as usize].as_chunks::<8>().0.iter().enumerate() {
                let Some(words) = limits.words.checked_sub(1) else { truncated = true; break 'ranges };
                limits.words = words;
                let target = u64::from_le_bytes(*word);
                if target == 0 || !code(target) { continue; }
                let Some(candidates) = limits.candidates.checked_sub(1) else { truncated = true; break 'ranges };
                limits.candidates = candidates;
                let table = start + i as u64 * 8;
                if let Some(name) = name(table) {
                    let key = (table, name);
                    if objects.len() == limits.objects && !objects.contains(&key) { truncated = true; break 'ranges; }
                    objects.insert(key);
                }
            }
        }
    }
    RttiObjects { objects: objects.into_iter().map(|(base, name)| ObjectName {
        base, size: 0, name, provenance: Some(ObjectProvenance::Rtti),
    }).collect(), truncated }
}

/// Name PE vtables in immutable, non-executable data. Read initial name bytes
/// through the same guest loader, allowing a writable TypeDescriptor.
pub fn msvc_objects<'a>(
    image: &ReadOnlyImage<'_>, data: &[(u64, u64)], base: u64, code: impl Fn(u64) -> bool,
    initial_bytes: impl Fn(u64) -> Option<&'a [u8]>,
) -> RttiObjects {
    scan(image, data, code, |table| msvc_name(image, table, base, &initial_bytes), SCAN_LIMITS)
}

/// Name Itanium vtables whose address point, typeinfo pointer, and type name
/// lie in immutable loaded data.
pub fn itanium_objects(
    image: &ReadOnlyImage<'_>, data: &[(u64, u64)], code: impl Fn(u64) -> bool,
    imported_vptr: impl Fn(u64, u64) -> bool,
) -> RttiObjects {
    scan(image, data, &code, |table| itanium_name(image, table, &code, &imported_vptr), SCAN_LIMITS)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pe_locator_reads_relocated_readonly_metadata_and_bounded_initial_name() -> Result<(), String> {
        let base = 0x10000;
        let mut metadata = [0; 128];
        let code = 0x20000u64;
        metadata[0..8].copy_from_slice(&(base + 32u64).to_le_bytes());
        metadata[8..16].copy_from_slice(&code.to_le_bytes());
        metadata[32..36].copy_from_slice(&1u32.to_le_bytes());
        metadata[44..48].copy_from_slice(&0x1000u32.to_le_bytes());
        for (off, value) in [(48, 64u32), (72, 1), (76, 80), (80, 88), (88, 0x1000)] {
            metadata[off..off + 4].copy_from_slice(&value.to_le_bytes());
        }
        metadata[52..56].copy_from_slice(&32u32.to_le_bytes());
        let spans = [(base, metadata.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let names = |payload: &[u8]| msvc_objects(&image, &[(base, base + 128)], base, |x| x == code,
            |at| (at == base + 0x1000).then_some(payload)).objects;
        let data = |suffix: &[u8]| [[0u8; 16].as_slice(), suffix].concat();
        let objects = names(&data(b".?AVFoo@Bar@@\0"));
        assert_eq!(objects, [ObjectName { base: base + 8, size: 0, name: "Bar::Foo".into(), provenance: Some(ObjectProvenance::Rtti) }]);
        assert_eq!(names(&data(b".?AU?$Container@H@Namespace@@\0"))[0].name, "Namespace::Container<int>");
        for malformed in [b".?AVFoo@@".as_slice(), b".?AVBad\xff@@\0", b".?AVNoEnd@\0", b".?AVFoo@@junk\0"] {
            assert!(names(&data(malformed)).is_empty(), "{malformed:?}");
        }
        let mut long = vec![b'x'; MAX_NAME_BYTES];
        long.push(0);
        assert!(names(&data(&long)).is_empty());
        for off in [64, 72, 88, 92] {
            let mut bad = metadata;
            bad[off] ^= 2;
            let spans = [(base, bad.as_slice())];
            assert!(msvc_objects(&ReadOnlyImage::new(&spans)?, &[(base, base + 128)], base, |x| x == code,
                |_| Some(b"\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0.?AVFoo@@\0")).objects.is_empty());
        }
        // A forged type RVA can name the base descriptor itself or overlap a
        // hierarchy record without changing its apparent self-entry.
        for rva in [4u32, 8, 32, 63, 64, 80, 88, 104] {
            let mut bad = metadata;
            bad[44..48].copy_from_slice(&rva.to_le_bytes());
            bad[88..92].copy_from_slice(&rva.to_le_bytes());
            let spans = [(base, bad.as_slice())];
            let name = data(b".?AVFoo@@\0");
            let result = msvc_objects(&ReadOnlyImage::new(&spans)?, &[(base, base + 128)], base,
                |x| x == code, |at| (at == base + u64::from(rva)).then_some(name.as_slice()));
            assert!(result.objects.is_empty(), "overlap at {rva}");
        }
        Ok(())
    }

    #[test]
    fn elf_address_point_requires_immutable_typeinfo_and_valid_type_name() -> Result<(), String> {
        let base = 0x3000u64;
        let mut data = [0; 128];
        let code = 0x2000u64;
        data[8..16].copy_from_slice(&(base + 32).to_le_bytes());
        data[16..24].copy_from_slice(&code.to_le_bytes());
        data[32..40].copy_from_slice(&(base + 96).to_le_bytes());
        data[40..48].copy_from_slice(&(base + 80).to_le_bytes());
        data[96..104].copy_from_slice(&code.to_le_bytes());
        let get = |data: &[u8]| {
            let spans = [(base, data)];
            Ok::<_, String>(itanium_objects(&ReadOnlyImage::new(&spans)?, &[(base, base + 128)], |x| x == code,
                |slot, value| slot == base + 32 && value == base + 0x1000).objects)
        };
        data[80..90].copy_from_slice(b"N2ns3FooE\0");
        let names = get(&data)?;
        assert_eq!(names[0].base, base + 16);
        assert_eq!(names[0].name, "ns::Foo");
        let mut imported = data;
        imported[32..40].copy_from_slice(&(base + 0x1000).to_le_bytes());
        assert_eq!(get(&imported)?, names, "recognized external address point");
        data[24..32].copy_from_slice(&code.to_le_bytes());
        let mut split = data;
        split[32..40].copy_from_slice(&(base + 24).to_le_bytes());
        let spans = [(base, &split[..24]), (base + 24, &split[24..])];
        assert!(itanium_objects(&ReadOnlyImage::new(&spans)?, &[(base, base + 128)],
            |x| x == code, |_, _| false).objects.is_empty());
        split[32..40].copy_from_slice(&(base + 96).to_le_bytes());
        let spans = [(base, &split[..20]), (base + 20, &split[20..])];
        let image = ReadOnlyImage::new(&spans)?;
        assert!(itanium_name(&image, base + 16, &|x| x == code, &|_, _| false).is_none());
        assert!(get(&data[..89])?.is_empty());
        for (slot, word) in [(8, base + 8), (40, base + 32), (32, base + 256),
            (32, base + 16), (32, base + 24), (32, base + 40)] {
            let mut bad = data;
            bad[slot..slot + 8].copy_from_slice(&word.to_le_bytes());
            assert!(get(&bad)?.is_empty());
        }
        data[80..90].copy_from_slice(b"N2n!3FooE\0");
        assert!(get(&data)?.is_empty());
        data[85] = 0x1b;
        assert!(get(&data)?.is_empty());
        Ok(())
    }

    #[test]
    fn itanium_local_typeinfo_table_can_follow_a_long_vtable() -> Result<(), String> {
        let base = 0x3000u64;
        let code = 0x2000u64;
        let table = base + 16;
        let metadata = 2 + MAX_LOCAL_VTABLE_WORDS + 8;
        let vptr = base + (metadata as u64 + 2) * 8;
        let mut words = vec![code; metadata + 8];
        let typeinfo = base + (metadata as u64 + 4) * 8;
        words[0] = 0;
        words[1] = typeinfo;
        words[metadata] = 0;
        words[metadata + 1] = base;
        words[metadata + 4] = vptr;
        words[metadata + 5] = typeinfo + 16;
        words[metadata + 6] = u64::from_le_bytes(*b"3Foo\0\0\0\0");
        let name = |words: &[u64]| -> Result<_, String> {
            let bytes: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let spans = [(base, bytes.as_slice())];
            Ok(itanium_name(&ReadOnlyImage::new(&spans)?, table, &|x| x == code, &|_, _| false))
        };
        assert_eq!(name(&words)?.as_deref(), Some("Foo"));
        words[metadata + 1] = code;
        assert_eq!(name(&words)?, None, "a distant slot in the same uninterrupted run");
        Ok(())
    }

    #[test]
    fn scan_bounds_and_deduplicates_output() -> Result<(), String> {
        let words = [1u8; 8 * 4];
        let spans = [(0x1000, words.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let data = [(0x1000, 0x1010), (0x1000, 0x1020)];
        let runs = |limits| scan(&image, &data, |_| true, |_| Some("Type".into()), limits);
        let capped = runs(ScanLimits { words: 10, candidates: 10, objects: 2 });
        assert!(capped.truncated);
        assert_eq!(capped.objects.iter().map(|o| o.base).collect::<Vec<_>>(), [0x1000, 0x1008]);
        let complete = runs(ScanLimits { words: 6, candidates: 6, objects: 4 });
        assert!(!complete.truncated, "duplicates do not overflow the result cap");
        assert_eq!(complete.objects.len(), 4);
        let work = std::cell::Cell::new(0);
        let capped = scan(&image, &data, |_| true, |_| { work.set(work.get() + 1); None },
            ScanLimits { words: 6, candidates: 2, objects: 4 });
        assert!(capped.truncated && capped.objects.is_empty());
        assert_eq!(work.get(), 2);
        assert!(scan(&image, &data, |_| false, |_| unreachable!(),
            ScanLimits { words: 1, candidates: 10, objects: 4 }).truncated);
        Ok(())
    }
}
