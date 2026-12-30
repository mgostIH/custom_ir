//! A Linux x86-64 ELF64 executable as one guest address space.
//!
//! Loadable segments sit at their link addresses, a position-independent
//! executable's at an explicit base. Dynamic relocations are applied as a
//! loader would: a relative one adds the base, a symbol one writes the
//! symbol's address. A symbol the executable does not define (an import) is
//! bound to an address of its own above the image, so a call through its
//! slot is a call to that one external address. Executable segments are
//! decodable. Static analysis assumes the Linux loader protects GNU_RELRO
//! through its last full page (including under lazy binding) and models PLT
//! slots as already bound. Concrete eval requires eager binding and excludes
//! bytes whose runtime values are not known.
//! Function symbols, the entry point, init/fini arrays and the unwind
//! table's function starts name or seed roots. Procedure linkage stubs
//! are named after the symbol of the slot they jump through.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::{ByteSpan, FileOffset, ImagePlacement, Lifted, Lifter, RuntimeVa, StaticVa, TargetProfile, Window, image_sha1, static_to_file};
use arch_common::registers::x86::LONG;
use crate::ReadonlyPurpose;
use ir_analysis::geometry::{self, Permissions};
use ir_core::provenance::Address;
use object::{
    LittleEndian, Object, ObjectSection, ObjectSymbol, SymbolKind, SymbolScope,
    elf,
    read::elf::{ElfFile64, FileHeader, ProgramHeader, SectionHeader},
};

/// A label in the ELF's static symbol table. Includes local and untyped labels;
/// these are neither loader-verified functions nor decode permission.
#[derive(Clone,Copy,Debug)]
pub struct LinkSymbol<'a>{
    pub name:&'a str,
    pub address:u64,
    pub size:u64,
}

/// Defined labels in file link coordinates, before any load bias or relocations.
pub fn link_symbols(bytes:&[u8])->Result<Vec<LinkSymbol<'_>>,String>{
    let file=object::File::parse(bytes).map_err(|e|e.to_string())?;
    if file.format()!=object::BinaryFormat::Elf{return Err("expected ELF labels".into());}
    Ok(file.symbols().filter(|s|!s.is_undefined()).filter_map(|s|{
        let name=s.name().ok().filter(|s|!s.is_empty())?;
        Some(LinkSymbol{name,address:s.address(),size:s.size()})
    }).collect())
}

/// Where a Linux loader without address randomization places a
/// position-independent executable.
pub const DEFAULT_PIE_BASE: u64 = 0x5555_5555_4000;
/// Bytes between the addresses two imports are bound to.
const IMPORT_STRIDE: u64 = 16;

fn abi_typeinfo_vtable(name: &str) -> bool {
    matches!(name.strip_prefix("_ZTVN10__cxxabiv1"), Some(
        "17__class_type_infoE" | "20__si_class_type_infoE" | "21__vmi_class_type_infoE"
    ))
}

/// Short form of the opt-in assumption in an ELF report header.
pub const DEFAULT_MXCSR_NOTE: &str = " (assumes default MXCSR controls)";

/// Proof subjects retain data and control canonicality checks, including RET.
pub fn proof_lifter(assume_default_mxcsr: bool) -> arch_x86::AnalysisView {
    let view = arch_x86::AnalysisView::LOSSLESS;
    if assume_default_mxcsr { view.and_default_mxcsr() } else { view }
}

pub fn analysis_lifter(assume_default_mxcsr: bool) -> arch_x86::AnalysisView {
    let view = arch_x86::assume_canonical_memory_and_control_targets();
    if assume_default_mxcsr { view.and_default_mxcsr() } else { view }
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct VAddr(u64);

/// One loaded executable.
pub struct Executable {
    /// SHA-1 of the file, lowercase hex.
    pub digest: String,
    /// Where the segments sit: zero for a fixed-address executable.
    pub base: u64,
    pub pie: bool,
    pub entry: Address,
    /// Loaded segments: file bytes, then zeros to the memory size.
    memory: Vec<(VAddr, Vec<u8>)>,
    file_backed: Vec<(ByteSpan<StaticVa>, FileOffset)>,
    data_ranges: Vec<(u64, u64)>,
    sections: Vec<(u64, u64, String)>,
    /// Decodable spans `[start, end)` and their file offsets: the
    /// file-backed part of each executable segment.
    code: Vec<(VAddr, VAddr, FileOffset)>,
    executable_segments: Vec<VAddr>,
    /// Bytes that do not change once the executable is loaded.
    readonly: Vec<(u64, u64)>,
    eval_readonly: Vec<(u64, u64)>,
    /// Eager RELRO bounds, only when verified bytes exist in eval_readonly.
    pub eval_relro: Option<(u64, u64)>,
    static_relro: bool,
    /// Writable non-code spans with known initial bytes.
    initial_data: Vec<(u64, u64)>,
    /// Runtime-writable non-executable segments (`PF_W && !PF_X`), minus verified RELRO.
    writable_segments: Vec<(u64, u64)>,
    /// Byte spans touched by dynamic relocations, irrespective of resolution.
    relocation_spans: Vec<(u64, u64)>,
    unverified_ranges: Vec<(u64, u64)>,
    /// Defined function symbols: name and size (zero when unsized).
    pub functions: std::sync::Arc<crate::Functions>,
    pub function_aliases: BTreeSet<(String, Address)>,
    /// Function starts and lengths from the unwind table.
    pub unwind: BTreeMap<u64, u64>,
    /// Code addresses held by init and fini arrays.
    pub constructors: BTreeSet<u64>,
    /// True only when the loader has no other entry mechanisms and every
    /// mapped byte is accounted for by the initial pointer scan.
    pub entry_coverage: bool,
    /// Imports by the address each is bound to.
    pub imports: BTreeMap<u64, String>,
    /// Exact strong import relocations in the static read-only view.
    pub import_words: BTreeMap<u64, Address>,
    /// Relocation slot and value for synthetic ABI RTTI vtable address points.
    rtti_import_vptrs: BTreeMap<u64, u64>,
    /// Defined dynamic function symbols another object may bind to, by name
    /// (`None`: defined at several addresses, see `symbols`).
    pub exports: BTreeMap<String, Option<u64>>,
    /// Defined data symbols as labels.
    pub objects: std::sync::Arc<[crate::DataSymbol]>,
    /// Relocations applied, and those whose bytes stay mutable.
    pub relocated: usize,
    pub unresolved: usize,
    /// Structural loader/header/table ranges refused by `ImageRevision` patching.
    structural_spans: Vec<(u64, u64, &'static str)>,
    /// Whole-image patch refusal reason when loader metadata could not be bounded.
    unbounded_patch_metadata: Option<&'static str>,
    /// Merged, sorted `[lo, hi)` byte spans written by `clone_with_patches` (empty when unpatched).
    patch_spans: Vec<(u64, u64)>,
}

/// Bytes of one `Elf64_Rela` and one `Elf64_Sym`.
const RELA_SIZE: u64 = 24;
const SYM_SIZE: u64 = 24;
const HASH_REGION: &str = "ELF DT_HASH table";
const GNU_HASH_REGION: &str = "ELF DT_GNU_HASH table";
const SYMTAB_REGION: &str = "ELF DT_SYMTAB table";

struct FdeInfo {
    len: Option<u64>,
    fde_span: Option<(u64, u64)>,
    cie_span: Option<(u64, u64)>,
}
/// Tags whose duplication could change the selected slot, symbol or write span.
pub(super) const RELOCATION_TAGS: &[elf::DynamicTag] = &[
    elf::DT_RELA, elf::DT_RELASZ, elf::DT_RELAENT, elf::DT_JMPREL, elf::DT_PLTRELSZ, elf::DT_PLTREL,
    elf::DT_REL, elf::DT_RELSZ, elf::DT_RELENT, elf::DT_SYMTAB, elf::DT_SYMENT, elf::DT_STRTAB, elf::DT_STRSZ,
    elf::DT_RELRSZ, elf::DT_RELR, elf::DT_RELRENT,
];

/// The loader and original-byte certificates must account for the same tables.
/// All ranges are checked, half-open guest coordinates (not file offsets).
pub(super) struct DynamicTables {
    pub rela: [Option<std::ops::Range<u64>>; 2],
    pub relr: Option<std::ops::Range<u64>>,
    pub symtab: Option<u64>,
    strtab: Option<u64>,
    strsz: Option<u64>,
}

impl DynamicTables {
    pub(super) fn parse(base: u64, tags: &BTreeMap<elf::DynamicTag, u64>) -> Result<Self, String> {
        let tag = |key| tags.get(&key).copied();
        // REL has implicit addends. Even a disjoint, well-formed table is not
        // modeled by this x86-64 loader, so it cannot accompany a certificate.
        if [elf::DT_REL, elf::DT_RELSZ, elf::DT_RELENT].iter().any(|k| tags.contains_key(k)) {
            return Err("REL relocation tables are not modeled for x86-64".into());
        }
        if tag(elf::DT_RELAENT).is_some_and(|size| size != RELA_SIZE) || tag(elf::DT_SYMENT).is_some_and(|size| size != SYM_SIZE)
            || tag(elf::DT_RELRENT).is_some_and(|size| size != 8) || tag(elf::DT_PLTREL).is_some_and(|kind| kind != elf::DT_RELA.0 as u64)
        {
            return Err("a dynamic relocation or symbol entry has a size or kind this model does not read".into());
        }
        let table = |at, size, width| match (dynamic_address(base, tag(at))?, tag(size)) {
            (Some(start), Some(bytes)) if bytes.is_multiple_of(width) => {
                let end = start.checked_add(bytes).ok_or("dynamic relocation table extent overflows")?;
                Ok::<_, String>(Some(start..end))
            }
            (None, None) => Ok(None),
            _ => Err("a dynamic relocation table is incomplete".into()),
        };
        let strtab = dynamic_address(base, tag(elf::DT_STRTAB))?;
        let strsz = tag(elf::DT_STRSZ);
        if let Some((at, len)) = strtab.zip(strsz) {
            at.checked_add(len).ok_or("dynamic string table extent overflows")?;
        }
        Ok(Self {
            rela: [table(elf::DT_RELA, elf::DT_RELASZ, RELA_SIZE)?, table(elf::DT_JMPREL, elf::DT_PLTRELSZ, RELA_SIZE)?],
            relr: table(elf::DT_RELR, elf::DT_RELRSZ, 8)?,
            symtab: dynamic_address(base, tag(elf::DT_SYMTAB))?,
            strtab,
            strsz,
        })
    }
}

fn dynamic_address(base: u64, offset: Option<u64>) -> Result<Option<u64>, String> {
    offset.map(|at| base.checked_add(at).ok_or_else(|| "dynamic table address overflows".into())).transpose()
}

struct Relocation {
    slot: VAddr,
    kind: elf::RelocationType,
    symbol: Option<DynamicSymbol>,
    addend: i64,
}

/// The dynamic symbol a relocation names.
struct DynamicSymbol {
    name: String,
    undefined: bool,
    absolute: bool,
    weak: bool,
    /// An indirect function: the loader writes what its resolver returns.
    indirect: bool,
    value: u64,
    size: u64,
}

/// Expand DT_RELR exactly once per consumer: loader writes and raw callback
/// certificates must agree on every bitmap position and overflow.
pub(super) fn packed_slots(
    base: u64,
    table: &std::ops::Range<u64>,
    entries: impl IntoIterator<Item = u64>,
    mut write: impl FnMut(std::ops::Range<u64>) -> Result<(), String>,
) -> Result<(), String> {
    let mut visit = |slot: u64| {
        let end = slot.checked_add(8).ok_or("packed relocation extent overflows")?;
        if slot < table.end && table.start < end {
            return Err(format!("packed relocation slot {slot:#x} lies in its own table"));
        }
        write(slot..end)
    };
    let mut next = None;
    for entry in entries {
        if entry & 1 == 0 {
            let slot = base.checked_add(entry).ok_or("packed relocation address overflows")?;
            visit(slot)?;
            next = slot.checked_add(8);
        } else {
            let start = next.ok_or("a packed relocation bitmap precedes its first address or overflows")?;
            for bit in (1..64).filter(|bit| entry >> bit & 1 == 1) {
                visit(start.checked_add((bit - 1) * 8).ok_or("packed relocation bitmap overflows")?)?;
            }
            next = start.checked_add(63 * 8);
        }
    }
    Ok(())
}

/// The loader and raw symbol certificates use the same dynamic write widths.
pub(super) fn relocation_extent(kind: elf::RelocationType, size: Option<u64>) -> u64 {
    match kind {
        elf::R_X86_64_NONE => 0,
        elf::R_X86_64_COPY => size.unwrap_or(8).max(8),
        elf::R_X86_64_TLSDESC => 16,
        _ => 8,
    }
}

/// A second writer invalidates the slot, even for an equal or partial write.
pub(super) fn visit_overlaps(spans: &mut [(u64, u64)], mut conflict: impl FnMut(u64)) {
    spans.sort_unstable();
    let mut past = 0;
    for (i, &(start, end)) in spans.iter().enumerate() {
        if start < past || spans.get(i + 1).is_some_and(|&(next, _)| next < end) {
            conflict(start);
        }
        past = past.max(end);
    }
}

impl Executable {
    /// Load `bytes`; `base` places a position-independent executable.
    pub fn load(bytes: &[u8], base: Option<u64>) -> Result<Self, String> {
        Self::load_bound(bytes, base, false, None)
    }

    pub(super) fn load_bound(bytes: &[u8], base: Option<u64>, auto: bool,
        bind: Option<crate::SnapshotBinding<'_>>,
    ) -> Result<Self, String> {
        if let Some(hint) = ir_analysis::elf::describe_non_elf64_magic(bytes) {
            return Err(hint);
        }
        let file = ElfFile64::<LittleEndian>::parse(bytes).map_err(|e| format!("not a little-endian ELF64 executable: {e}"))?;
        let endian = file.endian();
        let header = file.elf_header();
        let machine = header.e_machine(endian);
        if machine != elf::EM_X86_64 {
            return Err(format!(
                "unsupported ELF machine {} (e_machine={:#x}); only x86-64 (EM_X86_64) ELF64 is supported",
                ir_analysis::elf::elf_machine_name(machine.0),
                machine.0
            ));
        }
        let pie = match header.e_type(endian) {
            elf::ET_EXEC => false,
            elf::ET_DYN => true,
            _ => return Err("not an executable ELF file (ET_EXEC or ET_DYN)".into()),
        };
        if auto && !pie { return Err("--base auto requires a relocatable image".into()); }
        if !pie && base.is_some() {
            return Err("--base places a position-independent executable; this one has fixed addresses".into());
        }
        let profile = TargetProfile::x86_64_elf();
        let place_at = |base: u64, VAddr(vaddr): VAddr, len: u64| -> Result<VAddr, String> {
            geometry::place_canonical_span(profile, base, vaddr, len)
                .map(VAddr)
                .map_err(|_| format!("segment at {vaddr:#x} does not fit the canonical address space at base {base:#x}"))
        };
        let ph = file.elf_program_headers();
        let mut pre_parsed = None;
        if let Some(base) = base {
            geometry::validate_page_base(base, "load base")?;
            if bind.is_some() {
                pre_parsed = Some(ir_analysis::elf::layout(bytes, base)?);
                for segment in ph {
                    if segment.p_memsz(endian) != 0 && segment.p_type(endian) == elf::PT_GNU_EH_FRAME {
                        place_at(base, VAddr(segment.p_vaddr(endian)), segment.p_memsz(endian))?;
                    }
                }
            }
        } else if !pie && bind.is_some() {
            pre_parsed = Some(ir_analysis::elf::layout(bytes, 0)?);
        }
        let hash = || crate::hex_digest(image_sha1(bytes));
        let (digest, snapshot_base) = if let Some(bind) = bind {
            let digest = hash();
            let base = bind(&digest)?;
            (digest, Some(base))
        } else { (String::new(), None) };
        let base = if pie { base.or(snapshot_base).unwrap_or(DEFAULT_PIE_BASE) } else { 0 };
        let parsed = match pre_parsed {
            Some(layout) if layout.base == base => layout,
            _ => ir_analysis::elf::layout(bytes, base)?,
        };
        let place = |vaddr, len| place_at(base, VAddr(vaddr), len);
        let ph_start = FileOffset(header.e_phoff(endian));
        let ph_len = (ph.len() as u64)
            .checked_mul(u64::from(header.e_phentsize(endian)))
            .ok_or("ELF program header extent overflows")?;
        let ph_end = ph_start.0.checked_add(ph_len)
            .ok_or("ELF program header extent overflows")?;
        let headers = [(FileOffset(0), FileOffset(u64::from(header.e_ehsize(endian)))), (ph_start, FileOffset(ph_end))];
        let sh_table_span = if let Ok(sh_table) = header.section_headers(endian, bytes)
            && !sh_table.is_empty()
        {
            let sh_start = header.e_shoff(endian);
            (sh_table.len() as u64)
                .checked_mul(u64::from(header.e_shentsize(endian)))
                .and_then(|n| sh_start.checked_add(n))
                .map(|sh_end| (FileOffset(sh_start), FileOffset(sh_end)))
        } else {
            None
        };
        // Materialize segments validated by `ir_analysis::elf::layout`.
        let mut memory = Vec::with_capacity(parsed.loads.len());
        let mut file_backed = Vec::new();
        let mut code = Vec::new();
        let mut executable_segments = Vec::new();
        let mut data_ranges = Vec::new();
        let mut readonly = Vec::new();
        let mut writable = Vec::new();
        let mut executable_at_zero = false;
        for seg in &parsed.loads {
            let geom = seg.geometry;
            let start = geom.vaddr().get();
            let end = geom.end_raw();
            let offset = geom.file_offset();
            let filesz = geom.backed_len();
            let memsz = geom.memsz();
            let perms: Permissions = geom.perms();
            let mut data = seg.data.to_vec();
            data.resize(usize::try_from(memsz).map_err(|_| "PT_LOAD memsz overflow")?, 0);
            if let Some(backed) = geom.backed_span() {
                file_backed.push((backed, offset));
            }
            if perms.execute {
                executable_at_zero |= start - base < 0x1000;
                executable_segments.push(VAddr(start));
                if let Some(backed) = geom.backed_span() {
                    code.push((VAddr(start), VAddr(backed.end_raw()), offset));
                }
            } else {
                let mut cursor = 0;
                let within = |bound: FileOffset| bound.get().saturating_sub(offset.get()).min(filesz);
                for (lo, hi) in headers {
                    let lo = within(lo);
                    let hi = within(hi);
                    if lo == hi { continue; }
                    if cursor < lo { data_ranges.push((start + cursor, start + lo)); }
                    cursor = cursor.max(hi);
                }
                if cursor < memsz { data_ranges.push((start + cursor, start + memsz)); }
            }
            if geom.is_writable_data() {
                writable.push((start, end));
            }
            if perms.read && !perms.write {
                readonly.push((start, end));
            }
            memory.push((VAddr(start), data));
        }
        let mut interpreter = false;
        let mut interp_span = None;
        let mut unwind_header = None;
        let mut multiple_unwind_headers = false;
        for ph in ph {
            let (vaddr, memsz, filesz) = (ph.p_vaddr(endian), ph.p_memsz(endian), ph.p_filesz(endian));
            match ph.p_type(endian) {
                elf::PT_INTERP => {
                    let name = ph.data(endian, bytes).map_err(|_| "ELF interpreter is outside the file")?;
                    interpreter = name.strip_suffix(&[0]).is_some_and(|s| !s.is_empty() && !s.contains(&0));
                    if filesz != 0 {
                        interp_span = Some((FileOffset(ph.p_offset(endian)), filesz));
                    }
                }
                elf::PT_GNU_EH_FRAME if memsz != 0 => {
                    if unwind_header.is_some() {
                        multiple_unwind_headers = true;
                    }
                    unwind_header = Some((place(vaddr, memsz)?.0, memsz));
                }
                _ => {}
            }
        }
        let dynamic = parsed.dynamic.map(|span| (span.start().get(), span.len()));
        memory.sort_unstable_by_key(|(start, _)| *start);
        file_backed.sort_unstable_by_key(|(span, _)| span.start());
        code.sort_unstable_by_key(|&(start, ..)| start);
        executable_segments.sort_unstable();
        let segment_end = |(VAddr(start), data): &(VAddr, Vec<u8>)| start + data.len() as u64;
        data_ranges.sort_unstable();
        let mut writable_sections = Vec::new();
        let mut sections = Vec::new();
        for s in file.sections() {
            let flags = s.elf_section_header().sh_flags(endian);
            if flags & elf::SHF_ALLOC != elf::SHF_ALLOC || s.size() == 0 {
                continue;
            }
            let name = s.name().unwrap_or_default().to_owned();
            let VAddr(start) = place(s.address(), s.size()).map_err(|_| {
                format!(
                    "SHF_ALLOC section {name:?} at {:#x} (size {:#x}) does not fit the canonical address space at base {base:#x}",
                    s.address(),
                    s.size()
                )
            })?;
            let end = start + s.size();
            if flags & elf::SHF_WRITE == elf::SHF_WRITE {
                writable_sections.push((start, end));
            }
            // A missing section name does not erase the load boundary.
            sections.push((start, end, name));
        }
        sections.sort_unstable();
        if !sections.is_empty() {
            data_ranges.clear();
            for s in file.sections() {
                let flags = s.elf_section_header().sh_flags(endian);
                if flags & (elf::SHF_ALLOC | elf::SHF_EXECINSTR) != elf::SHF_ALLOC || s.size() == 0 {
                    continue;
                }
                let VAddr(start) = place(s.address(), s.size())?;
                let end = start + s.size();
                let i = memory.partition_point(|(at, _)| at.0 <= start);
                if i != 0 && end <= segment_end(&memory[i - 1]) {
                    data_ranges.push((start, end));
                }
            }
            data_ranges.sort_unstable();
            let mut merged: Vec<(u64, u64)> = Vec::new();
            for (start, end) in data_ranges {
                if let Some(last) = merged.last_mut().filter(|last| start < last.1) { last.1 = last.1.max(end); }
                else { merged.push((start, end)); }
            }
            data_ranges = merged;
        }
        let end = memory.last().map_or(base, segment_end);
        let mut image = Self {
            digest,
            base, pie, entry: Address { context: LONG, pc: base.wrapping_add(header.e_entry(endian)) },
            memory, file_backed, data_ranges, sections, code, readonly: Vec::new(), functions: Default::default(), unwind: BTreeMap::new(),
            executable_segments,
            function_aliases: BTreeSet::new(),
            constructors: BTreeSet::new(), imports: BTreeMap::new(), exports: BTreeMap::new(), objects: Default::default(), relocated: 0, unresolved: 0,
            entry_coverage: false,
            initial_data: Vec::new(),
            writable_segments: Vec::new(),
            relocation_spans: Vec::new(),
            unverified_ranges: Vec::new(),
            eval_readonly: Vec::new(),
            eval_relro: None,
            static_relro: false,
            import_words: BTreeMap::new(),
            rtti_import_vptrs: BTreeMap::new(),
            structural_spans: Vec::new(),
            unbounded_patch_metadata: None,
            patch_spans: Vec::new(),
        };
        for &(span, file_off) in &image.file_backed {
            let seg_start = span.start().get();
            let seg_len = span.len();
            let off = file_off.get();
            for &(lo, hi) in &headers {
                let lo = lo.get().saturating_sub(off).min(seg_len);
                let hi = hi.get().saturating_sub(off).min(seg_len);
                if lo < hi {
                    image.structural_spans.push((seg_start + lo, seg_start + hi, "ELF header/program header table"));
                }
            }
            if let Some((sh_lo, sh_hi)) = sh_table_span {
                let lo = sh_lo.get().saturating_sub(off).min(seg_len);
                let hi = sh_hi.get().saturating_sub(off).min(seg_len);
                if lo < hi {
                    image.structural_spans.push((seg_start + lo, seg_start + hi, "ELF section header table"));
                }
            }
        }
        if let Some((at, len)) = dynamic {
            image.structural_spans.push((at, at.saturating_add(len), "ELF PT_DYNAMIC table"));
        }
        if let Some((interp_off, interp_len)) = interp_span {
            let interp_end = interp_off.get().saturating_add(interp_len);
            for &(span, file_off) in &image.file_backed {
                let seg_start = span.start().get();
                let seg_len = span.len();
                let off = file_off.get();
                let lo = interp_off.get().saturating_sub(off).min(seg_len);
                let hi = interp_end.saturating_sub(off).min(seg_len);
                if lo < hi {
                    image.structural_spans.push((seg_start + lo, seg_start + hi, "ELF PT_INTERP"));
                }
            }
        }
        if let Some((at, len)) = unwind_header {
            image.structural_spans.push((at, at.saturating_add(len), "ELF PT_GNU_EH_FRAME"));
        }
        for s in file.sections() {
            let hdr = s.elf_section_header();
            let sh_type = hdr.sh_type(endian);
            let label = match sh_type {
                elf::SHT_DYNAMIC => Some("ELF dynamic table"),
                elf::SHT_DYNSYM => Some("ELF dynamic symbol table"),
                elf::SHT_SYMTAB => Some("ELF symbol table"),
                elf::SHT_STRTAB => Some("ELF string table"),
                elf::SHT_SYMTAB_SHNDX => Some("ELF symbol section index table"),
                elf::SHT_HASH | elf::SHT_GNU_HASH => Some("ELF dynamic hash table"),
                elf::SHT_GNU_VERSYM | elf::SHT_GNU_VERNEED | elf::SHT_GNU_VERDEF => {
                    Some("ELF dynamic symbol version table")
                }
                elf::SHT_RELA | elf::SHT_REL | elf::SHT_RELR => Some("ELF relocation table"),
                elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY => {
                    Some("ELF init/fini array")
                }
                _ if hdr.sh_flags(endian) & elf::SHF_ALLOC == elf::SHF_ALLOC => match s.name().unwrap_or_default() {
                    ".got" | ".got.plt" => Some("ELF GOT/PLT metadata"),
                    ".plt" | ".plt.sec" | ".plt.got" => Some("ELF PLT metadata"),
                    ".eh_frame" => Some("ELF unwind frame table"),
                    _ => None,
                },
                _ => None,
            };
            if let Some(region) = label {
                if hdr.sh_flags(endian) & elf::SHF_ALLOC == elf::SHF_ALLOC
                    && s.size() > 0
                    && let Ok(VAddr(start)) = place(s.address(), s.size())
                {
                    image.structural_spans.push((start, start.saturating_add(s.size()), region));
                }
                if let Some((sec_off, sec_len)) = s.file_range()
                    && sec_len > 0
                {
                    let sec_end = sec_off.saturating_add(sec_len);
                    for &(span, file_off) in &image.file_backed {
                        let seg_start = span.start().get();
                        let seg_len = span.len();
                        let off = file_off.get();
                        let lo = sec_off.saturating_sub(off).min(seg_len);
                        let hi = sec_end.saturating_sub(off).min(seg_len);
                        if lo < hi {
                            image.structural_spans.push((seg_start + lo, seg_start + hi, region));
                        }
                    }
                }
            }
        }
        let (mut holes, slots, bind_now, mut bindings) = image.relocate(dynamic, end)?;
        // Static ELFs without PT_DYNAMIC can still carry allocated SHT_RELA
        // tables with R_X86_64_IRELATIVE entries resolved at CRT startup.
        if dynamic.is_none() {
            const MAX_STATIC_RELA_ENTRIES: usize = 1 << 20;
            let mut rela_sections: Vec<(u64, u64, u64, &[u8])> = Vec::new();
            let mut total_rela_entries: usize = 0;
            for s in file.sections() {
                let hdr = s.elf_section_header();
                if hdr.sh_type(endian) != elf::SHT_RELA
                    || hdr.sh_flags(endian) & elf::SHF_ALLOC != elf::SHF_ALLOC
                {
                    continue;
                }
                let entsize = hdr.sh_entsize(endian);
                if entsize != 24 {
                    return Err(format!("invalid static SHT_RELA entry size {entsize} (expected 24)"));
                }
                let data = s.data().map_err(|_| "static SHT_RELA section is outside the file")?;
                if !data.len().is_multiple_of(24) {
                    return Err("static SHT_RELA section size is not a multiple of 24 bytes".into());
                }
                let file_off = hdr.sh_offset(endian);
                let file_end = file_off
                    .checked_add(data.len() as u64)
                    .ok_or("static SHT_RELA section file range overflow")?;
                total_rela_entries = total_rela_entries
                    .checked_add(data.len() / 24)
                    .filter(|&n| n <= MAX_STATIC_RELA_ENTRIES)
                    .ok_or("static SHT_RELA relocation count exceeds admission limit")?;
                rela_sections.push((file_off, file_end, hdr.sh_addr(endian), data));
            }
            let mut nonempty_ranges: Vec<(u64, u64)> = rela_sections
                .iter()
                .filter(|(_, _, _, data)| !data.is_empty())
                .map(|&(lo, hi, _, _)| (lo, hi))
                .collect();
            nonempty_ranges.sort_unstable();
            if nonempty_ranges.windows(2).any(|w| w[0].1 > w[1].0) {
                return Err("overlapping static SHT_RELA section file ranges".into());
            }
            for (_, _, sh_addr, data) in rela_sections {
                let sec_va = place(sh_addr, data.len() as u64)?;
                let sec_end = sec_va.0.checked_add(data.len() as u64)
                    .ok_or("static SHT_RELA section address overflow")?;
                image.structural_spans.push((sec_va.0, sec_end, "static ELF SHT_RELA table"));
                for entry in data.as_chunks::<24>().0 {
                    let r_offset = u64::from_le_bytes(entry[0..8].try_into().expect("8 bytes"));
                    let r_info = u64::from_le_bytes(entry[8..16].try_into().expect("8 bytes"));
                    let r_type = (r_info & 0xffff_ffff) as u32;
                    if r_type == elf::R_X86_64_IRELATIVE.0 {
                        let VAddr(start) = place(r_offset, 8)?;
                        if image.word(start).is_none() {
                            return Err(format!("static R_X86_64_IRELATIVE target {start:#x} is outside mapped segments"));
                        }
                        let span = (start, start + 8);
                        holes.push(span);
                        image.relocation_spans.push(span);
                        image.unresolved = image.unresolved.saturating_add(1);
                    }
                }
            }
        }
        // A named PLT GOT can include loader-owned words without a relocation.
        bindings.extend(image.sections.iter().filter(|s| s.2 == ".got.plt").map(|s| (s.0, s.1)));
        let declared_relro = parsed.declared_relro.map(|s| (s.start().get(), s.end_raw()));
        // The Linux loader protects through the last full page regardless of binding mode.
        let relro = parsed.relro.map(|s| (s.start().get(), s.end_raw()));
        let eval_relro = relro.filter(|&(start, end)| interpreter && bind_now
            && writable.iter().any(|&(lo, hi)| lo <= start && end <= hi));
        // The loader may update dynamic words without a relocation record.
        holes.extend(parsed.dynamic.map(|span| (span.start().get(), span.end_raw())));
        bindings.extend_from_slice(&holes);
        image.unverified_ranges = immutable(bindings, &[]);
        writable_sections.extend(image.unverified_ranges.iter().copied());
        let concrete_relro = immutable(eval_relro.into_iter().collect(), &image.unverified_ranges);
        image.eval_relro = eval_relro.filter(|_| !concrete_relro.is_empty());
        // The Linux loader mprotects full pages covering [start & !0xfff, end & !0xfff)
        // regardless of lazy binding or unverified relocation bytes.
        let protected_relro: Vec<_> = if interpreter || (pie && header.e_entry(endian) == 0 && !executable_at_zero) {
            parsed
                .declared_relro
                .and_then(geometry::relro_full_pages)
                .map(|s| (s.start().get(), s.end_raw()))
                .into_iter()
                .collect()
        } else {
            Vec::new()
        };
        image.writable_segments = immutable(writable.clone(), &protected_relro);
        image.eval_readonly = immutable(immutable(readonly.clone(), &writable_sections)
            .into_iter().chain(concrete_relro).collect(), &[]);
        if interpreter || (pie && header.e_entry(endian) == 0 && !executable_at_zero) {
            image.static_relro = relro.is_some();
            readonly.extend(relro);
        }
        // Static analysis models startup binding even for lazy PLT slots.
        readonly.extend(slots.iter().filter_map(|(&VAddr(slot), (_, jump_slot))| {
            let end = slot.checked_add(8)?;
            if !jump_slot || (!image.static_relro && declared_relro.is_some_and(|(lo, hi)| slot < hi && lo < end)) {
                return None;
            }
            Some((slot, end))
        }));
        image.readonly = immutable(readonly, &holes);
        image.import_words.retain(|&slot,_| image.readonly.partition_point(|&(lo,_)| lo <= slot)
            .checked_sub(1).is_some_and(|i| slot + 8 <= image.readonly[i].1));
        let unavailable = image.unverified_ranges.iter().copied().chain(eval_relro)
            .chain(image.code.iter().map(|&(VAddr(start), VAddr(end), _)| (start, end))).collect::<Vec<_>>();
        image.initial_data = immutable(writable, &unavailable);
        image.relocation_spans = immutable(std::mem::take(&mut image.relocation_spans), &[]);
        image.symbols(&file)?;
        image.linkage_stubs(&file, &slots);
        if multiple_unwind_headers {
            image.unbounded_patch_metadata = Some("multiple PT_GNU_EH_FRAME headers");
        } else if let Some((at, len)) = unwind_header {
            image.unwind = image.unwind_table(at, len);
        }
        // Even a static image can have loader callbacks (notably IFUNC
        // resolvers). Without section metadata we cannot inventory them.
        let mut callbacks_complete = file.sections().next().is_some();
        for section in file.sections() {
            let kind = section.elf_section_header().sh_type(endian);
            if matches!(kind,elf::SHT_RELA | elf::SHT_REL | elf::SHT_RELR) { callbacks_complete = false; }
            if !matches!(kind,elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY | elf::SHT_PREINIT_ARRAY) { continue; }
            let Some(at) = base.checked_add(section.address()) else { callbacks_complete = false; continue };
            let size = section.size().min(image.bytes(at).map_or(0, |mapped| mapped.len() as u64));
            callbacks_complete &= size == section.size() && size.is_multiple_of(8);
            for slot in (0..size / 8).map(|n| at + 8 * n) {
                if let Some(target) = image.word(slot) && image.code_end(target).is_some() {
                    image.constructors.insert(target);
                } else { callbacks_complete = false; }
            }
        }
        // Section headers are optional. Read callbacks from PT_DYNAMIC after
        // relocation too. Imports, IFUNC resolvers and interposition prevent a
        // complete entry proof for dynamic images even with these roots.
        if let Some((at,len)) = dynamic { image.dynamic_roots(at,len); }
        image.entry_coverage = callbacks_complete && !parsed.has_dynamic && !interpreter && image.code_end(image.entry.pc).is_some()
            && image.exports.values().all(Option::is_some) && image.unverified_ranges.is_empty()
            && image.memory.iter().all(|(VAddr(start),data)| {
                let end = *start + data.len() as u64;
                image.readonly.iter().chain(&image.initial_data).any(|&(lo,hi)| lo <= *start && end <= hi)
            });
        // Carry the physical word boundaries with the bytes. This includes
        // concrete evaluation, SAT, module reanalysis and SCC replay, which
        // cannot recover a discovery-local section predicate from a slice.
        if !image.sections.is_empty() {
            let mut fences: Vec<_> = image.sections.iter().flat_map(|&(lo,hi,_)| [lo,hi]).collect();
            fences.sort_unstable();
            fences.dedup();
            for spans in [&mut image.readonly, &mut image.eval_readonly] {
                let mut split = Vec::with_capacity(spans.len());
                for &(mut start,end) in spans.iter() {
                    let first = fences.partition_point(|&at| at <= start);
                    for &cut in fences[first..].iter().take_while(|&&at| at < end) {
                        split.push((start,cut));
                        start = cut;
                    }
                    split.push((start,end));
                }
                *spans = split;
            }
        }
        if image.digest.is_empty() { image.digest = hash(); }
        Ok(image)
    }

    fn dynamic_roots(&mut self, at:u64, len:u64) {
        let mut tags = BTreeMap::new();
        for n in 0..len / 16 {
            let Some(tag) = self.word(at + 16*n).map(|t| elf::DynamicTag(t as i64)) else { break };
            if tag == elf::DT_NULL { break; }
            let Some(value) = self.word(at + 16*n + 8) else { break };
            if matches!(tag,elf::DT_INIT | elf::DT_FINI) && value != 0
                && let Some(pc) = self.base.checked_add(value).filter(|pc| self.code_end(*pc).is_some()) {
                self.constructors.insert(pc);
            }
            tags.insert(tag,value);
        }
        for (addr,size) in [(elf::DT_PREINIT_ARRAY,elf::DT_PREINIT_ARRAYSZ),
            (elf::DT_INIT_ARRAY,elf::DT_INIT_ARRAYSZ),(elf::DT_FINI_ARRAY,elf::DT_FINI_ARRAYSZ)] {
            let (Some(&base),Some(&len)) = (tags.get(&addr),tags.get(&size)) else { continue };
            let Some(start) = self.base.checked_add(base) else { continue };
            if len > 0 {
                self.structural_spans.push((start, start.saturating_add(len), "ELF dynamic init/fini array"));
            }
            let count = len.min(self.bytes(start).map_or(0, |s| s.len() as u64)) / 8;
            for i in 0..count {
                if let Some(pc) = self.word(start+8*i).filter(|pc| self.code_end(*pc).is_some()) { self.constructors.insert(pc); }
            }
        }
    }

    /// End of contiguous file-backed guest bytes, including adjacent loads
    /// but never a gap or zero-fill suffix.
    fn table_limit(&self, at: u64) -> Option<u64> {
        let i = self.file_backed.partition_point(|(s, _)| s.start().get() <= at).checked_sub(1)?;
        let mut end = self.file_backed[i].0.end_raw();
        if at >= end { return None; }
        for (span, _) in &self.file_backed[i + 1..] {
            if span.start().get() != end { break; }
            end = span.end_raw();
        }
        Some(end)
    }

    /// Return the exclusive hash-table end and the symbol count it establishes.
    fn hash_bounds(&self, at: u64, gnu: bool) -> Option<(u64, u64)> {
        const MAX_HASH_WORK: u64 = 1 << 20;
        let available = self.table_limit(at)? - at;
        let word = |off: u64| -> Option<u64> {
            if off + 4 > available { return None; }
            let addr = at + off;
            let i = self.memory.partition_point(|(start, _)| start.0 <= addr).checked_sub(1)?;
            let (VAddr(start), data) = &self.memory[i];
            let bytes = data.get(usize::try_from(addr - start).ok()?..)?.first_chunk()?;
            Some(u64::from(u32::from_le_bytes(*bytes)))
        };
        let buckets = word(0)?;
        let first = word(4)?; // SysV nchain or GNU symoffset
        if buckets == 0 || first == 0 { return None; }
        if !gnu {
            let size = (2 + buckets + first) * 4;
            return (size <= available).then(|| (at + size, first));
        }
        let bloom = word(8)?;
        let bucket_off = 16 + bloom * 8;
        let chain_off = bucket_off + buckets * 4;
        if bloom == 0 || bloom > MAX_HASH_WORK || buckets > MAX_HASH_WORK || chain_off > available {
            return None;
        }
        // Chains are contiguous; only the highest nonempty bucket's chain
        // needs walking. Its terminating word must itself be backed.
        let mut highest = 0;
        for i in 0..buckets {
            let index = word(bucket_off + i * 4)?;
            if index != 0 && index < first { return None; }
            highest = highest.max(index);
        }
        if highest == 0 { return Some((at + chain_off, first)); }
        for index in highest..highest + MAX_HASH_WORK {
            let off = chain_off + (index - first) * 4;
            if word(off)? & 1 != 0 {
                return Some((at + off + 4, index + 1));
            }
        }
        None
    }

    /// Apply the dynamic relocations the loader applies: the tables
    /// `PT_DYNAMIC` names (`DT_RELA`, `DT_JMPREL`, packed `DT_RELR`), not the
    /// section headers. Return the byte spans left without one value, and
    /// each slot bound to a symbol, and whether eager binding was required.
    /// A table this model cannot account for (REL entries, an unknown entry
    /// size or relocation type) refuses the executable.
    #[allow(clippy::type_complexity)]
    fn relocate(&mut self, dynamic: Option<(u64, u64)>, end: u64)
        -> Result<(Vec<(u64, u64)>, BTreeMap<VAddr, (String, bool)>, bool, Vec<(u64, u64)>), String>
    {
        let base = self.base;
        let mut tags = BTreeMap::new();
        if let Some((at, len)) = dynamic {
            for n in 0..len / 16 {
                let entry = at.checked_add(16 * n).and_then(|at| Some((self.word(at)?, self.word(at.checked_add(8)?)?)));
                let Some((tag, value)) = entry else {
                    return Err("the dynamic table is outside the loaded image".into());
                };
                let tag = elf::DynamicTag(tag as i64);
                if tag == elf::DT_NULL { break; }
                if tags.insert(tag, value).is_some() && RELOCATION_TAGS.contains(&tag) {
                    return Err(format!("dynamic tag {:#x} repeats", tag.0));
                }
            }
        }
        let tag = |t: elf::DynamicTag| tags.get(&t).copied();
        let bind_now = tag(elf::DT_BIND_NOW).is_some()
            || tag(elf::DT_FLAGS).is_some_and(|flags| flags & elf::DF_BIND_NOW.0 != 0)
            || tag(elf::DT_FLAGS_1).is_some_and(|flags| flags & elf::DF_1_NOW.0 != 0);
        let DynamicTables { rela, relr, symtab, strtab, strsz } = DynamicTables::parse(base, &tags)?;
        for table in rela.iter().flatten() {
            self.structural_spans.push((table.start, table.end, "ELF dynamic relocation table"));
        }
        if let Some(table) = &relr {
            self.structural_spans.push((table.start, table.end, "ELF packed relocation table"));
        }
        if let (Some(at), Some(sz)) = (strtab, strsz) && sz > 0 {
            self.structural_spans.push((at, at + sz, "ELF dynamic string table"));
        }
        let mut max_sym_index = 0u64;
        let symbol = |index: u64| -> Result<Option<DynamicSymbol>, String> {
            if index == 0 { return Ok(None); }
            let entry = symtab.and_then(|at| at.checked_add(index.checked_mul(SYM_SIZE)?)).and_then(|at| self.bytes(at)?.get(..SYM_SIZE as usize))
                .ok_or_else(|| format!("dynamic symbol {index} is outside the loaded image"))?;
            let field = |range: std::ops::Range<usize>| entry[range].iter().rev().fold(0u64, |value, &byte| value << 8 | u64::from(byte));
            let (name, info, section) = (field(0..4), entry[4], field(6..8));
            // A name is its bytes up to a terminating NUL inside the string table.
            let name = strtab.zip(strsz).filter(|&(_, size)| name < size)
                .and_then(|(at, size)| {
                    let bytes = self.bytes(at.checked_add(name)?)?;
                    let bytes = bytes.get(..usize::try_from(size - name).ok()?.min(bytes.len()))?;
                    bytes.get(..bytes.iter().position(|&b| b == 0)?)
                })
                .ok_or_else(|| format!("dynamic symbol {index} has no terminated name in the string table"))?;
            let name = std::str::from_utf8(name).map_err(|_| format!("dynamic symbol {index} has a name that is not UTF-8"))?;
            Ok(Some(DynamicSymbol {
                name: name.to_owned(),
                undefined: section == u64::from(elf::SHN_UNDEF.0),
                absolute: section == u64::from(elf::SHN_ABS.0),
                weak: info >> 4 == elf::STB_WEAK.0,
                indirect: info & 0xf == elf::STT_GNU_IFUNC.0,
                value: field(8..16),
                size: field(16..24),
            }))
        };
        let mut relocations = Vec::new();
        for table in rela.iter().flatten() {
            for at in (table.start..table.end).step_by(RELA_SIZE as usize) {
                // The whole range was checked and contains only complete entries.
                let (Some(offset), Some(info), Some(addend)) = (self.word(at), self.word(at + 8), self.word(at + 16)) else {
                    return Err("a dynamic relocation table is outside the loaded image".into());
                };
                max_sym_index = max_sym_index.max(info >> 32);
                relocations.push(Relocation {
                    slot: VAddr(base.checked_add(offset).ok_or("dynamic relocation address overflows")?),
                    kind: elf::RelocationType(info as u32), symbol: symbol(info >> 32)?, addend: addend as i64,
                });
            }
        }
        if let Some(at) = symtab {
            let mut extra_spans = Vec::new();
            let mut sym_count: Option<u64> = None;
            let seg_end_at = |memory: &[(VAddr, Vec<u8>)], addr: u64| -> Option<u64> {
                let idx = memory.partition_point(|(start, _)| start.0 <= addr).checked_sub(1)?;
                let (VAddr(start), data) = &memory[idx];
                (addr < start.saturating_add(data.len() as u64))
                    .then(|| start.saturating_add(data.len() as u64))
            };
            for (kind, region) in [(elf::DT_HASH, HASH_REGION), (elf::DT_GNU_HASH, GNU_HASH_REGION)] {
                let Some(hash_at) = dynamic_address(base, tag(kind))? else { continue };
                let Some((end, count)) = self.hash_bounds(hash_at, kind == elf::DT_GNU_HASH) else {
                    // Neither another hash nor a section can bound a failed walk.
                    // It may already have crossed into a different PT_LOAD.
                    self.unbounded_patch_metadata = Some(region);
                    sym_count = None;
                    break;
                };
                extra_spans.push((hash_at, end, region));
                sym_count = Some(sym_count.unwrap_or(0).max(count));
            }
            let req_sym_end = at.saturating_add(max_sym_index.saturating_add(1).saturating_mul(SYM_SIZE));
            if let Some(count) = sym_count {
                let count = count.max(max_sym_index.saturating_add(1));
                if let Some(end) = at.checked_add(count * SYM_SIZE)
                    && self.table_limit(at).is_some_and(|limit| end <= limit)
                {
                    extra_spans.push((at, end, SYMTAB_REGION));
                } else {
                    self.unbounded_patch_metadata = Some(SYMTAB_REGION);
                }
                if let Some(versym) = dynamic_address(base, tag(elf::DT_VERSYM))? {
                    extra_spans.push((versym, versym.saturating_add(count.saturating_mul(2)), "ELF DT_VERSYM table"));
                }
            } else if self.unbounded_patch_metadata.is_none()
                && let Some(&(_, end, _)) = self.structural_spans.iter().find(|&&(s, e, r)| {
                    r == "ELF dynamic symbol table" && s == at && e >= req_sym_end
                })
                && self.table_limit(at).is_some_and(|limit| end <= limit)
            {
                extra_spans.push((at, end, SYMTAB_REGION));
            } else {
                if let Some((VAddr(seg_start), seg)) = self.memory.iter().rev().find(|(start, _)| start.0 <= at) {
                    extra_spans.push((at, seg_start.saturating_add(seg.len() as u64).max(req_sym_end), "ELF unbounded dynamic symbol table"));
                } else {
                    extra_spans.push((at, req_sym_end, "ELF unbounded dynamic symbol table"));
                }
                if let Some(versym) = dynamic_address(base, tag(elf::DT_VERSYM))?
                    && let Some((VAddr(seg_start), seg)) = self.memory.iter().rev().find(|(start, _)| start.0 <= versym)
                {
                    extra_spans.push((versym, seg_start.saturating_add(seg.len() as u64), "ELF DT_VERSYM table"));
                }
            }
            let le_u32 = |slice: &[u8], off: usize| -> Option<u32> {
                let bytes: [u8; 4] = slice.get(off..off + 4)?.try_into().ok()?;
                Some(u32::from_le_bytes(bytes))
            };
            let mut visited_ver = BTreeSet::new();
            let mut total_ver_work = 0usize;
            const MAX_VER_WORK: usize = 4096;
            for (table_tag, count_tag, label) in [
                (elf::DT_VERNEED, elf::DT_VERNEEDNUM, "ELF DT_VERNEED table"),
                (elf::DT_VERDEF, elf::DT_VERDEFNUM, "ELF DT_VERDEF table"),
            ] {
                if let (Some(tbl), Some(cnt)) = (dynamic_address(base, tag(table_tag))?, tag(count_tag)) {
                    let mut cur = tbl;
                    let mut outer_ok = cnt <= MAX_VER_WORK as u64;
                    for i in 0..cnt.min(MAX_VER_WORK as u64) {
                        if !visited_ver.insert(cur) {
                            break;
                        }
                        if total_ver_work >= MAX_VER_WORK {
                            outer_ok = false;
                            break;
                        }
                        total_ver_work += 1;
                        let span_len = if table_tag == elf::DT_VERNEED { 16 } else { 20 };
                        let Some(bytes) = self.bytes(cur).and_then(|b| b.get(..span_len as usize)) else {
                            outer_ok = false;
                            break;
                        };
                        let (Some(aux_off), Some(next_off)) = (if table_tag == elf::DT_VERNEED {
                            (le_u32(bytes, 8), le_u32(bytes, 12))
                        } else {
                            (le_u32(bytes, 12), le_u32(bytes, 16))
                        }) else {
                            outer_ok = false;
                            break;
                        };
                        extra_spans.push((cur, cur.saturating_add(span_len), label));
                        if aux_off != 0 {
                            let mut aux = cur.saturating_add(u64::from(aux_off));
                            let mut aux_done = false;
                            loop {
                                if !visited_ver.insert(aux) {
                                    aux_done = true;
                                    break;
                                }
                                if total_ver_work >= MAX_VER_WORK {
                                    break;
                                }
                                total_ver_work += 1;
                                let aux_len = if table_tag == elf::DT_VERNEED { 16 } else { 8 };
                                let Some(ab) = self.bytes(aux).and_then(|b| b.get(..aux_len as usize)) else {
                                    break;
                                };
                                let Some(next_aux) = (if table_tag == elf::DT_VERNEED {
                                    le_u32(ab, 12)
                                } else {
                                    le_u32(ab, 4)
                                }) else {
                                    break;
                                };
                                extra_spans.push((aux, aux.saturating_add(aux_len), label));
                                if next_aux == 0 {
                                    aux_done = true;
                                    break;
                                }
                                aux = aux.saturating_add(u64::from(next_aux));
                            }
                            if !aux_done {
                                self.unbounded_patch_metadata = Some(label);
                                if let Some(seg_end) = seg_end_at(&self.memory, aux) {
                                    extra_spans.push((aux, seg_end, label));
                                }
                            }
                        }
                        if next_off == 0 { break; }
                        if i + 1 == MAX_VER_WORK as u64 { outer_ok = false; }
                        cur = cur.saturating_add(u64::from(next_off));
                    }
                    if !outer_ok {
                        self.unbounded_patch_metadata = Some(label);
                        if let Some(seg_end) = seg_end_at(&self.memory, cur) {
                            extra_spans.push((cur, seg_end, label));
                        }
                    }
                }
            }
            self.structural_spans.extend(extra_spans);
        } else if tag(elf::DT_HASH).is_some() || tag(elf::DT_GNU_HASH).is_some() {
            self.unbounded_patch_metadata = Some("ELF hash without DT_SYMTAB");
        }
        // Strong imports, each at an address of its own above the image, by name.
        let names: BTreeSet<&str> = relocations.iter().filter_map(|r| r.symbol.as_ref())
            .filter(|s| s.undefined && !s.weak && !s.indirect && !s.name.is_empty()).map(|s| s.name.as_str()).collect();
        let first = end.checked_add(1 << 20).map(|a| a & !((1 << 20) - 1)).ok_or("no room above the image for imports")?;
        let mut bound: BTreeMap<String, u64> = BTreeMap::new();
        if !names.is_empty() {
            let first_low_half = first < 0x0000_8000_0000_0000;
            if !arch_common::registers::x86::canonical(first) {
                return Err("imports do not fit the canonical address space".into());
            }
            for (n, name) in names.into_iter().enumerate() {
                let offset = (n as u64)
                    .checked_mul(IMPORT_STRIDE)
                    .ok_or("imports do not fit the canonical address space")?;
                let addr = first
                    .checked_add(offset)
                    .ok_or("imports do not fit the canonical address space")?;
                let slot_end = addr
                    .checked_add(IMPORT_STRIDE)
                    .ok_or("imports do not fit the canonical address space")?;
                let last_byte = slot_end - 1;
                if !arch_common::registers::x86::canonical(addr)
                    || !arch_common::registers::x86::canonical(last_byte)
                    || (last_byte < 0x0000_8000_0000_0000) != first_low_half
                {
                    return Err("imports do not fit the canonical address space".into());
                }
                bound.insert(name.to_owned(), addr);
            }
        }
        // A weak import may be null; an indirect function's slot holds what its resolver returns.
        let address = |s: &DynamicSymbol| match (s.undefined, s.weak, s.indirect) {
            (_, _, true) | (true, true, false) => None,
            (true, false, false) => bound.get(&s.name).copied(),
            (false, _, false) => if s.absolute { Some(s.value) } else { base.checked_add(s.value) },
        };
        let mut holes = Vec::new();
        let mut external = Vec::new();
        // Without section headers, DT_PLTGOT still identifies the loader's
        // three reserved words. Only the lazy resolver pair also punches a
        // hole in the static dispatch model.
        if let Some(pltgot) = tag(elf::DT_PLTGOT) {
            let pltgot = base.checked_add(pltgot).ok_or("DT_PLTGOT address overflows")?;
            let end = pltgot.checked_add(24).ok_or("DT_PLTGOT resolver metadata overflows")?;
            self.structural_spans.push((pltgot, end, "ELF DT_PLTGOT resolver metadata"));
            external.push((pltgot, end));
            if !bind_now && rela[1].is_some() { holes.push((pltgot + 8, end)); }
        }
        let mut slots = BTreeMap::new();
        for r in &relocations {
            let value = match r.kind {
                elf::R_X86_64_NONE => continue,
                elf::R_X86_64_RELATIVE => Some(base.wrapping_add_signed(r.addend)),
                elf::R_X86_64_GLOB_DAT | elf::R_X86_64_JUMP_SLOT => r.symbol.as_ref().and_then(address),
                elf::R_X86_64_64 => r.symbol.as_ref().and_then(address).map(|a| a.wrapping_add_signed(r.addend)),
                elf::R_X86_64_COPY | elf::R_X86_64_TLSDESC | elf::R_X86_64_IRELATIVE
                | elf::R_X86_64_DTPMOD64 | elf::R_X86_64_DTPOFF64 | elf::R_X86_64_TPOFF64 => None,
                other => return Err(format!("dynamic relocation type {:#x} at {:#x} is not modeled", other.0, r.slot.0)),
            };
            let extent = relocation_extent(r.kind, r.symbol.as_ref().map(|s| s.size));
            let end = r.slot.0.checked_add(extent).ok_or("dynamic relocation extent overflows")?;
            if relr.as_ref().is_some_and(|table| !table.is_empty() && r.slot.0 < table.end && table.start < end) {
                return Err(format!("relocation at {:#x} writes into the packed relocation table", r.slot.0));
            }
            self.relocation_spans.push((r.slot.0, end));
            // A loader binding is not a verified integer, even if a local
            // definition let static dispatch resolve its address.
            if matches!(r.kind, elf::R_X86_64_GLOB_DAT | elf::R_X86_64_JUMP_SLOT | elf::R_X86_64_64)
                || r.symbol.as_ref().is_some_and(|s| s.undefined) {
                external.push((r.slot.0, end));
            }
            if let (Some(pc), Some(symbol), elf::R_X86_64_GLOB_DAT | elf::R_X86_64_JUMP_SLOT) = (value, &r.symbol, r.kind) {
                slots.insert(r.slot, (symbol.name.clone(), r.kind == elf::R_X86_64_JUMP_SLOT));
                if symbol.undefined { self.import_words.insert(r.slot.0, Address { context: LONG, pc }); }
            }
            // The address point is two words past the ABI vtable symbol.
            // Its adjusted synthetic value may equal an adjacent import.
            // Keep every candidate until visit_overlaps sees all writers:
            // a later non-RTTI write must not hide a slot that needs a hole.
            if let Some(value) = value
                && r.kind == elf::R_X86_64_64 && r.addend == 16
                && r.symbol.as_ref().is_some_and(|s| s.undefined && abi_typeinfo_vtable(&s.name))
            {
                self.rtti_import_vptrs.insert(r.slot.0, value);
            }
            match value {
                Some(value) if self.write(r.slot, value) => self.relocated += 1,
                Some(_) => return Err(format!("relocation slot {:#x} is outside the loaded image", r.slot.0)),
                None => {
                    holes.push((r.slot.0, end));
                    self.unresolved += 1;
                }
            }
        }
        // Packed relative relocations: an even word addresses one slot, an odd one is a
        // bitmap of the 63 words that follow the last addressed slot. Each adds the base
        // to the link-time address the slot holds.
        if let Some(table) = relr {
            // No earlier relocation may have modified this metadata.
            let entries = (table.start..table.end).step_by(8).map(|at| self.word(at))
                .collect::<Option<Vec<_>>>().ok_or("a packed relocation table is outside the loaded image")?;
            packed_slots(base, &table, entries, |span| self.relative(span))?;
        }
        if !slots.is_empty() || !self.rtti_import_vptrs.is_empty() {
            // Never authorize a PLT stub, immutable jump slot or synthetic RTTI
            // value simply because the last writer left a plausible address.
            visit_overlaps(&mut self.relocation_spans, |start| {
                self.import_words.remove(&start);
                let symbol = slots.remove(&VAddr(start));
                let vptr = self.rtti_import_vptrs.remove(&start);
                if symbol.is_some() || vptr.is_some() { holes.push((start, start + 8)); }
            });
        }
        self.imports = bound.into_iter().map(|(name, at)| (at, name)).collect();
        Ok((holes, slots, bind_now, external))
    }

    /// Add the base to the link-time address the slot at `slot` holds.
    fn relative(&mut self, span: std::ops::Range<u64>) -> Result<(), String> {
        let slot = span.start;
        let value = self.word(slot).map(|link| self.base.wrapping_add(link));
        if !value.is_some_and(|value| self.write(VAddr(slot), value)) {
            return Err(format!("packed relocation slot {slot:#x} is outside the loaded image"));
        }
        self.relocation_spans.push((slot, span.end));
        self.relocated += 1;
        Ok(())
    }

    /// Name each procedure linkage stub `NAME@plt`: a `jmp` through the
    /// RIP-relative slot of symbol NAME, with its `bnd` prefix and a leading
    /// `endbr64`, in a section the linker made for such stubs.
    fn linkage_stubs(&mut self, file: &ElfFile64<'_, LittleEndian>, slots: &BTreeMap<VAddr, (String, bool)>) {
        const ENDBR64: [u8; 4] = [0xf3, 0x0f, 0x1e, 0xfa];
        for section in file.sections() {
            if !matches!(section.name(), Ok(".plt" | ".plt.sec" | ".plt.got")) { continue; }
            let Some(start) = self.base.checked_add(section.address()) else { continue };
            let Ok(bytes) = section.data() else { continue };
            for (at, window) in bytes.windows(6).enumerate() {
                let [0xff, 0x25, d0, d1, d2, d3] = *window else { continue };
                let Some(end) = start.checked_add(at as u64).and_then(|pc| pc.checked_add(6)) else { break };
                // Only architectural RIP-relative addressing wraps, not placement of the instruction.
                let displacement = i32::from_le_bytes([d0, d1, d2, d3]);
                let slot = VAddr(end.wrapping_add_signed(i64::from(displacement)));
                let Some((name, _)) = slots.get(&slot) else { continue };
                let mut first = at - usize::from(at > 0 && bytes[at - 1] == 0xf2);
                if first >= 4 && bytes[first - 4..first] == ENDBR64 { first -= 4; }
                let Some(stub) = start.checked_add(first as u64) else { break };
                if self.code_end(stub).is_some() {
                    std::sync::Arc::make_mut(&mut self.functions).entry(Address { context: LONG, pc: stub }).or_insert_with(|| (format!("{name}@plt"), end - stub));
                }
            }
        }
    }

    fn write(&mut self, slot: VAddr, value: u64) -> bool {
        let Some((start, data)) = self.memory.iter_mut().rev().find(|(start, _)| *start <= slot) else { return false };
        let Some(bytes) = usize::try_from(slot.0 - start.0).ok().and_then(|at| data.get_mut(at..at.checked_add(8)?)) else { return false };
        bytes.copy_from_slice(&value.to_le_bytes());
        true
    }

    pub(crate) fn file_backed_mappings(&self) -> Vec<crate::ImageMapping> {
        self.file_backed
            .iter()
            .map(|&(span, file_off)| crate::ImageMapping {
                guest: Address { context: LONG, pc: span.start().get() },
                file_offset: file_off.get(),
                len: span.len(),
            })
            .collect()
    }

    /// Half-open, unordered loader ranges, or None if metadata has no safe bound.
    pub fn structural_spans(&self) -> Option<impl Iterator<Item = (u64, u64)> + '_> {
        self.unbounded_patch_metadata.is_none()
            .then(|| self.structural_spans.iter().map(|&(lo, hi, _)| (lo, hi)))
    }

    /// An unsized dynamic pointer needs its own loader-derived bound, not
    /// merely an address inside some other structural range.
    pub fn has_bounded_dynamic_table(&self, tag: u64, address: u64) -> bool {
        let region = match elf::DynamicTag(tag as i64) {
            elf::DT_HASH => HASH_REGION,
            elf::DT_GNU_HASH => GNU_HASH_REGION,
            elf::DT_SYMTAB => SYMTAB_REGION,
            _ => return false,
        };
        self.unbounded_patch_metadata.is_none()
            && self.structural_spans.iter().any(|&(lo, hi, r)| lo == address && lo < hi && r == region)
    }

    pub(crate) fn structural_region(&self, addr: u64, len: u64) -> Option<&'static str> {
        if let Some(reason) = self.unbounded_patch_metadata {
            return Some(reason);
        }
        let Some(end) = addr.checked_add(len) else {
            return Some("address overflow");
        };
        for &(lo, hi, region) in &self.structural_spans {
            if addr < hi && lo < end {
                return Some(region);
            }
        }
        if self.relocation_spans.iter().any(|&(lo, hi)| addr < hi && lo < end) {
            return Some("ELF dynamic relocation slot");
        }
        if self.unverified_ranges.iter().any(|&(lo, hi)| addr < hi && lo < end) {
            return Some("ELF unverified loader range");
        }
        None
    }

    pub(crate) fn overlaps_synthetic_import(&self, addr: u64, len: u64) -> bool {
        let Some(end) = addr.checked_add(len) else { return true };
        self.import_words.keys().any(|&slot| addr < slot.saturating_add(8) && slot < end)
    }

    pub(crate) fn clone_with_patches(&self, edits: &[(u64, &[u8])], effective_digest: String) -> Self {
        let mut memory = self.memory.clone();
        let mut raw_spans: Vec<(u64, u64)> = Vec::with_capacity(edits.len());
        for &(addr, bytes) in edits {
            let i = memory.partition_point(|(at, _)| at.0 <= addr) - 1;
            let (VAddr(seg_start), seg_bytes) = &mut memory[i];
            let off = (addr - *seg_start) as usize;
            seg_bytes[off..off + bytes.len()].copy_from_slice(bytes);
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
            pie: self.pie,
            entry: self.entry,
            memory,
            file_backed: self.file_backed.clone(),
            data_ranges: self.data_ranges.clone(),
            sections: self.sections.clone(),
            code: self.code.clone(),
            executable_segments: self.executable_segments.clone(),
            readonly: self.readonly.clone(),
            eval_readonly: self.eval_readonly.clone(),
            eval_relro: self.eval_relro,
            static_relro: self.static_relro,
            initial_data: self.initial_data.clone(),
            writable_segments: self.writable_segments.clone(),
            relocation_spans: self.relocation_spans.clone(),
            unverified_ranges: self.unverified_ranges.clone(),
            functions: self.functions.clone(),
            function_aliases: self.function_aliases.clone(),
            unwind: self.unwind.clone(),
            constructors: self.constructors.clone(),
            entry_coverage: self.entry_coverage,
            imports: self.imports.clone(),
            import_words: self.import_words.clone(),
            rtti_import_vptrs: self.rtti_import_vptrs.clone(),
            exports: self.exports.clone(),
            objects: self.objects.clone(),
            relocated: self.relocated,
            unresolved: self.unresolved,
            structural_spans: self.structural_spans.clone(),
            unbounded_patch_metadata: self.unbounded_patch_metadata,
            patch_spans,
        }
    }

    /// The bytes loaded at `at` to the end of their segment.
    pub fn bytes(&self, at: u64) -> Option<&[u8]> {
        let (VAddr(start), data) = self.memory.iter().rev().find(|(start, _)| start.0 <= at)?;
        data.get(usize::try_from(at - start).ok()?..).filter(|rest| !rest.is_empty())
    }

    fn word(&self, at: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(at)?.get(..8)?.try_into().ok()?))
    }

    fn symbols(&mut self, file: &ElfFile64<'_, LittleEndian>) -> Result<(), String> {
        let mut objects = BTreeMap::new();
        for symbol in file.symbols().chain(file.dynamic_symbols()) {
            if symbol.is_undefined() || symbol.section_index().is_none() { continue; }
            let name = symbol.name().map_err(|e| format!("symbol name: {e}"))?;
            if name.is_empty() { continue; }
            let at = self.base.wrapping_add(symbol.address());
            match symbol.kind() {
                SymbolKind::Text if self.code_end(at).is_some() => {
                    let entry = Address { context: LONG, pc: at };
                    let primary = std::sync::Arc::make_mut(&mut self.functions).entry(entry).or_insert_with(|| (name.to_owned(), symbol.size()));
                    if primary.0 != name { self.function_aliases.insert((name.to_owned(), entry)); }
                }
                SymbolKind::Data if symbol.size() != 0 => {
                    objects.entry((at, symbol.size())).or_insert_with(|| name.to_owned());
                }
                SymbolKind::Unknown | SymbolKind::Text | SymbolKind::Data | SymbolKind::Section | SymbolKind::File
                    | SymbolKind::Label | SymbolKind::Tls | _ => {}
            }
        }
        // Functions other objects may bind to: defined dynamic symbols in
        // code. A name defined at two addresses (two symbol versions) keeps
        // no address: an import by that name does not say which it binds, so
        // it binds neither, nor to another library's function of that name.
        for symbol in file.dynamic_symbols() {
            if symbol.is_undefined() || symbol.scope() != SymbolScope::Dynamic || symbol.kind() != SymbolKind::Text { continue; }
            let name = symbol.name().map_err(|e| format!("symbol name: {e}"))?;
            let at = self.base.wrapping_add(symbol.address());
            if !name.is_empty() && self.code_end(at).is_some() {
                let entry = self.exports.entry(name.to_owned()).or_insert(Some(at));
                if *entry != Some(at) {
                    *entry = None;
                }
            }
        }
        self.objects = objects.into_iter().map(|((base, size), name)| crate::DataSymbol { base, size, name, import: false })
            .chain(self.imports.iter().map(|(&base, name)| crate::DataSymbol { base, size: 0, name: name.clone(), import: true }))
            .collect();
        Ok(())
    }

    pub fn imported_typeinfo_vptr(&self, slot: u64, value: u64) -> bool {
        self.rtti_import_vptrs.get(&slot) == Some(&value)
    }

    /// The loaded image's own addresses: from its first segment to the end of its last.
    pub fn image(&self) -> (u64, u64) {
        let start = self.memory.iter().map(|(start, _)| start.0).min().unwrap_or(self.base);
        let end = self.memory.iter().map(|(VAddr(start), data)| start + data.len() as u64).max().unwrap_or(start);
        (start, end)
    }

    /// End of the decodable span holding `at`.
    pub fn code_end(&self, at: u64) -> Option<u64> {
        let i = self.code.partition_point(|&(start, ..)| start <= VAddr(at)).checked_sub(1)?;
        let (_, VAddr(end), _) = self.code[i];
        (at < end).then_some(end)
    }

    pub fn linkage_stub(&self, pc: u64) -> bool {
        self.sections.partition_point(|s| s.0 <= pc).checked_sub(1).is_some_and(|i| {
            let (_, end, name) = &self.sections[i];
            pc < *end && matches!(name.as_str(), ".plt" | ".plt.sec" | ".plt.got")
        })
    }

    pub fn synthetic_import(&self, address: u64) -> bool {
        self.imports.range(..=address).next_back().is_some_and(|(&start, _)| address - start < IMPORT_STRIDE)
    }

    /// Lift the instruction at `at`, no further than `limit` (exclusive) when given.
    pub fn decode(&self, at: Address, limit: Option<u64>, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        if at.context != LONG { return Ok(None); }
        let Some(end) = self.code_end(at.pc) else { return Ok(None) };
        let end = limit.map_or(end, |limit| limit.min(end));
        let Some(bytes) = self.bytes(at.pc).and_then(|rest| rest.get(..usize::try_from(end.checked_sub(at.pc)?).ok()?)) else {
            return Ok(None);
        };
        if bytes.is_empty() { return Ok(None); }
        lifter.lift(Window { address: at, bytes }).map(Some)
    }

    /// The immutable spans with their loaded bytes.
    /// Each piece stays within one segment and crosses no section boundary.
    pub(crate) fn readonly(&self, purpose: ReadonlyPurpose) -> Vec<(u64, &[u8])> {
        self.memory_spans(match purpose {
            ReadonlyPurpose::StaticDispatch => &self.readonly,
            ReadonlyPurpose::EvalNumeric => &self.eval_readonly,
        })
    }

    /// Numeric spans are a subset of eval_readonly, which already excludes
    /// every unverified hole. A project may have excluded the rest, too.
    pub fn includes_eval_relro(&self, admitted: &[(u64, &[u8])]) -> bool {
        self.eval_relro.is_some_and(|(lo, hi)| {
            let next = admitted.partition_point(|&(base, bytes)| base + bytes.len() as u64 <= lo);
            admitted.get(next).is_some_and(|&(base, _)| base < hi)
        })
    }

    /// Both views borrow the same loaded memory; their boundaries completely
    /// determine whether a second mapping and digest are needed.
    pub fn split_readonly(&self) -> bool { self.readonly != self.eval_readonly }


    /// A split image must have an independently verified data region.
    /// Executable bytes, padding and fragments of the import-bearing region
    /// alone are not a positive loader witness for numeric tables.
    pub(crate) fn admits_numeric(&self, code: &[ir_analysis::project::CodeRange], concrete: &[(u64, &[u8])]) -> bool {
        if concrete.is_empty() || code.iter().any(|r| self.overlaps_unverified_bytes(r.start, (r.end-r.start) as usize)) {
            return false;
        }
        if !self.split_readonly() { return true; }
        self.data_ranges.iter().any(|&(lo, hi)| {
            let i = concrete.partition_point(|&(base, _)| base <= lo);
            i != 0 && hi - concrete[i-1].0 <= concrete[i-1].1.len() as u64
        })
    }

    pub fn executable_bytes(&self) -> impl Iterator<Item = (u64, &[u8])> + '_ {
        self.memory.iter().filter(|(start, _)| self.executable_segments.binary_search(start).is_ok())
            .map(|(start, bytes)| (start.0, bytes.as_slice()))
    }

    pub fn initial_data_spans(&self) -> Vec<(u64, &[u8])> {
        self.memory_spans(&self.initial_data)
    }

    pub fn has_initial_data(&self, address: u64, len: usize) -> bool {
        self.initial_data.get(self.initial_data.partition_point(|&(_, end)| end <= address))
            .is_some_and(|&(start, end)| start <= address && address.checked_add(len as u64).is_some_and(|past| past <= end))
    }

    /// A table cannot be extended across another section or relocated word.
    pub fn table_data_range(&self, base: u64, stop_at_relocation: bool) -> Option<(u64, u64)> {
        if self.code_end(base).is_some() { return None; }
        let section = self.sections.partition_point(|&(start, ..)| start <= base).checked_sub(1)?;
        let (start, end, _) = self.sections[section];
        if base >= end { return None; }
        let end = self.sections.get(section + 1).map_or(end, |s| end.min(s.0));
        if !stop_at_relocation { return Some((start, end)); }
        let relocation = self.relocation_spans.partition_point(|&(_, past)| past <= base);
        Some((start, self.relocation_spans.get(relocation).map_or(end, |&(at, _)| end.min(at))))
    }

    pub fn local_instruction_starts(&self, entry: Address) -> Option<Vec<u64>> {
        use std::ops::Bound::{Excluded, Unbounded};
        const MAX_CODE_BYTES: u64 = 64 * 1024;
        if entry.context != LONG { return None; }
        let len = self.unwind.get(&entry.pc).copied().filter(|&len| len != 0).or_else(|| self.extent(entry))?;
        let section = self.sections.partition_point(|&(start, ..)| start <= entry.pc).checked_sub(1)?;
        let mut end = entry.pc.checked_add(len.min(MAX_CODE_BYTES))?
            .min(self.code_end(entry.pc)?).min(self.sections[section].1);
        if let Some((&next, _)) = self.unwind.range((Excluded(entry.pc), Unbounded)).next() { end = end.min(next); }
        if let Some((&next, _)) = self.functions.range((Excluded(entry), Unbounded)).next() { end = end.min(next.pc); }
        let bytes = self.bytes(entry.pc)?.get(..usize::try_from(end.checked_sub(entry.pc)?).ok()?)?;
        Some(arch_x86::instruction_starts(bytes, entry.pc).collect())
    }

    fn memory_spans(&self, spans: &[(u64, u64)]) -> Vec<(u64, &[u8])> {
        spans.iter().flat_map(|&(start, end)| self.memory.iter().filter_map(move |(VAddr(at), data)| {
            let (low, high) = (start.max(*at), end.min(at + data.len() as u64));
            (low < high).then(|| (low, &data[(low - at) as usize..(high - at) as usize]))
        })).collect()
    }

    pub fn data_ranges(&self) -> &[(u64, u64)] { &self.data_ranges }

    pub(crate) fn image_spans(&self, scope: crate::SpanScope) -> Vec<crate::ImageSpan<'_>> {
        let subtract = |(mut start, end): (u64, u64), holes: &[(u64, u64)]| {
            let mut kept = Vec::new();
            let first = holes.partition_point(|&(_, hi)| hi <= start);
            for &(lo, hi) in &holes[first..] {
                if lo >= end { break; }
                if lo > start { kept.push((start, lo)); }
                start = start.max(hi);
            }
            if start < end { kept.push((start, end)); }
            kept
        };
        fn push_split<'a>(
            out: &mut Vec<crate::ImageSpan<'a>>,
            sections: &'a [(u64, u64, String)],
            code: &[(VAddr, VAddr, FileOffset)],
            base: u64,
            bytes: &'a [u8],
            immutable: bool,
            note: Option<&'static str>,
        ) {
            let is_exec = |start: u64, end: u64| {
                code.iter().any(|&(VAddr(lo), VAddr(hi), _)| lo < end && start < hi)
            };
            let mut cursor = base;
            let limit = base + bytes.len() as u64;
            while cursor < limit {
                let sec = sections.iter().find(|(s, e, _)| *s <= cursor && cursor < *e);
                let (seg_end, name) = match sec {
                    Some((_, e, name)) => ((*e).min(limit), name.as_str()),
                    None => {
                        let next = sections.partition_point(|(s, _, _)| *s <= cursor);
                        let e = sections.get(next).map_or(limit, |s| s.0.min(limit));
                        (e, "PT_LOAD")
                    }
                };
                if seg_end <= cursor { break; }
                let slice = &bytes[(cursor - base) as usize..(seg_end - base) as usize];
                out.push(crate::ImageSpan {
                    start: cursor,
                    end: seg_end,
                    name,
                    bytes: slice,
                    immutable,
                    initial_only: !immutable,
                    executable: is_exec(cursor, seg_end),
                    excluded_note: note,
                });
                cursor = seg_end;
            }
        }
        let mut out = Vec::new();
        match scope {
            crate::SpanScope::ConcreteReadonly => {
                let note = (!self.unverified_ranges.is_empty()).then_some("unverified/relocated bytes excluded");
                for (start, bytes) in self.memory_spans(&self.eval_readonly) {
                    if !bytes.is_empty() {
                        push_split(&mut out, &self.sections, &self.code, start, bytes, true, note);
                    }
                }
            }
            crate::SpanScope::InitialMapped => {
                for (VAddr(seg_start), data) in &self.memory {
                    let seg_end = seg_start + data.len() as u64;
                    let unverified_note = self.unverified_ranges.iter()
                        .any(|&(lo, hi)| lo < seg_end && *seg_start < hi)
                        .then_some("unverified/relocated bytes excluded");
                    for (lo, hi) in subtract((*seg_start, seg_end), &self.unverified_ranges) {
                        let slice = &data[(lo - seg_start) as usize..(hi - seg_start) as usize];
                        if slice.is_empty() { continue; }
                        let immutable = self.immutable_bytes(lo, slice.len());
                        if immutable {
                            push_split(&mut out, &self.sections, &self.code, lo, slice, true, unverified_note);
                        } else {
                            // Sub-split around concrete readonly extents so immutable ranges keep their label.
                            let mut cursor = lo;
                            let first = self.eval_readonly.partition_point(|&(_, e)| e <= cursor);
                            for &(ro_lo, ro_hi) in &self.eval_readonly[first..] {
                                if ro_lo >= hi { break; }
                                let r0 = ro_lo.max(cursor);
                                let r1 = ro_hi.min(hi);
                                if r0 > cursor {
                                    push_split(&mut out, &self.sections, &self.code, cursor, &data[(cursor - seg_start) as usize..(r0 - seg_start) as usize], false, unverified_note);
                                }
                                if r1 > r0 {
                                    push_split(&mut out, &self.sections, &self.code, r0, &data[(r0 - seg_start) as usize..(r1 - seg_start) as usize], true, unverified_note);
                                }
                                cursor = r1;
                            }
                            if cursor < hi {
                                push_split(&mut out, &self.sections, &self.code, cursor, &data[(cursor - seg_start) as usize..(hi - seg_start) as usize], false, unverified_note);
                            }
                        }
                    }
                }
            }
        }
        out
    }

    pub fn byte_span(&self, address: u64) -> Option<crate::Span<'_>> {
        let i = self.memory.partition_point(|(start, _)| *start <= VAddr(address)).checked_sub(1)?;
        let (VAddr(segment), bytes) = &self.memory[i];
        let segment_end = *segment + bytes.len() as u64;
        let bytes = bytes.get(usize::try_from(address - *segment).ok()?..).filter(|bytes| !bytes.is_empty())?;
        let section = self.sections.iter().find(|(start, end, _)| *start <= address && address < *end);
        let (start, end, name) = section.map_or_else(|| {
            let next = self.sections.partition_point(|(start, _, _)| *start <= address);
            let end = self.sections.get(next).map_or(segment_end, |s| s.0.min(segment_end));
            (*segment, end, "PT_LOAD")
        }, |(start, end, name)| ((*start).max(*segment), (*end).min(segment_end), name.as_str()));
        Some(crate::Span { name, start, end, bytes: &bytes[..(end - address) as usize] })
    }

    pub fn relocation_spans(&self) -> &[(u64, u64)] {
        &self.relocation_spans
    }

    pub fn overlaps_unverified_bytes(&self, address: u64, len: usize) -> bool {
        address.checked_add(len as u64).is_none_or(|end|
            self.unverified_ranges.get(self.unverified_ranges.partition_point(|&(_, end)| end <= address))
                .is_some_and(|&(start, _)| start < end))
    }

    pub(crate) fn concrete_prefix(&self, address: u64, len: usize) -> Option<usize> {
        let end = address.checked_add(len as u64)?;
        let past = self.unverified_ranges.partition_point(|&(_, hi)| hi <= address);
        match self.unverified_ranges.get(past) {
            Some(&(lo, _)) if lo <= address => None,
            Some(&(lo, _)) if lo < end => Some((lo - address) as usize),
            _ => Some(len),
        }
    }

    pub fn immutable_bytes(&self, address: u64, len: usize) -> bool {
        self.eval_readonly.partition_point(|&(start, _)| start <= address).checked_sub(1)
            .is_some_and(|i| address.checked_add(len as u64).is_some_and(|end| end <= self.eval_readonly[i].1))
    }

    pub fn writable_ram_region(&self, address: u64) -> Option<&'static str> {
        self.writable_segments.partition_point(|&(s, _)| s <= address).checked_sub(1)
            .filter(|&i| address < self.writable_segments[i].1)
            .map(|_| "writable_section")
    }

    /// File offset and length of each decodable span.
    pub fn mappings(&self) -> Vec<crate::ImageMapping> {
        self.code.iter().map(|&(VAddr(start), VAddr(end), FileOffset(file_offset))| crate::ImageMapping {
            guest: Address { context: LONG, pc: start }, file_offset, len: end - start,
        }).collect()
    }

    /// The extent a symbol or the unwind table gives the function at `entry`.
    pub fn extent(&self, entry: Address) -> Option<u64> {
        self.functions.get(&entry).map(|&(_, size)| size).filter(|&size| size != 0)
            .or_else(|| self.unwind.get(&entry.pc).copied().filter(|&length| length != 0))
    }

    /// Decode extent for `entry`. Matches [`Self::extent`] verbatim on unpatched
    /// images; on patched images, extends through contiguous patch spans that
    /// overlap `[entry, entry + extent)` into trailing mapped code padding without
    /// crossing the executable mapping end or the next distinct function start.
    pub fn decode_extent(&self, entry: Address) -> Option<u64> {
        let base_len = self.extent(entry)?;
        if self.patch_spans.is_empty() {
            return Some(base_len);
        }
        let base_end = entry.pc.saturating_add(base_len);
        let mut end = base_end;
        let mut anchored = false;
        for &(lo, hi) in &self.patch_spans {
            if lo >= entry.pc && (lo < end || (anchored && lo == end)) && hi >= end {
                anchored = true;
                end = hi;
            }
        }
        if end == base_end {
            return Some(base_len);
        }
        let Some(code_limit) = self.code_end(entry.pc) else {
            return Some(base_len);
        };
        let next_fn = self
            .functions
            .keys()
            .filter(|a| a.context == entry.context && a.pc > entry.pc)
            .map(|a| a.pc)
            .chain(self.unwind.keys().copied().filter(|&pc| entry.context == LONG && pc > entry.pc))
            .min();
        let limit = next_fn.map_or(code_limit, |next| code_limit.min(next));
        Some(end.min(limit).max(base_end) - entry.pc)
    }

    pub fn decode_ranges(&self) -> Vec<ir_analysis::project::CodeRange> {
        self.code.iter().map(|&(VAddr(start), VAddr(end), _)| ir_analysis::project::CodeRange { context: LONG.0, start, end }).collect()
    }

    pub fn decode_scopes(&self) -> Vec<(ir_analysis::Pc, u64, u64)> {
        self.functions.keys().copied().chain(self.unwind.keys().map(|&pc| Address { context: LONG, pc }))
            .filter_map(|entry| Some((entry.into(), entry.pc, entry.pc.saturating_add(self.extent(entry)?)))).collect()
    }

    pub const fn profile(&self) -> TargetProfile { TargetProfile::x86_64_elf() }

    /// The analysis mapping before any runtime relocation is known.
    pub fn placement(&self) -> ImagePlacement {
        let spans = self.memory.iter().map(|(start, bytes)|
            ByteSpan::new(RuntimeVa(start.0), bytes.len() as u64).expect("validated segment extent")).collect();
        ImagePlacement::new(StaticVa(self.base), RuntimeVa(self.base), spans)
    }

    /// Locate the original file byte, excluding zero fill and unmapped gaps.
    pub fn file_offset_of(&self, addr: StaticVa) -> Option<FileOffset> {
        let i = self.file_backed.partition_point(|(span, _)| span.start() <= addr);
        let &(span, offset) = self.file_backed.get(i.checked_sub(1)?)?;
        static_to_file(span, offset, addr)
    }

    pub fn placement_model(&self) -> crate::Placement {
        crate::Placement::Elf { load_base: self.base, pie: self.pie, protected_relro: self.static_relro }
    }

    /// The executable's own contract, as an index header records it.
    pub fn origin(&self, assume_default_mxcsr: bool) -> String {
        let placement = if self.pie {
            format!("position-independent, loaded at base {:#x}", self.base)
        } else {
            "fixed addresses".into()
        };
        let imports = match (self.imports.keys().next(), self.imports.keys().next_back()) {
            (Some(first), Some(last)) => format!("; {} strong imports each bound to its own address in [{first:#x}, {:#x}]", self.imports.len(), last + IMPORT_STRIDE - 1),
            _ => String::new(),
        };
        let mxcsr = if assume_default_mxcsr {
            "; assumes default MXCSR controls at every modeled scalar SSE instruction \
             (exceptions masked, DAZ and FTZ off, reserved bits clear; MXCSR.RC and sticky flags remain dynamic)"
        } else { "" };
        let relro = if self.static_relro {
            "; assumes dynamic linker enforces PT_GNU_RELRO through the last full page (including loader-managed DSOs and lazy binding)"
        } else { "" };
        format!("Linux x86-64 ELF64 executable, {placement}: executable PT_LOAD bytes decodable; read-only PT_LOAD immutable{relro}; \
            {} dynamic relocations (relative ones, and symbol \
            ones whose symbol is defined or a strong import){imports}; {} relocations without one value (weak import, \
            IFUNC, TLS, copy) and PT_DYNAMIC bytes are not immutable; lazy PLTGOT resolver slots are mutable; \
            PLT slots are modeled as already bound; roots from function symbols, linkage stubs named after their slot's \
            symbol, the entry point, init/fini arrays and unwind-table function starts; assumes 48-bit canonical \
            dynamic data spans and near control targets{mxcsr}",
            self.relocated, self.unresolved)
    }

    /// Function starts and lengths from the binary search table of the
    /// unwind header of `len` bytes at `at`. An entry whose description cannot be read
    /// still gives its start, with no length.
    fn unwind_table(&mut self, at: u64, len: u64) -> BTreeMap<u64, u64> {
        let mut table = BTreeMap::new();
        let has_eh_section = self.structural_spans.iter().any(|&(_, _, r)| r == "ELF unwind frame table");
        let guard_fallback = |this: &mut Self, ptr: u64| {
            if has_eh_section { return; }
            this.unbounded_patch_metadata = Some("ELF unwind frame table");
            if let Some((VAddr(seg_start), seg)) = this.memory.iter().rev().find(|(start, _)| start.0 <= ptr) {
                let seg_end = seg_start.saturating_add(seg.len() as u64);
                this.structural_spans.push((ptr, seg_end, "ELF unwind frame table"));
            }
        };
        let Some(header) = self.bytes(at).and_then(|bytes| bytes.get(..usize::try_from(len).ok()?)) else {
            guard_fallback(self, at);
            return table;
        };
        let (Some(&1), Some(&pointer), Some(&count_enc), Some(&entries)) = (header.first(), header.get(1), header.get(2), header.get(3)) else {
            guard_fallback(self, at);
            return table;
        };
        let mut reader = Encoded { data: header, origin: at, data_base: at, pos: 4 };
        let eh_frame_ptr = if pointer == 0xff {
            None
        } else {
            let Some(ptr) = reader.read(pointer) else {
                guard_fallback(self, at);
                return table;
            };
            Some(ptr)
        };
        if count_enc == 0xff || entries == 0xff {
            guard_fallback(self, eh_frame_ptr.unwrap_or(at));
            return table;
        }
        let Some(count) = reader.read(count_enc) else {
            guard_fallback(self, eh_frame_ptr.unwrap_or(at));
            return table;
        };
        let mut spans = Vec::new();
        let mut complete = count <= (1 << 20);
        for _ in 0..count.min(1 << 20) {
            let (Some(start), Some(entry)) = (reader.read(entries), reader.read(entries)) else {
                complete = false;
                break;
            };
            // A non-code function start cannot seed a root, but its frame
            // records still occupy bytes. A partial length prefix is not a bound.
            let fde = self.fde_length_and_spans(entry);
            complete &= fde.len.is_some();
            if let Some(s) = fde.fde_span { spans.push(s); }
            if let Some(s) = fde.cie_span { spans.push(s); }
            if self.code_end(start).is_some() {
                table.insert(start, fde.len.unwrap_or(0));
            }
        }
        for (lo, hi) in spans {
            self.structural_spans.push((lo, hi, "ELF unwind FDE/CIE record"));
        }
        if !complete && !has_eh_section {
            // A malformed or extended record can point outside the segment
            // containing eh_frame_ptr. A segment-tail fence is insufficient.
            self.unbounded_patch_metadata = Some("ELF unwind frame table");
        }
        table
    }

    /// The address range length and consumed byte spans of the unwind entry at `at`.
    fn fde_length_and_spans(&self, at: u64) -> FdeInfo {
        let none = FdeInfo { len: None, fde_span: None, cie_span: None };
        let Some(fde) = self.bytes(at) else { return none };
        let Some(Ok(len_bytes)) = fde.get(..4).map(<[u8; 4]>::try_from) else { return none };
        let length = u32::from_le_bytes(len_bytes);
        if length == 0 || length == u32::MAX {
            return FdeInfo { len: None, fde_span: Some((at, at.saturating_add(4))), cie_span: None };
        }
        let fde_total = 4u64.saturating_add(u64::from(length));
        let fde_span = Some((at, at.saturating_add(fde_total)));
        let Some(fde) = fde.get(..4 + length as usize) else {
            return FdeInfo { len: None, fde_span, cie_span: None };
        };
        let Some(Ok(cie_bytes)) = fde.get(4..8).map(<[u8; 4]>::try_from) else {
            return FdeInfo { len: None, fde_span, cie_span: None };
        };
        let cie_offset = u32::from_le_bytes(cie_bytes);
        let Some(cie) = (at + 4).checked_sub(u64::from(cie_offset)).filter(|_| cie_offset != 0) else {
            return FdeInfo { len: None, fde_span, cie_span: None };
        };
        let (encoding, cie_span) = self.cie_encoding_and_span(cie);
        let Some(encoding) = encoding else {
            return FdeInfo { len: None, fde_span, cie_span };
        };
        let mut reader = Encoded { data: fde, origin: at, data_base: 0, pos: 8 };
        let len = reader.read(encoding).and_then(|_| reader.read(encoding & 0x0f));
        FdeInfo { len, fde_span, cie_span }
    }

    /// The pointer encoding and byte span a CIE gives its entries' address range.
    fn cie_encoding_and_span(&self, at: u64) -> (Option<u8>, Option<(u64, u64)>) {
        let Some(cie) = self.bytes(at) else { return (None, None) };
        let Some(Ok(len_bytes)) = cie.get(..4).map(<[u8; 4]>::try_from) else { return (None, None) };
        let length = u32::from_le_bytes(len_bytes);
        if length == 0 || length == u32::MAX {
            return (None, Some((at, at.saturating_add(4))));
        }
        let cie_span = Some((at, at.saturating_add(4).saturating_add(u64::from(length))));
        if cie.get(4..8).and_then(|b| <[u8; 4]>::try_from(b).ok()).is_none_or(|b| u32::from_le_bytes(b) != 0) {
            return (None, cie_span);
        }
        let Some(cie) = cie.get(..4 + length as usize) else { return (None, cie_span) };
        let Some(&version) = cie.get(8) else { return (None, cie_span) };
        let Some(aug_pos) = cie.get(9..).and_then(|s| s.iter().position(|&b| b == 0)) else { return (None, cie_span) };
        let augmentation_end = 9 + aug_pos;
        let Some(augmentation) = cie.get(9..augmentation_end) else { return (None, cie_span) };
        let mut reader = Encoded { data: cie, origin: at, data_base: 0, pos: augmentation_end + 1 };
        if reader.uleb().is_none() || reader.sleb().is_none() { return (None, cie_span); }
        if version == 1 { reader.pos += 1; } else if reader.uleb().is_none() { return (None, cie_span); }
        let Some((b'z', rest)) = augmentation.split_first() else {
            return (augmentation.is_empty().then_some(0), cie_span);
        };
        if reader.uleb().is_none() { return (None, cie_span); }
        for &c in rest {
            match c {
                b'R' => return (reader.byte(), cie_span),
                b'P' => {
                    let Some(encoding) = reader.byte() else { return (None, cie_span) };
                    if reader.read(encoding).is_none() { return (None, cie_span); }
                }
                b'L' => { if reader.byte().is_none() { return (None, cie_span); } }
                b'S' | b'B' => {}
                _ => return (None, cie_span),
            }
        }
        (Some(0), cie_span)
    }
}

/// The immutable spans: `spans` merged, without the `holes`.
fn immutable(mut spans: Vec<(u64, u64)>, holes: &[(u64, u64)]) -> Vec<(u64, u64)> {
    spans.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for (start, end) in spans {
        match merged.last_mut() {
            Some(last) if start <= last.1 => last.1 = last.1.max(end),
            _ => merged.push((start, end)),
        }
    }
    let mut holes = holes.to_vec();
    holes.sort_unstable();
    let mut result = Vec::new();
    for (mut start, end) in merged {
        for &(hole, hole_end) in &holes {
            if hole >= end || hole_end <= start { continue; }
            if hole > start { result.push((start, hole)); }
            start = start.max(hole_end);
        }
        if start < end { result.push((start, end)); }
    }
    result
}

/// Reads DWARF exception-handling pointer encodings from `data`, which is
/// loaded at `origin`.
struct Encoded<'a> {
    data: &'a [u8],
    origin: u64,
    data_base: u64,
    pos: usize,
}

impl Encoded<'_> {
    fn byte(&mut self) -> Option<u8> {
        let byte = *self.data.get(self.pos)?;
        self.pos += 1;
        Some(byte)
    }

    fn fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        let bytes = self.data.get(self.pos..self.pos.checked_add(N)?)?.try_into().ok()?;
        self.pos += N;
        Some(bytes)
    }

    fn uleb(&mut self) -> Option<u64> {
        let mut value = 0u64;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            if shift == 63 && byte > 1 { return None; }
            value |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 { return Some(value); }
        }
        None
    }

    fn sleb(&mut self) -> Option<i64> {
        let mut value = 0i64;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            // Only the sign bit fits in byte ten; all higher bits must replicate it.
            if shift == 63 && !matches!(byte, 0 | 0x7f) { return None; }
            value |= i64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                if shift < 63 && byte & 0x40 != 0 { value |= -1i64 << (shift + 7); }
                return Some(value);
            }
        }
        None
    }

    /// One pointer in `encoding`: absolute, relative to its own address,
    /// or relative to the data base. `None` for an omitted, indirect or
    /// unknown form.
    fn read(&mut self, encoding: u8) -> Option<u64> {
        if encoding == 0xff || encoding & 0x80 != 0 { return None; }
        let field = self.origin.wrapping_add(self.pos as u64);
        let value = match encoding & 0x0f {
            0x00 | 0x04 => u64::from_le_bytes(self.fixed()?),
            0x01 => self.uleb()?,
            0x02 => u64::from(u16::from_le_bytes(self.fixed()?)),
            0x03 => u64::from(u32::from_le_bytes(self.fixed()?)),
            0x09 => self.sleb()? as u64,
            0x0a => i64::from(i16::from_le_bytes(self.fixed()?)) as u64,
            0x0b => i64::from(i32::from_le_bytes(self.fixed()?)) as u64,
            0x0c => u64::from_le_bytes(self.fixed()?),
            _ => return None,
        };
        let base = match encoding & 0x70 {
            0x00 => 0,
            0x10 => field,
            0x30 => self.data_base,
            _ => return None,
        };
        Some(base.wrapping_add(value))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    const BASE: u64 = 0x1_0000;

    #[test]
    fn snapshot_binding_does_not_run_on_invalid_elf_headers() {
        let error = Executable::load_bound(b"not an ELF", None, false, Some(&mut |_| panic!("binding before header validation")))
            .err().expect("invalid ELF");
        assert!(error.contains("not a little-endian ELF64 executable"), "{error}");
    }

    /// One position-independent segment at `BASE` holding `words` at link
    /// offsets, with its dynamic table at link offset 0x100.
    fn image(words: &[(u64, u64)], bytes: &[(u64, &[u8])]) -> Executable {
        let mut data = vec![0; 0x1000];
        for &(at, word) in words { data[at as usize..at as usize + 8].copy_from_slice(&word.to_le_bytes()); }
        for &(at, raw) in bytes { data[at as usize..at as usize + raw.len()].copy_from_slice(raw); }
        Executable {
            digest: String::new(), base: BASE, pie: true, entry: Address { context: LONG, pc: BASE },
            memory: vec![(VAddr(BASE), data)], file_backed: Vec::new(), data_ranges: vec![(BASE, BASE + 0x1000)], sections: Vec::new(),
            code: Vec::new(), readonly: Vec::new(), functions: Default::default(),
            executable_segments: Vec::new(),
            function_aliases: BTreeSet::new(),
            initial_data: Vec::new(),
            writable_segments: Vec::new(),
            eval_readonly: Vec::new(),
            eval_relro: None,
            static_relro: false,
            relocation_spans: Vec::new(),
            unverified_ranges: Vec::new(),
            unwind: BTreeMap::new(), constructors: BTreeSet::new(), imports: BTreeMap::new(), exports: BTreeMap::new(), objects: Default::default(),
            entry_coverage: false,
            relocated: 0, unresolved: 0,
            import_words: BTreeMap::new(),
            rtti_import_vptrs: BTreeMap::new(),
            structural_spans: Vec::new(),
            unbounded_patch_metadata: None,
            patch_spans: Vec::new(),
        }
    }

    #[test]
    fn preview_padding_stops_before_the_next_section() {
        let mut loaded = image(&[], &[]);
        loaded.sections.push((BASE + 0x200, BASE + 0x220, ".rodata".into()));
        let gap = loaded.byte_span(BASE + 0x1ff).expect("padding span");
        assert_eq!((gap.name, gap.end, gap.bytes.len()), ("PT_LOAD", BASE + 0x200, 1));
        let data = loaded.byte_span(BASE + 0x200).expect("section span");
        assert_eq!((data.name, data.bytes.len()), (".rodata", 0x20));
    }

    #[test]
    fn unchecked_table_boundaries_include_section_edges_and_overlapping_relocations() {
        let mut loaded = image(&[], &[]);
        loaded.sections.extend([(BASE + 0x200, BASE + 0x218, ".rodata".into()),
            (BASE + 0x218, BASE + 0x240, ".eh_frame_hdr".into())]);
        assert_eq!(loaded.table_data_range(BASE + 0x200, true), Some((BASE + 0x200, BASE + 0x218)));
        loaded.relocation_spans.push((BASE + 0x208, BASE + 0x210));
        assert_eq!(loaded.table_data_range(BASE + 0x200, false), Some((BASE + 0x200, BASE + 0x218)));
        assert_eq!(loaded.table_data_range(BASE + 0x200, true), Some((BASE + 0x200, BASE + 0x208)));
        assert_eq!(loaded.table_data_range(BASE + 0x20c, true), Some((BASE + 0x200, BASE + 0x208)));
    }

    pub(crate) fn tags(entries: &[(elf::DynamicTag, u64)]) -> Vec<(u64, u64)> {
        entries.iter().enumerate().flat_map(|(n, &(tag, value))| [(0x100 + 16 * n as u64, tag.0 as u64), (0x108 + 16 * n as u64, value)]).collect()
    }

    pub(crate) fn relro_elf(interpreter: bool, words: &[(u64, u64)]) -> Vec<u8> {
        let mut bytes = vec![0; 0x1000];
        bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        bytes[16..18].copy_from_slice(&elf::ET_DYN.0.to_le_bytes());
        bytes[18..20].copy_from_slice(&elf::EM_X86_64.0.to_le_bytes());
        bytes[20..24].copy_from_slice(&1u32.to_le_bytes());
        bytes[24..32].copy_from_slice(&0x500u64.to_le_bytes()); // nonzero entry, not a DSO
        let phoff = 0x700;
        bytes[32..40].copy_from_slice(&(phoff as u64).to_le_bytes());
        bytes[52..54].copy_from_slice(&64u16.to_le_bytes());
        bytes[54..56].copy_from_slice(&56u16.to_le_bytes());
        bytes[56..58].copy_from_slice(&(3 + u16::from(interpreter)).to_le_bytes());
        let headers = [
            (elf::PT_LOAD, 6u32, 0u64, 0x1100u64),
            (elf::PT_DYNAMIC, 6, 0x100, 0x100),
            (elf::PT_GNU_RELRO, 4, 0x300, 0xe00),
            (elf::PT_INTERP, 4, 0x680, 4),
        ];
        for (i, (kind, flags, offset, size)) in headers.into_iter().enumerate() {
            let ph = phoff + i * 56;
            bytes[ph..ph + 4].copy_from_slice(&kind.0.to_le_bytes());
            bytes[ph + 4..ph + 8].copy_from_slice(&flags.to_le_bytes());
            let filesz = size.min(bytes.len() as u64 - offset);
            for (field, value) in [(8, offset), (16, offset), (32, filesz), (40, size), (48, 1)] {
                bytes[ph + field..ph + field + 8].copy_from_slice(&value.to_le_bytes());
            }
        }
        bytes[0x680..0x684].copy_from_slice(b"/ld\0");
        for &(at, word) in words {
            bytes[at as usize..at as usize + 8].copy_from_slice(&word.to_le_bytes());
        }
        bytes
    }

    #[test]
    fn target_coordinates_exclude_elf_zero_fill_and_unmapped_bytes_from_file() -> Result<(), String> {
        let loaded = Executable::load(&relro_elf(false, &[]), Some(BASE))?;
        assert_eq!(loaded.placement().static_to_rva(StaticVa(BASE)), Some(arch_common::Rva(0)));
        assert_eq!(loaded.file_offset_of(StaticVa(BASE - 1)), None);
        assert_eq!(loaded.file_offset_of(StaticVa(BASE + 0xfff)), Some(FileOffset(0xfff)));
        assert_eq!(loaded.file_offset_of(StaticVa(BASE + 0x1000)), None);
        assert_eq!(loaded.placement().classify(RuntimeVa(BASE + 0x10ff)), arch_common::MappedAddress::Static(StaticVa(BASE + 0x10ff)));
        assert_eq!(loaded.placement().classify(RuntimeVa(BASE + 0x1100)), arch_common::MappedAddress::External(RuntimeVa(BASE + 0x1100)));
        Ok(())
    }

    #[test]
    fn sectionless_dynamic_callbacks_are_loader_roots() -> Result<(),String> {
        let words = tags(&[(elf::DT_INIT,0x500),(elf::DT_FINI,0x580),(elf::DT_PREINIT_ARRAY,0x600),(elf::DT_PREINIT_ARRAYSZ,8)]);
        let mut bytes = relro_elf(false,&words);
        bytes[0x704..0x708].copy_from_slice(&5u32.to_le_bytes());
        bytes[0x600..0x608].copy_from_slice(&(BASE+0x550).to_le_bytes());
        let loaded = Executable::load(&bytes,Some(BASE))?;
        assert_eq!(loaded.constructors,BTreeSet::from([BASE+0x500,BASE+0x550,BASE+0x580]));
        assert!(!loaded.entry_coverage);
        Ok(())
    }

    #[test]
    fn admitted_pie_selects_bound_base_and_keeps_resolver_slots_out_of_numeric() -> Result<(), Box<dyn std::error::Error>> {
        use crate::{ImageSource, PlacementRequest, admit};
        let raw = relro_elf(true, &tags(&[(elf::DT_PLTGOT, 0x320), (elf::DT_JMPREL, 0x600),
            (elf::DT_PLTRELSZ, 0), (elf::DT_BIND_NOW, 0)]));
        let digest = crate::hex_digest(image_sha1(&raw));
        let mut bind = |actual: &str| { assert_eq!(actual, digest); Ok(BASE) };
        let request = PlacementRequest::bound(None, true, Some(&mut bind));
        let image = admit(ImageSource::Elf(&raw), request, Default::default())?;
        assert_eq!(image.load_base(), BASE);
        assert_eq!(image.digest(), digest);
        let contains = |spans: &[(u64, &[u8])], offset| spans.iter().any(|&(at, bytes)|
            (at..at + bytes.len() as u64).contains(&(BASE + offset)));
        assert!(contains(image.static_dispatch().spans(), 0x320));
        assert!(!contains(image.numeric().spans(), 0x320));
        assert!(contains(image.numeric().spans(), 0x338));
        Ok(())
    }

    #[test]
    fn either_bad_hash_invalidates_the_symbol_bound() -> Result<(), String> {
        for (hash, gnu, bloom) in [
            (0x200, 0x280, 1), // two bounded tables
            (0xffc, 0x280, 1), // missing SysV nchain, valid GNU table
            (0x200, 0xff8, 1), // missing GNU bloom size
            (0x200, 0xff4, 1), // missing GNU bloom shift
            (0x200, 0x280, 0), // invalid zero-word bloom filter
        ] {
            let mut words = tags(&[(elf::DT_SYMTAB, 0x400), (elf::DT_HASH, hash), (elf::DT_GNU_HASH, gnu)]);
            words.extend([
                (0x200, 1 | (2 << 32)), (0x208, 1),
                (0x280, 1 | (1 << 32)), (0x288, bloom | (5 << 32)), (0x298, 1 | (1 << 32)),
            ]);
            let mut raw = relro_elf(false, &words);
            raw[0x728..0x730].copy_from_slice(&0x1000u64.to_le_bytes()); // no zero-fill tail
            for off in [0xff4, 0xff8, 0xffc] { raw[off] = 1; }
            let loaded = Executable::load(&raw, Some(BASE))?;
            let bounded = hash == 0x200 && gnu == 0x280 && bloom == 1;
            // Bytes just past two symbols must not become patchable when
            // only one hash can establish that count, in either order.
            assert_eq!(loaded.structural_region(BASE + 0x430, 1).is_none(), bounded);
            assert_eq!(loaded.has_bounded_dynamic_table(6, BASE + 0x400), bounded);
            assert_eq!(loaded.has_bounded_dynamic_table(4, BASE + hash), bounded);
            assert!(!loaded.has_bounded_dynamic_table(4, BASE + gnu));
            assert!(!loaded.has_bounded_dynamic_table(6, BASE + 0x408));
        }
        Ok(())
    }

    #[test]
    fn sectionless_pltgot_header_is_never_numeric_even_with_eager_binding() -> Result<(), String> {
        let mut dynamic = vec![(elf::DT_PLTGOT, 0x320), (elf::DT_JMPREL, 0x600), (elf::DT_PLTRELSZ, 0)];
        let lazy = Executable::load_bound(&relro_elf(true, &tags(&dynamic)), Some(BASE), false, None)?;
        assert_eq!(lazy.readonly, [(BASE + 0x300, BASE + 0x328), (BASE + 0x338, BASE + 0x1000)]);
        assert_eq!(lazy.unverified_ranges, [(BASE + 0x100, BASE + 0x200), (BASE + 0x320, BASE + 0x338)]);

        dynamic.push((elf::DT_BIND_NOW, 0));
        let eager = Executable::load_bound(&relro_elf(true, &tags(&dynamic)), Some(BASE), false, None)?;
        let expected = [(BASE + 0x300, BASE + 0x1000)];
        assert_eq!(eager.readonly, expected);
        assert!(eager.sections.is_empty());
        assert_eq!(eager.eval_readonly, [(BASE + 0x300, BASE + 0x320), (BASE + 0x338, BASE + 0x1000)]);
        for offset in [0x320, 0x328, 0x330] {
            assert!(eager.overlaps_unverified_bytes(BASE + offset, 8));
            assert!(!eager.immutable_bytes(BASE + offset, 8));
        }

        let no_plt = Executable::load_bound(&relro_elf(true, &tags(&dynamic[..1])), Some(BASE), false, None)?;
        assert_eq!(no_plt.readonly, expected);
        Ok(())
    }

    #[test]
    fn even_defined_eager_bindings_are_not_concrete_words() -> Result<(), String> {
        let mut words = tags(&[(elf::DT_BIND_NOW, 0), (elf::DT_RELA, 0x600), (elf::DT_RELASZ, 48),
            (elf::DT_SYMTAB, 0x400), (elf::DT_STRTAB, 0x480), (elf::DT_STRSZ, 3)]);
        words.extend([(0x600, 0x320), (0x608, 1 << 32 | u64::from(elf::R_X86_64_JUMP_SLOT.0)),
            (0x618, 0x328), (0x620, 1 << 32 | u64::from(elf::R_X86_64_GLOB_DAT.0)),
            (0x418, 1 | (0x12 << 32) | (1 << 48)), (0x420, 0x500), (0x480, 0x6600)]);
        let loaded = Executable::load_bound(&relro_elf(true, &words), Some(BASE), false, None)?;
        for offset in [0x320, 0x328] {
            assert_eq!(loaded.word(BASE + offset), Some(BASE + 0x500));
            assert!(!loaded.immutable_bytes(BASE + offset, 8));
        }
        assert!(!loaded.immutable_bytes(BASE + 0x31c, 8));
        assert!(loaded.immutable_bytes(BASE + 0x330, 8));
        Ok(())
    }

    #[test]
    fn interpreterless_entry_does_not_make_relro_jump_slot_readonly() -> Result<(), String> {
        let mut words = tags(&[(elf::DT_JMPREL, 0x600), (elf::DT_PLTRELSZ, 72),
            (elf::DT_SYMTAB, 0x400), (elf::DT_STRTAB, 0x480), (elf::DT_STRSZ, 3)]);
        let info = 1 << 32 | u64::from(elf::R_X86_64_JUMP_SLOT.0);
        words.extend([(0x600, 0x320), (0x608, info), (0x618, 0x280), (0x620, info),
            (0x630, 0x1020), (0x638, info),
            (0x418, 1 | (0x12 << 32) | (1 << 48)), (0x420, 0x500), (0x480, 0x6600)]);
        let loaded = Executable::load_bound(&relro_elf(false, &words), Some(BASE), false, None)?;
        assert_eq!(loaded.word(BASE + 0x320), Some(BASE + 0x500));
        assert_eq!(loaded.word(BASE + 0x1020), Some(BASE + 0x500));
        assert_eq!(loaded.readonly, [(BASE + 0x280, BASE + 0x288)]);
        Ok(())
    }

    #[test]
    fn competing_writes_remove_both_slot_and_static_import_authority() -> Result<(), String> {
        let load = |offset| {
            let mut words = tags(&[(elf::DT_JMPREL, 0x600), (elf::DT_PLTRELSZ, 24),
                (elf::DT_SYMTAB, 0x400), (elf::DT_STRTAB, 0x480), (elf::DT_STRSZ, 3),
                (elf::DT_RELR, 0x200), (elf::DT_RELRSZ, 8)]);
            words.extend([(0x600, 0x280), (0x608, (1 << 32) | u64::from(elf::R_X86_64_JUMP_SLOT.0)),
                (0x418, 1 | (0x12 << 32)), (0x480, 0x6600), (0x200, offset)]);
            Executable::load(&relro_elf(true, &words), Some(BASE))
        };
        let adjacent = load(0x288)?;
        assert!(adjacent.import_words.contains_key(&(BASE + 0x280)));
        assert!(adjacent.readonly.contains(&(BASE + 0x280, BASE + 0x288)));
        for offset in [0x27e, 0x280, 0x286] {
            let conflict = load(offset)?;
            assert!(conflict.import_words.is_empty());
            assert!(!conflict.readonly.iter().any(|&(lo, hi)| lo <= BASE + 0x280 && BASE + 0x280 < hi));
        }
        Ok(())
    }

    #[test]
    fn rela_cannot_rewrite_subsequent_packed_metadata() {
        let mut words = tags(&[(elf::DT_RELA, 0x600), (elf::DT_RELASZ, 24),
            (elf::DT_RELR, 0x200), (elf::DT_RELRSZ, 8)]);
        words.extend([(0x600, 0x200), (0x608, u64::from(elf::R_X86_64_RELATIVE.0)),
            (0x610, 0x328u64.wrapping_sub(BASE)), (0x200, 0x320)]);
        let mut loaded = image(&words, &[]);
        let err = loaded.relocate(Some((BASE + 0x100, 0x80)), BASE + 0x1000).expect_err("RELR table rewrite");
        assert!(err.contains("writes into the packed relocation table"), "{err}");
    }

    /// Packed relative relocations add the base to the slots their address and
    /// bitmap words name, and to no other.
    #[test]
    fn packed_relative_relocations_follow_their_bitmaps() -> Result<(), String> {
        let mut words = tags(&[(elf::DT_RELR, 0x200), (elf::DT_RELRSZ, 16), (elf::DT_RELRENT, 8)]);
        words.extend([(0x200, 0x300), (0x208, 1 | 1 << 1 | 1 << 3), (0x300, 0x1000), (0x308, 0x2000), (0x310, 0x3000), (0x318, 0x4000)]);
        let mut loaded = image(&words, &[]);
        let (holes, _, _, _) = loaded.relocate(Some((BASE + 0x100, 0x80)), BASE + 0x1000)?;
        assert!(holes.is_empty());
        let at = |link: u64| loaded.word(BASE + link);
        assert_eq!([at(0x300), at(0x308), at(0x310), at(0x318)], [Some(BASE + 0x1000), Some(BASE + 0x2000), Some(0x3000), Some(BASE + 0x4000)]);
        // A relocation into the packed table itself is refused.
        let mut words = tags(&[(elf::DT_RELR, 0x200), (elf::DT_RELRSZ, 16), (elf::DT_RELRENT, 8)]);
        words.extend([(0x200, 0x208), (0x208, 1 | 1 << 1)]);
        let mut selfish = image(&words, &[]);
        assert!(selfish.relocate(Some((BASE + 0x100, 0x80)), BASE + 0x1000).expect_err("own table").contains("its own table"));
        Ok(())
    }

    /// A slot of an indirect function holds what its resolver returns: it stays
    /// mutable; an unmodeled relocation type or a REL table refuses the image.
    #[test]
    fn resolver_slots_stay_mutable_and_unknown_tables_refuse() -> Result<(), String> {
        let table = [(elf::DT_RELA, 0x600), (elf::DT_RELASZ, 24), (elf::DT_RELAENT, 24), (elf::DT_SYMTAB, 0x400),
            (elf::DT_STRTAB, 0x480), (elf::DT_STRSZ, 3), (elf::DT_SYMENT, 24)];
        // Symbol 1: global, an indirect function, defined at 0x500.
        let symbol: [u8; 24] = [1, 0, 0, 0, 0x1a, 0, 1, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let rela = |kind: u64| { let mut words = tags(&table); words.extend([(0x600, 0x320), (0x608, 1 << 32 | kind), (0x610, 0)]); words };
        let mut loaded = image(&rela(u64::from(elf::R_X86_64_GLOB_DAT.0)), &[(0x418, &symbol), (0x480, b"\0f\0")]);
        let (holes, slots, _, _) = loaded.relocate(Some((BASE + 0x100, 0x100)), BASE + 0x1000)?;
        assert_eq!((holes, slots.len(), loaded.word(BASE + 0x320)), (vec![(BASE + 0x320, BASE + 0x328)], 0, Some(0)));
        let mut unknown = image(&rela(u64::from(elf::R_X86_64_PC32.0)), &[(0x418, &symbol), (0x480, b"\0f\0")]);
        assert!(unknown.relocate(Some((BASE + 0x100, 0x100)), BASE + 0x1000).expect_err("PC32").contains("not modeled"));
        // A name must end inside the string table, and be UTF-8: names key the imports.
        let mut unterminated = image(&rela(u64::from(elf::R_X86_64_GLOB_DAT.0)), &[(0x418, &symbol), (0x480, b"\0ff")]);
        assert!(unterminated.relocate(Some((BASE + 0x100, 0x100)), BASE + 0x1000).expect_err("no NUL").contains("no terminated name"));
        let mut binary = image(&rela(u64::from(elf::R_X86_64_GLOB_DAT.0)), &[(0x418, &symbol), (0x480, b"\0\xff\0")]);
        assert!(binary.relocate(Some((BASE + 0x100, 0x100)), BASE + 0x1000).expect_err("not UTF-8").contains("not UTF-8"));
        let mut rel = image(&tags(&[(elf::DT_REL, 0x600), (elf::DT_RELSZ, 16)]), &[]);
        assert!(rel.relocate(Some((BASE + 0x100, 0x100)), BASE + 0x1000).expect_err("REL").contains("REL relocation tables"));
        Ok(())
    }

    #[test]
    fn undefined_ifunc_is_not_synthesized_and_absolute_symbol_is_not_rebased() -> Result<(), String> {
        let mut words = tags(&[(elf::DT_RELA, 0x600), (elf::DT_RELASZ, 48), (elf::DT_RELAENT, 24),
            (elf::DT_SYMTAB, 0x400), (elf::DT_STRTAB, 0x480), (elf::DT_STRSZ, 5), (elf::DT_SYMENT, 24)]);
        let kind = u64::from(elf::R_X86_64_64.0);
        words.extend([(0x600, 0x320), (0x608, (1 << 32) | kind), (0x610, 3),
            (0x618, 0x328), (0x620, (2 << 32) | kind), (0x628, 3)]);
        let mut ifunc = [0; 24];
        ifunc[0] = 1;
        ifunc[4] = 0x1a;
        let mut absolute = [0; 24];
        absolute[0] = 3;
        absolute[4] = 0x11;
        absolute[6..8].copy_from_slice(&elf::SHN_ABS.0.to_le_bytes());
        absolute[8..16].copy_from_slice(&0x1234u64.to_le_bytes());
        let mut loaded = image(&words, &[(0x418, &ifunc), (0x430, &absolute), (0x480, b"\0f\0a\0")]);
        let (holes, _, _, _) = loaded.relocate(Some((BASE + 0x100, 0x100)), BASE + 0x1000)?;
        assert_eq!(holes, [(BASE + 0x320, BASE + 0x328)]);
        assert!(loaded.imports.is_empty());
        assert_eq!(loaded.word(BASE + 0x328), Some(0x1237));
        Ok(())
    }

    #[test]
    fn rtti_import_vptr_keeps_its_relocation_slot_identity() -> Result<(), String> {
        let name = b"\0_ZTVN10__cxxabiv117__class_type_infoE\0";
        let mut words = tags(&[(elf::DT_RELA, 0x600), (elf::DT_RELASZ, 24), (elf::DT_RELAENT, 24),
            (elf::DT_SYMTAB, 0x400), (elf::DT_STRTAB, 0x480), (elf::DT_STRSZ, name.len() as u64), (elf::DT_SYMENT, 24)]);
        words.extend([(0x600, 0x320), (0x608, (1 << 32) | u64::from(elf::R_X86_64_64.0)), (0x610, 16)]);
        let mut symbol = [0; 24];
        symbol[0] = 1;
        symbol[4] = 0x11; // STB_GLOBAL | STT_OBJECT, undefined.
        let mut loaded = image(&words, &[(0x418, &symbol), (0x480, name)]);
        loaded.relocate(Some((BASE + 0x100, 0x100)), BASE + 0x1000)?;
        let (&synthetic, _) = loaded.imports.first_key_value().expect("ABI import");
        let vptr = synthetic + 16;
        assert_eq!(loaded.word(BASE + 0x320), Some(vptr));
        assert!(loaded.imported_typeinfo_vptr(BASE + 0x320, vptr));
        assert!(!loaded.imported_typeinfo_vptr(BASE + 0x328, vptr));
        assert!(!loaded.imported_typeinfo_vptr(BASE + 0x320, synthetic));
        Ok(())
    }

    #[test]
    fn competing_rtti_and_relative_writes_punch_the_same_hole_in_either_table_order() -> Result<(), String> {
        let name = b"\0_ZTVN10__cxxabiv117__class_type_infoE\0";
        let slot = BASE + 0x320;
        for (rtti, relative) in [(0x600, 0x618), (0x618, 0x600)] {
            let mut words = tags(&[(elf::DT_RELA, 0x600), (elf::DT_RELASZ, 24),
                (elf::DT_JMPREL, 0x618), (elf::DT_PLTRELSZ, 24),
                (elf::DT_SYMTAB, 0x400), (elf::DT_STRTAB, 0x480), (elf::DT_STRSZ, name.len() as u64)]);
            words.extend([(0x418, 1 | (0x11 << 32)),
                (rtti, 0x320), (rtti + 8, (1 << 32) | u64::from(elf::R_X86_64_64.0)), (rtti + 16, 16),
                (relative, 0x320), (relative + 8, u64::from(elf::R_X86_64_RELATIVE.0)), (relative + 16, 0x500)]);
            let mut raw = relro_elf(true, &words);
            raw[0x480..0x480 + name.len()].copy_from_slice(name);
            let loaded = Executable::load(&raw, Some(BASE))?;
            let (&synthetic, _) = loaded.imports.first_key_value().expect("ABI import");
            assert!(!loaded.imported_typeinfo_vptr(slot, synthetic + 16));
            assert_eq!(loaded.readonly, [(BASE + 0x300, slot), (slot + 8, BASE + 0x1000)]);
        }
        Ok(())
    }

    /// Touching read-only spans of two segments come back one piece per segment.
    #[test]
    fn readonly_spans_split_at_segment_boundaries() {
        let mut loaded = image(&[], &[]);
        loaded.memory.push((VAddr(BASE + 0x1000), vec![7; 0x100]));
        loaded.readonly = immutable(vec![(BASE + 0xf00, BASE + 0x1000), (BASE + 0x1000, BASE + 0x1080)], &[]);
        let pieces: Vec<_> = loaded.readonly(ReadonlyPurpose::StaticDispatch).into_iter().map(|(at, bytes)| (at, bytes.len())).collect();
        assert_eq!(pieces, [(BASE + 0xf00, 0x100), (BASE + 0x1000, 0x80)]);
    }

    #[test]
    fn holes_split_immutable_spans() {
        assert_eq!(immutable(vec![(0x100, 0x200), (0x180, 0x300)], &[(0x110, 0x118), (0x2f8, 0x308)]),
            [(0x100, 0x110), (0x118, 0x2f8)]);
    }

    #[test]
    fn leb_pointers_reject_every_overflowing_tenth_byte() {
        let decode = |prefix, last, encoding| {
            let mut bytes = [prefix; 10];
            bytes[9] = last;
            Encoded { data: &bytes, origin: 0, data_base: 0, pos: 0 }.read(encoding)
        };
        for last in 0..=u8::MAX {
            let unsigned = match last { 0 => Some(i64::MAX as u64), 1 => Some(u64::MAX), _ => None };
            let signed = match last { 0 => Some(0), 0x7f => Some(i64::MIN as u64), _ => None };
            assert_eq!(decode(0xff, last, 0x01), unsigned, "ULEB {last:#x}");
            assert_eq!(decode(0x80, last, 0x09), signed, "SLEB {last:#x}");
        }
        assert_eq!(decode(0xff, 0, 0x09), Some(i64::MAX as u64));
    }

    #[test]
    fn pointer_encodings_follow_their_application() {
        let data = [0xfc, 0xff, 0xff, 0xff, 0x10, 0x00, 0x00, 0x00, 0x7f];
        let mut pcrel = Encoded { data: &data, origin: 0x1000, data_base: 0x2000, pos: 0 };
        assert_eq!(pcrel.read(0x1b), Some(0x1000 - 4));
        assert_eq!(pcrel.read(0x3b), Some(0x2010));
        assert_eq!(pcrel.sleb(), Some(-1));
    }

    /// Static ELF without `PT_DYNAMIC` but with allocated `SHT_RELA` containing
    /// `R_X86_64_IRELATIVE` must carve an 8-byte unverified relocation hole out of
    /// readonly and initial-data views.
    #[test]
    fn static_elf_sht_rela_irelative_carves_unverified_hole() -> Result<(), String> {
        let mut buf = vec![0u8; 0x3000];
        // ELF64 header
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&elf::ET_EXEC.0.to_le_bytes());
        buf[18..20].copy_from_slice(&elf::EM_X86_64.0.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..32].copy_from_slice(&0x401000u64.to_le_bytes()); // e_entry
        buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        buf[40..48].copy_from_slice(&0x2800u64.to_le_bytes()); // e_shoff
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum (2 PT_LOAD, NO PT_DYNAMIC)
        buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        buf[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum (NULL + .rela.iplt + .shstrtab)
        buf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

        // PT_LOAD[0]: R+X at 0x401000..0x402000 (file 0x1000..0x2000)
        let ph0 = 64;
        buf[ph0..ph0 + 4].copy_from_slice(&elf::PT_LOAD.0.to_le_bytes());
        buf[ph0 + 4..ph0 + 8].copy_from_slice(&(elf::PF_R | elf::PF_X).0.to_le_bytes());
        buf[ph0 + 8..ph0 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[ph0 + 16..ph0 + 24].copy_from_slice(&0x401000u64.to_le_bytes());
        buf[ph0 + 24..ph0 + 32].copy_from_slice(&0x401000u64.to_le_bytes());
        buf[ph0 + 32..ph0 + 40].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[ph0 + 40..ph0 + 48].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[ph0 + 48..ph0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[0x1000] = 0xc3; // ret

        // PT_LOAD[1]: R at 0x402000..0x402800 (file 0x2000..0x2800), holds IRELATIVE slot + .rela.iplt
        let ph1 = 64 + 56;
        buf[ph1..ph1 + 4].copy_from_slice(&elf::PT_LOAD.0.to_le_bytes());
        buf[ph1 + 4..ph1 + 8].copy_from_slice(&elf::PF_R.0.to_le_bytes());
        buf[ph1 + 8..ph1 + 16].copy_from_slice(&0x2000u64.to_le_bytes());
        buf[ph1 + 16..ph1 + 24].copy_from_slice(&0x402000u64.to_le_bytes());
        buf[ph1 + 24..ph1 + 32].copy_from_slice(&0x402000u64.to_le_bytes());
        buf[ph1 + 32..ph1 + 40].copy_from_slice(&0x800u64.to_le_bytes());
        buf[ph1 + 40..ph1 + 48].copy_from_slice(&0x800u64.to_le_bytes());
        buf[ph1 + 48..ph1 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

        // SHT_RELA entry at file 0x2100 (VA 0x402100): R_X86_64_IRELATIVE targeting VA 0x402040
        buf[0x2100..0x2108].copy_from_slice(&0x402040u64.to_le_bytes()); // r_offset
        buf[0x2108..0x2110].copy_from_slice(&u64::from(elf::R_X86_64_IRELATIVE.0).to_le_bytes()); // r_info
        buf[0x2110..0x2118].copy_from_slice(&0x401000u64.to_le_bytes()); // r_addend

        // .shstrtab at file 0x2200
        let shstr = b"\0.rela.iplt\0.shstrtab\0";
        buf[0x2200..0x2200 + shstr.len()].copy_from_slice(shstr);

        // Section 1: .rela.iplt (SHF_ALLOC, SHT_RELA, entsize=24, size=24)
        let sh1 = 0x2800 + 64;
        buf[sh1..sh1 + 4].copy_from_slice(&1u32.to_le_bytes()); // sh_name
        buf[sh1 + 4..sh1 + 8].copy_from_slice(&elf::SHT_RELA.0.to_le_bytes());
        buf[sh1 + 8..sh1 + 16].copy_from_slice(&elf::SHF_ALLOC.0.to_le_bytes());
        buf[sh1 + 16..sh1 + 24].copy_from_slice(&0x402100u64.to_le_bytes()); // sh_addr
        buf[sh1 + 24..sh1 + 32].copy_from_slice(&0x2100u64.to_le_bytes()); // sh_offset
        buf[sh1 + 32..sh1 + 40].copy_from_slice(&24u64.to_le_bytes()); // sh_size
        buf[sh1 + 56..sh1 + 64].copy_from_slice(&24u64.to_le_bytes()); // sh_entsize

        // Section 2: .shstrtab
        let sh2 = 0x2800 + 128;
        buf[sh2..sh2 + 4].copy_from_slice(&12u32.to_le_bytes());
        buf[sh2 + 4..sh2 + 8].copy_from_slice(&elf::SHT_STRTAB.0.to_le_bytes());
        buf[sh2 + 24..sh2 + 32].copy_from_slice(&0x2200u64.to_le_bytes());
        buf[sh2 + 32..sh2 + 40].copy_from_slice(&(shstr.len() as u64).to_le_bytes());

        let loaded = Executable::load(&buf, None)?;
        assert!(loaded.overlaps_unverified_bytes(0x402040, 8), "IRELATIVE slot must be unverified");
        assert!(!loaded.immutable_bytes(0x402040, 8), "IRELATIVE slot must not be immutable");
        assert!(loaded.immutable_bytes(0x402038, 8), "adjacent word before slot stays immutable");
        assert!(loaded.immutable_bytes(0x402048, 8), "adjacent word after slot stays immutable");
        assert!(loaded.relocation_spans().contains(&(0x402040, 0x402048)));
        Ok(())
    }
}
