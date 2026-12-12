use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    io::Write,
    ops::Bound::Excluded,
    path::Path,
};

use arch_common::{Lifted, Lifter, Window, image_sha1};
use arch_gba::{AAPCS, ARM, THUMB, assume_aligned_loads};
use gba_image::{
    Elf, ExecutableRom, HEADER_END, Images, Mappings, ROM, ROM_END,
    allocated, parse_elf, read_images, read_mappings, rom_bytes, verified_rom,
};
use ir_report::brief::CalleeIndex;
use ir_report::{dossier::Image, dossier::ImageMapping};
use ir_analysis::{frame::FrameContract, view::ExecutableMap};
use ir_core::provenance::Address;
use object::{
    Object, ObjectSection, ObjectSymbol, SectionIndex, SectionKind, elf::STT_FUNC,
};

use super::{Inspection, options::Options, target::{Target, hex_digest}};

pub(super) const QUERY_LABEL: &str = "GBA cartridge ELF";
pub(super) const QUERY_ORIGIN: &str = "matched GBA cartridge ROM; reachable code restricted to allocated executable ELF sections and ARM/Thumb mappings; data mappings and cartridge header not executable; readonly bytes cross-checked with ELF, excluding first 0x100 cartridge bytes";

const SAVE_ROOTS: &[&str] = &["GetSaveValidStatus"];
const SAVE_HELPERS: &[&str] = &["CalculateChecksum", "ReadFlashSector"];
const SAVE_EXTERNAL: &str = "ReadFlash";
const FIELD_ROOTS: &[&str] = &[
    "GetCameraCoords",
    "SetCameraCoords",
    "GetBackgroundEventAtPosition",
];

pub(crate) fn check_cartridge_executable_map(
    project: &ir_analysis::project::Project, cartridge: &ExecutableRom<'_, '_>,
) -> Result<(), String> {
    if project.summaries.is_empty() { return Ok(()); }
    let code = ExecutableMap::new(cartridge.image_bytes(), cartridge.code_windows())?;
    project.check_executable_map(&code.fingerprint())
}

pub(super) fn bind_summaries(
    project: &ir_analysis::project::Project, rom: &[u8], cartridge: &ExecutableRom<'_, '_>,
) -> Result<ir_analysis::project::BoundSummaries, String> {
    check_cartridge_executable_map(project, cartridge)?;
    let catalog = cartridge.function_catalog();
    let (isa, abi) = Target::Gba.identity();
    project.bind_summaries_with_readonly(rom, isa, abi, &AAPCS, cartridge.readonly(), |entry, len| {
        if catalog.get(&entry).is_none_or(|(_, size)| *size != len || len == 0) {
            return Err(format!("summary extent does not match executable ELF function {entry:?}"));
        }
        rom_bytes(rom, entry.pc, usize::try_from(len).map_err(|error| error.to_string())?)
    }).map(|view| view.bound)
}

/// Cartridge file-to-address identity for the modes the ELF admits.
pub(super) fn cartridge_mappings(cartridge: &ExecutableRom<'_, '_>) -> Vec<ImageMapping> {
    cartridge.code_contexts().into_iter().map(|context| ImageMapping {
        guest: Address { context, pc: ROM }, file_offset: 0, len: cartridge.rom_len(),
    }).collect()
}

pub(super) fn cartridge_code(cartridge: &ExecutableRom<'_, '_>) -> Vec<ir_analysis::project::CodeRange> {
    cartridge.code_ranges().map(|(start, end)| ir_analysis::project::CodeRange {
        context: start.context.0, start: start.pc, end,
    }).collect()
}

pub(super) fn cartridge_scopes(catalog: &BTreeMap<Address, (String, u64)>) -> Vec<(ir_analysis::Pc, u64, u64)> {
    catalog.iter().filter(|(_, (_, len))| *len != 0)
        .map(|(&at, (_, len))| (at.into(), at.pc, at.pc.saturating_add(*len))).collect()
}

pub(super) fn scoped_decode(cartridge: &ExecutableRom<'_, '_>, catalog: &BTreeMap<Address, (String, u64)>,
    lifter: &dyn Lifter, root: Address, at: Address,
) -> Result<Option<Lifted>, String> {
    let extent = catalog.get(&root).map(|(_, size)| *size).filter(|&size| size != 0);
    let offset = at.pc.wrapping_sub(root.pc);
    if extent.is_some_and(|size| offset >= size) { return Ok(None); }
    Ok(cartridge.decode(at, lifter)?.filter(|unit| extent.is_none_or(|size|
        offset.checked_add(unit.len as u64).is_some_and(|end| end <= size))))
}

/// ELF data symbols as index names for observations, not bounds or types.
fn object_names(cartridge: &ExecutableRom<'_, '_>) -> Vec<ir_index::ObjectName> {
    cartridge.data_objects()
        .map(|object| ir_index::ObjectName { base: object.base, size: object.size, name: object.name.into(), provenance: Some(ir_index::ObjectProvenance::Elf) })
        .collect()
}

fn runtime_data(flags: object::SectionFlags, file_backed: bool) -> bool {
    let object::SectionFlags::Elf { sh_flags, .. } = flags else { return false };
    // The cartridge can initialize ROM data; the RAM sections are writable
    // even if uninitialized. Read-only NOBITS sections can describe layout
    // offsets rather than allocating any storage in the guest.
    allocated(flags) && sh_flags & object::elf::SHF_EXECINSTR != object::elf::SHF_EXECINSTR
        && (file_backed || sh_flags & object::elf::SHF_WRITE == object::elf::SHF_WRITE)
}

pub(crate) fn prove_cartridge_bodies(
    project: &ir_analysis::project::Project, rom: &[u8], cartridge: &ExecutableRom<'_, '_>,
    catalog: &BTreeMap<Address, (String, u64)>,
) -> Result<ir_analysis::project::ProvedBodies, String> {
    check_cartridge_executable_map(project, cartridge)?;
    let frame = super::index::project_contract(project, FrameContract::AbiPrivateLocals)?;
    let registers = (0..=arch_gba::T.0).map(ir_core::ast::RegId)
        .filter_map(|reg| Some((reg, Target::Gba.register_width(reg)?)));
    ir_index::driver::proved_bodies(Some(project), rom, Target::Gba.identity(), &AAPCS, frame,
        registers, cartridge.readonly(), |entry, len| {
            if catalog.get(&entry).is_none_or(|(_, size)| *size != len || len == 0) {
                return Err(format!("receipt extent does not match executable ELF function {entry:?}"));
            }
            if !project.manifest.code.is_empty() && !project.admits_code(entry, len) {
                return Err(format!("receipt extent excluded by project code ranges at {entry:?}"));
            }
            rom_bytes(rom, entry.pc, usize::try_from(len).map_err(|error| error.to_string())?)
        })
}

pub(super) fn run(dir: &Path, options: &mut Options, out: &mut impl Write) -> Result<(), String> {
    let started = std::time::Instant::now();
    let Some(Images { elf: elf_bytes, rom }) = read_images(dir)? else {
        return Err(format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display()));
    };
    let elf = parse_elf(&elf_bytes)?;
    let query = options.index.index_out.is_some() || options.queries_elf()
        || options.project.as_ref().is_some_and(|p| !p.entries.is_empty());
    let receipt_project = options.project.as_ref().filter(|p| options.export_ir.is_none()
        && !options.use_summaries && !p.summaries.is_empty());
    let cartridge = (query || options.use_summaries || receipt_project.is_some())
        .then(|| ExecutableRom::new(&elf, &rom)).transpose()?;
    let catalog = cartridge.as_ref().filter(|_| query || receipt_project.is_some()).map(|cart| cart.function_catalog());
    if let Some(project) = receipt_project {
        let cartridge = cartridge.as_ref().expect("receipt requires matched image");
        let catalog = catalog.as_ref().expect("receipt requires function extents");
        options.proved = prove_cartridge_bodies(project, &rom, cartridge, catalog)?;
    }
    let digest = if options.use_summaries {
        let project=options.project.as_ref().ok_or("--use-summaries requires --project")?;
        options.bound = Some(bind_summaries(project, &rom, cartridge.as_ref().expect("requested matched image"))?);
        project.manifest.sha1.clone()
    } else if let Some(project) = receipt_project {
        project.manifest.sha1.clone()
    } else { hex_digest(image_sha1(&rom)) };
    let callee_index = super::load_index(options, Target::Gba, Some(&digest))?;
    if query {
        let cartridge = cartridge.as_ref().expect("queried matched image");
        let catalog = catalog.as_ref().expect("queried function extents");
        let project_entries = options.project.as_ref().filter(|_| options.export_ir.is_none()
            && !(options.directional_or_specialized() && (!options.entries.is_empty() || !options.symbols.is_empty())))
            .map(|p| &p.entries);
        let mut queried = options.entries.clone();
        if let Some(extra) = project_entries {
            for at in extra.keys() {
                if !matches!(at.context, ARM | THUMB) || at.pc & 1 != 0 { return Err(format!("invalid project GBA entry {at:?}")); }
                queried.push(at.pc | u64::from(at.context == THUMB));
            }
        }
        let selection = if !queried.is_empty() || !options.symbols.is_empty() {
            Some(cartridge.select(&options.symbols, &queried, options.mode)?)
        } else { None };
        if let (Some(extra),Some(s))=(project_entries,&selection)
            && let Some(at)=extra.keys().find(|pc| !s.roots.contains(pc)) {
            return Err(format!("project entry mode disagrees with ELF at {at:?}"));
        }
        let mappings = cartridge_mappings(cartridge);
        let code = cartridge_code(cartridge);
        let aligned = assume_aligned_loads();
        let lifter: &dyn Lifter = if options.assume_aligned_loads { &aligned } else { &arch_gba::Gba };
        if options.index.index_out.is_some() {
            let catalog_names: BTreeMap<_,_> = catalog.iter().map(|(&at,(name,_))|(at,name.clone())).collect();
            let roots = if options.queries_elf() {
                let s = selection.as_ref().ok_or("no ELF entries selected")?;
                s.roots.iter().map(|&at|(at, s.names.get(&at).cloned().unwrap_or_default())).collect()
            } else {catalog_names.clone()};
            let image = Image {origin:"pokeemerald ELF typed executable ROM symbols and ARM/Thumb mapping symbols; symbol extents when nonzero; readonly ELF/ROM agreement excludes cartridge header and GPIO",digest:Some(&digest),mappings:&mappings,readonly:cartridge.readonly(),
                placement: ir_index::ImagePlacement::Cartridge { load_base: gba_image::ROM }};
            let mut data_ranges: Vec<_> = elf.sections().filter_map(|s| {
                let start = s.address();
                let file_backed = s.file_range().is_some_and(|(_, len)| len != 0);
                if s.size() == 0 || !runtime_data(s.flags(), file_backed) { return None; }
                Some((start, start.checked_add(s.size())?))
            }).collect();
            data_ranges.sort_unstable();
            // Allocated sections need not be disjoint.
            let mut spans: Vec<(u64, u64)> = Vec::new();
            for (start, end) in data_ranges {
                if let Some(last) = spans.last_mut().filter(|last| start <= last.1) { last.1 = last.1.max(end); }
                else { spans.push((start, end)); }
            }
            let scopes = cartridge_scopes(catalog);
            return super::index::build(out,options,super::index::Input {target:Target::Gba,abi:&AAPCS,
                decode_admission: super::DecodeAdmission { ranges: &code, scopes: &scopes },
                image,roots,names:&catalog_names,objects:object_names(cartridge),start:started,extent:(0,0),exports:Vec::new(),imports:Vec::new(),dispatch_data:&[],data_ranges:&spans,initial_data:&[],leaf_vtables:None,rtti_truncated:false,local_tables:None},true,
                |root, at| scoped_decode(cartridge, catalog, lifter, root, at));
        }
        let selection=selection.ok_or("project-only ELF inspection requires an entry or --symbol; use --index-all for all functions")?;
        let scoped = super::executable::scoped_pseudo(options, callee_index.is_some());
        let scopes = if scoped { cartridge_scopes(catalog) } else { Vec::new() };
        return super::inspect_static(out, options, Inspection {
            label: QUERY_LABEL, target: Target::Gba, abi: &AAPCS, names: &selection.names, roots: &selection.roots,
            image: Image {
                origin: QUERY_ORIGIN,
                digest: Some(&digest), mappings: &mappings, readonly: cartridge.readonly(),
                placement: ir_index::ImagePlacement::Cartridge { load_base: gba_image::ROM },
            },
            decode_admission: Some(super::DecodeAdmission { ranges: &code, scopes: &scopes }),
            initial_data: &[],
            frame: FrameContract::AbiPrivateLocals,
            index: callee_index.as_ref(),
            starts: &|at| catalog.contains_key(&at),
            local_tables: None,
            resources: None,
        }, |root, at| {
            if scoped { scoped_decode(cartridge, catalog, lifter, root, at) }
            else { cartridge.decode(at, lifter) }
        }, true, options.assume_aligned_loads);
    }
    let validated;
    let readonly=if let Some(cart)=&cartridge { cart.readonly() } else { validated=verified_rom(&elf,&rom)?; &validated };
    let symbols = Symbols::read(&elf, None)?;
    let save = Program::new(&elf, &rom, &symbols, SAVE_ROOTS, SAVE_HELPERS, &[SAVE_EXTERNAL])?;
    let field = Program::new(&elf, &rom, &symbols, FIELD_ROOTS, &[], &[])?;
    let origin = "pokeemerald.gba; code restricted to selected ELF symbol extents and ARM/Thumb mappings; readonly bytes cross-checked with ELF, excluding first 0x100 cartridge bytes";
    let index = callee_index.as_ref();
    let image = Image { origin, digest: Some(&digest), mappings: &[], readonly,
        placement: ir_index::ImagePlacement::Cartridge { load_base: gba_image::ROM } };
    if options.directional_or_specialized() {
        return Err("select one --function or --entry with --real for directional slicing or specialization".into());
    }
    let json = options.format == crate::format::Format::IrJson;
    if json { write!(out, "{{\"ir_json_version\":{},\"modules\":[", ir_report::ir_json::VERSION).map_err(|e| e.to_string())?; }
    save.inspect(out, options, "Emerald save", image, index)?;
    if json { out.write_all(b",").map_err(|e| e.to_string())?; }
    field.inspect(out, options, "Emerald camera/field", image, index)?;
    if json { out.write_all(b"]}\n").map_err(|e| e.to_string())?; }
    Ok(())
}

#[derive(Clone, Copy)]
struct Symbol {
    section: SectionIndex,
    tagged_pc: u64,
    size: u64,
}

impl Symbol {
    fn entry(self) -> Address {
        let pc = self.tagged_pc & !1;
        let context = if pc == self.tagged_pc { ARM } else { THUMB };
        Address { context, pc }
    }
}

struct Symbols<'a> {
    functions: HashMap<&'a str, Symbol>,
    mappings: Mappings,
    sampled: Vec<(&'a str, Symbol)>,
}

impl<'a> Symbols<'a> {
    fn read(elf: &Elf<'a>, observed: Option<&BTreeSet<Address>>) -> Result<Self, String> {
        let mut functions = HashMap::new();
        let mut sampled = Vec::new();
        let mappings = read_mappings(elf)?;
        let names = SAVE_ROOTS
            .iter()
            .chain(SAVE_HELPERS)
            .chain(FIELD_ROOTS)
            .copied();
        let names = names.chain(std::iter::once(SAVE_EXTERNAL));
        for symbol in elf.symbols() {
            let Some(section) = symbol.section_index() else {
                continue;
            };
            match symbol.elf_symbol().st_type() {
                STT_FUNC if symbol.size() != 0 => {
                    let entry = Symbol {
                        section,
                        tagged_pc: symbol.address(),
                        size: symbol.size(),
                    };
                    if let Some(observed) = observed {
                        let start = entry.entry();
                        let end = Address { pc: start.pc + entry.size, ..start };
                        if observed.range(start..end).next().is_some() {
                            let name = symbol.name().map_err(|e| format!("ELF function name: {e}"))?;
                            sampled.push((name, entry));
                        }
                    } else {
                        let raw = symbol.name_bytes().map_err(|e| format!("ELF function name: {e}"))?;
                        if let Some(name) = names.clone().find(|name| name.as_bytes() == raw)
                            && functions.insert(name, entry).is_some()
                        {
                            return Err(format!("multiple defined, sized function symbols for {name}"));
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(Self {
            functions,
            mappings,
            sampled,
        })
    }
}

struct Code<'a> {
    start: Address,
    entry: Address,
    bytes: &'a [u8],
}

pub(super) struct Program<'a> {
    pub(super) names: BTreeMap<Address, String>,
    roots: Vec<Address>,
    code: Vec<Code<'a>>,
}

impl<'a> Program<'a> {
    fn new(
        elf: &Elf<'_>,
        rom: &'a [u8],
        symbols: &Symbols<'_>,
        roots: &[&str],
        helpers: &[&str],
        externals: &[&str],
    ) -> Result<Self, String> {
        let mut selected = Vec::new();
        for &name in roots.iter().chain(helpers).chain(externals) {
            let external = externals.contains(&name);
            match symbols.functions.get(name) {
                Some(&symbol) => selected.push((name, symbol, external)),
                None if external => (),
                None => return Err(format!("missing defined, sized function symbol for {name}")),
            }
        }
        let mut program = Self::mapped(elf, rom, symbols, selected)?;
        for &name in roots {
            program.roots.push(symbols.functions[name].entry());
        }
        Ok(program)
    }

    pub(super) fn for_hardware(
        elf: &Elf<'_>,
        rom: &'a [u8],
        addresses: &BTreeSet<Address>,
    ) -> Result<Self, String> {
        let symbols = Symbols::read(elf, Some(addresses))?;
        // A non-ROM symbol may correspond to BIOS code or a RAM copy, not
        // independently available executable bytes from this image.
        let selected = symbols.sampled.iter().filter_map(|&(name, symbol)| {
            (HEADER_END..ROM_END).contains(&symbol.entry().pc).then_some((name, symbol, false))
        });
        Self::mapped(elf, rom, &symbols, selected)
    }

    fn mapped<'s>(
        elf: &Elf<'_>,
        rom: &'a [u8],
        symbols: &Symbols<'_>,
        selected: impl IntoIterator<Item = (&'s str, Symbol, bool)>,
    ) -> Result<Self, String> {
        let mut program = Self {
            names: BTreeMap::new(),
            roots: Vec::new(),
            code: Vec::new(),
        };
        let mut extents = Vec::new();
        for (name, symbol, external) in selected {
            let entry = symbol.entry();
            let Address { pc, context: mode } = entry;
            let end = pc + symbol.size;
            if program.names.insert(entry, name.to_owned()).is_some() {
                return Err(format!("multiple named function entries at {pc:#010x}"));
            }
            // External symbols label diagnostics, but never authorize a decode.
            if external {
                continue;
            }
            let section = elf
                .section_by_index(symbol.section)
                .map_err(|e| e.to_string())?;
            if pc < HEADER_END
                || end > ROM_END
                || section.kind() != SectionKind::Text
                || !allocated(section.flags())
                || section
                    .data_range(pc, symbol.size)
                    .map_err(|e| e.to_string())?
                    .is_none()
            {
                return Err(format!("{name} extends outside file-backed executable ROM"));
            }
            let map = symbols
                .mappings
                .get(&symbol.section)
                .ok_or_else(|| format!("missing ELF mapping symbols for {name}"))?;
            let mut active = map.range(..=pc).next_back().and_then(|(_, &mode)| mode);
            if active != Some(mode) {
                return Err(format!("entry mode and ELF mapping disagree for {name}"));
            }
            let mut start = pc;
            for (&boundary, &next) in map
                .range((Excluded(pc), Excluded(end)))
                .chain(std::iter::once((&end, &None)))
            {
                if let Some(context) = active {
                    let width = if context == THUMB { 2 } else { 4 };
                    if !start.is_multiple_of(width) || !boundary.is_multiple_of(width) {
                        return Err(format!(
                            "misaligned ELF code range for {name} at {start:#010x}"
                        ));
                    }
                    program.code.push(Code {
                        start: Address { context, pc: start },
                        entry,
                        bytes: rom_bytes(rom, start, (boundary - start) as usize)?,
                    });
                }
                start = boundary;
                active = next;
            }
            extents.push((pc, end, name));
        }
        extents.sort_unstable();
        for pair in extents.windows(2) {
            if pair[0].1 > pair[1].0 {
                return Err(format!(
                    "overlapping ELF functions {} and {}",
                    pair[0].2, pair[1].2
                ));
            }
        }
        program.code.sort_unstable_by_key(|r| r.start.pc);
        Ok(program)
    }

    fn code_at(&self, pc: u64) -> Option<&Code<'a>> {
        let index = self.code.partition_point(|range| range.start.pc <= pc).checked_sub(1)?;
        let range = &self.code[index];
        (pc - range.start.pc < range.bytes.len() as u64).then_some(range)
    }

    fn range(&self, address: Address) -> Option<&Code<'a>> {
        let range = self.code_at(address.pc)?;
        let width = if address.context == THUMB { 2 } else { 4 };
        (range.start.context == address.context && address.pc.is_multiple_of(width)).then_some(range)
    }

    pub(super) fn entry_containing(&self, address: Address) -> Option<Address> {
        self.range(address).map(|range| range.entry)
    }

    pub(super) fn decode(&self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        let Some(range) = self.range(address) else {
            return Ok(None);
        };
        let offset = address.pc - range.start.pc;
        lifter.lift(Window {
            address,
            bytes: &range.bytes[offset as usize..],
        })
        .map(Some)
    }

    pub(super) fn mappings(&self) -> Vec<ImageMapping> {
        self.code.iter().map(|range| ImageMapping {
            guest: range.start,
            file_offset: range.start.pc - ROM,
            len: range.bytes.len() as u64,
        }).collect()
    }

    fn inspect(
        &self, out: &mut impl Write, options: &Options, label: &str,
        image: Image<'_>, index: Option<&CalleeIndex>,
    ) -> Result<(), String> {
        let mappings = self.mappings();
        let aligned = assume_aligned_loads();
        let lifter: &dyn Lifter = if options.assume_aligned_loads { &aligned } else { &arch_gba::Gba };
        super::inspect(out, options, Inspection {
            label, target: Target::Gba, abi: &AAPCS, names: &self.names, roots: &self.roots,
            image: Image { mappings: &mappings, ..image },
            decode_admission: None,
            initial_data: &[],
            frame: FrameContract::AbiPrivateLocals,
            index,
            starts: &|_| false,
            local_tables: None,
            resources: None,
        }, |address| self.decode(address, lifter), true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_gba::Gba;

    #[test]
    fn cartridge_data_requires_initialized_bytes_or_writable_storage() {
        use object::elf::{SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS, SectionFlags};
        let flags = |sh_flags| object::SectionFlags::Elf { sh_flags, sh_type: SHT_PROGBITS };
        assert!(!runtime_data(flags(SHF_ALLOC), false)); // Layout-only NOBITS.
        assert!(runtime_data(flags(SHF_ALLOC | SHF_WRITE), false)); // RAM.
        assert!(runtime_data(flags(SHF_ALLOC), true)); // ROM data.
        assert!(!runtime_data(flags(SHF_ALLOC | SHF_EXECINSTR), true));
        assert!(!runtime_data(flags(SectionFlags(0)), true));
    }

    #[test]
    fn decode_does_not_read_into_a_literal_pool() -> Result<(), String> {
        let bytes = [0x00, 0xf0, 0x00, 0xf8]; // A BL if both halfwords were executable.
        let start = Address {
            context: THUMB,
            pc: HEADER_END,
        };
        let program = Program {
            names: BTreeMap::new(),
            roots: vec![start],
            code: vec![Code {
                start,
                entry: start,
                bytes: &bytes[..2],
            }],
        };
        assert_eq!(program.decode(start, &Gba)?.map(|unit| unit.len), Some(2));
        assert!(
            program
                .decode(Address {
                    pc: start.pc + 2,
                    ..start
                }, &Gba)?
                .is_none()
        );
        assert!(
            program
                .decode(Address {
                    context: ARM,
                    ..start
                }, &Gba)?
                .is_none()
        );
        Ok(())
    }
}
