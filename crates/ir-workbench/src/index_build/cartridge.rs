//! Scoped cartridge and boot modules. Raw ROM data is not a function catalog;
//! a mapped N64 payload is not by itself read-only data or an all-code range.
use super::{
    Context, DecodeAdmission, GbaLoadPolicy, Image, IndexBuildResult, IndexDiagnostic, Input,
    analyze,
};
use arch_common::{
    Lifted, Lifter, Window,
    registers::{
        gba::THUMB,
        mips::{MIPS, MIPS_FR1},
    },
};
use ir_analysis::{
    Pc,
    project::{CodeRange, MemoryKind, Project},
    view::ExecutableMap,
};
use ir_core::provenance::Address;
use ir_image::{AdmittedImage, fixture::Fixture, n64::Image as BootRom};
use ir_index::{BootMemory, ImagePlacement};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Mutex,
};

const ORIGIN: &str = "raw cartridge at 0x08000000; explicit roots and direct exits, or project-declared code; no ELF or reliable inferred code/data map; unconfirmed indirect targets and the cartridge header are not decoded; first 0x100 bytes are not folded";

fn root_name(address: Address, project: Option<&ir_analysis::project::Project>) -> String {
    let isa = if address.context == THUMB {
        "thumb"
    } else {
        "arm"
    };
    project
        .and_then(|p| p.function_name(address))
        .map_or_else(|| format!("{isa}_entry_{:08x}", address.pc), str::to_owned)
}

struct Decoder<'a> {
    bytes: &'a [u8],
    admitted: BTreeSet<Address>,
    project: Option<&'a ir_analysis::project::Project>,
}

impl Decoder<'_> {
    fn window(&self, address: Address) -> Option<Window<'_>> {
        ir_image::raw_cartridge_window(self.bytes, address, None)
    }

    fn decode(&mut self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        if !self.admitted.contains(&address)
            && !self.project.is_some_and(|p| p.admits_code(address, 1))
        {
            return Ok(None);
        }
        let Some(window) = self.window(address) else {
            return Ok(None);
        };
        let unit = lifter.lift(window)?;
        if self.project.is_some_and(|p| {
            !p.manifest.code.is_empty() && !p.admits_code(address, unit.len as u64)
        }) {
            return Ok(None);
        }
        // Unlike an ELF, a raw image does not establish that a candidate from
        // table/value/SAT analysis is executable. Only explicit roots and
        // machine exits known from an individual admitted instruction are seeds.
        let (_, exits) = ir_passes::cfg::window_exits(address, &unit)?;
        self.admitted
            .extend(exits.into_iter().map(|(_, target)| target));
        if let Some(call) = unit.exits.direct_call() {
            self.admitted.extend([call.target, call.resume]);
        }
        Ok(Some(unit))
    }
}

pub(super) fn gba(
    ctx: &Context<'_>,
    loaded: &AdmittedImage,
    rom: &[u8],
    symbols: Option<&[u8]>,
) -> Result<IndexBuildResult, String> {
    let aligned = arch_gba::assume_aligned_loads();
    let lifter: &dyn Lifter = match ctx.request.options.gba_loads {
        GbaLoadPolicy::Architectural => &arch_gba::Gba,
        GbaLoadPolicy::AssumeAligned => &aligned,
    };
    let dispatch = loaded.static_dispatch();
    let readonly = dispatch.spans();
    let selected = &ctx.request.options.roots;
    let target = loaded.target();
    let digest = loaded.digest();
    let placement = ImagePlacement::Cartridge {
        load_base: gba_image::ROM,
    };
    let ranges = loaded.executable().ranges();
    let scopes = loaded.executable().scopes();
    let catalog = loaded.symbols().functions();
    let names = catalog
        .iter()
        .map(|(&at, (name, _))| (at, name.clone()))
        .collect::<BTreeMap<_, _>>();
    let mut input = Input {
        target,
        image: Image {
            origin: ORIGIN,
            digest,
            placement,
            readonly,
        },
        decode_admission: DecodeAdmission {
            ranges,
            scopes,
            ..Default::default()
        },
        roots: BTreeMap::new(),
        names: &names,
        objects: Vec::new(),
        entry_coverage: false,
        verified_entry: &|at| catalog.contains_key(&at),
        extent: (0, 0),
        exports: Vec::new(),
        imports: Vec::new(),
        dispatch_data: &[],
        data_ranges: &[],
        initial_data: &[],
        leaf_vtables: None,
        rtti_truncated: false,
        local_tables: None,
    };
    let entries = selected
        .iter()
        .chain(ctx.project.into_iter().flat_map(|p| p.entries.keys()));
    if let Some(symbols) = symbols {
        let elf = gba_image::parse_elf(symbols)?;
        let cartridge = gba_image::ExecutableRom::new(&elf, rom)?;
        let map = ExecutableMap::new(cartridge.image_bytes(), cartridge.code_windows())?
            .with_scopes(scopes.to_vec());
        let queried = entries
            .clone()
            .map(|at| at.pc | u64::from(at.context == THUMB))
            .collect::<Vec<_>>();
        if !queried.is_empty() {
            let selection = cartridge.select(&[], &queried, None)?;
            if let Some(at) = entries.into_iter().find(|at| !selection.roots.contains(at)) {
                return Err(format!(
                    "entry mode disagrees with ELF mapping at {}",
                    Pc::from(*at)
                ));
            }
            for &at in selected {
                input.roots.insert(
                    at,
                    selection
                        .names
                        .get(&at)
                        .cloned()
                        .unwrap_or_else(|| root_name(at, ctx.project)),
                );
            }
        }
        if selected.is_empty() {
            input.roots.clone_from(&names);
        }
        input.image.origin = "GBA cartridge ELF typed executable ROM symbols and ARM/Thumb mapping symbols; symbol extents when nonzero; readonly ELF/ROM agreement excludes cartridge header and GPIO";
        let data = ir_image::cartridge::data_ranges(&elf);
        input.data_ranges = &data;
        input.objects = loaded
            .symbols()
            .objects()
            .iter()
            .map(|o| ir_index::ObjectName {
                base: o.base,
                size: o.size,
                name: o.name.clone(),
                provenance: Some(ir_index::ObjectProvenance::Elf),
            })
            .collect();
        return analyze(ctx, input, &|root, at| map.decode_scoped(root, at, lifter));
    }
    let decoder = Decoder {
        bytes: rom,
        admitted: BTreeSet::new(),
        project: ctx.project,
    };
    for &at in entries {
        if decoder.window(at).is_none()
            || ctx
                .project
                .is_some_and(|p| !p.manifest.code.is_empty() && !p.admits_code(at, 1))
        {
            return Err(format!(
                "entry {} outside admitted raw ROM code",
                Pc::from(at)
            ));
        }
        input.roots.insert(at, root_name(at, ctx.project));
    }
    let decoder = Mutex::new(decoder);
    analyze(ctx, input, &|root, at| {
        let mut decoder = decoder
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if root == at {
            decoder.admitted.clear();
            decoder.admitted.insert(root);
        }
        decoder.decode(at, lifter)
    })
}

pub(super) fn fixture(
    ctx: &Context<'_>,
    fixture: &Fixture<'_>,
    boot: Option<BootView<'_>>,
) -> Result<IndexBuildResult, String> {
    let ranges = fixture.decode_ranges();
    let selected = &ctx.request.options.roots;
    let entries = if selected.is_empty() {
        &fixture.roots
    } else {
        selected
    };
    let mut roots = BTreeMap::new();
    for &at in entries {
        if fixture.code_window(at).is_none() {
            return Err(format!("entry {} outside fixture code", Pc::from(at)));
        }
        roots.insert(
            at,
            fixture
                .names
                .get(&at)
                .cloned()
                .unwrap_or_else(|| format!("{:#x}", at.pc)),
        );
    }
    let boot = match (boot, ctx.project) {
        (Some(_), Some(project)) => Some(BootView::linked_fixture(
            fixture.readonly[0].1,
            Some(project),
            ctx.request.options,
        )?),
        (boot, _) => boot,
    };
    let (extent, data_ranges) = if boot.is_some() {
        let (start, bytes) = fixture.readonly[0];
        let end = start + bytes.len() as u64;
        let mut data = Vec::new();
        let mut cursor = start;
        for r in &ranges {
            if cursor < r.start {
                data.push((cursor, r.start));
            }
            cursor = r.end;
        }
        if cursor < end {
            data.push((cursor, end));
        }
        ((start, end), data)
    } else {
        let mut ranges: Vec<_> = fixture
            .readonly
            .iter()
            .map(|&(start, bytes)| (start, start + bytes.len() as u64))
            .collect();
        ranges.sort_unstable();
        ((0, 0), ranges)
    };
    let aligned = arch_gba::assume_aligned_loads();
    let lifter: &dyn Lifter = if ctx.request.options.gba_loads == GbaLoadPolicy::AssumeAligned {
        &aligned
    } else {
        fixture.lifter
    };
    analyze(
        ctx,
        Input {
            target: fixture.target,
            image: Image {
                origin: boot
                    .as_ref()
                    .map_or_else(|| fixture.origin(), |v| v.origin.as_ref()),
                digest: &fixture.digest,
                placement: boot
                    .as_ref()
                    .map_or(ImagePlacement::Unmapped, |v| v.placement),
                readonly: boot.as_ref().map_or(&fixture.readonly, |v| &v.readonly),
            },
            roots,
            names: &fixture.names,
            objects: Vec::new(),
            decode_admission: DecodeAdmission {
                ranges: &ranges,
                ..Default::default()
            },
            entry_coverage: false,
            verified_entry: &|at| boot.is_none() && fixture.roots.contains(&at),
            extent,
            exports: Vec::new(),
            imports: Vec::new(),
            dispatch_data: &[],
            data_ranges: &data_ranges,
            initial_data: &[],
            leaf_vtables: None,
            rtti_truncated: false,
            local_tables: None,
        },
        &|_, at| {
            if boot.is_some() {
                ir_image::fixture::n64::decode_with_contract(
                    fixture.readonly[0].1,
                    at,
                    code_end(&ranges, at).map(arch_common::StaticVa),
                    ctx.request.options.assume_aligned_loads.into(),
                )
            } else {
                fixture.decode(at, lifter)
            }
        },
    )
}

const BOOT_DECODE_ONLY: &str = "n64_rom_normalized_z64_boot_decode_only";

pub fn code_end(code: &[CodeRange], addr: Address) -> Option<u64> {
    if addr.context != MIPS || !addr.pc.is_multiple_of(4) {
        return None;
    }
    let word_end = addr.pc.checked_add(4)?;
    let end =
        code.partition_point(|range| (range.context, range.start) <= (addr.context.0, addr.pc));
    let range = code.get(end.checked_sub(1)?)?;
    (range.context == addr.context.0 && word_end <= range.end).then_some(range.end)
}

/// Borrowed `(guest_start, bytes)` N64 boot payload subranges.
pub type BootSpans<'a> = Vec<(u64, &'a [u8])>;

/// Extract opt-in immutable boot subranges declared by an N64 project manifest.
///
/// Returns `Ok(None)` when the project does not enable `immutable-boot-ranges`.
pub fn n64_boot_subranges<'a>(
    project: Option<&Project>,
    rom: Option<&'a ir_image::n64::Image>,
) -> Result<Option<BootSpans<'a>>, String> {
    let Some(project) = project.filter(|p| {
        p.manifest
            .contracts
            .iter()
            .any(|c| c == "immutable-boot-ranges")
    }) else {
        return Ok(None);
    };
    let rom = rom.ok_or_else(|| String::from("immutable-boot-ranges requires a boot ROM"))?;
    let mut admitted = Vec::new();
    for r in project
        .manifest
        .memory
        .iter()
        .filter(|r| r.kind == MemoryKind::Immutable)
    {
        let bytes = rom.payload_slice(r.start..r.end).ok_or_else(|| {
            format!(
                "immutable range [{:#x}, {:#x}) outside mapped boot payload",
                r.start, r.end
            )
        })?;
        admitted.push((r.start, bytes));
    }
    if admitted.is_empty() {
        return Err(String::from(
            "immutable-boot-ranges needs at least one immutable memory range",
        ));
    }
    Ok(Some(admitted))
}

pub(super) fn restrict_project(
    image: &AdmittedImage,
    project: Option<&mut Project>,
    diagnostics: &mut Vec<IndexDiagnostic>,
) {
    let Some(project) = project else { return };
    let code = project.intersect_code(image.executable().ranges());
    for (addr, _) in project
        .entries
        .extract_if(.., |&addr, _| code_end(&code, addr).is_none())
    {
        diagnostics.push(IndexDiagnostic::IgnoredEntry(addr.into()));
    }
    for hint in project.targets.extract_if(.., |hint| {
        code_end(&code, hint.source).is_none() || code_end(&code, hint.target).is_none()
    }) {
        diagnostics.push(IndexDiagnostic::IgnoredTarget {
            source: hint.source.into(),
            target: hint.target.into(),
        });
    }
}

/// One admitted boot view for inspection, dossier generation, and indexing.
/// The mapping is not an immutable-data authority: only these spans are.
pub struct BootView<'a> {
    pub origin: std::borrow::Cow<'static, str>,
    pub placement: ImagePlacement,
    pub readonly: BootSpans<'a>,
}

impl<'a> BootView<'a> {
    pub fn rom(
        rom: &'a BootRom,
        project: Option<&Project>,
        opts: &super::IndexBuildOptions,
    ) -> Result<Self, String> {
        let payload = rom.kernel_range();
        let mut subranges = n64_boot_subranges(project, Some(rom))?;
        let immutable = opts.n64_immutable_payload;
        if !opts.n64_immutable_rodata.is_empty() {
            if immutable
                || subranges.is_some()
                || project.is_some_and(|p| !p.manifest.memory.is_empty())
            {
                return Err(
                "n64_immutable_rodata conflicts with immutable payload or project memory ranges"
                    .into(),
            );
            }
            let mut spans = Vec::new();
            let mut sorted = opts.n64_immutable_rodata.clone();
            sorted.sort_unstable_by_key(|r| (r.start, r.end));
            let mut last = payload.start;
            for range in sorted {
                if range.start < last || range.is_empty() {
                    return Err("empty, inverted or overlapping N64 immutable boot ranges".into());
                }
                last = range.end;
                let start = range.start;
                let bytes = rom
                    .payload_slice(range)
                    .ok_or("N64 immutable boot range outside mapped payload")?;
                spans.push((start, bytes));
            }
            subranges = Some(spans);
        }
        if immutable && subranges.is_some() {
            return Err(
            "immutable boot payload conflicts with the project's immutable-boot-ranges contract"
                .into(),
        );
        }
        if opts.n64_seed_parameter_tables
            && (project.is_none_or(|p| p.manifest.code.is_empty()) || subranges.is_none())
        {
            return Err(
            "n64_seed_parameter_tables requires explicit project code and immutable-boot-ranges"
                .into(),
        );
        }

        let readonly = if let Some(spans) = subranges {
            spans
        } else if immutable {
            let full = [(payload.start, rom.payload())];
            project
                .filter(|p| !p.manifest.memory.is_empty())
                .map_or_else(|| full.to_vec(), |p| p.readonly(&full))
        } else {
            Vec::new()
        };
        let full_payload = immutable && readonly.as_slice() == [(payload.start, rom.payload())];
        Ok(Self::mapped(payload.start, readonly, full_payload, None))
    }

    pub fn linked_fixture(
        bytes: &'a [u8],
        project: Option<&Project>,
        opts: &super::IndexBuildOptions,
    ) -> Result<Self, String> {
        if opts.n64_immutable_payload
            || !opts.n64_immutable_rodata.is_empty()
            || opts.n64_seed_parameter_tables
            || n64_boot_subranges(project, None)?.is_some()
        {
            return Err(
                "N64 boot memory switches require a ROM, not the immutable linked fixture".into(),
            );
        }
        let start = ir_image::fixture::n64::CODE;
        let ranges = [(start, bytes)];
        let readonly = project
            .filter(|p| !p.manifest.memory.is_empty())
            .map_or_else(|| ranges.to_vec(), |p| p.readonly(&ranges));
        Ok(Self::mapped(
            start,
            readonly,
            false,
            Some("n64_linked_fixture_image"),
        ))
    }

    fn mapped(
        entry: u64,
        readonly: BootSpans<'a>,
        full_payload: bool,
        fixture: Option<&'static str>,
    ) -> Self {
        let effective_readonly = readonly.as_slice();
        let restricted_boot = !effective_readonly.is_empty() && !full_payload;
        let origin = if let Some(name) = fixture {
            name.into()
        } else if restricted_boot {
            use std::fmt::Write as _;
            let mut key = String::from("immutable_boot_ranges:");
            for &(start, bytes) in effective_readonly {
                write!(key, "[{start:#x},{:#x})", start + bytes.len() as u64)
                    .expect("String write");
            }

            std::borrow::Cow::Owned(key)
        } else if full_payload {
            "immutable_boot_payload".into()
        } else {
            BOOT_DECODE_ONLY.into()
        };
        let boot_memory = if restricted_boot {
            let geometry: Vec<_> = effective_readonly
                .iter()
                .flat_map(|&(start, bytes)| {
                    start
                        .to_le_bytes()
                        .into_iter()
                        .chain((bytes.len() as u64).to_le_bytes())
                })
                .collect();
            BootMemory::ImmutableRanges {
                ranges_sha1: arch_common::image_sha1(&geometry),
            }
        } else if full_payload {
            BootMemory::ImmutablePayload
        } else {
            BootMemory::Mutable
        };

        Self {
            origin,
            placement: ImagePlacement::MappedBoot {
                entry,
                memory: boot_memory,
            },
            readonly,
        }
    }
}

pub(super) fn n64(
    ctx: &Context<'_>,
    loaded: &AdmittedImage,
    rom: &BootRom,
) -> Result<IndexBuildResult, String> {
    let opts = ctx.request.options;
    let project = ctx.project;
    let payload = rom.kernel_range();
    let ranges = loaded.executable().ranges();
    let declared_code = project
        .filter(|p| !p.manifest.code.is_empty())
        .map(|p| p.intersect_code(ranges));
    let code = declared_code.as_deref().unwrap_or(ranges);
    let mut roots = BTreeMap::new();
    let selected = if opts.roots.is_empty() {
        std::slice::from_ref(&rom.entry)
    } else {
        &opts.roots
    };
    for &at in selected {
        if at.context == MIPS_FR1 {
            return Err("N64 FR1 (context 1) lifting/indexing is not yet supported".into());
        }
        if code_end(code, at).is_none() {
            return Err(format!("entry {} outside mapped boot code", Pc::from(at)));
        }
        roots.insert(
            at,
            project
                .and_then(|p| p.function_name(at))
                .map_or_else(|| format!("{:#x}", at.pc), str::to_owned),
        );
    }
    let view = BootView::rom(rom, project, opts)?;

    let mut data_ranges = Vec::new();
    let mut start = payload.start;
    for r in declared_code.as_deref().unwrap_or_default() {
        if start < r.start {
            data_ranges.push((start, r.start));
        }
        start = start.max(r.end);
    }
    if start < payload.end {
        data_ranges.push((start, payload.end));
    }
    analyze(
        ctx,
        Input {
            target: loaded.target(),
            image: Image {
                origin: &view.origin,
                digest: loaded.digest(),
                placement: view.placement,
                readonly: &view.readonly,
            },
            roots,
            names: &BTreeMap::new(),
            objects: Vec::new(),
            decode_admission: DecodeAdmission {
                ranges,
                ..Default::default()
            },
            entry_coverage: false,
            verified_entry: &|_| false,
            extent: (payload.start, payload.end),
            exports: Vec::new(),
            imports: Vec::new(),
            dispatch_data: &[],
            data_ranges: &data_ranges,
            initial_data: &[],
            leaf_vtables: None,
            rtti_truncated: false,
            local_tables: None,
        },
        &|_, at| {
            let Some(end) = code_end(code, at) else {
                return Ok(None);
            };
            rom.decode_with_contract(at, Some(arch_common::StaticVa(end)), opts.assume_aligned_loads.into())
        },
    )
}
