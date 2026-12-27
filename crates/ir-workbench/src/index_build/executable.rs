//! Executable admission for static dispatch. Synthetic loader words may
//! identify imported calls but never enter concrete numerical proofs.
use super::{Context, DecodeAdmission, Image, ImportRef, IndexBuildResult, Input, analyze};
use arch_common::{Lifted, Lifter, registers::x86::LONG};
use ir_analysis::project::Project;
use ir_core::provenance::Address;
use ir_image::{AdmittedImage, ImageBytes, LoadedExecutable, ReadonlyPurpose, elf, pe};
use ir_index::{ObjectName, ObjectProvenance, whole};
use ir_passes::ReadOnlyImage;
use std::collections::{BTreeMap, BTreeSet};

fn pe_entry(image: &pe::Executable, export: &pe::Export) -> Option<Address> {
    let pe::ExportTarget::Address(pc) = export.target else {
        return None;
    };
    let entry = Address { context: LONG, pc };
    image.functions.contains_key(&entry).then_some(entry)
}

/// Scoped ELF decoding, rejecting partial as well as complete loader-slot overlaps.
pub fn admitted_elf_decode(
    image: &elf::Executable,
    root: Address,
    at: Address,
    lifter: &dyn Lifter,
) -> Result<Option<Lifted>, String> {
    ir_image::guard_instruction(
        |len| image.overlaps_unverified_bytes(at.pc, len),
        || crate::claim::receipts::elf_decode(image, root, at, lifter),
        |_| Err("instruction overlaps unverified loader bytes".into()),
    )
}

/// The PE call projection is scoped to the project's admitted immutable bytes.
pub struct PeDecoder<'a> {
    image: &'a pe::Executable,
    catalog: Option<pe::LeafCatalog<'a>>,
    readonly: ReadOnlyImage<'a>,
    lifter: &'a dyn Lifter,
    project: Option<&'a Project>,
}

impl<'a> PeDecoder<'a> {
    pub fn new(
        image: &'a pe::Executable,
        readonly: &'a [(u64, &'a [u8])],
        lifter: &'a dyn Lifter,
        project: Option<&'a Project>,
    ) -> Result<Self, String> {
        Ok(Self {
            image,
            catalog: None,
            readonly: ReadOnlyImage::new(readonly)?,
            lifter,
            project,
        })
    }

    pub fn decode(
        &self,
        root: Address,
        at: Address,
        purpose: ReadonlyPurpose,
    ) -> Result<Option<Lifted>, String> {
        // A data binding is never instruction evidence: even an immediate
        // that only partly overlaps a patched slot must remain unavailable.
        let mut unit = match &self.catalog {
            Some(catalog) => catalog.decode(root, at, self.lifter)?,
            None => self.image.decode_admitted(root, at, self.lifter)?,
        };
        if purpose == ReadonlyPurpose::StaticDispatch
            && !self.image.imports.is_empty()
            && let Some(unit) = &mut unit
            && let arch_common::Transfer::DirectCall(call) = &mut unit.exits.transfer
            && let Some(target) = self
                .bound_thunk(Some(at), call.target)
                .filter(|target| *target != call.target)
        {
            // Discovery links the call through this metadata. Its machine
            // push of the caller's return address and its original PC stay intact.
            call.original_target = Some(call.target);
            call.target = target;
        }
        Ok(unit)
    }

    /// A called IAT thunk is transparent only for an exact immutable
    /// `jmp qword ptr [rip+disp32]` (optionally preceded by ENDBR64) to a
    /// known bound import. No other instructions or mutable reads are elided.
    /// Without a call source this is an initializer observation: require
    /// the unprefixed form and a file-backed, non-writable code and IAT pair.
    fn bound_thunk(&self, source: Option<Address>, stub: Address) -> Option<Address> {
        if stub.context != LONG {
            return None;
        }
        let end = self.image.code_end(stub.pc)?;
        let bytes = self.immutable_bytes(stub.pc)?;
        let jump = if source.is_some() {
            bytes
                .strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa])
                .unwrap_or(bytes)
        } else {
            bytes
        };
        let [0xff, 0x25, displacement @ ..] = jump.get(..6)? else {
            return None;
        };
        let len = (bytes.len() - jump.len()) as u64 + 6;
        let next = stub.pc.checked_add(len)?;
        if next > end
            || self.image.overlaps_import_slot(stub.pc, len as usize)
            || self.project.is_some_and(|p| {
                let jump = Address {
                    pc: next - 6,
                    ..stub
                };
                p.contracts.contains_key(&stub)
                    || (!p.manifest.code.is_empty() && !p.admits_code(stub, len))
                    || p.targets.iter().any(|hint| {
                        source == Some(hint.source) || [stub, jump].contains(&hint.source)
                    })
            })
        {
            return None;
        }
        let slot =
            next.wrapping_add_signed(i64::from(i32::from_le_bytes(displacement.try_into().ok()?)));
        self.immutable_bytes(slot)?.get(..8)?;
        if source.is_none() && !self.image.initial_thunk_pair(stub.pc, slot) {
            return None;
        }
        Some(Address {
            context: LONG,
            pc: self.image.eager_binding(slot)?,
        })
    }

    fn immutable_bytes(&self, at: u64) -> Option<&[u8]> {
        let ranges = self.readonly.ranges();
        let index = ranges
            .partition_point(|&(base, _)| base <= at)
            .checked_sub(1)?;
        let (base, bytes) = ranges[index];
        bytes.get(usize::try_from(at - base).ok()?..)
    }
}

fn elf_rtti(
    image: &elf::Executable,
    readonly: &[(u64, &[u8])],
) -> Result<ir_index::whole::rtti::RttiObjects, String> {
    let immutable = ReadOnlyImage::new(readonly)?;
    Ok(ir_index::whole::rtti::itanium_objects(
        &immutable,
        image.data_ranges(),
        |at| image.code_end(at).is_some() || image.imports.contains_key(&at),
        |slot, value| image.imported_typeinfo_vptr(slot, value),
    ))
}

fn pe_rtti(
    image: &pe::Executable,
    readonly: &ReadOnlyImage<'_>,
    data_ranges: &[(u64, u64)],
) -> ir_index::whole::rtti::RttiObjects {
    ir_index::whole::rtti::msvc_objects(
        readonly,
        data_ranges,
        image.base(),
        |at| image.code_end(at).is_some() || image.imports.contains_key(&at),
        |at| image.initial_data(at),
    )
}

/// An index's known initial data must not overlap its immutable view.
pub fn initial_for_index<'a>(
    mut initial: Vec<(u64, &'a [u8])>,
    readonly: &[(u64, &[u8])],
) -> Vec<(u64, &'a [u8])> {
    let mut split = Vec::new();
    initial.retain_mut(|span| {
        let (base, bytes) = *span;
        let end = base + bytes.len() as u64;
        let mut start = base;
        let mut first = None;
        let mut keep = |lo, hi| {
            if lo < hi {
                let part = (lo, &bytes[(lo - base) as usize..(hi - base) as usize]);
                if first.is_none() {
                    first = Some(part);
                } else {
                    split.push(part);
                }
            }
        };
        let overlap = readonly.partition_point(|&(at, bytes)| at + bytes.len() as u64 <= base);
        for &(at, bytes) in &readonly[overlap..] {
            if at >= end {
                break;
            }
            keep(start, at);
            start = at + bytes.len() as u64;
        }
        keep(start, end);
        if let Some(first) = first {
            *span = first;
            true
        } else {
            false
        }
    });
    if !split.is_empty() {
        initial.append(&mut split);
        initial.sort_unstable_by_key(|&(base, _)| base);
    }
    initial
}

fn names(
    functions: &BTreeMap<Address, (String, u64)>,
    imports: &BTreeMap<u64, String>,
) -> BTreeMap<Address, String> {
    let mut names: BTreeMap<_, _> = functions
        .iter()
        .map(|(&at, (name, _))| (at, name.clone()))
        .collect();
    for (&pc, name) in imports {
        names
            .entry(Address { context: LONG, pc })
            .or_insert_with(|| name.clone());
    }
    names
}

fn entries(
    selected: &[Address],
    starts: &BTreeSet<Address>,
    names: &BTreeMap<Address, String>,
    code_end: impl Fn(u64) -> Option<u64>,
) -> Result<BTreeMap<Address, String>, String> {
    let label = |&at: &Address| {
        (
            at,
            names
                .get(&at)
                .cloned()
                .unwrap_or_else(|| format!("{:#x}", at.pc)),
        )
    };
    if selected.is_empty() {
        return Ok(starts.iter().map(label).collect());
    }
    for &at in selected {
        if at.context != LONG || code_end(at.pc).is_none() {
            return Err(format!(
                "entry {:#x} is outside the executable code; check context and load base",
                at.pc
            ));
        }
    }
    Ok(selected.iter().map(label).collect())
}

pub(super) fn build(ctx: &Context<'_>, loaded: &AdmittedImage) -> Result<IndexBuildResult, String> {
    let options = ctx.request.options;
    let target = loaded.target();
    let digest = loaded.digest();
    let placement = crate::claim::index_placement(loaded.mapping().placement());
    let ranges = loaded.executable().ranges();
    let scopes = loaded.executable().scopes();
    let dispatch = loaded.static_dispatch();
    let readonly = dispatch.spans();
    let selected = &options.roots;
    let mut objects: Vec<_> = loaded
        .symbols()
        .objects()
        .iter()
        .map(|symbol| {
            let provenance = if matches!(loaded.bytes(), ImageBytes::Pe(_)) {
                ObjectProvenance::PeImport
            } else if symbol.import {
                ObjectProvenance::ElfImport
            } else {
                ObjectProvenance::Elf
            };
            ObjectName {
                base: symbol.base,
                size: symbol.size,
                name: symbol.name.clone(),
                provenance: Some(provenance),
            }
        })
        .collect();
    match loaded.bytes() {
        ImageBytes::Elf(image) => {
            let lifter = elf::analysis_lifter(ctx.mxcsr);
            let executable = LoadedExecutable::Elf(image);
            let numeric = executable.numeric_subset(ctx.project);
            let mappings = loaded.mapping().file_mappings();
            let dispatch_data: Vec<_> = readonly
                .iter()
                .filter_map(|&(base, bytes)| {
                    let end = base.checked_add(bytes.len() as u64)?;
                    (!mappings
                        .iter()
                        .any(|m| m.guest.pc < end && base < m.guest.pc + m.len))
                    .then_some((base, end))
                })
                .collect();
            let data_ranges = image.data_ranges();

            let rtti = elf_rtti(image, readonly)?;
            objects.extend(rtti.objects);
            let starts = image
                .functions
                .keys()
                .copied()
                .chain([image.entry])
                .chain(
                    image
                        .exports
                        .values()
                        .flatten()
                        .map(|&pc| Address { context: LONG, pc }),
                )
                .chain(
                    image
                        .constructors
                        .iter()
                        .chain(image.unwind.keys())
                        .map(|&pc| Address { context: LONG, pc }),
                )
                .filter(|at| image.code_end(at.pc).is_some())
                .collect();

            let exports = image
                .exports
                .iter()
                .map(|(name, &pc)| ir_index::Export {
                    name: Some(name.clone()),
                    ordinal: None,
                    entry: pc.map(|pc| Address { context: LONG, pc }.into()),
                    forward: None,
                    summary: None,
                })
                .collect();
            let import_refs = image
                .imports
                .iter()
                .map(|(&pc, name)| ImportRef {
                    at: Address { context: LONG, pc },
                    library: None,
                    name: Some(name.clone()),
                    ordinal: None,
                })
                .collect();
            let local_tables = ir_analysis::discover::LocalTables {
                instruction_starts: &|root| image.local_instruction_starts(root),
                data_range: &|base, stop| image.table_data_range(base, stop),
            };

            let names = names(&image.functions, &image.imports);
            let roots = entries(selected, &starts, &names, |at| image.code_end(at))?;
            let origin = image.origin(ctx.mxcsr);
            analyze(
                ctx,
                Input {
                    target,
                    image: Image {
                        origin: &origin,
                        digest,
                        placement,
                        readonly,
                    },
                    decode_admission: DecodeAdmission {
                        ranges,
                        scopes,
                        numeric_readonly: numeric.as_deref(),
                        executable: Some(executable),
                        ..Default::default()
                    },
                    entry_coverage: image.entry_coverage && selected.is_empty(),
                    roots,
                    verified_entry: &|at| starts.contains(&at),
                    names: &names,
                    objects,
                    extent: image.image(),
                    exports,
                    imports: import_refs,
                    dispatch_data: &dispatch_data,
                    data_ranges,
                    leaf_vtables: None,
                    rtti_truncated: rtti.truncated,
                    initial_data: &initial_for_index(image.initial_data_spans(), readonly),
                    local_tables: Some(local_tables),
                },
                &|root, at| admitted_elf_decode(image, root, at, &lifter),
            )
        }
        ImageBytes::Pe(image) => {
            let lifter = pe::analysis_lifter(ctx.mxcsr);
            let names = names(&image.functions, &image.imports);
            let roots = entries(selected, &image.roots, &names, |at| image.code_end(at))?;
            // Restricted builds cannot see every constructor, member or instruction boundary.
            // A pack confined to bound import slots replaces no executable
            // bytes and does not change the loader's instruction boundaries.
            let full_image = ctx.project.is_none_or(|project| {
                project.manifest.code.is_empty()
                    && project.manifest.memory.is_empty()
                    && project.entries.is_empty()
                    && project.targets.is_empty()
                    && project.contracts.values().any(|c| c.allocator.is_some())
                    && project
                        .contracts
                        .keys()
                        .all(|a| a.context == LONG && image.imports.contains_key(&a.pc))
            });
            // A catalog-only run still needs to recognize valid intervening
            // leaf bodies when validating the prefix of a known method.
            let check_layouts = selected.is_empty() && full_image;

            let leaf_enabled = check_layouts && options.max_functions.is_none();
            let executable = LoadedExecutable::Pe(image);
            let numeric = executable.numeric_subset(ctx.project);
            let clipped = crate::workspace::Identity::image(loaded)
                .bind(ctx.project)?
                .readonly(readonly);
            let mut decoder = PeDecoder::new(image, &clipped, &lifter, ctx.project)?;
            decoder.catalog = check_layouts.then(|| pe::LeafCatalog::new(image));
            let data_ranges = image.data_ranges();
            let rtti = pe_rtti(image, &decoder.readonly, &data_ranges);
            objects.extend(rtti.objects);
            let exports = image
                .exports
                .iter()
                .map(|export| ir_index::Export {
                    name: export.name.clone(),
                    ordinal: Some(export.ordinal),
                    entry: pe_entry(image, export).map(Into::into),
                    forward: match &export.target {
                        pe::ExportTarget::Forwarder(to) => Some(to.clone()),
                        pe::ExportTarget::Address(_) => None,
                    },
                    summary: None,
                })
                .collect();
            let import_refs = image
                .import_table()
                .iter()
                .map(|import| ImportRef {
                    at: Address {
                        context: LONG,
                        pc: import.address,
                    },
                    library: Some(import.dll.clone()),
                    name: match &import.name {
                        pe::ImportName::Name(name) => Some(name.clone()),
                        pe::ImportName::Ordinal(_) => None,
                    },
                    ordinal: match import.name {
                        pe::ImportName::Ordinal(n) => Some(u32::from(n)),
                        pe::ImportName::Name(_) => None,
                    },
                })
                .collect();

            let thunk = |stub| decoder.bound_thunk(None, stub);
            let word = |slot| {
                decoder.immutable_bytes(slot)?.get(..8)?;
                image.table_word(slot)
            };
            let leaf_end = |entry| decoder.catalog.as_ref()?.leaf_end(entry);
            let leaf_vtables = Some((
                whole::LeafVtables {
                    word: &word,
                    leaf_end: &leaf_end,
                },
                leaf_enabled,
            ));
            let origin = image.origin(ctx.mxcsr);
            analyze(
                ctx,
                Input {
                    target,
                    image: Image {
                        origin: &origin,
                        digest,
                        placement,
                        readonly,
                    },
                    decode_admission: DecodeAdmission {
                        ranges,
                        scopes,
                        guard_dispatch: image.guard_dispatch,
                        numeric_readonly: numeric.as_deref(),
                        executable: Some(executable),
                        initial_thunk: Some(whole::InitialThunk(&thunk)),
                    },
                    // PE TLS and exception callbacks do not exhaust the entry inventory.
                    entry_coverage: false,
                    roots,
                    verified_entry: &|at| image.roots.contains(&at),
                    names: &names,
                    objects,
                    extent: image.image(),
                    exports,
                    imports: import_refs,
                    dispatch_data: &image.dispatch_data(),
                    data_ranges: &data_ranges,
                    local_tables: None,
                    leaf_vtables,
                    rtti_truncated: rtti.truncated,
                    initial_data: &initial_for_index(image.initial_data_spans(), readonly),
                },
                &|root, at| decoder.decode(root, at, ReadonlyPurpose::StaticDispatch),
            )
        }
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => unreachable!("x86 input"),
    }
}

#[test]
fn initializer_spans_keep_only_bytes_outside_the_immutable_view() {
    let writable = vec![
        (0x1000, &b"abcdefgh"[..]),
        (0x2000, b"ijkl"),
        (0x3000, b"mnop"),
    ];
    let readonly = [
        (0x0fff, &b"za"[..]),
        (0x1003, b"de"),
        (0x1007, b"h"),
        (0x2000, b"ijkl"),
    ];
    assert_eq!(
        initial_for_index(writable, &readonly),
        [(0x1001, &b"bc"[..]), (0x1005, b"fg"), (0x3000, b"mnop")]
    );
}
