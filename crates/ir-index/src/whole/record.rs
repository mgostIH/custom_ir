use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fmt::Write as _,
};

use arch_common::Abi;
use ir_core::{
    ast::{BlockId, Function, Op, RegId, Term, TrapReason, Width},
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Provenance, Site},
};

use ir_analysis::{AccessKind, Analysis, Node, StridedAccess, effects::{CauseSites, Effects, GroundedAccess, Link, MemoryRegion, Place, RegionBase, RegionEffects, RelativePlaces, SlotBase, Truncation, UnknownCause}, value::AbsVal, layout::{FieldGroup, Layout, LayoutField, ScalarKind, ShapeId}, stride::{AddressArithmetic, IndexKind}};
use ir_analysis::globals::Accesses;
use crate::{Access, AccessIndexKind, ArgumentOrigin, CallerArgument, DelegatedAccess, EffectFlags, summary::{Analysis as RowAnalysis, FunctionIdentity, LocalFacts, Transfers, RetainedMachineEvidence, ComponentNotes}, LinkModeEffects, MAX_ARGUMENT_CONSTANTS, MAX_ARGUMENT_ORIGINS, MAX_RETURN_PLACES, OriginKind, PlaceCell, PlaceRoot, PortScalar, PortTransferUse, PortType, RegisterFact, RegularAccess, ReturnOrigin, ReturnPlace, ReturnRemainder, Shape, ShapeField, ShapeFieldGroup, ShapeRef, ShapeRegion, VIA_CALL_TRUNCATED};
use ir_analysis::Pc;

fn pop_bx(abi: &Abi<'_>, inst: &ir_core::provenance::SourceInst, sites: &Provenance) -> bool {
    if !matches!(abi.return_address, arch_common::ReturnAddress::Interwork { reg: arch_common::registers::gba::LR })
        || inst.address.context != arch_common::registers::gba::THUMB { return false; }
    let [lo, 0x47] = *inst.bytes else { return false };
    if lo & !0x38 != 0 { return false; }
    let mask = 1u8 << (lo >> 3);
    sites.iter().any(|(site, sources)| matches!(site, Site::Inst(..))
        && matches!(sources.as_ref(), [pop] if pop.address.context == inst.address.context
            && pop.address.pc.checked_add(2) == Some(inst.address.pc)
            && matches!(*pop.bytes, [regs, 0xbc] if regs & mask != 0)))
}

mod fields;
mod references;
pub(super) use references::{call_site_args, data_refs};

/// Whether the body itself holds a lifter placeholder for an instruction it
/// does not model.
pub(super) fn holds_unmodeled(f: &Function) -> bool {
    f.blocks.iter().any(|block| matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
        || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented))))
}

/// Delegated witnesses kept per function. Each is a few hundred JSON bytes, so
/// optional evidence alone keeps a record far below the index record limit.
pub(super) const MAX_DELEGATED_WITNESSES: usize = 4096;

/// Keep at most [`MAX_DELEGATED_WITNESSES`], round-robin over fields (region and
/// direction) in witness order: every field keeps one witness before any
/// keeps a second. Returns the kept witnesses in witness order and the omitted count.
fn bounded_witnesses(witnesses: &BTreeSet<GroundedAccess>) -> (Vec<&GroundedAccess>, usize) {
    let Some(omitted) = witnesses.len().checked_sub(MAX_DELEGATED_WITNESSES).filter(|&n| n != 0) else {
        return (witnesses.iter().collect(), 0);
    };
    let mut ranks = BTreeMap::<_, usize>::new();
    let mut ranked: Vec<_> = witnesses.iter().enumerate().map(|(order, w)| {
        let rank = ranks.entry((w.region, w.leaf.write)).or_default();
        *rank += 1;
        (*rank, order, w)
    }).collect();
    ranked.sort_unstable_by_key(|&(rank, order, _)| (rank, order));
    ranked.truncate(MAX_DELEGATED_WITNESSES);
    ranked.sort_unstable_by_key(|&(_, order, _)| order);
    (ranked.into_iter().map(|(_, _, w)| w).collect(), omitted)
}

/// One input register of a callee across its reachable known direct call
/// sites. Kept sets are the smallest keys, so they do not depend on the order
/// in which callers were analyzed.
#[derive(Default)]
pub(super) struct ArgumentUse {
    sites: u32,
    /// `None` before any site; `Some(None)` once a site was untracked or the
    /// widths disagreed.
    value: Option<Option<AbsVal>>,
    constants: BTreeSet<u64>,
    constants_truncated: bool,
    nonconstant: u32,
    /// Sites and joined index bounds per origin; bounds end once a site has none.
    origins: BTreeMap<ArgumentOrigin, (u32, Option<(u64, u64)>)>,
    origins_truncated: bool,
}

impl ArgumentUse {
    pub(super) fn resume(arg: CallerArgument) -> Self {
        Self {
            sites: arg.sites,
            value: Some(arg.value.and_then(RegisterFact::domain)),
            constants: arg.constants.into_iter().collect(),
            constants_truncated: arg.constants_truncated,
            nonconstant: arg.nonconstant_sites,
            origins: arg.origins.into_iter().map(|origin| {
                (ArgumentOrigin { sites: 0, bounds: None, ..origin }, (origin.sites, origin.bounds))
            }).collect(),
            origins_truncated: arg.origins_truncated,
        }
    }

    pub(super) fn observe(&mut self, value: Option<AbsVal>, place: Option<Place>) {
        let value = value.filter(|value| *value != AbsVal::top(value.width()) && value.width().bits() <= 64);
        self.sites = self.sites.saturating_add(1);
        self.value = Some(match (self.value, value) {
            (None, value) => value,
            (Some(Some(prior)), Some(next)) if prior.width() == next.width() => Some(prior.join(next)),
            (Some(_), _) => None,
        });
        // A place and a bound that exclude each other are both proved, of a
        // site no run reaches: such a place names no constant of the register.
        let exact = value.and_then(AbsVal::unsigned).filter(|(lo, hi)| lo == hi).map(|(lo, _)| lo)
            .or_else(|| place.and_then(|place| match (place.base, place.stride) {
                (RegionBase::Global(address), None) => Some(address).filter(|&address| value.is_none_or(|value| value.contains(address))),
                _ => None,
            }));
        if let Some(constant) = exact {
            self.constants.insert(constant);
            if self.constants.len() > MAX_ARGUMENT_CONSTANTS {
                self.constants.pop_last();
                self.constants_truncated = true;
            }
            return;
        }
        self.nonconstant = self.nonconstant.saturating_add(1);
        let Some((origin, bounds)) = place.and_then(origin) else { return };
        if let Some((sites, joined)) = self.origins.get_mut(&origin) {
            *sites = sites.saturating_add(1);
            *joined = joined.zip(bounds).map(|((lo, hi), (a, b))| (lo.min(a), hi.max(b)));
        } else {
            self.origins.insert(origin, (1, bounds));
            if self.origins.len() > MAX_ARGUMENT_ORIGINS {
                self.origins.pop_last();
                self.origins_truncated = true;
            }
        }
    }

    /// `pointer`: the callee's types use the register as a pointer, so a
    /// strided sum passed in it is an element address.
    pub(super) fn finish(&self, register: u16, pointer: bool) -> CallerArgument {
        let element = |origin: &ArgumentOrigin| matches!(origin.kind, OriginKind::GlobalElement | OriginKind::CellElement);
        CallerArgument {
            register,
            sites: self.sites,
            value: self.value.flatten().and_then(|value| RegisterFact::new(register, value)),
            constants: self.constants.iter().copied().collect(),
            constants_truncated: self.constants_truncated,
            nonconstant_sites: self.nonconstant,
            origins: self.origins.iter().filter(|(origin, _)| pointer || !element(origin))
                .map(|(&origin, &(sites, bounds))| ArgumentOrigin { sites, bounds, ..origin }).collect(),
            origins_truncated: self.origins_truncated,
        }
    }
}

/// The origin a non-constant argument place names, keyed without its site
/// count or index bounds, and those bounds. A sum made in a sign-extended
/// word keeps that word's width; one with a displacement outside the word as
/// well has no single form, and an index over a register or frame base names
/// none.
fn origin(place: Place) -> Option<(ArgumentOrigin, Option<(u64, u64)>)> {
    let word = match place.arithmetic {
        AddressArithmetic::Native => 0,
        AddressArithmetic::SignExtended { word, outer_offset: 0 } => word.bits(),
        AddressArithmetic::SignExtended { .. } => return None,
    };
    let key = |kind, base, register| ArgumentOrigin {
        kind, base, register, offset: place.offset, stride: place.stride.map_or(0, |stride| stride.step), word, bounds: None, sites: 0,
    };
    let bounds = place.stride.and_then(|stride| stride.index_bounds);
    Some((match (place.base, place.stride) {
        (RegionBase::Loaded(cell), None) => key(OriginKind::LoadedWord, cell.address, 0),
        (RegionBase::Loaded(cell), Some(_)) => key(OriginKind::CellElement, cell.address, 0),
        (RegionBase::Global(address), Some(_)) => key(OriginKind::GlobalElement, address, 0),
        (RegionBase::Register(reg), None) => key(OriginKind::CallerParameter, 0, reg.0),
        (RegionBase::Stack, None) => ArgumentOrigin { offset: 0, word: 0, ..key(OriginKind::CallerFrame, 0, 0) },
        (RegionBase::Global(_), None) | (RegionBase::Register(_) | RegionBase::Stack, Some(_))
        | (RegionBase::Parameter(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_), _) => return None,
    }, bounds))
}

fn source(sources: &dyn ir_analysis::body::BodyTable<Provenance>, owner: Address, site: Site) -> Option<Pc> {
    // As with immutable-read evidence, an ambiguous bundle is not a single witness.
    match sources.get(&owner)?.get(&site)?.as_ref() {
        [inst] => Some(inst.address.into()),
        _ => None,
    }
}

/// The row form of a body's cause sites: an operation's witness as the
/// access witnesses are, a terminator's by its last instruction (a call).
fn cause_sites(sources: &dyn ir_analysis::body::BodyTable<Provenance>, owner: Address, sites: &CauseSites) -> crate::UnknownSites {
    let row = |list: &[(Site, UnknownCause)]| list.iter().map(|&(site, cause)| match site {
        Site::Inst(block, op) => crate::CauseSite {
            block: block.0, op: u32::try_from(op).ok(), cause, source: source(sources, owner, site),
        },
        Site::Term(block) => crate::CauseSite {
            block: block.0, op: None, cause,
            source: sources.get(&owner).and_then(|p| p.get(&site)).and_then(|bundle| bundle.last()).map(|inst| inst.address.into()),
        },
    }).collect();
    crate::UnknownSites {
        read: row(&sites.read), write: row(&sites.write),
        read_truncated: sites.read_truncated, write_truncated: sites.write_truncated,
    }
}

fn width_at(functions: &dyn ir_analysis::body::BodyTable<Function>, analysis: &Analysis, (owner, site): (Address, Site)) -> u16 {
    let Site::Inst(block, i) = site else { unreachable!("memory operation at terminator") };
    let addr = &functions[&owner].blocks[block.0 as usize].insts[i].args[0];
    analysis.ranges[&owner].operand(block, addr).expect("witness from reachable operation").width().bits()
}

fn signed_offset(bits: u16, value: u64) -> i64 {
    let shift = 64 - bits;
    ((value << shift) as i64) >> shift
}

fn sites<P>(accesses: &Accesses<P>) -> impl Iterator<Item = ((Address, Site), bool, &P)> {
    accesses.reads.iter().map(|(&at, access)| (at, false, access))
        .chain(accesses.writes.iter().map(|(&at, access)| (at, true, access)))
}

fn indexed_access(
    base: u64,
    offset: i64,
    field_offset: i64,
    address_bits: u16,
    cell_width: Option<u16>,
    obs: &StridedAccess,
) -> Access {
    Access {
        base,
        offset,
        field_offset: (field_offset != offset).then_some(field_offset),
        stride: obs.stride,
        width: obs.field.width.bits(),
        address_bits,
        arithmetic: obs.arithmetic,
        bounds: obs.count_bound,
        local_guard_upper: None,
        index_register: None,
        site: None,
        index_kind: Some(obs.index_kind.into()),
        write: obs.field.access == AccessKind::Store,
        cell: cell_width.is_some(),
        cell_width,
        source: None,
        places: 0,
        guarded: false,
        type_hint: None,
    }
}

/// The wire geometry of an access at `region` of `width` bits: a pointee
/// field of a loaded pointer cell, or a direct or strided access based at a
/// global address, measured from `anchor` where one is given.
fn region_geometry(region: &MemoryRegion, anchor: Option<u64>, width: Width, write: bool) -> Option<Access> {
    let access = Access {
        offset: region.offset,
        stride: region.stride.map_or(0, |stride| stride.step),
        width: width.bits(),
        address_bits: region.address_width.bits(),
        arithmetic: region.arithmetic,
        bounds: region.stride.and_then(|stride| stride.index_bounds),
        write,
        ..Access::default()
    };
    match region.base {
        RegionBase::Loaded(cell) => {
            // The field coordinate is relative to the loaded pointer; a word sum
            // without a single such coordinate is not a field witness.
            let field = region.arithmetic.object_offset(region.offset)?;
            Some(Access {
                base: cell.address,
                field_offset: (field != region.offset).then_some(field),
                cell: true,
                cell_width: Some(cell.width.bits()),
                ..access
            })
        }
        RegionBase::Global(address) => {
            // Any base and inner displacement with the same sum name the same
            // address: prefer the object the caller passed.
            let inner = match region.arithmetic {
                AddressArithmetic::Native => region.address_width,
                AddressArithmetic::SignExtended { word, .. } => word,
            };
            let modulus = u64::MAX >> (64 - region.address_width.bits());
            let base = anchor.filter(|&anchor| anchor <= modulus).unwrap_or(address);
            let sum = address.wrapping_add(region.offset as u64);
            Some(Access { base, offset: signed_offset(inner.bits(), sum.wrapping_sub(base)), ..access })
        }
        RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => None,
    }
}

/// The wire geometry of a witness placed at a call site.
fn delegated_geometry(witness: &GroundedAccess) -> Option<Access> {
    region_geometry(&witness.region, witness.anchor, witness.leaf.width, witness.leaf.write)
}

fn record_globals(
    fs: &dyn ir_analysis::body::BodyTable<Function>,
    sources: &dyn ir_analysis::body::BodyTable<Provenance>,
    analysis: &Analysis,
    layout: &Layout<'_>,
    region: &RegionEffects,
    records: &mut BTreeMap<Address, RowAnalysis>,
) {
    let globals = &region.globals;
    // This observes the local L1 sites, not the transitive regions in Effects. A
    // callee's region or field capability is not another access in its caller.
    let mut recorded = BTreeSet::new();
    let mut add = |(owner, site), mut access: Access| {
        recorded.insert((owner, site));
        if let Site::Inst(b, i) = site { access.site = Some((b.0, i as u32)); }
        access.source = source(sources, owner, site);
        if access.source.is_none() { access.local_guard_upper = None; }
        access.guarded = region.effects[&owner].guarded_sites.contains(&site);
        access.type_hint = payload_hint(fs, analysis, layout, owner, site);
        records.get_mut(&owner).expect("witness in analyzed function").local.accesses.push(access);
    };
    for cluster in &globals.clusters {
        for (&(address, width), field) in &cluster.direct {
            for (at, write, direct) in sites(field) {
                let base = direct.anchor.unwrap_or(address);
                let address_bits = width_at(fs, analysis, at);
                add(at, Access {
                    base,
                    offset: signed_offset(address_bits, address.wrapping_sub(base)),
                    width: width.bits(),
                    address_bits,
                    arithmetic: AddressArithmetic::Native,
                    write,
                    ..Access::default()
                });
            }
        }
        for fields in cluster.strided.values() {
            for field in fields.values() {
                for (at, _, indexed) in sites(field) {
                    let obs = &indexed.observation;
                    // The grouping coordinate is not necessarily the encoded base.
                    let base = obs.constant_base.expect("absolute indexed access");
                    let mut access = indexed_access(base, obs.offset, obs.field.offset, indexed.address_width.bits(), None, obs);
                    if obs.index_kind == IndexKind::Value && !access.write
                        && access.stride > 0 && matches!(access.width, 32 | 64) && let (owner, Site::Inst(block, _)) = at {
                        access.index_register = fields::index_lane(&fs[&owner], block, obs.index);
                        access.local_guard_upper = analysis.ranges[&owner].local_guard_upper(block, obs.index)
                            .filter(|&bound| access.bounds.is_some_and(|(_, hi)| hi <= bound));
                    }
                    add(at, access);
                }
            }
        }
    }
    for (key, cell) in &globals.pointer_cells {
        let cell_width = Some(key.width.bits());
        for (&(offset, width), field) in &cell.fields {
            for (at, write, _) in sites(field) {
                add(at, Access {
                    base: key.address,
                    offset,
                    width: width.bits(),
                    address_bits: width_at(fs, analysis, at),
                    arithmetic: AddressArithmetic::Native,
                    write,
                    cell: true,
                    cell_width,
                    ..Access::default()
                });
            }
        }
        for fields in cell.strided.values() {
            for (&(offset, _), field) in fields {
                for (at, _, indexed) in sites(field) {
                    let bits = indexed.address_width.bits();
                    let obs = &indexed.observation;
                    // The aggregate has translated the arithmetic bias from the
                    // local SSA base to the cell root. Translate the logical field
                    // by the same displacement (it can have a different bias).
                    let field_offset = signed_offset(bits, (offset as u64)
                        .wrapping_sub(obs.offset as u64).wrapping_add(obs.field.offset as u64));
                    add(at, indexed_access(key.address, offset, field_offset, bits, cell_width, obs));
                }
            }
        }
    }
    // Local operations the effect analysis placed and the site tables did
    // not observe: through a returned pointer, at one of several places, or
    // at a bounded index. A place with no row coordinate is counted instead.
    for &owner in fs.keys() {
        let effects = &region.effects[&owner];
        let row = records.get_mut(&owner).expect("summary of every analyzed function");
        row.local.unlisted = effects.relative_places;
        for placed in effects.placed_accesses.iter().filter(|placed| !recorded.contains(&(owner, placed.site))) {
            for place in &placed.regions {
                match region_geometry(place, None, placed.width, placed.write) {
                    Some(access) => row.local.accesses.push(Access {
                        source: source(sources, owner, placed.site), places: placed.places,
                        site: match placed.site { Site::Inst(b, i) => Some((b.0, i as u32)), Site::Term(_) => None },
                        guarded: effects.guarded_sites.contains(&placed.site),
                        type_hint: payload_hint(fs, analysis, layout, owner, placed.site), ..access
                    }),
                    None => RelativePlaces::add(&mut row.local.unlisted.other, placed.write),
                }
            }
        }
    }
}

fn payload_hint(
    fs: &dyn ir_analysis::body::BodyTable<Function>, analysis: &Analysis, layout: &Layout<'_>, owner: Address, site: Site,
) -> Option<crate::FieldType> {
    use crate::FieldType;
    let Site::Inst(block, i) = site else { return None };
    let inst = fs.get(&owner)?.blocks.get(block.0 as usize)?.insts.get(i)?;
    let id = match (&inst.op, inst.args.as_slice(), inst.results.as_slice()) {
        (Op::ReadMem(_), _, [result]) => result.id,
        (Op::WriteMem(_), [_, ir_core::ast::Operand::Value(id)], _) => *id,
        _ => return None,
    };
    let kind = layout.scalar(*analysis.values.get(&(owner, id))?)?.kind;
    match kind {
        ScalarKind::Pointer => Some(FieldType::Ptr),
        ScalarKind::CodePointer => Some(FieldType::Code),
        ScalarKind::Float32 => Some(FieldType::F32),
        ScalarKind::Float64 => Some(FieldType::F64),
        ScalarKind::Unknown | ScalarKind::Integer | ScalarKind::Signed | ScalarKind::Unsigned | ScalarKind::Boolean | ScalarKind::Conflict => None,
    }
}

fn local_transfer_source(entry: Address, origin: &ir_analysis::Origin) -> Option<Pc> {
    if origin.image.is_some() || origin.function != entry { return None; }
    origin.address.map(Pc::from)
}

// Export only the part of the shape graph reached from the ABI register
// interface. The local numbering is assigned by walk order, not by SSA/node ID.
struct Schemas<'a, 'b> {
    layout: &'a Layout<'b>,
    entry: Address,
    names: BTreeMap<ShapeId, ShapeRef>,
    pending: Vec<ShapeId>,
}

impl Schemas<'_, '_> {
    fn name(&mut self, shape: ShapeId) -> ShapeRef {
        *self.names.entry(shape).or_insert_with(|| {
            let id = ShapeRef(u32::try_from(self.pending.len()).expect("bounded layout shape count"));
            self.pending.push(shape);
            id
        })
    }

    fn ty(&mut self, node: Node) -> PortType {
        let Some(scalar) = self.layout.scalar(node) else {
            return PortType::default();
        };
        let port_scalar = match scalar.kind {
            ScalarKind::Unknown => PortScalar::Unknown,
            ScalarKind::Integer => PortScalar::Integer,
            ScalarKind::Signed => PortScalar::Signed,
            ScalarKind::Unsigned => PortScalar::Unsigned,
            ScalarKind::Pointer => PortScalar::Pointer,
            ScalarKind::CodePointer => PortScalar::CodePointer,
            ScalarKind::Float32 => PortScalar::Float32,
            ScalarKind::Float64 => PortScalar::Float64,
            ScalarKind::Boolean => PortScalar::Boolean,
            ScalarKind::Conflict => {
                let mut tags: Vec<_> = scalar.conflicts().collect();
                tags.sort_unstable();
                PortScalar::Conflict(tags)
            }
        };
        let width = match scalar.kind {
            ScalarKind::Unknown | ScalarKind::Integer | ScalarKind::Signed | ScalarKind::Unsigned => {
                scalar.width.map(Width::bits)
            }
            ScalarKind::Pointer | ScalarKind::CodePointer | ScalarKind::Float32
            | ScalarKind::Float64 | ScalarKind::Boolean | ScalarKind::Conflict => None,
        };
        let mut transfer_uses = Vec::new();
        let mut local_transfers = Vec::new();
        let is_code = scalar.kind == ScalarKind::CodePointer;
        for (origin, usage) in self.layout.transfer_uses(node) {
            transfer_uses.push(PortTransferUse { origin: *origin, usage: usage.clone() });
            if is_code && let Some(pc) = local_transfer_source(self.entry, origin) {
                local_transfers.push(pc);
            }
        }
        transfer_uses.sort();
        transfer_uses.dedup();
        if is_code {
            local_transfers.sort_unstable();
            local_transfers.dedup();
        }
        let (shape, offset) = if let Some(view) = self.layout.interior_view(node) {
            (Some(self.name(view.root)), Some(view.offset))
        } else if let Some(shape) = self.layout.shape(node) {
            (Some(self.name(shape.id)), None)
        } else {
            (None, None)
        };
        PortType { scalar: port_scalar, width, shape, offset, local_transfers, transfer_uses }
    }

    fn field(&mut self, field: &LayoutField) -> Option<ShapeField> {
        let mut reads = BTreeSet::new();
        let mut writes = BTreeSet::new();
        for &node in field.reads.keys() { reads.insert(self.ty(node)); }
        for &node in field.writes.keys() { writes.insert(self.ty(node)); }
        if reads.is_empty() && writes.is_empty() { return None; }
        Some(ShapeField {
            offset: field.offset,
            width: field.width.bits(),
            reads: reads.into_iter().collect(),
            writes: writes.into_iter().collect(),
        })
    }

    fn finish(mut self) -> Vec<Shape> {
        let mut shapes = Vec::new();
        while let Some(&next) = self.pending.get(shapes.len()) {
            let shape = self.layout.shape_by_id(next).expect("referenced shape");
            let mut fields = Vec::new();
            for group in &shape.fields {
                match group {
                    FieldGroup::Field(field) => {
                        if let Some(f) = self.field(field) {
                            fields.push(ShapeFieldGroup::Field(f));
                        }
                    }
                    FieldGroup::Overlap { fields: nested, .. } => {
                        let group_fields: Vec<_> = nested.iter().filter_map(|f| self.field(f)).collect();
                        if !group_fields.is_empty() {
                            fields.push(ShapeFieldGroup::Overlap { fields: group_fields });
                        }
                    }
                }
            }
            let mut regions = BTreeSet::new();
            for &i in &shape.regions {
                let region = &self.layout.regions()[i];
                for access in &region.accesses {
                    let write = access.field.access != AccessKind::Load;
                    let ty = self.ty(access.payload);
                    regions.insert(ShapeRegion {
                        stride: region.key.stride,
                        index_kind: AccessIndexKind::from(region.key.index_kind),
                        offset: access.field.offset,
                        width: access.field.width.bits(),
                        write,
                        arithmetic: access.arithmetic,
                        index_bound: access.index_bound,
                        ty,
                    });
                }
            }
            shapes.push(Shape {
                recursive: shape.recursive,
                fields,
                regions: regions.into_iter().collect(),
            });
        }
        shapes
    }
}

/// An output port is a directional join: a demand on the source need not propagate
/// forward to the port. Present the actual payload's shape only if the *same SSA
/// definition* was written at every normal exit, with no later host clobber.
fn exit_payload(f: &Function, reg: RegId) -> Option<ir_core::ast::ValueId> {
    let mut payload = None;
    for b in f.blocks.iter().filter(|b| matches!(b.term, Term::Return(_) | Term::IndirectJump { .. })) {
        let last = b.insts.iter().rev().find(|i| {
            matches!(i.op, Op::WriteReg(dst, _) if dst == reg)
                || MemoryContract::Normal.register_effect(&i.op) == RegisterEffect::Clobber
        })?;
        let (Op::WriteReg(..), [ir_core::ast::Operand::Value(id)]) = (&last.op, last.args.as_slice()) else { return None };
        if payload.replace(*id).is_some_and(|prior| prior != *id) { return None; }
    }
    payload
}

/// The row form of one place a returned address may be. A sum with a
/// displacement outside its word as well has none, and so has an address (or
/// a pointer cell's address) summed in a width other than the pointer's,
/// which the row form does not record: the register then has no entry,
/// since a list that omits a place would deny it.
fn return_place(region: &MemoryRegion, pointer: Width) -> Option<ReturnPlace> {
    if region.address_width != pointer
        || matches!(region.base, RegionBase::LoadedFrom(slot) if slot.links().iter().any(|link| link.address != pointer))
    {
        return None;
    }
    let word = |arithmetic| match arithmetic {
        AddressArithmetic::Native => Some(0),
        AddressArithmetic::SignExtended { word, outer_offset: 0 } => Some(word.bits()),
        AddressArithmetic::SignExtended { .. } => None,
    };
    let (stride, bounds) = region.stride.map_or((0, None), |stride| (stride.step, stride.index_bounds));
    let place = |root, base, register, loaded_bits, through, inner| ReturnPlace {
        root, base, register, offset: region.offset, stride, word: 0, loaded_bits, through, inner, bounds,
    };
    let place = match region.base {
        RegionBase::Global(address) => place(PlaceRoot::Constant, address, 0, 0, None, Vec::new()),
        RegionBase::Register(reg) => place(PlaceRoot::EntryRegister, 0, reg.0, 0, None, Vec::new()),
        RegionBase::Loaded(cell) => place(PlaceRoot::LoadedWord, cell.address, 0, cell.width.bits(), None, Vec::new()),
        RegionBase::LoadedFrom(slot) => {
            let (root, base, register, loaded_bits) = match slot.base {
                SlotBase::Global(address) => (PlaceRoot::Constant, address, 0, 0),
                SlotBase::Register(reg) => (PlaceRoot::EntryRegister, 0, reg.0, 0),
                SlotBase::Cell(cell) => (PlaceRoot::LoadedWord, cell.address, 0, cell.width.bits()),
            };
            // The first cell is rooted; each later one is read at the pointer before it.
            let cell = |i, link: &Link| Some(PlaceCell {
                root: if i == 0 { root } else { PlaceRoot::LoadedThrough },
                base: if i == 0 { base } else { 0 }, register: if i == 0 { register } else { 0 },
                offset: link.offset, step: link.step, word: word(link.arithmetic)?, bits: link.width.bits(),
                loaded_bits: if i == 0 { loaded_bits } else { 0 }, repeated: link.repeated,
            });
            let (last, prefix) = slot.links().split_last().expect("nonempty slot");
            let through = Some(cell(prefix.len(), last)?);
            let inner = prefix.iter().enumerate().map(|(i, link)| cell(i, link)).collect::<Option<Vec<_>>>()?;
            place(PlaceRoot::LoadedThrough, 0, 0, 0, through, inner)
        }
        RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Fresh(_) => return None,
    };
    Some(ReturnPlace { word: word(region.arithmetic)?, ..place })
}

impl crate::OutWrite {
    /// Encode the proved part of one analysis field.
    pub fn from_analysis(field: &ir_analysis::effects::OutWrite, pointer: Width) -> Option<Self> {
        let value = field.value.and_then(|value| RegisterFact::new(field.register.0, value));
        let mut places = field.origins.iter().map(|origin| return_place(origin, pointer)).collect::<Option<Vec<_>>>().unwrap_or_default();
        places.sort_unstable();
        places.dedup();
        if value.is_some() && places.iter().all(|place| place.root == PlaceRoot::Constant && place.stride == 0) {
            places.clear();
        }
        (value.is_some() || !places.is_empty() || field.dispatch_table.is_some()).then_some(Self {
            register: field.register.0, offset: field.offset, bits: field.access.width.bits(),
            return_min_bytes: field.return_min_bytes,
            big_endian: field.access.endian == ir_core::ast::Endian::Big, value, places, dispatch_table: field.dispatch_table,
        })
    }
}

pub(super) fn summarize(
    fs: &dyn ir_analysis::body::BodyTable<Function>,
    sources: &dyn ir_analysis::body::BodyTable<Provenance>,
    analysis: &Analysis,
    region: &RegionEffects,
    abi: &Abi<'_>,
    authority: impl Fn(Address) -> crate::ReadAuthority,
) -> Result<BTreeMap<Address, RowAnalysis>, String> {
    let pointer = abi.pointer_width;
    let mut roots = Vec::new();
    let (layout, layout_budget) = if analysis.types.is_empty() {
        (Layout::without_types(analysis), None)
    } else {
        for (&entry, f) in fs {
            let sig = &analysis.signatures[&entry];
            roots.extend(sig.inputs.values().chain(sig.outputs.values()).copied());
            roots.extend(sig.outputs.keys().filter_map(|&r| analysis.values.get(&(entry, exit_payload(f, r)?)).copied()));
        }
        match Layout::from_roots(analysis, &roots) {
            Ok(layout) => (layout, None),
            Err(error @ ir_analysis::layout::LayoutError::BudgetExceeded { .. }) => {
                (Layout::without_types(analysis), Some(error.to_string()))
            }
            Err(error) => return Err(error.to_string()),
        }
    };
    let count = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
    let mut records = BTreeMap::new();
    let no_witnesses = BTreeSet::new();
    for (&entry, f) in fs {
        let authority = authority(entry);
        let sig = &analysis.signatures[&entry];
        let frame = &analysis.frames[&entry];
        let local = &region.effects[&entry];
        let mut schemas = Schemas { layout: &layout, entry, names: BTreeMap::new(), pending: Vec::new() };
        let typed = !analysis.types.is_empty() && layout_budget.is_none();
        let input_types = sig.inputs.iter().filter(|_| typed).map(|(r, &node)| (r.0, schemas.ty(node))).collect();
        let output_types = sig.outputs.iter().filter(|_| typed).map(|(r, &port)| {
            let payload = layout.scalar(port).filter(|s| matches!(s.kind, ScalarKind::Unknown | ScalarKind::Integer))
                .and_then(|_| exit_payload(f, *r))
                .and_then(|id| analysis.values.get(&(entry,id)).copied())
                .filter(|&n| layout.shape(n).is_some() || layout.interior_view(n).is_some());
            (r.0, schemas.ty(payload.unwrap_or(port)))
        }).collect();
        let machine_return_sites = frame.machine_returns.keys()
            .filter_map(|&block| source(sources, entry, Site::Term(block)))
            .collect::<BTreeSet<_>>().into_iter().collect();
        let witnesses = region.delegated.get(&entry).unwrap_or(&no_witnesses);
        let (kept, omitted) = bounded_witnesses(witnesses);
        let mut diagnostics = Vec::new();
        match region.delegation_truncated.get(&entry) {
            Some(Truncation::Budget) => diagnostics.push(format!("{VIA_CALL_TRUNCATED}: delegated cell grounding or \
                path walk exhausted its dedicated work budget; recorded witnesses are a subset")),
            Some(Truncation::Inherited) => diagnostics.push(format!("{VIA_CALL_TRUNCATED}: an observed callee export \
                was already incomplete (its own walk budget or the per-summary export cap); recorded witnesses are a subset")),
            None => {}
        }
        let returned = analysis.return_values.get(&entry).filter(|_| !authority.is_restricted());
        // With an unmodeled instruction in the body or below it, the frame's
        // restorations rest on a stack pointer nothing proves kept.
        let unmodeled = analysis.unmodeled.contains(&entry);
        let exported = local.export_omits();
        if exported != 0 {
            diagnostics.push(format!("{VIA_CALL_TRUNCATED}: callers see {} of {} parameter witnesses \
                (per-summary export cap)", local.parameter_accesses.len() - exported, local.parameter_accesses.len()));
        }
        if omitted != 0 {
            diagnostics.push(format!("{VIA_CALL_TRUNCATED}: omitted {omitted} of {} delegated witnesses \
                (per-function cap {MAX_DELEGATED_WITNESSES}; every field keeps one before any keeps two)", witnesses.len()));
        }
        let selected = kept.len();
        let delegated_accesses: Vec<_> = kept.into_iter().filter_map(|witness| {
            let (block, op) = witness.leaf.site;
            Some(DelegatedAccess {
                access: Access { source: source(sources, entry, Site::Term(witness.block)),
                    type_hint: payload_hint(fs, analysis, &layout, witness.leaf.function, Site::Inst(BlockId(block), op as usize)),
                    ..delegated_geometry(witness)? },
                block: witness.block.0,
                callee: witness.callee.into(),
                leaf: witness.leaf.function.into(),
                leaf_site: witness.leaf.site,
                leaf_source: witness.leaf.source.map(Pc::from),
                leaf_field: witness.leaf.field,
                tail: witness.tail.iter().enumerate().map(|(i, &(_, block))| {
                    let target = witness.tail.get(i + 1).map_or(witness.leaf.function, |hop| hop.0);
                    (target.into(), block.0, None)
                }).collect(),
            })
        }).collect();
        if delegated_accesses.len() != selected {
            diagnostics.push(format!("{VIA_CALL_TRUNCATED}: omitted {} delegated witnesses whose coordinate has no index form \
                (a word sum without a single field displacement)", selected - delegated_accesses.len()));
        }
        let delegation_truncated = region.delegation_truncated.contains_key(&entry) || exported != 0
            || omitted != 0 || delegated_accesses.len() != selected;
        let mut return_encodings = Vec::new();
        if let Some(sites) = sources.get(&entry) {
            for (n, body) in f.blocks.iter().enumerate() {
                let block = BlockId(n as u32);
                if !matches!(body.term, Term::IndirectJump { .. }) || frame.machine_returns.contains_key(&block) { continue; }
                let Some([inst]) = sites.get(&Site::Term(block)).map(AsRef::as_ref) else { continue };
                // BX rN alone is not a return encoding. Require both the
                // immediately preceding matching POP and a reaching LR save.
                if !(crate::display::ReturnEncoding::is_native(abi, inst)
                    || frame.return_causes.contains_key(&block) && pop_bx(abi, inst, sites)) { continue; }
                let pc = Pc::from(inst.address);
                let mut line = format!("return-site-encoding {pc}");
                let reason = frame.return_rejections.get(&block).copied();
                let link_bit = if reason.is_none() { frame.fixed_return_link_bit(block) } else { None };
                return_encodings.push(crate::summary::ReturnSiteRecord {
                    pc,
                    link_bit,
                    rejection: reason.map(|r| r.as_str().to_owned()),
                });
                if let Some(reason) = reason { let _ = write!(line, " return-reject {}", reason.as_str()); }
                else if let Some(bit) = link_bit { let _ = write!(line, " conditional_link_bit={}", u8::from(bit)); }
                if let Some((seed, point)) = frame.return_causes.get(&block).copied().or_else(||
                    matches!(
                        reason,
                        Some(
                            ir_analysis::frame::ReturnRejection::EscapingReturnSlot
                                | ir_analysis::frame::ReturnRejection::ArgumentConflict
                                | ir_analysis::frame::ReturnRejection::FloorAboveSlot
                        )
                    )
                    .then_some(frame.return_escape)
                    .flatten())
                {
                    let id = match point { Site::Inst(id, _) | Site::Term(id) => id };
                    let _ = write!(line, " seed={} bb{}", seed.as_str(), id.0);
                    if let Some(pc) = source(sources, entry, point) { let _ = write!(line, " pc={pc}"); }
                }
                if frame.realigned_fallback
                    && matches!(
                        reason,
                        Some(
                            ir_analysis::frame::ReturnRejection::NoWeb
                                | ir_analysis::frame::ReturnRejection::Overlap
                                | ir_analysis::frame::ReturnRejection::EscapingReturnSlot
                                | ir_analysis::frame::ReturnRejection::ArgumentConflict
                                | ir_analysis::frame::ReturnRejection::FloorAboveSlot
                        )
                    )
                {
                    line.push_str(" realigned_fallback");
                }
                diagnostics.push(line);
            }
        }
        return_encodings.sort_unstable_by_key(|r| (r.pc, r.link_bit, r.rejection.clone()));
        let mut layout_blockers = Vec::new();
        if let Some(error) = &layout_budget {
            let note = format!("partial types: {error}; layouts omitted");
            layout_blockers.push(note.clone());
            diagnostics.push(note);
        }
        let mut regular_accesses: Vec<_> = [(false, &local.memory_reads), (true, &local.memory_writes)].into_iter()
            .flat_map(|(write, regions)| regions.iter().filter_map(move |r| {
                if !matches!(r.base, RegionBase::LoadedFrom(slot) if slot.links().iter().any(|link| link.repeated)) {
                    return None;
                }
                Some(RegularAccess { write, bits: r.width.bits(), place: return_place(r, pointer)? })
            }))
            .collect();
        regular_accesses.sort_unstable();
        regular_accesses.dedup();
        let effects_mode = local.link_mode_coverage().filter(|_| !authority.is_opaque()).map(|(bit, (unresolved_indirect, unknown_read, unknown_write))| {
            LinkModeEffects { bit, unresolved_indirect, unknown_read, unknown_write,
                host_observer: local.host_observer_for(Some(bit)),
                arch_host_observer: local.arch_host_observer_for(Some(bit)) }
        });
        let mut inputs: Vec<_> = sig.inputs.keys().map(|r| r.0).collect();
        inputs.extend(local.direct_inputs.iter().filter(|reg| !sig.inputs.contains_key(reg)).map(|r| r.0));
        inputs.sort_unstable();
        let (param_fields, param_fields_truncated) = fields::collect(f, region, entry, abi, &inputs,
            |site| payload_hint(fs, analysis, &layout, entry, site));
        let shapes = schemas.finish();
        records.insert(entry, RowAnalysis {
            identity: FunctionIdentity {
                entry: entry.into(),
                blocks: count(f.blocks.len()),
                ops: count(f.blocks.iter().map(|b| b.insts.len()).sum()),
                ..Default::default()
            },
            machine: RetainedMachineEvidence {
                declared: local.declared,
                effects: EffectFlags {
                    unresolved_indirect: local.unresolved_indirect,
                    unknown_call: authority.is_opaque() || local.unknown_call,
                    unknown_read: authority.is_opaque() || local.unknown_memory_read,
                    unknown_write: authority.is_opaque() || local.unknown_memory_write,
                    device_read: local.device_read,
                    device_write: local.device_write,
                    barrier: local.barrier,
                    trap: local.trap,
                    trap_resumes: local.trap_resumes,
                    host_observer: authority.is_opaque() || local.host_observer_for(None),
                    arch_host_observer: local.arch_host_observer_for(None),
                    read_input: local.read_input,
                    guarded: local.guarded,
                    range_specialized: local.range_specialized,
                    may_retire: local.may_retire,
                },
                local_blockers: layout_blockers,
                ..Default::default()
            },
            local: LocalFacts {
                arithmetic_candidate: f.blocks.iter().any(|b| {
                    use ir_core::ast::Binary;
                    matches!(b.term, Term::BranchIf { .. }) || b.insts.iter().any(|inst|
                        matches!(inst.op, Op::Binary(Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem)))
                }),
                param_fields,
                param_fields_truncated,
                inputs,
                direct_inputs: local.direct_inputs.iter().map(|r| r.0).collect(),
                direct_inputs_incomplete: local.direct_inputs_incomplete,
                outputs: sig.outputs.keys().map(|r| r.0).collect(),
                input_types,
                output_types,
                machine_returns: count(frame.machine_returns.len()),
                machine_return_sites,
                shapes,
                partial_types: layout_budget.is_some(),
                delegated_accesses,
                regular_accesses,
                linked_initializers: local.linked_initializers.clone(),
                proved_receipt: local.proved_receipt,
                linked_library: local.linked,
                unmodeled,
                unmodeled_here: unmodeled && holds_unmodeled(f),
                mxcsr_guard_sites: f.blocks.iter().filter(|block| block.term == Term::TrapExit(TrapReason::FpControlState)).count() as u32,
                unknown_causes: local.unknown_causes,
                unknown_sites: cause_sites(sources, entry, &local.cause_sites),
                effects_mode,
                return_encodings,
                ..Default::default()
            },
            transfers: Transfers {
                preserved: local.preserved_registers.iter().filter(|_| !unmodeled && !authority.is_restricted()).map(|r| r.0).collect(),
                must_write_regs: local.must_write_regs.iter().filter(|_| !authority.is_restricted()).map(|r| r.0).collect(),
                returns: returned.map_or_else(Vec::new, |values| {
                    values.iter().filter_map(|(reg, value)| RegisterFact::new(reg.0, value)).collect()
                }),
                returns_mode: returned.filter(|values| values.iter().len() != 0).and_then(|values| values.mode()),
                return_remainders: returned.map_or_else(Vec::new, |values| {
                    values.remainder_claims().map(ReturnRemainder::from).collect()
                }),
                remainder_uses: if unmodeled || authority.is_restricted() { Vec::new() } else {
                    analysis.ranges[&entry].remainder_uses().iter().filter_map(|site| {
                        Some(crate::RemainderUse {
                            block: site.block.0,
                            callee: ir_analysis::extract::destination(&f.blocks[site.block.0 as usize].term)?.into(),
                            divisor_value: site.divisor_value.map(|id| id.0),
                            claim: site.claim.clone(),
                        })
                    }).collect()
                },
                return_origins: local.return_origins.iter().filter(|_| !authority.is_restricted()).filter_map(|(reg, places)| {
                    let mut places = places.iter().map(|place| return_place(place, pointer)).collect::<Option<Vec<_>>>()?;
                    // Constants alone are values (often flags or counts), which `returns` describes.
                    if places.iter().all(|place| place.root == PlaceRoot::Constant && place.stride == 0) {
                        return None;
                    }
                    places.sort_unstable();
                    places.dedup();
                    (places.len() <= MAX_RETURN_PLACES).then_some(ReturnOrigin { register: reg.0, places })
                }).collect(),
                ..Default::default()
            },
            out_writes: if authority == crate::ReadAuthority::Numeric && effects_mode.is_none_or(|mode| !mode.unresolved_indirect && !mode.unknown_write) {
                local.out_writes.iter().filter_map(|field| crate::OutWrite::from_analysis(field, pointer)).collect()
            } else { Vec::new() },
            notes: ComponentNotes(diagnostics),
            delegation_truncated,
            sites: Default::default(),
        });
    }
    record_globals(fs, sources, analysis, &layout, region, &mut records);
    for (&entry, row) in &mut records {
        crate::field_deps::collect(&mut row.local, &fs[&entry], &analysis.ranges[&entry]);
    }
    Ok(records)
}

#[derive(Default)]
struct Flow {
    // A flat reverse CFG, with at most two incoming-list entries per block
    // across the function, avoids allocating a Vec for each predecessor list.
    predecessor: Option<usize>,
    successors: [Option<usize>; 2],
    use_mask: u64,
    // Concrete reads of FP lanes, excluding implicit exit and opaque demand.
    // Only these can establish FP result use for an opaque producer.
    explicit_use_mask: u64,
    pass_mask: u64,
    live: u64,
    explicit_live: u64,
    queued: bool,
}

/// Which possible result registers may be consumed on each reachable call's
/// continuation? A single backward worklist handles all continuations and loops.
/// Reads are machine-lane may-uses, not a proof of an observable SSA use or a
/// count of registers the callee actually returns. At a normal caller exit only
/// ABI result lanes are implicitly consumed; other lanes require a local use.
/// Terminal traps are reported as effects, not as consumers of call results.
pub(super) fn continuation_reads<'a>(
    f: &Function,
    key: Address,
    analysis: &Analysis,
    abi: &Abi<'_>,
    known: impl Fn(Address) -> Option<&'a Effects>,
) -> BTreeMap<BlockId, Vec<u16>> {
    let ranges = &analysis.ranges[&key];
    if analysis.calls.range((key, BlockId(0))..=(key, BlockId(u32::MAX))).next().is_none() {
        return BTreeMap::new();
    }
    let frame = &analysis.frames[&key];
    let mut flow: Vec<_> = (0..f.blocks.len()).map(|_| Flow::default()).collect();
    let mut predecessors = Vec::new();
    let mut calls = Vec::new();
    for &n in ranges.rpo() {
        let block = BlockId(n as u32);
        if !ranges.reachable(block) { continue; }
        let term = &f.blocks[n].term;
        let condition = match term {
            Term::BranchIf { cond, .. } => ranges.operand(block, cond).and_then(|v| v.unsigned())
                .and_then(|(lo, hi)| (lo == hi).then_some(lo != 0)),
            Term::Jump(_) | Term::IndirectJump { .. } | Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => None,
        };
        for (i, edge) in term.edges().enumerate() {
            if !ranges.reachable(edge.block) || condition.is_some_and(|yes| yes != (i == 0)) { continue; }
            let next = edge.block.0 as usize;
            flow[n].successors[i] = Some(next);
            predecessors.push((n, flow[next].predecessor.replace(predecessors.len())));
        }
        if let Term::Call { continuation, .. } = term {
            let inputs = analysis.calls.get(&(key, block))
                .and_then(|call| {
                    let effects = known(ir_analysis::extract::destination(term)?)?;
                    Some((&call.signature.inputs, effects, effects.register_transfer_safe()))
                });
            calls.push((block, continuation.block, inputs));
        }
    }
    if calls.is_empty() { return BTreeMap::new(); }
    let mut reads: BTreeMap<_, Vec<_>> = calls.iter().map(|&(block, _, _)| (block, Vec::new())).collect();
    let mut work = VecDeque::new();
    let mut lanes: BTreeSet<_> = abi.all_result_registers_with_companions().collect();
    for &(block, _, _) in &calls {
        if let Some(call) = analysis.calls.get(&(key, block)) {
            lanes.extend(call.signature.outputs.keys().copied());
        }
    }
    let lanes: Vec<_> = lanes.into_iter().collect();
    for results in lanes.chunks(u64::BITS as usize) {
        let all = u64::MAX >> (u64::BITS as usize - results.len());
        let mask = |reg: RegId| results.iter().position(|&r| r == reg).map_or(0, |i| 1 << i);
        let exit = abi.all_result_registers_with_companions().fold(0, |set, r| set | mask(r));
        let fallback = abi.results.iter().fold(0, |set, &r| set | mask(r));
        let fp = abi
            .fp_results
            .iter()
            .flat_map(|&r| [Some(r), abi.vector_high_companion(r)].into_iter().flatten())
            .fold(0, |set, r| set | mask(r));
        for state in &mut flow {
            state.live = 0;
            state.explicit_live = 0;
            state.queued = false;
        }
        for &(block, _, inputs) in &calls {
            let state = &mut flow[block.0 as usize];
            let (uses, kills, explicit) = inputs.map_or((all, 0, 0), |(abi_inputs, effects, safe)| {
                // Include actual reads even when the may-effects display
                // treats the instruction as frame bookkeeping.
                let reads = abi_inputs.keys().chain(&effects.register_inputs).chain(&effects.raw_register_inputs)
                    .fold(0, |set, &r| set | mask(r));
                // Unsafe transfer still has concrete reads; only its
                // conservative all-lane demand is not FP input evidence.
                let (uses, kills) = if safe {
                    (reads, effects.must_write_regs.iter().fold(0, |set, &r| set | mask(r)))
                } else {
                    let opaque = results.iter().enumerate().fold(0, |set, (i, &reg)| {
                        set | (u64::from(effects.opaque_may_read_register(reg)) << i)
                    });
                    (reads | opaque, 0)
                };
                (uses, kills, reads & fp)
            });
            state.use_mask = uses;
            state.explicit_use_mask = explicit;
            state.pass_mask = all & !kills;
        }
        for &n in ranges.rpo().iter().rev() {
            let block = BlockId(n as u32);
            if !ranges.reachable(block) { continue; }
            let body = &f.blocks[n];
            let (mut uses, mut passes) = match body.term {
                Term::Return(_) => (exit, 0),
                Term::TrapExit(_) => (0, 0),
                Term::IndirectJump { .. } => {
                    if let Some(ret) = frame.machine_returns.get(&block) {
                        (exit & !ret.scratch.map_or(0, mask), 0)
                    } else {
                        // An open transfer may continue in an unmodeled body.
                        (all, 0)
                    }
                }
                // Caller-saved permits clobber but is not a must-write.
                Term::Call { .. } => (flow[n].use_mask, flow[n].pass_mask),
                Term::BranchIf { .. } | Term::Jump(_) => (0, all),
            };
            let mut explicit = if matches!(body.term, Term::Call { .. }) { flow[n].explicit_use_mask } else { 0 };
            for inst in body.insts.iter().rev() {
                match inst.op {
                    Op::ReadReg(r, _) => {
                        let read = mask(r);
                        uses |= read;
                        explicit |= read & fp;
                    }
                    Op::WriteReg(r, _) => {
                        let keep = !mask(r);
                        uses &= keep;
                        explicit &= keep;
                        passes &= keep;
                    }
                    Op::Trap(_) if matches!(body.term, Term::TrapExit(_)) => {}
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                    | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                    | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadMem(_) | Op::WriteMem(_)
                    | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                        // Both observe and clobber are possible uses of the old value.
                        if MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve { uses = all; }
                    }
                }
            }
            let state = &mut flow[n];
            state.use_mask = uses;
            state.explicit_use_mask = explicit;
            state.pass_mask = passes;
            if uses != 0 {
                work.push_back(n);
                state.queued = true;
            }
        }
        while let Some(n) = work.pop_front() {
            let state = &mut flow[n];
            state.queued = false;
            let successors = state.successors;
            let (next, explicit_next) = successors.into_iter().flatten().fold((0, 0), |(live, explicit), i| {
                (live | flow[i].live, explicit | flow[i].explicit_live)
            });
            let state = &mut flow[n];
            let live = state.use_mask | (state.pass_mask & next);
            let explicit_live = state.explicit_use_mask | (state.pass_mask & explicit_next);
            if live == state.live && explicit_live == state.explicit_live { continue; }
            state.live = live;
            state.explicit_live = explicit_live;
            let mut pred = state.predecessor;
            while let Some(i) = pred {
                let (p, next) = predecessors[i];
                let prev = &mut flow[p];
                if !prev.queued && prev.pass_mask & ((live & !prev.live) | (explicit_live & !prev.explicit_live)) != 0 {
                    work.push_back(p);
                    prev.queued = true;
                }
                pred = next;
            }
        }
        for &(block, continuation, inputs) in &calls {
            // The worklist shares lane bits across the function. At this
            // site, exclude lanes introduced only by an unrelated call.
            let own = analysis.calls.get(&(key, block));
            let produced = own.map_or(fallback, |call| call.signature.outputs.keys()
                .fold(fallback, |bits, &reg| bits | mask(reg)));
            let state = &flow[continuation.0 as usize];
            // An opaque callee may also supply an FP lane the caller actually
            // reads. Implicit return demand alone doesn't imply an FP output.
            let live = (state.live & produced) | if inputs.is_some_and(|(_, _, safe)| safe) { 0 } else { state.explicit_live };
            reads.get_mut(&block).expect("continuation entry")
                .extend(results.iter().enumerate().filter(|(i, _)| live & (1 << i) != 0).map(|(_, r)| r.0));
        }
    }
    for result in reads.values_mut() {
        result.sort_unstable();
        result.dedup();
    }
    reads
}

#[cfg(test)]
mod tests;
