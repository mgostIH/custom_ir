use super::flow::State;
use super::origin::{Location, Origins, mask};
use super::{Effects, MemoryRegion, RegionBase};
use crate::{fx::FxHashMap, stride::AddressArithmetic, value::AbsVal};
use arch_common::Abi;
use ir_core::ast::{Access, BlockId, RegId, Width};
use std::collections::BTreeSet;

/// Maximum number of fields kept on any edge or in a published summary.
pub const MAX_OUT_WRITES: usize = 8;

/// The bytes at an entry-register displacement at every modeled return,
/// wherever that address is a multiple of the field's width in plain RAM
/// (one address per byte, keeping what is written): a bus may round an
/// unaligned access down to its natural alignment, a mirror gives a byte a
/// second address the kill proof does not see, and a device region need not
/// keep every byte, so no claim is made there. `origins` describes what was
/// written, not the current contents of a source cell. The access gives the
/// payload's byte order and its store alignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutWrite {
    pub register: RegId,
    /// Minimum allocation extent when the base is the *non-null* value of
    /// the result register. `None` instead denotes an entry register base.
    pub return_min_bytes: Option<u64>,
    pub offset: i64,
    pub access: Access,
    pub value: Option<AbsVal>,
    pub origins: Vec<MemoryRegion>,
    /// A table address in a linked-library coordinate window. Kept apart
    /// from machine values; it supports structural dispatch evidence only.
    pub dispatch_table: Option<u64>,
}

/// An argument-relative field write transported from a linked constructor.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedInitializer {
    pub block: u32,
    pub register: u16,
    pub offset: i64,
    /// In the importing index's linked-library coordinate space.
    pub table: u64,
    /// The caller could place the argument at a specific object location.
    /// Otherwise the postcondition is only relative to the call argument.
    pub placed: bool,
}

/// Whether an access of `width` at `offset` leaves the bytes of a field of
/// `field_width` at `field` alone, both from one base, in its modular byte
/// coordinate. Different coordinates are not inherently separate objects:
/// this is the only local kill proof.
///
/// The field's address is taken to be a multiple of its (power-of-two)
/// size, as the claims about it are. The access touches the bytes it names,
/// or, on a bus that rounds an unaligned access down to its natural
/// alignment, those from up to `below` bytes lower: exactly its
/// misalignment when its size divides the field's, else any value that
/// agrees with the field's alignment.
pub(crate) fn clear_of_field(pointer: Width, field: i64, field_width: Width, offset: i64, width: Width) -> bool {
    let (field_bytes, bytes) = (u64::from(field_width.bits().div_ceil(8)), u64::from(width.bits().div_ceil(8)));
    let misaligned = |modulus: u64| offset.wrapping_sub(field).rem_euclid(modulus as i64) as u64;
    let below = match (bytes.is_power_of_two(), field_bytes.is_power_of_two()) {
        _ if bytes <= 1 => 0,
        (true, true) if bytes <= field_bytes => misaligned(bytes),
        (true, true) => bytes - field_bytes + misaligned(field_bytes),
        _ => bytes - 1,
    };
    let distance = |from: i64, to: i64| (to.wrapping_sub(from) as u64) & mask(pointer);
    let start = offset.wrapping_sub(below as i64);
    distance(field, start) >= field_bytes && distance(start, field) >= bytes + below
}

fn distinct(field: MemoryRegion, access: MemoryRegion, live: &BTreeSet<super::FreshSite>) -> bool {
    // A retired origin can still be held in SSA or a register, and a later
    // allocation can reuse its address.
    if [field.base, access.base].into_iter().any(|base| matches!(base, RegionBase::Fresh(site) if !live.contains(&site))) {
        return false;
    }
    if matches!((field.base, access.base), (RegionBase::Fresh(_), RegionBase::Stack) | (RegionBase::Stack, RegionBase::Fresh(_))) {
        return field.within_fresh() && access.within_fresh();
    }
    if let (RegionBase::Fresh(a), RegionBase::Fresh(b)) = (field.base, access.base) && a != b {
        // Different result registers from a single call may return the same
        // allocation. Keep their facts separate, but do not assume disjointness.
        if a.block == b.block { return false; }
        return field.within_fresh() && access.within_fresh();
    }
    field.base == access.base && field.address_width == access.address_width
        && field.arithmetic == AddressArithmetic::Native && access.arithmetic == field.arithmetic
        && field.stride.is_none() && access.stride.is_none()
        && clear_of_field(field.address_width, field.offset, field.width, access.offset, access.width)
}

#[derive(Clone, Copy, PartialEq)]
struct Field {
    region: MemoryRegion,
    access: Access,
    value: Option<AbsVal>,
    origins: Option<Origins>,
    dispatch_table: Option<u64>,
}

#[derive(Default)]
pub(super) struct Fields(Vec<Field>);

impl Fields {
    pub(super) fn len(&self) -> usize { self.0.len() }
    pub(super) fn is_empty(&self) -> bool { self.0.is_empty() }

    pub(super) fn copy_from(&mut self, other: &Self) { self.0.clone_from(&other.0); }

    pub(super) fn clear(&mut self) { self.0.clear(); }
    pub(super) fn retain_live(&mut self, live: &BTreeSet<super::FreshSite>) {
        self.0.retain(|field| !matches!(field.region.base, RegionBase::Fresh(site) if !live.contains(&site)));
    }


    pub(super) fn join(&mut self, next: &Self, widen: bool) -> bool {
        let count = self.len();
        let mut changed = false;
        self.0.retain_mut(|a| {
            let Some(b) = next.0.iter().find(|b| a.region == b.region && a.access.endian == b.access.endian) else {
                return false;
            };
            let alignment = a.access.align.max(b.access.align);
            let value = a.value.zip(b.value).and_then(|(a, b)| {
                (!widen || a == b).then(|| a.join(b)).filter(|&value| value != AbsVal::top(value.width()))
            });
            let origins = a.origins.zip(b.origins).and_then(|(a, b)| {
                if widen && a != b { None } else { a.join(b, false).ok() }
            });
            let dispatch_table = a.dispatch_table.filter(|_| a.dispatch_table == b.dispatch_table);
            changed |= (a.access.align, a.value, a.origins, a.dispatch_table) != (alignment, value, origins, dispatch_table);
            a.access.align = alignment;
            a.value = value;
            a.origins = origins;
            a.dispatch_table = dispatch_table;
            value.is_some() || origins.is_some() || dispatch_table.is_some()
        });
        changed || self.len() != count
    }

    fn insert(&mut self, field: Field) {
        if self.len() < MAX_OUT_WRITES && (field.value.is_some() || field.origins.is_some() || field.dispatch_table.is_some())
            && !self.0.iter().any(|held| held.region == field.region)
        {
            self.0.push(field);
        }
    }

    pub(super) fn extend(&mut self, from: Self) {
        for field in from.0 { self.insert(field); }
    }

    /// A later call can preserve a field only if every one of its possible
    /// writes has a disjoint exact place, even when it also exports new facts.
    pub(super) fn killed_by(&mut self, callee: Option<&Effects>, regs: &FxHashMap<RegId, Origins>, stack: RegId, live: &BTreeSet<super::FreshSite>) {
        let Some(callee) = callee else { self.clear(); return };
        for &write in &callee.memory_writes {
            if self.is_empty() { break; }
            let reg = match write.base {
                RegionBase::Stack => Some(stack),
                RegionBase::Parameter(_) => { self.clear(); break; }
                // This allocation was made in the *callee*, not at the
                // similarly numbered caller block.
                RegionBase::Fresh(_) => continue,
                RegionBase::Register(_) | RegionBase::Global(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => write.base.register(),
            };
            if let Some(reg) = reg {
                let Some(held) = regs.get(&reg) else { self.clear(); break };
                self.0.retain(|field| held.iter().all(|loc| write.at(loc).is_some_and(|at| distinct(field.region, at, live))));
            } else {
                self.0.retain(|field| distinct(field.region, write, live));
            }
        }
    }

    /// Re-export a callee's postcondition when its output parameter is an
    /// exact forwarding of one of this function's own entry registers.
    pub(super) fn forward(&mut self, loc: Location, out: &OutWrite, origins: Option<Origins>, pointer: Width) {
        if loc.width == pointer && loc.step == 0 && loc.arithmetic == AddressArithmetic::Native
            && matches!(loc.base, RegionBase::Register(_) | RegionBase::Fresh(_))
        {
            let region = loc.shift(out.offset).access(out.access.width);
            if !region.within_fresh() { return; }
            let origins = origins.filter(|set| set.width() == out.access.width && set.iter().all(|loc| {
                !matches!(loc.base, RegionBase::Stack | RegionBase::Parameter(_) | RegionBase::Fresh(_)) && !loc.residue()
            }));
            self.insert(Field { region, access: out.access, value: out.value, origins, dispatch_table: None });
        }
    }

    pub(super) fn dispatch_destination(loc: Location, out: &OutWrite, abi: &Abi<'_>, frame: &crate::frame::Frame, block: BlockId) -> Option<MemoryRegion> {
        out.dispatch_table?;
        if loc.width != abi.pointer_width || loc.step != 0 || loc.residue() || loc.arithmetic != AddressArithmetic::Native
            // A loaded origin identifies a pointer cell, not a particular load.
            || !matches!(loc.base, RegionBase::Stack | RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Fresh(_))
        {
            return None;
        }
        let at = loc.shift(out.offset);
        let alignment = (out.access.width.bits() / 8).max(out.access.align);
        if at.constant().is_some_and(|address| !address.is_multiple_of(u64::from(alignment))) { return None; }
        let region = at.access(out.access.width);
        if !region.within_fresh() { return None; }
        if loc.base == RegionBase::Stack && (!aligned(abi, region.offset, alignment)
            || !frame.private_out_slot(block, region.offset, region.width, abi.pointer_width))
        {
            return None;
        }
        Some(region)
    }

    pub(super) fn forward_dispatch(&mut self, region: MemoryRegion, out: &OutWrite) {
        self.insert(Field { region, access: out.access, value: None, origins: None, dispatch_table: out.dispatch_table });
    }

    pub(super) fn read_dispatch(&self, address: Option<Origins>, access: Access) -> Option<(u64, bool)> {
        let at = address?.single()
            .filter(|loc| loc.step == 0 && !loc.residue() && loc.arithmetic == AddressArithmetic::Native)?;
        let region = at.access(access.width);
        let field = self.0.iter().find(|field| field.region == region && field.access.endian == access.endian
            && access.align <= field.access.align.max(access.width.bits() / 8))?;
        Some((field.dispatch_table?, at.base == RegionBase::Stack))
    }

    /// Invalidate also for writes with no new fact (unknown payload, partial
    /// overlap, byte-order change, strided address, or unknown address).
    pub(super) fn store(&mut self, dst: Option<Origins>, access: Access, payload: (Option<AbsVal>, Option<Origins>),
        pointer: Width, summarize: bool, live: &BTreeSet<super::FreshSite>,
    ) {
        self.0.retain(|field| dst.is_some_and(|places| places.iter().all(|loc| distinct(field.region, loc.access(access.width), live))));
        let (value, origins) = payload;
        // A field's claim assumes its address is a multiple of its size.
        let bits = access.width.bits();
        if bits > 64 || !bits.is_multiple_of(8) || !(bits / 8).is_power_of_two() { return; }
        let Some(loc) = dst.and_then(|set| set.single().or_else(|| super::origin::fresh_origin(set).map(|(loc, _)| loc)))
            .filter(|loc| loc.width == pointer && loc.step == 0 && loc.arithmetic == AddressArithmetic::Native
                && (matches!(loc.base, RegionBase::Fresh(site) if live.contains(&site))
                    || summarize && matches!(loc.base, RegionBase::Register(_))))
        else { return; };
        if !loc.access(access.width).within_fresh() { return; }
        let value = value.filter(|v| v.width() == access.width && *v != AbsVal::top(access.width));
        let origins = origins.filter(|set| set.width() == access.width && set.iter().all(|loc| {
            !matches!(loc.base, RegionBase::Stack | RegionBase::Parameter(_) | RegionBase::Fresh(_)) && !loc.residue()
        }));
        self.insert(Field { region: loc.access(access.width), access, value, origins, dispatch_table: None });
    }

    pub(super) fn read(&self, address: Option<Origins>, access: Access, abi: &Abi<'_>) -> (Option<AbsVal>, Option<Origins>) {
        let Some(at) = address.and_then(Origins::single).filter(|loc| loc.base == RegionBase::Stack && loc.step == 0) else {
            return (None, None);
        };
        let region = at.access(access.width);
        let natural = access.width.bits() / 8;
        let Some(field) = self.0.iter().find(|field| field.region == region && field.access.endian == access.endian
            && aligned(abi, region.offset, natural.max(access.align).max(field.access.align))) else { return (None, None) };
        (field.value, field.origins)
    }

    pub(super) fn exported(&self) -> Vec<OutWrite> {
        let mut fields: Vec<_> = self.0.iter().filter_map(|field| {
            let RegionBase::Register(register) = field.region.base else { return None };
            Some(field.export(register, None))
        }).collect();
        fields.sort_unstable_by_key(|field| (field.register, field.offset, field.access.width));
        fields
    }

    pub(super) fn returned(&self, base: RegionBase, register: RegId, bytes: u64) -> Vec<OutWrite> {
        self.0.iter().filter(|field| field.region.base == base)
            .map(|field| field.export(register, Some(bytes))).collect()
    }
}

pub(super) enum FreshExit {
    Unknown,
    Null,
    Object(u64, Vec<OutWrite>),
}

impl FreshExit {
    pub(super) fn new(state: &State, reg: RegId, set: Origins) -> Self {
        if set.constant() == Some(0) { return Self::Null; }
        let Some((at, _)) = super::origin::fresh_origin(set) else { return Self::Unknown; };
        let RegionBase::Fresh(site) = at.base else { return Self::Unknown; };
        if at.offset != 0 || !state.fresh.contains(&site) { return Self::Unknown; }
        Self::Object(site.min_bytes, state.fields.returned(at.base, reg, site.min_bytes))
    }

    pub(super) fn join(&mut self, next: Self) {
        match (&mut *self, next) {
            (_, Self::Null) | (Self::Unknown, _) => {}
            (Self::Null, next) => *self = next,
            (_, Self::Unknown) => *self = Self::Unknown,
            (Self::Object(bytes, fields), Self::Object(other_bytes, mut other)) => {
                *bytes = (*bytes).min(other_bytes);
                for field in &mut other { field.return_min_bytes = Some(*bytes); }
                fields.retain_mut(|f| {
                    f.return_min_bytes = Some(*bytes);
                    other.contains(f)
                });
            }
        }
    }
}

impl Field {
    fn export(self, register: RegId, return_min_bytes: Option<u64>) -> OutWrite {
        OutWrite { register, return_min_bytes, offset: self.region.offset, access: self.access, value: self.value,
            origins: self.origins.map_or_else(Vec::new, |set| set.iter().map(|loc| loc.access(Width::B8)).collect()),
            dispatch_table: self.dispatch_table }
    }
}

fn aligned(abi: &Abi<'_>, offset: i64, bytes: u16) -> bool {
    bytes.is_power_of_two() && abi.stack_alignment >= bytes && offset.rem_euclid(i64::from(bytes)) == 0
}

/// Lend the slot only if all possible writes stay in the allocated caller or
/// callee frame and none may overlap it except via the exact destination. In
/// particular a global, loaded base or unplaced second parameter is not a
/// disjoint object merely because it has a different name.
pub(super) fn lend(frame: &crate::frame::Frame, block: BlockId, abi: &Abi<'_>, state: &State, callee: &Effects) -> Fields {
    let mut fields = Fields::default();
    let Some(&floor) = frame.out_loans.get(&block) else { return fields };
    let exact = |reg| state.regs.get(&reg).copied()?.single().filter(|loc| {
        loc.step == 0 && loc.base == RegionBase::Stack && loc.width == abi.pointer_width
            && loc.arithmetic == AddressArithmetic::Native
    });
    for out in &callee.out_writes {
        if out.return_min_bytes.is_some() { continue; }
        let Some(base) = exact(out.register) else { continue };
        let region = base.shift(out.offset).access(out.access.width);
        let bytes = out.access.width.bits() / 8;
        if !aligned(abi, region.offset, bytes.max(out.access.align))
            || !frame.private_out_slot(block, region.offset, region.width, abi.pointer_width)
        {
            continue;
        }
        let fits = |r: MemoryRegion| r.offset >= floor && r.offset <= -i64::from(r.width.bits().div_ceil(8));
        let safe = callee.memory_writes.iter().all(|&write| {
            let (reg, stack) = match write.base {
                RegionBase::Register(reg) => (reg, false),
                RegionBase::Stack => (abi.stack_pointer, true),
                RegionBase::Global(_) | RegionBase::Parameter(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => return false,
            };
            let Some(at) = exact(reg) else { return false };
            let Some(placed) = write.at(at) else { return false };
            let callee_local = stack && write.offset <= -i64::from(write.width.bits().div_ceil(8));
            if !callee_local && !fits(placed) { return false; }
            if !stack && reg == out.register && placed == region { return true; }
            distinct(region, placed, &state.fresh)
        });
        if safe {
            fields.insert(Field { region, access: out.access, value: out.value, origins: state.returned(&out.origins), dispatch_table: None });
        }
    }
    fields
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::effects::summarize;
    use arch_common::abi::AAPCS;
    use ir_core::{ast::ContextId, provenance::Address, text::parse};
    use std::collections::BTreeMap;

    fn out_on_paths(other: &str) -> Result<Vec<OutWrite>, String> {
        let entry = Address { context: ContextId(0), pc: 0 };
        let f = parse(&format!("fn @fill(%choose: bv1) -> () {{
            entry:
                %out: bv32 = read_reg[0, bv32]
                br_if %choose, left, right
            left:
                write_mem[bv32, le, align=4] %out, 11:bv32
                jump exit
            right:
                {other}
                jump exit
            exit:
                ret
        }}"))?;
        let functions = BTreeMap::from([(entry, f)]);
        let mut effects = summarize(&functions, &crate::analyze(&functions, &AAPCS)?, &AAPCS)?;
        Ok(effects.remove(&entry).expect("analyzed function").out_writes)
    }

    #[test]
    fn out_fields_join_payloads_but_require_every_path_and_byte_order() -> Result<(), String> {
        let same = out_on_paths("write_mem[bv32, le, align=4] %out, 13:bv32")?;
        assert_eq!(same.len(), 1);
        assert_eq!(same[0].value.and_then(AbsVal::unsigned), Some((11, 13)));
        assert!(out_on_paths("")?.is_empty());
        assert!(out_on_paths("write_mem[bv32, be, align=4] %out, 13:bv32")?.is_empty());
        assert!(out_on_paths("
            write_mem[bv32, le, align=4] %out, 13:bv32
            %inside: bv32 = add %out, 3:bv32
            write_mem[bv8, le, align=1] %inside, 5:bv8
        ")?.is_empty());
        Ok(())
    }

    #[test]
    fn relocated_fields_are_separate_from_plain_values_and_drop_on_conflict() {
        let loc = Location::new(RegionBase::Register(RegId(0)), Width::B32);
        let access = Access { width: Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
        let fields = |table| {
            let mut fields = Fields::default();
            fields.forward_dispatch(loc.access(Width::B32), &OutWrite {
                register: RegId(0), return_min_bytes: None, offset: 0, access, value: None, origins: Vec::new(), dispatch_table: Some(table),
            });
            fields
        };
        let mut held = fields(0x1000);
        assert_eq!(held.read_dispatch(Some(loc.into()), access), Some((0x1000, false)));
        assert!(held.exported().iter().all(|field| field.value.is_none() && field.origins.is_empty()));
        assert!(!held.join(&fields(0x1000), false));
        assert!(held.join(&fields(0x2000), false));
        assert_eq!(held.read_dispatch(Some(loc.into()), access), None);
        assert!(held.exported().is_empty());
    }

    #[test]
    fn overlapping_spans_use_modular_byte_coordinates() {
        assert!(!clear_of_field(Width::B32, -2, Width::B32, 1, Width::B8));
        assert!(clear_of_field(Width::B32, -2, Width::B32, 2, Width::B8));
        assert!(!clear_of_field(Width::B32, i64::from(u32::MAX), Width::B16, 0, Width::B8));
    }

    #[test]
    fn an_unaligned_store_may_land_where_a_rounding_bus_puts_it() {
        // An aligned byte field, then a word one byte above it: a bus that
        // rounds the word down overwrites the field.
        assert!(!clear_of_field(Width::B32, 0, Width::B8, 1, Width::B32));
        // Relative to an aligned word field, a halfword's misalignment is known.
        assert!(!clear_of_field(Width::B32, 0, Width::B32, 2, Width::B16));
        assert!(clear_of_field(Width::B32, 0, Width::B32, 5, Width::B16));
        assert!(!clear_of_field(Width::B32, 0, Width::B32, 1, Width::B32));
        assert!(clear_of_field(Width::B32, 0, Width::B32, 5, Width::B32));
        // A wider store agrees with the field only modulo the field's size.
        assert!(clear_of_field(Width::B64, 0, Width::B32, 8, Width::B64));
        assert!(!clear_of_field(Width::B64, 0, Width::B32, 4, Width::B64));
    }

    #[test]
    fn a_byte_field_is_killed_by_a_word_store_just_above_it() -> Result<(), String> {
        let entry = Address { context: ContextId(0), pc: 0 };
        let f = parse("fn @fill() -> () {
            entry:
                %out: bv32 = read_reg[0, bv32]
                write_mem[bv8, le, align=1] %out, 7:bv8
                %above: bv32 = add %out, 1:bv32
                write_mem[bv32, le, align=1] %above, 0:bv32
                ret
        }")?;
        let functions = BTreeMap::from([(entry, f)]);
        let effects = summarize(&functions, &crate::analyze(&functions, &AAPCS)?, &AAPCS)?;
        assert!(effects[&entry].out_writes.iter().all(|field| field.offset != 0), "{:?}", effects[&entry].out_writes);
        Ok(())
    }

    #[test]
    fn fresh_field_survives_only_disjoint_known_stores() {
        let reg = RegId(0);
        let loc = |block| Location::new(RegionBase::Fresh(super::super::FreshSite { block, register: reg, min_bytes: 8 }), Width::B32);
        let (a, b) = (loc(1), loc(2));
        let access = Access { width: Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
        let mut fields = Fields::default();
        let value = |n| Some(AbsVal::constant(Width::B32, n));
        let live = [a.base, b.base].into_iter().filter_map(|base| {
            if let RegionBase::Fresh(site) = base { Some(site) } else { None }
        }).collect();
        fields.store(Some(a.into()), access, (value(1), None), Width::B32, false, &live);
        fields.store(Some(b.into()), access, (value(2), None), Width::B32, false, &live);
        assert_eq!(fields.returned(a.base, reg, 8)[0].value, value(1));
        assert_eq!(fields.returned(b.base, reg, 8)[0].value, value(2));
        fields.store(Some(a.into()), access, (None, None), Width::B32, false, &live);
        assert!(fields.returned(a.base, reg, 8).is_empty());
        assert_eq!(fields.returned(b.base, reg, 8)[0].value, value(2));
        fields.store(None, access, (value(3), None), Width::B32, false, &live);
        assert!(fields.returned(b.base, reg, 8).is_empty());
    }
}
