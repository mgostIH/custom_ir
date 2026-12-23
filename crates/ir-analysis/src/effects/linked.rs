//! Summaries an index exports so that calls from another image into these
//! functions can be analyzed (linking): the transferable effects
//! ([`Effects::for_import`]), the register interface and the return values,
//! in a wire form. Importing one places it in the importer's address space:
//! the exporting image's own addresses move to a window of their own
//! ([`Placement`]), a value that may be one of them is dropped, and a region
//! that may reach into the image without being based in it is not placed.
use super::{Effects, FixedReturnCoverage, Link, MemoryRegion, OutWrite, RegionBase, Slot, SlotBase, Stride, UnknownCause, UnknownCauses, MAX_LOAD_DEPTH};
use crate::{extract::Interface, globals::CellKey, module::Scheme, stride::AddressArithmetic, value::{AbsVal, RemainderClaim, RemainderTransport, ReturnValues}};
use ir_core::ast::{Access, Endian, RegId, Width};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Where a range `[start, end)` of an exporting image's addresses goes in
/// the importer: to `window` and up, in the same order. The image's own
/// addresses are one range; the windows its own linked libraries took are
/// others. Other addresses (absolute device or system ones) stay put.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Placement {
    pub start: u64,
    pub end: u64,
    pub window: u64,
}

/// All the ranges an imported summary moves.
#[derive(Clone, Copy)]
struct Places<'a>(&'a [Placement]);

impl Places<'_> {
    fn holding(self, address: u64) -> Option<Placement> {
        self.0.iter().copied().find(|range| (range.start..range.end).contains(&address))
    }

    fn place(self, address: u64) -> u64 {
        self.holding(address).map_or(address, |range| range.window + (address - range.start))
    }

    /// Whether what is based at `base`, with its bytes `[first, last]` in
    /// `span`, moves or stays whole: wholly inside the range holding `base`,
    /// or, based outside every range, meeting none. Unknown bytes do neither.
    fn keeps(self, base: u64, span: Option<(u64, u64)>) -> bool {
        let Some((first, last)) = span else { return false };
        match self.holding(base) {
            Some(range) => range.start <= first && last < range.end,
            None => !self.0.iter().any(|range| first < range.end && last >= range.start),
        }
    }

    /// Whether some value `value` may hold is an address that moves.
    fn may_name(self, value: AbsVal) -> bool {
        value.unsigned().is_none_or(|(low, high)| self.0.iter().any(|range| low < range.end && high >= range.start))
    }
}

/// One exported function, as its index records it for importers.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExportSummary {
    effects: WireEffects,
    interface: WireInterface,
    returns: WireReturns,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    structure: Option<crate::module::wire::Structure>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flow: Option<Box<crate::codeptr::flow::ExportFlow>>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireEffects {
    register_inputs: Vec<u16>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    direct_inputs: Vec<u16>,
    raw_register_inputs: Vec<u16>,
    register_outputs: Vec<u16>,
    must_write_regs: Vec<u16>,
    preserved_registers: Vec<u16>,
    nested_clobbers: Vec<u16>,
    returning_writes: Option<Vec<u16>>,
    returning_preserved: Vec<u16>,
    fixed_return: Option<(bool, Option<[bool; 3]>)>,
    memory_reads: Vec<WireRegion>,
    memory_writes: Vec<WireRegion>,
    /// Set flags by name, in wire order.
    flags: Vec<String>,
    /// Required even when false: the legacy host flag also reports opaque transfers.
    arch_host_observer: bool,
    /// Old exports did not distinguish an empty witness set from a withheld one.
    #[serde(default = "previously_withheld")]
    parameter_accesses_withheld: bool,
    #[serde(default, skip_serializing_if = "UnknownCauses::is_empty")]
    unknown_causes: UnknownCauses,
    return_origins: Vec<(u16, Vec<WireRegion>)>,
    out_writes: Vec<WireOutWrite>,
}

fn previously_withheld() -> bool { true }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireRegion {
    base: WireBase,
    offset: i64,
    arithmetic: WireArithmetic,
    address_bits: u16,
    bits: u16,
    stride: Option<(i64, Option<(u64, u64)>)>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireBase {
    Global(u64),
    Register(u16),
    Parameter(usize),
    Stack,
    Loaded { address: u64, bits: u16 },
    LoadedFrom { root: WireRoot, links: Vec<WireLink> },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireRoot {
    Global(u64),
    Register(u16),
    Cell { address: u64, bits: u16 },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireLink {
    offset: i64,
    arithmetic: WireArithmetic,
    address_bits: u16,
    bits: u16,
    step: u64,
    repeated: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireArithmetic {
    Native,
    SignExtended { word: u16, outer_offset: i64 },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireOutWrite {
    register: u16,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    return_min_bytes: Option<u64>,
    offset: i64,
    bits: u16,
    big_endian: bool,
    align: u16,
    value: Option<WireValue>,
    origins: Vec<WireRegion>,
    /// An exact pointer to an exported immutable table, in the exporting
    /// index's address space. Not a numeric value in the importing machine.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    dispatch_table: Option<u64>,
}

impl WireOutWrite {
    fn table_candidate(&self) -> Option<(u64, u16, bool, bool)> {
        let address = self.dispatch_table.or_else(|| {
            let value = self.value?;
            let (lo, hi) = value.unsigned;
            (value.bits == self.bits && lo == hi).then_some(lo)
        })?;
        Some((address, self.bits, self.big_endian, self.dispatch_table.is_some()))
    }

    fn covered_by(&self, write: &WireRegion) -> bool {
        write.base == WireBase::Register(self.register) && write.arithmetic == WireArithmetic::Native
            && write.address_bits == self.bits && write.offset == self.offset && write.bits == self.bits
            && write.stride.is_none()
    }

    fn valid_return_extent(&self) -> bool {
        self.return_min_bytes.is_some_and(|bytes| bytes > 0
            && self.bits.is_multiple_of(8) && (self.bits / 8).is_power_of_two() && self.bits <= 64
            && u64::try_from(self.offset).ok().and_then(|offset| offset.checked_add(u64::from(self.bits / 8)))
                .is_some_and(|end| end <= bytes))
    }

    fn available(&self, declared: bool, writes: &[WireRegion]) -> bool {
        if self.return_min_bytes.is_some() {
            declared && self.valid_return_extent()
        } else {
            !declared && writes.iter().any(|write| self.covered_by(write))
        }
    }

    fn key(&self) -> (bool, u16, i64, u16) {
        (self.return_min_bytes.is_some(), self.register, self.offset, self.bits)
    }
}

/// An abstract value: its unsigned and signed ranges and known bits.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireValue {
    bits: u16,
    unsigned: (u64, u64),
    signed: (i64, i64),
    known: (u64, u64),
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireInterface {
    inputs: Vec<u16>,
    outputs: Vec<u16>,
    definite: Vec<u16>,
    clobbers: Vec<u16>,
    returning_preserved: Vec<u16>,
    fixed_writes: Option<(bool, Vec<u16>)>,
    opaque: bool,
    unmodeled: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    declared_noreturn: bool,
    sp_exit: Option<i64>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireReturns {
    mode: Option<bool>,
    values: Vec<(u16, WireValue)>,
    // V14 tuples lacked width and trust basis; readable but never imported.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    remainders: Vec<(u16, u16)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    remainder_claims: Vec<RemainderClaim>,
    never: bool,
}

macro_rules! effect_flags {
    (@set $effects:ident, host_observer) => {
        // The fixed-mode flag describes the matching mode.
        $effects.host_observer_for($effects.out_write_mode())
    };
    (@set $effects:ident, $flag:ident) => { $effects.$flag };
    ($($flag:ident),+ $(,)?) => {
        fn export_flags(effects: &Effects) -> Vec<String> {
            [$( (stringify!($flag), effect_flags!(@set effects, $flag)) ),+].into_iter()
                .filter(|&(_, set)| set).map(|(name, _)| name.to_owned()).collect()
        }

        fn import_flag(effects: &mut Effects, name: &str) -> Result<(), String> {
            match name {
                $(stringify!($flag) => effects.$flag = true,)+
                _ => return Err(format!("an exported summary sets an unknown flag {name:?}")),
            }
            Ok(())
        }
    };
}

effect_flags! {
    unresolved_indirect, device_read, device_write, trap, barrier, read_input, trap_resumes,
    unknown_call, unknown_memory_read, unknown_memory_write, register_observer, can_return,
    nested_saved_clobber, guarded, range_specialized, declared, proved_receipt, normal_return_only,
    may_retire, host_observer, register_inputs_open, direct_inputs_incomplete,
}

fn regs(set: &BTreeSet<RegId>) -> Vec<u16> {
    set.iter().map(|reg| reg.0).collect()
}

fn reg_set(list: &[u16]) -> BTreeSet<RegId> {
    list.iter().copied().map(RegId).collect()
}

fn width(bits: u16) -> Result<Width, String> {
    Width::new(bits).ok_or_else(|| format!("an exported summary names a width of {bits} bits"))
}

impl WireArithmetic {
    fn new(arithmetic: AddressArithmetic) -> Self {
        match arithmetic {
            AddressArithmetic::Native => Self::Native,
            AddressArithmetic::SignExtended { word, outer_offset } => Self::SignExtended { word: word.bits(), outer_offset },
        }
    }

    fn get(self) -> Result<AddressArithmetic, String> {
        Ok(match self {
            Self::Native => AddressArithmetic::Native,
            Self::SignExtended { word, outer_offset } => AddressArithmetic::SignExtended { word: width(word)?, outer_offset },
        })
    }
}

impl WireValue {
    fn new(value: AbsVal) -> Option<Self> {
        Some(Self { bits: value.width().bits(), unsigned: value.unsigned()?, signed: value.signed()?, known: value.known_bits()? })
    }

    /// The value these bounds describe together; `None` if none or if no
    /// value fits them.
    fn get(self) -> Result<Option<AbsVal>, String> {
        let top = AbsVal::top(width(self.bits)?);
        Ok(top.restrict_unsigned(self.unsigned.0, self.unsigned.1)
            .and_then(|value| value.restrict_signed(self.signed.0, self.signed.1))
            .and_then(|value| value.restrict_known_bits(self.known.0, self.known.1)))
    }
}

impl WireRegion {
    fn new(region: &MemoryRegion) -> Self {
        let cell = |cell: CellKey| (cell.address, cell.width.bits());
        let link = |link: &Link| WireLink {
            offset: link.offset, arithmetic: WireArithmetic::new(link.arithmetic), address_bits: link.address.bits(),
            bits: link.width.bits(), step: link.step, repeated: link.repeated,
        };
        let base = match region.base {
            RegionBase::Global(address) => WireBase::Global(address),
            RegionBase::Register(reg) => WireBase::Register(reg.0),
            RegionBase::Parameter(index) => WireBase::Parameter(index),
            RegionBase::Stack => WireBase::Stack,
            RegionBase::Loaded(key) => { let (address, bits) = cell(key); WireBase::Loaded { address, bits } }
            RegionBase::LoadedFrom(slot) => WireBase::LoadedFrom {
                root: match slot.base {
                    SlotBase::Global(address) => WireRoot::Global(address),
                    SlotBase::Register(reg) => WireRoot::Register(reg.0),
                    SlotBase::Cell(key) => { let (address, bits) = cell(key); WireRoot::Cell { address, bits } }
                },
                links: slot.links().iter().map(link).collect(),
            },
            RegionBase::Fresh(_) => unreachable!("fresh sites are local, not wire addresses"),
        };
        Self {
            base, offset: region.offset, arithmetic: WireArithmetic::new(region.arithmetic),
            address_bits: region.address_width.bits(), bits: region.width.bits(),
            stride: region.stride.map(|stride| (stride.step, stride.index_bounds)),
        }
    }

    /// The region in the importer, or `None` where its bytes may lie partly
    /// in a moved range and partly outside it, or reach into one without
    /// being based in it: no one placement then describes them.
    fn get(&self, placement: Places<'_>) -> Result<Option<MemoryRegion>, String> {
        let cell = |address: u64, bits: u16| -> Result<CellKey, String> {
            Ok(CellKey { address: placement.place(address), width: width(bits)? })
        };
        let base = match &self.base {
            &WireBase::Global(address) => RegionBase::Global(placement.place(address)),
            &WireBase::Register(reg) => RegionBase::Register(RegId(reg)),
            &WireBase::Parameter(index) => RegionBase::Parameter(index),
            WireBase::Stack => RegionBase::Stack,
            &WireBase::Loaded { address, bits } => {
                if !placement.keeps(address, span(address, bits)) {
                    return Ok(None);
                }
                RegionBase::Loaded(cell(address, bits)?)
            }
            WireBase::LoadedFrom { root, links } => {
                let root = match *root {
                    WireRoot::Global(address) => {
                        // The first cell read: at the first link's displacement
                        // (a repeated link walks on from the pointer read there),
                        // a sum that stays within the link's address width, here
                        // and where it moves.
                        let first = |base: u64| links.first().filter(|link| link.step == 0 && matches!(link.arithmetic, WireArithmetic::Native))
                            .and_then(|link| span(base.checked_add_signed(link.offset)?, link.bits)
                                .filter(|&(_, last)| link.address_bits >= 64 || last >> link.address_bits == 0));
                        let placed = placement.place(address);
                        if !placement.keeps(address, first(address)) || first(placed).is_none() {
                            return Ok(None);
                        }
                        SlotBase::Global(placed)
                    }
                    WireRoot::Register(reg) => SlotBase::Register(RegId(reg)),
                    WireRoot::Cell { address, bits } => {
                        if !placement.keeps(address, span(address, bits)) {
                            return Ok(None);
                        }
                        SlotBase::Cell(cell(address, bits)?)
                    }
                };
                let links = links.iter().map(|link| Ok(Link {
                    offset: link.offset, arithmetic: link.arithmetic.get()?, address: width(link.address_bits)?,
                    width: width(link.bits)?, step: link.step, repeated: link.repeated,
                })).collect::<Result<Vec<_>, String>>()?;
                if links.len() > MAX_LOAD_DEPTH {
                    return Err("an exported summary reads a pointer through more cells than the analysis keeps".into());
                }
                RegionBase::LoadedFrom(Slot::new(root, &links).ok_or("an exported summary has an empty or overlong pointer chain")?)
            }
        };
        let region = MemoryRegion {
            base, offset: self.offset, arithmetic: self.arithmetic.get()?, address_width: width(self.address_bits)?,
            width: width(self.bits)?, stride: self.stride.map(|(step, index_bounds)| Stride { step, index_bounds }),
        };
        // An absolute region moves with the range it is based in and must lie
        // wholly there, also within its address width where it moves; one
        // based elsewhere stays put and must not meet one.
        if let WireBase::Global(address) = self.base
            && (!placement.keeps(address, footprint(address, &region)) || footprint(placement.place(address), &region).is_none())
        {
            return Ok(None);
        }
        Ok(Some(region))
    }
}

/// The bytes `[first, last]` an absolute region based at `address` may
/// touch, where they are a bounded native sum that does not wrap its address
/// width; `None` otherwise.
fn footprint(address: u64, region: &MemoryRegion) -> Option<(u64, u64)> {
    if region.arithmetic != AddressArithmetic::Native { return None; }
    let first = address.checked_add_signed(region.offset)?;
    let (low, high) = match region.stride {
        None => (first, first),
        Some(Stride { step, index_bounds: Some((from, to)) }) => {
            let at = |index: u64| first.checked_add_signed(step.checked_mul(i64::try_from(index).ok()?)?);
            let (a, b) = (at(from)?, at(to)?);
            (a.min(b), a.max(b))
        }
        Some(Stride { index_bounds: None, .. }) => return None,
    };
    let (_, last) = span(high, region.width.bits())?;
    let bits = region.address_width.bits();
    if bits < 64 && last >> bits != 0 { return None; }
    Some((low, last))
}

/// The bytes `[first, last]` of a `bits`-wide access at `first`, unless they wrap.
fn span(first: u64, bits: u16) -> Option<(u64, u64)> {
    Some((first, first.checked_add(u64::from(bits.div_ceil(8)).checked_sub(1)?)?))
}

impl WireInterface {
    fn new(interface: &Interface) -> Self {
        Self {
            inputs: regs(&interface.inputs), outputs: regs(&interface.outputs), definite: regs(&interface.definite),
            clobbers: regs(&interface.clobbers), returning_preserved: regs(&interface.returning_preserved),
            fixed_writes: interface.fixed_writes.as_ref().map(|(bit, writes)| (*bit, regs(writes))),
            opaque: interface.opaque, unmodeled: interface.unmodeled, sp_exit: interface.sp_exit,
            declared_noreturn: interface.declared_noreturn,
        }
    }

    fn get(&self) -> Interface {
        Interface {
            inputs: reg_set(&self.inputs), outputs: reg_set(&self.outputs), definite: reg_set(&self.definite),
            clobbers: reg_set(&self.clobbers), returning_preserved: reg_set(&self.returning_preserved),
            fixed_writes: self.fixed_writes.as_ref().map(|(bit, writes)| (*bit, reg_set(writes))),
            opaque: self.opaque, unmodeled: self.unmodeled, sp_exit: self.sp_exit,
            declared_noreturn: self.declared_noreturn,
        }
    }
}

impl ExportSummary {
    pub fn may_retire(&self) -> bool {
        self.effects.flags.iter().any(|flag| flag == "may_retire")
    }

    /// The ordinary field walk cannot presume that a closed set of write
    /// coordinates exists merely because this import has a bound name.
    pub fn receiver_writes_known(&self) -> bool {
        !self.interface.unmodeled && !self.effects.flags.iter().any(|flag| matches!(flag.as_str(),
            "may_retire" | "unresolved_indirect" | "unknown_call" | "unknown_memory_write" | "guarded"
            | "device_write" | "trap_resumes" | "declared" | "host_observer" | "barrier"))
            && !self.effects.memory_writes.iter().any(|w| matches!(w.base,WireBase::Loaded {..} | WireBase::LoadedFrom {..}))
    }

    /// Whether this export summary is independently modeled, free of declared
    /// contracts, opaque calls, unresolved indirects, device I/O, trap resumes,
    /// barriers, host observations, retirement, proved receipts, unplaceable
    /// memory writes, and out-of-frame stack writes, and therefore eligible as
    /// a post-capture `CapturedTarget` crossing.
    pub fn captured_helper_eligible(&self, abi: &arch_common::Abi<'_>, placements: &[Placement]) -> bool {
        let home_lo = i64::from(abi.call_return_stack_adjust);
        let home_hi = home_lo.saturating_add(i64::from(abi.call_stack_home));
        let placement = Places(placements);
        self.validate().is_ok()
            && !self.uses_declared_contract()
            && !self.interface.opaque
            && !self.interface.declared_noreturn
            && !self.returns.never
            && self.interface.sp_exit == Some(home_lo)
            && self.receiver_writes_known()
            && !self.effects.flags.iter().any(|flag| matches!(flag.as_str(), "device_read" | "proved_receipt"))
            && !self.effects.out_writes.iter().any(|w| w.return_min_bytes.is_some())
            && !self.effects.memory_writes.iter().any(|w| {
                !matches!(w.get(placement), Ok(Some(_)))
                    || (matches!(w.base, WireBase::Stack) && (
                        w.address_bits != abi.pointer_width.bits()
                            || w.bits == 0
                            || w.stride.is_some()
                            || w.arithmetic != WireArithmetic::Native
                            || w.offset.checked_add(i64::from(w.bits.div_ceil(8))).is_none_or(|end| {
                                if w.offset < 0 {
                                    end > 0
                                } else {
                                    !(w.offset >= home_lo && end <= home_hi)
                                }
                            })
                    ))
            })
    }

    /// A conditional live-object assumption cannot override a recorded
    /// lifetime operation or a write through one of this call's actuals.
    pub fn conflicts_with_receiver(&self, args: &[RegId], overlaps: impl FnMut(RegId,i64,u16,bool)->bool) -> bool {
        self.may_retire() || self.writes_through_actuals(args,overlaps)
    }

    /// A lifetime operation alone is not a write to an unrelated global
    /// cell. Check the recorded argument-relative coordinates separately.
    pub fn writes_through_actuals(&self, args: &[RegId], mut overlaps: impl FnMut(RegId,i64,u16,bool)->bool) -> bool {
        self.effects.out_writes.iter().any(|w| w.return_min_bytes.is_none() && overlaps(RegId(w.register),w.offset,w.bits,false))
            || self.effects.memory_writes.iter().any(|w| {
                let reg = match w.base {
                    WireBase::Register(r) => RegId(r),
                    WireBase::Parameter(i) => match args.get(i) {Some(&reg) => reg,None => return true},
                    WireBase::Global(_) | WireBase::Stack | WireBase::Loaded { .. } | WireBase::LoadedFrom { .. } => return false,
                };
                overlaps(reg,w.offset,w.bits,w.stride.is_some() || w.arithmetic != WireArithmetic::Native)
            })
    }

    /// Exact pointer-shaped payloads for the index builder to check against
    /// its own immutable image and the dispatch tables of its dependencies.
    pub fn dispatch_candidates(&self) -> impl Iterator<Item = (u64, u16, bool, bool)> + '_ {
        let allowed = self.can_relocate_dispatch();
        let declared = self.uses_declared_contract();
        self.effects.out_writes.iter().filter(move |field| {
            allowed && field.available(declared, &self.effects.memory_writes)
        }).filter_map(WireOutWrite::table_candidate)
    }

    /// Tag only payloads backed by a published immutable dispatch layout.
    pub fn bind_dispatch_tables(&mut self, mut has_table: impl FnMut(u64, u16, bool, bool) -> bool) {
        let allowed = self.can_relocate_dispatch();
        let declared = self.uses_declared_contract();
        let writes = &self.effects.memory_writes;
        self.effects.out_writes.retain_mut(|field| {
            if let Some((table, ..)) = field.table_candidate().filter(|&(table, bits, big, relocated)| {
                allowed && field.available(declared, writes)
                    && has_table(table, bits, big, relocated)
            }) {
                field.dispatch_table = Some(table);
                field.value = None;
                field.origins.clear();
                true
            } else {
                field.dispatch_table.is_none()
            }
        });
    }

    fn can_relocate_dispatch(&self) -> bool {
        let wire = &self.effects;
        let mode = wire.fixed_return;
        let closed = mode.map_or_else(|| {
            wire.returning_writes.is_some() && !wire.flags.iter().any(|flag| matches!(flag.as_str(), "unknown_memory_write" | "unresolved_indirect"))
        }, |(_, bounded)| bounded.is_some_and(|[indirect, _, write]| !indirect && !write));
        closed && !self.interface.unmodeled && !self.returns.never
            && !wire.flags.iter().any(|flag| matches!(flag.as_str(),
                "unknown_call" | "trap_resumes" | "device_read" | "device_write" | "barrier" | "guarded" | "proved_receipt"))
    }

    /// Reject dangling pointers and writes that mix a relocation with machine values.
    pub fn validate_dispatch_tables(&self, mut has_table: impl FnMut(u64, u16, bool) -> bool) -> Result<(), String> {
        let wire = &self.effects;
        let declared = self.uses_declared_contract();
        if !wire.out_writes.iter().any(|f| f.dispatch_table.is_some() || f.return_min_bytes.is_some()) { return Ok(()); }
        if !self.can_relocate_dispatch()
            || wire.out_writes.len() > super::MAX_OUT_WRITES
            || !wire.out_writes.is_sorted_by(|a, b| a.key() < b.key())
            || wire.out_writes.iter().any(|f| f.return_min_bytes.is_some() && (!f.available(declared, &wire.memory_writes)
                || !self.interface.outputs.contains(&f.register) || f.align == 0 || !f.align.is_power_of_two()
                || f.value.is_none() && f.origins.is_empty() && f.dispatch_table.is_none()
                || f.value.is_some_and(|v| v.bits != f.bits)))
            || wire.out_writes.iter().any(|field| field.dispatch_table.is_some_and(|table| {
                field.value.is_some() || !field.origins.is_empty() || field.align == 0
                    || !field.align.is_power_of_two() || !has_table(table, field.bits, field.big_endian)
                    || !field.available(declared, &wire.memory_writes)
            }))
        {
            return Err("invalid relocated dispatch out-write in linked summary".into());
        }
        Ok(())
    }

    /// Validate image-qualified explanation sites against the exporting index's
    /// dependency list. A digest identifies coordinates; it is not a proof.
    pub fn validate_witness_sources(&self, mut admitted: impl FnMut(crate::model::SourceImage) -> bool) -> Result<(), String> {
        if self.structure.iter().flat_map(|s| s.qualified_sources()).all(&mut admitted) { Ok(()) }
        else { Err("structural witness names an image absent from the index header".into()) }
    }

    /// Keep the effect/interface export linkable when only optional structure
    /// pushes the record over the index byte cap.
    pub fn omit_oversized_structure(&mut self) {
        self.structure = Some(crate::module::wire::Structure::OverBudget);
    }

    /// The summary callers in another image take: `effects` as
    /// [`Effects::for_import`] gives them, and the function's scheme. A
    /// value no wire form describes (wider than a word) is left out, which
    /// leaves it unconstrained.
    pub fn new(effects: &Effects, scheme: &Scheme) -> Self {
        let regions = |regions: &BTreeSet<MemoryRegion>| regions.iter()
            .filter(|r| !matches!(r.base, RegionBase::Fresh(_))).map(WireRegion::new).collect();
        let returns = scheme.return_values();
        Self {
            effects: WireEffects {
                register_inputs: regs(&effects.register_inputs),
                direct_inputs: regs(&effects.direct_inputs),
                raw_register_inputs: regs(&effects.raw_register_inputs),
                register_outputs: regs(&effects.register_outputs),
                must_write_regs: regs(&effects.must_write_regs),
                preserved_registers: regs(&effects.preserved_registers),
                nested_clobbers: regs(&effects.nested_clobbers),
                returning_writes: effects.returning_writes.as_ref().map(regs),
                returning_preserved: regs(&effects.returning_preserved),
                fixed_return: effects.fixed_return.map(|fixed| (fixed.bit, fixed.bounded.map(|(a, b, c)| [a, b, c]))),
                memory_reads: regions(&effects.memory_reads),
                memory_writes: regions(&effects.memory_writes),
                flags: export_flags(effects),
                arch_host_observer: effects.arch_host_observer_for(effects.out_write_mode()),
                unknown_causes: effects.unknown_causes,
                parameter_accesses_withheld: effects.parameter_accesses_truncated || !effects.parameter_accesses.is_empty(),
                return_origins: effects.return_origins.iter()
                    .map(|(reg, places)| (reg.0, places.iter().map(WireRegion::new).collect())).collect(),
                out_writes: effects.out_writes.iter().map(|field| WireOutWrite {
                    register: field.register.0, offset: field.offset, bits: field.access.width.bits(),
                    return_min_bytes: field.return_min_bytes,
                    big_endian: field.access.endian == Endian::Big, align: field.access.align,
                    value: field.value.and_then(WireValue::new), origins: field.origins.iter().map(WireRegion::new).collect(),
                    dispatch_table: field.dispatch_table,
                }).collect(),
            },
            interface: WireInterface::new(scheme.interface()),
            structure: Some(crate::module::wire::Structure::export(scheme)),
            flow: None,
            returns: WireReturns {
                mode: returns.mode(),
                values: returns.iter().filter_map(|(reg, value)| Some((reg.0, WireValue::new(value)?))).collect(),
                remainders: Vec::new(),
                remainder_claims: returns.remainder_claims()
                    .filter(|claim| claim.scoped.basis.transport == RemainderTransport::Local)
                    .filter(|claim| claim.scoped.basis.trust != crate::value::RemainderTrust::ProvedReceipt)
                    .cloned().collect(),
                never: returns.never(),
            },
        }
    }

    /// Transport only the declared non-returning interface or scoped return
    /// claims. It says nothing about register preservation, memory, or types.
    pub fn declared_interface(effects: &Effects, scheme: &Scheme, abi: &arch_common::Abi<'_>) -> Option<Self> {
        let returns = scheme.return_values();
        let declared_noreturn = scheme.interface().declared_noreturn;
        let remainder_claims: Vec<_> = returns.remainder_claims()
            .filter(|claim| claim.scoped.basis.transport == RemainderTransport::Local
                && claim.scoped.basis.trust != crate::value::RemainderTrust::ProvedReceipt).cloned().collect();
        if remainder_claims.is_empty() && !declared_noreturn {
            return None;
        }
        Some(Self::opaque_interface(abi, effects.arch_host_observer_for(effects.out_write_mode()),
            WireReturns { mode: returns.mode(), remainder_claims, never: declared_noreturn, ..WireReturns::default() }))
    }

    /// Structural certificates do not establish register, memory or type facts.
    pub fn opaque_declared(abi: &arch_common::Abi<'_>) -> Self {
        Self::opaque_interface(abi, true, WireReturns::default())
    }

    /// An opaque binding. No declaration, inferred registers, return scalars,
    /// structure, dispatch flow or memory promises cross images.
    pub fn dispatch_only(abi: &arch_common::Abi<'_>) -> Self {
        let mut summary = Self::opaque_interface(abi, true, WireReturns::default());
        summary.effects.flags.retain(|flag| flag != "declared");
        summary
    }

    pub fn is_dispatch_only(&self, abi: &arch_common::Abi<'_>) -> bool {
        self == &Self::dispatch_only(abi)
    }

    /// Load-bound dispatch certificates may accompany an opaque binding,
    /// but cannot supply scalar, preservation, memory or structure promises.
    pub fn is_opaque_binding(&self, abi: &arch_common::Abi<'_>, declared: bool) -> bool {
        let empty = if declared { Self::opaque_declared(abi) } else { Self::dispatch_only(abi) };
        self.effects == empty.effects && self.interface == empty.interface
            && self.returns == empty.returns && self.structure.is_none()
            && self.flow.as_ref().is_none_or(|flow| flow.extents.is_empty())
    }

    fn opaque_interface(abi: &arch_common::Abi<'_>, arch_host_observer: bool, returns: WireReturns) -> Self {
        let declared_noreturn = returns.never;
        let mut unknown_causes = UnknownCauses::default();
        unknown_causes.both(UnknownCause::UnknownCall);
        let mut interface = crate::extract::fallback_interface(abi);
        interface.declared_noreturn = declared_noreturn;
        Self {
            effects: WireEffects {
                flags: ["unknown_call", "unknown_memory_read", "unknown_memory_write", "can_return", "declared",
                    "host_observer", "register_inputs_open"]
                    .into_iter().filter(|&flag| !declared_noreturn || flag != "can_return").map(str::to_owned).collect(),
                arch_host_observer,
                unknown_causes,
                ..WireEffects::default()
            },
            interface: WireInterface::new(&interface),
            returns,
            structure: None,
            flow: None,
        }
    }

    /// Whether this linked summary rests on a declared contract in its source image.
    pub fn uses_declared_contract(&self) -> bool {
        self.effects.flags.iter().any(|flag| flag == "declared")
            || self.returns.remainder_claims.iter().any(|claim| claim.scoped.basis.depends_on_declarations)
    }

    /// Validate the register observations and scoped claims without binding an image.
    pub fn validate(&self) -> Result<(), String> {
        let wire = &self.effects;
        if let Some(flow) = &self.flow && (self.uses_declared_contract() != flow.fresh.is_some()
            || flow.installed.as_ref().is_some_and(|p| flow.fresh.is_some() || self.returns.never
                || !p.valid(flow.entry, &flow.stamps))
            || flow.fresh.as_ref().is_some_and(|origin| {
                !wire.flags.iter().any(|name| name == "declared") || self.returns.never
                    || !origin.fresh_unaliased || !flow.extents.is_empty() || origin.depth == 0 || origin.depth > 8
                    || !matches!(origin.bits, 32 | 64) || origin.min_bytes < u64::from(origin.bits / 8)
                    || !origin.valid_escape() || flow.stamps.is_empty() || !flow.stamps.is_sorted_by(|a,b| a.offset < b.offset)
                    || flow.stamps.iter().any(|s| !s.returned || s.register != origin.register || !origin.contains_slot(s.offset))
                    || origin.fresh_except_escaped_to.as_ref().is_some_and(|e|
                        !e.slots_preserved.iter().copied().eq(flow.stamps.iter().map(|s| s.offset)))
            })
            || self.interface.unmodeled && !flow.extents.is_empty()
            || flow.extents.len() > 16 || !flow.extents.is_sorted_by(|a, b| a.register < b.register)
            || flow.extents.iter().any(|e| e.bytes == 0 || e.alias == Some(e.register))
            || flow.stamps.len() > 16 || !flow.stamps.is_sorted_by(|a, b| a < b)
            || flow.stamps.iter().any(|s| !(0..=65535).contains(&s.offset))) {
            return Err("invalid linked value-flow summary".into());
        }
        if !wire.direct_inputs.is_empty() && (!wire.direct_inputs.is_sorted_by(|a, b| a < b)
            || !wire.register_inputs.is_sorted()
            || wire.direct_inputs.iter().any(|reg| wire.register_inputs.binary_search(reg).is_err()))
        {
            return Err("invalid direct inputs in linked summary".into());
        }
        let has = |name: &str| wire.flags.iter().any(|flag| flag == name);
        // A bounded view replaces the generic indirect flag in the matching mode.
        let unresolved = wire.fixed_return.and_then(|(_, bounded)| bounded)
            .map_or_else(|| has("unresolved_indirect"), |[indirect, _, _]| indirect);
        let concrete = ["device_read", "device_write", "barrier", "trap_resumes"].into_iter().any(has);
        if concrete && !wire.arch_host_observer {
            return Err("linked summary effects omit architectural host observations".into());
        }
        if !has("host_observer") && (unresolved || has("unknown_call") || wire.arch_host_observer || self.interface.unmodeled)
        {
            return Err("linked summary effects omit host observations".into());
        }
        let returns = &self.returns;
        if !returns.remainder_claims.is_empty() && (returns.never || self.interface.unmodeled
            || !returns.remainder_claims.is_sorted_by(|a, b| a.register < b.register)
            || returns.remainder_claims.iter().any(|claim| !claim.scoped.valid()
                || claim.scoped.basis.trust == crate::value::RemainderTrust::ProvedReceipt
                || claim.scoped.scope.link_mode != returns.mode
                || claim.scoped.basis.transport != RemainderTransport::Local))
        {
            return Err("invalid scoped return claims in linked summary".into());
        }
        if self.interface.declared_noreturn && (!self.returns.never || !self.uses_declared_contract()) {
            return Err("unscoped declared non-returning export".into());
        }
        Ok(())
    }

    /// A conservative frame or fault contract cannot use a linked summary
    /// that omits the architectural observation of an unmodeled instruction.
    pub fn validate_conservative_unmodeled(&self) -> Result<(), String> {
        if self.interface.unmodeled && !self.effects.arch_host_observer {
            return Err("linked summary effects omit architectural host observations for unmodeled instructions under a conservative contract".into());
        }
        Ok(())
    }

    /// The summary in the importer's address space ([`Placement`]), marked
    /// [`Effects::linked`]. Without an image identity structural constraints
    /// and scoped claims are withheld; foreign PCs never become local sites.
    pub fn import(&self, placements: &[Placement]) -> Result<(Effects, Scheme), String> {
        self.import_with_source(placements, None)
    }

    /// Also imports scoped return claims when the binding identifies their
    /// exporting image. As with other machine summaries the caller must use
    /// the exporter's ABI and analysis contracts.
    pub fn import_with_source(&self, placements: &[Placement], image_sha1: Option<&str>) -> Result<(Effects, Scheme), String> {
        self.validate()?;
        let placement = Places(placements);
        let wire = &self.effects;
        let mut effects = Effects {
            register_inputs: reg_set(&wire.register_inputs),
            direct_inputs: reg_set(&wire.direct_inputs),
            raw_register_inputs: reg_set(&wire.raw_register_inputs),
            register_outputs: reg_set(&wire.register_outputs),
            must_write_regs: reg_set(&wire.must_write_regs),
            preserved_registers: reg_set(&wire.preserved_registers),
            nested_clobbers: reg_set(&wire.nested_clobbers),
            returning_writes: wire.returning_writes.as_deref().map(reg_set),
            returning_preserved: reg_set(&wire.returning_preserved),
            fixed_return: wire.fixed_return.map(|(bit, bounded)| FixedReturnCoverage { bit, bounded: bounded.map(|[a, b, c]| (a, b, c)) }),
            arch_host_observer: wire.arch_host_observer,
            unknown_causes: wire.unknown_causes,
            declared_noreturn: self.interface.declared_noreturn,
            parameter_accesses_truncated: wire.parameter_accesses_withheld,
            linked: true,
            ..Effects::default()
        };
        for name in &wire.flags {
            import_flag(&mut effects, name)?;
        }
        let mut dropped = [false; 2];
        for ((wire, regions, unknown, causes), dropped) in [
            (&wire.memory_reads, &mut effects.memory_reads, &mut effects.unknown_memory_read, &mut effects.unknown_causes.read),
            (&wire.memory_writes, &mut effects.memory_writes, &mut effects.unknown_memory_write, &mut effects.unknown_causes.write),
        ].into_iter().zip(&mut dropped) {
            for region in wire {
                match region.get(placement)? {
                    Some(region) => { regions.insert(region); }
                    None => {
                        *unknown = true;
                        causes.insert(UnknownCause::CalleeRebase);
                        *dropped = true;
                    }
                }
            }
        }
        // A caller establishing the fixed link mode reads these flags instead.
        let [dropped_reads, dropped_writes] = dropped;
        if let Some((_, read, write)) = effects.fixed_return.as_mut().and_then(|fixed| fixed.bounded.as_mut()) {
            *read |= dropped_reads;
            *write |= dropped_writes;
        }
        let mut origins = BTreeMap::new();
        for (reg, places) in &wire.return_origins {
            // A register keeps its origins only if every place is placed.
            if let Some(places) = places.iter().map(|place| place.get(placement)).collect::<Result<Option<Vec<_>>, _>>()? {
                origins.insert(RegId(*reg), places);
            }
        }
        effects.return_origins = origins;
        // As past the export cap (`Effects::for_import`), out-writes go with
        // any write the importer cannot state.
        for field in wire.out_writes.iter().filter(|_| !dropped_writes) {
            let Some(origins) = field.origins.iter().map(|place| place.get(placement)).collect::<Result<Option<Vec<_>>, _>>()? else { continue };
            let value = match field.value { Some(value) => value.get()?.filter(|&value| !placement.may_name(value)), None => None };
            let dispatch_table = field.dispatch_table.filter(|_| image_sha1.is_some() && effects.out_write_safe(effects.out_write_mode()))
                .and_then(|table| { let range = placement.holding(table)?; range.window.checked_add(table - range.start) });
            if value.is_none() && origins.is_empty() && dispatch_table.is_none() { continue; }
            if let Some(bytes) = field.return_min_bytes {
                if image_sha1.is_none() || !field.available(effects.declared, &wire.memory_writes)
                    || !self.interface.outputs.contains(&field.register)
                    || !effects.out_write_safe(effects.out_write_mode()) { continue; }
                effects.fresh_results.entry(RegId(field.register)).and_modify(|b| *b = (*b).min(bytes)).or_insert(bytes);
            }
            effects.out_writes.push(OutWrite {
                register: RegId(field.register), offset: field.offset,
                return_min_bytes: field.return_min_bytes,
                access: Access { width: width(field.bits)?, endian: if field.big_endian { Endian::Big } else { Endian::Little }, align: field.align },
                value, origins, dispatch_table,
            });
        }
        let returns = &self.returns;
        let mut values = Vec::with_capacity(returns.values.len());
        for &(reg, value) in &returns.values {
            if let Some(value) = value.get()?.filter(|&value| !placement.may_name(value)) {
                values.push((RegId(reg), value));
            }
        }
        let mut claims = Vec::new();
        if let Some(image_sha1) = image_sha1 && !returns.remainder_claims.is_empty() {
            if image_sha1.len() != 40 || !image_sha1.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("scoped return claim requires a linked image SHA-1".into());
            }
            let transport = RemainderTransport::Linked { image_sha1: image_sha1.into() };
            claims.clone_from(&returns.remainder_claims);
            for claim in &mut claims {
                claim.scoped.basis.transport = transport.clone();
            }
        }
        let returns = ReturnValues::from_parts(returns.mode, values, claims, returns.never);
        let mut scheme = Scheme::linked(self.interface.get(), returns);
        if let (Some(structure), Some(hash)) = (&self.structure, image_sha1) {
            structure.install(&mut scheme, hash)?;
        }
        Ok((effects, scheme))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn incomplete_direct_inputs_round_trip_with_their_witnesses() -> Result<(), String> {
        let scheme = Scheme::linked(Default::default(), Default::default());
        let effects = Effects {
            register_inputs: [RegId(1), RegId(2)].into(),
            direct_inputs: [RegId(2)].into(),
            direct_inputs_incomplete: true,
            ..Default::default()
        };
        let export = ExportSummary::new(&effects, &scheme);
        let bytes = serde_json::to_vec(&export).map_err(|error| error.to_string())?;
        let received: ExportSummary = serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
        let (imported, _) = received.import(&[])?;
        assert!(imported.direct_inputs_incomplete);
        assert_eq!(imported.direct_inputs, effects.direct_inputs);
        Ok(())
    }

    #[test]
    fn linked_effects_cannot_omit_host_observations() -> Result<(), String> {
        let scheme = Scheme::linked(Default::default(), Default::default());
        for effects in [
            Effects { unresolved_indirect: true, ..Default::default() },
            Effects {
                fixed_return: Some(FixedReturnCoverage { bit: true, bounded: Some((true, false, false)) }),
                ..Default::default()
            },
            Effects {
                unresolved_indirect: true,
                fixed_return: Some(FixedReturnCoverage { bit: true, bounded: None }),
                ..Default::default()
            },
            Effects { unknown_call: true, ..Default::default() },
            Effects { device_read: true, ..Default::default() },
            Effects { device_write: true, ..Default::default() },
            Effects { barrier: true, ..Default::default() },
            Effects {
                barrier: true,
                unresolved_indirect: true,
                fixed_return: Some(FixedReturnCoverage { bit: true, bounded: Some((false, false, false)) }),
                ..Default::default()
            },
            Effects { trap: true, trap_resumes: true, ..Default::default() },
            Effects { arch_host_observer: true, ..Default::default() },
        ] {
            let mut export = ExportSummary::new(&effects, &scheme);
            assert!(export.import(&[])?.0.host_observer);
            export.effects.flags.retain(|flag| flag != "host_observer");
            assert!(export.import(&[]).is_err_and(|error| error.contains("omit host observations")));
            if effects.device_read || effects.device_write || effects.barrier || effects.trap_resumes {
                let mut export = ExportSummary::new(&effects, &scheme);
                assert!(export.import(&[])?.0.arch_host_observer);
                export.effects.arch_host_observer = false;
                assert!(export.import(&[]).is_err_and(|error| error.contains("omit architectural host observations")));
            }
        }
        let mut unattested = serde_json::to_value(ExportSummary::new(
            &Effects { arch_host_observer: true, ..Default::default() }, &scheme,
        )).map_err(|error| error.to_string())?;
        unattested["effects"].as_object_mut().expect("export effects").remove("arch_host_observer");
        assert!(serde_json::from_value::<ExportSummary>(unattested).is_err());
        let mut unmodeled = ExportSummary::new(&Effects::default(), &scheme);
        unmodeled.interface.unmodeled = true;
        assert!(unmodeled.import(&[]).is_err_and(|error| error.contains("omit host observations")));
        unmodeled.effects.flags.push("host_observer".into());
        let (effects, imported_scheme) = unmodeled.import(&[])?;
        assert!(imported_scheme.interface().unmodeled && effects.host_observer_for(None));
        assert!(!effects.arch_host_observer_for(None));
        assert!(unmodeled.validate_conservative_unmodeled().is_err());
        unmodeled.effects.arch_host_observer = true;
        unmodeled.validate_conservative_unmodeled()?;
        assert!(unmodeled.import(&[])?.0.arch_host_observer_for(None));
        let (imported, _) = ExportSummary::new(&Effects { trap: true, ..Default::default() }, &scheme).import(&[])?;
        assert!(!imported.host_observer_for(None));
        assert!(!imported.arch_host_observer_for(None));

        let effects = Effects {
            trap: true,
            unresolved_indirect: true,
            fixed_return: Some(FixedReturnCoverage { bit: true, bounded: Some((false, false, false)) }),
            ..Default::default()
        };
        let (imported, _) = ExportSummary::new(&effects, &scheme).import(&[])?;
        assert!(!imported.host_observer_for(Some(true)));
        assert!(imported.host_observer_for(Some(false)));
        assert!(imported.host_observer_for(None));
        for token in [None, Some(true), Some(false)] {
            assert!(!imported.arch_host_observer_for(token));
        }
        let (imported, _) = ExportSummary::new(&Effects { arch_host_observer: true, ..effects }, &scheme).import(&[])?;
        for token in [None, Some(true), Some(false)] {
            assert!(imported.arch_host_observer_for(token));
        }
        Ok(())
    }
}
