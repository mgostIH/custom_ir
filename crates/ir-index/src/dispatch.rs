use std::collections::{BTreeMap, BTreeSet};

use ir_analysis::{Pc, codeptr::{IndirectSite, Transfer}, effects::Placement};
use ir_core::{ast::{Access, Endian, Width}, provenance::Address};
use serde::{Deserialize, Serialize};

pub(crate) const MAX_TABLES: usize = 4096;
pub(crate) const MAX_WORDS: usize = 512;

/// Table words follow the target's stored pointer format, not the register width.
pub fn word_format(abi: &arch_common::Abi<'_>) -> (u16, bool) {
    checked_word_format(abi)
        .unwrap_or_else(|| (abi.pointer_displacement.word_width(abi.pointer_width).bits(), false))
}

/// Checked table word format, returning `None` when `abi` does not match a
/// recognized canonical target contract.
pub(crate) fn checked_word_format(abi: &arch_common::Abi<'_>) -> Option<(u16, bool)> {
    arch_common::MachineTarget::for_abi(abi)
        .map(|target| target.profile().pointer_layout().word_format())
}
/// A bounded prefix of an immutable dispatch table. Offsets are implicit:
/// target `i` is at `base + i * (bits / 8)`. This is not a size claim.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DispatchTable {
    pub base: u64,
    pub bits: u16,
    #[serde(default, skip_serializing_if = "super::is_false")]
    pub big_endian: bool,
    pub targets: Vec<Pc>,
}

/// Geometry available to targeted reads without opening the table record.
pub(crate) fn slot_index(offset: i64, bits: u16) -> Option<usize> {
    let offset = usize::try_from(offset).ok()?;
    let step = match bits { 32 => 4, 64 => 8, _ => return None };
    (offset.is_multiple_of(step) && offset / step < MAX_WORDS).then_some(offset / step)
}

impl DispatchTable {
    pub(crate) fn geometry(&self) -> Option<(u64, u64)> {
        let step = match self.bits { 32 => 4, 64 => 8, _ => return None };
        if !self.base.is_multiple_of(step) || self.targets.is_empty() || self.targets.len() > MAX_WORDS { return None; }
        Some((self.base, self.base.checked_add(step * self.targets.len() as u64)?))
    }

    /// Place the table and every target in one window, or reject it whole.
    pub fn placed(&self, range: Placement) -> Option<Self> {
        let (start, end) = self.geometry()?;
        if start < range.start || end > range.end { return None; }
        let place = |pc: u64| (range.start..range.end).contains(&pc)
            .then(|| range.window.checked_add(pc - range.start)).flatten();
        Some(Self { base: place(start)?, targets: self.targets.iter().map(|&Pc(context, pc)| Some(Pc(context, place(pc)?)))
            .collect::<Option<_>>()?, ..*self })
    }

    pub(crate) fn matches(&self, bits: u16, big_endian: bool) -> bool {
        (self.bits, self.big_endian) == (bits, big_endian)
    }

    /// Local words come from the validated loader run. Imported words have
    /// already passed archive and placement checks, but still need the same
    /// geometry and native pointer format before use by either flow lane.
    pub(crate) fn flow_prefix(&self, bits: u16, words: Option<&[Address]>) -> bool {
        self.matches(bits, false) && self.geometry().is_some() && words.is_none_or(|run|
            self.targets.iter().copied().eq(run.iter().take(self.targets.len()).copied().map(Pc::from)))
    }

    pub(crate) fn target(&self, offset: i64, access: Access, site: &IndirectSite) -> Option<Address> {
        if site.extension.is_some() { return None; }
        ir_analysis::codeptr::flow::dispatch_word(self.base,offset,access,(self.bits,self.big_endian))?;
        let target = Address::from(self.slot(offset)?);
        (site.transfer == Some(Transfer::Context(target.context))).then_some(target)
    }

    pub(crate) fn slot(&self, offset: i64) -> Option<Pc> {
        self.targets.get(slot_index(offset, self.bits)?).copied()
    }
}

pub(crate) fn layout(tables: &[DispatchTable], base: u64) -> Option<&DispatchTable> {
    tables.binary_search_by_key(&base, |table| table.base).ok().map(|i| &tables[i])
}

/// Whether an address lies in any of the sorted, nonoverlapping table spans.
pub(crate) fn contains_address(tables: &[DispatchTable], address: u64) -> bool {
    let past = tables.partition_point(|table| table.base <= address);
    past > 0 && tables[past - 1].geometry().is_some_and(|(_, end)| address < end)
}

/// Tables referenced by final out-writes only. Stop at another known base or
/// the first word that does not name an analyzed entry; never scan writable
/// ranges, guess a target beyond the prefix, or export raw image bytes.
pub(crate) fn export(
    summaries: &mut BTreeMap<Address, ir_analysis::effects::ExportSummary>,
    image: Option<&ir_passes::ReadOnlyImage<'_>>,
    data: &[(u64, u64)],
    abi: &arch_common::Abi<'_>,
    entries: &dyn Fn(Address) -> bool,
    linked: &BTreeMap<u64, DispatchTable>,
    seen: impl Iterator<Item = u64>,
) -> Vec<DispatchTable> {
    let Some(expected_format) = arch_common::MachineTarget::for_abi(abi)
        .map(|target| target.profile().pointer_layout().word_format())
    else {
        for summary in summaries.values_mut() {
            summary.bind_dispatch_tables(|_, _, _, _| false);
        }
        return Vec::new();
    };
    let mut candidates = BTreeMap::new();
    for (base, bits, endian, relocated) in summaries.values().flat_map(|summary| summary.dispatch_candidates()) {
        if (bits, endian) != expected_format { continue; }
        let format = (bits, endian);
        let slot = candidates.entry((base, relocated)).or_insert(Some(format));
        if *slot != Some(format) { *slot = None; }
    }
    if candidates.is_empty() { return Vec::new(); }
    let boundaries: BTreeSet<_> = seen.chain(candidates.keys().filter_map(|&(base, relocated)| (!relocated).then_some(base))).collect();
    let mut tables = BTreeMap::new();
    for (&(base, relocated), &format) in &candidates {
        if tables.len() == MAX_TABLES && !tables.contains_key(&base) { break; }
        let Some((bits, big_endian)) = format else { continue };
        if relocated {
            if let Some(table) = linked.get(&base).filter(|table| table.matches(bits, big_endian)) {
                tables.insert(base, (table.clone(), true));
            }
            continue;
        }
        let Some(image) = image else { continue; };
        let step = u64::from(bits / 8);
        if !base.is_multiple_of(step) { continue; }
        let Some(end) = data.iter().find_map(|&(start, end)| (start..end).contains(&base).then_some(end)) else { continue };
        let end = boundaries.range((std::ops::Bound::Excluded(base), std::ops::Bound::Unbounded)).next()
            .map_or(end, |&next| end.min(next));
        let access = Access { width: Width::new(bits).expect("pointer width"), endian: if big_endian { Endian::Big } else { Endian::Little }, align: bits / 8 };
        let targets: Vec<_> = (0..MAX_WORDS).map_while(|i| {
            let address = base.checked_add(i as u64 * step)?;
            if address.checked_add(step)? > end { return None; }
            let raw = image.read(address, access)?.low_u64();
            abi.code_pointer.decode(raw).filter(|&target| target.pc == raw && entries(target)).map(Pc::from)
        }).collect();
        if !targets.is_empty() { tables.insert(base, (DispatchTable { base, bits, big_endian, targets }, false)); }
    }
    for summary in summaries.values_mut() {
        summary.bind_dispatch_tables(|base, bits, big_endian, relocated| tables.get(&base)
            .is_some_and(|(table, linked)| relocated == *linked && table.matches(bits, big_endian)));
    }
    tables.into_values().map(|(table, _)| table).collect()
}
