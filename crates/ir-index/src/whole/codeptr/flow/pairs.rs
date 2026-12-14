//! Separated data and metadata, not a vptr embedded in the forwarded object.
//! Keep both words in the same SSA/stack slice; never join register inventories.
use super::*;
use crate::{FatPointer, PairSource};

/// An entry pair may reach the transfer through a spill which defeated the
/// ordinary parameter-table classification. Resolve the table in each actual
/// caller, never by scanning all words at the given displacement.
pub(super) fn query(owner: Address, body: &Body, site: &IndirectSite, pair: FatPointer) -> Option<Query> {
    let PairSource::Registers { table, .. } = pair.source else { return None };
    if site.origin.is_some() { return None; }
    let target = body.blocks[site.block.0 as usize].target?;
    let Base::Load(at) = target.base else { return None };
    let &(_, access) = body.reads.get(&at)?;
    let mut start = Demand::new(owner, at, Path::new(Base::Entry(RegId(table))));
    start.proof.include(site.conditions.into());
    start.proof.include(target.conditions.into());
    Some(Query { start, offset: pair.slot, access, dispatch: false, lookup: false })
}

pub(super) fn pair(body: &Body, block: BlockId, abi: &Abi<'_>) -> Option<FatPointer> {
    let b = body.blocks.get(block.0 as usize)?;
    let width = abi.pointer_width;
    let bytes = i64::from(width.bits() / 8);
    if let Some(read) = body.dispatches.get(&block)
        && let Some((reg, data, mut conditions)) = read.data_lane
        && read.access.width == width && read.access.endian == Endian::Little && abi.args.first() == Some(&reg)
        && read.offset >= 0 && read.offset % bytes == 0 && read.offset / bytes < MAX_DISPATCH_WORDS as i64 {
        conditions.open_call_preservation |= read.conditions.open_call_preservation;
        conditions.stack_frame |= read.conditions.stack_frame;
        return Some(FatPointer { source: PairSource::Fields { data, table: data.checked_add(bytes)? },
            data_argument: reg.0, slot: read.offset, conditions });
    }
    let first = *abi.args.first()?;
    let data = b.argument(first)?;
    let target = b.target?;
    let Base::Load(at) = target.base else { return None };
    let &(table, access) = body.reads.get(&at)?;
    if access.width != width || access.endian != Endian::Little || target.offset != 0 || target.index.stride != 0
        || data.offset != 0 || data.index.stride != 0 || table.index.stride != 0 || table.offset < 0 || table.offset % bytes != 0
        || table.offset / bytes >= MAX_DISPATCH_WORDS as i64 { return None; }
    let source = match (data.base, table.base) {
        (Base::Entry(d), Base::Entry(t)) if abi.args.windows(2).any(|a| a == [d,t]) => {
            PairSource::Registers { data: d.0, table: t.0 }
        }
        (Base::Load(d), Base::Load(t)) if d.block == t.block && d.index < t.index => {
            let epoch = body.blocks.get(d.block.0 as usize)?;
            let between = |i| d.index < i && i < t.index;
            if epoch.clobber.is_some_and(between) || epoch.stores.iter().any(|s| between(s.index)) { return None; }
            let &(a, da) = body.reads.get(&d)?;
            let &(b, ta) = body.reads.get(&t)?;
            if [da, ta].iter().any(|a| a.width != width || a.endian != Endian::Little) || a.index != b.index
                || a.index.stride != 0 && body.indexed_addresses.get(&d).zip(body.indexed_addresses.get(&t)).is_none_or(|(x,y)| x != y) {
                return None;
            }
            if a.base != b.base || a.offset.checked_add(bytes) != Some(b.offset) { return None; }
            PairSource::Fields { data: a.offset, table: b.offset }
        }
        _ => return None,
    };
    let conditions = ir_analysis::codeptr::Conditions {
        open_call_preservation: data.conditions.open_call_preservation || table.conditions.open_call_preservation,
        stack_frame: data.conditions.stack_frame || table.conditions.stack_frame,
    };
    Some(FatPointer { source, data_argument: first.0, slot: table.offset, conditions })
}
