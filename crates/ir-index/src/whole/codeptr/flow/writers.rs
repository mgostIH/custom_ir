//! Unlike the closed registry analysis these are positive observations only.
//! Keep the exact cell (or installed class) and every contributing instruction.
use super::*;
use crate::{FieldBase, FieldKey, WriterAccounting, WriterCoverage};
use ir_analysis::codeptr::flow::{Alternatives, CopySource};

#[derive(Default)]
pub(super) struct Observed(BTreeMap<FieldKey, Option<registry::Cell>>);

impl Observed {
    pub(super) fn build(world: &World<'_, '_, '_>, abi: &Abi<'_>, known: &dyn Fn(Address) -> bool) -> Self {
        let mut out = Self::default();
        let bytes = u64::from(world.width.bits() / 8);
        let access = Access { width: world.width, endian: Endian::Little, align: 1 };
        let mut fuel = MAX_IMAGE_WORK / 4;
        for (&owner, &(body, row)) in &world.bodies {
            if row.unmodeled_here || row.effects_mode.is_some() || row.declared_here || row.proved_receipt_here { continue; }
            for (i, block) in body.blocks.iter().enumerate() {
                for store in &block.stores {
                    let Some(addr) = store.address else { continue };
                    if store.local.is_some() || addr.index.stride != 0 || store.access.endian != Endian::Little
                        || store.access.width.bits() % world.width.bits() != 0 { continue; }
                    let Some(mut key) = world.field_key(owner, addr) else { continue };
                    let alternatives = match body.alternatives.get(&At { block: BlockId(i as u32), index: store.index }) {
                        Some(Alternatives::Overflow) => { out.0.insert(key, None); continue; }
                        Some(Alternatives::Complete(list)) => list.as_slice(),
                        None => &[],
                    };
                    let Some(writer) = Writer::new(owner, BlockId(i as u32), store) else { continue };
                    let mut conditions = (world.premises)(owner);
                    conditions.stack_frame |= body.assumes_private_frame;
                    join_conditions(&mut conditions, addr.conditions.into());
                    if let Some(value) = store.value { join_conditions(&mut conditions, value.conditions.into()); }
                    for lane in 0..store.access.width.bits() / world.width.bits() {
                        if lane != 0 {
                            let FieldBase::GlobalBase(base) = &mut key.base else { break };
                            let Some(next) = base.checked_add(bytes) else { break };
                            *base = next;
                        }
                        let base = match key.base {
                            FieldBase::GlobalBase(cell) => cell,
                            FieldBase::Object(_) | FieldBase::Vtable(_) => key.byte_offset as u64,
                        };
                        let mut add = |raw: u64| {
                            let Some(target) = (abi.code_pointer)(raw) else { return };
                            if target.context != owner.context || !known(target) { return; }
                            let slot = out.0.entry(key).or_insert_with(|| Some(registry::Cell::default()));
                            let Some(cell) = slot else { return };
                            let witness = writer.record(base, target, conditions);
                            if cell.writers.contains(&witness) { return; }
                            cell.targets.insert(target, false);
                            if cell.writers.len() == MAX_WRITERS_PER_SITE || cell.targets.len() > MAX_ALTERNATIVES {
                                *slot = None;
                                return;
                            }
                            cell.writers.push(witness);
                            join_conditions(&mut cell.conditions, conditions);
                        };
                        if let Some(value) = store.value && let Base::Static(raw) = value.base { add(raw); }
                        for source in body.copies.get(&writer.at).into_iter().chain(alternatives) {
                            if fuel == 0 { return Self::default(); }
                            fuel -= 1;
                            match source {
                                CopySource::Literal(bits) => {
                                    let raw = (*bits >> (lane * world.width.bits())) as u64;
                                    add(if world.width == Width::B32 { raw & u64::from(u32::MAX) } else { raw });
                                }
                                CopySource::Memory(src) => {
                                    if let Some(word) = src.checked_add(u64::from(lane) * bytes).and_then(|at| world.image.read(at, access)) {
                                        add(word.low_u64());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }

    pub(super) fn lookup(&self, world: &World<'_, '_, '_>, owner: Address, site: &IndirectSite) -> Option<(&registry::Cell, WriterAccounting)> {
        if site.transfer != Some(Transfer::Context(owner.context)) || site.extension.is_some() { return None; }
        let body = world.bodies.get(&owner)?.0;
        let target = body.blocks.get(site.block.0 as usize)?.target?;
        let Base::Load(at) = target.base else { return None };
        let &(addr, access) = body.reads.get(&at)?;
        if target.offset != 0 || target.index.stride != 0 || addr.index.stride != 0 || access.width != world.width
            || access.endian != Endian::Little { return None; }
        let key = world.field_key(owner, addr)?;
        match (key.base, &site.origin) {
            (FieldBase::GlobalBase(cell), Some(Origin::Field(loc))) if *loc == ir_analysis::codeptr::Location::cell(cell,
                (world.width.bits()/8) as u8, false) && cell.is_multiple_of(u64::from(access.align.max(1))) => {}
            (FieldBase::Vtable(_), None | Some(Origin::ParameterTable(_))) => {}
            _ => return None,
        }
        let cell = self.0.get(&key)?.as_ref()?;
        Some((cell, WriterAccounting { field: key, coverage: WriterCoverage::OpaqueOrExternal }))
    }
}

impl World<'_, '_, '_> {
    fn field_key(&self, owner: Address, path: Path) -> Option<FieldKey> {
        let base = match path.base {
            Base::Static(cell) if cell.is_multiple_of(u64::from(self.width.bits()/8)) => FieldBase::GlobalBase(cell),
            Base::Entry(reg) if reg == self.this && !self.rebound.contains(&owner) => {
                let [anchor] = self.members.get(&owner)?.as_slice() else { return None };
                FieldBase::Vtable(anchor.table)
            }
            Base::Entry(_) | Base::Result(..) | Base::Load(_) | Base::Static(_) => return None,
        };
        Some(FieldKey { base, byte_offset: path.offset })
    }
}
