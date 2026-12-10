use super::*;

const MAX_WALK: usize = 32;
const MAX_LANES: u16 = 8;

/// One native pointer-sized lane stored by an instruction. Wider copies are
/// split only when individual words can be traced to observed immutable data.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct CallbackStore {
    pub site: Site,
    pub lane: u16,
    pub value: u64,
    pub table: bool,
    pub cell: Option<Location>,
}

impl Trace<'_, '_, '_> {
    pub(super) fn callback_store(
        &self, site: Site, access: Access, value: &Operand, destination: Option<Location>,
        code: &dyn Fn(u64) -> bool, facts: &mut Facts,
    ) {
        let Site::Inst(block, _) = site else { return };
        let width = self.cx.abi.pointer_width;
        let bits = width.bits();
        if !matches!(bits, 32 | 64) || !access.width.bits().is_multiple_of(bits) || self.is_frame_site(site) { return; }
        let lanes = access.width.bits() / bits;
        if lanes > MAX_LANES || lanes != 1 && destination.is_none_or(|loc| loc.stride != 0) { return; }
        let word = Access { width, endian: access.endian, align: bits / 8 };
        let bytes = u64::from(word.align);
        let cell = |lane: u16| {
            let dest = destination?;
            Some(Location { base: dest.base.checked_add(u64::from(lane))?, bytes: word.align as u8, ..dest })
        };
        let mut budget = MAX_WALK;
        for lane in 0..lanes {
            let shift = if access.endian == Endian::Little { lane } else { lanes - 1 - lane } * bits;
            let lane = lane * word.align;
            let mut candidates = BTreeSet::new();
            self.callback_values(block, value, shift, width, &mut budget, &mut |raw| {
                if code(raw) {
                    candidates.insert((raw, false));
                } else if raw.is_multiple_of(bytes) && self.cx.image.is_some_and(|image| image.read(raw, word).is_some()) {
                    candidates.insert((raw, true));
                }
            });
            let global = cell(lane);
            for (value, table) in candidates {
                if !table && let Some(cell) = global {
                    if facts.stores.last() != Some(&(site, cell, value)) { facts.stores.push((site, cell, value)); }
                } else {
                    facts.callback_stores.push(CallbackStore { site, lane, value, table, cell: global });
                }
            }
        }
    }

    /// Collect individually backed values, not every number in a joined range.
    /// A nonconstant predecessor supplies no value, not evidence against other
    /// predecessors. All contributions remain candidate witnesses.
    fn callback_values(
        &self, block: BlockId, op: &Operand, shift: u16, width: Width, budget: &mut usize,
        emit: &mut dyn FnMut(u64),
    ) {
        let Some(left) = budget.checked_sub(1) else { return };
        *budget = left;
        let lane = |raw: u64| raw & mask(width);
        if let Operand::Imm(bits) = op {
            let value = if let Some(big) = bits.as_biguint() {
                let mut words = big.iter_u64_digits();
                let low = words.nth(usize::from(shift / 64)).unwrap_or_default();
                let off = shift % 64;
                low >> off | if off == 0 { 0 } else { words.next().unwrap_or_default() << (64 - off) }
            } else {
                bits.low_u64().checked_shr(u32::from(shift)).unwrap_or_default()
            };
            emit(lane(value));
            return;
        }
        if shift + width.bits() <= 64 && let Some(raw) = self.constant(block, op) {
            emit(lane(raw >> shift));
            return;
        }
        let Operand::Value(id) = op else { return };
        if let Some(&(at, index)) = self.defs.get(id) {
            let inst = &self.f.blocks[at.0 as usize].insts[index];
            match (&inst.op, inst.args.as_slice()) {
                (Op::ReadMem(access), [addr]) if shift + width.bits() <= access.width.bits() => {
                    self.callback_values(at, addr, 0, self.cx.abi.pointer_width, budget, &mut |addr| {
                        let Some(image) = self.cx.image else { return };
                        let bytes = u64::from(access.width.bits() / 8);
                        if bytes == 0 || !addr.is_multiple_of(bytes) || !addr.is_multiple_of(u64::from(access.align)) {
                            return;
                        }
                        let lane_shift = match access.endian {
                            Endian::Little => shift,
                            Endian::Big => access.width.bits() - width.bits() - shift,
                        };
                        if lane_shift.is_multiple_of(8) {
                            let word = Access { width, endian: access.endian, align: width.bits() / 8 };
                            if let Some(bits) = addr.checked_add(u64::from(lane_shift / 8))
                                .and_then(|at| image.read(at, word))
                            {
                                emit(bits.low_u64());
                            }
                        } else if let Some(bits) = image.read(addr, *access) {
                            self.callback_values(at, &Operand::Imm(bits), shift, width, &mut 1, emit);
                        }
                    });
                }
                (Op::ReadReg(reg, word), []) => {
                    if let Root::Value(value, from) = self.reaching(at, index, *reg, Some(*word)) {
                        self.callback_values(from, value, shift, width, budget, emit);
                    }
                }
                _ => {}
            }
            return;
        }
        let params = self.params.get_or_init(|| self.f.blocks.iter().enumerate().flat_map(|(n, body)| {
            body.params.iter().enumerate().map(move |(i, binding)| (binding.id, (BlockId(n as u32), i)))
        }).collect());
        let Some(&(at, i)) = params.get(id) else { return };
        for &pred in &self.pred[at.0 as usize] {
            for (index, edge) in self.f.blocks[pred.0 as usize].term.edges().enumerate() {
                let Some(left) = budget.checked_sub(1) else { return };
                *budget = left;
                if edge.block != at || !self.ranges.reachable_edge(self.f, pred, index) { continue; }
                if let Some(incoming) = edge.args.get(i) {
                    self.callback_values(pred, incoming, shift, width, budget, emit);
                }
            }
        }
    }
}
