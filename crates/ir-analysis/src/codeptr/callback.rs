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

/// A checked load through an initializer object.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct InitialRead {
    pub offset: i64,
    pub access: Access,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct InitialHead {
    pub node: u8,
    pub cell: Location,
    pub align: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct InitialLink {
    pub from: u8,
    pub to: u8,
    /// `None` forwards a pointer along a reaching definition or phi edge.
    pub read: Option<InitialRead>,
}

/// Observed pointer flow from exact global cells to a callback's base (node 0).
/// Memory edges name observed link loads, not arbitrary pointer-like fields.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct InitialDispatch {
    pub target: InitialRead,
    pub heads: Vec<InitialHead>,
    pub links: Vec<InitialLink>,
    pub conditions: Conditions,
}

impl InitialDispatch {
    pub fn valid(&self) -> bool {
        let width = self.target.access.width;
        let node = |n: u8| usize::from(n) < MAX_WALK;
        let access = |a: Access| a.width == width && a.align.is_power_of_two();
        matches!(width.bits(), 32 | 64) && access(self.target.access)
            && !self.heads.is_empty() && self.heads.len() + self.links.len() <= MAX_WALK
            && self.heads.iter().all(|head| node(head.node) && head.cell.stride == 0
                && u16::from(head.cell.bytes) * 8 == width.bits() && head.align.is_power_of_two())
            && self.links.iter().all(|link| node(link.from) && node(link.to)
                && link.read.is_none_or(|read| access(read.access)))
    }
}

/// Split one constant displacement without inventing a field from variable
/// arithmetic. Both operands already have the verified address width.
fn pointer_operand<'a>(address: &'a Operand, definition: Option<&'a ir_core::ast::Inst>) -> (&'a Operand, i64) {
    let Some(inst) = definition else { return (address, 0) };
    let (base, k, negative) = match (&inst.op, inst.args.as_slice()) {
        (Op::Binary(Binary::Add), [base @ Operand::Value(_), Operand::Imm(k)]
            | [Operand::Imm(k), base @ Operand::Value(_)]) => (base, k, false),
        (Op::Binary(Binary::Sub), [base @ Operand::Value(_), Operand::Imm(k)]) => (base, k, true),
        _ => return (address, 0),
    };
    let shift = 64 - k.width().bits().min(64);
    let raw = if negative { k.low_u64().wrapping_neg() } else { k.low_u64() };
    (base, ((raw << shift) as i64) >> shift)
}
impl Trace<'_, '_, '_> {
    fn split_pointer_operand<'a>(&'a self, address: &'a Operand) -> (&'a Operand, i64) {
        let definition = if let Operand::Value(id) = address {
            self.defs.get(id).map(|&(b, n)| &self.f.blocks[b.0 as usize].insts[n])
        } else { None };
        pointer_operand(address, definition)
    }

    pub(super) fn initial_dispatch(&self, target: Site) -> Option<InitialDispatch> {
        let width = self.cx.abi.pointer_width;
        if !matches!(width.bits(), 32 | 64) || self.is_frame_site(target) { return None; }
        let Site::Inst(block, n) = target else { return None };
        let load = |block: BlockId, n: usize| {
            let inst = &self.f.blocks[block.0 as usize].insts[n];
            let Op::ReadMem(access) = inst.op else { return None };
            (access.width == width
                && self.ranges.operand(block, &inst.args[0]).is_some_and(|v| v.width() == width))
                .then(|| (access, &inst.args[0]))
        };
        let (access, addr) = load(block, n)?;
        let (Operand::Value(base), offset) = self.split_pointer_operand(addr) else { return None };
        let mut path = InitialDispatch { target: InitialRead { offset, access },
            heads: Vec::new(), links: Vec::new(), conditions: Conditions::default() };
        let mut nodes = [(*base, block); MAX_WALK];
        let mut size = 1;
        let mut budget = MAX_WALK;
        let mut next = 0;
        while next < size {
            budget = budget.checked_sub(1)?;
            let (id, block) = nodes[next];
            let node = next as u8;
            next += 1;
            let mut add_parent = |base: &Operand, block, read| -> Option<()> {
                let Operand::Value(base) = base else { return Some(()) };
                let from = if let Some(i) = nodes[..size].iter().position(|&(id, _)| id == *base) {
                    i
                } else {
                    *nodes.get_mut(size)? = (*base, block);
                    size += 1;
                    size - 1
                };
                path.links.push(InitialLink { from: from as u8, to: node, read });
                Some(())
            };
            if self.defs.contains_key(&id) {
                let operand = Operand::Value(id);
                let (root, extension, conditions) = self.root(block, &operand);
                path.conditions.stack_frame |= conditions.stack_frame;
                path.conditions.open_call_preservation |= conditions.open_call_preservation;
                let Root::Load(read) = root else { continue };
                if extension.is_some() || self.is_frame_site(Site::Inst(read.block, read.index)) { continue; }
                let Some((access, addr)) = load(read.block, read.index) else { continue };
                if let Some(base) = (self.cx.constant)(Site::Inst(read.block, read.index))
                    .or_else(|| self.constant(read.block, addr))
                {
                    let cell = Location::of(base, 0, Some(1), access)?;
                    path.heads.push(InitialHead { node, cell, align: access.align });
                } else {
                    let (base, offset) = self.split_pointer_operand(addr);
                    add_parent(base, read.block, Some(InitialRead { offset, access }))?;
                }
            } else {
                let params = self.params.get_or_init(|| self.f.blocks.iter().enumerate().flat_map(|(n, body)| {
                    body.params.iter().enumerate().map(move |(i, binding)| (binding.id, (BlockId(n as u32), i)))
                }).collect());
                let Some(&(at, i)) = params.get(&id) else { continue };
                for &pred in &self.pred[at.0 as usize] {
                    for (n, edge) in self.f.blocks[pred.0 as usize].term.edges().enumerate() {
                        budget = budget.checked_sub(1)?;
                        if edge.block == at && self.ranges.reachable_edge(self.f, pred, n) {
                            add_parent(&edge.args[i], pred, None)?;
                        }
                    }
                }
            }
        }
        path.valid().then_some(path)
    }
}
impl Trace<'_, '_, '_> {
    pub(super) fn callback_store(
        &self, site: Site, access: Access, value: &Operand, destination: Option<Location>,
        (code, initial_data): (&dyn Fn(u64) -> bool, Option<&ReadOnlyImage<'_>>), facts: &mut Facts,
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
                } else if raw != 0 && raw.is_multiple_of(bytes)
                    && (self.cx.image.is_some_and(|image| image.read(raw, word).is_some())
                        || initial_data.is_some_and(|data| data.read(raw, word).is_some()))
                    && destination.is_none_or(|loc| loc.stride != 0 || loc.base.is_multiple_of(u64::from(access.align)))
                {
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
