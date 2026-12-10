use super::*;

const MAX_WALK: usize = 32;
const MAX_REGISTER_SCAN: usize = 128;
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
    /// Per-head and per-link ABI premises; older readers use the aggregate.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub open_call_paths: Option<[u32; 2]>,
    /// Per-head and per-link spill/reload premises.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stack_frame_paths: Option<[u32; 2]>,
    pub conditions: Conditions,
}

impl InitialDispatch {
    pub fn valid(&self) -> bool {
        let width = self.target.access.width;
        let node = |n: u8| usize::from(n) < MAX_WALK;
        let access = |a: Access| a.width == width && a.align.is_power_of_two();
        matches!(width.bits(), 32 | 64) && access(self.target.access)
            && !self.heads.is_empty() && self.heads.len() + self.links.len() <= MAX_WALK
            && [self.open_call_paths, self.stack_frame_paths].into_iter().flatten().all(|[heads, links]| {
                u64::from(heads) < 1u64 << self.heads.len()
                    && u64::from(links) < 1u64 << self.links.len()
            })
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

    /// Candidate-only reaching definitions. Unlike the scalar trace, a join
    /// keeps each observed definition and drops paths clobbered by a call.
    fn initial_register_sources(
        &self, mut block: BlockId, mut end: usize, reg: RegId, budget: &mut usize,
        scan: &mut usize, mut emit: impl FnMut(&Operand, BlockId, bool) -> Option<()>,
    ) -> Option<()> {
        let mut pending = [(BlockId(0), false); MAX_WALK];
        let mut conditional = false;
        let (mut cursor, mut queued) = (0, 0);
        loop {
            *budget = budget.checked_sub(1)?;
            let body = &self.f.blocks[block.0 as usize];
            let mut stop = false;
            for inst in body.insts[..end].iter().rev() {
                *scan = scan.checked_sub(1)?;
                if let Op::WriteReg(written, width) = inst.op && written == reg {
                    if width == self.cx.abi.pointer_width { emit(&inst.args[0], block, conditional)?; }
                    stop = true;
                    break;
                }
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    stop = true;
                    break;
                }
            }
            if !stop && block != BlockId(0) {
                for &previous in &self.pred[block.0 as usize] {
                    let term = &self.f.blocks[previous.0 as usize].term;
                    let mut reachable = false;
                    for (n, edge) in term.edges().enumerate() {
                        *budget = budget.checked_sub(1)?;
                        if edge.block == block { *budget = budget.checked_sub(edge.args.len())?; }
                        if edge.block == block && self.ranges.reachable_edge_metered(self.f, previous, n, budget)? {
                            reachable = true;
                            break;
                        }
                    }
                    if !reachable { continue; }
                    let mut conditional = conditional;
                    if matches!(term, Term::Call { .. }) {
                        if self.closed(term).is_some() {
                            if !self.preserved(term, reg) { continue; }
                        } else {
                            if reg == self.cx.abi.stack_pointer || !self.cx.abi.callee_saved.contains(&reg) { continue; }
                            conditional = true;
                        }
                    }
                    let state = (previous, conditional);
                    if !pending[..queued].contains(&state) {
                        *pending.get_mut(queued)? = state;
                        queued += 1;
                    }
                }
            }
            if cursor == queued { return Some(()); }
            (block, conditional) = pending[cursor];
            end = self.f.blocks[block.0 as usize].insts.len();
            cursor += 1;
        }
    }

    pub(super) fn initial_dispatch<'s>(&'s self, target: Site, fallback: impl Fn() -> Option<&'s Self>) -> Option<InitialDispatch> {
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
            heads: Vec::new(), links: Vec::new(), conditions: Conditions::default(),
            open_call_paths: None, stack_frame_paths: None };
        let mut nodes = [(*base, block); MAX_WALK];
        let mut size = 1;
        let mut budget = MAX_WALK;
        let mut scan = MAX_REGISTER_SCAN;
        let mut conditional_links = 0u32;
        let mut conditional_heads = 0u32;
        let mut frame_links = 0u32;
        let mut frame_heads = 0u32;
        let mut next = 0;
        while next < size {
            budget = budget.checked_sub(1)?;
            let (id, block) = nodes[next];
            let node = next as u8;
            next += 1;
            let mut add_parent = |base: &Operand, block, read, conditions: Conditions| -> Option<()> {
                let Operand::Value(base) = base else { return Some(()) };
                let from = if let Some(i) = nodes[..size].iter().position(|&(id, _)| id == *base) {
                    i
                } else {
                    *nodes.get_mut(size)? = (*base, block);
                    size += 1;
                    size - 1
                };
                let link = InitialLink { from: from as u8, to: node, read };
                if let Some(i) = path.links.iter().position(|&old| old == link) {
                    if !conditions.open_call_preservation { conditional_links &= !(1 << i); }
                    if !conditions.stack_frame { frame_links &= !(1 << i); }
                } else {
                    if path.links.len() == MAX_WALK { return None; }
                    if conditions.open_call_preservation { conditional_links |= 1 << path.links.len(); }
                    if conditions.stack_frame { frame_links |= 1 << path.links.len(); }
                    path.links.push(link);
                }
                Some(())
            };
            if let Some(&(defined, index)) = self.defs.get(&id) {
                if let Op::ReadReg(reg, word) = self.f.blocks[defined.0 as usize].insts[index].op {
                    if word == width {
                        self.initial_register_sources(defined, index, reg, &mut budget, &mut scan,
                            |base, from, open_call_preservation| add_parent(base, from, None,
                                Conditions { open_call_preservation, stack_frame: false }))?;
                    }
                    continue;
                }
                let operand = Operand::Value(id);
                let (root, extension, conditions) = self.root(block, &operand);
                let (root, extension, conditions) = if matches!(root, Root::Load(_)) {
                    (root, extension, conditions)
                } else if let Some(fallback) = fallback() {
                    fallback.root(block, &operand)
                } else { continue };
                let Root::Load(read) = root else { continue };
                if extension.is_some() || self.is_frame_site(Site::Inst(read.block, read.index)) { continue; }
                let Some((access, addr)) = load(read.block, read.index) else { continue };
                let base = (self.cx.constant)(Site::Inst(read.block, read.index))
                    .or_else(|| self.constant(read.block, addr));
                let fallback_base = if base.is_none() {
                    fallback().and_then(|fallback| fallback.constant(read.block, addr))
                } else { None };
                if let Some(base) = base.or(fallback_base) {
                    let cell = Location::of(base, 0, Some(1), access)?;
                    if path.heads.len() == MAX_WALK { return None; }
                    if conditions.open_call_preservation || fallback_base.is_some() {
                        conditional_heads |= 1 << path.heads.len();
                    }
                    if conditions.stack_frame { frame_heads |= 1 << path.heads.len(); }
                    path.heads.push(InitialHead { node, cell, align: access.align });
                }
                if base.is_none() {
                    let (base, offset) = self.split_pointer_operand(addr);
                    add_parent(base, read.block, Some(InitialRead { offset, access }), conditions)?;
                }
            } else {
                let params = self.params.get_or_init(|| self.f.blocks.iter().enumerate().flat_map(|(n, body)| {
                    body.params.iter().enumerate().map(move |(i, binding)| (binding.id, (BlockId(n as u32), i)))
                }).collect());
                let Some(&(at, i)) = params.get(&id) else { continue };
                for &pred in &self.pred[at.0 as usize] {
                    for (n, edge) in self.f.blocks[pred.0 as usize].term.edges().enumerate() {
                        budget = budget.checked_sub(1)?;
                        if edge.block == at { budget = budget.checked_sub(edge.args.len())?; }
                        if edge.block == at && self.ranges.reachable_edge_metered(self.f, pred, n, &mut budget)? {
                            add_parent(&edge.args[i], pred, None, Conditions::default())?;
                        }
                    }
                }
            }
        }
        if !path.valid() { return None; }
        // A clobbered/dead arm has no path from any head. Do not mark the
        // site's other witnesses for a premise used only by that arm.
        let mut reached = path.heads.iter().fold(0u32, |bits, head| bits | 1 << head.node);
        let mut used_links = 0u32;
        loop {
            let previous = reached;
            for (i, link) in path.links.iter().enumerate() {
                if reached & (1 << link.from) == 0 { continue; }
                used_links |= 1 << i;
                reached |= 1 << link.to;
            }
            if reached == previous { break; }
        }
        let mut next = 0;
        let mut retained_calls = 0;
        let mut retained_frames = 0;
        let mut kept = 0;
        path.links.retain(|_| {
            let bit = 1 << next;
            next += 1;
            if used_links & bit == 0 { return false; }
            if conditional_links & bit != 0 { retained_calls |= 1 << kept; }
            if frame_links & bit != 0 { retained_frames |= 1 << kept; }
            kept += 1;
            true
        });
        if conditional_heads | retained_calls != 0 {
            path.conditions.open_call_preservation = true;
            path.open_call_paths = Some([conditional_heads, retained_calls]);
        }
        if frame_heads | retained_frames != 0 {
            path.conditions.stack_frame = true;
            path.stack_frame_paths = Some([frame_heads, retained_frames]);
        }
        Some(path)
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
