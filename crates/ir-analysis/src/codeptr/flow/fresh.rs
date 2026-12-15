//! A proof starts at a single dynamic birth and ends at the *load*, not
//! the transfer. Losing the proof is absorbing; an SSA slice alone is never
//! evidence that there were no other uses of the same value.
use super::*;
use crate::{memory::{ConfinedEscape, Freshness, GlobalRegion, Preservation, Publication}, project::Allocation};

mod call;
mod forward;
mod join;
use forward::Forwarded;

pub struct Environment<'a> {
    pub regions: &'a [GlobalRegion],
    /// Only exact, loader-validated words from the immutable table prefix.
    pub method: &'a dyn Fn(u64, i64) -> Option<Address>,
    /// Independent global access witness for a captured buffer slot.
    pub buffer: &'a dyn Fn(&Publication) -> bool,
    /// A refined global footprint is only permission to attempt the full
    /// instruction walk, never evidence of preservation on its own.
    pub preservation: &'a dyn Fn(Address, &[Publication]) -> Option<Preservation>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectState {
    pub origin: Freshness,
    /// Sorted by field. The local point distinguishes stores sharing a PC.
    pub stamps: Vec<(Stamp, Option<At>)>,
    pub conditions: Conditions,
    /// Import whose placed stamp is being observed. Not re-exportable.
    pub binding: Option<Address>,
}

impl ObjectState {
    fn include(&mut self, conditions: Conditions) {
        self.conditions.include(conditions);
        for (stamp, _) in &mut self.stamps {
            stamp.stack_frame |= self.conditions.stack_frame;
            stamp.open_call_preservation |= self.conditions.open_call_preservation;
        }
    }
}

#[derive(Clone)]
pub enum Source {
    Declared(Allocation),
    Forwarded(Forwarded),
    Factory(ObjectState),
}

/// One failed proof path. This is diagnostic only; successful paths still
/// participate in exactly the same must checks as before.
#[derive(Clone, Copy, Debug)]
pub struct Rejection {
    pub owner: Address,
    pub at: At,
    pub reason: &'static str,
    pub callee: Option<Address>,
}

#[derive(Default)]
pub struct Certificates {
    pub rejection: Option<Rejection>,
    /// First failed operation for each distinct allocation call in the caller.
    pub rejected_births: Vec<(BlockId, Rejection)>,
    pub forwarded: Option<Forwarded>,
    pub returned: Option<ObjectState>,
    /// Local allocation calls supplying the certified non-null exits.
    pub returned_births: Vec<BlockId>,
    pub reads: BTreeMap<At, ObjectState>,
    pub exclusive_receivers: Vec<(BlockId, Conditions)>,
    pub exclusive_results: Vec<(BlockId, Conditions)>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Value {
    Pointer(i64),
    Derived,
    Status(u16),
    ZeroTest(bool),
}

impl Value {
    fn alias(self) -> bool { matches!(self, Self::Pointer(_) | Self::Derived) }
}

#[derive(Clone)]
struct State {
    object: ObjectState,
    /// Callee selected at a witnessed vptr load in this block, not from
    /// the potentially different contents at the time of the transfer.
    method: Option<Address>,
    registers: BTreeMap<RegId, Value>,
    values: BTreeMap<ValueId, Value>,
    // An aligned out-parameter must be read on the zero-status arm and
    // cleared before another call or return. Never generalize it to a spill.
    slot: Option<Interval>,
    spill: Option<(Interval, Value)>,
    success: bool,
}

impl State {
    fn exclusive(&self, reg: Option<&RegId>) -> bool {
        self.success && self.slot.is_none() && self.object.origin.fresh_unaliased
            && self.object.origin.fresh_except_escaped_to.is_none() && self.object.binding.is_none()
            && reg.is_some_and(|r| self.registers.get(r) == Some(&Value::Pointer(0)))
    }

    fn value(&self, arg: &Operand) -> Option<Value> {
        match arg { Operand::Value(id) => self.values.get(id).copied(), Operand::Imm(_) => None }
    }

    fn access(&self, offset: i64, size: u16) -> Option<Interval> {
        let origin = &self.object.origin;
        let region = Interval::new(offset, size, Width::new(origin.bits)?)?;
        (self.success && offset >= 0 && region.end() as u64 <= origin.min_bytes).then_some(region)
    }

    fn store(&mut self, owner: Address, block: &Block, at: At, offset: i64, access: Access) -> Option<()> {
        let width = self.object.origin.bits;
        let write = self.access(offset, access.width.bits().div_ceil(8))?;
        // A partial or second write kills that word, not its siblings.
        let prior = self.object.stamps.len();
        self.object.stamps.retain(|(s, _)| s.offset >= write.end() || s.offset + i64::from(width / 8) <= write.start());
        if prior != self.object.stamps.len() {
            if self.object.stamps.is_empty() { return None; }
            if let Some(e) = &mut self.object.origin.fresh_except_escaped_to {
                e.slots_preserved.retain(|off| self.object.stamps.iter().any(|(s, _)| s.offset == *off));
            }
            return Some(());
        }
        if access.width.bits() != width || access.endian != Endian::Little || !self.object.origin.contains_slot(offset)
            || self.object.binding.is_some() || self.object.origin.fresh_except_escaped_to.is_some() { return Some(()); }
        let store = &block.stores[block.stores.binary_search_by_key(&at.index, |s| s.index).ok()?];
        let Some(value) = store.value else { return Some(()) };
        let Base::Static(table) = value.base else { return Some(()) };
        if table == 0 || !table.is_multiple_of(u64::from(width / 8)) || value.index.stride != 0
            || value.conditions.open_call_preservation { return Some(()); }
        if self.object.stamps.len() == 16 { return None; }
        let stamp = Stamp { returned: true, register: self.object.origin.register, offset,
            table, writer: owner.into(), store: store.source?.into(), stack_frame: false,
            open_call_preservation: false };
        let i = self.object.stamps.partition_point(|(s, _)| s.offset < offset);
        self.object.stamps.insert(i, (stamp, Some(at)));
        self.object.include(value.conditions);
        Some(())
    }
}

fn test(op: &Op, args: &[Operand], state: &State) -> Option<Value> {
    match (op, args) {
        (Op::Unary(ir_core::ast::Unary::Not), [arg]) => {
            if let Some(Value::ZeroTest(eq)) = state.value(arg) { return Some(Value::ZeroTest(!eq)); }
        }
        (Op::Extract { lo: 0, width } | Op::Trunc(width), [arg]) => {
            if let Some(Value::Status(bits)) = state.value(arg) && width.bits() >= bits { return Some(Value::Status(bits)); }
        }
        (Op::Binary(Binary::And | Binary::Or), [a, b]) if a == b => return state.value(a),
        _ => {}
    }
    let Op::Binary(Binary::Eq | Binary::Ne) = op else { return None };
    let (arg, bits) = match args {
        [a, Operand::Imm(k)] | [Operand::Imm(k), a] if k.width().bits() <= 64 && k.low_u64() == 0 => (a, k.width().bits()),
        _ => return None,
    };
    let eq = matches!(op, Op::Binary(Binary::Eq));
    match state.value(arg)? {
        Value::Pointer(0) if state.slot.is_none() => Some(Value::ZeroTest(!eq)),
        Value::Status(significant) if bits == significant && state.slot.is_some() => Some(Value::ZeroTest(eq)),
        Value::Pointer(_) | Value::Derived | Value::Status(_) | Value::ZeroTest(_) => None,
    }
}

struct Walk<'a, 'e> {
    owner: Address,
    env: &'a Environment<'e>,
    trace: Local<'a>,
    body: &'a Body,
    stack: Option<Stack>,
    frame: FrameContract,
    /// An ancestor has a live private spill. Any access that might reach
    /// it, including a stack argument read, must stop the proof.
    hidden: bool,
    work: usize,
    rejection: &'a std::cell::Cell<Option<Rejection>>,
    point: At,
}

impl Walk<'_, '_> {
    fn reject<T>(&self, reason: &'static str, callee: Option<Address>) -> Option<T> {
        if self.rejection.get().is_none() {
            self.rejection.set(Some(Rejection { owner: self.owner, at: self.point, reason, callee }));
        }
        None
    }

    fn recover_stack(&mut self) -> Option<&Stack> {
        if self.frame != FrameContract::AbiPrivateLocals { return None; }
        if self.stack.is_none() {
            let order: Vec<_> = (0..self.body.blocks.len()).map(|i| BlockId(i as u32)).collect();
            self.trace.pred = self.body.blocks.iter().map(|b| b.predecessors.clone()).collect();
            match Stack::recover(&self.trace, &order, &|_, _| None) {
                Ok(stack) => self.stack = Some(stack),
                Err(reason) => return self.reject(reason, None),
            }
        }
        self.stack.as_ref()
    }

    fn private_cell(&self, at: At, cell: Interval) -> Option<()> {
        if let Some((_, reason)) = self.stack.as_ref()?.private_failure(self.trace.abi, at, cell) {
            return self.reject(reason, None);
        }
        Some(())
    }

    fn cell(&self, address: &Operand, width: Width) -> Option<Interval> {
        self.stack.as_ref()?.interval(&self.trace, address, width)
    }

    fn disjoint(&self, address: &Operand, width: Width, state: &State) -> Option<()> {
        if !self.hidden && state.spill.is_none() { return Some(()); }
        let region = self.cell(address, width)?;
        if self.hidden && region.end() > i64::from(self.trace.abi.call_return_stack_adjust) { return self.reject("hidden_home", None); }
        if state.spill.is_some_and(|(slot, _)| slot.overlaps(region)) { return self.reject("spill_overlap", None); }
        Some(())
    }

    fn publish(&self, state: &mut State, at: At) -> Option<()> {
        let bytes = u64::from(state.object.origin.bits / 8);
        let stores = &self.body.blocks[at.block.0 as usize].stores;
        let store = &stores[stores.binary_search_by_key(&at.index, |s| s.index).ok()?];
        let address = store.address?;
        let width = self.trace.abi.pointer_width;
        if address.index.stride != 0 || address.conditions.open_call_preservation
            || store.access.width != width || store.access.endian != Endian::Little
            || !state.object.origin.fresh_unaliased || state.object.binding.is_some()
            || !state.success || state.object.stamps.is_empty() { return None; }
        let (cell, buffer_offset) = match address.base {
            Base::Static(cell) if address.offset == 0 => (cell, None),
            Base::Load(capture) => {
                let &(cursor, access) = self.body.reads.get(&capture)?;
                let Base::Static(cell) = cursor.base else { return None };
                let offset = u16::try_from(address.offset).ok()?;
                if cursor.offset != 0 || cursor.index.stride != 0 || cursor.conditions.open_call_preservation
                    || !u64::from(offset).is_multiple_of(bytes) || access.width != width
                    || access.endian != Endian::Little || state.object.origin.fresh_except_escaped_to.is_some() { return None; }
                state.object.include(cursor.conditions);
                (cell, Some(offset))
            }
            Base::Entry(_) | Base::Result(..) | Base::Static(_) => return None,
        };
        let region = GlobalRegion::containing(self.env.regions, cell)?;
        if cell == 0 || !cell.is_multiple_of(bytes) || cell.checked_add(bytes)? > region.end { return None; }
        let publication = Publication { cell, buffer_offset, writer: self.owner.into(), block: at.block.0,
            instruction: at.index, bits: store.access.width.bits(), store: store.source?.into() };
        if buffer_offset.is_some() && !(self.env.buffer)(&publication) { return None; }
        state.object.include(address.conditions);
        let e = state.object.origin.fresh_except_escaped_to.get_or_insert_with(|| Box::new(ConfinedEscape {
            // This strengthens, rather than follows from, exclusive birth.
            // Every consumer must carry this conditional premise to the load.
            derived_access_only_through_load: true, publications: Vec::new(), calls: Vec::new(),
            slots_preserved: state.object.stamps.iter().map(|(s, _)| s.offset).collect(),
        }));
        if e.publications.len() == ConfinedEscape::MAX_REGIONS
            || e.publications.iter().any(|p| p.cell == cell || p.buffer_offset.is_some()) { return None; }
        e.publications.push(publication);
        Some(())
    }

    /// After publication even a load through an unknown address could be
    /// another alias. Only exact, intact reads of a publication reconstitute it.
    fn external(&mut self, state: &mut State, at: At, addr: &Operand, access: Access, read: bool) -> Option<Option<Value>> {
        let Some(e) = &state.object.origin.fresh_except_escaped_to else { return Some(None) };
        if !e.derived_access_only_through_load { return None; }
        let Operand::Imm(k) = addr else {
            self.recover_stack()?;
            let cell = self.cell(addr, access.width)?;
            if cell.end() > i64::from(self.trace.abi.call_return_stack_adjust) { return None; }
            if e.publications.iter().any(|p| p.buffer_offset.is_some()) && cell.start() < 0 {
                self.private_cell(at, cell)?;
            }
            state.object.include(Conditions { stack_frame: true, ..Default::default() });
            return Some(None);
        };
        let start = k.low_u64();
        let end = start.checked_add(u64::from(access.width.bits().div_ceil(8)))?;
        if state.object.origin.bits == 32 && end > 1 << 32 { return None; }
        for p in &e.publications {
            // The cursor can advance. No static word, including the cursor
            // itself, identifies the published element on a later reload.
            if p.buffer_offset.is_some() { return (!read).then_some(None); }
            if p.cell < end && start < p.cell.checked_add(u64::from(state.object.origin.bits / 8))? {
                // A failed nullable birth can leave the preceding generation
                // in the cell. Its non-nullness cannot establish this birth.
                if !state.success || !read || start != p.cell || access.width != self.trace.abi.pointer_width
                    || access.endian != Endian::Little { return None; }
                return Some(Some(Value::Pointer(0)));
            }
        }
        Some(None)
    }

    fn start(&mut self, id: BlockId, callee: Address, source: Source) -> Option<State> {
        let width = self.trace.abi.pointer_width;
        let block = &self.body.blocks[id.0 as usize];
        let mut registers = BTreeMap::new();
        let mut slot = None;
        // The size is a proof of an extent, not just a candidate address.
        // A conditional ABI copy cannot establish that bound.
        let mut conditions = Conditions::default();
        let mut size = |reg| {
            let arg = block.argument(reg)?;
            let Base::Static(n) = arg.base else { return None };
            if arg.index.stride != 0 || arg.offset != 0 || arg.conditions.open_call_preservation { return None; }
            conditions.include(arg.conditions);
            Some(n)
        };
        let mut object = match source {
            Source::Forwarded(summary) => {
                let min_bytes = size(summary.size)?;
                conditions.include(summary.conditions);
                let origin = Freshness { allocator: summary.allocator.into(), fresh_unaliased: true, fresh_except_escaped_to: None, bits: width.bits(),
                    min_bytes, register: summary.result.0, nullable: summary.nullable, depth: summary.depth, aliases: 0 };
                ObjectState { origin, conditions, stamps: Vec::new(), binding: None }
            }
            Source::Factory(object) => {
                for bit in 0..64 {
                    if object.origin.aliases & (1u64 << bit) != 0 { registers.insert(RegId(bit), Value::Derived); }
                }
                object
            }
            Source::Declared(op) => {
                if !op.exclusive() { return None; }
                let (register, nullable) = match op {
                    Allocation::Allocate { result, nullable, .. } => (result, nullable),
                    Allocation::AlignedOut { slot: port, status, status_bits, .. } => {
                        if !(1..=width.bits()).contains(&status_bits) { return None; }
                        let insts = &self.trace.f.blocks[id.0 as usize].insts;
                        let (i, write) = insts.iter().enumerate().rev().find(|(_, inst)| matches!(inst.op, Op::WriteReg(r, _) if r.0 == port))?;
                        if !matches!(write.op, Op::WriteReg(_, w) if w == width) { return None; }
                        let stack = self.stack.as_ref()?;
                        let cell = stack.interval(&self.trace, &write.args[0], width)?;
                        let Term::Call { continuation, .. } = &self.trace.f.blocks[id.0 as usize].term else { return None };
                        let next = continuation.block.0 as usize;
                        let Sp::Exact(sp, false) = stack.entry[next] else { return None };
                        if cell.end() > 0 || cell.start() < sp || stack.outgoing[next].intersects(cell)
                            || stack.exposed[id.0 as usize] != i
                            || !block.call_setup(&self.trace, id, i + 1, stack, sp) { return None; }
                        slot = Some(cell);
                        registers.insert(RegId(status), Value::Status(status_bits));
                        (self.trace.abi.results.first()?.0, false)
                    }
                    Allocation::Release { .. } | Allocation::Resize { .. } => return None,
                };
                let min_bytes = op.requested_extent(width, |r| size(RegId(r)))?;
                conditions.stack_frame |= slot.is_some();
                let origin = Freshness { allocator: callee.into(), fresh_unaliased: true, fresh_except_escaped_to: None, bits: width.bits(),
                    min_bytes, register, nullable, aliases: 0, depth: 0 };
                ObjectState { origin, conditions, stamps: Vec::new(), binding: None }
            }
        };
        if !object.origin.valid_for(self.trace.abi) { return None; }
        object.include(self.body.frame_conditions);
        if slot.is_none() { registers.insert(RegId(object.origin.register), Value::Pointer(0)); }
        let success = !object.origin.nullable && slot.is_none();
        Some(State { object, method: None, registers, values: BTreeMap::new(), slot, spill: None, success })
    }

    fn block(&mut self, id: BlockId, state: &mut State, mut out: Option<&mut Certificates>) -> Option<()> {
        let width = self.trace.abi.pointer_width;
        let b = &self.trace.f.blocks[id.0 as usize];
        state.method = None;
        self.work = self.work.checked_sub(1 + b.insts.len()).or_else(|| self.reject("walk_work", None))?;
        for (index, inst) in b.insts.iter().enumerate() {
            let at = At { block: id, index };
            self.point = at;
            if let Some((cell, _)) = state.spill {
                self.private_cell(at, cell)?;
            }
            let arg = |i| inst.args.get(i).and_then(|a| state.value(a));
            let derived = || inst.args.iter().any(|a| state.value(a).is_some_and(Value::alias));
            let result = match inst.op {
                Op::ReadReg(r, w) => match state.registers.get(&r).copied() {
                    Some(value) if w != width && value.alias() => Some(Value::Derived),
                    Some(Value::Status(bits)) if w.bits() < bits => None,
                    value => value,
                },
                Op::WriteReg(r, w) => {
                    let value = arg(0);
                    if value.is_some_and(Value::alias) && (r == self.trace.abi.stack_pointer || Some(r) == self.trace.abi.program_counter) { return None; }
                    if w != width && (value.is_some_and(Value::alias) || state.registers.get(&r).is_some_and(|v| v.alias())) {
                        state.registers.insert(r, Value::Derived);
                    } else if let Some(value) = value { state.registers.insert(r, value); }
                    else { state.registers.remove(&r); }
                    None
                }
                Op::WriteMem(access) => {
                    if let Some(alias) = arg(1).filter(|v| v.alias()) {
                        if arg(0).is_some() || state.slot.is_some() || access.width != width || access.endian != Endian::Little { return None; }
                        let cell = if matches!(inst.args[0], Operand::Imm(_)) { None } else {
                            self.recover_stack();
                            self.cell(&inst.args[0], width)
                        };
                        let Some(cell) = cell else {
                            if alias != Value::Pointer(0) || self.hidden || state.spill.is_some() { return self.reject("escape", None); }
                            self.publish(state, at).or_else(|| self.reject("escape", None))?;
                            continue;
                        };
                        self.private_cell(at, cell)?;
                        if cell.end() > 0 { return self.reject("positive_home_spill", None); }
                        if state.spill.is_some_and(|(prev, _)| prev != cell) { return self.reject("multiple_spills", None); }
                        state.object.include(Conditions { stack_frame: true, ..Default::default() });
                        state.spill = Some((cell, alias));
                    } else if let Some(slot) = state.slot {
                        let region = self.stack.as_ref()?.interval(&self.trace, &inst.args[0], access.width)?;
                        if slot != region || !state.success || access.width != width { return None; }
                        state.slot = None;
                    } else if let Some(value) = arg(0) {
                        let Value::Pointer(offset) = value else { return None };
                        state.store(self.owner, &self.body.blocks[id.0 as usize], at, offset, access)?;
                    } else if access.width == width && state.spill.is_some_and(|(c, _)| self.cell(&inst.args[0], width) == Some(c)) {
                        state.spill = None;
                    } else {
                        self.disjoint(&inst.args[0], access.width, state)?;
                        self.external(state, at, &inst.args[0], access, false)?;
                    }
                    None
                }
                Op::ReadMem(access) => {
                    if let Some(slot) = state.slot {
                        let region = self.stack.as_ref()?.interval(&self.trace, &inst.args[0], access.width)?;
                        if slot != region || !state.success || access.width != width || access.endian != Endian::Little { return None; }
                        Some(Value::Pointer(0))
                    } else if let Some((cell, alias)) = state.spill
                        && self.cell(&inst.args[0], access.width) == Some(cell) {
                        if access.width != width || access.endian != Endian::Little { return None; }
                        Some(alias)
                    } else {
                        if let Some(value) = arg(0) {
                            let Value::Pointer(offset) = value else { return None };
                            state.access(offset, access.width.bits().div_ceil(8))?;
                            if access.width == width && access.endian == Endian::Little
                                && let Some(&installed) = state.object.stamps.iter().find(|(s, _)| s.offset == offset) {
                                if let Some(out) = out.as_deref_mut() {
                                    out.reads.insert(at, ObjectState { stamps: vec![installed], origin: state.object.origin.clone(),
                                        binding: state.object.binding, conditions: state.object.conditions });
                                }
                                if let Some(read) = self.body.dispatches.get(&id)
                                    && read.table == at && read.access.width == width && read.access.endian == Endian::Little
                                    && !read.conditions.open_call_preservation && state.object.binding.is_none() {
                                    state.method = (self.env.method)(installed.0.table, read.offset)
                                        .filter(|&target| read.accepts(installed.0.table, target, width));
                                    state.object.include(read.conditions);
                                }
                            }
                            None
                        } else {
                            self.disjoint(&inst.args[0], access.width, state)?;
                            self.external(state, at, &inst.args[0], access, true)?
                        }
                    }
                }
                // Under normal memory, input and unconstrained values have
                // no register or RAM effects (including on private cells).
                Op::ReadInput(..) | Op::Havoc(_) if inst.args.is_empty() => None,
                _ if inst.op.is_total_pure() => {
                    if let Some(value) = test(&inst.op, &inst.args, state) { Some(value) }
                    else if !derived() { None }
                    else if matches!(inst.op, Op::Binary(Binary::And | Binary::Or))
                        && arg(0) == arg(1) && matches!(arg(0), Some(Value::Pointer(_))) { arg(0) }
                    else if let (Op::Binary(Binary::Add | Binary::Sub), [base, Operand::Imm(k)]) = (&inst.op, inst.args.as_slice())
                        && k.width() == width && let Some(Value::Pointer(offset)) = state.value(base) {
                        let shift = 64 - width.bits();
                        let delta = ((k.low_u64() << shift) as i64) >> shift;
                        Some(Value::Pointer(if matches!(inst.op, Op::Binary(Binary::Sub)) { offset.checked_sub(delta)? } else { offset.checked_add(delta)? }))
                    } else if matches!(inst.op, Op::Select) { return None; }
                    else { Some(Value::Derived) }
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
                | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_)
                | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => return None,
            };
            if let Some(value) = result {
                for result in &inst.results { state.values.insert(result.id, value); }
            }
        }
        if let Some((cell, _)) = state.spill {
            self.point = At::end(id);
            self.private_cell(At { block: id, index: b.insts.len() }, cell)?;
        }
        Some(())
    }
}

/// Every successful exit must return the same unescaped generation. A
/// separate, explicit null return does not certify any storage.
#[allow(clippy::too_many_arguments)]
pub fn analyze<'a>(owner: Address, f: &Function, body: &Body, abi: &Abi<'_>, frame: FrameContract,
    env: &Environment<'_>, source: impl Fn(Address) -> Option<Source>, preserves: impl Fn(Address, RegId) -> bool,
    mut load: impl FnMut(Address) -> Result<(&'a Body, Function), &'static str>) -> Certificates {
    let mut out = Certificates::default();
    if f.blocks.len() != body.blocks.len() || f.blocks.len() > 512 { return out; }
    let trace = Local { f, abi, defs: definitions(f), pred: Vec::new(), params: OnceCell::new() };
    let rejection = std::cell::Cell::new(None);
    let mut walk = Walk { owner, env, trace, body, stack: None, frame, hidden: false, work: 32768,
        rejection: &rejection, point: At::end(BlockId(0)) };
    let mut seed = None;
    let mut forwarded_birth = None;
    let mut exits = BTreeMap::new();
    let null_exit = |exit: BlockId, register: u16| {
        f.blocks[exit.0 as usize].insts.iter().rev().find(|inst|
            matches!(inst.op, Op::WriteReg(r, _) if r.0 == register)
                || MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber)
            .is_some_and(|inst| matches!(inst.op, Op::WriteReg(_, w) if w == abi.pointer_width)
                && matches!(&inst.args[0], Operand::Imm(k) if k.low_u64() == 0))
    };
    let edges: Vec<Vec<_>> = body.blocks.iter().map(|b| b.predecessors.iter().map(|p| p.0 as usize).collect()).collect();
    let repeated: BTreeSet<_> = crate::module::components::callee_first(&edges).into_iter()
        .filter(|scc| scc.len() > 1 || edges[scc[0]].contains(&scc[0])).flatten().collect();
    for (n, block) in body.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        let Term::Call { continuation, .. } = &f.blocks[n].term else { continue };
        let Some(callee) = block.callee else { continue };
        let Some(birth) = source(callee) else { continue };
        walk.point = At::end(id);
        if let Some((previous, _)) = seed.replace((id, callee)) && let Some(failure) = rejection.take() {
            out.rejected_births.push((previous, failure));
        }
        if body.frame_conditions.open_call_preservation {
            walk.reject::<()>("conditional_frame", Some(callee));
            continue;
        }
        if !matches!(birth, Source::Factory(_)) && let Some(mut summary) = forward::prove(&walk.trace, body, id, callee, birth.clone(), &preserves) {
            // A normal-return restore may depend on the callee's private frame.
            summary.conditions.stack_frame |= summary.conditions.open_call_preservation && frame == FrameContract::AbiPrivateLocals;
            out.forwarded = Some(summary);
            forwarded_birth = Some(id);
        }
        if repeated.contains(&n) { walk.reject::<()>("repeated_birth", Some(callee)); continue; }
        if matches!(birth, Source::Declared(Allocation::AlignedOut { .. })) && walk.recover_stack().is_none() {
            walk.reject::<()>("no_sp_base", Some(callee));
            continue;
        }
        let Some(state) = walk.start(id, callee, birth) else { walk.reject::<()>("forward_failed", Some(callee)); continue };
        if state.exclusive(abi.results.first()) {
            out.exclusive_results.push((id,state.object.conditions));
        }
        let birth_id = id;
        let mut paths = vec![(id, continuation, state)];
        while let Some((prev, edge, mut state)) = paths.pop() {
            let id = edge.block;
            let b = &f.blocks[id.0 as usize];
            walk.point = At::end(id);
            if repeated.contains(&(id.0 as usize)) { walk.reject::<()>("loop_carried", None); continue; }
            let Some(join) = join::enter(f, body, abi, prev, edge, &mut state) else { walk.reject::<()>("join_failed", None); continue };
            if !matches!(join, join::Join::Continue) { state.success = false; }
            if walk.block(id, &mut state, Some(&mut out)).is_none() { walk.reject::<()>("unsupported_use", None); continue; }
            walk.point = At::end(id);
            if let join::Join::NonNull(next) = join {
                state.success = true;
                paths.push((id, next, state));
                continue;
            }
            if body.exits.contains(&id) {
                let Some(&reg) = abi.results.first() else { continue };
                if state.slot.is_some() || state.spill.is_some() || state.registers.get(&reg) != Some(&Value::Pointer(0)) {
                    if !null_exit(id, reg.0) { walk.reject::<()>("return_alias", None); }
                    continue;
                }
                let mut object = state.object;
                let Some(aliases) = state.registers.iter().filter(|(r, v)| **r != reg && v.alias())
                    .try_fold(0u64, |mask, (r, _)| Some(mask | 1u64.checked_shl(r.0.into())?)) else { continue };
                object.origin.aliases = aliases;
                object.origin.register = reg.0;
                object.origin.depth += 1;
                for (stamp, _) in &mut object.stamps { stamp.register = reg.0; }
                exits.insert(id, (birth_id, object));
                continue;
            }
            match &b.term {
                Term::Call { continuation, .. } => {
                    // A callee may publish or otherwise consume the object.
                    // Capture its entry premise before walking those effects.
                    if state.exclusive(abi.args.first()) {
                        out.exclusive_receivers.push((id,state.object.conditions));
                    }
                    if walk.call(id, &mut state, 0, &mut load).is_some() { paths.push((id, continuation, state)); }
                    else { walk.reject::<()>("call_unverified", body.blocks[id.0 as usize].callee); }
                }
                Term::Jump(edge) => paths.push((id, edge, state)),
                Term::BranchIf { cond, yes, no } if yes.block != no.block => {
                    let guard = state.value(cond);
                    if taken(&b.term, yes) {
                        let mut next = state.clone();
                        next.success |= guard == Some(Value::ZeroTest(true));
                        paths.push((id, yes, next));
                    }
                    if taken(&b.term, no) {
                        state.success |= guard == Some(Value::ZeroTest(false));
                        paths.push((id, no, state));
                    }
                }
                Term::BranchIf { .. } | Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => {}
            }
        }
    }
    if let Some((last, _)) = seed && let Some(failure) = rejection.take() {
        out.rejected_births.push((last, failure));
    }
    // A symbolic extent or retry loop can preclude the concrete walk even
    // though this exact call already supplied a valid forwarding certificate.
    if let Some(birth) = forwarded_birth {
        out.rejected_births.retain(|&(id, _)| id != birth);
    }
    out.rejection = out.rejected_births.first().map(|&(_, failure)| failure).or_else(|| {
        if forwarded_birth.is_some() { return None; }
        let (block, callee, reason) = match seed {
            Some((b, c)) => (b, Some(c), "forward_failed"),
            None => (BlockId(0), None, "no_seed"),
        };
        Some(Rejection { owner, at: At::end(block), reason, callee })
    });
    let Some((_, object)) = exits.values().next() else { return out };
    if !object.origin.valid_for(abi) || exits.values().any(|(_, value)| value != object)
        || body.blocks.iter().enumerate().any(|(i, b)| b.unresolved_tail
            || matches!(f.blocks[i].term, Term::IndirectJump { .. }) && !body.exits.contains(&BlockId(i as u32))) { return out; }
    let mut nullable = object.origin.nullable;
    for &exit in &body.exits {
        if exits.contains_key(&exit) { continue; }
        if !null_exit(exit, object.origin.register) { return out; }
        nullable = true;
    }
    out.returned_births.extend(exits.values().map(|(birth, _)| *birth));
    out.returned_births.sort_unstable();
    out.returned_births.dedup();
    let (_, mut object) = exits.into_values().next().expect("non-null exit");
    object.origin.nullable = nullable;
    out.rejection = None;
    out.returned = Some(object);
    out
}
