//! A release is not a harmless helper by default. Only prune its zero arm
//! after composing the *same* receiver-relative word back to a constructor
//! constant, through all visible intervening updates and all normal paths.
use super::*;
use ir_analysis::codeptr::flow::Counter;
use crate::ownership::{CounterStore, CounterValue};

#[derive(Clone, Copy)]
pub(super) struct Frame<'a> {
    pub owner: Address,
    pub body: &'a Body,
    pub id: BlockId,
    pub receiver: Path,
    pub table: Option<Table>,
}

#[derive(Clone, Copy, PartialEq)]
enum Effect {
    Add(i64),
    Set(u64),
}

impl Effect {
    fn before(self, delta: i64) -> Self {
        match self {
            Self::Set(v) => Self::Set(v.wrapping_add_signed(delta)),
            Self::Add(d) => Self::Add(d + delta),
        }
    }
}

#[derive(Clone, Copy)]
struct Field {
    path: Path,
    bits: u16,
    table: Option<Table>,
    initializing: bool,
    /// Offset from the protected vptr to this counter, invariant under rebasing.
    relative: i64,
}

fn agree(out: &mut Option<Effect>, effect: Effect) -> Option<()> {
    if out.is_some_and(|old| old != effect) { return None; }
    *out = Some(effect);
    Some(())
}

impl<'a> Check<'a> {
    pub(super) fn survives(&mut self, owner: Address, body: &'a Body, id: BlockId, receiver: Path) -> Option<()> {
        let &[guard] = body.blocks[id.0 as usize].predecessors.as_slice() else { return None };
        let block = &body.blocks[guard.0 as usize];
        let update = block.stores.iter().rev().find(|s| matches!(body.counters.get(&At { block: guard, index: s.index }),
            Some(Counter::Adjust { delta: -1, zero: Some(z) }) if *z == id))?;
        let address = update.address?;
        if address.index.stride != 0 { return None; }
        let Aliasing::Relative(relative) = self.relative(body, address, receiver) else { return None };
        let bits = update.access.width.bits();
        if Span::scalar(relative, bits).overlaps(Span::scalar(0, self.width.bits()), self.width) { return None; }
        let mut field = Field { path: receiver.shift(relative, self.width)?, bits,
            table: self.frames.last()?.table.map(Table::on_entry), initializing: false, relative };
        self.trace.push(VptrCall::Guard { owner: owner.into(), block: guard.0, instruction: update.index,
            source: update.source?.into(), retire: id.0, relative, bits })?;
        // The branch tests the decrement's SSA result, not a later reload.
        let tested = At { block: guard, index: update.index + 1 };
        let Effect::Add(mut delta) = self.before(owner, body, tested, field, 0)? else { return None };
        for i in (0..self.frames.len()).rev() {
            let Frame { owner, body, id, receiver, table } = self.frames[i];
            field.path = receiver.shift(relative, self.width)?;
            field.table = table;
            let point = At { block: id, index: body.blocks[id.0 as usize].stores.last().map_or(0, |s| s.index + 1) };
            match self.before(owner, body, point, field, 0)?.before(delta) {
                Effect::Add(d) => delta = d,
                Effect::Set(value) => return (value & (u64::MAX >> (64 - bits)) != 0).then_some(()),
            }
        }
        None
    }

    fn summary(&mut self, callee: Address, field: Field, depth: usize) -> Option<Effect> {
        if depth >= MAX_CALLS + 2 { return None; }
        let body = self.item(callee)?.flow.as_ref()?;
        let mut out = None;
        for exit in body.returning_paths()? {
            agree(&mut out, self.before(callee, body, At::end(exit), field, depth + 1)?)?;
        }
        out
    }

    fn call_effect(&mut self, owner: Address, body: &'a Body, id: BlockId, field: Field, depth: usize) -> Option<Effect> {
        let b = &body.blocks[id.0 as usize];
        let receiver = field.path.shift(field.relative.checked_neg()?, self.width)?;
        match self.targets(owner, body, id, receiver, field.table, field.initializing)? {
            Targets::Method(target) => self.arguments_effect(body,b,target,field,depth),
            Targets::Initialize(target) => {
                let path = Path::new(Base::Entry(self.this)).shift(field.relative,self.width)?;
                self.in_constructor(target,body,b,|check| check.summary(target, Field { path, ..field },depth))
            }
            Targets::Alternatives(methods) => {
                for method in methods {
                    if self.arguments_effect(body,b,method.target.into(),field,depth)? != Effect::Add(0) { return None; }
                }
                Some(Effect::Add(0))
            }
            Targets::Retire => None,
            Targets::Unrelated => Some(Effect::Add(0)),
        }
    }

    fn arguments_effect(&mut self, body: &Body, b: &Block, target: Address, field: Field, depth: usize) -> Option<Effect> {
        let mut out = None;
        for (reg, arg, exact) in b.actuals() {
            let delta = match self.projected(body, arg, exact, field.path) {
                Aliasing::ProvenDisjoint => continue,
                Aliasing::MayAlias if self.ignores(target,reg) => continue,
                Aliasing::MayAlias => return None,
                Aliasing::Relative(d) => d,
            };
            if arg.index.stride != 0 { return None; }
            let mut path = Path::new(Base::Entry(reg));
            path.offset = delta.checked_neg()?;
            let effect = self.summary(target, Field { path, table: field.table.map(Table::on_entry), ..field }, depth)?;
            if effect != Effect::Add(0) && (!exact || out.replace(effect).is_some()) { return None; }
        }
        Some(out.unwrap_or(Effect::Add(0)))
    }

    fn before(&mut self, owner: Address, body: &'a Body, start: At, field: Field, depth: usize) -> Option<Effect> {
        join_conditions(&mut self.conditions, body.frame_conditions.into());
        let live = if let Base::Result(def,_) = field.path.base { Some(self.live_blocks(body,def)?) } else { None };
        let mut pending = vec![(start, 0i64)];
        let mut seen = BTreeMap::new();
        let mut out = None;
        'path: while let Some((at, mut delta)) = pending.pop() {
            if live.as_ref().is_some_and(|blocks| !blocks[at.block.0 as usize]) { continue; }
            if let Some(prior) = seen.insert(at, delta) {
                if prior != delta { return None; }
                continue;
            }
            let b = &body.blocks[at.block.0 as usize];
            self.charge(b)?;
            if at.index == usize::MAX {
                let effect = if field.path.base == Base::Result(at.block, self.result) {
                    let ctor = b.callee?;
                    if !self.item(ctor)?.wire.immutable_constructor() { return None; }
                    let path = Path { base: Base::Entry(self.this), ..field.path };
                    let effect = self.in_constructor(ctor,body,b,|check|
                        check.summary(ctor, Field { path, table: None, initializing: true, ..field }, depth))?;
                    if !matches!(effect, Effect::Set(_)) { return None; }
                    effect
                } else { self.call_effect(owner, body, at.block, field, depth)? };
                match effect.before(delta) {
                    Effect::Add(d) => delta = d,
                    value => { agree(&mut out, value)?; continue; }
                }
            }
            for s in b.stores.iter().rev().filter(|s| s.index < at.index) {
                let pos = At { block: at.block, index: s.index };
                let offset = match self.store_alias(body, at.block, s, field.path) {
                    Aliasing::ProvenDisjoint => continue, Aliasing::MayAlias => return None, Aliasing::Relative(d) => d,
                };
                let addr = s.address.or_else(|| body.conditional.get(&pos).copied())?;
                let mut written = Span::scalar(offset, s.access.width.bits());
                written.bytes += u64::from(addr.index.stride) * u64::from(addr.index.last);
                if !written.overlaps(Span::scalar(0, field.bits), self.width) { continue; }
                if addr.index.stride != 0 { return None; }
                let counter = *body.counters.get(&pos)?;
                let value = match counter {
                    Counter::Constant(v) => CounterValue::Constant(v),
                    Counter::Adjust { delta, zero } => CounterValue::Adjust(delta, zero.map(|b| b.0)),
                };
                let store = CounterStore { block: at.block.0, instruction: s.index, source: s.source?.into(),
                    bits: s.access.width.bits(), value };
                self.trace.push(VptrCall::Counter { owner: owner.into(), store, offset, relative: field.relative, bits: field.bits })?;
                match counter {
                    Counter::Constant(v) if field.initializing => {
                        let shift = u32::try_from(offset.checked_neg()?).ok()?.checked_mul(8)?;
                        if shift.checked_add(u32::from(field.bits))? > u32::from(s.access.width.bits()) { return None; }
                        agree(&mut out, Effect::Set(v >> shift).before(delta))?;
                        continue 'path;
                    }
                    Counter::Adjust { delta: d, .. } if offset == 0 && field.bits == s.access.width.bits() => {
                        delta += i64::from(d);
                    }
                    Counter::Constant(_) | Counter::Adjust { .. } => return None,
                }
            }
            if at.block == BlockId(0) {
                // A zero projection bypassing the defining call cannot be
                // the non-null object whose guard we are checking.
                if !matches!(field.path.base, Base::Result(..)) { agree(&mut out, Effect::Add(delta))?; }
            } else {
                pending.extend(b.predecessors.iter().map(|&id| (At::end(id), delta)));
            }
        }
        out
    }
}
