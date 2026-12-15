//! Unlike the closed registry analysis these are positive observations only.
//! Keep the exact cell (or installed class) and every contributing instruction.
use super::*;
use crate::{FieldBase, FieldKey, WriterAccounting, WriterCoverage};
use crate::ownership::{Actual, Binding, CallbackBasis, Grounding, Layout, Payload, Supply};
use ir_analysis::codeptr::flow::{Alternatives, CopySource};

/// Never key an object by displacement alone. A formal is local to one
/// function and an allocation/result to one call. Two siblings can meet at
/// the actual passed by their caller, not by sharing an arbitrary callee.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Coordinate {
    Known(FieldKey),
    Local(Address, Base, i64),
    Indirect(Address, Base, i64, i64),
    ThroughGlobal(u64, i64),
    StackArgument(Address, i64),
    Shape(Layout, i64),
}

#[derive(Default)]
pub(super) struct Observed(BTreeMap<Coordinate, Option<registry::Cell>>);

impl Coordinate {
    fn lane(self, delta: u64) -> Option<(Self, u64)> {
        let shift = |off: i64| off.checked_add(i64::try_from(delta).ok()?);
        Some(match self {
            Self::Known(key) => {
                let key = key.lane(delta)?;
                (Self::Known(key), match key.base {
                    FieldBase::GlobalBase(cell) => cell,
                    FieldBase::Object(_) | FieldBase::Vtable(_) => key.byte_offset as u64,
                })
            }
            Self::Local(owner, base, off) => (Self::Local(owner, base, shift(off)?), shift(off)? as u64),
            Self::Indirect(owner, base, field, off) => (Self::Indirect(owner, base, field, shift(off)?), shift(off)? as u64),
            Self::ThroughGlobal(cell, off) => (Self::ThroughGlobal(cell, shift(off)?), shift(off)? as u64),
            Self::StackArgument(..) => return None,
            Self::Shape(shape, off) => (Self::Shape(shape, shift(off)?), shift(off)? as u64),
        })
    }
}

/// Independent native fields, including at least one typed lane. Match the
/// three nearest disjoint neighbours, not a local retypd type number or the
/// callback's own displacement. Do not mix known class families this way.
fn shape(row: &FunctionSummary, reg: RegId, offset: i64, width: Width) -> Option<Coordinate> {
    if row.param_fields_truncated || row.param_fields.len() > 128 { return None; }
    let mut fields = [(0i64, 0u16, None); 3];
    let mut used = 0;
    for p in &row.param_fields {
        if p.register != reg.0 || p.guarded || p.arithmetic != crate::AddressArithmetic::Native
            || Span::scalar(p.offset, p.width).overlaps(Span::scalar(offset, width.bits()), width) { continue; }
        let key = (p.offset, p.width, p.type_hint);
        let rank = |k: &(i64, u16, Option<crate::FieldType>)| (k.0.abs_diff(offset), *k);
        let i = fields[..used].partition_point(|other| rank(other) < rank(&key));
        if i == 3 || fields[..used].contains(&key) { continue; }
        fields.copy_within(i..2, i+1);
        fields[i] = key;
        used = (used+1).min(3);
    }
    if used < 3 || !fields.iter().any(|k| k.2.is_some()) { return None; }
    for (i, &(off, bits, _)) in fields.iter().enumerate() {
        if fields[..i].iter().any(|&(a, b, _)| Span::scalar(a,b).overlaps(Span::scalar(off,bits), width)) { return None; }
    }
    Some(Coordinate::Shape(fields, offset))
}

fn uniform_return(world: &World<'_, '_, '_>, owner: Address, reg: RegId, depth: usize, left: &mut usize,
    conditions: &mut CodePtrConditions) -> Option<Path> {
    if depth > MAX_CALLS { return None; }
    let &(body, row) = world.bodies.get(&owner)?;
    if row.returns_mode.is_some() || row.effects_mode.is_some() || row.unmodeled_here { return None; }
    join_conditions(conditions, (world.premises)(owner));
    join_conditions(conditions, body.frame_conditions.into());
    let mut out = None;
    for id in body.returning_paths()? {
        *left = left.checked_sub(1)?;
        let path = if body.direct_tails.contains(&id) {
            let b = &body.blocks[id.0 as usize];
            let p = uniform_return(world, b.callee?, reg, depth + 1, left, conditions)?;
            match p.base {
                Base::Static(_) => p,
                Base::Entry(r) => b.argument(r)?.shift(p.offset, world.width)?,
                Base::Result(..) | Base::Load(_) => return None,
            }
        } else { body.results.iter().find(|&&(exit, r, _)| exit == id && r == reg)?.2 };
        if path.index.stride != 0 || out.is_some_and(|p: Path| p.base != path.base || p.offset != path.offset) { return None; }
        join_conditions(conditions, path.conditions.into());
        out = Some(path);
    }
    out
}

/// Do not collapse two loads through a pointer field after a known rebind.
/// Keep the SSA load identity available even if the structural key is lost.
fn intact_cursor(body: &Body, at: At, cursor: Path, width: Width, left: &mut usize,
    conditions: &mut CodePtrConditions) -> Option<()> {
    let mut pending = vec![at];
    let mut seen = BTreeSet::new();
    while let Some(at) = pending.pop() {
        if !seen.insert(at) { continue; }
        let block = &body.blocks[at.block.0 as usize];
        *left = left.checked_sub(1 + block.predecessors.len() + block.stores.len())?;
        for s in block.stores.iter().take_while(|s| s.index < at.index) {
            // An unfinished address walk provides no evidence that the
            // writer missed this cursor. Do not retain its structural key.
            if matches!(s.address_loss, Some((SliceFailure::Budget(_), _))) { return None; }
            let Some(addr) = s.address else { continue };
            join_conditions(conditions, addr.conditions.into());
            let delta = match (addr.base, cursor.base) {
                (Base::Static(a), Base::Static(b)) => a.wrapping_sub(b) as i64,
                (a,b) if a == b => addr.offset.checked_sub(cursor.offset)?,
                _ => continue,
            };
            let mut range = Span::scalar(delta, s.access.width.bits());
            range.bytes += u64::from(addr.index.stride) * u64::from(addr.index.last);
            if range.overlaps(Span::scalar(0, width.bits()), width) { return None; }
        }
        pending.extend(block.predecessors.iter().copied().map(At::end));
    }
    Some(())
}

fn compatible(a: &FunctionSummary, x: RegId, b: &FunctionSummary, y: RegId, width: Width) -> bool {
    let fields = |p: &&crate::ParamField| !p.guarded && p.arithmetic == crate::AddressArithmetic::Native;
    a.param_fields.iter().filter(fields).filter(|p| p.register == x.0).all(|p|
        b.param_fields.iter().filter(fields).filter(|q| q.register == y.0).all(|q|
            !Span::scalar(p.offset, p.width).overlaps(Span::scalar(q.offset, q.width), width)
                || p.offset == q.offset && p.width == q.width && (p.type_hint.is_none() || q.type_hint.is_none() || p.type_hint == q.type_hint)))
}

impl FunctionSummary {
    pub(crate) fn layout_signature(&self, reg: u16, offset: i64, width: Width) -> Option<Layout> {
        let Coordinate::Shape(signature,_) = shape(self,RegId(reg),offset,width)? else { return None };
        Some(signature)
    }

    pub(crate) fn compatible_layout(&self, reg: u16, other: &Self, r: u16, width: Width) -> bool {
        compatible(self,RegId(reg),other,RegId(r),width)
    }
}

fn supply(owner: Address, body: &Body, id: BlockId) -> Option<Supply> {
    let b = &body.blocks[id.0 as usize];
    Some(Supply { caller:owner.into(), block:id.0, source:b.call_source?.into(), callee:b.callee?.into(),
        tail:body.direct_tails.contains(&id) })
}

/// Project the same pointer along witnessed argument bindings. Keep the
/// pointer field in a two-load coordinate distinct from its parent object.
fn coordinates(world: &World<'_, '_, '_>, owner: Address, path: Path,
    mut emit: impl FnMut(Coordinate, CodePtrConditions, &[Binding])) {
    let mut pending = Vec::new();
    let mut current = Some((owner, path, None, 0, CodePtrConditions::default(),Vec::new()));
    let mut left = 128usize;
    let mut cursor_work = 1 << 14;
    while let Some((owner, path, field, depth, mut conditions, mut steps)) = current.take().or_else(|| pending.pop()) {
        let Some((body, row)) = world.bodies.get(&owner) else { continue };
        if row.unmodeled_here || row.effects_mode.is_some() || path.index.stride != 0 { continue; }
        join_conditions(&mut conditions, (world.premises)(owner));
        join_conditions(&mut conditions, path.conditions.into());
        join_conditions(&mut conditions, body.frame_conditions.into());
        if let Some(off) = field {
            match path.base {
                Base::Static(cell) => {
                    if let Some(cell) = cell.checked_add_signed(path.offset) {
                        emit(Coordinate::ThroughGlobal(cell, off), conditions, &steps);
                    }
                }
                Base::Entry(_) | Base::Result(..) | Base::Load(_) =>
                    emit(Coordinate::Indirect(owner, path.base, path.offset, off), conditions, &steps),
            }
        } else {
            if let Some((key, anchor)) = world.field_key(owner, path) {
                let mut known = conditions;
                if let Some(anchor) = anchor {
                    join_conditions(&mut known, anchor.conditions);
                    steps.push(Binding::Class { owner:owner.into(),register:world.this.0,table:anchor.table });
                }
                emit(Coordinate::Known(key), known, &steps);
                if anchor.is_some() { steps.pop(); }
            }
            if matches!(path.base, Base::Static(_)) { continue; }
            emit(Coordinate::Local(owner, path.base, path.offset), conditions, &steps);
            if let Base::Entry(reg) = path.base && depth == 0 && !world.members.contains_key(&owner)
                && !world.rebound.contains(&owner) && let Some(key) = shape(row, reg, path.offset, world.width) {
                emit(key, conditions, &steps);
            }
            if let Base::Load(at) = path.base && let Some(&(parent, access)) = body.reads.get(&at)
                && access.width == world.width && access.endian == Endian::Little
                && intact_cursor(body, at, parent, world.width, &mut cursor_work, &mut conditions).is_some() {
                steps.push(Binding::Load { owner:owner.into(), at, parent:parent.into() });
                pending.push((owner, parent, Some(path.offset), depth, conditions, steps));
                continue;
            }
        }
        if let Base::Result(block, reg) = path.base && depth < MAX_CALLS && left > 0 {
            let call = &body.blocks[block.0 as usize];
            let Some(&(callee, summary)) = call.callee.and_then(|c| world.bodies.get(&c)) else { continue };
            let Some(returned) = uniform_return(world, summary.entry.into(), reg, depth, &mut left, &mut conditions) else { continue };
            let Some(site) = supply(owner,body,block) else { continue };
            let result = |input| Binding::Result { call:site,result:reg.0,returned:returned.into(),input };
            match returned.base {
                Base::Static(_) => {
                    if let Some(actual) = returned.shift(path.offset, world.width) {
                        steps.push(result(None));
                        pending.push((owner, actual, field, depth + 1, conditions,steps));
                    }
                }
                Base::Entry(r) => {
                    if let Some(arg) = call.argument(r) && let Some(actual) = returned.offset.checked_add(path.offset)
                        .and_then(|off| arg.shift(off, world.width)) {
                        steps.push(result(Some(arg.into())));
                        pending.push((owner, actual, field, depth + 1, conditions,steps));
                    }
                }
                Base::Load(at) if field.is_none() => {
                    if let Some(&(source, access)) = callee.reads.get(&at)
                        && access.width == world.width && access.endian == Endian::Little
                        && matches!(source.base, Base::Static(_)) && let Some(off) = returned.offset.checked_add(path.offset)
                        && intact_cursor(callee, at, source, world.width, &mut cursor_work, &mut conditions).is_some() {
                        steps.push(result(Some(source.into())));
                        pending.push((owner, source, Some(off), depth + 1, conditions,steps));
                    }
                }
                Base::Result(..) | Base::Load(_) => {}
            }
            continue;
        }
        let Base::Entry(reg) = path.base else { continue };
        let Some(callers) = world.callers.get(&owner) else { continue };
        if depth == MAX_CALLS || callers.len() > left { continue; }
        left -= callers.len();
        for &(caller, block) in callers.iter().rev() {
            let body = world.bodies[&caller].0;
            let mut conditions = conditions;
            if let Some(arg) = body.blocks[block.0 as usize].argument(reg)
                && let Some(actual) = arg.shift(path.offset, world.width) && let Some(call) = supply(caller,body,block)
                && (field.is_none() || intact_cursor(body, At::end(block), actual, world.width, &mut cursor_work, &mut conditions).is_some()) {
                let binding = Binding::Argument { call,formal:reg.0,value:arg.into() };
                let route = steps.iter().cloned().chain([binding]).collect();
                pending.push((caller, actual, field, depth + 1, conditions, route));
            }
        }
    }
}

#[cfg(test)]
pub(super) fn oracle_same_cell(world: &World<'_, '_, '_>, a: (Address, Path), b: (Address, Path)) -> bool {
    let mut keys = BTreeSet::new();
    coordinates(world, a.0, a.1, |key, _, _| { keys.insert(key); });
    let mut found = false;
    coordinates(world, b.0, b.1, |key, _, _| found |= keys.contains(&key));
    found
}

impl FieldKey {
    fn lane(self, delta: u64) -> Option<Self> {
        Some(match self.base {
            FieldBase::GlobalBase(base) => Self { base: FieldBase::GlobalBase(base.checked_add(delta)?), byte_offset: 0 },
            FieldBase::Vtable(_) | FieldBase::Object(_) => Self {
                byte_offset: self.byte_offset.checked_add(i64::try_from(delta).ok()?)?, ..self
            },
        })
    }
}

enum Destination {
    Stack(Supply),
    Field(Grounding, Option<(Address,RegId)>),
}

impl Observed {
    fn insert(&mut self, key: Coordinate, target: Address, witness: FieldWriter, actual: Option<Actual>, destination: Destination) {
        let slot = self.0.entry(key).or_insert_with(|| Some(registry::Cell::default()));
        let Some(cell) = slot else { return };
        if cell.writers.contains(&witness) { return; }
        cell.targets.insert(target, false);
        if cell.writers.len() == MAX_WRITERS_PER_SITE || cell.targets.len() > MAX_ALTERNATIVES {
            *slot = None;
            return;
        }
        if let Some(arg) = actual { cell.actuals.push(arg); }
        match destination {
            Destination::Stack(call) => cell.supplies.push(call),
            Destination::Field(p,layout) => {
                cell.destinations.push(p);
                if let Some(layout) = layout { cell.layouts.push(layout); }
            }
        }
        cell.writers.push(witness);
        join_conditions(&mut cell.conditions, witness.conditions);
    }

    pub(super) fn build(world: &World<'_, '_, '_>, abi: &Abi<'_>, known: &dyn Fn(Address) -> bool) -> Self {
        let mut out = Self::default();
        let bytes = u64::from(world.width.bits() / 8);
        let access = Access { width: world.width, endian: Endian::Little, align: 1 };
        let mut fuel = MAX_IMAGE_WORK / 4;
        for (&owner, &(body, row)) in &world.bodies {
            if row.unmodeled_here || row.effects_mode.is_some() || row.declared_here || row.proved_receipt_here { continue; }
            for put in &body.stack_writers {
                if put.target.context != owner.context || !known(put.target)
                    || !world.bodies.get(&put.callee).is_some_and(|(b, _)| b.stack_targets.values().any(|&(off, _)| off == put.offset)) {
                    continue;
                }
                let writer = Writer { owner, at: put.at, source: put.source };
                let mut proof = (world.premises)(owner);
                proof.stack_frame = true;
                let Some(call) = supply(owner,body,put.at.block) else { continue };
                out.insert(Coordinate::StackArgument(put.callee, put.offset), put.target,
                    writer.record(put.offset as u64, put.target, proof), None, Destination::Stack(call));
            }
            for (i, block) in body.blocks.iter().enumerate() {
                for store in &block.stores {
                    let Some(addr) = store.address else { continue };
                    if store.local.is_some() || addr.index.stride != 0 || store.access.endian != Endian::Little
                        || store.access.width.bits() % world.width.bits() != 0 { continue; }
                    let lanes = crate::ownership::copy_lanes(store.access.width.bits(),world.width);
                    let alternatives = match body.alternatives.get(&At { block: BlockId(i as u32), index: store.index }) {
                        Some(Alternatives::Overflow) => {
                            coordinates(world, owner, addr, |start, _, _| {
                                for lane in lanes.clone() {
                                    if let Some((key, _)) = start.lane(u64::from(lane) * bytes) { out.0.insert(key, None); }
                                }
                            });
                            continue;
                        }
                        Some(Alternatives::Complete(list)) => list.as_slice(),
                        None => &[],
                    };
                    let Some(writer) = Writer::new(owner, BlockId(i as u32), store) else { continue };
                    let mut conditions = (world.premises)(owner);
                    join_conditions(&mut conditions, body.frame_conditions.into());
                    if let Some(value) = store.value { join_conditions(&mut conditions, value.conditions.into()); }
                    for lane in lanes {
                        let mut add = |raw: u64, origin, destination: Path, supplied: Option<(Actual,Binding)>, conditions| {
                            let Some(target) = (abi.code_pointer)(raw) else { return };
                            if target.context != owner.context || !known(target) { return; }
                            coordinates(world, origin, destination, |start, mut proof, steps| {
                                if matches!(start, Coordinate::Shape(..)) && store.access.width != world.width { return; }
                                let Some((key, base)) = start.lane(u64::from(lane) * bytes) else { return };
                                if matches!(key, Coordinate::Known(FieldKey { base: FieldBase::GlobalBase(_), .. }))
                                    && world.width == Width::B32 && base > u64::from(u32::MAX) { return; }
                                join_conditions(&mut proof, conditions);
                                let layout = if matches!(key, Coordinate::Shape(..)) {
                                    let Base::Entry(reg) = destination.base else { return };
                                    Some((origin,reg))
                                } else { None };
                                let actual = supplied.as_ref().map(|p| p.0);
                                let parameter = actual.map(|a| a.formal);
                                let path = Grounding { cursor:addr.into(), lane:u64::from(lane)*bytes,
                                    steps:supplied.iter().map(|p| &p.1).chain(steps).cloned().collect() };
                                out.insert(key, target, FieldWriter { parameter, ..writer.record(base, target, proof) }, actual,
                                    Destination::Field(path,layout));
                            });
                        };
                        if lane == 0 && store.access.width == world.width && let Some(value) = store.value
                            && value.index.stride == 0 && value.offset == 0 {
                            if let Base::Static(raw) = value.base {
                                add(raw, owner, addr, None, conditions);
                            } else if let Base::Entry(reg) = value.base && let Base::Entry(object) = addr.base
                                && let Some(callers) = world.callers.get(&owner) && callers.len() <= 128 {
                                // The argument and its destination are one tuple. Do
                                // not feed one invocation's callback to all setters.
                                for &(caller, id) in callers {
                                    if fuel == 0 { return Self::default(); }
                                    fuel -= 1;
                                    let call = &world.bodies[&caller].0.blocks[id.0 as usize];
                                    let Some(payload) = call.argument(reg) else { continue };
                                    let Base::Static(raw) = payload.base else { continue };
                                    if payload.offset != 0 || payload.index.stride != 0 { continue; }
                                    let Some(arg) = call.argument(object) else { continue };
                                    #[cfg(test)]
                                    let arg = if ignoring(Mutant::Invocation) {
                                        let (caller, block) = callers[0];
                                        world.bodies[&caller].0.blocks[block.0 as usize].argument(object).expect("first binding")
                                    } else { arg };
                                    let Some(dst) = arg.shift(addr.offset, world.width) else { continue };
                                    let mut proof = conditions;
                                    join_conditions(&mut proof, addr.conditions.into());
                                    join_conditions(&mut proof, payload.conditions.into());
                                    let Some(source) = call.call_source else { continue };
                                    let actual = Actual { caller: caller.into(), block: id.0, source: source.into(), callee: owner.into(),
                                        formal: reg.0, payload: Payload::Constant(raw), conditions: payload.conditions.into(),
                                        tail: world.bodies[&caller].0.direct_tails.contains(&id) };
                                    let Some(call) = supply(caller,world.bodies[&caller].0,id) else { continue };
                                    let binding = Binding::Argument { call,formal:object.0,value:arg.into() };
                                    add(raw, caller, dst, Some((actual,binding)), proof);
                                }
                            }
                        }
                        for source in body.copies.get(&writer.at).into_iter().chain(alternatives) {
                            if fuel == 0 { return Self::default(); }
                            fuel -= 1;
                            match source {
                                CopySource::Literal(bits) => {
                                    let raw = (*bits >> (lane * world.width.bits())) as u64;
                                    add(if world.width == Width::B32 { raw & u64::from(u32::MAX) } else { raw },
                                        owner, addr, None, conditions);
                                }
                                CopySource::Memory(src) => {
                                    if let Some(word) = src.checked_add(u64::from(lane) * bytes).and_then(|at| world.image.read(at, access)) {
                                        add(word.low_u64(), owner, addr, None, conditions);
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

    pub(super) fn lookup(&self, world: &World<'_, '_, '_>, owner: Address, site: &IndirectSite)
        -> Option<(&registry::Cell, WriterAccounting, CodePtrConditions, CallbackBasis)> {
        if site.transfer != Some(Transfer::Context(owner.context)) || site.extension.is_some() { return None; }
        let body = world.bodies.get(&owner)?.0;
        if site.origin.is_none() && let Some(&(offset, path)) = body.stack_targets.get(&site.block)
            && let Some(Some(cell)) = self.0.get(&Coordinate::StackArgument(owner, offset)) {
            let mut proof = cell.conditions;
            join_conditions(&mut proof, (world.premises)(owner));
            join_conditions(&mut proof, path.into());
            join_conditions(&mut proof, site.conditions.into());
            let field = FieldKey { base: FieldBase::Object(owner.into()), byte_offset: offset };
            let basis = CallbackBasis::StackArgument { offset,supplies:cell.supplies.clone() };
            return Some((cell, WriterAccounting { field, coverage: WriterCoverage::OpaqueOrExternal, installation: None }, proof,basis));
        }
        let target = body.blocks.get(site.block.0 as usize)?.target?;
        let Base::Load(at) = target.base else { return None };
        let &(addr, access) = body.reads.get(&at)?;
        if target.offset != 0 || target.index.stride != 0 || addr.index.stride != 0 || access.width != world.width
            || access.endian != Endian::Little { return None; }
        let known = world.field_key(owner, addr);
        let mut found = None;
        let mut grounded = false;
        coordinates(world, owner, addr, |coordinate, proof, steps| {
            if grounded { return; }
            let Some(Some(cell)) = self.0.get(&coordinate) else { return };
            let structural = matches!(coordinate, Coordinate::Shape(..));
            if structural {
                let Base::Entry(reg) = addr.base else { return };
                if cell.layouts.iter().any(|&(writer, r)| !compatible(world.bodies[&owner].1, reg, world.bodies[&writer].1, r, world.width)) { return; }
            }
            let (key, anchor) = match coordinate {
                Coordinate::Known(key) if known.is_some_and(|(k, _)| k == key) => (key, known.and_then(|(_, a)| a)),
                Coordinate::StackArgument(..) => return,
                Coordinate::Known(_) | Coordinate::Local(..) | Coordinate::Indirect(..)
                | Coordinate::ThroughGlobal(..) | Coordinate::Shape(..) =>
                    (FieldKey { base: FieldBase::Object(owner.into()), byte_offset: addr.offset }, None),
            };
            match (key.base, &site.origin) {
                (FieldBase::GlobalBase(cell), Some(Origin::Field(loc))) if *loc == ir_analysis::codeptr::Location::cell(cell,
                    (world.width.bits()/8) as u8, false) && cell.is_multiple_of(u64::from(access.align.max(1))) => {}
                (FieldBase::Vtable(_) | FieldBase::Object(_), None | Some(Origin::ParameterTable(_))) => {}
                (FieldBase::Object(_), Some(Origin::Slot { offset, access: read, linked_table: None, .. }))
                    if matches!(addr.base, Base::Load(_)) && *offset == addr.offset && *read == access => {}
                _ => return,
            }
            grounded = !structural;
            let basis = if let Coordinate::Shape(signature,_) = coordinate {
                let Base::Entry(r) = addr.base else { return };
                CallbackBasis::Layout { register:r.0,signature,writers:cell.destinations.clone(),
                    contributors:cell.layouts.iter().map(|&(owner,r)| (owner.into(),r.0)).collect() }
            } else {
                CallbackBasis::Grounded { reader:Grounding { cursor:addr.into(),lane:0,steps:steps.to_vec() },
                    writers:cell.destinations.clone() }
            };
            found = Some((cell, key, anchor, proof,basis));
        });
        let (cell, key, anchor, mut conditions,basis) = found?;
        join_conditions(&mut conditions, cell.conditions);
        join_conditions(&mut conditions, body.frame_conditions.into());
        join_conditions(&mut conditions, site.conditions.into());
        join_conditions(&mut conditions, target.conditions.into());
        join_conditions(&mut conditions, addr.conditions.into());
        let installation = anchor.map(|anchor| {
            join_conditions(&mut conditions, anchor.conditions);
            let w = anchor.writer;
            (w.owner.into(), crate::FreshStore { block: w.at.block.0, instruction: w.at.index,
                source: w.source.into(), table: anchor.table, receiver_offset: anchor.object.offset })
        });
        Some((cell, WriterAccounting { field: key, coverage: WriterCoverage::OpaqueOrExternal, installation }, conditions,basis))
    }
}

impl World<'_, '_, '_> {
    // A register formal can itself be the callback, rather than a pointer
    // to its containing object. Follow exact ABI permutations only. This
    // is an argument observation, not a memory store: never invent a
    // FieldWriter PC or a closed set of callers for it.
    pub(super) fn forwarded_callback(&self, owner: Address, site: &IndirectSite, abi: &Abi<'_>,
        known: &dyn Fn(Address) -> bool, budget: &mut usize) -> Option<(BTreeSet<Address>, CodePtrConditions, Vec<Actual>)> {
        let Some(Origin::Parameter(reg)) = site.origin else { return None };
        if site.transfer != Some(Transfer::Context(owner.context)) || site.extension.is_some() { return None; }
        let mut actuals = Vec::new();
        let mut pending = vec![(owner, reg)];
        let mut seen = BTreeSet::new();
        let mut found = BTreeSet::new();
        let mut proof = CodePtrConditions::from(site.conditions);
        let mut left = 128usize;
        while let Some((function, formal)) = pending.pop() {
            if !seen.insert((function, formal)) { continue; }
            let Some(callers) = self.callers.get(&function) else { continue };
            left = left.checked_sub(callers.len())?;
            *budget = budget.checked_sub(callers.len())?;
            for &(caller, id) in callers {
                let (body, row) = self.bodies[&caller];
                if row.unmodeled_here || row.effects_mode.is_some() || row.declared_here || row.proved_receipt_here { continue; }
                let block = &body.blocks[id.0 as usize];
                let (Some(actual), Some(source)) = (block.argument(formal), block.call_source) else { continue };
                if actual.index.stride != 0 || actual.offset != 0 { continue; }
                join_conditions(&mut proof, (self.premises)(caller));
                join_conditions(&mut proof, actual.conditions.into());
                join_conditions(&mut proof, body.frame_conditions.into());
                let payload = match actual.base {
                    Base::Entry(r) if abi.args.contains(&r) => { pending.push((caller, r)); Payload::Formal(r.0) }
                    Base::Static(value) => {
                        if let Some(target) = (abi.code_pointer)(value)
                            && target.context == owner.context && known(target) {
                            found.insert(target);
                            if found.len() > MAX_ALTERNATIVES { return None; }
                            Payload::Constant(value)
                        } else { continue; }
                    }
                    Base::Entry(_) | Base::Load(_) | Base::Result(..) => continue,
                };
                actuals.push(Actual { caller: caller.into(), block: id.0, source: source.into(), callee: function.into(),
                    formal: formal.0, payload, conditions: actual.conditions.into(), tail: body.direct_tails.contains(&id) });
            }
        }
        (!found.is_empty()).then_some((found, proof, actuals))
    }

    fn field_key(&self, owner: Address, path: Path) -> Option<(FieldKey, Option<&Anchor>)> {
        match path.base {
            Base::Static(base) => {
                let cell = base.checked_add_signed(path.offset)?;
                if !cell.is_multiple_of(u64::from(self.width.bits()/8))
                    || self.width == Width::B32 && cell > u64::from(u32::MAX) { return None; }
                Some((FieldKey { base: FieldBase::GlobalBase(cell), byte_offset: 0 }, None))
            }
            Base::Entry(reg) if reg == self.this && !self.rebound.contains(&owner) => {
                let [anchor] = self.members.get(&owner)?.as_deref()? else { return None };
                Some((FieldKey { base: FieldBase::Vtable(anchor.table), byte_offset: path.offset }, Some(anchor)))
            }
            Base::Entry(_) | Base::Result(..) | Base::Load(_) => None,
        }
    }
}
