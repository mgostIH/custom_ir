//! L3 only. Follow the receiver, not the entire call graph. The assumption
//! covers writes through unrelated aliases and opaque helpers on a live
//! object; a visible change of lifetime or table still defeats it.
use super::*;
use crate::{DispatchSlot, DispatchTable, LinkedStamp, Pc, VptrPreservation};
use crate::ownership::{BoundMethod, FactoryCheck, VptrCall, VptrCheck, VptrTrace};
use ir_analysis::codeptr::flow::{Block, Projection, Stamp, dispatch_word};
use ir_analysis::codeptr::flow::fresh::Rejection;

mod lifetime;
use lifetime::Frame;

#[derive(Default)]
pub(in crate::whole) struct Links<'a>(BTreeMap<Address, (LinkedStamp, &'a DispatchTable)>);

impl<'a> Links<'a> {
    pub(in crate::whole) fn new(t: &Transport<'_>, tables: &'a BTreeMap<u64, DispatchTable>, abi: &Abi<'_>, enabled: bool) -> Self {
        let mut out = Self::default();
        if !enabled { return out; }
        let Some(sources) = t.sources else { return out };
        for (&binding, (summary, places)) in t.imports.into_iter().flatten() {
            let (Some(flow), Some(&place)) = (&summary.flow, places.first()) else { continue };
            if !flow.vptr_immutable_post_ctor || !sources.contains_key(&binding) || summary.validate().is_err() { continue; }
            let [stamp] = flow.stamps.as_slice() else { continue };
            let Some((link, None)) = LinkedStamp::place(binding.into(), flow, *stamp, place) else { continue };
            if let Some(table) = tables.get(&link.stamp.table).filter(|t| t.matches(abi.pointer_width.bits(), false)) {
                out.0.insert(binding, (link, table));
            }
        }
        out
    }
}

type Methods = BTreeMap<(u64, u16), Address>;
type Bindings = BTreeMap<(Address, u32), Vec<BoundMethod>>;

fn methods(catalog: &[CatalogEntry]) -> Methods {
    catalog.iter().flat_map(|item| item.wire.method_slots.iter().map(|&s| (s, item.wire.entry.into()))).collect()
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum OriginProof {
    Local { call: (u32, Pc), factory: Option<Pc>, stamp: Stamp, writer: Writer },
    Imported((u32, Pc), LinkedStamp),
}

struct Installation {
    trace: VptrTrace,
    origin: OriginProof,
    barrier: Option<((u32, Pc), Pc)>,
    slot: DispatchSlot,
    access: Access,
    conditions: CodePtrConditions,
}

#[derive(Clone, Copy, PartialEq)]
enum Aliasing {
    Relative(i64),
    ProvenDisjoint,
    MayAlias,
}

/// The protected subobject has its own installation point. On crossing a
/// method boundary it is live on entry, regardless of the callee's bias.
#[derive(Clone, Copy)]
struct Table { base: u64, installed: Option<At> }

impl Table {
    fn on_entry(self) -> Self { Self { installed: None, ..self } }
}

enum Targets<'a> {
    Unrelated,
    Method(Address),
    Initialize(Address),
    Alternatives(&'a [BoundMethod]),
    Retire,
}

#[derive(Clone, Copy)]
struct Root {
    path: Path,
    nullable: bool,
}

/// Unlike an ordinary method walk, the establishing walk starts with
/// just `this`, not one walk per actual carrying the protected object.
#[derive(Clone, Copy)]
struct Constructor<'a> {
    body: &'a Body,
    caller: &'a Body,
    call: &'a Block,
}

struct Check<'a> {
    rejection: Option<Rejection>,
    catalog: &'a [CatalogEntry],
    indices: &'a BTreeMap<Address, usize>,
    tables: &'a [u64],
    methods: &'a Methods,
    bindings: &'a Bindings,
    this: RegId,
    args: &'a [RegId],
    constructor: Option<Constructor<'a>>,
    stack: RegId,
    result: RegId,
    width: Width,
    remaining: usize,
    conditions: CodePtrConditions,
    frames: Vec<Frame<'a>>,
    trace: VptrTrace,
}

#[cfg(test)]
pub(super) fn oracle_relation(body: &Body, constructor: Option<(&Body, &Block)>, abi: &Abi<'_>,
    value: Path, exact: bool, receiver: Path) -> Option<bool> {
    let mut check = Check { rejection: None, catalog: &[], indices: &BTreeMap::new(), tables: &[], methods: &Methods::new(),
        bindings: &Bindings::new(), this: abi.args[0], args: abi.args, stack: abi.stack_pointer, result: abi.results[0],
        constructor: constructor.map(|(caller, call)| Constructor { body, caller, call }),
        width: abi.pointer_width, remaining: MAX_SITE_WORK, conditions: Default::default(),
        frames: Vec::new(), trace: VptrTrace::default() };
    match check.projected(body, value, exact, receiver) {
        Aliasing::Relative(delta) => { assert_eq!(delta, 0); Some(true) }
        Aliasing::ProvenDisjoint => Some(false),
        Aliasing::MayAlias => None,
    }
}

impl<'a> Check<'a> {
    fn reject<T>(&mut self, owner: Address, at: At, reason: &'static str, callee: Option<Address>) -> Option<T> {
        self.rejection.get_or_insert(Rejection { owner, at, reason, callee });
        None
    }

    fn describe(&self) -> Option<String> {
        Some(rejection::describe("immutable", self.rejection?, self.catalog, self.indices))
    }

    fn item(&self, owner: Address) -> Option<&'a CatalogEntry> {
        self.catalog.get(*self.indices.get(&owner)?)
    }

    fn charge(&mut self, b: &Block) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1 + b.stores.len() + b.predecessors.len() + b.arguments.len() + b.projected.len())?;
        Some(())
    }

    fn in_constructor<T>(&mut self, ctor: Address, caller: &'a Body, call: &'a Block,
        walk: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let body = self.item(ctor)?.flow.as_ref()?;
        let prior = self.constructor.replace(Constructor { body, caller, call });
        let result = walk(self);
        self.constructor = prior;
        result
    }

    fn returns_this(&mut self, callee: Address, depth: usize) -> Option<()> {
        if depth == MAX_CALLS { return None; }
        let body = self.item(callee)?.flow.as_ref()?;
        let mut paths = body.returning_paths()?.peekable();
        paths.peek()?;
        for exit in paths {
            let block = &body.blocks[exit.0 as usize];
            self.charge(block)?;
            if block.nullable_return { return None; }
            let p = if body.direct_tails.contains(&exit) {
                self.returns_this(block.callee?, depth + 1)?;
                block.argument(self.this)?
            } else { *body.conditional.get(&At::end(exit))? };
            if p.base != Base::Entry(self.this) || p.offset != 0 || p.index.stride != 0 { return None; }
            join_conditions(&mut self.conditions, p.conditions.into());
        }
        Some(())
    }

    // Normalize only for comparison: keep the original result identity in
    // the backwards walk. Every wrapper exit must yield the same equation.
    // Loads and allocations internal to a wrapper are scoped to its call,
    // never to an identically numbered definition in the caller.
    fn root(&mut self, body: &Body, p: Path, depth: usize) -> Option<Root> {
        join_conditions(&mut self.conditions, p.conditions.into());
        let identity = Some(Root { path:p, nullable:false });
        let Base::Result(id, reg) = p.base else { return identity };
        if reg != self.result { return identity; }
        if depth >= MAX_CALLS { return None; }
        let Some(target) = self.projection_target(body,id) else { return identity };
        let Some(arg) = self.project(&body.blocks[id.0 as usize],target,reg,depth) else { return identity };
        if arg.path.index.stride != 0 { return None; }
        let next = Path { index:p.index, ..arg.path.shift(p.offset,self.width)? };
        let mut root = self.root(body,next,depth+1)?;
        root.nullable |= arg.nullable;
        Some(root)
    }

    fn project(&mut self, call: &Block, target: Address, reg: RegId, depth: usize) -> Option<Root> {
        let item = self.item(target)?;
        let mut equation = None;
        let mut nullable = false;
        if item.wire.immutable_constructor() {
            self.returns_this(target, 0)?;
            equation = Some(Path::new(Base::Entry(self.this)));
        } else if let Some(inner) = &item.flow {
            for exit in inner.returning_paths()? {
                let block = &inner.blocks[exit.0 as usize];
                self.charge(block)?;
                nullable |= block.returns_null || block.nullable_return;
                if block.returns_null { continue; }
                let value = if inner.direct_tails.contains(&exit) { Path::new(Base::Result(exit, reg)) }
                    else { *inner.conditional.get(&At::end(exit))? };
                let root = self.root(inner, value, depth + 1)?;
                nullable |= root.nullable;
                let path = root.path;
                if path.index.stride != 0 || equation.is_some_and(|q| (q.base,q.offset) != (path.base,path.offset)) { return None; }
                equation = Some(path);
            }
        }
        let root = equation?;
        let path = match root.base {
            Base::Entry(r) => call.exact(r)?.shift(root.offset, self.width)?,
            Base::Static(_) => root,
            Base::Load(_) | Base::Result(..) => return None,
        };
        Some(Root { path, nullable })
    }

    fn relative(&mut self, body: &Body, value: Path, receiver: Path) -> Aliasing {
        self.compare(body,value,receiver,0)
    }

    // A projected actual/store may have discarded a null arm before
    // normalization. It cannot certify either a must-write or separation
    // from a literal address without an independent ownership proof.
    fn projected(&mut self, body: &Body, value: Path, exact: bool, receiver: Path) -> Aliasing {
        let alias = self.relative(body,value,receiver);
        if exact || alias == Aliasing::ProvenDisjoint && self.exclusive(body,receiver.base) { alias }
        else { Aliasing::MayAlias }
    }

    // Only a unique target already proved at the actual call can supply
    // a virtual return equation. Block numbers alone are not identities.
    fn projection_target(&self, body: &Body, id: BlockId) -> Option<Address> {
        if let Some(target) = body.blocks[id.0 as usize].callee { return Some(target); }
        let mut targets = self.trace.virtual_targets(id.0).filter_map(|(owner,target)| {
            std::ptr::eq(self.item(owner.into())?.flow.as_ref()?,body).then_some(Address::from(target))
        });
        let first = targets.next()?;
        targets.all(|t| t == first).then_some(first)
    }

    // Neither a stamp nor a call-result identity implies allocation.
    // Only the independent ownership walk can exclude a fixed address.
    fn exclusive(&mut self, body: &Body, base: Base) -> bool {
        let conditions = match base {
            Base::Result(id,reg) if reg == self.result => body.blocks[id.0 as usize].exclusive_result,
            Base::Entry(reg) if reg == self.this => self.constructor
                .filter(|c| std::ptr::eq(c.body,body)).and_then(|c| c.call.exclusive_receiver),
            Base::Entry(_) | Base::Result(..) | Base::Load(_) | Base::Static(_) => None,
        };
        let Some(conditions) = conditions else { return false; };
        join_conditions(&mut self.conditions,conditions.into());
        self.conditions.declared_body = true;
        true
    }

    // A result without an exact forwarding equation still depends on all
    // supplied arguments. It is independent only if none can carry the
    // protected root (the scoped opaque-helper premise).
    fn independent(&mut self, body: &Body, base: Base, other: Path, depth: usize) -> bool {
        if base == Base::Entry(self.stack) && !body.frame_disjoint(other.base) { return false; }
        if let Base::Entry(reg) = base && other.base == Base::Entry(self.this) && self.args.contains(&reg)
            && let Some(Constructor { body: ctor, caller, call }) = self.constructor && std::ptr::eq(body,ctor) {
            // Different incoming parameters of an exported wrapper do not
            // establish disjointness. Demand a separating caller equation.
            if depth >= MAX_CALLS { return false; }
            let (Some(a), Some(p)) = (call.exact(reg), call.exact(self.this)) else { return false };
            let (Some(a), Some(p)) = (self.root(caller,a,0), self.root(caller,p,0)) else { return false };
            if a.nullable || p.nullable || matches!((a.path.base,p.path.base),(Base::Entry(_),Base::Entry(_))) {
                return false;
            }
            if matches!(p.path.base,Base::Result(..)) && !self.exclusive(caller,p.path.base) { return false; }
            return self.compare(caller,a.path,p.path,depth+1) == Aliasing::ProvenDisjoint;
        }
        let Base::Result(id,_) = base else { return true };
        let b = &body.blocks[id.0 as usize];
        if depth >= MAX_CALLS || self.charge(b).is_none() { return false; }
        let callee = self.projection_target(body,id).and_then(|c| self.item(c));
        // Non-frame loads start new identities under the protected-root premise.
        if let Some(inner) = callee.and_then(|item| item.flow.as_ref()) && !inner.exits.is_empty()
            && inner.returning_paths().is_some_and(|mut exits| exits.all(|exit| inner.blocks[exit.0 as usize].returns_null
                || inner.conditional.get(&At::end(exit)).is_some_and(|p| matches!(p.base,Base::Load(_))))) { return true; }
        let mut separate = |base| self.compare(body,Path::new(base),other,depth+1) == Aliasing::ProvenDisjoint;
        b.actuals().all(|(r,p,_)| Self::unused(callee,r) || separate(p.base)) && b.projected.iter().all(|(r,p)| Self::unused(callee,*r) || match p {
            Projection::Unresolved(bases) => bases.as_ref().is_some_and(|v| v.iter().copied().all(&mut separate)),
            Projection::Exact(_) | Projection::Nullable(_) => true,
        })
    }

    fn compare(&mut self, body: &Body, value: Path, receiver: Path, depth: usize) -> Aliasing {
        use Aliasing::*;
        join_conditions(&mut self.conditions, value.conditions.into());
        join_conditions(&mut self.conditions, receiver.conditions.into());
        let (a,r) = if value.base == receiver.base { (value,receiver) } else {
            let (Some(a), Some(r)) = (self.root(body,value,0), self.root(body,receiver,0)) else { return MayAlias };
            // Equal non-null arms are a possible alias, not a must
            // binding. In particular they cannot establish a counter add.
            // A displacement from the null arm is itself a literal.
            if a.nullable && (r.nullable || a.path.base == r.path.base || !self.exclusive(body,r.path.base))
                || r.nullable && (a.path.base == r.path.base || !self.exclusive(body,a.path.base)) { return MayAlias; }
            (a.path,r.path)
        };
        if let (Base::Static(a), Base::Static(r)) = (a.base, r.base) { return Relative(a.wrapping_sub(r) as i64); }
        if a.base != r.base {
            // A new exclusive birth cannot be a pre-existing receiver.
            // All other unprojected results may themselves return a literal,
            // even without consuming a single argument.
            if matches!(a.base,Base::Result(..)) && self.exclusive(body,a.base)
                && (matches!(r.base,Base::Entry(_) | Base::Static(_)) || self.exclusive(body,r.base))
                || matches!(r.base,Base::Result(..)) && matches!(a.base,Base::Entry(_)) && self.exclusive(body,r.base) {
                return ProvenDisjoint;
            }
            if matches!(a.base,Base::Static(_)) {
                return if self.exclusive(body,r.base) { ProvenDisjoint } else { MayAlias };
            }
            if matches!(a.base,Base::Result(..)) && !self.exclusive(body,r.base)
                || matches!(r.base,Base::Static(_)) && a.base != Base::Entry(self.stack) && !self.exclusive(body,a.base) {
                return MayAlias;
            }
            return if self.independent(body,a.base,r,depth) && self.independent(body,r.base,a,depth) { ProvenDisjoint } else { MayAlias };
        }
        a.offset.checked_sub(r.offset).map_or(MayAlias, Relative)
    }

    fn unrelated(&mut self, body: &Body, bases: Option<&Vec<Base>>, receiver: Path) -> bool {
        bases.is_some_and(|bases| bases.iter().all(|&base| {
            if base == Base::Entry(self.stack) && !body.frame_disjoint(receiver.base) { return false; }
            self.relative(body, Path::new(base), receiver) == Aliasing::ProvenDisjoint
        }))
    }

    fn store_alias(&mut self, body: &Body, id: BlockId, store: &Store, receiver: Path) -> Aliasing {
        if store.local.is_some() {
            return if self.relative(body, Path::new(Base::Entry(self.stack)), receiver) == Aliasing::ProvenDisjoint {
                Aliasing::ProvenDisjoint
            } else { Aliasing::MayAlias };
        }
        let at = At { block: id, index: store.index };
        if let Some(addr) = store.address.or_else(|| body.conditional.get(&at).copied()) {
            self.projected(body, addr, store.address.is_some(), receiver)
        } else if self.unrelated(body, body.store_bases.get(&at), receiver) { Aliasing::ProvenDisjoint }
        else { Aliasing::MayAlias }
    }

    fn overlap(&mut self, body: &Body, id: BlockId, store: &Store, receiver: Path) -> bool {
        let offset = match self.store_alias(body,id,store,receiver) {
            Aliasing::Relative(d) => d, Aliasing::ProvenDisjoint => return false, Aliasing::MayAlias => return true,
        };
        let mut span = Span::scalar(offset, store.access.width.bits());
        if let Some(addr) = store.address { span.bytes += u64::from(addr.index.stride) * u64::from(addr.index.last); }
        span.overlaps(Span::scalar(0, self.width.bits()), self.width)
    }

    fn address(body: &Body, at: At) -> Option<Path> {
        body.reads.get(&at).map(|p| p.0).or_else(|| body.conditional.get(&at).copied())
    }

    // A surviving installation at the call cannot resolve a pointer captured
    // before it. Ordinary paths must all hit the definition; a nullable
    // projection can only denote a live result on the defining arm.
    fn reaches(&mut self, body: &Body, load: At, receiver: Path, table: Table) -> Option<()> {
        let Some(start) = table.installed else { return Some(()) };
        let nullable = receiver.base == Base::Result(start.block, self.result) && !body.reads.contains_key(&load);
        // The table operand cannot be carried across another dynamic
        // execution of its establishing store/call, even through a phi.
        body.single_instance(start.block, &mut self.remaining)?;
        let mut pending = vec![load];
        let mut seen = BTreeSet::new();
        let mut found = false;
        while let Some(at) = pending.pop() {
            if !seen.insert(at) { continue; }
            if at.block == start.block {
                if at.index != usize::MAX && at.index <= start.index { return None; }
                found = true;
                continue;
            }
            let b = &body.blocks[at.block.0 as usize];
            self.charge(b)?;
            if !nullable && (at.block == BlockId(0) || b.predecessors.is_empty()) { return None; }
            pending.extend(b.predecessors.iter().copied().map(At::end));
        }
        found.then_some(())
    }

    fn eligible(&mut self, target: Address, table: Option<u64>) -> Option<()> {
        let row = &self.item(target)?.wire;
        let membership = if row.method_slots_truncated {
            let table = table?;
            let &(_,slot) = row.method_slots.iter().find(|&&(t,_)| t == table)?;
            let reserved = [(*self.methods.get(&(table,0))?).into(), (*self.methods.get(&(table,1))?).into()];
            self.trace.push(VptrCall::Member { target: row.entry, table, slot, reserved })?;
            Some((table,slot,reserved))
        } else { None };
        row.method_eligible(membership).then_some(())
    }

    fn eligible_at(&mut self, owner: Address, id: BlockId, target: Address, table: Option<u64>) -> Option<()> {
        if self.eligible(target, table).is_some() { return Some(()); }
        let reason = match self.item(target) {
            None => "no_export_summary",
            Some(item) if item.wire.effects.arch_host_observer => "constructor_host_observer",
            Some(_) => "method_ineligible",
        };
        self.reject(owner, At::end(id), reason, Some(target))
    }

    // Input liveness cannot rule out an untouched lane forwarded to a
    // nested transfer, nor can it establish that a destructor is harmless.
    fn unused(callee: Option<&CatalogEntry>, r: RegId) -> bool {
        callee.is_some_and(|item| item.wire.method_eligible(None)
            && !item.wire.direct_inputs_incomplete && !item.wire.direct_inputs.is_empty()
            && item.wire.direct_inputs.binary_search(&r.0).is_err()
            && item.flow.as_ref().is_some_and(|inner| inner.blocks.iter().all(|b|
                b.callee.is_none() && !b.indirect_call && !b.unresolved_tail && b.clobber.is_none())))
    }

    // Only after whole-object eligibility, an unresolved displacement
    // can be ignored if the target cannot act through that argument.
    fn ignores(&self, target: Address, reg: RegId) -> bool {
        let item = self.item(target);
        Self::unused(item,reg) || item.and_then(|i| i.flow.as_ref()).is_some_and(|body|
            body.blocks.iter().all(|b| b.stores.is_empty() && b.clobber.is_none() && b.callee.is_none()
                && !b.indirect_call && !b.unresolved_tail))
    }

    // Classify all lanes before looking at dispatch. A different dispatch
    // receiver is not evidence that the callee cannot write through arg 2.
    fn targets(&mut self, owner: Address, body: &Body, id: BlockId, receiver: Path, table: Option<Table>, initializing: bool) -> Option<Targets<'a>> {
        let b = &body.blocks[id.0 as usize];
        if b.callee.is_none() && !b.indirect_call && !b.unresolved_tail { return Some(Targets::Unrelated); }
        // Sourced jumps may only have been identified as tails after
        // collection, with no argument slices. Absence is not disjointness.
        if b.unresolved_tail && !body.dispatches.contains_key(&id) { return None; }
        let callee = b.callee.and_then(|c| self.item(c));
        for (reg, arg) in &b.projected {
            if Self::unused(callee,*reg) { continue; }
            if let Projection::Unresolved(bases) = arg && !self.unrelated(body,bases.as_ref(),receiver) { return None; }
        }
        let mut relevant = false;
        let mut this = None;
        for (reg,arg,exact) in b.actuals() {
            if Self::unused(callee,reg) { continue; }
            match self.projected(body,arg,exact,receiver) {
                Aliasing::ProvenDisjoint => continue,
                Aliasing::Relative(delta) if arg.index.stride == 0 => {
                    relevant = true;
                    if reg == self.this && (exact || body.dispatches.get(&id).is_some_and(|d| d.same_receiver)) { this = Some(delta); }
                }
                Aliasing::MayAlias => relevant = true,
                Aliasing::Relative(_) => return None,
            }
        }
        if !relevant { return Some(Targets::Unrelated); }
        if let Some(target) = b.callee {
            // A base constructor may initialize the counter only while
            // proving the initial state, never across a live installation.
            if initializing && this == Some(0) && self.item(owner)?.wire.immutable_constructor()
                && self.item(target)?.wire.immutable_constructor() {
                self.trace.push(VptrCall::Initialize { owner:owner.into(), block:id.0, source:b.call_source?.into(),
                    target:target.into(), tail:body.direct_tails.contains(&id) })?;
                return Some(Targets::Initialize(target));
            }
            let member = table.filter(|_| this == Some(0)).map(|t| t.base);
            self.eligible_at(owner, id, target, member)?;
            self.trace.push(VptrCall::Direct { owner: owner.into(), block: id.0, source: b.call_source?.into(),
                target: target.into(), tail: body.direct_tails.contains(&id), receiver: this, table: member })?;
            return Some(Targets::Method(target));
        }
        self.conditions.open_call_preservation = true;
        let read = body.dispatches.get(&id)?;
        let addr = Self::address(body, read.table)?;
        let actual = b.actuals().find_map(|(r,p,exact)| (r == self.this && (exact || read.same_receiver)).then_some(p))?;
        if actual.index.stride != 0 || addr.index.stride != 0 || self.relative(body,actual,addr) != Aliasing::Relative(0) { return None; }
        let slot = crate::dispatch::slot_index(read.offset, self.width.bits())? as u16;
        if this != Some(0) {
            let methods = self.bindings.get(&(owner,id.0))?;
            if methods.is_empty() { return None; }
            for &method in methods { self.bound_target(owner, body, id, addr, method)?; }
            return Some(Targets::Alternatives(methods));
        }
        let table = table?;
        self.reaches(body, read.table, receiver, table)?;
        if slot < 2 { return Some(Targets::Retire); }
        let &target = self.methods.get(&(table.base, slot))?;
        if !read.accepts(table.base, target, self.width) { return None; }
        self.eligible_at(owner, id, target, Some(table.base))?;
        join_conditions(&mut self.conditions, read.conditions.into());
        self.trace.push(VptrCall::Virtual { owner: owner.into(), block: id.0, source: b.call_source?.into(),
            target: target.into(), table: table.base, slot })?;
        Some(Targets::Method(target))
    }

    fn barrier(&mut self, owner: Address, body: &'a Body, id: BlockId, receiver: Path, table: Option<Table>, depth: usize) -> Option<()> {
        let targets = self.targets(owner, body, id, receiver, table, false)?;
        #[cfg(test)]
        if matches!(targets, Targets::Retire) && ignoring(Mutant::Retirement) { return Some(()); }
        match targets {
            Targets::Unrelated => return Some(()),
            Targets::Retire => return self.survives(owner, body, id, receiver),
            Targets::Method(_) | Targets::Alternatives(_) => {}
            Targets::Initialize(_) => unreachable!(),
        }
        self.frames.push(Frame { owner, body, id, receiver, table });
        for (reg, arg, exact) in body.blocks[id.0 as usize].actuals() {
            #[cfg(test)]
            if reg != self.this && ignoring(Mutant::Argument) { continue; }
            let delta = match self.projected(body,arg,exact,receiver) {
                Aliasing::Relative(delta) => delta, Aliasing::ProvenDisjoint => continue,
                Aliasing::MayAlias if matches!(targets,Targets::Method(target) if self.ignores(target,reg)) => continue,
                Aliasing::MayAlias => return None,
            };
            let offset = delta.checked_neg()?;
            let incoming = table.map(Table::on_entry);
            match targets {
                Targets::Method(target) => self.method(target, reg, offset, incoming, depth)?,
                Targets::Alternatives(methods) => for method in methods {
                    self.method(method.target.into(), reg, offset, incoming, depth)?;
                },
                Targets::Unrelated | Targets::Retire | Targets::Initialize(_) => unreachable!(),
            }
        }
        self.frames.pop();
        Some(())
    }

    fn bound_target(&mut self, owner: Address, body: &Body, id: BlockId, addr: Path, method: BoundMethod) -> Option<Address> {
        let read = body.dispatches.get(&id)?;
        let target = method.target.into();
        if crate::dispatch::slot_index(read.offset, self.width.bits())? < 2
            || method.source != body.blocks[id.0 as usize].call_source?.into() || method.offset != read.offset
            || method.receiver != addr.offset || !read.accepts(method.table, target, self.width) { return None; }
        self.eligible(target, Some(method.table))?;
        self.trace.push(VptrCall::Bound { owner:owner.into(), block:id.0, method })?;
        join_conditions(&mut self.conditions, method.conditions);
        self.item(target)?.flow.as_ref()?;
        Some(target)
    }

    fn method(&mut self, callee: Address, reg: RegId, offset: i64, table: Option<Table>, depth: usize) -> Option<()> {
        // Eligibility is a whole-object predicate in targets(), independent
        // of this signed offset used only for byte-range comparisons.
        let body = self.item(callee)?.flow.as_ref()?;
        if depth == MAX_CALLS { return None; }
        join_conditions(&mut self.conditions, body.frame_conditions.into());
        let mut receiver = Path::new(Base::Entry(reg));
        receiver.offset = offset;
        for (i, b) in body.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            self.charge(b)?;
            if b.stores.iter().any(|s| self.overlap(body, id, s, receiver)) { return None; }
            self.barrier(callee, body, id, receiver, table, depth + 1)?;
        }
        Some(())
    }

    /// Cut each path at its final catalogued installation, so earlier
    /// base-class writes are irrelevant but later effects are not.
    fn final_stamp(&mut self, ctor: Address, offset: i64) -> Option<(Stamp, Writer)> {
        let item = self.item(ctor)?;
        let row = &item.wire;
        if !row.immutable_constructor() { return None; }
        let body = item.flow.as_ref()?;
        let mut receiver = Path::new(Base::Entry(self.this));
        receiver.offset = offset;
        let mut pending: Vec<_> = body.returning_paths()?.collect();
        let mut seen = BTreeSet::new();
        let mut result = None;
        let mut calls = Vec::new();
        join_conditions(&mut self.conditions, body.frame_conditions.into());
        'paths: while let Some(id) = pending.pop() {
            if !seen.insert(id) { continue; }
            let b = &body.blocks[id.0 as usize];
            self.charge(b)?;
            if let Some(index) = b.clobber { return self.reject(ctor, At { block: id, index }, "constructor_host_observer", None); }
            if b.unresolved_tail { return self.reject(ctor, At::end(id), "unresolved_tail", b.callee); }
            if b.callee.is_some() || b.indirect_call {
                if body.exits.contains(&id) { return None; }
                calls.push(id);
            }
            for store in b.stores.iter().rev() {
                if !self.overlap(body, id, store, receiver) { continue; }
                let at = At { block: id, index: store.index };
                let Some(addr) = store.address else { return self.reject(ctor, at, "unknown_store", None) };
                if addr.base != receiver.base { return self.reject(ctor, at, "receiver_alias", None); }
                let Some(value) = store.value else { return self.reject(ctor, at, "no_stamp", None) };
                let Base::Static(table) = value.base else { return self.reject(ctor, at, "non_static_table", None) };
                if addr.index.stride != 0 || addr.offset != offset || store.access.width != self.width || store.access.endian != Endian::Little
                    || value.offset != 0 || value.index.stride != 0 { return self.reject(ctor, at, "stamp_geometry", None); }
                if self.tables.binary_search(&table).is_err() { return self.reject(ctor, at, "prefix_unvalidated", None); }
                let writer = Writer::new(ctor, id, store)?;
                let stamp = *row.receiver_stamps.iter().find(|s| s.offset == offset && s.register == self.this.0
                    && s.writer == ctor.into() && s.store == writer.source.into() && s.table == table)?;
                if result.is_some_and(|prior| prior != (stamp, writer)) { return None; }
                join_conditions(&mut self.conditions, value.conditions.into());
                self.conditions.stack_frame |= stamp.stack_frame;
                self.conditions.open_call_preservation |= stamp.open_call_preservation;
                result = Some((stamp, writer));
                continue 'paths;
            }
            if id == BlockId(0) || b.predecessors.is_empty() { return None; }
            pending.extend_from_slice(&b.predecessors);
        }
        let (stamp, writer) = result?;
        let table = Table { base: stamp.table, installed: Some(writer.at) };
        for id in calls.into_iter().rev() { self.barrier(ctor, body, id, receiver, Some(table), 0)?; }
        Some((stamp, writer))
    }

    fn returned_constructor(&mut self, callee: Address, offset: i64) -> Option<(Stamp, Writer)> {
        self.returns_this(callee, 0)?;
        self.final_stamp(callee, offset)
    }

    // Only the non-null arm can carry the result. A predecessor of a
    // nullable merge which bypasses its definition cannot affect its state.
    fn live_blocks(&mut self, body: &Body, def: BlockId) -> Option<Vec<bool>> {
        self.remaining = self.remaining.checked_sub(body.blocks.len())?;
        let mut successors = vec![Vec::new(); body.blocks.len()];
        for (i,b) in body.blocks.iter().enumerate() {
            self.remaining = self.remaining.checked_sub(b.predecessors.len())?;
            for parent in &b.predecessors { successors[parent.0 as usize].push(BlockId(i as u32)); }
        }
        let mut live = vec![false; body.blocks.len()];
        let mut pending = vec![def];
        while let Some(id) = pending.pop() {
            if std::mem::replace(&mut live[id.0 as usize], true) { continue; }
            pending.extend_from_slice(&successors[id.0 as usize]);
        }
        Some(live)
    }

    fn factory(&mut self, owner: Address, depth: usize) -> Option<(Stamp, Writer)> {
        if depth == MAX_CALLS { return None; }
        let item = self.item(owner)?;
        let row = &item.wire;
        let body = item.flow.as_ref()?;
        // Constructor selection must hold on every returning path. The
        // lifetime premise cannot justify pruning paths on GOT equality.
        let reason = if row.failure.is_some() { Some("analysis_failed") } else if row.static_only_reads() { Some("static_only_reads") }
            else if row.unmodeled_here { Some("unmodeled") } else if row.declared_here { Some("declared_body") }
            else if row.proved_receipt_here { Some("proved_receipt") }
            else if row.effects_mode.is_some() || row.returns_mode.is_some() { Some("mode_dependent") } else { None };
        if let Some(reason) = reason { return self.reject(owner, At::end(BlockId(0)), reason, None); }
        if let Some(n) = body.blocks.iter().position(|b| b.unresolved_tail) {
            let reason = if row.effects.host_observer { "constructor_host_observer" } else { "unresolved_tail" };
            return self.reject(owner, At::end(BlockId(n as u32)), reason, None);
        }
        let mut result = None;
        join_conditions(&mut self.conditions, body.frame_conditions.into());
        for exit in body.returning_paths()? {
            let b = &body.blocks[exit.0 as usize];
            if b.returns_null { continue; }
            let tail = body.direct_tails.contains(&exit);
            let value = if tail { Path::new(Base::Result(exit, self.result)) }
                else { *body.conditional.get(&At::end(exit))? };
            let Base::Result(def, returned) = value.base else { return None };
            if returned != self.result || value.index.stride != 0 || value.offset != 0 { return None; }
            body.single_instance(def, &mut self.remaining)?;
            let call = &body.blocks[def.0 as usize];
            let ctor = call.callee?;
            self.trace.push(VptrCall::Return { owner: owner.into(), exit: exit.0, block: def.0,
                source: call.call_source?.into(), target: ctor.into(), tail })?;
            let Some(target) = self.item(ctor) else { return self.reject(owner, At::end(def), "no_export_summary", Some(ctor)) };
            let found = if target.wire.immutable_constructor() {
                self.in_constructor(ctor,body,call,|check| check.returned_constructor(ctor, 0))
            } else {
                self.factory(ctor, depth + 1)
            }.or_else(|| self.reject(owner, At::end(def), "forward_failed", Some(ctor)))?;
            if result.is_some_and(|s| s != found) { return None; }
            join_conditions(&mut self.conditions, value.conditions.into());
            // Intersect reachability from the definition with reachability
            // to this non-null return. The null arm may run a destructor.
            let mut live = self.live_blocks(body,def)?;
            if !live[exit.0 as usize] { return None; }
            let mut pending = vec![exit];
            let mut calls = Vec::new();
            while let Some(id) = pending.pop() {
                if !std::mem::take(&mut live[id.0 as usize]) || id == def { continue; }
                let b = &body.blocks[id.0 as usize];
                self.charge(b)?;
                if let Some(index) = b.clobber { return self.reject(owner, At { block: id, index }, "constructor_host_observer", None); }
                if let Some(store) = b.stores.iter().find(|s| self.overlap(body, id, s, value)) {
                    return self.reject(owner, At { block: id, index: store.index }, "overlap", None);
                }
                if b.callee.is_some() || b.indirect_call { calls.push(id); }
                pending.extend_from_slice(&b.predecessors);
            }
            // Make earlier proven returns available to downstream users.
            let table = Table { base:found.0.table, installed:Some(At::end(def)) };
            for id in calls.into_iter().rev() { self.barrier(owner,body,id,value,Some(table),0)?; }
            result = Some(found);
        }
        result
    }

    fn evidence(&mut self, owner: Address, site: &IndirectSite, links: &Links<'_>) -> Option<Installation> {
        let body = self.item(owner)?.flow.as_ref()?;
        let query = Query::from_site(owner, body, site, self.width, |at| body.conditional.contains_key(&at))?;
        let Base::Load(at) = query.start.value.base else { return None };
        let receiver = Self::address(body, at)?;
        // The ordinary slice requires the same result on every predecessor;
        // the walk below also rejects every path reaching entry before its
        // definition. Only nullable projections can drop the initial arm and
        // accidentally pair a carried result with a later invocation.
        if let Base::Result(def, _) = receiver.base && !body.reads.contains_key(&at) {
            body.single_instance(def, &mut self.remaining)?;
        }
        if !query.dispatch || receiver.index.stride != 0 || matches!(receiver.base, Base::Static(_))
            || body.reads.get(&at).is_some_and(|(_, read)| read.width != self.width || read.endian != Endian::Little) { return None; }
        self.conditions = query.start.proof.conditions;
        join_conditions(&mut self.conditions, query.start.value.conditions.into());
        join_conditions(&mut self.conditions, receiver.conditions.into());
        join_conditions(&mut self.conditions, body.frame_conditions.into());
        let mut pending = vec![at];
        let mut seen = BTreeSet::new();
        let mut installation = None;
        let mut barrier = None;
        let mut calls = Vec::new();
        while let Some(point) = pending.pop() {
            if !seen.insert(point) { continue; }
            let b = &body.blocks[point.block.0 as usize];
            self.charge(b)?;
            if matches!(receiver.base, Base::Load(load) if load.block == point.block && load.index < point.index) { return None; }
            if point.index == usize::MAX {
                let origin = if matches!(receiver.base, Base::Result(block, _) if block == point.block) {
                    if receiver.base != Base::Result(point.block, self.result) { return None; }
                    let callee = b.callee?;
                    if let Some(&(link, _)) = links.0.get(&callee) {
                        if receiver.offset != link.stamp.offset || link.stamp.register != self.result.0 { return None; }
                        self.conditions.linked_library = true;
                        self.conditions.stack_frame |= link.stamp.stack_frame;
                        self.conditions.open_call_preservation = true;
                        Some(OriginProof::Imported((point.block.0, b.call_source?.into()), link))
                    } else {
                        let Some(item) = self.item(callee) else { return self.reject(owner, point, "no_export_summary", Some(callee)) };
                        let call = (point.block.0, b.call_source?.into());
                        let (factory, (stamp, writer)) = if item.wire.immutable_constructor() {
                            (None, self.in_constructor(callee,body,b,|check| check.returned_constructor(callee,receiver.offset))
                                .or_else(|| self.reject(owner, point, "constructor_failed", Some(callee)))?)
                        } else {
                            if receiver.offset != 0 { return None; }
                            let found = self.factory(callee, 0).or_else(|| self.reject(owner, point, "no_seed", Some(callee)))?;
                            self.conditions.open_call_preservation = true;
                            (Some(callee.into()), found)
                        };
                        Some(OriginProof::Local { call, factory, stamp, writer })
                    }
                } else if let Some(callee) = b.callee && let Some(arg) = b.argument(self.this)
                    && arg.base == receiver.base && arg.offset == 0 && arg.index.stride == 0
                    && self.item(callee).is_some_and(|f| !f.wire.receiver_stamps.is_empty()) {
                    let (stamp, writer) = self.in_constructor(callee,body,b,|check| check.final_stamp(callee,receiver.offset))
                        .or_else(|| self.reject(owner, point, "constructor_failed", Some(callee)))?;
                    join_conditions(&mut self.conditions, arg.conditions.into());
                    Some(OriginProof::Local { call: (point.block.0, b.call_source?.into()), factory: None, stamp, writer })
                } else { None };
                if let Some(origin) = origin {
                    if installation.is_some_and(|old| old != origin) { return None; }
                    installation = Some(origin);
                    continue;
                }
                if b.callee.is_some() || b.indirect_call || b.unresolved_tail { calls.push(point.block); }
            }
            if b.clobber.is_some_and(|i| i < point.index)
                || b.stores.iter().take_while(|s| s.index < point.index).any(|s| self.overlap(body, point.block, s, receiver)) { return None; }
            if point.block == BlockId(0) || b.predecessors.is_empty() { return None; }
            pending.extend(b.predecessors.iter().copied().map(At::end));
        }
        let origin = installation?;
        let table = match origin {
            OriginProof::Local { stamp, call, .. } => Some(Table { base: stamp.table, installed: Some(At::end(BlockId(call.0))) }),
            OriginProof::Imported(..) => None,
        };
        for id in calls.into_iter().rev() {
            self.barrier(owner, body, id, receiver, table, 0)?;
            let b = &body.blocks[id.0 as usize];
            if let (Some(callee), Some(source)) = (b.callee,b.call_source)
                && self.item(callee).is_some_and(|f| f.wire.method_eligible(None))
                && self.trace.has_direct(owner.into(),id.0,source.into(),callee.into()) {
                barrier.get_or_insert(((id.0,source.into()),callee.into()));
            }
        }
        let slot = DispatchSlot { offset: query.offset, vptr: Some(receiver.offset) };
        Some(Installation { origin, barrier, slot, access: query.access, conditions: self.conditions, trace: std::mem::take(&mut self.trace) })
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::whole) fn publish(catalog: &[CatalogEntry], indices: &BTreeMap<Address, usize>, tables: &[u64],
    products: &mut crate::whole::Products, abi: &Abi<'_>, checks: &mut BTreeMap<Address, FactoryCheck>,
    bindings: &Bindings, notes: &mut BTreeMap<Address, Vec<String>>) {
    if tables.is_empty() { return; }
    let (Some(&this), Some(&result)) = (abi.args.first(), abi.results.first()) else { return };
    let methods = methods(catalog);
    let mut budget = MAX_IMAGE_WORK / 4;
    for (&entry, summary) in &mut products.exports {
        if summary.uses_declared_contract()
            || summary.flow.as_ref().is_some_and(|f| f.fresh.is_some() || !f.stamps.is_empty()) { continue; }
        let fuel = MAX_SITE_WORK.min(budget);
        if fuel == 0 { break; }
        let mut check = Check { rejection: None, catalog, indices, tables, methods: &methods, bindings, this, stack: abi.stack_pointer, result, width: abi.pointer_width,
            args:abi.args, constructor:None, remaining: fuel, conditions: Default::default(), frames: Vec::new(), trace: VptrTrace::default() };
        let observed = check.factory(entry, 0);
        budget -= fuel - check.remaining;
        let Some((mut stamp, writer)) = observed else {
            if let Some(at) = check.item(entry).and_then(|i| i.flow.as_ref()).and_then(rejection::candidate) {
                check.reject::<()>(entry, at, "forward_failed", None);
                if let Some(detail) = check.describe() { notes.entry(entry).or_default().push(format!("factory-reject {detail}")); }
            }
            continue;
        };
        // The ordinary solver need not have exported any table for this
        // class. Use only its validated contiguous catalog membership;
        // never lengthen or overlap an already admitted prefix.
        let mut reject_prefix = |reason: &str| {
            notes.entry(entry).or_default().push(format!("factory-reject immutable {reason} owner={:#x} bb{}:{} pc={:#x}",
                writer.owner.pc, writer.at.block.0, writer.at.index, writer.source.pc));
        };
        let base = stamp.table;
        let existing = products.dispatch_tables.binary_search_by_key(&base, |t| t.base);
        if let Ok(i) = existing {
            // An ordinary prefix can outlive a shared target's capped
            // membership inventory. The optional L3 stamp cannot.
            let table = &products.dispatch_tables[i];
            if !table.matches(abi.pointer_width.bits(), false) || table.targets.iter().enumerate()
                .any(|(slot, target)| methods.get(&(base, slot as u16)).copied().map(Pc::from) != Some(*target)) {
                reject_prefix("prefix_unvalidated");
                continue;
            }
        } else if let Err(i) = existing {
            if products.dispatch_tables.len() >= crate::dispatch::MAX_TABLES { reject_prefix("table_cap"); continue; }
            let targets = (0..crate::dispatch::MAX_WORDS).map_while(|slot|
                methods.get(&(base, slot as u16)).copied().map(Pc::from)).collect::<Vec<_>>();
            if targets.len() < 2 { reject_prefix("prefix_unvalidated"); continue; }
            let layout = DispatchTable { base, bits: abi.pointer_width.bits(), big_endian: false, targets };
            let Some((_, end)) = layout.geometry() else { reject_prefix("table_geometry"); continue };
            if i != 0 && products.dispatch_tables[i-1].geometry().is_none_or(|(_, hi)| hi > base)
                || products.dispatch_tables.get(i).is_some_and(|t| t.base < end) { reject_prefix("table_overlap"); continue; }
            products.dispatch_tables.insert(i, layout);
        }
        stamp.returned = true;
        stamp.register = result.0;
        stamp.open_call_preservation = true;
        stamp.stack_frame |= check.conditions.stack_frame;
        let flow = summary.flow.get_or_insert_with(|| Box::new(ir_analysis::codeptr::flow::ExportFlow {
            entry: entry.into(), vptr_immutable_post_ctor: true, extents: Vec::new(), stamps: Vec::new(), fresh: None,
        }));
        flow.vptr_immutable_post_ctor = true;
        flow.stamps.push(stamp);
        checks.insert(entry, FactoryCheck::new(entry.into(), stamp, writer.at.block.0, writer.at.index, check.trace));
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::whole) fn apply(catalog: &[CatalogEntry], indices: &BTreeMap<Address, usize>, tables: &[u64],
    joined: &mut Joined, collected: &BTreeMap<Address, Collected>, abi: &Abi<'_>, links: &Links<'_>,
    bindings: &Bindings) {
    if tables.is_empty() && links.0.is_empty() { return; }
    let (Some(&this), Some(&result)) = (abi.args.first(), abi.results.first()) else { return };
    let methods = methods(catalog);
    for (&owner, rows) in &mut joined.records {
        // A pruned owner path may bypass or replace the installation,
        // independently of whether the constructor itself was proved.
        if catalog[indices[&owner]].wire.static_only_reads() { continue; }
        let Some(item) = collected.get(&owner) else { continue };
        let mut edges = rows.iter().map(|r| r.targets.len()).sum::<usize>();
        let mut writers = rows.iter().map(|r| r.evidence.writers.len()).sum::<usize>();
        for row in rows {
            if !admitted(row) || row.completeness != Completeness::Open || !row.targets.is_empty() || !row.evidence.writers.is_empty()
                || row.evidence.fresh.is_some() || row.evidence.writer_accounting.is_some() || !row.evidence.linked_exports.is_empty()
                || row.evidence.linked_table.is_some() || row.evidence.fat_pointer.is_some() || writers >= MAX_WRITERS_PER_FUNCTION
                || edges >= MAX_FUNCTION_EDGES { continue; }
            let (Some(site), Some(source)) = (site_for(item, row), row.source) else { continue };
            let mut check = Check { rejection: None, catalog, indices, tables, methods: &methods, bindings, this, stack: abi.stack_pointer, result, width: abi.pointer_width,
                args:abi.args, constructor:None, remaining: MAX_SITE_WORK, conditions: CodePtrConditions::default(), frames: Vec::new(), trace: VptrTrace::default() };
            let Some(Installation { origin, barrier, slot, access, mut conditions, trace }) = check.evidence(owner, site, links) else {
                if let Some(block) = row.block && let Some(detail) = check.describe() {
                    joined.leaf_relays.entry(owner).or_default().push(format!("factory-reject bb{block} {detail}"));
                }
                continue;
            };
            let Some(index) = crate::dispatch::slot_index(slot.offset, abi.pointer_width.bits()) else { continue };
            let (target, table) = match origin {
                OriginProof::Local { stamp, .. } => {
                    let Some(&target) = methods.get(&(stamp.table, index as u16)) else { continue };
                    (target, stamp.table)
                }
                OriginProof::Imported(_, link) => {
                    let Some(target) = links.0[&link.binding.into()].1.slot(slot.offset) else { continue };
                    (target.into(), link.stamp.table)
                }
            };
            if target.context != owner.context { continue; }
            let Some(base) = dispatch_word(table, slot.offset, access, (abi.pointer_width.bits(),false)) else { continue };
            join_conditions(&mut conditions, row.evidence.conditions);
            let linked = matches!(origin, OriginProof::Imported(..));
            let call = match origin { OriginProof::Local { call, .. } | OriginProof::Imported(call, _) => call };
            let reason = match origin {
                OriginProof::Local { call, factory, stamp, writer } => {
                    row.evidence.writers.push(writer.record(base, target, conditions));
                    row.evidence.vptr_immutable_post_ctor = Some(VptrPreservation { origin_call: call, factory, installation: stamp, barrier });
                    writers += 1;
                    joined.profile.writer_witnesses += 1;
                    "vptr_immutable_post_ctor"
                }
                OriginProof::Imported(_, link) => {
                    row.evidence.linked_exports.push(link);
                    "linked_factory_vptr_immutable_post_ctor"
                }
            };
            row.targets.push(target.into());
            row.completeness = Completeness::Corroborated;
            joined.targets.insert(target);
            let kind = if conditions.abi() { EdgeKind::IndirectAbi } else { EdgeKind::IndirectTableRun };
            joined.edges.entry(owner).or_default().push(CallEdge { target: target.into(), source,
                kind: joined_edge_kind(kind, false, linked), reads: None, location: Some(base), args: Vec::new() });
            edges += 1;
            joined.profile.edges += 1;
            joined.profile.flow_sites += 1;
            joined.profile.open -= 1;
            joined.profile.partial += 1;
            joined.uncorroborated.remove(&(owner, site.block));
            joined.profile.uncorroborated = joined.uncorroborated.len();
            row.reason = Some(reason.into());
            row.evidence.derivation = Some(crate::TargetDerivation::All);
            row.evidence.conditions = conditions;
            row.evidence.slot = Some(slot);
            joined.vptr_checks.entry(owner).or_default().push(VptrCheck::new(owner.into(), row, call, trace));
        }
    }
}
