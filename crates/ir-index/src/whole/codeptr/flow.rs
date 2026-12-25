//! Bounded backwards demands over the transient catalog. This module runs
//! *after* ordinary target admission, never inside the semantic call graph.
//! Every observation is conditional on the witnessed object remaining live
//! and its fields surviving possible aliases, calls and external writers.
use crate::IndirectReason;
use super::{callback, leaf, join_conditions, joined_edge_kind, Collected, Joined, MAX_FUNCTION_EDGES,
    MAX_WRITERS_PER_FUNCTION, MAX_WRITERS_PER_SITE, MAX_DISPATCH_WORDS};
use super::pipeline::{CandidateEvidence, CandidateSet, FlowPurpose, ResolverResult, TransferInventory};
use super::super::JoinedEntry;
use crate::{CallEdge, CodePtrConditions, Completeness, EdgeKind, FieldWriter, PublishedSummary,
    IndirectRecord, PlaceRoot, SiteKind};
use arch_common::Abi;
use ir_analysis::codeptr::{IndirectSite, InitialRead, Origin, Transfer, flow::{At, Base, Block, Body, Path, Store}};
use ir_analysis::codeptr::flow::{Blocker, FactoryRejection, SliceFailure};
use crate::{BudgetKind, FlowLoss, FlowRejection};
use ir_analysis::memory::{Object, Root, Span, native};
use ir_core::{ast::{Access, BlockId, Endian, RegId, Width}, provenance::Address};
use ir_passes::ReadOnlyImage;
use std::collections::{BTreeMap, BTreeSet};

mod constructor;
mod fresh;
mod heap;
mod installed;
mod linked;
mod registry;
mod rejection;
mod writers;
mod pairs;
pub(in crate::whole) mod preservation;
pub(in crate::whole) use installed::captured_read_witness;
pub(in crate::whole) use linked::Transport;

const MAX_ALTERNATIVES: usize = 16;
const MAX_CALLS: usize = 5;
const MAX_SITE_WORK: usize = 4096;
const MAX_IMAGE_WORK: usize = 1 << 26;

#[cfg(test)]
#[derive(Clone, Copy, PartialEq)]
enum Mutant { Field, Invocation, StrongUpdate, PartialStore, Freshness, HomeExtent, Retirement, Replacement, SecondaryBase,
    NullReturn, Prefix, VirtualConflict, ConstructorFormal, LinkedProjection }

#[cfg(test)]
thread_local! {
    static MUTANT: std::cell::Cell<Option<Mutant>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
fn ignoring(check: Mutant) -> bool { MUTANT.get() == Some(check) }

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Writer {
    owner: Address,
    at: At,
    source: Address,
}

impl Writer {
    fn new(owner: Address, block: BlockId, store: &Store) -> Option<Self> {
        Some(Self { owner, at: At { block, index: store.index }, source: store.source? })
    }

    fn record(self, base: u64, target: Address, conditions: CodePtrConditions) -> FieldWriter {
        FieldWriter { function: self.owner.into(), source: Some(self.source.into()), block: self.at.block.0,
            instruction: self.at.index, target: target.into(), base, stride: 0, count: Some(1), parameter: None, conditions }
    }
}

#[derive(Clone, Copy)]
struct Anchor {
    object: Path,
    table: u64,
    writer: Writer,
    conditions: CodePtrConditions,
    coalesced: bool,
}

#[derive(Clone, Copy, Default)]
struct Evidence {
    conditions: CodePtrConditions,
    writer: Option<Writer>,
    member: Option<Address>,
    returned: Option<Address>,
    parent: Option<(u64, i64)>,
    caller: Option<(Address, BlockId)>,
    container: Option<(i64, i64)>,
    registration: Option<u64>,
    postcondition: bool,
    initialized: bool,
    installation: bool,
    ambiguous_writer: bool,
    linked: Option<crate::LinkedStamp>,
    fresh: Option<At>,
}

impl Evidence {
    fn include(&mut self, from: CodePtrConditions) { join_conditions(&mut self.conditions, from); }

    fn attributed(self) -> bool {
        self.initialized || self.writer.is_some() || self.returned.is_some() || self.caller.is_some() || self.linked.is_some()
    }

    fn rank(self) -> (bool, bool, bool, bool) {
        (self.installation, self.attributed(), self.container.is_some(), self.writer.is_some())
    }

    fn merge(&mut self, other: Self) -> bool {
        let replace = other.rank() > self.rank();
        self.include(other.conditions);
        self.postcondition |= other.postcondition;
        self.ambiguous_writer |= other.ambiguous_writer || self.writer != other.writer || self.linked != other.linked;
        // Keep a coherent path. A summary or a publication is not a
        // substitute for a sourced installation when validating leaves.
        if replace {
            *self = Self { conditions: self.conditions, postcondition: self.postcondition,
                ambiguous_writer: self.ambiguous_writer, ..other };
        }
        replace
    }

    fn reason(self, dispatch: bool) -> IndirectReason {
        if self.fresh.is_some() { return IndirectReason::FreshObjectDeclaredContract; }
        if self.linked.is_some() { return IndirectReason::LinkedExportStampAssumingFieldsUnchanged; }
        if self.registration.is_some() && !dispatch { return IndirectReason::RegistrationFlowAssumingFieldsUnchanged; }
        if self.container.is_some() { IndirectReason::ContainerFlowAssumingElementsUnchanged }
        else if self.parent.is_some() { IndirectReason::ChildStampAssumingFieldsUnchanged }
        else if self.member.is_some() { IndirectReason::MemberStampAssumingVptrUnchanged }
        else if self.returned.is_some() { IndirectReason::ReturnedStampAssumingFieldsUnchanged }
        else if !dispatch { IndirectReason::RegistrationFlowAssumingFieldsUnchanged }
        else if self.initialized && self.writer.is_none() { IndirectReason::InitializedFlowAssumingFieldsUnchanged }
        else if self.caller.is_some() { IndirectReason::CallerStampAssumingFieldsUnchanged }
        else { IndirectReason::LocalStampAssumingFieldsUnchanged }
    }
}

// A path is a base + displacement, followed by up to three fixed reads.
// Calls returning arguments pop their own binding, never another caller's.
#[derive(Clone, Copy)]
struct Demand {
    owner: Address,
    at: At,
    value: Path,
    fields: [i64; 3],
    // Deferred loads retain their own observation, not the program
    // point of the store that supplied an intermediate pointer.
    observations: [Option<(Address, usize, At)>; 3],
    element: Option<heap::Element>,
    count: usize,
    bindings: [Option<(Address, BlockId)>; MAX_CALLS],
    depth: usize,
    // A cross-function registry publication is a second observation of
    // the initialized slot, independent of how its payload is resolved.
    publisher: Option<(Address, At)>,
    // A Result is not necessarily fresh. Remember stores the ordinary
    // walk could skip only by distinguishing it from other roots.
    possible_alias_write: bool,
    hops: usize,
    proof: Evidence,
}

impl Demand {
    fn requires_element(&self) -> bool {
        self.element.is_some_and(heap::Element::requires_match)
    }

    fn new(owner: Address, at: At, value: Path) -> Self {
        Self { owner, at, value, fields: [0; 3], count: 0, bindings: [None; MAX_CALLS], depth: 0,
            hops: 0, proof: Evidence::default(), element: None, observations: [None; 3], publisher: None, possible_alias_write: false }
    }

    fn prepend(mut self, offset: i64) -> Option<Self> {
        if self.count == self.fields.len() { return None; }
        if self.count > 0 && self.observations[0].is_none() {
            self.observations[0] = Some((self.owner, self.depth, self.at));
        }
        self.observations.rotate_right(1);
        self.fields.rotate_right(1);
        self.fields[0] = offset;
        self.count += 1;
        Some(self)
    }

    fn pop(&mut self) {
        self.count -= 1;
        self.fields.rotate_left(1);
        self.fields[self.count] = 0;
        self.observations.rotate_left(1);
        self.observations[self.count] = None;
        self.element = None;
    }

    fn observe(&mut self, fallback: At) {
        self.at = fallback;
        if let Some((owner, depth, at)) = self.observations[0] && (owner, depth) == (self.owner, self.depth) {
            self.at = at;
            self.observations[0] = None;
        }
    }

    fn loaded(mut self, value: Path, writer: Option<Writer>) -> Self {
        self.pop();
        self.observe(self.at);
        self.value = value;
        self.proof.writer = writer.or(self.proof.writer);
        self
    }
}

// A may-write has one coordinate until a caller binds an entry
// register. Use a wide intermediate for both signed displacements and
// unsigned image addresses. Indexed spans are kills, not scalar stamps.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum WriteRoot { Unknown, OpaqueCall, Static, Entry(RegId) }

// Presence denotes a local catalog entry, even without a usable body.
// Premises apply to the absence of writes too (notably private spills).
#[derive(Default)]
struct WriteSummary {
    conditions: CodePtrConditions,
    roots: BTreeMap<WriteRoot, Option<BTreeSet<Span>>>,
    installs: BTreeSet<RegId>,
}

impl WriteSummary {
    fn unaccounted(&self) -> bool {
        self.roots.contains_key(&WriteRoot::Unknown) || self.roots.contains_key(&WriteRoot::OpaqueCall)
    }
    fn opaque_constructor(&self, mut bound: impl FnMut(RegId) -> bool) -> bool {
        self.unaccounted() && self.installs.iter().copied().any(&mut bound)
    }
}

fn bind_span(span: Span, path: Path, width: Width) -> Option<(WriteRoot, Option<Span>)> {
    let span = span.extend(path.offset, path.index.stride, path.index.last);
    match path.base {
        Base::Entry(reg) => Some((WriteRoot::Entry(reg), Some(span.relative(width)))),
        Base::Static(base) => Some((WriteRoot::Static, span.at(base, width))),
        Base::Load(_) | Base::Result(..) => None,
    }
}

// A linear walk inspects only the unique predecessor. Fan-out walks must
// pay for every edge, including duplicates and branches pruned later.
enum Walk { Chain, Branches }

impl Walk {
    fn cost(self, block: &Block) -> usize {
        1 + block.stores.len() + match self { Self::Chain => 0, Self::Branches => block.predecessors.len() }
    }
}

enum Probe {
    Clear,
    Conflict,
    One(Base, i64, CodePtrConditions),
}

struct World<'a, 'i, 'data> {
    bodies: BTreeMap<Address, (&'a Body, &'a PublishedSummary)>,
    callers: BTreeMap<Address, Vec<(Address, BlockId)>>,
    /// None means at least one competing class could not be enumerated.
    members: BTreeMap<Address, Option<Vec<Anchor>>>,
    /// None is absorbing: even primary membership may depend on omitted stores.
    anchors: BTreeMap<u64, Option<Vec<Anchor>>>,
    rebound: BTreeSet<Address>,
    writes: BTreeMap<Address, WriteSummary>,
    heap: heap::Heap,
    publications: BTreeMap<Object, Vec<(Writer, Path, CodePtrConditions)>>,
    prefixes: &'a BTreeMap<u64, leaf::Run>,
    tables: BTreeSet<u64>,
    image: &'a ReadOnlyImage<'i>,
    initial: Option<&'a ReadOnlyImage<'data>>,
    loader: Option<leaf::LeafVtables<'a>>,
    premises: &'a dyn Fn(Address) -> CodePtrConditions,
    this: RegId,
    args: &'a [RegId],
    width: Width,
    links: linked::Bindings<'a>,
}

impl World<'_, '_, '_> {
    fn overlap(&self, field: i64, offset: i64, bits: u16) -> bool {
        Span::scalar(field, self.width.bits()).overlaps(Span::scalar(offset, bits), self.width)
    }

    fn index(&mut self, catalog: &[JoinedEntry], membership_incomplete: bool, omitted_members: &BTreeSet<Address>) {
        let mut effects = Vec::new();
        for item in catalog {
            let owner = Address::from(item.analysis.entry);
            self.writes.insert(owner, WriteSummary::default());
            if !self.bodies.contains_key(&owner) { effects.push((owner, WriteRoot::Unknown, None)); }
        }
        for (&owner, &(body, row)) in &self.bodies {
            let mut conditions = CodePtrConditions::from(body.frame_conditions);
            if row.local().unmodeled_here || row.local().effects_mode.is_some() { effects.push((owner, WriteRoot::Unknown, None)); }
            for out in row.out_writes() {
                if out.return_min_bytes.is_none() {
                    effects.push((owner, WriteRoot::Entry(RegId(out.register)), Some(Span::scalar(out.offset, out.bits))));
                }
            }
            for (i, block) in body.blocks.iter().enumerate() {
                let id = BlockId(i as u32);
                if let Some(target) = block.callee && self.writes.contains_key(&target) {
                    self.callers.entry(target).or_default().push((owner, id));
                }
                if block.clobber.is_some() { effects.push((owner, WriteRoot::Unknown, None)); }
                if block.indirect_call || block.unresolved_tail
                    || block.callee.is_some_and(|target| !self.writes.contains_key(&target)) {
                    effects.push((owner, WriteRoot::OpaqueCall, None));
                }
                // Linked may-writes need not be out-writes. Seed their
                // formal-relative footprints before closing local wrappers;
                // do not turn an opaque import into a preservation proof.
                #[cfg(test)]
                let project = !ignoring(Mutant::LinkedProjection);
                #[cfg(not(test))]
                let project = true;
                if project && let Some((summary,_)) = block.callee.and_then(|t| self.links.effects?.get(&t)) {
                    summary.writes_through_actuals(self.args, |r,offset,bits,indexed| {
                        if let Some(arg) = block.argument(r)
                            && let Some((root, span)) = bind_span(Span::scalar(offset,bits),arg,self.width) {
                            effects.push((owner,root,if indexed { None } else { span }));
                            join_conditions(&mut conditions,arg.conditions.into());
                        }
                        false
                    });
                }
                for store in &block.stores {
                    if let Some(address) = store.address { join_conditions(&mut conditions, address.conditions.into()); }
                    if store.local.is_none() {
                        let (root, span) = store.address
                            .and_then(|addr| bind_span(Span::scalar(0, store.access.width.bits()), addr, self.width))
                            .unwrap_or((WriteRoot::Unknown, None));
                        effects.push((owner, root, span));
                    }
                    if row.local().unmodeled_here || block.clobber.is_some() { continue; }
                    if let Some(addr) = store.address && addr.base == Base::Entry(self.this)
                        && self.overlap(0, addr.offset, store.access.width.bits()) {
                        self.rebound.insert(owner);
                    }
                    let (Some(object), Some(value), Some(writer)) = (store.address, store.value, Writer::new(owner, id, store)) else { continue };
                    if object.index.stride != 0 || store.access.width != self.width || store.access.endian != Endian::Little { continue; }
                    if let Base::Static(cell) = object.base {
                        if cell.is_multiple_of(u64::from(store.access.align.max(self.width.bits()/8))) {
                            let stores = self.publications.entry(Object::Root(Root::Static(cell))).or_default();
                            if stores.len() <= MAX_SITE_WORK {
                                stores.push((writer, value, object.conditions.into()));
                            }
                        }
                    } else if let Base::Static(table) = value.base && self.prefixes.contains_key(&table)
                        && self.vptr_field(object.offset)
                    {
                        if let Base::Entry(formal) = object.base {
                            self.writes.get_mut(&owner).expect("catalogued body").installs.insert(formal);
                            if formal != self.this { continue; }
                        } else if !matches!(object.base, Base::Result(..)) { continue; }
                        let bucket = self.anchors.entry(table).or_insert_with(|| Some(Vec::new()));
                        let Some(set) = bucket else { continue };
                        if set.len() == MAX_SITE_WORK { *bucket = None; continue; }
                        let mut conditions = (self.premises)(owner);
                        join_conditions(&mut conditions, body.frame_conditions.into());
                        join_conditions(&mut conditions, object.conditions.into());
                        join_conditions(&mut conditions, value.conditions.into());
                        set.push(Anchor { object, table, writer, conditions, coalesced: false });
                    }
                }
            }
            self.writes.get_mut(&owner).expect("catalogued body").conditions = conditions;
        }
        // Include direct helpers wrapping an explicit release or resize.
        // Imported callees need not be present in the local caller index.
        if !self.links.retiring.is_empty() {
            let mut pending = Vec::new();
            for (&owner, &(body,_)) in &self.bodies {
                if body.blocks.iter().any(|b| b.callee.is_some_and(|t| self.links.retiring.contains(&t)))
                    && self.links.retiring.insert(owner) { pending.push(owner); }
            }
            while let Some(owner) = pending.pop() {
                for &(caller,_) in self.callers.get(&owner).into_iter().flatten() {
                    if self.links.retiring.insert(caller) { pending.push(caller); }
                }
            }
        }
        // Propagate novel effects all the way through forwarding wrappers.
        // Binding an argument to a constant changes its coordinate to
        // static on that call edge only. Overflow is absorbing, including
        // in recursive groups with nonzero forwarding displacements.
        while let Some((owner, root, mut effect)) = effects.pop() {
            let summary = self.writes.get_mut(&owner).expect("catalogued effect");
            let slot = summary.roots.entry(root).or_insert_with(|| Some(BTreeSet::new()));
            let Some(cells) = slot else { continue };
            if let Some(cell) = effect {
                if !cells.insert(cell) { continue; }
                let cap = if root == WriteRoot::Static { MAX_ALTERNATIVES } else { MAX_WRITERS_PER_SITE };
                if cells.len() > cap { effect = None; }
            }
            if effect.is_none() { *slot = None; }
            let Some(callers) = self.callers.get(&owner) else { continue };
            for &(caller, id) in callers {
                match root {
                    WriteRoot::Unknown | WriteRoot::OpaqueCall | WriteRoot::Static => effects.push((caller, root, effect)),
                    WriteRoot::Entry(reg) => {
                        let call = &self.bodies[&caller].0.blocks[id.0 as usize];
                        let bound = call.argument(reg).and_then(|arg| {
                            let summary = self.writes.get_mut(&caller).expect("catalogued caller");
                            join_conditions(&mut summary.conditions, arg.conditions.into());
                            match effect {
                                Some(span) => bind_span(span, arg, self.width),
                                None => match arg.base {
                                    Base::Entry(r) => Some((WriteRoot::Entry(r), None)),
                                    Base::Static(_) => Some((WriteRoot::Static, None)),
                                    Base::Load(_) | Base::Result(..) => None,
                                },
                            }
                        });
                        let (root, span) = bound.unwrap_or((WriteRoot::Unknown, None));
                        effects.push((caller, root, span));
                    }
                }
            }
        }
        // Close premises and receiver installations separately: a wrapper
        // may add no new spans or have saturated its write inventory.
        let mut pending: Vec<_> = self.writes.iter().filter_map(|(&owner, summary)|
            (summary.conditions.abi() || !summary.installs.is_empty()).then_some(owner)).collect();
        while let Some(owner) = pending.pop() {
            let Some(callers) = self.callers.get(&owner) else { continue };
            let callee = &self.writes[&owner];
            let conditions = callee.conditions;
            for &(caller, id) in callers {
                let call = &self.bodies[&caller].0.blocks[id.0 as usize];
                let mut changed = false;
                for &(reg, arg) in &call.arguments {
                    if let Base::Entry(formal) = arg.base && self.writes[&owner].installs.contains(&reg) {
                        #[cfg(test)]
                        if ignoring(Mutant::ConstructorFormal) && formal != self.this { continue; }
                        changed |= self.writes.get_mut(&caller).expect("catalogued caller").installs.insert(formal);
                    }
                }
                let summary = self.writes.get_mut(&caller).expect("catalogued caller");
                let before = summary.conditions;
                join_conditions(&mut summary.conditions, conditions);
                if changed || summary.conditions != before { pending.push(caller); }
            }
        }
        // Any function whose modeled effects (including through direct callees)
        // may overwrite `this+0` can rebind its vptr and must not publish
        // children under its original stamped class.
        let vptr = Span::scalar(0, self.width.bits());
        for &owner in self.bodies.keys() {
            if let Some(slot) = self.writes[&owner].roots.get(&WriteRoot::Entry(self.this))
                && slot.as_ref().is_none_or(|spans| spans.iter().any(|s| s.overlaps(vptr, self.width)))
            {
                self.rebound.insert(owner);
            }
        }
        // Omitted PE or ELF prefixes could contain any of the admitted methods.
        // Mark membership incomplete without discarding independent stores.
        let truncated_members = membership_incomplete
            || self.loader.is_none() && self.tables.len() > crate::dispatch::MAX_TABLES;
        // Unlike the family scan, never look past an unvalidated prefix word.
        for (&table, anchors) in &self.anchors {
            let run = &self.prefixes[&table];
            if run.words.len() < 2 {
                for &member in &run.words {
                    if self.bodies.contains_key(&member) { self.members.insert(member, None); }
                }
                continue;
            }
            let Some(anchors) = anchors.as_ref().filter(|_| !truncated_members) else {
                for &member in &run.words {
                    if self.bodies.contains_key(&member) { self.members.insert(member, None); }
                }
                continue;
            };
            // A secondary base is not the complete object: member/child
            // inference below is relative to the primary receiver only.
            let mut primary = anchors.iter().filter(|a| a.object.offset == 0);
            let Some(mut representative) = primary.next().copied() else { continue };
            for other in primary {
                representative.coalesced |= other.coalesced || representative.writer != other.writer;
                join_conditions(&mut representative.conditions, other.conditions);
            }
            for &member in &run.words {
                if !self.bodies.contains_key(&member) { continue; }
                let bucket = self.members.entry(member).or_insert_with(|| Some(Vec::new()));
                let Some(set) = bucket else { continue };
                if set.last().is_some_and(|a| a.table == table) { continue; }
                if set.len() == MAX_ALTERNATIVES { *bucket = None; }
                else { set.push(representative); }
            }
        }
        for &member in omitted_members {
            if self.bodies.contains_key(&member) { self.members.insert(member, None); }
        }
        self.index_heap();
    }

    fn apply_call(&self, mut d: Demand, caller: Address, block: BlockId, register: RegId) -> Option<Demand> {
        let call = &self.bodies.get(&caller)?.0.blocks[block.0 as usize];
        if call.callee != Some(d.owner) { return None; }
        if self.bodies[&caller].1.local().unmodeled_here { return None; }
        d.value = Path { index: d.value.index, ..call.argument(register)?.shift(d.value.offset, self.width)? };
        d.owner = caller;
        d.observe(At::end(block));
        Some(d)
    }

    // A previous dynamic instance of a load/result is not the same
    // pointer. Require a single straight predecessor chain from the
    // later observation to the selected store (or setter call). This
    // also prevents switching branches at a join. An entered loop has
    // either a join at its header or a reversed same-block ordering.
    fn ordered(&self, d: &Demand, before: At, mut after: At, work: &mut Work) -> Option<bool> {
        let body = self.bodies[&d.owner].0;
        if before.block == after.block { return Some(before.index <= after.index); }
        loop {
            work.charge(1, d, after)?;
            let [prev] = body.blocks[after.block.0 as usize].predecessors.as_slice() else { return Some(false) };
            if *prev == before.block { return Some(true); }
            after = At::end(*prev);
        }
    }

    // The setter owns the pointer store, not the later dereference.
    // Translate the captured payload back through the active bindings
    // before looking for a vptr. Callee-local identities cannot be
    // checked for caller-side overwrites.
    fn resume(&self, mut d: Demand, work: &mut Work) -> Option<()> {
        let Some((_, depth, _)) = d.observations[0] else { return work.push(d) };
        // Re-entry does not remember a selected return arm. Replaying a
        // different exit could pair its stamp with this arm's payload.
        if d.depth <= depth || self.bodies[&d.owner].0.exits.len() != 1 { return Some(()); }
        d.depth -= 1;
        let (caller, block) = d.bindings[d.depth].take()?;
        match d.value.base {
            Base::Entry(reg) => {
                let Some(next) = self.apply_call(d, caller, block, reg) else { return Some(()) };
                d = next;
            }
            Base::Static(_) => {
                d.owner = caller;
                d.observe(At::end(block));
            }
            Base::Load(_) | Base::Result(..) => return Some(()),
        }
        if !self.ordered(&d, At::end(block), d.at, work)? { return Some(()); }
        work.push(d)
    }

    fn enter_result(&self, d: Demand, block: BlockId, reg: RegId, work: &mut Work) -> Option<()> {
        if work.check_return {
            work.reached_return = !d.possible_alias_write;
            return Some(());
        }
        if work.exporting && d.possible_alias_write { return Some(()); }
        let call = &self.bodies[&d.owner].0.blocks[block.0 as usize];
        let Some(callee) = call.callee else { return work.stop(d, At::end(block), Blocker::ExternalBoundary) };
        // A rejected forwarding suffix cannot be bypassed by following
        // legacy return coordinates down to the same installed child.
        if d.depth != 0 && d.possible_alias_write && self.links.local.contains_key(&callee) {
            return work.stop(d, At::end(block), Blocker::InterveningCallClobber);
        }
        let Some(&(body, row)) = self.bodies.get(&callee) else {
            if self.linked_stamp(call, Some(reg), d, work)? { return Some(()); }
            return work.stop(d, At::end(block), Blocker::ExternalBoundary);
        };
        if row.local().effects_mode.is_some() || row.transfers().returns_mode.is_some() || row.local().unmodeled_here {
            return work.stop(d, At::end(block), Blocker::ExternalBoundary);
        }
        // A virtual initializer or wrapper suffix rejected by the producer
        // check is not an ordinary direct return. In particular following a
        // constructor result past a failed initializer would revive its old
        // table despite an intervening replacement through another formal.
        if d.count == 1 && !self.links.local.contains_key(&callee) && body.return_paths.iter().any(|path|
            matches!(path.value.base, Base::Result(..)) && path.route.iter().any(|id| body.blocks[id.0 as usize].indirect_call)) {
            return work.stop(d, At::end(block), Blocker::InterveningCallClobber);
        }
        if d.depth >= MAX_CALLS { return work.limit(BudgetKind::CallDepth, &d, At::end(block)); }
        let mut next = d;
        next.bindings[d.depth] = Some((d.owner, block));
        next.depth += 1;
        next.owner = callee;
        next.at = At::end(BlockId(0));
        next.proof.returned = Some(callee);
        next.proof.include((self.premises)(callee));
        // The modeled return may be a precise entry-relative alias even when
        // the local slice could not see through a callee in the wrapper.
        if !work.exporting && !row.machine().effects.guarded && !row.local().unmodeled
            && let Some(origin) = row.transfers().return_origins.iter().find(|r| r.register == reg.0)
            && let [place] = origin.places.as_slice() && place.root == PlaceRoot::EntryRegister
            && place.word == 0 && place.stride == 0
            && let Some(actual) = call.argument(RegId(place.register))
        {
            // The result is the caller's actual, not a fresh object.
            // Restart at the dereference, not the call. Only paths with
            // no later overwrite reach the ordinary call-write probe.
            let Some(value) = place.offset.checked_add(d.value.offset).and_then(|n| actual.shift(n, self.width)) else { return Some(()) };
            if d.count != 0 && !self.ordered(&d, At::end(block), d.at, work)? { return Some(()); }
            work.push(Demand { value: Path { index: d.value.index, ..value }, proof: next.proof, ..d })?;
        } else {
            if d.count != 0 {
                // Only handle direct (depth == 0) static returns; nested
                // forwarding wrappers would lose the outer dereference point.
                if let Some(&(_, _, path)) = body.results.iter().find(|(_, r, p)| *r == reg && matches!(p.base, Base::Static(_))) {
                    if d.depth != 0 { return Some(()); }
                    let mut exits = 0;
                    for &(_, result, other) in &body.results {
                        if result != reg { continue; }
                        if other.base != path.base { return Some(()); }
                        next.proof.include(other.conditions.into());
                        exits += 1;
                    }
                    if exits != body.exits.len() || !self.ordered(&d, At::end(block), d.at, work)? { return Some(()); }
                    let Some(value) = path.shift(d.value.offset, self.width) else { return Some(()) };
                    return work.push(Demand { value: Path { index: d.value.index, ..value }, proof: next.proof, ..d });
                }
                let field = native(i128::from(d.value.offset) + i128::from(d.fields[0]), self.width);
                for &(_, result, path) in &body.results {
                    if result != reg { continue; }
                    if matches!(path.base, Base::Entry(_)) {
                        let field = native(i128::from(path.offset) + i128::from(field), self.width);
                        if self.alias_conflict(call, path.base, field, work)
                            .or_else(|| work.out_of_fuel(&d, At::end(block)))? { return Some(()); }
                    }
                }
                // Return out-writes describe the exit, not the union of
                // earlier effects. Competing caller aliases were checked above.
                if self.postcondition(row, reg, field, true, next, work)? { return Some(()); }
            }
            for &(exit, result, path) in &body.results {
                if reg != result { continue; }
                if let Some(value) = path.shift(d.value.offset, self.width) {
                    let value = Path { index: d.value.index, ..value };
                    work.push(Demand { at: At::end(exit), value, ..next })?;
                }
            }
        }
        Some(())
    }

    // Trace an actual definition, not the may-write that selected a
    // setter. A conditional setter can also return without publishing.
    fn registration_cell(&self, d: &Demand) -> Option<u64> {
        if d.count != 1 { return None; }
        let mut path = d.value.shift(d.fields[0], self.width)?;
        for &binding in d.bindings[..d.depth].iter().rev() {
            let Base::Entry(reg) = path.base else { break };
            let (caller, block) = binding?;
            let call = &self.bodies[&caller].0.blocks[block.0 as usize];
            path = call.argument(reg)?.shift(path.offset, self.width)?;
        }
        if let Base::Static(cell) = path.base && path.index.stride == 0 { Some(cell) } else { None }
    }

    // Only the exact, native-width singleton payload is a stamp. A different
    // payload at the same coordinate still kills the older stamp.
    fn postcondition(&self, row: &PublishedSummary, reg: RegId, offset: i64, returned: bool,
        d: Demand, work: &mut Work) -> Option<bool> {
        // A postcondition on an intermediate pointer does not answer
        // the next load. Follow the actual value through the body.
        if work.exporting || d.count != 1 { return Some(false); }
        if row.machine().effects.guarded || row.local().effects_mode.is_some() || row.local().unmodeled || d.value.index.stride != 0 { return Some(false); }
        let width = self.width.bits();
        for out in row.out_writes() {
            if out.register != reg.0 || returned != out.return_min_bytes.is_some()
                || !self.overlap(offset, out.offset, out.bits) { continue; }
            if out.offset == offset && out.bits == width && !out.big_endian && out.dispatch_table.is_none()
                && out.return_min_bytes.is_none_or(|size| row.machine().declared && u64::try_from(offset).ok()
                    .and_then(|n| n.checked_add(u64::from(width / 8))).is_some_and(|end| end <= size))
                && let Some(value) = &out.value && value.bits == width && value.unsigned.0 == value.unsigned.1 && value.unsigned.0 != 0
            {
                // No synthetic store witness: the postcondition is a function
                // summary, not an instruction in the caller.
                let mut next = d.loaded(Path::new(Base::Static(value.unsigned.0)), None);
                if !returned && let Some(cell) = self.registration_cell(&d) {
                    next.proof.registration = Some(cell);
                    work.publications += 1;
                }
                next.proof.writer = None;
                next.proof.postcondition = true;
                next.proof.returned = Some(row.entry.into());
                next.proof.include((self.premises)(row.entry.into()));
                work.push(next)?;
            }
            return Some(true);
        }
        Some(false)
    }

    fn entry(&self, mut d: Demand, reg: RegId, work: &mut Work) -> Option<()> {
        let initial = work.pending.len();
        if d.depth != 0 {
            d.depth -= 1;
            let (caller, block) = d.bindings[d.depth].take()?;
            if let Some(next) = self.apply_call(d, caller, block, reg) {
                // A returning constructor can supply its own final store,
                // but an unaccounted call precludes inheriting older bytes.
                if d.count != 0 && matches!(next.value.base, Base::Result(..))
                    && self.writes[&d.owner].opaque_constructor(|r| r == reg) {
                    return work.stop(next, At::end(block), Blocker::InterveningCallClobber);
                }
                work.push(next)?;
            } else { work.stop(Demand { owner: caller, ..d }, At::end(block), Blocker::MissingCallerBinding)?; }
            return Some(());
        }
        if work.exporting { return Some(()); }
        if reg == self.this && d.count != 0 && d.value.index.stride == 0 && let Some(anchors) = self.members.get(&d.owner) {
            let Some(anchors) = anchors else { return work.limit(BudgetKind::MemberTables, &d, d.at) };
            let offset = native(i128::from(d.value.offset) + i128::from(d.fields[0]), self.width);
            for &anchor in anchors {
                work.charge(1, &d, d.at)?;
                let mut next = d;
                next.proof.include(anchor.conditions);
                next.proof.member = Some(d.owner);
                if offset == 0 && d.count == 1 {
                    next.proof.ambiguous_writer |= anchor.coalesced;
                    work.push(next.loaded(Path::new(Base::Static(anchor.table)), Some(anchor.writer)))?;
                } else if offset != 0 && d.count > 1 {
                    self.mutations(next, Some(anchor.table), offset, work)?;
                    if next.requires_element() { continue; }
                    next.proof.parent = Some((anchor.table, offset));
                    if let Some(Some(stamps)) = self.anchors.get(&anchor.table) {
                        work.charge(stamps.len(), &d, d.at)?;
                        for &stamp in stamps.iter().filter(|a| a.object.offset == 0) { self.child(next, stamp, offset, work)?; }
                    }
                }
            }
        }
        if let Some(callers) = self.callers.get(&d.owner) {
            work.charge(callers.len(), &d, d.at)?;
            for &(caller, block) in callers {
                if let Some(mut next) = self.apply_call(d, caller, block, reg) {
                    next.proof.caller = Some((caller, block));
                    work.push(next)?;
                }
            }
        }
        if work.pending.len() == initial {
            let reason = if d.requires_element() { Blocker::UnmatchedContainerPublication }
                else if d.count > 1 { Blocker::UnresolvedParentIdentity }
                else { Blocker::MissingCallerBinding };
            work.stop(d, d.at, reason)?;
        }
        Some(())
    }

    fn child(&self, d: Demand, anchor: Anchor, offset: i64, work: &mut Work) -> Option<()> {
        let owner = anchor.writer.owner;
        let body = self.bodies[&owner].0;
        join_conditions(&mut work.conditions, body.frame_conditions.into());
        let mut parent = Demand { owner, value: anchor.object, ..d };
        parent.fields[0] = offset;
        self.initial_children(d, anchor, &parent, work)?;
        #[derive(Clone, Copy)]
        enum Write {
            Store(Writer, Path),
            Call(BlockId, RegId, i64, CodePtrConditions),
        }
        'exit: for &exit in &body.exits {
            let mut id = exit;
            let mut child = None;
            loop {
                let b = work.slice(body, &parent, At::end(id), Walk::Chain)?;
                if b.clobber.is_some() { continue 'exit; }
                for store in b.stores.iter().rev() {
                    work.examine(store);
                    let Some(address) = store.address else {
                        if body.disjoint_local(store, anchor.object.base) { continue; }
                        work.stop_store(parent, id, store)?;
                        continue 'exit;
                    };
                    if address.base != anchor.object.base { continue; }
                    if address.index.stride != 0 { continue 'exit; }
                    let at = At { block: id, index: store.index };
                    if self.overlap(0, address.offset, store.access.width.bits()) {
                        if at != anchor.writer.at { continue 'exit; }
                        let Some(write) = child else { continue 'exit };
                        let mut next = parent;
                        next.at = At::end(exit);
                        next.observations.fill(None);
                        next.observations[1] = Some((owner, next.depth, next.at));
                        match write {
                            Write::Store(writer, value) => work.push(next.loaded(value, Some(writer)))?,
                            Write::Call(block, reg, field, conditions) => {
                                next.proof.include(conditions);
                                self.probe_write(next, block, Base::Entry(reg), field, work)?;
                            }
                        }
                        continue 'exit;
                    }
                    if child.is_none() && self.overlap(offset, address.offset, store.access.width.bits()) {
                        if address.offset == offset && store.access.width == self.width
                            && store.access.endian == Endian::Little && let Some(value) = store.value
                            && let Some(writer) = Writer::new(owner, id, store)
                        {
                            child = Some(Write::Store(writer, value));
                        } else { continue 'exit; }
                    }
                }
                // The deferred child lookup starts at this exit. A join
                // anywhere before reaching the parent stamp would let
                // it choose an arm inconsistent with the parent.
                let [prev] = b.predecessors.as_slice() else {
                    if !b.predecessors.is_empty() {
                        work.stop(parent, At::end(id), Blocker::IncompatibleBranchAlternatives)?;
                    }
                    continue 'exit;
                };
                id = *prev;
                let call = &body.blocks[id.0 as usize];
                if !matches!(self.coordinate(call, anchor.object.base, 0, work)
                    .or_else(|| work.out_of_fuel(&parent, At::end(id)))?, Probe::Clear) {
                    work.stop(parent, At::end(id), Blocker::InterveningCallClobber)?;
                    continue 'exit;
                }
                if child.is_none() && call.callee.is_some() {
                    match self.coordinate(call, anchor.object.base, offset, work)
                        .or_else(|| work.out_of_fuel(&parent, At::end(id)))? {
                        Probe::Clear => {}
                        Probe::One(Base::Entry(reg), field, conditions) => child = Some(Write::Call(id, reg, field, conditions)),
                        Probe::Conflict | Probe::One(..) => continue 'exit,
                    }
                }
            }
        }
        Some(())
    }

    fn preserves_result(&self, call: &Block, demand: &Demand, at: BlockId, offset: i64, work: &mut Work) -> Option<bool> {
        let Some((_, row)) = call.callee.and_then(|a| self.bodies.get(&a)) else { return Some(false) };
        if !row.immutable_barrier() || self.links.retiring.contains(&row.entry.into()) { return Some(false); }
        let exporting = std::mem::replace(&mut work.exporting, true);
        let probe = self.coordinate(call, demand.value.base, offset, work);
        work.exporting = exporting;
        let probe = probe.or_else(|| work.out_of_fuel(demand, At::end(at)))?;
        Some(matches!(probe, Probe::Clear))
    }

    fn read(&self, mut d: Demand, work: &mut Work) -> Option<()> {
        let body = self.bodies[&d.owner].0;
        // If this read dereferences a direct call that returns a fixed static
        // address, normalize to the static cell *before* scanning local stores
        // so caller-side static overwrites (`*q = A; *G = B; v = *q`) are
        // observed in program order alongside alias stores.
        if let Base::Result(block, reg) = d.value.base
            && let Some(callee) = body.blocks[block.0 as usize].callee
            && let Some(&(callee_body, _)) = self.bodies.get(&callee)
            && callee_body.results.iter().any(|(_, r, p)| *r == reg && matches!(p.base, Base::Static(_)))
        {
            return self.enter_result(d, block, reg, work);
        }
        let offset = native(i128::from(d.value.offset) + i128::from(d.fields[0]), self.width);
        #[cfg(test)]
        let offset = if ignoring(Mutant::Field) { d.fields[0] } else { offset };
        if let Base::Static(base) = d.value.base && Span::scalar(offset, self.width.bits()).at(base, self.width).is_none() {
            return work.stop(d, d.at, Blocker::UnknownAddressStore);
        }
        // A setter's entry-relative coordinate can still name a registry
        // cell through its active bindings. Keep the static policy there.
        let cell = self.registration_cell(&d);
        let mode = if cell.is_some() { heap::ProbeMode::Strict } else { heap::ProbeMode::for_base(d.value.base) };
        let mut pending = vec![(d.at, Kills::default(), BTreeSet::<[ir_core::ast::ValueId; 2]>::new())];
        let mut visited = BTreeSet::new();
        let mut fallback = None;
        'path: while let Some((at, mut killed, mut local_defs)) = pending.pop() {
            let b = work.slice(body, &d, at, Walk::Branches)?;
            if !visited.insert((at, killed, local_defs.clone())) {
                if b.predecessors.contains(&at.block) { work.stop(d, at, Blocker::LoopCarriedSummary)?; }
                continue;
            }
            if let Some(index) = b.clobber.filter(|&n| n < at.index) {
                work.stop(d, At { index, ..at }, Blocker::InterveningCallClobber)?;
                continue;
            }
            // The same SSA load in a previous iteration may designate
            // another object. Never search through its defining event.
            let definition = if let Base::Load(point) = d.value.base && point.block == at.block {
                Some(point.index)
            } else { None };
            for store in b.stores_before(at.index).iter().rev() {
                if definition.is_some_and(|index| store.index <= index) { break; }
                work.examine(store);
                // Exported stamps carry no disjointness premise. A caller
                // can pass the same object in distinct argument registers,
                // or a callee can return an alias of a saved argument.
                if body.disjoint_local(store, d.value.base) { continue; }
                if matches!(d.value.base, Base::Result(..)) && store.address.is_none_or(|a| a.base != d.value.base) {
                    d.possible_alias_write = true;
                }
                let Some(address) = store.address else {
                    work.stop_store(d, at.block, store)?;
                    continue 'path;
                };
                if let Base::Static(base) = address.base
                    && Span::scalar(address.offset, store.access.width.bits()).at(base, self.width).is_none() {
                    work.stop(d, At { index: store.index, ..at }, Blocker::UnknownAddressStore)?;
                    continue 'path;
                }
                if mode == heap::ProbeMode::Strict && address.base != d.value.base
                    && matches!(address.base, Base::Load(_) | Base::Result(..)) {
                    work.stop(d, At { index: store.index, ..at }, Blocker::UnknownAddressStore)?;
                    continue 'path;
                }
                let delta = match (d.value.base, address.base) {
                    (Base::Static(cell), Base::Static(other)) => Some(native(i128::from(other) - i128::from(cell), self.width)),
                    (a, b) if a == b => Some(address.offset),
                    _ => None,
                };
                let Some(delta) = delta else {
                    if work.exporting { continue 'path; }
                    continue;
                };
                if address.index.stride != 0 || d.value.index.stride != 0 {
                    // Carry per-path identical SSA indexed address kills across
                    // predecessor chains and CFG joins without strong-updating
                    // distinct elements of the summary family.
                    let point = At { index: store.index, ..at };
                    let identity = body.indexed_addresses.get(&point)
                        .filter(|_| address.index.stride != 0 && store.access.width == self.width
                            && store.access.endian == Endian::Little);
                    if let Some(&id) = identity {
                        if !local_defs.insert(id) { continue; }
                        if local_defs.len() > MAX_ALTERNATIVES { return work.limit(BudgetKind::IndexedStores, &d, point); }
                    }
                    let exact = offset == delta && d.value.index == address.index
                        && identity == body.indexed_addresses.get(&d.at);
                    let Some(hit) = (if exact && killed == Kills::default() { Some(true) }
                        else { killed.match_store((d.value, offset), (address, delta), store.access, self.width, work)
                            .or_else(|| work.out_of_fuel(&d, point))? }) else {
                        work.stop(d, At { index: store.index, ..at }, Blocker::UnresolvedReceiver)?;
                        continue 'path;
                    };
                    // A may-hit on one element cannot establish or preserve
                    // an exported scalar installation.
                    if work.exporting && hit && !exact { continue 'path; }
                    if hit && !d.requires_element()
                        && let Some(value) = store.value && let Some(writer) = Writer::new(d.owner, at.block, store) {
                        if d.count > 1 && !self.ordered(&d, writer.at, d.at, work)? { continue; }
                        let mut next = d.loaded(value, Some(writer));
                        if next.count > 0 && !self.ordered(&d, d.at, next.at, work)? { continue 'path; }
                        next.proof.container = Some((delta, offset));
                        work.push(next)?;
                    }
                    if exact { continue 'path; }
                    continue;
                }
                if !self.overlap(offset, delta, store.access.width.bits()) { continue; }
                #[cfg(test)]
                if store.access.width < self.width && ignoring(Mutant::PartialStore) { continue; }
                if !d.requires_element() && delta == offset && store.access.width == self.width && store.access.endian == Endian::Little
                    && let Some(value) = store.value && let Some(writer) = Writer::new(d.owner, at.block, store)
                {
                    if d.count > 1 && !self.ordered(&d, writer.at, d.at, work)? { continue 'path; }
                    let mut next = d.loaded(value, Some(writer));
                    if let Some(cell) = cell {
                        next.proof.registration = Some(cell);
                        work.publications += 1;
                    }
                    if next.count > 0 && !self.ordered(&d, d.at, next.at, work)? { continue 'path; }
                    work.push(next)?;
                    #[cfg(test)]
                    if ignoring(Mutant::StrongUpdate) { continue; }
                } else { work.stop(d, At { index: store.index, ..at }, Blocker::UnresolvedReceiver)?; }
                continue 'path;
            }
            if definition.is_some() || at.block == BlockId(0) { killed.join(&mut fallback); continue; }
            for &prev in &b.predecessors {
                if matches!(d.value.base, Base::Result(block, _) if block == prev) { killed.join(&mut fallback); continue; }
                if let Base::Result(origin, _) = d.value.base && !d.possible_alias_write {
                    let call = &body.blocks[prev.0 as usize];
                    if call.callee.is_some() || call.indirect_call {
                        // A returned receiver may be an alias of *any* argument.
                        // Preserve the imported/exported stamp only if the
                        // transitively closed writes all bind to disjoint bytes
                        // of this very receiver. Ordinary heap probes also
                        // allow different roots; that is insufficient here.
                        let linked = work.check_return || body.blocks[origin.0 as usize].callee.is_some_and(|c| self.links.stamps.contains_key(&c));
                        d.possible_alias_write = !(work.exporting || linked)
                            || d.value.index.stride != 0
                            || !self.preserves_result(call, &d, prev, offset, work)?;
                    }
                }
                if self.call_write(d, prev, offset, mode, work)? { continue; }
                pending.push((At::end(prev), killed, local_defs.clone()));
            }
        }
        let Some(killed) = fallback else { return Some(()) };
        if killed == Kills::default() { return self.fallback(d, offset, work); }
        // Project only surviving indices. Keep stride even on a singleton:
        // its provenance is still an element family, never a scalar stamp.
        let index = d.value.index;
        for i in 0..=index.last {
            if killed.contains(i) { continue; }
            let Some(mut value) = d.value.shift(i64::from(i) * i64::from(index.stride), self.width) else { continue };
            value.index.last = 0;
            let field = native(i128::from(value.offset) + i128::from(d.fields[0]), self.width);
            self.fallback(Demand { value, ..d }, field, work)?;
        }
        Some(())
    }

    fn fallback(&self, mut d: Demand, offset: i64, work: &mut Work) -> Option<()> {
        let body = self.bodies[&d.owner].0;
        match d.value.base {
            Base::Entry(reg) => self.entry(d, reg, work),
            Base::Result(block, reg) => self.enter_result(d, block, reg, work),
            Base::Load(at) => {
                let &(path, access) = body.reads.get(&at)?;
                if access.endian != Endian::Little { return Some(()); }
                if d.count == 2 { d.element = self.element(&mut d, path, offset); }
                if d.value.index.stride != 0 && !d.requires_element() { return Some(()); }
                d.fields[0] = offset;
                if let Some(next) = d.prepend(0) { work.push(Demand { at, value: path, ..next })?; }
                else { work.stop(d, at, SliceFailure::Budget(BudgetKind::FieldDepth))?; }
                Some(())
            }
            Base::Static(base) => {
                if work.exporting { return Some(()); }
                if d.depth != 0 {
                    d.depth -= 1;
                    let (caller, block) = d.bindings[d.depth].take()?;
                    d.owner = caller;
                    d.observe(At::end(block));
                    return work.push(d);
                }
                let Some(cell) = base.checked_add_signed(offset) else { return Some(()) };
                if d.value.index.stride != 0 { return Some(()); }
                let initial = work.pending.len();
                self.mutations(d, None, cell as i64, work)?;
                if d.requires_element() { return Some(()); }
                if let Some(stores) = self.publications.get(&Object::Root(Root::Static(cell))) {
                    work.charge(stores.len(), &d, d.at)?;
                    for &(writer, value, conditions) in stores {
                        if writer.owner == d.owner { continue; }
                        work.publications += 1;
                        let mut next = d.loaded(value, Some(writer));
                        if next.count == 0 {
                            next.proof.registration = Some(cell);
                            next.publisher.get_or_insert((writer.owner, writer.at));
                        }
                        next.proof.include(conditions);
                        next.owner = writer.owner;
                        next.at = writer.at;
                        next.observations.fill(None);
                        next.bindings.fill(None);
                        next.depth = 0;
                        work.push(next)?;
                    }
                }
                let access = Access { width: self.width, endian: Endian::Little, align: self.width.bits()/8 };
                if let Some((raw, writable)) = callback::initialized_word((Some(self.image), self.initial), base, InitialRead { offset, access }) {
                    d.proof.conditions.initial_data_section |= writable;
                    d.proof.initialized = true;
                    work.push(d.loaded(Path::new(Base::Static(raw)), None))?;
                }
                if initial == work.pending.len() { work.stop(d, d.at, Blocker::MutableRegistrationLookup)?; }
                Some(())
            }
        }
    }

    fn providers(&self, start: Demand, work: &mut Work) -> Option<()> {
        work.push(start)?;
        let mut seen = BTreeSet::new();
        while let Some(mut d) = work.pending.pop() {
            if d.hops > 20 { return work.limit(BudgetKind::ForwardingDepth, &d, d.at); }
            d.hops += 1;
            d.proof.include((self.premises)(d.owner));
            d.proof.include(self.bodies[&d.owner].0.frame_conditions.into());
            d.proof.include(d.value.conditions.into());
            if !seen.insert((d.owner, d.at, d.value.base, d.value.offset, d.value.index, d.fields, d.element,
                d.count, d.bindings, d.observations, (d.proof.conditions, d.proof.container, d.proof.writer,
                    d.proof.linked.map(|l| (l.binding, l.entry, l.stamp)), d.proof.ambiguous_writer,
                    d.proof.initialized, d.proof.attributed(),
                    d.proof.registration, d.publisher, d.possible_alias_write))) { continue; }
            if d.observations[0].is_some() {
                self.resume(d, work)?;
                continue;
            }
            if d.count != 0 { self.read(d, work)?; continue; }
            match d.value.base {
                Base::Static(table) => {
                    if table == 0 || !table.is_multiple_of(u64::from(self.width.bits()/8)) { continue; }
                    // A lookup needs an actual registration path. Filter
                    // before merging: an installation of the same address
                    // is not a substitute for the publication witness.
                    if let Some(offset) = work.lookup {
                        if d.proof.registration.is_none() { continue; }
                        if !self.initial_callback(Demand { hops: d.hops + 1, ..start }, table, offset, work)? { continue; }
                        if let Some((owner, at)) = d.publisher {
                            let mut publisher = Demand::new(owner, at, Path::new(Base::Static(table)));
                            publisher.hops = d.hops + 1;
                            if !self.initial_callback(publisher, table, offset, work)? { continue; }
                        }
                    }
                    d.proof.installation = d.proof.writer.is_some_and(|writer| self.installation(writer, table));
                    work.tables.entry(table).and_modify(|proof| { proof.merge(d.proof); }).or_insert(d.proof);
                    if work.tables.len() > MAX_ALTERNATIVES { return work.limit(BudgetKind::Providers, &d, d.at); }
                }
                Base::Load(at) => {
                    let &(value, access) = self.bodies[&d.owner].0.reads.get(&at)?;
                    if d.value.offset != 0 || access.endian != Endian::Little { continue; }
                    work.push(Demand { value, at, ..d.prepend(0)? })?;
                }
                Base::Entry(reg) => self.entry(d, reg, work)?,
                Base::Result(block, reg) => self.enter_result(d, block, reg, work)?,
            }
        }
        // A shared predecessor may be visited just once for multiple
        // paths. Every candidate must disclose the query's premises.
        for proof in work.tables.values_mut() { proof.include(work.conditions); }
        Some(())
    }

    fn vptr_field(&self, offset: i64) -> bool {
        (0..=65535).contains(&offset) && offset % i64::from(self.width.bits()/8) == 0
    }

    fn installation(&self, writer: Writer, table: u64) -> bool {
        let block = &self.bodies[&writer.owner].0.blocks[writer.at.block.0 as usize];
        let Ok(i) = block.stores.binary_search_by_key(&writer.at.index, |s| s.index) else { return false };
        let store = &block.stores[i];
        let (Some(object), Some(value)) = (store.address, store.value) else { return false };
        self.vptr_field(object.offset) && object.index.stride == 0 && value.base == Base::Static(table)
            && (object.base == Base::Entry(self.this) || matches!(object.base, Base::Result(..)))
            && store.access.width == self.width && store.access.endian == Endian::Little
    }
}

// Subscript masks and zero extensions have at most 256 alternatives.
// Only an exact scalar store kills a prior definition at that offset.
// A join keeps a kill only when every path to the observation has it.
#[derive(Clone, Copy, Default, Eq, Ord, PartialEq, PartialOrd)]
struct Kills([u64; 4]);

impl Kills {
    fn contains(self, i: u16) -> bool {
        self.0[usize::from(i / 64)] & (1 << (i % 64)) != 0
    }

    fn join(self, fallback: &mut Option<Self>) {
        if let Some(old) = fallback {
            for (a, b) in old.0.iter_mut().zip(self.0) { *a &= b; }
        } else { *fallback = Some(self); }
    }

    // Outer None is budget exhaustion, inner None is a partial overwrite.
    fn match_store(&mut self, (read, offset): (Path, i64), (write, delta): (Path, i64),
        access: Access, width: Width, work: &mut Work) -> Option<Option<bool>> {
        let mut hit = false;
        for i in 0..=read.index.last {
            if self.contains(i) { continue; }
            let field = i128::from(offset) + i128::from(i) * i128::from(read.index.stride);
            work.spend(1 + usize::from(write.index.last))?;
            for j in 0..=write.index.last {
                let slot = i128::from(delta) + i128::from(j) * i128::from(write.index.stride);
                let distance = native(slot - field, width);
                if !Span::scalar(0, width.bits()).overlaps(Span::scalar(distance, access.width.bits()), width) { continue; }
                if distance != 0 || access.width != width || access.endian != Endian::Little { return Some(None); }
                if write.index.stride == 0 { self.0[usize::from(i / 64)] |= 1 << (i % 64); }
                hit = true;
            }
        }
        Some(Some(hit))
    }
}

#[derive(Clone, Copy)]
struct Stop {
    blocker: Blocker,
    budget: Option<BudgetKind>,
    owner: Address,
    at: At,
    base: Base,
    field: Option<i64>,
    hops: usize,
}

impl Stop {
    fn new(d: &Demand, at: At, cause: SliceFailure) -> Self {
        let (blocker, budget) = cause.parts();
        Self { blocker, budget, owner: d.owner, at, base: d.value.base, hops: d.hops,
            field: (d.count != 0).then(|| d.value.offset.checked_add(d.fields[0])).flatten() }
    }
}

// A coordinate is another projection of the same callback demand. Keep
// independent refusal axes; never add the same displaced stores again
// just because the walk encountered a second spelling of the cell.
#[derive(Default)]
struct RefusalState {
    scan_incomplete: bool,
    target_set_incomplete: bool,
    site_writer_cap: u32,
}

impl RefusalState {
    fn observe_writers(&mut self, total: usize) {
        self.site_writer_cap = self.site_writer_cap.max(total.saturating_sub(MAX_WRITERS_PER_SITE) as u32);
    }

    fn is_empty(&self) -> bool {
        !self.scan_incomplete && !self.target_set_incomplete && self.site_writer_cap == 0
    }

    fn record(&self, row: &mut IndirectRecord) {
        let e = &mut row.evidence;
        e.scan_incomplete |= self.scan_incomplete;
        e.target_set_incomplete |= self.target_set_incomplete;
        if self.site_writer_cap != 0 {
            e.placement_witnesses_omitted = e.placement_witnesses_omitted.max(self.site_writer_cap);
            row.reason = Some(IndirectReason::SiteWritersCap);
        }
    }
}

struct Work {
    remaining: usize,
    fuel_tag: BudgetKind,
    pending: Vec<Demand>,
    tables: BTreeMap<u64, Evidence>,
    exhausted: Option<Stop>,
    refusals: RefusalState,
    stop: Option<Stop>,
    publications: usize,
    lookup: Option<i64>,
    exporting: bool,
    check_return: bool,
    reached_return: bool,
    installed: Option<crate::InstalledLoad>,
    site_block: Option<BlockId>,
    crossings: Option<Box<preservation::Attempts>>,
    conditions: CodePtrConditions,
}

impl Work {
    fn new(remaining: usize) -> Self {
        Self { remaining, fuel_tag: BudgetKind::Work, pending: Vec::new(), tables: BTreeMap::new(), exhausted: None, stop: None,
            refusals: RefusalState::default(),
            publications: 0, lookup: None, exporting: false, conditions: Default::default(),
            check_return:false, reached_return:false, installed:None,
            site_block:None, crossings:None }
    }

    fn for_site(image_remaining: usize) -> Self {
        let mut work = Self::new(MAX_SITE_WORK.min(image_remaining));
        if image_remaining < MAX_SITE_WORK { work.fuel_tag = BudgetKind::ImageWork; }
        work
    }

    fn fork_attempt(&mut self, remaining: usize) -> Self {
        Self {
            remaining,
            fuel_tag: self.fuel_tag,
            pending: Vec::new(),
            tables: BTreeMap::new(),
            exhausted: None,
            refusals: RefusalState::default(),
            stop: None,
            publications: 0,
            lookup: self.lookup,
            exporting: self.exporting,
            check_return: false,
            reached_return: false,
            installed: None,
            site_block: self.site_block,
            crossings: self.crossings.take(),
            conditions: CodePtrConditions::default(),
        }
    }

    fn reclaim_crossings(&mut self, from: &mut Self) {
        if self.crossings.is_none() {
            self.crossings = from.crossings.take();
        }
    }

    fn merge_failure(&mut self, mut from: Self) {
        self.remaining = from.remaining;
        self.reclaim_crossings(&mut from);
        self.publications += from.publications;
        self.refusals.scan_incomplete |= from.refusals.scan_incomplete;
        self.refusals.target_set_incomplete |= from.refusals.target_set_incomplete;
        self.refusals.site_writer_cap = self.refusals.site_writer_cap.max(from.refusals.site_writer_cap);
        if let Some(new) = from.stop
            && self.stop.is_none_or(|old| old.hops < new.hops)
        {
            self.stop = Some(new);
        }
    }

    // Even skipping a disjoint write uses its address derivation.
    fn examine(&mut self, store: &Store) {
        self.conditions.stack_frame |= store.local.is_some();
        if let Some(addr) = store.address { join_conditions(&mut self.conditions, addr.conditions.into()); }
    }

    // Keep a concrete frontier of the deepest derivation, never a union
    // of premises from incompatible alternatives. First in traversal wins ties.
    fn stop(&mut self, d: Demand, at: At, cause: impl Into<SliceFailure>) -> Option<()> {
        let cause = cause.into();
        // Unlike an unsupported path, a budget refusal cannot be hidden
        // by a deeper frontier or by a successful sibling provider.
        if let SliceFailure::Budget(reason) = cause { return self.limit(reason, &d, at); }
        if self.stop.is_none_or(|old| old.hops < d.hops) {
            self.stop = Some(Stop::new(&d, at, cause));
        }
        Some(())
    }

    fn stop_store(&mut self, demand: Demand, block: BlockId, store: &Store) -> Option<()> {
        let (reason, at) = store.address_loss.unwrap_or((Blocker::UnknownAddressStore.into(), At { block, index: store.index }));
        self.stop(demand, at, reason)
    }

    fn failure(&self, row: &IndirectRecord, query: &Query, limited: bool) -> FlowLoss {
        let mut loss = FlowLoss::new(row, query.start.owner.into(), Blocker::UnresolvedReceiver);
        loss.publications = self.publications;
        // The exhausting demand can differ from both the consumer and the
        // deepest rejected alternative. Never mix those frontiers.
        let frontier = if limited { self.exhausted } else { self.stop };
        if let Some(stop) = frontier {
            loss.blocker = stop.blocker;
            loss.budget = stop.budget;
            loss.owner = stop.owner.into();
            loss.point(stop.at, Some(stop.base));
            loss.field = stop.field;
            if limited && stop.hops == 0 && stop.owner == query.start.owner && stop.at == query.start.at {
                loss.field.get_or_insert(query.offset);
            }
        } else {
            loss.point(query.start.at, Some(query.start.value.base));
            if limited {
                loss.blocker = Blocker::BudgetExhausted;
                loss.budget = Some(self.fuel_tag);
                loss.field = Some(query.offset);
            }
        }
        loss
    }

    fn limit<T>(&mut self, reason: BudgetKind, d: &Demand, at: At) -> Option<T> {
        self.refusals.target_set_incomplete |= reason == BudgetKind::Providers;
        self.refusals.scan_incomplete |= reason != BudgetKind::Providers;
        self.exhausted.get_or_insert_with(|| Stop::new(d, at, SliceFailure::Budget(reason)));
        None
    }

    fn spend(&mut self, n: usize) -> Option<()> {
        self.remaining = self.remaining.saturating_sub(n);
        (self.remaining != 0).then_some(())
    }

    // Inner span probes only know the coordinate. The enclosing demand
    // supplies the caller and observation point if the probe runs out.
    fn out_of_fuel<T>(&mut self, d: &Demand, at: At) -> Option<T> {
        self.limit(self.fuel_tag, d, at)
    }

    fn charge(&mut self, n: usize, d: &Demand, at: At) -> Option<()> {
        self.spend(n).or_else(|| self.out_of_fuel(d, at))
    }

    fn slice<'a>(&mut self, body: &'a Body, d: &Demand, at: At, walk: Walk) -> Option<&'a Block> {
        let block = &body.blocks[at.block.0 as usize];
        self.charge(walk.cost(block), d, at)?;
        Some(block)
    }

    fn push(&mut self, demand: Demand) -> Option<()> {
        self.charge(1, &demand, demand.at)?;
        self.pending.push(demand);
        Some(())
    }
}

#[derive(Clone, Copy)]
struct Query {
    start: Demand,
    offset: i64,
    access: Access,
    dispatch: bool,
    lookup: bool,
}

fn capacity_limit(edges: usize, writers: usize, leaves: usize, site_writers: usize) -> Option<BudgetKind> {
    if edges > MAX_FUNCTION_EDGES { Some(BudgetKind::EdgeCap) }
    else if writers > MAX_WRITERS_PER_FUNCTION { Some(BudgetKind::WriterCap) }
    else if leaves > leaf::MAX_LEAVES { Some(BudgetKind::LeafCap) }
    else if site_writers > MAX_WRITERS_PER_SITE { Some(BudgetKind::SiteWritersCap) }
    else { None }
}

fn admission_limit(row: &IndirectRecord) -> Option<BudgetKind> {
    match row.reason {
        Some(IndirectReason::JoinBudgetCapped) => Some(BudgetKind::JoinWork),
        Some(IndirectReason::TargetBudgetCapped) => Some(BudgetKind::TargetEdgeCap),
        _ if row.evidence.target_set_incomplete => Some(BudgetKind::TargetEdgeCap),
        _ if row.evidence.scan_incomplete => Some(BudgetKind::JoinWork),
        _ if row.evidence.placement_witnesses_omitted != 0 => Some(BudgetKind::SiteWritersCap),
        _ => None,
    }
}

fn admitted(row: &IndirectRecord) -> bool {
    rejection::flow_admission(row).is_resolved()
}

fn site_for<'a>(item: &'a Collected, row: &IndirectRecord) -> Option<&'a IndirectSite> {
    let block = BlockId(row.block?);
    match row.kind {
        SiteKind::ComputedCall | SiteKind::TrampolineCall => item.facts.sites.iter().find(|site| site.block == block),
        SiteKind::IndirectJump => {
            let mut matching = item.discovery.jumps.iter().filter(|jump| jump.block == Some(block) && jump.source == row.source);
            let residual = matching.next()?.residual?;
            if matching.next().is_some() { return None; }
            item.facts.tail_sites.iter().find(|site| site.block == residual)
        }
    }
}

/// Without immutable data the value-flow solver cannot supply candidates.
/// Keep the local origin frontier from the canonical transfer inventory.
/// Location already accounts for load extension and byte order: the word
/// of a sign-extended ABI is narrower than its register.
pub(in crate::whole) fn diagnose_unmapped(joined: &mut Joined, collected: &BTreeMap<Address, Collected>, abi: &Abi<'_>) {
    for (&owner, rows) in &joined.records {
        for row in rows.iter().filter(|row| row.completeness == Completeness::Open).take(crate::flow_loss::MAX_PER_FUNCTION) {
            let origin = collected.get(&owner).and_then(|item| site_for(item, row)).and_then(|s| s.origin.as_ref());
            let mut loss = FlowLoss::new(row, owner.into(), Blocker::UnresolvedReceiver);
            if let Some(tag) = admission_limit(row) {
                loss = FlowLoss::limited(row, owner.into(), tag);
            } else {
                classify_unmapped(&mut loss,origin,row.origin,abi);
            }
            joined.losses.entry(owner).or_default().push(loss);
        }
    }
}

fn classify_unmapped(loss: &mut FlowLoss, origin: Option<&Origin>, kind: crate::SiteOrigin, abi: &Abi<'_>) {
    let width = abi.pointer_displacement.word_width(abi.pointer_width);
    match origin {
        Some(Origin::Field(loc) | Origin::Table { location:loc,.. }) => {
            loss.coordinate = Some(loc.base);
            loss.blocker = if u16::from(loc.bytes) != width.bits()/8 { Blocker::UnsupportedWidth }
                else if matches!(origin,Some(Origin::Table { .. })) { Blocker::UnvalidatedTablePrefix }
                else { Blocker::MutableRegistrationLookup };
            if let Some(b) = loss.block { loss.point(At::end(BlockId(b)),Some(Base::Static(loc.base))); }
        }
        Some(Origin::Slot { offset,access,.. }) => {
            loss.field = Some(*offset);
            loss.blocker = if access.width == width { Blocker::UnvalidatedTablePrefix } else { Blocker::UnsupportedWidth };
        }
        Some(Origin::Parameter(reg)) => {
            loss.blocker = Blocker::MissingCallerBinding;
            loss.receiver = Some(crate::LossReceiver::Entry(reg.0));
        }
        Some(Origin::ParameterTable(table)) => {
            loss.blocker = Blocker::MissingCallerBinding;
            loss.receiver = Some(crate::LossReceiver::Entry(table.register.0));
            loss.field = Some(table.offset);
        }
        _ if kind == crate::SiteOrigin::Table => loss.blocker = Blocker::UnvalidatedTablePrefix,
        _ => {}
    }
}

/// Distinct reasons why `Query::from_site` could not form a demand for an open
/// transfer site. Kept separate from genuine `Blocker::UnresolvedReceiver` so
/// diagnostic censuses never conflate query-construction gaps with flow loss.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum QueryRejection {
    WrongTransferOrExt,
    DispatchBadOffsetOrOpenCall,
    DispatchOriginMismatch,
    NoBlockTarget,
    TargetNotLoad,
    MissingBodyRead,
    NonZeroTargetOffset,
    NonZeroStride,
    WidthMismatch,
    NonLittleEndian,
    OriginShapeMismatch,
    InvalidSlotOffset,
    NoBody,
}

impl QueryRejection {
    const fn label(self) -> &'static str {
        match self {
            Self::WrongTransferOrExt => "wrong_transfer_or_ext",
            Self::DispatchBadOffsetOrOpenCall => "dispatch_bad_offset_or_open_call",
            Self::DispatchOriginMismatch => "dispatch_origin_mismatch",
            Self::NoBlockTarget => "no_block_target",
            Self::TargetNotLoad => "target_not_load",
            Self::MissingBodyRead => "missing_body_read",
            Self::NonZeroTargetOffset => "nonzero_target_offset",
            Self::NonZeroStride => "nonzero_stride",
            Self::WidthMismatch => "width_mismatch",
            Self::NonLittleEndian => "non_little_endian",
            Self::OriginShapeMismatch => "origin_shape_mismatch",
            Self::InvalidSlotOffset => "invalid_slot_offset",
            Self::NoBody => "no_body",
        }
    }
}

#[derive(Default)]
struct FlowCensus {
    path: Option<std::path::PathBuf>,
    open_sites: usize,
    admission_blocked: BTreeMap<String, usize>,
    query_rejected: BTreeMap<String, usize>,
    query_rejected_with_target_loss: BTreeMap<String, usize>,
    budget_limited: BTreeMap<String, usize>,
    budget_with_structural: BTreeMap<String, usize>,
    structural_blocker: BTreeMap<String, usize>,
    table_blocked: BTreeMap<String, usize>,
    capacity_limited: BTreeMap<String, usize>,
    frontiers_dropped_per_fn_cap: usize,
    flow_corroborated: usize,
}

impl FlowCensus {
    fn from_env() -> Self {
        let path = std::env::var_os("IR_FLOW_CENSUS_OUT").map(std::path::PathBuf::from);
        Self { path, ..Self::default() }
    }

    fn enabled(&self) -> bool { self.path.is_some() }

    fn write(mut self) {
        let Some(path) = self.path else { return };
        // Multiple `resolve()` passes (e.g. primary + leaf-vtable pass on PE)
        // share the same sidecar path; merge counts instead of overwriting.
        if let Ok(prev_bytes) = std::fs::read(&path)
            && let Ok(prev) = serde_json::from_slice::<serde_json::Value>(&prev_bytes)
        {
            fn add_str_map(dst: &mut BTreeMap<String, usize>, obj: Option<&serde_json::Map<String, serde_json::Value>>) {
                if let Some(m) = obj {
                    for (k, v) in m {
                        if let Some(n) = v.as_u64() {
                            *dst.entry(k.clone()).or_default() += n as usize;
                        }
                    }
                }
            }
            self.open_sites += prev.get("open_sites").and_then(serde_json::Value::as_u64).unwrap_or(0) as usize;
            self.frontiers_dropped_per_fn_cap += prev.get("frontiers_dropped_per_fn_cap").and_then(serde_json::Value::as_u64).unwrap_or(0) as usize;
            self.flow_corroborated += prev.get("flow_corroborated").and_then(serde_json::Value::as_u64).unwrap_or(0) as usize;
            add_str_map(&mut self.admission_blocked, prev.get("admission_blocked").and_then(serde_json::Value::as_object));
            add_str_map(&mut self.query_rejected_with_target_loss, prev.get("query_rejected_with_target_loss").and_then(serde_json::Value::as_object));
            add_str_map(&mut self.budget_limited, prev.get("budget_limited").and_then(serde_json::Value::as_object));
            add_str_map(&mut self.budget_with_structural, prev.get("budget_with_structural").and_then(serde_json::Value::as_object));
            add_str_map(&mut self.structural_blocker, prev.get("structural_blocker").and_then(serde_json::Value::as_object));
            add_str_map(&mut self.capacity_limited, prev.get("capacity_limited").and_then(serde_json::Value::as_object));
            if let Some(m) = prev.get("query_rejected").and_then(serde_json::Value::as_object) {
                for (k, v) in m {
                    if let Some(n) = v.as_u64() {
                        *self.query_rejected.entry(k.clone()).or_default() += n as usize;
                    }
                }
            }
            if let Some(m) = prev.get("table_blocked").and_then(serde_json::Value::as_object) {
                for (k, v) in m {
                    if let Some(n) = v.as_u64() {
                        *self.table_blocked.entry(k.clone()).or_default() += n as usize;
                    }
                }
            }
        }
        let value = serde_json::json!({
            "open_sites": self.open_sites,
            "admission_blocked": self.admission_blocked,
            "query_rejected": self.query_rejected,
            "query_rejected_with_target_loss": self.query_rejected_with_target_loss,
            "budget_limited": self.budget_limited,
            "budget_with_structural": self.budget_with_structural,
            "structural_blocker": self.structural_blocker,
            "table_blocked": self.table_blocked,
            "capacity_limited": self.capacity_limited,
            "frontiers_dropped_per_fn_cap": self.frontiers_dropped_per_fn_cap,
            "flow_corroborated": self.flow_corroborated,
        });
        if let Ok(bytes) = serde_json::to_vec_pretty(&value) {
            let _ = std::fs::write(path, bytes);
        }
    }
}

impl Query {
    fn diagnose_from_site(
        owner: Address,
        body: &Body,
        site: &IndirectSite,
        width: Width,
        certified: impl Fn(At) -> bool,
    ) -> Result<Self, QueryRejection> {
        if site.transfer != Some(Transfer::Context(owner.context)) || site.extension.is_some() {
            return Err(QueryRejection::WrongTransferOrExt);
        }
        if let Some(read) = body.dispatches.get(&site.block) && certified(read.table) {
            let bytes = u64::from(width.bits() / 8);
            if read.offset < 0 || read.offset as u64 / bytes >= MAX_DISPATCH_WORDS
                || !(read.offset as u64).is_multiple_of(bytes) || read.conditions.open_call_preservation
                || site.conditions.open_call_preservation {
                return Err(QueryRejection::DispatchBadOffsetOrOpenCall);
            }
            match &site.origin {
                Some(Origin::Slot { offset, linked_table: None, access, .. }) if *offset == read.offset && *access == read.access => {}
                None => {}
                _ => return Err(QueryRejection::DispatchOriginMismatch),
            }
            let mut start = Demand::new(owner, read.target, Path::new(Base::Load(read.table)));
            start.proof.include(site.conditions.into());
            start.proof.include(read.conditions.into());
            return Ok(Query { start, offset: read.offset, access: read.access, dispatch: true, lookup: false });
        }
        let target = body.blocks.get(site.block.0 as usize).and_then(|b| b.target)
            .ok_or(QueryRejection::NoBlockTarget)?;
        let Base::Load(at) = target.base else { return Err(QueryRejection::TargetNotLoad) };
        let &(mut value, access) = body.reads.get(&at).ok_or(QueryRejection::MissingBodyRead)?;
        if target.offset != 0 { return Err(QueryRejection::NonZeroTargetOffset); }
        if value.index.stride != 0 { return Err(QueryRejection::NonZeroStride); }
        if access.width != width { return Err(QueryRejection::WidthMismatch); }
        if access.endian != Endian::Little { return Err(QueryRejection::NonLittleEndian); }
        let offset = value.offset;
        let dispatch = match &site.origin {
            Some(Origin::Slot { offset: expected, linked_table: None, access: read, .. })
                if offset == *expected && *read == access => true,
            Some(Origin::ParameterTable(param)) if param.stride == 0 && param.base_extension.is_none()
                && param.offset == offset && param.access == access && value.base == Base::Entry(param.register) => false,
            None if matches!(value.base, Base::Load(p) if body.reads.get(&p)
                .is_some_and(|(path, _)| matches!(path.base, Base::Static(_)))) => false,
            None if matches!(value.base, Base::Load(_)) => true,
            None if matches!(value.base, Base::Result(..)) => false,
            _ => return Err(QueryRejection::OriginShapeMismatch),
        };
        let bytes = u64::from(width.bits()/8);
        if offset < 0 || offset as u64 / bytes >= MAX_DISPATCH_WORDS || !(offset as u64).is_multiple_of(bytes) {
            return Err(QueryRejection::InvalidSlotOffset);
        }
        value.offset = 0;
        let mut start = Demand::new(owner, at, value);
        start.proof.include(site.conditions.into());
        start.proof.include(target.conditions.into());
        Ok(Query { start, offset, access, dispatch, lookup: !dispatch && site.origin.is_none() })
    }

    fn from_site(owner: Address, body: &Body, site: &IndirectSite, width: Width, certified: impl Fn(At) -> bool) -> Option<Self> {
        Self::diagnose_from_site(owner, body, site, width, certified).ok()
    }
}

impl World<'_, '_, '_> {
    fn query(&self, owner: Address, site: &IndirectSite, facts: &fresh::Facts) -> Option<Query> {
        Query::from_site(owner, self.bodies.get(&owner)?.0, site, self.width, |at| facts.certified(owner, at))
    }

    fn diagnose_query(&self, owner: Address, site: &IndirectSite, facts: &fresh::Facts) -> Result<Query, QueryRejection> {
        let Some((body, _)) = self.bodies.get(&owner) else { return Err(QueryRejection::NoBody) };
        Query::diagnose_from_site(owner, body, site, self.width, |at| facts.certified(owner, at))
    }

    // Structural discovery and preservation answer different questions.
    // As in Runs::recover, an installation and matching dispatch shape
    // identify a table even if its value may change before the call. Only
    // recover independently bounded bodies, never edges or site evidence.
    fn structural_leaves(&self, shapes: &BTreeMap<(Address, Base, i64), CodePtrConditions>,
        leaves: &mut BTreeMap<Address, leaf::LeafVtableEntry>, known: &dyn Fn(Address) -> bool, capacity: usize) {
        let Some(loader) = self.loader else { return };
        for (&table, stamps) in &self.anchors {
            let Some(stamps) = stamps else { continue };
            let run = &self.prefixes[&table];
            if run.words.len() < 2 { continue; }
            let local = stamps.iter().find_map(|stamp| {
                let conditions = shapes.get(&(stamp.writer.owner, stamp.object.base, stamp.object.offset))?;
                Some((stamp, conditions))
            });
            let Some((stamp, shape)) = local.or_else(|| {
                let member = run.words.iter().find_map(|&owner| {
                    if matches!(self.members.get(&owner), Some(None)) { return None; }
                    shapes.get(&(owner, Base::Entry(self.this), 0))
                })?;
                Some((stamps.iter().find(|s| s.object.offset == 0)?, member))
            }) else { continue };
            let mut conditions = stamp.conditions;
            join_conditions(&mut conditions, *shape);
            for (index, &target) in run.words.iter().enumerate() {
                if leaves.len() == capacity { return; }
                if known(target) || leaves.contains_key(&target) || target.context != stamp.writer.owner.context { continue; }
                let Some(slot) = table.checked_add(index as u64 * u64::from(self.width.bits()/8)) else { break };
                if (loader.word)(slot) != Some(target) { break; }
                let Some(end) = (loader.leaf_end)(target) else { break };
                let writer = stamp.writer.record(slot, target, conditions);
                leaves.insert(target, leaf::LeafVtableEntry { end, table, writer, method_slots: Vec::new(), method_slots_truncated: false });
            }
        }
    }

    fn static_callback_unwritten(&self, table: u64, offset: i64, proof: &mut Evidence) -> bool {
        let Some(slot) = Span::scalar(offset, self.width.bits()).at(table, self.width) else { return false };
        for summary in self.writes.values() {
            proof.include(summary.conditions);
            let Some(writes) = summary.roots.get(&WriteRoot::Static) else { continue };
            if writes.as_ref().is_none_or(|spans| spans.iter().any(|s| s.overlaps(slot, self.width))) {
                return false;
            }
        }
        true
    }

    fn target(&self, owner: Address, table: u64, query: &Query, proof: &mut Evidence,
        known: &dyn Fn(Address) -> bool) -> Option<(Address, Option<u64>)> {
        let bytes = u64::from(self.width.bits()/8);
        let slot = ir_analysis::codeptr::flow::dispatch_word(table, query.offset, query.access, (self.width.bits(),false))?;
        if let Some(linked) = proof.linked {
            if !query.dispatch || linked.stamp.table != table { return None; }
            let target = Address::from(self.links.tables?.get(&table)?.slot(query.offset)?);
            return (target.context == owner.context).then_some((target, None));
        }
        if query.lookup && proof.registration.is_none() { return None; }
        if !query.dispatch {
            let read = InitialRead { offset: query.offset, access: query.access };
            let (pc, writable) = callback::initialized_word((Some(self.image), self.initial), table, read)?;
            if writable && !self.static_callback_unwritten(table, query.offset, proof) { return None; }
            proof.conditions.initial_data_section |= writable;
            let target = Address { pc, context: owner.context };
            return known(target).then_some((target, None));
        }
        let index = query.offset as u64 / bytes;
        // PE admits only an uninterrupted, relocation-checked run. Neither
        // membership in a truncated suffix nor a raw executable word suffices.
        if let Some(loader) = self.loader {
            let run = self.prefixes.get(&table)?;
            #[cfg(test)]
            if ignoring(Mutant::Prefix) {
                let raw = self.image.read(slot,query.access)?.low_u64();
                return Some((Address {pc:raw,context:owner.context},None));
            }
            if run.words.len() < 2 { return None; }
            let &target = run.words.get(index as usize)?;
            if target.context != owner.context { return None; }
            if known(target) { return Some((target, None)); }
            // A validated prefix may contain bounded leaves for which the
            // original single-hop receiver join lacked a dispatch witness.
            // Demand the actual vptr installation, not a publication of a
            // pointer to the object, a callback array, or a summary alone.
            if !proof.installation || (loader.word)(slot) != Some(target) { return None; }
            return Some((target, Some((loader.leaf_end)(target)?)));
        }
        // Every candidate, including an over-budget one, participates in
        // the family. Only admitted prefixes can supply dispatch words.
        let target = *self.prefixes.get(&table)?.words.get(index as usize)?;
        (target.context == owner.context && known(target)).then_some((target,None))
    }
}

fn immutable_prefix(table: u64, access: Access, abi: &Abi<'_>, image: &ReadOnlyImage<'_>,
    ranges: &[(u64,u64)], bases: Option<&BTreeSet<u64>>, admit: impl Fn(u64,Address)->bool) -> Vec<Address> {
    let end = ranges.partition_point(|&(start,_)| start <= table).checked_sub(1)
        .map(|i| ranges[i].1).filter(|&end| table < end);
    if !ranges.is_empty() && end.is_none() { return Vec::new(); }
    let next = bases.and_then(|b| b.range((std::ops::Bound::Excluded(table),std::ops::Bound::Unbounded)).next().copied());
    let limit = end.into_iter().chain(next).min().map_or(1u128 << abi.pointer_width.bits(),u128::from);
    let step = u64::from(access.width.bits()/8);
    (0..=crate::dispatch::MAX_WORDS).map_while(|slot| {
        let at = table.checked_add(step * slot as u64)?;
        if u128::from(at) + u128::from(step) > limit { return None; }
        let raw = image.read(at,access)?.low_u64();
        let target = abi.code_pointer.decode(raw)?;
        (admit(at,target) && (access.width != abi.pointer_width || target.pc == raw)).then_some(target)
    }).collect()
}

pub(in crate::whole) fn record_layouts(catalog: &mut [JoinedEntry], joined: &mut Joined, abi: &Abi<'_>,
    image: &ReadOnlyImage<'_>, options: &crate::whole::BuildOptions<'_>, indices: &BTreeMap<Address, usize>) {
    let Some(&this) = abi.args.first() else { return };
    let word = abi.pointer_displacement.word_width(abi.pointer_width);
    let step = u64::from(word.bits() / 8);
    let loader = options.layout_loader.or(options.leaf_vtables);
    // Full PE discovery owns admission, including callback rejection and
    // unsupported-body boundaries. The same prefix feeds both row passes.
    let mut prefixes = BTreeMap::<u64, std::borrow::Cow<'_, [Address]>>::new();
    for (&table, run) in &joined.prefixes {
        if run.admitted() { prefixes.insert(table, std::borrow::Cow::Borrowed(&run.words)); }
    }
    for item in &mut *catalog {
        let row = &mut item.analysis;
        let facts = row.joined_mut();
        facts.installations.sort_unstable();
        facts.installations.dedup();
        for installation in &facts.installations {
            let base = installation.stamp.table;
            if let Err(i) = facts.installed_tables.binary_search_by_key(&base, |t| t.base) {
                let targets = joined.prefixes[&base].words.iter().take(crate::dispatch::MAX_WORDS)
                    .copied().map(crate::Pc::from).collect();
                facts.installed_tables.insert(i, crate::DispatchTable { base, bits:word.bits(), big_endian:false, targets });
            }
        }
        facts.fresh_stores.sort_unstable_by_key(crate::FreshStore::key);
        facts.fresh_stores.dedup_by_key(|s| s.key());
        facts.callback_stores.sort_unstable();
        facts.callback_stores.dedup();
        if !row.eligible_receiver(this.0) { continue; }
        let Some(body) = &item.flow else { continue };
        for store in body.blocks.iter().flat_map(|b| &b.stores) {
            let value = store.value.or_else(|| store.pointer_word.map(|word| Path::new(Base::Static(word))));
            let (Some(addr), Some(value), Some(source)) = (store.address, value, store.source) else { continue };
            let Base::Static(table) = value.base else { continue };
            if addr.base != Base::Entry(this) || addr.index.stride != 0 || !(0..=65535).contains(&addr.offset)
                || value.index.stride != 0 || value.offset != 0 || table == 0 || !table.is_multiple_of(step)
                || store.access.width != word { continue; }
            // A PE prefix needs the loader's relocation checks. Else require
            // immutable words naming actual catalog entries.
            if loader.is_some() && !prefixes.contains_key(&table) { continue; }
            if prefixes.len() >= crate::dispatch::MAX_TABLES && !prefixes.contains_key(&table) {
                row.joined_mut().method_slots_truncated = true;
                continue;
            }
            let prefix = prefixes.entry(table).or_insert_with(|| immutable_prefix(table,store.access,abi,image,
                options.data_ranges,options.object_bases,|_,target| indices.contains_key(&target)
                    || joined.leaf_vtables.contains_key(&target)).into());
            if prefix.len() < 2 { continue; }
            // Truncation of this table concerns its omitted *targets*, not
            // the constructor which stores the table's base.
            if row.joined().receiver_stamps.len() == MAX_ALTERNATIVES { row.joined_mut().method_slots_truncated = true; break; }
            let entry = row.entry;
            row.joined_mut().receiver_stamps.push(ir_analysis::codeptr::flow::Stamp {
                register: this.0, returned: false, writer: entry, store: source.into(), table, offset: addr.offset,
                stack_frame: body.frame_conditions.stack_frame || addr.conditions.stack_frame || value.conditions.stack_frame,
                open_call_preservation: body.frame_conditions.open_call_preservation
                    || addr.conditions.open_call_preservation || value.conditions.open_call_preservation,
            });
        }
        row.joined_mut().receiver_stamps.sort_unstable();
        row.joined_mut().receiver_stamps.dedup();
    }
    // Two adjacent table starts may have no intervening null word.
    let mut admitted = BTreeSet::new();
    let mut tables = prefixes.into_iter().peekable();
    while let Some((table, prefix)) = tables.next() {
        let count = tables.peek().map_or(prefix.len(), |(next, _)| ((next - table) / step).min(prefix.len() as u64) as usize);
        let prefix = &prefix[..count];
        if prefix.len() < 2 { continue; }
        admitted.insert(table);
        for (slot, &target) in prefix.iter().enumerate() {
            let (slots, truncated) = if let Some(&i) = indices.get(&target) {
                let row = &mut catalog[i].analysis;
                if row.failure().is_some() { continue; }
                let facts = row.joined_mut();
                (&mut facts.method_slots, &mut facts.method_slots_truncated)
            } else if let Some(leaf) = joined.leaf_vtables.get_mut(&target) {
                (&mut leaf.method_slots, &mut leaf.method_slots_truncated)
            } else { continue };
            if slot < crate::dispatch::MAX_WORDS && slots.len() < crate::MAX_METHOD_SLOTS {
                slots.push((table, slot as u16));
            } else { *truncated = true; }
        }
    }
    // A positive published word is mandatory even if the ordinary
    // receiver inventory was full or lacked the constructor witness.
    // Never use a supplemented inventory for a negative receiver proof.
    for (method,required) in std::mem::take(&mut joined.reserved_slots) {
        let row = &mut catalog[indices[&method]].analysis;
        if required.iter().all(|word| row.joined().method_slots.binary_search(word).is_ok()) { continue; }
        row.joined_mut().method_slots_truncated = true;
        row.joined_mut().method_slots.retain(|word| !required.contains(word));
        row.joined_mut().method_slots.truncate(crate::MAX_METHOD_SLOTS - required.len());
        row.joined_mut().method_slots.extend(required);
        row.joined_mut().method_slots.sort_unstable();
    }
    for item in catalog {
        item.analysis.joined_mut().receiver_stamps.retain(|stamp| admitted.contains(&stamp.table));
    }
}

// Each live epoch walks only unique predecessors. Visit these chains
// producer-first without changing the block-sorted archive or retrying any
// demand. A cycle cannot supply a binding beyond a repeated predecessor.
fn epoch_order(body: &Body, rows: &[IndirectRecord]) -> Option<Vec<usize>> {
    if rows.len() < 2 || !body.blocks.iter().enumerate().any(|(i,b)|
        matches!(b.predecessors.as_slice(), [p] if p.0 as usize > i)) { return None; }
    let mut rank = vec![0;body.blocks.len()];
    let mut chain = Vec::new();
    let mut next = 1;
    for start in 0..body.blocks.len() {
        let mut i = start;
        while rank[i] == 0 {
            rank[i] = usize::MAX;
            chain.push(i);
            let [prev] = body.blocks[i].predecessors.as_slice() else { break };
            i = prev.0 as usize;
        }
        while let Some(i) = chain.pop() {
            rank[i] = next;
            next += 1;
        }
    }
    let mut order: Vec<_> = (0..rows.len()).collect();
    order.sort_unstable_by_key(|&i| (rows[i].block.and_then(|b| rank.get(b as usize)).copied(),i));
    Some(order)
}

#[allow(clippy::too_many_arguments)]
pub(in crate::whole) fn resolve(catalog: &[JoinedEntry], collected: &BTreeMap<Address, Collected>,
    joined: &mut Joined, abi: &Abi<'_>, image: &ReadOnlyImage<'_>, initial: Option<&ReadOnlyImage<'_>>,
    loader: Option<leaf::LeafVtables<'_>>, premises: &dyn Fn(Address) -> CodePtrConditions,
    mut transport: Transport<'_>) {
    let Some(&this) = abi.args.first() else { return };
    // A later unsupported terminator is not on the backwards slice of
    // an earlier call. Never export stores or returns from such a body.
    let bodies = catalog.iter().filter(|item| item.analysis.failure().is_none())
        .filter_map(|item| Some((Address::from(item.analysis.entry), (item.flow.as_ref()?, &item.analysis)))).collect();
    let rejected: BTreeMap<_, _> = catalog.iter().filter(|item| item.flow.is_none() && item.flow_rejection != FlowRejection::NoBody)
        .map(|item| (Address::from(item.analysis.entry), item.flow_rejection)).collect();
    let tables: BTreeSet<_> = collected.values().flat_map(|item| item.facts.table_stores.iter().map(|&(_, table)| table)).collect();
    if loader.is_none() && abi.pointer_displacement.word_width(abi.pointer_width) == abi.pointer_width
        && matches!(crate::dispatch::checked_word_format(abi), Some((_, false))) {
        let bytes = abi.pointer_width.bits()/8;
        let access = Access {width:abi.pointer_width,endian:Endian::Little,align:bytes};
        for &table in tables.iter().take(crate::dispatch::MAX_TABLES) {
            if !table.is_multiple_of(u64::from(bytes)) { continue; }
            let mut words = immutable_prefix(table,access,abi,image,transport.data_ranges,transport.object_bases,
                |slot,target| (slot == table || !tables.contains(&slot)) && collected.contains_key(&target));
            words.truncate(crate::dispatch::MAX_WORDS);
            if words.len() >= 2 { joined.prefixes.insert(table,leaf::Run::immutable(words)); }
        }
    }
    let mut world = World { bodies, callers: BTreeMap::new(), members: BTreeMap::new(), publications: BTreeMap::new(),
        anchors: BTreeMap::new(), rebound: BTreeSet::new(), heap: heap::Heap::default(),
        writes: BTreeMap::new(), links: transport.links,
        prefixes: &joined.prefixes,
        tables, image, initial, loader, premises, this, args:abi.args, width: abi.pointer_width };
    world.index(catalog, joined.membership_incomplete, &joined.omitted_members);
    world.producers(abi);
    let registry = if transport.all_image_roots && joined.leaf_vtables.is_empty() {
        registry::Registry::build(&world, catalog, collected, abi)
    } else { registry::Registry::default() };
    for (&owner, &(body, _)) in &world.bodies {
        for &(id, reg, region) in &body.bounded {
            let Some(callee) = body.blocks[id.0 as usize].callee else { continue };
            joined.leaf_relays.entry(owner).or_default().push(format!(
                "bounded-stack-access bb{} callee={:#x} r{} [{},{})", id.0, callee.pc, reg.0, region.start(), region.end()));
        }
    }
    let known = |a| collected.contains_key(&a) || joined.leaf_vtables.contains_key(&a);
    // Keep the original admission set frozen for every demand. A new
    // structural root cannot provide evidence for another demand.
    let trampolines = transport.evaluations.filter(|_| collected.values().any(|c| {
        c.facts.sites.iter().any(|s| matches!(s.transfer, Some(Transfer::Trampoline(_))) && matches!(s.origin, Some(Origin::Field(_))))
    }));
    let observed = if transport.all_image_roots || trampolines.is_some() {
        writers::Observed::build(&world, abi, &known, &transport.excluded_copies)
    } else { Default::default() };
    let mut leaves = BTreeMap::new();
    let mut shapes = BTreeMap::new();
    let mut remaining = MAX_IMAGE_WORK;
    let mut census = FlowCensus::from_env();
    let census_enabled = census.enabled();
    let inventory = TransferInventory::from_records(&joined.records, |row| row.targets.is_empty() && admitted(row)).ok();
    let profile = &mut joined.profile;
    for (&owner, rows) in &mut joined.records {
        let Some(item) = collected.get(&owner) else { continue };
        let mut edges = rows.iter().map(|r| r.targets.len()).sum::<usize>();
        let mut writers = rows.iter().map(|r| r.evidence.writers.len()).sum::<usize>();
        let mut proofs = BTreeMap::new();
        let mut registries = BTreeMap::new();
        let mut losses = crate::flow_loss::MAX_PER_FUNCTION;
        // A different base is not a disjointness proof. Only a pinned
        // observation on the crossed call itself can supply its word.
        let mut indices = BTreeMap::new();
        if transport.observed_vptr_stability.is_some() {
            indices.extend(rows.iter().enumerate().filter(|(_,r)| r.kind == SiteKind::ComputedCall)
                .filter_map(|(i,row)| Some((BlockId(row.block?),i))));
        }
        let order = transport.observed_vptr_stability.and_then(|_| epoch_order(world.bodies.get(&owner)?.0,rows));
        for n in 0..rows.len() {
            let i = order.as_ref().map_or(n,|o| o[n]);
            let row = &mut rows[i];
            match rejection::flow_admission(row) {
                ResolverResult::Inapplicable => continue,
                ResolverResult::Blocked(tag) => {
                    // A join refusal precludes providers, not classification of
                    // an otherwise unclassified double load. Keep it visible
                    // even if the diagnostic inventory is already full.
                    if row.completeness == Completeness::Open && row.evidence.slot.is_none()
                        && let Some(site) = site_for(item, row)
                        && let Some(query) = world.query(owner, site, &transport.facts) && query.dispatch {
                        row.evidence.slot = Some(crate::DispatchSlot { offset: query.offset, vptr: None });
                    }
                    if row.completeness == Completeness::Open && losses != 0 {
                        losses -= 1;
                        joined.losses.entry(owner).or_default().push(FlowLoss::limited(row, owner.into(), tag));
                    } else if row.completeness == Completeness::Open && census.enabled() {
                        census.frontiers_dropped_per_fn_cap += 1;
                    }
                    if row.completeness == Completeness::Open && census.enabled() {
                        census.open_sites += 1;
                        *census.admission_blocked.entry(tag.to_string()).or_default() += 1;
                    }
                    continue;
                }
                ResolverResult::Resolved(()) => {}
            }
            let site = site_for(item, row);
            let phase1_scan_incomplete = std::mem::replace(&mut row.evidence.scan_incomplete, false);
            let mut dropped_for_fn = 0usize;
            'site: {
            // A shape says nothing about how a direct veneer consumes the
            // word. Only the trampoline path can certify that transfer.
            if row.kind != SiteKind::TrampolineCall && row.completeness == Completeness::Corroborated && row.writer_uses_shape_offset()
                && row.evidence.full_writer_inventory()
                && row.targets.iter().all(|t| row.evidence.writers.iter().any(|w| w.target == *t))
                && row.evidence.writers.iter().all(|w| w.parameter.is_none())
                && !row.evidence.writers.is_empty() && row.targets.len() <= MAX_ALTERNATIVES
                && row.evidence.writers.iter().all(|w| w.base == row.evidence.writers[0].base)
                && let Some(site) = site
                && let Some(reader) = item.callbacks.shape(site.block,None,row.evidence.writers[0].base as i64)
                && let Some(sources) = row.evidence.writers.iter().map(|w| {
                    let s = collected.get(&w.function.into())?.callbacks.shape(BlockId(w.block),Some(w.instruction),w.base as i64)?;
                    reader.matches(&s).then_some(s)
                }).collect::<Option<Vec<_>>>() {
                row.evidence.writer_accounting = Some(crate::WriterAccounting {
                    field: crate::FieldKey { base: crate::FieldBase::Object(owner.into()), byte_offset: row.evidence.writers[0].base as i64 },
                    coverage: crate::WriterCoverage::OpaqueOrExternal, installation: None,
                });
                proofs.insert(i,(crate::ownership::CallbackBasis::Shape { reader,writers:sources },Vec::new()));
            }
            let pair = || {
                let site = site?;
                if site.transfer != Some(Transfer::Context(owner.context)) || site.extension.is_some() { return None; }
                pairs::pair(world.bodies.get(&owner)?.0, site.block, abi)
            };
            let pair = pair().filter(|pair| !matches!(pair.source, crate::PairSource::Registers { table, .. }
                if row.evidence.parameter_table.is_some_and(|p| p.register != table || p.offset != pair.slot)));
            if row.completeness == Completeness::Corroborated && let Some(pair) = pair
                && row.evidence.slot.map(|s| s.offset).or_else(|| row.evidence.parameter_table.map(|p| p.offset)) == Some(pair.slot) {
                let prior = row.evidence.conditions.abi();
                join_conditions(&mut row.evidence.conditions, pair.conditions.into());
                profile.abi_conditional += usize::from(!prior && row.evidence.conditions.abi());
                row.evidence.fat_pointer = Some(pair);
            }
            let mut refused = RefusalState::default();
            if row.completeness == Completeness::Corroborated {
                // The syntactic field join sees literal stores but not copies
                // or selects. Merge the exact same cell's positive witnesses;
                // neither producer can close the mutable registry by itself.
                if transport.all_image_roots && row.origin == crate::SiteOrigin::Field && row.evidence.writer_accounting.is_none()
                    && let Some(source) = row.source
                    && let Some(site) = site
                    && let Some((cell, accounting, conditions, crate::ownership::CallbackBasis::Grounded { reader,writers:paths }))
                        = observed.lookup(&world, owner, site, &mut refused)
                    && let crate::FieldBase::GlobalBase(base) = accounting.field.base
                    && row.location == Some(base)
                    && row.evidence.writers.iter().all(|w| w.base == base && w.stride == 0 && w.count == Some(1))
                    && row.targets.iter().all(|&t| row.evidence.writers.iter().any(|w| w.target == t)
                        || cell.targets.contains_key(&t.into())) {
                    let extra_targets = cell.targets.keys().filter(|&&t| !row.targets.contains(&t.into())).count();
                    let same = |a: &FieldWriter, b: &FieldWriter| (a.function,a.block,a.instruction,a.target,a.parameter)
                        == (b.function,b.block,b.instruction,b.target,b.parameter);
                    let extra_writers = cell.writers.iter().filter(|w| !row.evidence.writers.iter().any(|old| same(old,w))).count();
                    // Accounting is all-or-nothing. Refusal here does not
                    // publish a truncated accounting proof or drop a prefix
                    // of the independent positive evidence already present.
                    refused.target_set_incomplete |= row.targets.len() + extra_targets > MAX_ALTERNATIVES
                        || edges + extra_targets > MAX_FUNCTION_EDGES;
                    refused.scan_incomplete |= writers + extra_writers > MAX_WRITERS_PER_FUNCTION;
                    refused.observe_writers(row.evidence.writers.len() + extra_writers);
                    refused.record(row);
                    if !row.evidence.full_writer_inventory() { break 'site; }
                    if !observed.admit_leaves(cell,&mut leaves,leaf::MAX_LEAVES.saturating_sub(joined.leaf_vtables.len())) {
                        row.evidence.scan_incomplete = true;
                        break 'site;
                    }
                    let before = row.evidence.conditions.abi();
                    join_conditions(&mut row.evidence.conditions, conditions);
                    for &w in &cell.writers {
                        if let Some(old) = row.evidence.writers.iter_mut().find(|old| same(old,&w)) {
                            join_conditions(&mut old.conditions, w.conditions);
                            old.source = old.source.or(w.source);
                        } else { row.evidence.writers.push(w); }
                    }
                    let kind = if row.evidence.conditions.abi() { EdgeKind::IndirectAbi } else { EdgeKind::IndirectField };
                    for &target in cell.targets.keys() {
                        if row.targets.contains(&target.into()) { continue; }
                        row.targets.push(target.into());
                        joined.edges.entry(owner).or_default().push(CallEdge { target: target.into(), kind,
                            source, reads: None, location: row.location, args: Vec::new() });
                        joined.targets.insert(target);
                    }
                    row.targets.sort_unstable();
                    row.evidence.writer_accounting = Some(accounting);
                    row.evidence.derivation = Some(crate::TargetDerivation::All);
                    row.reason = Some(IndirectReason::ObservedMutableCallbackWriters);
                    let paths = row.evidence.writers.iter().map(|w| {
                        cell.writers.iter().position(|old| same(old,w)).map_or_else(|| crate::ownership::Grounding {
                            cursor:Path::new(Base::Static(base)).into(),lane:0,steps:Vec::new(),
                        }, |n| paths[n].clone())
                    }).collect();
                    proofs.insert(i,(crate::ownership::CallbackBasis::Grounded { reader,writers:paths },cell.actuals.clone()));
                    writers += extra_writers;
                    edges += extra_targets;
                    profile.edges += extra_targets;
                    profile.writer_witnesses += extra_writers;
                    profile.flow_sites += 1;
            if census.enabled() { census.flow_corroborated += 1; }
                    profile.abi_conditional += usize::from(!before && row.evidence.conditions.abi());
                } else { refused.record(row); }
                break 'site;
            }
            let origin = row.origin;
            let mut record = |mut loss: FlowLoss| {
                if losses == 0 {
                    if census_enabled { dropped_for_fn += 1; }
                    return;
                }
                losses -= 1;
                if let Some(id) = loss.at_block && let Some((body, _)) = world.bodies.get(&loss.owner.into())
                    && let Some(block) = body.blocks.get(id as usize) {
                    if let Some(i) = loss.instruction {
                        let point = At { block: BlockId(id), index: i };
                        if let Some(&(source, region)) = body.partial_writes.get(&point) {
                            loss.store = source.map(Into::into);
                            loss.stack_interval = Some((region.start(), region.end()));
                        } else if let Ok(n) = block.stores.binary_search_by_key(&i, |store| store.index) {
                            let store = &block.stores[n];
                            loss.store = store.source.map(Into::into);
                            loss.stack_interval = store.local.map(|r| (r.start(), r.end()));
                        }
                        if matches!(loss.blocker, Blocker::UnknownStackExtent | Blocker::StackEscapeVeto | Blocker::UnknownAddressStore)
                            && let Some(detail) = body.stack_rejections.get(&point) && let Some(block) = loss.block {
                            loss.stack_interval = detail.interval.map(|r| (r.start(), r.end())).or(loss.stack_interval);
                            let mut line = format!("stack-reject bb{block} {} at=bb{id}:{i}", detail.reason);
                            if let Some(pc) = detail.seed { line.push_str(&format!(" seed={:#x}", pc.pc)); }
                            joined.leaf_relays.entry(owner).or_default().push(line);
                        }
                    } else { loss.callee = block.callee.map(Into::into); }
                    if let Some(reason) = body.stack_recovery_failure && let Some(site) = loss.block {
                        joined.leaf_relays.entry(owner).or_default().push(format!("stack-reject bb{site} {reason} owner={}", loss.owner));
                    }
                }
                if let (Some(id), Some(site)) = (loss.block, site) && let Some(&(body, _)) = world.bodies.get(&owner)
                    && let Some(read) = body.dispatches.get(&site.block) {
                    let receiver = body.reads.get(&read.table).map(|p| &p.0).or_else(|| body.conditional.get(&read.table));
                    if let Some(Base::Result(birth, reg)) = receiver.map(|p| p.base) && abi.results.first() == Some(&reg)
                        && let Some(callee) = body.blocks[birth.0 as usize].callee && !transport.facts.certified(owner, read.table) {
                        // A callee's failed generation explains this demand only
                        // when its returned value actually came from that call.
                        let rejected = &transport.facts.rejections;
                        let detail = rejected.get(&(owner, birth)).or_else(|| {
                            let producer = world.bodies.get(&callee)?.0;
                            let def = rejection::candidate(producer)?;
                            rejected.get(&(callee, def.block))
                        });
                        if let Some(detail) = detail {
                            joined.leaf_relays.entry(owner).or_default().push(format!("factory-reject bb{id} {detail}"));
                        } else if transport.sources.is_some_and(|s| s.contains_key(&callee))
                            && transport.imports.and_then(|i| i.get(&callee)).is_none_or(|(s, _)| s.flow.is_none()) {
                            joined.leaf_relays.entry(owner).or_default().push(format!("factory-reject bb{id} linked no_export_summary callee={:#x}", callee.pc));
                        }
                    }
                }
                if image.is_empty() && loss.budget.is_none() && loss.owner == owner.into() {
                    classify_unmapped(&mut loss,site.and_then(|s| s.origin.as_ref()),origin,abi);
                }
                joined.losses.entry(owner).or_default().push(loss);
            };
            if transport.all_image_roots && let Some(site) = site && let Some(source) = row.source && row.targets.is_empty()
                && let Some(Origin::Parameter(reg)) = site.origin
                && let Some((targets, conditions, actuals)) = world.forwarded_callback(owner, site, abi, &known, &mut remaining, &mut row.evidence) {
                if edges + targets.len() > MAX_FUNCTION_EDGES {
                    row.evidence.target_set_incomplete = true;
                    if census_enabled {
                        census.open_sites += 1;
                        *census.capacity_limited.entry(BudgetKind::EdgeCap.to_string()).or_default() += 1;
                    }
                    record(FlowLoss::limited(row, owner.into(), BudgetKind::EdgeCap));
                    break 'site;
                }
                let before = row.evidence.conditions.abi();
                join_conditions(&mut row.evidence.conditions, conditions);
                row.reason = Some(IndirectReason::CallbackForwardedByKnownCallers);
                row.completeness = Completeness::Corroborated;
                let kind = if row.evidence.conditions.abi() { EdgeKind::IndirectAbi } else { EdgeKind::IndirectParam };
                edges += targets.len();
                profile.edges += targets.len();
                profile.flow_sites += 1;
            if census.enabled() { census.flow_corroborated += 1; }
                profile.abi_conditional += usize::from(!before && row.evidence.conditions.abi());
                for target in targets {
                    row.targets.push(target.into());
                    joined.edges.entry(owner).or_default().push(CallEdge { target: target.into(), kind,
                        source, reads: None, location: None, args: Vec::new() });
                    joined.targets.insert(target);
                }
                proofs.insert(i,(crate::ownership::CallbackBasis::Forwarded(reg.0),actuals));
                joined.uncorroborated.remove(&(owner, site.block));
                profile.uncorroborated = joined.uncorroborated.len();
                profile.partial += 1;
                profile.open -= 1;
                break 'site;
            }
            if let Some(site) = site && let Some(source) = row.source && row.targets.is_empty()
                && let Some((cell, accounting, conditions,basis)) = registry.lookup(owner, site).and_then(|cell| Some((cell, crate::WriterAccounting {
                    field: crate::FieldKey { base: crate::FieldBase::GlobalBase(row.location?), byte_offset: 0 },
                    coverage: crate::WriterCoverage::ClosedImageObserved { initializer: cell.initializer }, installation: None,
                }, cell.conditions,None))).or_else(|| {
                    if matches!(site.transfer, Some(Transfer::Trampoline(_))) {
                        observed.trampoline(&world, owner, site, (source, item.callbacks.initial_alignment(site.block)?), trampolines?, &mut refused)
                    } else if transport.all_image_roots {
                        observed.lookup(&world, owner, site, &mut refused)
                    } else { None }.map(|(c,a,p,b)| (c,a,p,Some(b)))
                }) {
                let edge_cap = edges + cell.targets.len() > MAX_FUNCTION_EDGES;
                let writer_cap = writers + cell.writers.len() > MAX_WRITERS_PER_FUNCTION;
                row.evidence.scan_incomplete |= writer_cap;
                row.evidence.target_set_incomplete |= edge_cap;
                if edge_cap || writer_cap {
                    let cap = if edge_cap { BudgetKind::EdgeCap } else { BudgetKind::WriterCap };
                    if census_enabled {
                        census.open_sites += 1;
                        *census.capacity_limited.entry(cap.to_string()).or_default() += 1;
                    }
                    record(FlowLoss::limited(row, owner.into(), cap));
                    break 'site;
                }
                if !observed.admit_leaves(cell,&mut leaves,leaf::MAX_LEAVES.saturating_sub(joined.leaf_vtables.len())) {
                    row.evidence.scan_incomplete = true;
                    if census_enabled {
                        census.open_sites += 1;
                        *census.capacity_limited.entry(BudgetKind::LeafCap.to_string()).or_default() += 1;
                    }
                    record(FlowLoss::limited(row, owner.into(), BudgetKind::LeafCap));
                    break 'site;
                }
                let before = row.evidence.conditions.abi();
                join_conditions(&mut row.evidence.conditions, conditions);
                row.reason = Some(match accounting.coverage {
                    crate::WriterCoverage::ClosedImageObserved { initializer } => {
                        registries.insert(i,crate::ownership::RegistryCheck {
                            block: site.block.0, source, cell: row.location.expect("registry cell"), initializer,
                            writers: cell.writers.clone(),
                        });
                        IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride
                    }
                    crate::WriterCoverage::OpaqueOrExternal => IndirectReason::ObservedMutableCallbackWriters,
                });
                row.evidence.writer_accounting = Some(accounting);
                // The syntactic slot search failed. These stores write a
                // callback field directly; they are not vptr installations.
                row.evidence.slot = None;
                row.completeness = Completeness::Corroborated;
                // Matching uses the physical cell. Public evidence always
                // uses the reader's field coordinates, including each lane.
                let base = match accounting.field.base {
                    crate::FieldBase::GlobalBase(base) => base,
                    crate::FieldBase::Object(_) | crate::FieldBase::Vtable(_) => accounting.field.byte_offset as u64,
                };
                row.evidence.writers.extend(cell.writers.iter().map(|w| FieldWriter { base,..*w }));
                row.evidence.derivation = Some(crate::TargetDerivation::All);
                let kind = if row.evidence.conditions.abi() { EdgeKind::IndirectAbi } else { EdgeKind::IndirectField };
                for (&target, &initial_only) in &cell.targets {
                    row.targets.push(target.into());
                    let kind = joined_edge_kind(kind, initial_only, false);
                    joined.edges.entry(owner).or_default().push(CallEdge { target: target.into(), kind,
                        source, reads: None, location: row.location, args: Vec::new() });
                    joined.targets.insert(target);
                }
                if let Some(basis) = basis { proofs.insert(i,(basis,cell.actuals.clone())); }
                writers += cell.writers.len();
                edges += cell.targets.len();
                profile.edges += cell.targets.len();
                profile.writer_witnesses += cell.writers.len();
                profile.flow_sites += 1;
            if census.enabled() { census.flow_corroborated += 1; }
                profile.abi_conditional += usize::from(!before && row.evidence.conditions.abi());
                joined.uncorroborated.remove(&(owner, site.block));
                profile.uncorroborated = joined.uncorroborated.len();
                profile.partial += 1;
                profile.open -= 1;
                break 'site;
            }
            refused.record(row);
            // An initial import thunk is an observation, not an assertion
            // that a registration survives. Keep the closed registry and
            // every catalog-based admission predicate independent of it.
            if let (Some(resolve), Some(data), Some(site), Some(source)) = (transport.initial_thunk, initial, site, row.source)
                && row.targets.is_empty()
                && site.transfer == Some(Transfer::Context(owner.context)) && site.extension.is_none()
                && let Some(Origin::Field(loc)) = site.origin
                && loc.stride == 0 && loc.bytes == 8 && !loc.big_endian
                && let Some(align) = item.callbacks.initial_alignment(site.block)
                && let Some(value) = data.read(loc.base, Access { width: Width::B64, endian: Endian::Little, align })
                && value.low_u64() != 0
                && let Some(target) = resolve(Address { context: owner.context, pc: value.low_u64() }) {
                if edges >= MAX_FUNCTION_EDGES {
                    row.evidence.target_set_incomplete = true;
                    record(FlowLoss::limited(row, owner.into(), BudgetKind::EdgeCap));
                    break 'site;
                }
                row.evidence.conditions.initial_data_section = true;
                row.evidence.derivation = Some(crate::TargetDerivation::All);
                if row.evidence.placement_witnesses_omitted == 0 {
                    row.reason = Some(IndirectReason::InitialDataImportThunkMutableCallback);
                }
                row.completeness = Completeness::Corroborated;
                row.targets.push(target.into());
                joined.edges.entry(owner).or_default().push(CallEdge { target: target.into(), kind: EdgeKind::IndirectInitialData,
                    source, reads: None, location: row.location, args: Vec::new() });
                joined.targets.insert(target);
                joined.uncorroborated.remove(&(owner, site.block));
                profile.uncorroborated = joined.uncorroborated.len();
                edges += 1;
                profile.edges += 1;
                profile.flow_sites += 1;
            if census.enabled() { census.flow_corroborated += 1; }
                profile.partial += 1;
                profile.open -= 1;
                break 'site;
            }
            let query_diag = site.map(|s| world.diagnose_query(owner, s, &transport.facts));
            let query = match query_diag {
                Some(Ok(q)) => Some(q),
                _ => site.and_then(|s| pairs::query(owner, world.bodies.get(&owner)?.0, s, pair?)),
            };
            let (Some(source), Some(site), Some(mut query)) = (row.source, site, query)
                else {
                    if census.enabled() {
                        census.open_sites += 1;
                        let reason = match query_diag {
                            Some(Err(r)) => r.label(),
                            None => "no_site",
                            Some(Ok(_)) => "missing_source",
                        };
                        *census.query_rejected.entry(reason.to_owned()).or_default() += 1;
                        if let Some(site) = site
                            && let Some(block) = world.bodies.get(&owner).and_then(|b| b.0.blocks.get(site.block.0 as usize))
                            && let Some((tl, _)) = block.target_loss
                        {
                            let (b, bg) = tl.parts();
                            let k = match bg {
                                Some(bg) => format!("{b:?}/{bg}"),
                                None => format!("{b:?}"),
                            };
                            *census.query_rejected_with_target_loss.entry(k).or_default() += 1;
                        }
                    }
                    row.evidence.scan_incomplete |= phase1_scan_incomplete;
                    if let Some(tag) = admission_limit(row) {
                        record(FlowLoss::limited(row, owner.into(), tag));
                        break 'site;
                    }
                    let mut loss = FlowLoss::new(row, owner.into(), Blocker::UnresolvedReceiver);
                    if let Some(site) = site {
                        if let Some(block) = world.bodies.get(&owner).and_then(|b| b.0.blocks.get(site.block.0 as usize)) {
                            let (reason, at) = block.target_loss.unwrap_or_else(|| {
                                let reason = match site.origin {
                                    Some(Origin::Field(_) | Origin::ParameterTable(_)) => Blocker::MutableRegistrationLookup,
                                    Some(Origin::Parameter(_)) => Blocker::MissingCallerBinding,
                                    _ => Blocker::UnresolvedReceiver,
                                };
                                (reason.into(), At::end(site.block))
                            });
                            let (blocker, budget) = reason.parts();
                            loss.blocker = blocker;
                            loss.budget = budget;
                            loss.point(at, block.target.map(|t| t.base));
                        } else {
                            match rejected.get(&owner).copied() {
                                Some(FlowRejection::Reentered) => loss.blocker = Blocker::Reentered,
                                Some(FlowRejection::UnsupportedWidth) => loss.blocker = Blocker::UnsupportedWidth,
                                Some(FlowRejection::NoBody) | None => loss.blocker = Blocker::NoBody,
                                Some(FlowRejection::BlocksLimit) => loss = FlowLoss::limited(row, owner.into(), BudgetKind::BlocksLimit),
                            }
                        }
                    }
                    row.evidence.scan_incomplete |= loss.budget.is_some();
                    record(loss);
                    break 'site;
                };
            if !row.targets.is_empty() {
                record(FlowLoss::new(row, owner.into(), Blocker::UnresolvedReceiver));
                break 'site;
            }
            if loader.is_some() && query.dispatch && let Base::Load(at) = query.start.value.base
                && let Some(&(receiver, access)) = world.bodies[&owner].0.reads.get(&at)
                && receiver.index.stride == 0 && world.vptr_field(receiver.offset) && access.width == world.width
                && access.endian == Endian::Little && (receiver.base == Base::Entry(this) || matches!(receiver.base, Base::Result(..))) {
                let mut conditions = premises(owner);
                join_conditions(&mut conditions, query.start.proof.conditions);
                join_conditions(&mut conditions, receiver.conditions.into());
                shapes.entry((owner, receiver.base, receiver.offset)).or_insert(conditions);
            }
            // Metadata may annotate an ordinary dispatch, never relax its
            // prefix or lookup obligations. Only pairs::query independently
            // derives a spilled register-table demand.
            let pair = pair.filter(|p| p.slot == query.offset
                && !matches!(query.start.value.base, Base::Load(at) if transport.facts.certified(owner, at)));
            if let Some(pair) = pair { query.start.proof.include(pair.conditions.into()); }
            // Classification belongs to the demand, even if a provider or
            // admission limit prevents publishing any positive evidence.
            if query.dispatch || pair.is_some() {
                row.evidence.slot.get_or_insert(crate::DispatchSlot { offset: query.offset, vptr: None });
            }
            let mut work = Work::for_site(remaining);
            work.site_block = Some(site.block);
            let budget = work.remaining;
            work.lookup = query.lookup.then_some(query.offset);
            let pins = installed::Pins { rows, indices:&indices };
            let row = &rows[i];
            let allow_captured = row.block.is_some_and(|b| b == site.block.0)
                && world.bodies.get(&owner).is_some_and(|(_, consumer)| {
                    consumer.failure().is_none()
                        && !consumer.machine().declared
                        && !consumer.local().unmodeled_here
                        && !consumer.local().proved_receipt
                });
            let handled = transport.facts.resolve(&world, &query, &mut work)
                || pair.is_none() && world.installed_query(site,&query,abi,transport.observed_vptr_stability.map(|imports| (imports,pins)),allow_captured,&mut work);
            if work.installed.as_ref().is_some_and(crate::InstalledLoad::is_captured)
                && let Some(read) = world.bodies.get(&owner).and_then(|(b, _)| b.dispatches.get(&site.block))
                && transport.facts.certified(owner, read.table)
            {
                joined.certified_dispatches.insert((owner, site.block));
            }
            let complete = (handled || world.providers(query.start, &mut work).is_some()) && work.exhausted.is_none();
            if let Some(ledger) = transport.attempts.as_deref_mut() && let Some(attempts) = work.crossings.take() {
                ledger.insert((owner,site.block),*attempts);
            }
            remaining -= budget - work.remaining;
            if !complete {
                profile.flow_limited += 1;
                let failure = work.failure(row, &query, true);
                if census.enabled() {
                    census.open_sites += 1;
                    let bkey = failure.budget.map_or_else(|| "unknown".to_owned(), |b| b.to_string());
                    *census.budget_limited.entry(bkey.clone()).or_default() += 1;
                    let skey = work.stop.map_or_else(|| format!("{bkey}::none"), |s| format!("{bkey}::{:?}", s.blocker));
                    *census.budget_with_structural.entry(skey).or_default() += 1;
                }
                if work.refusals.is_empty() { work.refusals.scan_incomplete = true; }
                work.refusals.record(&mut rows[i]);
                record(failure);
                break 'site;
            }
            let mut candidates = BTreeMap::<Address, (u64, Evidence, Option<u64>)>::new();
            let mut placements = Vec::new();
            let mut linked_exports = Vec::new();
            let mut coalesced = false;
            let mut writerless = false;
            let mut short = None;
            let mut unadmitted = None;
            for (&table, original) in &work.tables {
                let mut proof = *original;
                if !proof.attributed() {
                    // A plain static word cannot establish an edge on its
                    // own, but a validated alternative defeats uniqueness.
                    if query.dispatch && !writerless {
                        writerless = world.target(owner, table, &query, &mut proof, &known).is_some();
                    }
                    continue;
                }
                if let Some((target, end)) = world.target(owner, table, &query, &mut proof, &known) {
                    // A shared method need not mean a shared table. Preserve
                    // each placement and its own path premises, while emitting
                    // only one transfer per target.
                    if let Some(link) = proof.linked { linked_exports.push(link); }
                    writerless |= proof.linked.is_none() && proof.writer.is_none();
                    coalesced |= proof.ambiguous_writer;
                    if let Some(writer) = proof.writer {
                        let mut path = proof.conditions;
                        join_conditions(&mut path, row.evidence.conditions);
                        placements.push(writer.record(table.checked_add_signed(query.offset).expect("validated slot"), target, path));
                    }
                    candidates.entry(target).and_modify(|(base, old, prior_end)| {
                        if old.merge(proof) { *base = table; *prior_end = end; }
                    }).or_insert((table, proof, end));
                } else if query.dispatch && (world.tables.contains(&table) || proof.linked.is_some()) {
                    let slot = query.offset as usize / usize::from(world.width.bits()/8);
                    let words = world.prefixes.get(&table).map_or(0, |run| run.words.len());
                    let blocked = if slot < words && words >= 2 { &mut unadmitted } else { &mut short };
                    blocked.get_or_insert((table, words));
                }
            }
            profile.flow_prefix_blocked += usize::from(short.is_some());
            if let Some((table, _)) = short.or(unadmitted) {
                if census.enabled() {
                    census.open_sites += 1;
                    let label = if short.is_some() { "unvalidated_table_prefix" } else { "external_boundary" };
                    *census.table_blocked.entry(label.to_owned()).or_default() += 1;
                }
                let mut loss = FlowLoss::new(row, owner.into(), if short.is_some() {
                    Blocker::UnvalidatedTablePrefix
                } else { Blocker::ExternalBoundary });
                loss.point(query.start.at, Some(query.start.value.base));
                loss.coordinate = Some(table);
                loss.field = Some(query.offset);
                loss.publications = work.publications;
                record(loss);
                // A failed validation must not turn a wide family into a
                // seemingly tight set by dropping its unresolved alternatives.
                break 'site;
            }
            let Some((_, first, _)) = candidates.values().next() else {
                let failure = work.failure(row, &query, false);
                if census.enabled() {
                    census.open_sites += 1;
                    *census.structural_blocker.entry(format!("{:?}", failure.blocker)).or_default() += 1;
                }
                record(failure);
                break 'site;
            };
            let added = candidates.iter().filter(|(target, (_, _, end))| end.is_some() && !leaves.contains_key(*target)).count();
            if let Some(limit) = capacity_limit(edges + candidates.len(), writers + placements.len(),
                joined.leaf_vtables.len() + leaves.len() + added, placements.len()) {
                profile.flow_limited += 1;
                if census.enabled() {
                    census.open_sites += 1;
                    *census.capacity_limited.entry(limit.to_string()).or_default() += 1;
                }
                let mut loss = FlowLoss::limited(row, owner.into(), limit);
                rows[i].evidence.target_set_incomplete |= edges + candidates.len() > MAX_FUNCTION_EDGES;
                rows[i].evidence.scan_incomplete |= writers + placements.len() > MAX_WRITERS_PER_FUNCTION
                    || joined.leaf_vtables.len() + leaves.len() + added > leaf::MAX_LEAVES;
                loss.point(query.start.at, Some(query.start.value.base));
                loss.field = Some(query.offset);
                record(loss);
                break 'site;
            }
            // A complete-inventory certificate must not erase a refusal
            // already observed while resolving the same transfer.
            if (work.installed.is_some() || first.fresh.is_some()) && let Some(tag) = admission_limit(row) {
                if census_enabled {
                    census.open_sites += 1;
                    *census.admission_blocked.entry(tag.to_string()).or_default() += 1;
                }
                record(FlowLoss::limited(row, owner.into(), tag));
                break 'site;
            }
            if let Some(load) = &work.installed
                && !installed::reserve_slots(load,pins,&world,&mut joined.reserved_slots) {
                if census_enabled {
                    census.open_sites += 1;
                    *census.table_blocked.entry("unvalidated_table_prefix".to_owned()).or_default() += 1;
                }
                record(FlowLoss::new(row,owner.into(),Blocker::UnvalidatedTablePrefix));
                break 'site;
            }
            let row = &mut rows[i];
            let transfer = inventory.as_ref().and_then(|inventory| inventory.lookup(owner, row.block?));
            let source = transfer.map_or(source, |site| site.source);
            let targets = candidates.keys().copied().map(super::Pc::from);
            row.targets = if let Some(transfer) = transfer {
                let purpose = if work.installed.is_some() { FlowPurpose::InstalledReturn }
                    else if first.fresh.is_some() { FlowPurpose::FreshWriter }
                    else if query.dispatch { FlowPurpose::TableDispatch }
                    else if query.lookup { FlowPurpose::Callback }
                    else { match row.kind {
                        SiteKind::ComputedCall | SiteKind::TrampolineCall => FlowPurpose::IndirectCall,
                        SiteKind::IndirectJump => FlowPurpose::IndirectJump,
                    } };
                let mut batch = CandidateSet::new(transfer.id, purpose, candidates.len());
                batch.append(CandidateEvidence { purpose, site: transfer.id, target: targets })
                    .expect("targets belong to their publication batch");
                batch.into_targets()
            } else {
                targets.collect()
            };
            let original = row.evidence.conditions;
            let before = original.abi();
            joined.uncorroborated.remove(&(owner, site.block));
            profile.uncorroborated = joined.uncorroborated.len();
            row.completeness = Completeness::Corroborated;
            row.evidence.derivation = Some(crate::TargetDerivation::All);
            // A writerless provider has no store row. It still competes
            // with every retained installation, even for the same method.
            row.evidence.installation_witnesses_coalesced |= (coalesced || writerless)
                && (!placements.is_empty() || !linked_exports.is_empty());
            row.evidence.linked_exports = linked_exports;
            writers += placements.len();
            profile.writer_witnesses += placements.len();
            row.evidence.writers = placements;
            let reason = first.reason(query.dispatch);
            if let Some(pair) = pair { row.evidence.fat_pointer = Some(pair); }
            if let Some(load) = work.installed {
                row.evidence.slot = Some(crate::DispatchSlot { offset:query.offset,vptr:Some(load.displacement) });
                row.evidence.installed = Some(Box::new(load));
            }
            row.reason = Some(if row.evidence.placement_witnesses_omitted != 0 { IndirectReason::SiteWritersCap }
                else if row.evidence.installed.as_deref().is_some_and(crate::InstalledLoad::is_captured) { IndirectReason::InstalledTargetCaptured }
                else if row.evidence.installed.is_some() { IndirectReason::InstalledReturnAssumingFieldsUnchanged }
                else if pair.is_some() { IndirectReason::SeparatedFatPointer }
                else if candidates.values().all(|(_, p, _)| p.reason(query.dispatch) == reason) { reason }
                else { IndirectReason::ValueFlowAssumingFieldsUnchanged });
            edges += candidates.len();
            for (target, (table, mut proof, end)) in candidates {
                proof.include(original);
                join_conditions(&mut row.evidence.conditions, proof.conditions);
                let slot = table.checked_add_signed(query.offset).expect("validated dispatch slot");
                if let Some(at) = proof.fresh {
                    let object = transport.facts.witness(owner, at);
                    row.evidence.fresh = Some(object.origin.clone());
                    row.evidence.slot = Some(crate::DispatchSlot { offset: query.offset, vptr: Some(object.stamps[0].0.offset) });
                }
                if let Some(writer) = proof.writer {
                    let writer = writer.record(slot, target, proof.conditions);
                    if let Some(end) = end {
                        leaves.entry(target).or_insert(leaf::LeafVtableEntry { end, table, writer,
                            method_slots: Vec::new(), method_slots_truncated: false });
                    }
                }
                let kind = if proof.conditions.abi() { EdgeKind::IndirectAbi }
                    else if query.dispatch { EdgeKind::IndirectTableRun } else { EdgeKind::IndirectParam };
                let kind = joined_edge_kind(kind, proof.conditions.initial_data_section, proof.linked.is_some());
                joined.edges.entry(owner).or_default().push(CallEdge { target: target.into(), kind,
                    source, reads: None, location: Some(slot), args: Vec::new() });
                joined.targets.insert(target);
                profile.edges += 1;
                let premise_note = if row.evidence.installed.as_deref().is_some_and(crate::InstalledLoad::is_captured) {
                    "assumes executed path, live non-null object, aligned RAM disjoint from stack, and captured vtable pointer reached dispatch unchanged (no post-capture vptr stability assumed)"
                } else {
                    "assumes executed path, live non-null object, aligned RAM disjoint from stack and no intervening field change across aliases or calls"
                };
                joined.leaf_relays.entry(owner).or_default().push(format!(
                    "value-flow {:#x} -> {:#x}: table={table:#x} slot={slot:#x} call={:?} return={:?} member={:?} parent={:?} element={:?} registration={:?} postcondition={}; {premise_note}",
                    source.1, target.pc, proof.caller, proof.returned, proof.member, proof.parent, proof.container, proof.registration, proof.postcondition));
            }
            profile.flow_sites += 1;
            if census.enabled() { census.flow_corroborated += 1; }
            profile.abi_conditional += usize::from(!before && row.evidence.conditions.abi());
            profile.partial += 1;
            profile.open -= 1;
            }
            if rows[i].completeness == Completeness::Open {
                rows[i].evidence.scan_incomplete |= phase1_scan_incomplete;
            }
            census.frontiers_dropped_per_fn_cap += dropped_for_fn;
        }
        if order.is_some() && let Some(losses) = joined.losses.get_mut(&owner) {
            losses.sort_by_key(|loss| loss.block);
        }
        // Seal only finalized records, in exactly the order used on reload.
        if !registries.is_empty() { joined.registry_checks.insert(owner,registries.into_values().collect()); }
        for (i,row) in rows.iter().enumerate().filter(|(_,r)| r.observed_callback()) {
            let (basis,actuals) = proofs.remove(&i).expect("admitted callback has an origin");
            joined.callback_checks.entry(owner).or_default().push(crate::ownership::CallbackCheck::new(owner.into(),row,basis,actuals));
        }
    }
    world.structural_leaves(&shapes, &mut leaves, &known, leaf::MAX_LEAVES.saturating_sub(joined.leaf_vtables.len()));
    world.installed_leaves(&mut leaves, &known, leaf::MAX_LEAVES.saturating_sub(joined.leaf_vtables.len()));
    profile.leaf_vtable_roots += leaves.len();
    joined.leaf_vtables.append(&mut leaves);
    if let Some(products) = transport.products {
        transport.facts.publish(products, abi, |table| world.prefixes.contains_key(&table), &mut joined.leaf_relays);
        world.publish(products, collected, &joined.leaf_vtables, &transport.facts, &mut joined.leaf_relays);
    }
    census.write();
    joined.producers = world.links.local;
}

#[cfg(test)]
mod tests;
