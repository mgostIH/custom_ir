//! Delta evaluation of the field Horn rules. Bases are quotiented by mutual
//! subtyping, but projection targets and derived variance pairs are never quotiented.
//!
//! Storage is compact and indexed: node and component ids are `u32`, labels are
//! interned, target sets are sorted vectors and the queues hold 16-byte facts.
//! Every set iterates in ascending order, exactly like the ordered sets it replaces.
//!
//! **Hubs.** Once one (component, label, access) slot holds more super targets
//! than the hub threshold, a fresh hub node stands for all of them: each store
//! target `t` gets `t <: hub` (each load target `hub <: t`), the slot keeps only
//! the hub, and later targets of that slot get the same edge instead of joining
//! it. The hub is a pseudo-target: it pairs and propagates to subtypes like any
//! super target, so every variance pair between graph nodes is still implied by
//! a path through hubs, and every such path implies one. Pairing K stores with M
//! loads takes K + M edges, and subtypes inherit one hub instead of K targets.
//! Hub nodes have ids at or above the graph's node count.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ir_core::ast::Width;

use super::{FieldLimits, FieldWork, Observation, Subtypes, relation_space};
use crate::AnalysisError;
use crate::fx::{FxHashMap, FxHashSet};
use crate::model::{AccessKind, Node};

const STAGE: &str = "field closure";
const FORWARD: u8 = 1;
const BACKWARD: u8 = 2;
const BOTH: u8 = FORWARD | BACKWARD;
const ACCESSES: [AccessKind; 2] = [AccessKind::Load, AccessKind::Store];
/// Offset, width and big-endian view: different byte orders never pair.
type Label = (i64, Width, bool);
type Id = u32;

fn node(id: Id) -> Node {
    Node(id as usize)
}

/// Sets up to this size stay sorted vectors; larger ones become trees so an
/// insertion never shifts more than this many ids.
const SMALL: usize = 256;

/// A duplicate-free set of ids iterating in ascending order like a `BTreeSet`.
enum Ids {
    Small(Vec<Id>),
    Large(BTreeSet<Id>),
}

impl Default for Ids {
    fn default() -> Self {
        Self::Small(Vec::new())
    }
}

enum IdsIter<'a> {
    Small(std::slice::Iter<'a, Id>),
    Large(std::collections::btree_set::Iter<'a, Id>),
}

impl Iterator for IdsIter<'_> {
    type Item = Id;

    fn next(&mut self) -> Option<Id> {
        match self {
            Self::Small(ids) => ids.next().copied(),
            Self::Large(ids) => ids.next().copied(),
        }
    }
}

impl Ids {
    fn contains(&self, id: Id) -> bool {
        match self {
            Self::Small(ids) => ids.binary_search(&id).is_ok(),
            Self::Large(ids) => ids.contains(&id),
        }
    }

    fn insert(&mut self, id: Id) -> bool {
        match self {
            Self::Small(ids) => match ids.binary_search(&id) {
                Ok(_) => false,
                Err(_) if ids.len() >= SMALL => {
                    let mut large: BTreeSet<Id> = ids.drain(..).collect();
                    large.insert(id);
                    *self = Self::Large(large);
                    true
                }
                Err(at) => {
                    ids.insert(at, id);
                    true
                }
            },
            Self::Large(ids) => ids.insert(id),
        }
    }

    fn remove(&mut self, id: Id) {
        match self {
            Self::Small(ids) => {
                if let Ok(at) = ids.binary_search(&id) {
                    ids.remove(at);
                }
            }
            Self::Large(ids) => {
                ids.remove(&id);
            }
        }
    }

    fn iter(&self) -> IdsIter<'_> {
        match self {
            Self::Small(ids) => IdsIter::Small(ids.iter()),
            Self::Large(ids) => IdsIter::Large(ids.iter()),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Small(ids) => ids.len(),
            Self::Large(ids) => ids.len(),
        }
    }
}

/// Owned ids in ascending order, consumed without building another collection.
enum IdsIntoIter {
    Small(std::vec::IntoIter<Id>),
    Large(std::collections::btree_set::IntoIter<Id>),
}

impl Iterator for IdsIntoIter {
    type Item = Id;

    fn next(&mut self) -> Option<Id> {
        match self {
            Self::Small(ids) => ids.next(),
            Self::Large(ids) => ids.next(),
        }
    }
}

impl IntoIterator for Ids {
    type Item = Id;
    type IntoIter = IdsIntoIter;

    fn into_iter(self) -> IdsIntoIter {
        match self {
            Self::Small(ids) => IdsIntoIter::Small(ids.into_iter()),
            Self::Large(ids) => IdsIntoIter::Large(ids.into_iter()),
        }
    }
}

#[derive(Clone, Copy)]
struct Fact {
    base: Id,
    target: Id,
    label: Id,
    access: AccessKind,
}

impl Fact {
    fn slot(self) -> usize {
        usize::from(self.access == AccessKind::Store)
    }

    fn variance_as_super(self, other: Id) -> (Id, Id) {
        match self.access {
            AccessKind::Load => (other, self.target),
            AccessKind::Store => (self.target, other),
        }
    }
}

#[derive(Default)]
struct Bucket {
    own: [Ids; 2],
    supers: [Ids; 2],
    /// The hub node standing for each slot's super targets, once it has one.
    hubs: [Option<Id>; 2],
}

impl Bucket {
    fn own(&mut self, fact: Fact, pending: &mut Pending, work: &mut FieldWork) -> Result<(), AnalysisError> {
        work.charge(1, STAGE)?;
        let slot = fact.slot();
        if self.own[slot].contains(fact.target) {
            return Ok(());
        }
        pending.reserve(1)?;
        self.own[slot].insert(fact.target);
        for target in self.supers[slot].iter() {
            // Own load <: super load; super store <: own store.
            let (a, b) = fact.variance_as_super(target);
            pending.variance((b, a), work)?;
        }
        Ok(())
    }

    fn add_super(
        &mut self,
        fact: Fact,
        pending: &mut Pending,
        work: &mut FieldWork,
    ) -> Result<(), AnalysisError> {
        work.charge(1, STAGE)?;
        let slot = fact.slot();
        if let Some(hub) = self.hubs[slot] {
            // The hub already pairs and propagates for this slot: `t <: hub`
            // for a store target, `hub <: t` for a load target.
            return pending.variance(fact.variance_as_super(hub), work);
        }
        if self.supers[slot].contains(fact.target) {
            return Ok(());
        }
        self.insert_super(fact, pending, work)?;
        if self.supers[slot].len() > pending.hub_threshold {
            let hub = pending.hub(slot == 0)?;
            let targets = std::mem::take(&mut self.supers[slot]);
            work.charge(targets.len(), STAGE)?;
            // Each target's super row becomes the row of its hub edge.
            pending.rows -= targets.len();
            for target in targets {
                pending.variance(Fact { target, ..fact }.variance_as_super(hub), work)?;
            }
            self.hubs[slot] = Some(hub);
            self.insert_super(Fact { target: hub, ..fact }, pending, work)?;
        }
        Ok(())
    }

    fn insert_super(&mut self, fact: Fact, pending: &mut Pending, work: &mut FieldWork) -> Result<(), AnalysisError> {
        let slot = fact.slot();
        pending.reserve(2)?; // the fact and its propagation delta
        self.supers[slot].insert(fact.target);
        pending.fields.push_back(fact);
        for target in self.own[slot].iter().chain(self.supers[1 - slot].iter()) {
            // Own load <: super load; super store <: own store. In the
            // other-access bucket, pair super store <: super load instead.
            pending.variance(fact.variance_as_super(target), work)?;
        }
        Ok(())
    }

    fn super_facts(&self, base: Id, label: Id) -> impl Iterator<Item = Fact> + '_ {
        self.supers.iter().zip(ACCESSES).flat_map(move |(targets, access)| {
            targets.iter().map(move |target| Fact { base, target, label, access })
        })
    }
}

/// Bucket tables up to this many labels stay sorted vectors; larger ones
/// become trees so inserting a label never shifts more than this many buckets.
const SMALL_BUCKETS: usize = 64;

/// Field buckets by label value, iterating in label order.
enum Buckets {
    Small(Vec<(Label, Id, Bucket)>),
    Large(BTreeMap<Label, (Id, Bucket)>),
}

impl Default for Buckets {
    fn default() -> Self {
        Self::Small(Vec::new())
    }
}

impl Buckets {
    fn get_mut(&mut self, label: Label) -> Option<&mut Bucket> {
        match self {
            Self::Small(buckets) => buckets
                .binary_search_by(|(other, ..)| other.cmp(&label))
                .ok()
                .map(|at| &mut buckets[at].2),
            Self::Large(buckets) => buckets.get_mut(&label).map(|(_, bucket)| bucket),
        }
    }

    /// Insert `bucket` under a label not yet present.
    fn insert(&mut self, label: Label, id: Id, bucket: Bucket) -> &mut Bucket {
        if let Self::Small(buckets) = self
            && buckets.len() >= SMALL_BUCKETS
        {
            *self = Self::Large(buckets.drain(..).map(|(label, id, bucket)| (label, (id, bucket))).collect());
        }
        match self {
            Self::Small(buckets) => {
                let at = buckets.binary_search_by(|(other, ..)| other.cmp(&label)).unwrap_or_else(|at| at);
                buckets.insert(at, (label, id, bucket));
                &mut buckets[at].2
            }
            Self::Large(buckets) => &mut buckets.entry(label).or_insert((id, bucket)).1,
        }
    }

    /// The bucket for `label`, created empty if absent, with one search.
    fn entry(&mut self, label: Label, id: Id) -> &mut Bucket {
        let slot = match self {
            Self::Small(buckets) => match buckets.binary_search_by(|(other, ..)| other.cmp(&label)) {
                Ok(at) => Some(at),
                Err(at) if buckets.len() < SMALL_BUCKETS => {
                    buckets.insert(at, (label, id, Bucket::default()));
                    Some(at)
                }
                Err(_) => None,
            },
            Self::Large(_) => None,
        };
        match (slot, self) {
            (Some(at), Self::Small(buckets)) => &mut buckets[at].2,
            (_, Self::Large(buckets)) => &mut buckets.entry(label).or_insert_with(|| (id, Bucket::default())).1,
            (None, this @ Self::Small(_)) => this.insert(label, id, Bucket::default()),
        }
    }

    fn iter(&self) -> BucketsIter<'_> {
        match self {
            Self::Small(buckets) => BucketsIter::Small(buckets.iter()),
            Self::Large(buckets) => BucketsIter::Large(buckets.iter()),
        }
    }
}

enum BucketsIter<'a> {
    Small(std::slice::Iter<'a, (Label, Id, Bucket)>),
    Large(std::collections::btree_map::Iter<'a, Label, (Id, Bucket)>),
}

impl<'a> Iterator for BucketsIter<'a> {
    type Item = (Id, &'a Bucket);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Small(buckets) => buckets.next().map(|(_, id, bucket)| (*id, bucket)),
            Self::Large(buckets) => buckets.next().map(|(_, (id, bucket))| (*id, bucket)),
        }
    }
}

/// Owned buckets in label order, consumed without building another table.
enum BucketsIntoIter {
    Small(std::vec::IntoIter<(Label, Id, Bucket)>),
    Large(std::collections::btree_map::IntoIter<Label, (Id, Bucket)>),
}

impl Iterator for BucketsIntoIter {
    type Item = (Label, Id, Bucket);

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Small(buckets) => buckets.next(),
            Self::Large(buckets) => buckets.next().map(|(label, (id, bucket))| (label, id, bucket)),
        }
    }
}

impl IntoIterator for Buckets {
    type Item = (Label, Id, Bucket);
    type IntoIter = BucketsIntoIter;

    fn into_iter(self) -> BucketsIntoIter {
        match self {
            Self::Small(buckets) => BucketsIntoIter::Small(buckets.into_iter()),
            Self::Large(buckets) => BucketsIntoIter::Large(buckets.into_iter()),
        }
    }
}

/// Graph components take ranks upward from here. A store hub's targets flow
/// into it and a load hub flows into its targets, so new store hubs take the
/// next rank above every other and new load hubs the next one below: their
/// target edges then need no reordering when they are added.
const MIDDLE_RANK: Id = 1 << 31;

struct Component {
    parent: Id,
    size: Id,
    rank: Id,
    incoming: Ids,
    outgoing: Ids,
    buckets: Buckets,
}

impl Component {
    fn new(id: Id, size: Id) -> Self {
        Self::ranked(id, size, MIDDLE_RANK + id)
    }

    fn ranked(id: Id, size: Id, rank: Id) -> Self {
        Self {
            parent: id,
            size,
            rank,
            incoming: Ids::default(),
            outgoing: Ids::default(),
            buckets: Buckets::default(),
        }
    }

    fn bucket(&mut self, label: Label, id: Id) -> &mut Bucket {
        self.buckets.entry(label, id)
    }

    fn supers(&self, base: Id) -> impl Iterator<Item = Fact> + '_ {
        self.buckets.iter().flat_map(move |(label, bucket)| bucket.super_facts(base, label))
    }
}

struct Pending {
    /// Both adjacency indices share one logical Sub row. Own, super, exact
    /// variance, and outstanding deltas each have their own row.
    rows: usize,
    limit: usize,
    seen: FxHashSet<(Id, Id)>,
    edges: VecDeque<(Id, Id)>,
    fields: VecDeque<Fact>,
    hub_threshold: usize,
    /// The next node id; hubs allocated here await their components
    /// (`true` for a load hub).
    next_node: Id,
    unplaced: Vec<bool>,
}

impl Pending {
    fn reserve(&mut self, count: usize) -> Result<(), AnalysisError> {
        let rows = self.rows.saturating_add(count);
        relation_space(rows, self.limit)?;
        self.rows = rows;
        Ok(())
    }

    fn variance(&mut self, edge: (Id, Id), work: &mut FieldWork) -> Result<(), AnalysisError> {
        work.charge(1, STAGE)?;
        if edge.0 != edge.1 && !self.seen.contains(&edge) {
            self.reserve(2)?; // canonical variance and its edge/output delta
            self.seen.insert(edge);
            self.edges.push_back(edge);
        }
        Ok(())
    }

    fn hub(&mut self, load: bool) -> Result<Id, AnalysisError> {
        let hub = self.next_node;
        self.next_node = hub.checked_add(1).filter(|&n| n < MIDDLE_RANK)
            .ok_or_else(|| AnalysisError::Internal(format!("{STAGE}: hub nodes exceed 31-bit ids")))?;
        self.unplaced.push(load);
        Ok(hub)
    }
}

pub(super) struct Closure {
    component_of: Vec<Id>,
    components: Vec<Component>,
    labels: Vec<Label>,
    label_ids: FxHashMap<Label, Id>,
    marks: Vec<u8>,
    // Reused for bounded topological searches; entries retain their old ranks
    // while the affected vertices receive new ones.
    affected: Vec<(Id, Id)>,
    pending: Pending,
    /// The next free ranks below and above all others, for new hubs.
    ranks: (Id, Id),
    failed: bool,
}

impl Closure {
    pub(super) fn new(
        count: usize,
        sub: &Subtypes,
        limits: FieldLimits,
        work: &mut FieldWork,
    ) -> Result<Self, AnalysisError> {
        relation_space(sub.len(), limits.relation_rows)?;
        let count = Id::try_from(count).ok().filter(|&n| n < MIDDLE_RANK)
            .ok_or_else(|| AnalysisError::Internal(format!("{STAGE}: {count} nodes exceed 31-bit ids")))?;
        let (component_of, components) = if sub.is_empty() {
            work.charge(count as usize, STAGE)?;
            ((0..count).collect(), (0..count).map(|id| Component::new(id, 1)).collect())
        } else {
            // Both iterative SCC traversals, constructing their adjacency, and
            // building the quotient all have linear scans of nodes/seed edges.
            work.charge((count as usize).saturating_mul(4).saturating_add(sub.len().saturating_mul(4)), STAGE)?;
            initial_components(count, sub)
        };
        let mut closure = Self {
            component_of,
            marks: vec![0; components.len()],
            components,
            labels: Vec::new(),
            label_ids: FxHashMap::default(),
            affected: Vec::new(),
            pending: Pending {
                rows: 0,
                limit: limits.relation_rows,
                seen: FxHashSet::default(),
                edges: VecDeque::new(),
                fields: VecDeque::new(),
                hub_threshold: limits.hub_threshold,
                next_node: count,
                unplaced: Vec::new(),
            },
            ranks: (MIDDLE_RANK - 1, MIDDLE_RANK + count),
            failed: false,
        };
        for &(from, to) in sub {
            let from = closure.component_of[from.0];
            let to = closure.component_of[to.0];
            if from != to {
                closure.link(from, to)?;
            }
        }
        Ok(closure)
    }

    fn label(&mut self, label: Label) -> Id {
        *self.label_ids.entry(label).or_insert_with(|| {
            self.labels.push(label);
            (self.labels.len() - 1) as Id
        })
    }

    /// An inherited affine observation seeds only SuperField; a direct one
    /// also seeds the own-field side of the same-access joins.
    pub(super) fn field(
        &mut self,
        (base, field, target): Observation,
        direct: bool,
        work: &mut FieldWork,
    ) -> Result<(), AnalysisError> {
        self.check_live()?;
        let result = (|| {
            let base = self.root(base.0 as Id, work)?;
            let label = (field.offset, field.width, field.big_endian);
            let fact = Fact { base, target: target.0 as Id, label: self.label(label), access: field.access };
            let bucket = self.components[base as usize].bucket(label, fact.label);
            if direct {
                bucket.own(fact, &mut self.pending, work)?;
            }
            bucket.add_super(fact, &mut self.pending, work)?;
            self.place_hubs(work)
        })();
        self.failed = result.is_err();
        result
    }

    /// Drain all work and return exact variance pairs first proved since the
    /// previous drain, including pairs that were already seed subtype edges.
    pub(super) fn run(&mut self, work: &mut FieldWork) -> Result<Subtypes, AnalysisError> {
        self.check_live()?;
        let result = self.drain(work);
        self.failed = result.is_err();
        result
    }

    fn check_live(&self) -> Result<(), AnalysisError> {
        if self.failed {
            return Err(AnalysisError::Internal("field closure cannot continue after a budget error".into()));
        }
        Ok(())
    }

    /// Nodes including hubs; every id in a reported variance pair is below this.
    pub(super) fn nodes(&self) -> usize {
        self.component_of.len()
    }

    /// Give each newly allocated hub its own component. Reordering only reuses
    /// ranks of existing components, so the next rank below or above all of them
    /// is free (see [`MIDDLE_RANK`]).
    fn place_hubs(&mut self, work: &mut FieldWork) -> Result<(), AnalysisError> {
        work.charge(self.pending.unplaced.len(), STAGE)?;
        for load in std::mem::take(&mut self.pending.unplaced) {
            let id = self.components.len() as Id;
            let rank = if load {
                let rank = self.ranks.0;
                self.ranks.0 = rank.checked_sub(1).ok_or_else(|| AnalysisError::Internal(format!("{STAGE}: hub ranks exhausted")))?;
                rank
            } else {
                let rank = self.ranks.1;
                self.ranks.1 = rank.checked_add(1).ok_or_else(|| AnalysisError::Internal(format!("{STAGE}: hub ranks exhausted")))?;
                rank
            };
            self.component_of.push(id);
            self.components.push(Component::ranked(id, 1, rank));
            self.marks.push(0);
        }
        Ok(())
    }

    fn drain(&mut self, work: &mut FieldWork) -> Result<Subtypes, AnalysisError> {
        let mut delta = Subtypes::new();
        loop {
            self.place_hubs(work)?;
            // Apply newly discovered variance before copying more fields, so
            // cycles condense as soon as both directions have been proved.
            if let Some(edge) = self.pending.edges.pop_front() {
                let from = self.root(edge.0, work)?;
                let to = self.root(edge.1, work)?;
                self.add_edge(from, to, work)?;
                // Transfer the outstanding edge delta's row to the output.
                delta.insert((node(edge.0), node(edge.1)));
            } else if let Some(fact) = self.pending.fields.pop_front() {
                self.pending.rows -= 1;
                self.propagate(fact, work)?;
            } else {
                self.pending.rows -= delta.len();
                return Ok(delta);
            }
        }
    }

    fn root(&mut self, node: Id, work: &mut FieldWork) -> Result<Id, AnalysisError> {
        work.charge(1, STAGE)?;
        let mut base = self.component_of[node as usize];
        while self.components[base as usize].parent != base {
            work.charge(1, STAGE)?;
            let parent = self.components[base as usize].parent;
            self.components[base as usize].parent = self.components[parent as usize].parent;
            base = parent;
        }
        self.component_of[node as usize] = base;
        Ok(base)
    }

    fn link(&mut self, from: Id, to: Id) -> Result<bool, AnalysisError> {
        debug_assert!(self.components[from as usize].rank < self.components[to as usize].rank);
        if self.components[from as usize].outgoing.contains(to) {
            return Ok(false);
        }
        self.pending.reserve(1)?;
        self.components[from as usize].outgoing.insert(to);
        self.components[to as usize].incoming.insert(from);
        Ok(true)
    }

    fn add_edge(&mut self, from: Id, to: Id, work: &mut FieldWork) -> Result<(), AnalysisError> {
        if from == to {
            return Ok(());
        }
        if self.components[from as usize].rank > self.components[to as usize].rank
            && let Some(survivor) = self.reorder(from, to, work)?
        {
            return self.merge(survivor, work);
        }
        if self.link(from, to)? {
            self.backfill(from, to, work)?;
        }
        Ok(())
    }

    fn backfill(&mut self, from: Id, to: Id, work: &mut FieldWork) -> Result<(), AnalysisError> {
        let [receiver, source] = self.components.get_disjoint_mut([from as usize, to as usize]).expect("quotient edge");
        for fact in source.supers(from) {
            receiver.bucket(self.labels[fact.label as usize], fact.label).add_super(fact, &mut self.pending, work)?;
        }
        Ok(())
    }

    fn propagate(&mut self, fact: Fact, work: &mut FieldWork) -> Result<(), AnalysisError> {
        work.charge(1, STAGE)?;
        let (before, tail) = self.components.split_at_mut(fact.base as usize);
        let (source, after) = tail.split_first_mut().expect("field component");
        if source.parent != fact.base {
            // Merging requeues newly acquired super facts at the survivor.
            return Ok(());
        }
        let label = self.labels[fact.label as usize];
        for base in source.incoming.iter() {
            let receiver = if base < fact.base {
                &mut before[base as usize]
            } else {
                &mut after[(base - fact.base - 1) as usize]
            };
            receiver.bucket(label, fact.label).add_super(Fact { base, ..fact }, &mut self.pending, work)?;
        }
        Ok(())
    }

    // A backward edge from `from` to `to` can only affect the closed rank
    // interval [to, from]. F reaches forward from `to`, B backwards from
    // `from`; exactly F ∩ B becomes strongly connected after insertion.
    fn reorder(&mut self, from: Id, to: Id, work: &mut FieldWork) -> Result<Option<Id>, AnalysisError> {
        self.affected.clear();
        let high = self.components[from as usize].rank;
        let low = self.components[to as usize].rank;
        self.visit(to, high, FORWARD, work)?;
        self.visit(from, low, BACKWARD, work)?;
        let visits = self.affected.len();
        // Charge sorting and the following linear passes before updating ranks.
        let levels = (usize::BITS - visits.leading_zeros()) as usize;
        work.charge(visits.saturating_mul(levels + 5), STAGE)?;
        self.affected.sort_unstable();
        self.affected.dedup();
        let survivor = self.affected.iter().map(|&(_, id)| id)
            .filter(|&id| self.marks[id as usize] == BOTH)
            .max_by_key(|&id| self.components[id as usize].size);

        // Use the lowest affected ranks for B\F and the highest for F\B,
        // preserving order within each. Neither group crosses an unaffected
        // prerequisite in its direction of motion. The SCC takes a middle rank.
        let mut left = 0;
        let mut right = self.affected.len();
        for &(_, id) in &self.affected {
            if self.marks[id as usize] == BACKWARD {
                self.components[id as usize].rank = self.affected[left].0;
                left += 1;
            }
        }
        for &(_, id) in self.affected.iter().rev() {
            if self.marks[id as usize] == FORWARD {
                right -= 1;
                self.components[id as usize].rank = self.affected[right].0;
            }
        }
        if let Some(survivor) = survivor {
            self.components[survivor as usize].rank = self.affected[left].0;
            for &(_, id) in &self.affected {
                if id != survivor && self.marks[id as usize] == BOTH {
                    self.components[id as usize].parent = survivor;
                    self.components[survivor as usize].size += self.components[id as usize].size;
                }
            }
        }
        for &(_, id) in &self.affected {
            self.marks[id as usize] = 0;
        }
        Ok(survivor)
    }

    fn visit(&mut self, start: Id, bound: Id, direction: u8, work: &mut FieldWork) -> Result<(), AnalysisError> {
        work.charge(1, STAGE)?;
        let forward = direction == FORWARD;
        let mut cursor = self.affected.len();
        self.marks[start as usize] |= direction;
        self.affected.push((self.components[start as usize].rank, start));
        while let Some(&(_, id)) = self.affected.get(cursor) {
            cursor += 1;
            let c = &self.components[id as usize];
            let neighbors = if forward { &c.outgoing } else { &c.incoming };
            work.charge(1usize.saturating_add(neighbors.len()), STAGE)?;
            for next in neighbors.iter() {
                let rank = self.components[next as usize].rank;
                let in_range = if forward { rank <= bound } else { rank >= bound };
                if in_range && self.marks[next as usize] & direction == 0 {
                    self.marks[next as usize] |= direction;
                    self.affected.push((rank, next));
                }
            }
        }
        Ok(())
    }

    fn merge(&mut self, survivor: Id, work: &mut FieldWork) -> Result<(), AnalysisError> {
        for i in 0..self.affected.len() {
            let (_, dead) = self.affected[i];
            if dead == survivor || self.components[dead as usize].parent != survivor {
                continue;
            }
            self.redirect(dead, survivor, work)?;
        }
        for i in 0..self.affected.len() {
            let (_, dead) = self.affected[i];
            if dead == survivor || self.components[dead as usize].parent != survivor {
                continue;
            }
            self.merge_fields(dead, survivor, work)?;
        }
        Ok(())
    }

    fn redirect(&mut self, dead: Id, survivor: Id, work: &mut FieldWork) -> Result<(), AnalysisError> {
        for to in std::mem::take(&mut self.components[dead as usize].outgoing) {
            work.charge(1, STAGE)?;
            self.components[to as usize].incoming.remove(dead);
            self.pending.rows -= 1;
            if to != survivor && self.components[to as usize].parent == to {
                // The old edge already copied these super facts to `dead`,
                // except for pending deltas which will now find `survivor`.
                self.link(survivor, to)?;
            }
        }
        for from in std::mem::take(&mut self.components[dead as usize].incoming) {
            work.charge(1, STAGE)?;
            self.components[from as usize].outgoing.remove(dead);
            self.pending.rows -= 1;
            if from != survivor && self.components[from as usize].parent == from && self.link(from, survivor)? {
                self.backfill(from, survivor, work)?;
            }
        }
        Ok(())
    }

    fn merge_fields(&mut self, dead: Id, survivor: Id, work: &mut FieldWork) -> Result<(), AnalysisError> {
        for (label, id, bucket) in std::mem::take(&mut self.components[dead as usize].buckets) {
            work.charge(1, STAGE)?;
            let into = &mut self.components[survivor as usize].buckets;
            match into.get_mut(label) {
                None => {
                    // A whole bucket can move without repeating its joins;
                    // every super row is a new delta for the survivor's predecessors.
                    let count = bucket.supers.iter().map(Ids::len).sum();
                    work.charge(count, STAGE)?;
                    self.pending.reserve(count)?;
                    self.pending.fields.extend(bucket.super_facts(survivor, id));
                    into.insert(label, id, bucket);
                }
                Some(into) => {
                    for (targets, access) in bucket.own.into_iter().zip(ACCESSES) {
                        for target in targets {
                            self.pending.rows -= 1;
                            into.own(Fact { base: survivor, target, label: id, access }, &mut self.pending, work)?;
                        }
                    }
                    for (targets, access) in bucket.supers.into_iter().zip(ACCESSES) {
                        for target in targets {
                            self.pending.rows -= 1;
                            into.add_super(Fact { base: survivor, target, label: id, access }, &mut self.pending, work)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn supers(&self) -> BTreeSet<Observation> {
        use crate::model::Field;

        self.component_of.iter().enumerate().flat_map(|(base, &id)| {
            let mut root = id;
            while self.components[root as usize].parent != root {
                root = self.components[root as usize].parent;
            }
            self.components[root as usize].supers(root).map(move |fact| {
                let (offset, width, big_endian) = self.labels[fact.label as usize];
                (Node(base), Field { offset, width, access: fact.access, big_endian }, node(fact.target))
            })
        }).collect()
    }
}

// Iterative Kosaraju. The reverse-finish pass produces components in
// topological order (from subtype towards supertype).
fn initial_components(count: Id, sub: &Subtypes) -> (Vec<Id>, Vec<Component>) {
    let count = count as usize;
    let mut outgoing = vec![Vec::new(); count];
    let mut incoming = vec![Vec::new(); count];
    for &(from, to) in sub {
        if from != to {
            outgoing[from.0].push(to.0);
            incoming[to.0].push(from.0);
        }
    }
    let mut finished = Vec::with_capacity(count);
    {
        let mut seen = vec![false; count];
        let mut stack = Vec::new();
        for start in 0..count {
            if std::mem::replace(&mut seen[start], true) {
                continue;
            }
            stack.push((start, outgoing[start].iter()));
            while let Some((id, neighbors)) = stack.last_mut() {
                if let Some(&next) = neighbors.next() {
                    if !std::mem::replace(&mut seen[next], true) {
                        stack.push((next, outgoing[next].iter()));
                    }
                } else {
                    finished.push(*id);
                    stack.pop();
                }
            }
        }
    }
    drop(outgoing);
    let mut component_of = vec![Id::MAX; count];
    let mut sizes = Vec::new();
    let mut stack = Vec::new();
    for start in finished.into_iter().rev() {
        if component_of[start] != Id::MAX {
            continue;
        }
        let component = sizes.len() as Id;
        let mut size = 0;
        component_of[start] = component;
        stack.push(start);
        while let Some(id) = stack.pop() {
            size += 1;
            for &next in &incoming[id] {
                if component_of[next] == Id::MAX {
                    component_of[next] = component;
                    stack.push(next);
                }
            }
        }
        sizes.push(size);
    }
    drop(incoming);
    let components = sizes.into_iter().enumerate().map(|(id, size)| Component::new(id as Id, size)).collect();
    (component_of, components)
}
