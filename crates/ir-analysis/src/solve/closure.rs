//! Delta evaluation of the field Horn rules. Bases are quotiented by mutual
//! subtyping, but projection targets and derived variance pairs are never quotiented.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ir_core::ast::Width;

use super::{FieldLimits, FieldWork, Observation, Subtypes, relation_space};
use crate::model::{AccessKind, Node};

const STAGE: &str = "field closure";
const FORWARD: u8 = 1;
const BACKWARD: u8 = 2;
const BOTH: u8 = FORWARD | BACKWARD;
const ACCESSES: [AccessKind; 2] = [AccessKind::Load, AccessKind::Store];
/// Offset, width and big-endian view: different byte orders never pair.
type Label = (i64, Width, bool);

#[derive(Clone, Copy)]
struct Fact {
    base: usize,
    label: Label,
    access: AccessKind,
    target: Node,
}

impl Fact {
    fn slot(self) -> usize {
        usize::from(self.access == AccessKind::Store)
    }

    fn variance_as_super(self, other: Node) -> (Node, Node) {
        match self.access {
            AccessKind::Load => (other, self.target),
            AccessKind::Store => (self.target, other),
        }
    }
}

#[derive(Default)]
struct Bucket {
    own: [BTreeSet<Node>; 2],
    supers: [BTreeSet<Node>; 2],
}

impl Bucket {
    fn own(&mut self, fact: Fact, pending: &mut Pending, work: &mut FieldWork) -> Result<(), String> {
        work.charge(1, STAGE)?;
        let slot = fact.slot();
        if self.own[slot].contains(&fact.target) {
            return Ok(());
        }
        pending.reserve(1)?;
        self.own[slot].insert(fact.target);
        for &target in &self.supers[slot] {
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
    ) -> Result<(), String> {
        work.charge(1, STAGE)?;
        let slot = fact.slot();
        if self.supers[slot].contains(&fact.target) {
            return Ok(());
        }
        pending.reserve(2)?; // the fact and its propagation delta
        self.supers[slot].insert(fact.target);
        pending.fields.push_back(fact);
        for &target in self.own[slot].iter().chain(&self.supers[1 - slot]) {
            // Own load <: super load; super store <: own store. In the
            // other-access bucket, pair super store <: super load instead.
            pending.variance(fact.variance_as_super(target), work)?;
        }
        Ok(())
    }

    fn super_facts(&self, base: usize, label: Label) -> impl Iterator<Item = Fact> + '_ {
        self.supers.iter().zip(ACCESSES).flat_map(move |(targets, access)| {
            targets.iter().map(move |&target| Fact { base, label, access, target })
        })
    }
}

struct Component {
    parent: usize,
    size: usize,
    rank: usize,
    incoming: BTreeSet<usize>,
    outgoing: BTreeSet<usize>,
    buckets: BTreeMap<Label, Bucket>,
}

impl Component {
    fn new(id: usize, size: usize) -> Self {
        Self {
            parent: id,
            size,
            rank: id,
            incoming: BTreeSet::new(),
            outgoing: BTreeSet::new(),
            buckets: BTreeMap::new(),
        }
    }

    fn add_super(&mut self, fact: Fact, pending: &mut Pending, work: &mut FieldWork) -> Result<(), String> {
        self.buckets.entry(fact.label).or_default().add_super(fact, pending, work)
    }

    fn supers(&self, base: usize) -> impl Iterator<Item = Fact> + '_ {
        self.buckets.iter().flat_map(move |(&label, bucket)| bucket.super_facts(base, label))
    }
}

struct Pending {
    /// Both adjacency indices share one logical Sub row. Own, super, exact
    /// variance, and outstanding deltas each have their own row.
    rows: usize,
    limit: usize,
    seen: Subtypes,
    edges: VecDeque<(Node, Node)>,
    fields: VecDeque<Fact>,
}

impl Pending {
    fn reserve(&mut self, count: usize) -> Result<(), String> {
        let rows = self.rows.saturating_add(count);
        relation_space(rows, self.limit)?;
        self.rows = rows;
        Ok(())
    }

    fn variance(&mut self, edge: (Node, Node), work: &mut FieldWork) -> Result<(), String> {
        work.charge(1, STAGE)?;
        if edge.0 != edge.1 && !self.seen.contains(&edge) {
            self.reserve(2)?; // canonical variance and its edge/output delta
            self.seen.insert(edge);
            self.edges.push_back(edge);
        }
        Ok(())
    }
}

pub(super) struct Closure {
    component_of: Vec<usize>,
    components: Vec<Component>,
    marks: Vec<u8>,
    // Reused for bounded topological searches; entries retain their old ranks
    // while the affected vertices receive new ones.
    affected: Vec<(usize, usize)>,
    pending: Pending,
    failed: bool,
}

impl Closure {
    pub(super) fn new(
        count: usize,
        sub: &Subtypes,
        limits: FieldLimits,
        work: &mut FieldWork,
    ) -> Result<Self, String> {
        relation_space(sub.len(), limits.relation_rows)?;
        let (component_of, components) = if sub.is_empty() {
            work.charge(count, STAGE)?;
            ((0..count).collect(), (0..count).map(|id| Component::new(id, 1)).collect())
        } else {
            // Both iterative SCC traversals, constructing their adjacency, and
            // building the quotient all have linear scans of nodes/seed edges.
            work.charge(count.saturating_mul(4).saturating_add(sub.len().saturating_mul(4)), STAGE)?;
            initial_components(count, sub)
        };
        let mut closure = Self {
            component_of,
            marks: vec![0; components.len()],
            components,
            affected: Vec::new(),
            pending: Pending {
                rows: 0,
                limit: limits.relation_rows,
                seen: Subtypes::new(),
                edges: VecDeque::new(),
                fields: VecDeque::new(),
            },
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

    /// An inherited affine observation seeds only SuperField; a direct one
    /// also seeds the own-field side of the same-access joins.
    pub(super) fn field(
        &mut self,
        (base, field, target): Observation,
        direct: bool,
        work: &mut FieldWork,
    ) -> Result<(), String> {
        self.check_live()?;
        let result = (|| {
            let base = self.root(base, work)?;
            let fact = Fact { base, label: (field.offset, field.width, field.big_endian), access: field.access, target };
            let bucket = self.components[base].buckets.entry(fact.label).or_default();
            if direct {
                bucket.own(fact, &mut self.pending, work)?;
            }
            bucket.add_super(fact, &mut self.pending, work)
        })();
        self.failed = result.is_err();
        result
    }

    /// Drain all work and return exact variance pairs first proved since the
    /// previous drain, including pairs that were already seed subtype edges.
    pub(super) fn run(&mut self, work: &mut FieldWork) -> Result<Subtypes, String> {
        self.check_live()?;
        let result = self.drain(work);
        self.failed = result.is_err();
        result
    }

    fn check_live(&self) -> Result<(), String> {
        if self.failed {
            return Err("field closure cannot continue after a budget error".into());
        }
        Ok(())
    }

    fn drain(&mut self, work: &mut FieldWork) -> Result<Subtypes, String> {
        let mut delta = Subtypes::new();
        loop {
            // Apply newly discovered variance before copying more fields, so
            // cycles condense as soon as both directions have been proved.
            if let Some(edge) = self.pending.edges.pop_front() {
                let from = self.root(edge.0, work)?;
                let to = self.root(edge.1, work)?;
                self.add_edge(from, to, work)?;
                // Transfer the outstanding edge delta's row to the output.
                delta.insert(edge);
            } else if let Some(fact) = self.pending.fields.pop_front() {
                self.pending.rows -= 1;
                self.propagate(fact, work)?;
            } else {
                self.pending.rows -= delta.len();
                return Ok(delta);
            }
        }
    }

    fn root(&mut self, node: Node, work: &mut FieldWork) -> Result<usize, String> {
        work.charge(1, STAGE)?;
        let mut base = self.component_of[node.0];
        while self.components[base].parent != base {
            work.charge(1, STAGE)?;
            let parent = self.components[base].parent;
            self.components[base].parent = self.components[parent].parent;
            base = parent;
        }
        self.component_of[node.0] = base;
        Ok(base)
    }

    fn link(&mut self, from: usize, to: usize) -> Result<bool, String> {
        debug_assert!(self.components[from].rank < self.components[to].rank);
        if self.components[from].outgoing.contains(&to) {
            return Ok(false);
        }
        self.pending.reserve(1)?;
        self.components[from].outgoing.insert(to);
        self.components[to].incoming.insert(from);
        Ok(true)
    }

    fn add_edge(&mut self, from: usize, to: usize, work: &mut FieldWork) -> Result<(), String> {
        if from == to {
            return Ok(());
        }
        if self.components[from].rank > self.components[to].rank
            && let Some(survivor) = self.reorder(from, to, work)?
        {
            return self.merge(survivor, work);
        }
        if self.link(from, to)? {
            self.backfill(from, to, work)?;
        }
        Ok(())
    }

    fn backfill(&mut self, from: usize, to: usize, work: &mut FieldWork) -> Result<(), String> {
        let [receiver, source] = self.components.get_disjoint_mut([from, to]).expect("quotient edge");
        for fact in source.supers(from) {
            receiver.add_super(fact, &mut self.pending, work)?;
        }
        Ok(())
    }

    fn propagate(&mut self, fact: Fact, work: &mut FieldWork) -> Result<(), String> {
        work.charge(1, STAGE)?;
        let (before, tail) = self.components.split_at_mut(fact.base);
        let (source, after) = tail.split_first_mut().expect("field component");
        if source.parent != fact.base {
            // Merging requeues newly acquired super facts at the survivor.
            return Ok(());
        }
        for &base in &source.incoming {
            let receiver = if base < fact.base {
                &mut before[base]
            } else {
                &mut after[base - fact.base - 1]
            };
            receiver.add_super(Fact { base, ..fact }, &mut self.pending, work)?;
        }
        Ok(())
    }

    // A backward edge from `from` to `to` can only affect the closed rank
    // interval [to, from]. F reaches forward from `to`, B backwards from
    // `from`; exactly F ∩ B becomes strongly connected after insertion.
    fn reorder(&mut self, from: usize, to: usize, work: &mut FieldWork) -> Result<Option<usize>, String> {
        self.affected.clear();
        let high = self.components[from].rank;
        let low = self.components[to].rank;
        self.visit(to, high, FORWARD, work)?;
        self.visit(from, low, BACKWARD, work)?;
        let visits = self.affected.len();
        // Charge sorting and the following linear passes before updating ranks.
        let levels = (usize::BITS - visits.leading_zeros()) as usize;
        work.charge(visits.saturating_mul(levels + 5), STAGE)?;
        self.affected.sort_unstable();
        self.affected.dedup();
        let survivor = self.affected.iter().map(|&(_, id)| id)
            .filter(|&id| self.marks[id] == BOTH)
            .max_by_key(|&id| self.components[id].size);

        // Use the lowest affected ranks for B\F and the highest for F\B,
        // preserving order within each. Neither group crosses an unaffected
        // prerequisite in its direction of motion. The SCC takes a middle rank.
        let mut left = 0;
        let mut right = self.affected.len();
        for &(_, id) in &self.affected {
            if self.marks[id] == BACKWARD {
                self.components[id].rank = self.affected[left].0;
                left += 1;
            }
        }
        for &(_, id) in self.affected.iter().rev() {
            if self.marks[id] == FORWARD {
                right -= 1;
                self.components[id].rank = self.affected[right].0;
            }
        }
        if let Some(survivor) = survivor {
            self.components[survivor].rank = self.affected[left].0;
            for &(_, id) in &self.affected {
                if id != survivor && self.marks[id] == BOTH {
                    self.components[id].parent = survivor;
                    self.components[survivor].size += self.components[id].size;
                }
            }
        }
        for &(_, id) in &self.affected {
            self.marks[id] = 0;
        }
        Ok(survivor)
    }

    fn visit(&mut self, start: usize, bound: usize, direction: u8, work: &mut FieldWork) -> Result<(), String> {
        work.charge(1, STAGE)?;
        let forward = direction == FORWARD;
        let mut cursor = self.affected.len();
        self.marks[start] |= direction;
        self.affected.push((self.components[start].rank, start));
        while let Some(&(_, id)) = self.affected.get(cursor) {
            cursor += 1;
            let c = &self.components[id];
            let neighbors = if forward { &c.outgoing } else { &c.incoming };
            work.charge(1usize.saturating_add(neighbors.len()), STAGE)?;
            for &next in neighbors {
                let rank = self.components[next].rank;
                let in_range = if forward { rank <= bound } else { rank >= bound };
                if in_range && self.marks[next] & direction == 0 {
                    self.marks[next] |= direction;
                    self.affected.push((rank, next));
                }
            }
        }
        Ok(())
    }

    fn merge(&mut self, survivor: usize, work: &mut FieldWork) -> Result<(), String> {
        for i in 0..self.affected.len() {
            let (_, dead) = self.affected[i];
            if dead == survivor || self.components[dead].parent != survivor {
                continue;
            }
            self.redirect(dead, survivor, work)?;
        }
        for i in 0..self.affected.len() {
            let (_, dead) = self.affected[i];
            if dead == survivor || self.components[dead].parent != survivor {
                continue;
            }
            self.merge_fields(dead, survivor, work)?;
        }
        Ok(())
    }

    fn redirect(&mut self, dead: usize, survivor: usize, work: &mut FieldWork) -> Result<(), String> {
        for to in std::mem::take(&mut self.components[dead].outgoing) {
            work.charge(1, STAGE)?;
            self.components[to].incoming.remove(&dead);
            self.pending.rows -= 1;
            if to != survivor && self.components[to].parent == to {
                // The old edge already copied these super facts to `dead`,
                // except for pending deltas which will now find `survivor`.
                self.link(survivor, to)?;
            }
        }
        for from in std::mem::take(&mut self.components[dead].incoming) {
            work.charge(1, STAGE)?;
            self.components[from].outgoing.remove(&dead);
            self.pending.rows -= 1;
            if from != survivor && self.components[from].parent == from && self.link(from, survivor)? {
                self.backfill(from, survivor, work)?;
            }
        }
        Ok(())
    }

    fn merge_fields(&mut self, dead: usize, survivor: usize, work: &mut FieldWork) -> Result<(), String> {
        use std::collections::btree_map::Entry;

        for (label, bucket) in std::mem::take(&mut self.components[dead].buckets) {
            work.charge(1, STAGE)?;
            match self.components[survivor].buckets.entry(label) {
                Entry::Vacant(slot) => {
                    // A whole bucket can move without repeating its joins;
                    // every super row is a new delta for the survivor's predecessors.
                    let count = bucket.supers.iter().map(BTreeSet::len).sum();
                    work.charge(count, STAGE)?;
                    self.pending.reserve(count)?;
                    self.pending.fields.extend(bucket.super_facts(survivor, label));
                    slot.insert(bucket);
                }
                Entry::Occupied(mut slot) => {
                    let into = slot.get_mut();
                    for (targets, access) in bucket.own.into_iter().zip(ACCESSES) {
                        for target in targets {
                            self.pending.rows -= 1;
                            into.own(Fact { base: survivor, label, access, target }, &mut self.pending, work)?;
                        }
                    }
                    for (targets, access) in bucket.supers.into_iter().zip(ACCESSES) {
                        for target in targets {
                            self.pending.rows -= 1;
                            into.add_super(Fact { base: survivor, label, access, target }, &mut self.pending, work)?;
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
            while self.components[root].parent != root {
                root = self.components[root].parent;
            }
            self.components[root].supers(root).map(move |fact| {
                let (offset, width, big_endian) = fact.label;
                (Node(base), Field { offset, width, access: fact.access, big_endian }, fact.target)
            })
        }).collect()
    }
}

// Iterative Kosaraju. The reverse-finish pass produces components in
// topological order (from subtype towards supertype).
fn initial_components(count: usize, sub: &Subtypes) -> (Vec<usize>, Vec<Component>) {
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
    let mut component_of = vec![usize::MAX; count];
    let mut sizes = Vec::new();
    let mut stack = Vec::new();
    for start in finished.into_iter().rev() {
        if component_of[start] != usize::MAX {
            continue;
        }
        let component = sizes.len();
        let mut size = 0;
        component_of[start] = component;
        stack.push(start);
        while let Some(id) = stack.pop() {
            size += 1;
            for &next in &incoming[id] {
                if component_of[next] == usize::MAX {
                    component_of[next] = component;
                    stack.push(next);
                }
            }
        }
        sizes.push(size);
    }
    drop(incoming);
    let components = sizes.into_iter().enumerate().map(|(id, size)| Component::new(id, size)).collect();
    (component_of, components)
}
