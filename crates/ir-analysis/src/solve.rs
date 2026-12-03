//! Finite Retypd-style closure over the observed nodes and field labels.
use egglog::{CommandOutput, EGraph, Error, FullState, Read, Value, Write, prelude::run_ruleset};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap, btree_map::Entry},
};

use crate::model::{AccessKind, Affine, AffineKind, Field, Graph, Inferred, Node, Tag, Witnesses};

use crate::timing::{KernelPhases, Timer};

mod evidence;
mod shape;
pub(crate) use shape::Disjoint;

// A projection is keyed by (base, access, offset, width), with access 0 = load, 1 = store.
// Sub holds generating edges, not all reachable pairs. Carry observed projections through
// those edges so that only paths relevant to variance are explored.
const RULES: &str = r#"
(relation Sub (i64 i64))
(relation Variance (i64 i64))
(relation FieldEdge (i64 i64 i64 i64 i64))
(relation SuperField (i64 i64 i64 i64 i64))

(rule ((FieldEdge a k o w x)) ((SuperField a k o w x)))
(rule ((Sub a b) (SuperField b k o w x)) ((SuperField a k o w x)))

; Meet inherited supertype witnesses only at an observed projection of the same access.
; Two inherited loads (or two inherited stores) have no variance relation to each other.
(rule ((FieldEdge a 0 o w x) (SuperField a 0 o w y) (!= x y)) ((Variance x y)))
(rule ((FieldEdge a 1 o w x) (SuperField a 1 o w y) (!= x y)) ((Variance y x)))

; A common subtype p can accept a store through a and supply a load through b:
; a.store <: p.store <: p.load <: b.load. Neither missing projection needs a fresh node.
(rule ((SuperField p 1 o w x) (SuperField p 0 o w y) (!= x y)) ((Variance x y)))
(rule ((Variance a b)) ((Sub a b)))
"#;

// Logical storage/work units, not allocator byte or wall-clock limits. A solve either
// reaches the original fixpoint and builds all sketches or returns a budget diagnostic.
#[derive(Clone, Copy)]
struct FieldLimits {
    relation_rows: usize,
    projection_rows: usize,
    shape_slots: usize,
    work: usize,
}

const FIELD_LIMITS: FieldLimits = FieldLimits {
    relation_rows: 1_000_000,
    projection_rows: 1_000_000,
    shape_slots: 1_000_000,
    work: 16_000_000,
};

struct FieldWork {
    limit: usize,
    remaining: usize,
}

impl FieldWork {
    fn charge(&mut self, units: usize, stage: &str) -> Result<(), String> {
        self.remaining = self.remaining.checked_sub(units).ok_or_else(|| {
            format!("{stage} exceeds analysis field work budget ({} units)", self.limit)
        })?;
        Ok(())
    }
}

fn relation_space(rows: usize, limit: usize) -> Result<(), String> {
    if rows > limit {
        return Err(format!(
            "egglog field closure exceeds analysis relation budget ({limit} live rows and candidate inserts)"
        ));
    }
    Ok(())
}

fn projection_space(rows: usize, limit: usize) -> Result<(), String> {
    if rows > limit {
        return Err(format!(
            "affine field projection exceeds analysis observation budget ({limit} rows)"
        ));
    }
    Ok(())
}

type Observation = (Node, Field, Node);
type Subtypes = BTreeSet<(Node, Node)>;

pub(crate) struct Saturation<'a> {
    pub types: Vec<Inferred>,
    pub subtypes: Cow<'a, Subtypes>,
}

/// Saturate the graph, returning one sketch per input node. Edges refer to those same
/// nodes, so recursive shapes remain finite. Scalar evidence is not checked for consistency.
pub fn solve(g: &Graph) -> Result<Vec<Inferred>, String> {
    Ok(saturate(g)?.types)
}

pub(crate) fn saturate(g: &Graph) -> Result<Saturation<'_>, String> {
    saturate_profiled(g, None)
}

pub(crate) fn saturate_profiled<'g>(g: &'g Graph, phases: Option<&mut KernelPhases>) -> Result<Saturation<'g>, String> {
    solve_with(g, FIELD_LIMITS, phases)
}

#[cfg(test)]
fn saturate_with_limits(g: &Graph, limits: FieldLimits) -> Result<Saturation<'_>, String> {
    solve_with(g, limits, None)
}

fn solve_with<'g>(g: &'g Graph, limits: FieldLimits, mut phases: Option<&mut KernelPhases>) -> Result<Saturation<'g>, String> {
    validate(g)?;
    let mut types = Vec::new();
    types
        .try_reserve_exact(g.count)
        .map_err(|error| format!("allocating sketches for {} nodes: {error}", g.count))?;
    types.resize_with(g.count, Inferred::default);
    let mut subtypes = Cow::Borrowed(&g.subtypes);
    add_affine_identities(&g.affines, &mut subtypes);
    if !g.fields.is_empty() {
        let projected = saturate_fields(g, &mut subtypes, limits, phases.as_deref_mut())?;
        let _record = Timer::new(phases.as_deref_mut().map(|p| &mut p.sketch_record));
        shape::record(g, &subtypes, &projected, &mut types, limits.shape_slots)?;
    }
    let _evidence = Timer::new(phases.map(|p| &mut p.scalar_evidence));
    evidence::propagate(g, &subtypes, &mut types);
    Ok(Saturation { types, subtypes })
}

fn saturate_fields(
    g: &Graph,
    subtypes: &mut Cow<'_, Subtypes>,
    limits: FieldLimits,
    mut phases: Option<&mut KernelPhases>,
) -> Result<Projected, String> {
    let mut work = FieldWork {
        limit: limits.work,
        remaining: limits.work,
    };
    // One observed target cannot generate variance, even after address projection.
    if g.fields.len() == 1 {
        return if g.affines.is_empty() {
            Ok(Projected::default())
        } else {
            let _affine = Timer::new(phases.map(|p| &mut p.affine_projection));
            project_fields(g, subtypes, limits, &mut work)
        };
    }
    let setup = Timer::new(phases.as_deref_mut().map(|p| &mut p.rule_setup));
    let mut seed_rows = subtypes.len().saturating_add(g.fields.len());
    relation_space(seed_rows, limits.relation_rows)?;
    let mut db = EGraph::default().with_num_threads(1);
    db.parse_and_run_program(Some("subtyping.egg".into()), RULES)
        .map_err(egg_error)?;
    db.update(|mut state| {
        for &(sub, sup) in subtypes.iter() {
            state.add("Sub", (sub.0 as i64, sup.0 as i64))?;
        }
        add_chain_shortcuts(g, |sub, sup| {
            seed_rows += 1;
            relation_space(seed_rows, limits.relation_rows).map_err(Error::BackendError)?;
            state.add("Sub", (sub.0 as i64, sup.0 as i64))?;
            Ok(())
        })?;
        for &observation in &g.fields {
            add_field(&mut state, "FieldEdge", observation)?;
        }
        Ok(())
    })
    .map_err(egg_error)?;
    drop(setup);
    let mut projected = Projected::default();
    loop {
        if !g.affines.is_empty() {
            let _affine = Timer::new(phases.as_deref_mut().map(|p| &mut p.affine_projection));
            let next = project_fields(g, subtypes, limits, &mut work)?;
            let relation_rows = db.num_tuples();
            db.update(|mut state| projected.merge(next, &mut state, limits, relation_rows))
                .map_err(egg_error)?;
        }
        let _variance = Timer::new(phases.as_deref_mut().map(|p| &mut p.variance_closure));
        run_field_closure(&mut db, limits.relation_rows, &mut work)?;
        let before = subtypes.len();
        db.read(|state| {
            read_relation(&state, "Variance", |[a, b]| {
                insert_subtype(subtypes, (node_id(a)?, node_id(b)?));
                Ok(())
            })
        })
        .map_err(egg_error)?;
        if subtypes.len() == before || g.affines.is_empty() {
            break;
        }
    }

    Ok(projected)
}

fn project_fields(
    g: &Graph,
    subtypes: &Subtypes,
    limits: FieldLimits,
    work: &mut FieldWork,
) -> Result<Projected, String> {
    work.charge(
        g.count
            .saturating_add(subtypes.len())
            .saturating_add(g.affines.len())
            .saturating_add(g.fields.len()),
        "affine field projection",
    )?;
    AddressGraph::new(g.count, subtypes, &g.affines).project(g, limits.projection_rows, work)
}

fn run_field_closure(db: &mut EGraph, limit: usize, work: &mut FieldWork) -> Result<(), String> {
    loop {
        let sub = db.get_size("Sub");
        let fields = db.get_size("FieldEdge");
        let supers = db.get_size("SuperField");
        let variance = db.get_size("Variance");
        let rows = sub + fields + supers + variance;
        relation_space(rows, limit)?;
        work.charge(rows, "egglog field closure")?;

        // Each rule emits one row per match, from the tables at the start of this
        // round. Semi-naive timestamp partitions only reduce this bound. A check
        // after running would be too late: the backend can stage the whole join.
        let unary = fields + variance;
        let coarse = unary
            .saturating_add(sub.saturating_add(fields).saturating_mul(supers))
            .saturating_add((supers / 2).saturating_mul(supers - supers / 2));
        let matches = if coarse <= (limit - rows).min(work.remaining) {
            coarse
        } else {
            // Tighten by the actual join keys, not weak components or all nodes.
            // Disjoint labels/bases therefore do not pay for each other's products.
            db.read(|state| field_join_bound(&state, unary)).map_err(egg_error)?
        };
        relation_space(rows.saturating_add(matches), limit)?;
        work.charge(matches, "egglog field closure")?;

        let output = run_ruleset(db, "").map_err(egg_error)?;
        let [CommandOutput::RunSchedule(report)] = output.as_slice() else {
            return Err("egglog subtyping: expected one field-round report".into());
        };
        // The preflight reserves the upper bound. Carry only the reported
        // matches (plus the row scan charged above) into the cumulative budget.
        let executed: usize = report.num_matches_per_rule.values().sum();
        work.remaining += matches
            .checked_sub(executed)
            .ok_or("egglog field closure exceeded its preflight match bound")?;
        if !report.updated {
            return Ok(());
        }
    }
}

// Mirrors RULES without materializing matches. Counting self-pairs and matches
// that would reinsert an existing row keeps this an upper bound on staged work.
fn field_join_bound<'a, 'db: 'a>(
    state: &impl Read<'a, 'db>,
    mut matches: usize,
) -> Result<usize, Error> {
    let mut bases = HashMap::<_, usize>::new();
    let mut labels = HashMap::<_, [usize; 2]>::new();
    read_relation(state, "SuperField", |[base, access, offset, width, _]| {
        *bases.entry(base).or_default() += 1;
        labels.entry([base, offset, width]).or_default()[access as usize] += 1;
        Ok(())
    })?;
    for &[loads, stores] in labels.values() {
        matches = matches.saturating_add(loads.saturating_mul(stores));
    }
    read_relation(state, "Sub", |[_, sup]| {
        matches = matches.saturating_add(bases.get(&sup).copied().unwrap_or_default());
        Ok(())
    })?;
    read_relation(state, "FieldEdge", |[base, access, offset, width, _]| {
        if let Some(counts) = labels.get(&[base, offset, width]) {
            matches = matches.saturating_add(counts[access as usize]);
        }
        Ok(())
    })?;
    Ok(matches)
}

fn add_field(
    state: &mut FullState<'_, '_>,
    relation: &str,
    (base, field, target): Observation,
) -> Result<(), Error> {
    state.add(
        relation,
        (
            base.0 as i64,
            i64::from(field.access == AccessKind::Store),
            field.offset,
            i64::from(field.width.bits()),
            target.0 as i64,
        ),
    )?;
    Ok(())
}

fn insert_subtype(subtypes: &mut Cow<'_, Subtypes>, edge: (Node, Node)) {
    if !subtypes.contains(&edge) {
        subtypes.to_mut().insert(edge);
    }
}

fn add_affine_identities(affines: &BTreeSet<Affine>, subtypes: &mut Cow<'_, Subtypes>) {
    let mut incoming = BTreeMap::new();
    for &a in affines.iter().filter(|a| a.kind == AffineKind::Exact) {
        if a.identity() && a.base != a.result {
            insert_subtype(subtypes, (a.base, a.result));
        }
        incoming
            .entry((a.width, a.result))
            .and_modify(|edge| *edge = None)
            .or_insert(Some(a));
    }

    // On a chain of same-width exact definitions, a repeated modular displacement
    // proves that the later value equals its ancestor. Match along that path only:
    // do not conflate distinct projections of a common base or any control-flow join.
    let mut children = BTreeMap::<_, Vec<Affine>>::new();
    for a in incoming.values().flatten() {
        children.entry((a.width, a.base)).or_default().push(*a);
    }
    let mut path = BTreeMap::new();
    let mut stack = Vec::new();
    for &(width, root) in children.keys() {
        if matches!(incoming.get(&(width, root)), Some(Some(_))) {
            // This node is already on an acyclic chain, or belongs to a cycle
            // with no exact-only root; cyclic projection handles the latter.
            continue;
        }
        path.clear();
        path.insert(0i64, root);
        stack.push((0, None, children[&(width, root)].iter()));
        while let Some((offset, previous, next)) = stack.last_mut() {
            if let Some(&a) = next.next() {
                let offset = a.shift(*offset);
                let previous = path.insert(offset, a.result);
                if let Some(base) = previous
                    && base != a.result
                {
                    insert_subtype(subtypes, (base, a.result));
                }
                if let Some(next) = children.get(&(width, a.result)) {
                    stack.push((offset, previous, next.iter()));
                } else if let Some(base) = previous {
                    path.insert(offset, base);
                } else {
                    path.remove(&offset);
                }
            } else {
                if let Some(base) = *previous {
                    path.insert(*offset, base);
                } else {
                    path.remove(offset);
                }
                stack.pop();
            }
        }
    }
}

#[derive(Default)]
struct Projected {
    direct: BTreeMap<Observation, Witnesses>,
    inherited: BTreeMap<Observation, Witnesses>,
    sketches: BTreeMap<Observation, Witnesses>,
}

impl Projected {
    fn merge(
        &mut self,
        next: Self,
        state: &mut FullState<'_, '_>,
        limits: FieldLimits,
        mut relation_rows: usize,
    ) -> Result<(), Error> {
        let mut rows = self.direct.len() + self.inherited.len() + self.sketches.len();
        for (old, new, relation) in [
            (&mut self.direct, next.direct, Some("FieldEdge")),
            (&mut self.inherited, next.inherited, Some("SuperField")),
            (&mut self.sketches, next.sketches, None),
        ] {
            for (observation, origins) in new {
                match old.entry(observation) {
                    Entry::Vacant(slot) => {
                        rows += 1;
                        projection_space(rows, limits.projection_rows).map_err(Error::BackendError)?;
                        if let Some(relation) = relation {
                            relation_rows += 1;
                            relation_space(relation_rows, limits.relation_rows)
                                .map_err(Error::BackendError)?;
                            add_field(state, relation, observation)?;
                        }
                        slot.insert(origins);
                    }
                    Entry::Occupied(mut slot) => {
                        slot.get_mut().merge(&origins);
                    }
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum ProjectionKind {
    Direct,
    Inherited,
    Aligned,
    Logical,
}

#[derive(Clone, Copy)]
struct Step<'a> {
    to: Node,
    affine: Option<&'a Affine>,
}

impl Step<'_> {
    fn shifts(self) -> bool {
        self.affine
            .is_some_and(|a| a.kind != AffineKind::Alignment && a.shift(0) != 0)
    }

    fn translate(self, offset: i64, kind: ProjectionKind) -> Option<(i64, ProjectionKind)> {
        use ProjectionKind::{Aligned, Direct, Inherited, Logical};
        match self.affine {
            None if kind == Aligned => None,
            None if kind == Logical => Some((offset, Logical)),
            None => Some((offset, Inherited)),
            Some(a) if a.kind == AffineKind::Exact => Some((a.shift(offset), kind)),
            Some(a) if a.kind == AffineKind::AbiWord && kind == Aligned => None,
            Some(a) if a.kind == AffineKind::AbiWord => {
                // A native-width suffix must not be reduced modulo the word;
                // it can move an otherwise canonical address out of the object.
                let extension = 64 - a.width.bits();
                if (offset << extension) >> extension != offset {
                    return None;
                }
                let sum = offset.checked_add(a.delta)?;
                (a.shift(offset) == sum).then_some((sum, Logical))
            }
            Some(_) if kind == Direct || kind == Aligned => Some((offset, Aligned)),
            Some(_) => None,
        }
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Demand {
    at: Node,
    offset: i64,
    kind: ProjectionKind,
    widened: bool,
}

struct Frame {
    demand: Demand,
    cursor: usize,
    visit: usize,
    // Ancestor cuts encountered in this subtree, including hits on scoped memo entries.
    blockers: BTreeSet<usize>,
}

impl Frame {
    fn new(demand: Demand, visit: usize) -> Self {
        Self {
            demand,
            cursor: 0,
            visit,
            blockers: BTreeSet::new(),
        }
    }

    fn inherit(&mut self, mut child: BTreeSet<usize>) {
        // Move the larger tree; only reinsert the smaller side. A backedge
        // records one depth at the tip, not one update per intervening frame.
        if self.blockers.len() < child.len() {
            std::mem::swap(&mut self.blockers, &mut child);
        }
        for depth in child {
            self.blockers.insert(depth);
        }
    }
}

#[derive(Clone, Copy)]
enum Scope {
    Global,
    // The visit stamp distinguishes unrelated DFS branches at the same depth.
    Under { depth: usize, visit: usize },
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Cycle {
    NoShift,
    // Every internal affine edge leaves this node in projection direction.
    // Before reaching it, internal paths consist solely of subtype copies.
    OneSource(Node),
    General,
}

struct AddressGraph<'a> {
    backward: Vec<Vec<Step<'a>>>,
    component: Vec<usize>,
    cycles: Vec<Cycle>,
}

impl<'a> AddressGraph<'a> {
    fn new(count: usize, subtypes: &Subtypes, affines: &'a BTreeSet<Affine>) -> Self {
        let mut backward = vec![vec![]; count];
        let mut forward = vec![vec![]; count];
        for (base, result, affine) in subtypes
            .iter()
            .map(|&(a, b)| (a, b, None))
            .chain(affines.iter().map(|a| (a.base, a.result, Some(a))))
        {
            backward[result.0].push(Step { to: base, affine });
            forward[base.0].push(result);
        }

        // Only a supertype of an affine result can project through that relation.
        let mut relevant = vec![false; count];
        let mut pending = Vec::new();
        let mut finished = Vec::new();
        for seed in affines.iter().map(|a| a.result) {
            if std::mem::replace(&mut relevant[seed.0], true) {
                continue;
            }
            pending.push((seed, forward[seed.0].iter()));
            while let Some((at, edges)) = pending.last_mut() {
                if let Some(&next) = edges.next() {
                    if !std::mem::replace(&mut relevant[next.0], true) {
                        pending.push((next, forward[next.0].iter()));
                    }
                } else {
                    finished.push(*at);
                    pending.pop();
                }
            }
        }

        let mut component = vec![usize::MAX; count];
        let mut cycles = Vec::new();
        let mut members = Vec::new();
        for seed in finished.into_iter().rev() {
            if component[seed.0] != usize::MAX {
                continue;
            }
            let id = cycles.len();
            let mut sources = Cycle::NoShift;
            let mut displaces = false;
            component[seed.0] = id;
            members.push(seed);
            while let Some(at) = members.pop() {
                for step in &backward[at.0] {
                    if relevant[step.to.0] && component[step.to.0] == usize::MAX {
                        component[step.to.0] = id;
                        members.push(step.to);
                    }
                    if component[step.to.0] == id && step.affine.is_some() {
                        displaces |= step.shifts();
                        sources = match sources {
                            Cycle::NoShift => Cycle::OneSource(at),
                            Cycle::OneSource(n) if n == at => sources,
                            Cycle::OneSource(_) | Cycle::General => Cycle::General,
                        };
                    }
                }
            }
            cycles.push(if displaces { sources } else { Cycle::NoShift });
        }
        Self {
            backward,
            component,
            cycles,
        }
    }

    fn project(&self, g: &Graph, limit: usize, work: &mut FieldWork) -> Result<Projected, String> {
        // Acyclic joins can also have exponentially many candidate offsets. Fail
        // explicitly on such inputs rather than conflating independent paths.
        const MAX_DEMANDS: usize = 1_000_000;
        let mut remaining = MAX_DEMANDS;
        let mut out = Projected::default();
        let mut rows = 0;
        let mut pending = Vec::new();
        // A completed demand covers another visit with additional blocked paths:
        // widening only removes transitions. It does NOT cover a visit that can
        // bypass one of its original blockers. Keep the result until the deepest
        // such ancestor leaves the stack (all shallower ancestors stay with it).
        let mut memo = BTreeMap::new();
        let mut on_path = vec![None; self.component.len()];
        for observation @ &(at, field, target) in &g.fields {
            if self.component[at.0] == usize::MAX {
                continue;
            }
            let origins = g.field_origins.get(observation);
            memo.clear();
            debug_assert!(pending.is_empty());
            let seed = Demand {
                at,
                offset: field.offset,
                kind: ProjectionKind::Direct,
                widened: false,
            };
            if self.cycles[self.component[at.0]] == Cycle::General {
                on_path[at.0] = Some(0);
            } else {
                memo.insert(seed, Scope::Global);
            }
            work.charge(self.backward[at.0].len(), "affine field projection")?;
            pending.push(Frame::new(seed, remaining));
            while !pending.is_empty() {
                let tip = pending.len() - 1;
                let frame = &mut pending[tip];
                let d = frame.demand;
                let here = self.component[d.at.0];
                if let Some(&step) = self.backward[d.at.0].get(frame.cursor) {
                    frame.cursor += 1;
                    let there = self.component[step.to.0];
                    let same = here == there;
                    if same && d.widened && step.shifts() {
                        continue;
                    }
                    let Some((offset, kind)) = step.translate(d.offset, d.kind) else {
                        continue;
                    };
                    if step.affine.is_some() {
                        let dest = match kind {
                            ProjectionKind::Direct => &mut out.direct,
                            ProjectionKind::Inherited => &mut out.inherited,
                            ProjectionKind::Aligned | ProjectionKind::Logical => &mut out.sketches,
                        };
                        let witness = match dest.entry((step.to, Field { offset, ..field }, target)) {
                            Entry::Occupied(slot) => slot.into_mut(),
                            Entry::Vacant(slot) => {
                                rows += 1;
                                projection_space(rows, limit)?;
                                slot.insert(Witnesses::default())
                            }
                        };
                        if let Some(origins) = origins {
                            witness.merge(origins);
                        }
                    }
                    if there == usize::MAX {
                        continue;
                    }
                    // Copy-only cycles before the sole affine source need no
                    // path history. After leaving it, another shift would have
                    // to revisit it first, so zero-step closure suffices.
                    let mut closed =
                        same && (d.widened || self.cycles[here] == Cycle::OneSource(d.at));
                    if same
                        && !closed
                        && let Some(depth) = on_path[step.to.0]
                    {
                        frame.blockers.insert(depth);
                        closed = true;
                    }
                    let next = Demand {
                        at: step.to,
                        offset,
                        kind,
                        widened: closed,
                    };
                    match memo.get(&next).copied() {
                        Some(Scope::Global) => continue,
                        Some(Scope::Under { depth, visit })
                            if pending.get(depth).is_some_and(|f| f.visit == visit) =>
                        {
                            pending[tip].blockers.insert(depth);
                            continue;
                        }
                        _ => {}
                    }
                    remaining = remaining
                        .checked_sub(1)
                        .ok_or("affine field projection exceeds analysis state budget")?;
                    work.charge(self.backward[next.at.0].len(), "affine field projection")?;
                    if self.cycles[there] == Cycle::General && !closed {
                        on_path[step.to.0] = Some(pending.len());
                    } else {
                        memo.insert(next, Scope::Global);
                    }
                    pending.push(Frame::new(next, remaining));
                } else {
                    let mut blockers = std::mem::take(&mut frame.blockers);
                    pending.pop();
                    if self.cycles[here] == Cycle::General && !d.widened {
                        on_path[d.at.0] = None;
                        // This traversal recreates its own cut; only strict
                        // ancestors constrain reuse by another branch.
                        blockers.remove(&pending.len());
                        let scope = blockers
                            .last()
                            .map_or(Scope::Global, |&depth| Scope::Under {
                                depth,
                                visit: pending[depth].visit,
                            });
                        memo.insert(d, scope);
                        if let Some(parent) = pending.last_mut() {
                            parent.inherit(blockers);
                        }
                    }
                }
            }
        }
        Ok(out)
    }
}

// Egglog propagates supertype projections one edge per round. Along an unbranched path, add a link
// for each aligned interval of length 2, 4, 8, ... . These are existing subtype paths,
// not new variance constraints. A path of n edges needs fewer than n shortcuts, and any
// segment within it decomposes into O(log n) intervals (including single edges).
fn add_chain_shortcuts(
    g: &Graph,
    mut insert: impl FnMut(Node, Node) -> Result<(), Error>,
) -> Result<(), Error> {
    if g.subtypes.len() < 2 {
        return Ok(());
    }

    #[derive(Clone, Copy, Default)]
    enum Successor {
        #[default]
        None,
        One(Node),
        Multiple,
    }

    let mut next = vec![Successor::None; g.count];
    for &(sub, sup) in &g.subtypes {
        if sub != sup {
            next[sub.0] = match next[sub.0] {
                Successor::None => Successor::One(sup),
                Successor::One(_) | Successor::Multiple => Successor::Multiple,
            };
        }
    }
    let mut incoming = vec![0u8; g.count];
    for link in &next {
        if let Successor::One(sup) = *link {
            incoming[sup.0] = incoming[sup.0].saturating_add(1);
        }
    }

    // Visit paths from their heads or merge points, then any remaining isolated cycles.
    // Taking each link once also ensures that a cycle terminates at the starting node.
    for start in (0..g.count).filter(|&n| incoming[n] != 1).chain(0..g.count) {
        if !matches!(next[start], Successor::One(_)) {
            continue;
        }
        let mut at = Node(start);
        // Entry k holds the last endpoint aligned to an interval of length 2^(k+1).
        let mut ends = [at; usize::BITS as usize - 1];
        let mut len = 0usize;
        while let Successor::One(to) = std::mem::take(&mut next[at.0]) {
            len += 1;
            for end in &mut ends[..len.trailing_zeros() as usize] {
                if *end != to {
                    insert(*end, to)?;
                }
                *end = to;
            }
            if incoming[to.0] != 1 {
                break;
            }
            at = to;
        }
    }
    Ok(())
}

fn validate(g: &Graph) -> Result<(), String> {
    let check = |Node(id)| {
        if id < g.count {
            Ok(())
        } else {
            Err(format!("graph node {id} is outside 0..{}", g.count))
        }
    };
    for &(sub, sup) in &g.subtypes {
        check(sub)?;
        check(sup)?;
    }
    for &(base, _, target) in &g.fields {
        check(base)?;
        check(target)?;
    }
    for &a in &g.affines {
        check(a.base)?;
        check(a.result)?;
        if a.width.bits() > 64 || (a.kind == AffineKind::Alignment && a.delta != 0) {
            return Err(format!("invalid affine displacement: {a:?}"));
        }
    }
    for &(node, _) in g.requires.iter().chain(&g.produces) {
        check(node)?;
    }
    for &(node, _) in g.tag_origins.keys() {
        check(node)?;
    }
    for &(base, _, target) in g.field_origins.keys() {
        check(base)?;
        check(target)?;
    }
    for &(narrow, wide, tag) in &g.extensions {
        check(narrow)?;
        check(wide)?;
        if !matches!(tag, Tag::Signed | Tag::Unsigned) {
            return Err(format!("invalid extension tag: {tag:?}"));
        }
    }
    i64::try_from(g.count)
        .map(|_| ())
        .map_err(|_| format!("too many graph nodes: {}", g.count))
}

fn egg_error(error: Error) -> String {
    format!("egglog subtyping: {error}")
}

fn node_id(id: i64) -> Result<Node, String> {
    usize::try_from(id)
        .map(Node)
        .map_err(|_| format!("invalid inferred node {id}"))
}

fn read_relation<'a, 'db: 'a, const N: usize>(
    state: &impl Read<'a, 'db>,
    name: &str,
    mut visit: impl FnMut([i64; N]) -> Result<(), String>,
) -> Result<(), Error> {
    let mut result = Ok(());
    state.constructor_enodes_while(name, |row| {
        result = <&[Value; N]>::try_from(row.children)
            .map_err(|_| format!("unexpected arity for {name}"))
            .and_then(|columns| visit(columns.map(|column| state.value_to_base(column))));
        result.is_ok()
    })?;
    result.map_err(Error::BackendError)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Origin;
    use arch_gba::ARM;
    use ir_core::{
        ast::{BlockId, Width},
        provenance::{Address, Site},
    };

    fn load(offset: i64) -> Field {
        Field {
            offset,
            width: Width::B32,
            access: AccessKind::Load,
        }
    }

    fn check_budget(g: &Graph, limits: FieldLimits, diagnostic: &str) {
        match saturate_with_limits(g, limits) {
            Ok(_) => panic!("expected {diagnostic}"),
            Err(error) => assert!(error.contains(diagnostic), "{error}"),
        }
    }

    #[test]
    fn variance_preflights_the_store_load_join_but_not_disjoint_pairs() -> Result<(), String> {
        let limits = FieldLimits {
            relation_rows: 256,
            ..FIELD_LIMITS
        };
        let mut g = Graph::default();
        let mut pairs = Vec::new();
        let mut aliases = Vec::new();
        for _ in 0..12 {
            let [alias, read, write, loaded, stored] = std::array::from_fn(|_| g.fresh());
            g.flow(alias, read);
            g.flow(alias, write);
            g.field(read, load(0), loaded);
            g.field(
                write,
                Field {
                    access: AccessKind::Store,
                    ..load(0)
                },
                stored,
            );
            pairs.push((stored, loaded));
            aliases.push((alias, read, write));
        }
        let solved = saturate_with_limits(&g, limits)?;
        assert_eq!(solved.subtypes.len(), g.subtypes.len() + pairs.len());
        assert!(pairs.iter().all(|edge| solved.subtypes.contains(edge)));
        drop(solved);

        // Same input size, but every load meets every store at one subtype.
        let shared = aliases[0].0;
        g.subtypes.clear();
        for (_, read, write) in aliases {
            g.flow(shared, read);
            g.flow(shared, write);
        }
        check_budget(&g, limits, "egglog field closure exceeds analysis relation budget");
        Ok(())
    }

    #[test]
    fn projection_copy_join_is_bounded_even_without_variance() {
        let mut g = Graph::default();
        let [sup, target] = std::array::from_fn(|_| g.fresh());
        for offset in 0..16 {
            let sub = g.fresh();
            g.flow(sub, sup);
            g.field(sup, load(offset), target);
        }
        check_budget(
            &g,
            FieldLimits {
                relation_rows: 128,
                ..FIELD_LIMITS
            },
            "egglog field closure exceeds analysis relation budget",
        );
    }

    #[test]
    fn field_work_budget_applies_even_when_tables_fit() {
        let mut g = Graph::default();
        for offset in 0..2 {
            let [base, target] = std::array::from_fn(|_| g.fresh());
            g.field(base, load(offset), target);
        }
        check_budget(
            &g,
            FieldLimits {
                work: 10,
                ..FIELD_LIMITS
            },
            "egglog field closure exceeds analysis field work budget",
        );
    }

    #[test]
    fn affine_projection_bounds_terminal_fanout() -> Result<(), String> {
        let mut g = Graph::default();
        let [address, target] = std::array::from_fn(|_| g.fresh());
        let bases: [Node; 12] = std::array::from_fn(|_| g.fresh());
        g.field(address, load(0), target);
        for base in bases {
            g.affine(Affine {
                base,
                result: address,
                delta: 8,
                width: Width::B32,
                kind: AffineKind::Exact,
            });
        }
        check_budget(
            &g,
            FieldLimits {
                projection_rows: bases.len() - 1,
                ..FIELD_LIMITS
            },
            "affine field projection exceeds analysis observation budget",
        );
        let solved = saturate_with_limits(
            &g,
            FieldLimits {
                projection_rows: bases.len(),
                ..FIELD_LIMITS
            },
        )?;
        for base in bases {
            assert_eq!(solved.types[base.0][&load(8)], BTreeSet::from([target]));
        }
        Ok(())
    }

    #[test]
    fn shape_budget_counts_distinct_shared_targets_and_retained_witnesses() -> Result<(), String> {
        let mut g = Graph::default();
        let [a, b, unwitnessed, target] = std::array::from_fn(|_| g.fresh());
        let missing: [Node; 16] = std::array::from_fn(|_| g.fresh());
        g.flow(a, b);
        g.flow(unwitnessed, b);
        for base in missing {
            g.flow(base, b);
        }
        let field = load(0);
        let [left, right] = [a, b].map(|base| Origin {
            function: Address { context: ARM, pc: 0 },
            site: Site::Inst(BlockId(0), base.0),
            address: None,
        });
        for (base, origin) in [(a, left), (b, right)] {
            g.field(base, field, target);
            g.field_origins.entry((base, field, target)).or_default().insert(origin);
        }
        g.field(unwitnessed, field, target);
        // Two witnessed own targets, one unwitnessed own target, and one shared
        // target with both origins, regardless of how many nodes inherit it.
        let slots = 2 * 3 + 1 + 4;
        check_budget(
            &g,
            FieldLimits {
                shape_slots: slots - 1,
                ..FIELD_LIMITS
            },
            "field sketch materialization exceeds analysis shape budget",
        );
        let solved = saturate_with_limits(
            &g,
            FieldLimits {
                shape_slots: slots,
                ..FIELD_LIMITS
            },
        )?;
        let origins = |base: Node| {
            solved.types[base.0]
                .field_origins(field, target)
                .expect("observed field has provenance")
                .iter()
                .copied()
                .collect::<Vec<_>>()
        };
        assert_eq!(origins(a), [left]);
        assert_eq!(origins(b), [right]);
        assert!(solved.types[unwitnessed.0].field_origins(field, target).is_none());
        for base in missing {
            assert_eq!(solved.types[base.0][&field], BTreeSet::from([target]));
            assert_eq!(origins(base), [left, right]);
        }
        Ok(())
    }

    #[test]
    fn shape_budget_counts_projection_duplicates_after_capping_origins() -> Result<(), String> {
        let mut g = Graph::default();
        let [base, derived, alias, target] = std::array::from_fn(|_| g.fresh());
        let raw = load(8);
        let source = load(0);
        g.field(base, raw, target);
        g.field(derived, source, target);
        g.flow(alias, base);
        g.affine(Affine {
            base,
            result: derived,
            delta: 8,
            width: Width::B32,
            kind: AffineKind::Exact,
        });
        let origins = |indices: std::ops::Range<usize>| {
            let mut origins = Witnesses::default();
            for index in indices {
                origins.insert(Origin {
                    function: Address { context: ARM, pc: 0 },
                    site: Site::Inst(BlockId(0), index),
                    address: None,
                });
            }
            origins
        };
        let smallest = origins(0..Witnesses::LIMIT);
        g.field_origins.insert((derived, source, target), smallest.clone());
        g.field_origins.insert((base, raw, target), origins(4..6));

        // The shifted observation and raw observation of `base` converge. They
        // retain only the smaller four origins, just like their shared copy.
        let slots = 3 * (2 + Witnesses::LIMIT);
        let limits = |shape_slots| FieldLimits { shape_slots, ..FIELD_LIMITS };
        check_budget(
            &g,
            limits(slots - 1),
            "field sketch materialization exceeds analysis shape budget",
        );
        let solved = saturate_with_limits(&g, limits(slots))?;
        for node in [base, alias] {
            assert_eq!(solved.types[node.0].field_origins(raw, target), Some(&smallest));
        }
        Ok(())
    }
}
