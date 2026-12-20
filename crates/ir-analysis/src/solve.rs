//! Finite Retypd-style closure over the observed nodes and field labels.
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
};

use crate::error::{AFFINE_STAGE, AnalysisBudget, AnalysisError};
use crate::fx::{FxHashMap, FxHashSet};
use crate::model::{Affine, AffineKind, Field, Graph, Inferred, Node, Tag, Witnesses};

use crate::timing::{KernelPhases, Timer};

mod closure;
#[cfg(test)]
mod closure_oracle;
#[cfg(test)]
mod projection_oracle;
mod evidence;
mod shape;
pub use shape::Disjoint;

/// Which structural question to materialize after the same directional Horn closure.
/// None of these views is a must-analysis of every branch reaching a factory return.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FieldView {
    /// Direct memory observations and direct exact-affine projections.
    Observed,
    /// Observations required by this node or a reachable supertype.
    Required,
    /// Exploratory weak-component sketch, including logical address projections.
    RelatedCandidate,
}

// Logical storage/work units, not allocator byte or wall-clock limits. A solve either
// reaches the original fixpoint and builds all sketches or returns a budget diagnostic.
#[derive(Clone, Copy)]
struct FieldLimits {
    relation_rows: usize,
    projection_rows: usize,
    shape_slots: usize,
    work: usize,
    /// Super targets one closure slot holds before a hub node stands for them.
    hub_threshold: usize,
    /// Widen walks in shifting cycles with several affine sources after their first
    /// step inside the cycle, instead of following every simple path (see
    /// [`saturate_widened_profiled`]).
    widen_general: bool,
    view: FieldView,
}

const FIELD_LIMITS: FieldLimits = FieldLimits {
    relation_rows: 1_000_000,
    projection_rows: 1_000_000,
    shape_slots: 1_000_000,
    work: 16_000_000,
    hub_threshold: 16,
    widen_general: false,
    view: FieldView::Required,
};

struct FieldWork {
    limit: usize,
    remaining: usize,
}

impl FieldWork {
    fn charge(&mut self, units: usize, stage: &'static str) -> Result<(), AnalysisError> {
        self.remaining = self.remaining.checked_sub(units)
            .ok_or(AnalysisBudget::FieldWork { stage, limit: self.limit })?;
        Ok(())
    }
}

fn relation_space(rows: usize, limit: usize) -> Result<(), AnalysisError> {
    if rows > limit {
        return Err(AnalysisBudget::FieldRelation { limit }.into());
    }
    Ok(())
}

fn projection_space(rows: usize, limit: usize) -> Result<(), AnalysisError> {
    if rows > limit {
        return Err(AnalysisBudget::AffineObservation { limit }.into());
    }
    Ok(())
}

type Observation = (Node, Field, Node);
type Subtypes = BTreeSet<(Node, Node)>;

/// `subtypes` may name closure hub nodes (ids from `types.len()` up to `nodes`):
/// anonymous copy intermediates without sketches. Paths through them between
/// graph nodes are exactly the derived pairs, and no edge touches a hub unless
/// it lies on such a path, so weak components restricted to graph nodes are those
/// of the pairs.
pub(crate) struct Saturation<'a> {
    pub types: Vec<Inferred>,
    pub subtypes: Cow<'a, Subtypes>,
    pub nodes: usize,
}

impl Saturation<'_> {
    /// Detach the solved relation from the graph whose seed edges it may borrow.
    pub(crate) fn into_owned(self) -> Saturation<'static> {
        Saturation { types: self.types, subtypes: Cow::Owned(self.subtypes.into_owned()), nodes: self.nodes }
    }
}

/// Saturate the graph, returning one sketch per input node. Edges refer to those same
/// nodes, so recursive shapes remain finite. Scalar evidence is not checked for consistency.
pub fn solve(g: &Graph) -> Result<Vec<Inferred>, String> {
    saturate(g).map(|solved| solved.types).map_err(|error| error.to_string())
}

/// Materialize a particular field view. Scalar and variance facts do not depend on it.
pub fn solve_view(g: &Graph, view: FieldView) -> Result<Vec<Inferred>, String> {
    solve_with(g, FieldLimits { view, ..FIELD_LIMITS }, None)
        .map(|solved| solved.types).map_err(|error| error.to_string())
}

pub(crate) fn saturate(g: &Graph) -> Result<Saturation<'_>, AnalysisError> {
    saturate_profiled(g, None)
}

pub(crate) fn saturate_profiled<'g>(g: &'g Graph, phases: Option<&mut KernelPhases>) -> Result<Saturation<'g>, AnalysisError> {
    solve_with(g, FIELD_LIMITS, phases)
}

/// The fallback for a region whose affine field projection exceeds its budgets:
/// in a shifting cycle with several affine sources (where exact projection follows
/// every simple path, exponentially many in the worst case), a walk is widened
/// after its first step inside the cycle, so it takes no further displacing step
/// there. On one constraint graph, every row it projects exact projection projects
/// too: it only closes walks earlier, and a closed walk allows a subset of the moves.
/// Across closure rounds the results can diverge both ways: exact rows can derive
/// copy edges that merge cycles and close walks a widened run leaves open, so the
/// widened fixpoint can hold a row the exact one lacks. Every row is still an
/// observed field translated along a walk of the region's constraint graph, and the
/// offsets reached only through two or more displacing steps inside such a cycle are
/// omitted. Widened demands are memoized independently of their path, so the work
/// is polynomial in the graph.
pub(crate) fn saturate_widened_profiled<'g>(g: &'g Graph, phases: Option<&mut KernelPhases>) -> Result<Saturation<'g>, AnalysisError> {
    solve_with(g, FieldLimits { widen_general: true, ..FIELD_LIMITS }, phases)
}

#[cfg(test)]
pub(crate) fn saturate_with_work_budget(g: &Graph, work: usize) -> Result<Saturation<'_>, AnalysisError> {
    solve_with(g, FieldLimits { work, ..FIELD_LIMITS }, None)
}

#[cfg(test)]
fn saturate_with_limits(g: &Graph, limits: FieldLimits) -> Result<Saturation<'_>, AnalysisError> {
    solve_with(g, limits, None)
}

fn solve_with<'g>(g: &'g Graph, limits: FieldLimits, mut phases: Option<&mut KernelPhases>) -> Result<Saturation<'g>, AnalysisError> {
    validate(g)?;
    let mut subtypes = Cow::Borrowed(&g.subtypes);
    add_affine_identities(&g.affines, &mut subtypes);
    let (projected, nodes) = if g.fields.is_empty() {
        (None, g.count)
    } else {
        let (projected, nodes) = saturate_fields(g, &mut subtypes, limits, phases.as_deref_mut())?;
        (Some(projected), nodes)
    };
    // Keep sketches out of the closure workspace. In particular a failed
    // exact pass never allocates sketches that its widened retry cannot use.
    let mut types = Vec::new();
    types.try_reserve_exact(nodes)
        .map_err(|error| AnalysisError::Internal(format!("allocating sketches for {nodes} nodes: {error}")))?;
    // Hubs carry no final sketch; they relay shape and evidence while solving.
    types.resize_with(nodes, Inferred::default);
    if let Some(projected) = projected {
        let _record = Timer::new(phases.as_deref_mut().map(|p| &mut p.sketch_record));
        shape::record(g, &subtypes, &projected, &mut types, limits.shape_slots, limits.view)?;
    }
    let evidence = Timer::new(phases.map(|p| &mut p.scalar_evidence));
    evidence::propagate(g, &subtypes, &mut types);
    drop(evidence);
    types.truncate(g.count);
    Ok(Saturation { types, subtypes, nodes })
}

fn saturate_fields(
    g: &Graph,
    subtypes: &mut Cow<'_, Subtypes>,
    limits: FieldLimits,
    mut phases: Option<&mut KernelPhases>,
) -> Result<(Projected, usize), AnalysisError> {
    let mut work = FieldWork {
        limit: limits.work,
        remaining: limits.work,
    };
    // One observed target cannot generate variance, even after address projection.
    if g.fields.len() == 1 {
        return if g.affines.is_empty() {
            Ok((Projected::default(), g.count))
        } else {
            let _affine = Timer::new(phases.map(|p| &mut p.affine_projection));
            let projected = AddressGraph::new(g, subtypes, &mut work)?
                .project_affected(limits, &mut ProjectionScratch::default(), &mut work)?;
            Ok((projected, g.count))
        };
    }
    let setup = Timer::new(phases.as_deref_mut().map(|p| &mut p.rule_setup));
    let mut db = closure::Closure::new(g.count, subtypes, limits, &mut work)?;
    for &observation in &g.fields {
        db.field(observation, true, &mut work)?;
    }
    drop(setup);
    let mut addresses = if g.affines.is_empty() {
        None
    } else {
        let _affine = Timer::new(phases.as_deref_mut().map(|p| &mut p.affine_projection));
        Some(AddressGraph::new(g, subtypes, &mut work)?)
    };
    let mut scratch = ProjectionScratch::default();
    let mut projected = Projected::default();
    loop {
        if let Some(addresses) = &addresses {
            let _affine = Timer::new(phases.as_deref_mut().map(|p| &mut p.affine_projection));
            let next = addresses.project_affected(limits, &mut scratch, &mut work)?;
            projected.merge(next, &mut db, limits, &mut work)?;
        }
        let variance = Timer::new(phases.as_deref_mut().map(|p| &mut p.variance_closure));
        let mut fresh = db.run(&mut work)?;
        let Some(addresses) = &mut addresses else {
            for edge in fresh {
                insert_subtype(subtypes, edge);
            }
            break;
        };
        // Closure reports new variance facts, some of which were already seed
        // Sub edges. Keep only the changes to the projection graph.
        fresh.retain(|&edge| insert_subtype(subtypes, edge));
        drop(variance);
        if fresh.is_empty() {
            break;
        }
        let _affine = Timer::new(phases.as_deref_mut().map(|p| &mut p.affine_projection));
        addresses.add_subtypes(&fresh, &mut work)?;
        if addresses.finished.is_empty() {
            break;
        }
    }
    let variance = Timer::new(phases.map(|p| &mut p.variance_closure));
    let nodes = db.nodes();
    prune_hubs(subtypes, g.count, nodes, &mut work)?;
    drop(variance);
    Ok((projected, nodes))
}

/// Drop hub edges on no path between graph nodes. They relate no pair of graph
/// nodes, but would still join weak components (shape groups, scheme liveness).
/// An edge is kept iff its source is a graph node or a hub some graph node
/// reaches, and its destination is a graph node or a hub reaching one.
fn prune_hubs(subtypes: &mut Cow<'_, Subtypes>, original: usize, nodes: usize, work: &mut FieldWork) -> Result<(), AnalysisError> {
    if nodes == original {
        return Ok(());
    }
    work.charge(subtypes.len().saturating_mul(2).saturating_add(2 * (nodes - original)), "hub pruning")?;
    let hub = |n: Node| n.0.checked_sub(original);
    let mut reached = vec![false; nodes - original];
    let mut reaching = vec![false; nodes - original];
    let mut forward = vec![Vec::new(); nodes - original];
    let mut backward = vec![Vec::new(); nodes - original];
    let mut pending = Vec::new();
    for &(a, b) in subtypes.iter() {
        match (hub(a), hub(b)) {
            (None, Some(b)) => reached[b] = true,
            (Some(a), None) => reaching[a] = true,
            (Some(a), Some(b)) => {
                forward[a].push(b);
                backward[b].push(a);
            }
            (None, None) => {}
        }
    }
    for (marks, edges) in [(&mut reached, &forward), (&mut reaching, &backward)] {
        pending.extend((0..marks.len()).filter(|&h| marks[h]));
        while let Some(h) = pending.pop() {
            for &next in &edges[h] {
                if !std::mem::replace(&mut marks[next], true) {
                    pending.push(next);
                }
            }
        }
    }
    let keep = |&(a, b): &(Node, Node)| hub(a).is_none_or(|a| reached[a]) && hub(b).is_none_or(|b| reaching[b]);
    if !subtypes.iter().all(keep) {
        subtypes.to_mut().retain(keep);
    }
    Ok(())
}

// Full rescan oracle: rebuild the graph and visit every original observation
// at each stage, independently of the incremental dirty-set selection.
#[cfg(test)]
fn project_fields(
    g: &Graph,
    subtypes: &Subtypes,
    limits: FieldLimits,
    work: &mut FieldWork,
) -> Result<Projected, AnalysisError> {
    let graph = AddressGraph::new(g, subtypes, work)?;
    graph.project(graph.observations.iter().copied(), limits, &mut ProjectionScratch::default(), work)
}

fn insert_subtype(subtypes: &mut Cow<'_, Subtypes>, edge: (Node, Node)) -> bool {
    match subtypes {
        Cow::Borrowed(existing) if existing.contains(&edge) => false,
        Cow::Borrowed(_) | Cow::Owned(_) => subtypes.to_mut().insert(edge),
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
        db: &mut closure::Closure,
        limits: FieldLimits,
        work: &mut FieldWork,
    ) -> Result<(), AnalysisError> {
        let mut rows = self.direct.len() + self.inherited.len() + self.sketches.len();
        for (old, new, relation) in [
            (&mut self.direct, next.direct, Some(true)),
            (&mut self.inherited, next.inherited, Some(false)),
            (&mut self.sketches, next.sketches, None),
        ] {
            for (observation, origins) in new {
                match old.entry(observation) {
                    Entry::Vacant(slot) => {
                        rows += 1;
                        projection_space(rows, limits.projection_rows)?;
                        if let Some(direct) = relation {
                            db.field(observation, direct, work)?;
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

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(u8)]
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
            Some(a) if matches!(a.kind, AffineKind::AbiWord | AffineKind::AbiCallStack) && kind == Aligned => None,
            Some(a) if matches!(a.kind, AffineKind::AbiWord | AffineKind::AbiCallStack) => {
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

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Demand {
    offset: i64,
    // Three kind/closure bits below the node id. In production the address
    // graph charges every allocated node against the 16M work limit.
    key: u32,
}

impl Demand {
    fn new(at: Node, offset: i64, kind: ProjectionKind, widened: bool) -> Self {
        debug_assert!(at.0 <= (u32::MAX >> 3) as usize);
        Self { offset, key: ((at.0 as u32) << 3) | ((kind as u32) << 1) | u32::from(widened) }
    }

    fn node(self) -> usize { (self.key >> 3) as usize }

    fn widened(self) -> bool { self.key & 1 != 0 }

    fn kind(self) -> ProjectionKind {
        match (self.key >> 1) & 3 {
            0 => ProjectionKind::Direct,
            1 => ProjectionKind::Inherited,
            2 => ProjectionKind::Aligned,
            _ => ProjectionKind::Logical,
        }
    }
}

/// One indexed demand per visited node, with hashing only on a second offset
/// or kind at that node. Each observation group has its own memo.
#[derive(Default)]
struct DemandMemo {
    head: Vec<u32>,
    first: Vec<(Demand, Scope)>,
    overflow: FxHashMap<Demand, Scope>,
}

impl DemandMemo {
    fn clear(&mut self, nodes: usize) {
        self.head.resize(nodes, 0);
        self.first.clear();
        self.overflow.clear();
    }

    fn get(&self, demand: Demand) -> Option<Scope> {
        let node = demand.node();
        // A head left by an earlier group is valid only if still owned by
        // this node in the group's current entries.
        let &(key, scope) = self.first.get(self.head[node] as usize)?;
        if key == demand { Some(scope) }
        else if key.node() == node { self.overflow.get(&demand).copied() }
        else { None }
    }

    fn insert(&mut self, demand: Demand, scope: Scope) {
        let node = demand.node();
        if let Some((key, prior)) = self.first.get_mut(self.head[node] as usize)
            && key.node() == node
        {
            if *key == demand { *prior = scope; }
            else { self.overflow.insert(demand, scope); }
        } else {
            // At most one root plus MAX_DEMANDS frames in a pass.
            self.head[node] = self.first.len() as u32;
            self.first.push((demand, scope));
        }
    }
}

type ProjectionSeed<'a> = (Observation, Option<&'a Witnesses>);

fn index_observations(g: &Graph) -> (Vec<usize>, Vec<ProjectionSeed<'_>>) {
    let mut offsets = vec![0; g.count + 1];
    let mut origins = g.field_origins.iter().peekable();
    let observations = g.fields.iter().map(|&row| {
        let (base, _, _) = row;
        offsets[base.0 + 1] += 1;
        while origins.peek().is_some_and(|&(&key, _)| key < row) { origins.next(); }
        let witnesses = origins.next_if(|&(&key, _)| key == row).map(|(_, witnesses)| witnesses);
        (row, witnesses)
    }).collect();
    for i in 0..g.count { offsets[i + 1] += offsets[i]; }
    (offsets, observations)
}

#[derive(Default)]
struct Blockers {
    lo: u128,
    hi: Vec<usize>,
}

impl Blockers {
    fn insert(&mut self, depth: usize) {
        if depth < 128 {
            self.lo |= 1u128 << depth;
        } else if let Err(pos) = self.hi.binary_search(&depth) {
            self.hi.insert(pos, depth);
        }
    }

    fn remove(&mut self, depth: usize) {
        if depth < 128 {
            self.lo &= !(1u128 << depth);
        } else if let Ok(pos) = self.hi.binary_search(&depth) {
            self.hi.remove(pos);
        }
    }

    fn last(&self) -> Option<usize> {
        if let Some(&depth) = self.hi.last() {
            Some(depth)
        } else if self.lo != 0 {
            Some(127 - self.lo.leading_zeros() as usize)
        } else {
            None
        }
    }

    fn inherit(&mut self, mut child: Self) {
        self.lo |= child.lo;
        if !child.hi.is_empty() {
            if self.hi.len() < child.hi.len() {
                std::mem::swap(&mut self.hi, &mut child.hi);
            }
            for depth in child.hi {
                if let Err(pos) = self.hi.binary_search(&depth) {
                    self.hi.insert(pos, depth);
                }
            }
        }
    }
}

struct Frame {
    demand: Demand,
    cursor: usize,
    // Position in the demand node's hub-derived predecessors (see `hub_preds`).
    via_hub: usize,
    visit: u32,
    // Ancestor cuts encountered in this subtree, including hits on scoped memo entries.
    blockers: Blockers,
}

impl Frame {
    fn new(demand: Demand, visit: u32) -> Self {
        Self {
            demand,
            cursor: 0,
            via_hub: 0,
            visit,
            blockers: Blockers::default(),
        }
    }

    fn inherit(&mut self, child: Blockers) {
        self.blockers.inherit(child);
    }
}

#[derive(Clone, Copy)]
enum Scope {
    Global,
    // The visit stamp distinguishes unrelated DFS branches at the same depth.
    Under { depth: u32, visit: u32 },
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Cycle {
    NoShift,
    // Every internal affine edge leaves this node in projection direction.
    // Before reaching it, internal paths consist solely of subtype copies.
    OneSource(Node),
    General,
}

const OUTSIDE: usize = usize::MAX;
const DIRTY: usize = usize::MAX - 1;

#[derive(Default)]
struct AddressEdges<'a> {
    backward: Vec<Step<'a>>,
    forward: Vec<Node>,
    unsorted: bool,
    has_hub: bool,
}

struct AddressGraph<'a> {
    edges: Vec<AddressEdges<'a>>,
    // OUTSIDE means unreachable from any affine result. Other nodes belong
    // to the SCC rooted at the given original-node id (or are temporarily DIRTY).
    component: Vec<usize>,
    cycles: Vec<Cycle>,
    finished: Vec<Node>,
    pending: Vec<(Node, usize)>,
    // Projected rows never become new seeds in a later projection round.
    observation_offsets: Vec<usize>,
    observations: Vec<ProjectionSeed<'a>>,
    /// Graph nodes are below this id; closure hubs at or above it.
    original: usize,
}

#[derive(Default)]
struct ProjectionScratch {
    pending: Vec<Frame>,
    on_path: Vec<Option<usize>>,
    /// Per graph node: the graph nodes reaching it through closure hubs only,
    /// sorted and without duplicates. Valid for one projection pass.
    hub_preds: FxHashMap<usize, Vec<Node>>,
    memo: DemandMemo,
    direct: FxHashMap<Observation, Witnesses>,
    inherited: FxHashMap<Observation, Witnesses>,
    sketches: FxHashMap<Observation, Witnesses>,
}

impl<'a> AddressGraph<'a> {
    fn new(g: &'a Graph, subtypes: &Subtypes, work: &mut FieldWork) -> Result<Self, AnalysisError> {
        work.charge(
            g.count
                .saturating_add(subtypes.len())
                .saturating_add(g.affines.len())
                .saturating_add(g.fields.len()),
            AFFINE_STAGE,
        )?;
        let (observation_offsets, observations) = index_observations(g);
        let mut graph = Self {
            edges: (0..g.count).map(|_| AddressEdges::default()).collect(),
            component: vec![OUTSIDE; g.count],
            cycles: vec![Cycle::NoShift; g.count],
            finished: Vec::new(),
            pending: Vec::new(),
            observation_offsets,
            observations,
            original: g.count,
        };
        for (base, result, affine) in subtypes
            .iter()
            .map(|&(a, b)| (a, b, None))
            .chain(g.affines.iter().map(|a| (a.base, a.result, Some(a))))
        {
            graph.edges[result.0].backward.push(Step { to: base, affine });
            graph.edges[base.0].forward.push(result);
        }
        for affine in &g.affines {
            graph.mark_descendants(affine.result, work)?;
        }
        graph.classify(work)?;
        Ok(graph)
    }

    fn add_subtypes(&mut self, fresh: &Subtypes, work: &mut FieldWork) -> Result<(), AnalysisError> {
        work.charge(fresh.len(), AFFINE_STAGE)?;
        self.finished.clear();
        // Closure hubs enter the graph with the first edge that names them.
        if let Some(nodes) = fresh.iter().map(|&(a, b)| a.0.max(b.0) + 1).max()
            && nodes > self.edges.len()
        {
            work.charge(nodes - self.edges.len(), AFFINE_STAGE)?;
            self.edges.resize_with(nodes, AddressEdges::default);
            self.component.resize(nodes, OUTSIDE);
            self.cycles.resize(nodes, Cycle::NoShift);
        }
        for &(from, to) in fresh {
            self.edges[from.0].forward.push(to);
            let incoming = &mut self.edges[to.0];
            incoming.has_hub |= from.0 >= self.original;
            incoming.unsorted = incoming.unsorted || incoming.backward.last().is_some_and(|step| {
                step.affine.is_some() || step.to > from
            });
            incoming.backward.push(Step { to: from, affine: None });
        }
        // Add the entire delta first. A reachable source can now reach all
        // destinations along a chain of new edges, regardless of delta order.
        for &(from, to) in fresh {
            if self.component[from.0] != OUTSIDE {
                self.mark_descendants(to, work)?;
            }
        }
        // A walk may enter a node already in the region through an edge from
        // outside it, which leaves that node clean: sort such lists now, so every
        // walk sees the same step order a fresh graph would.
        for &(_, to) in fresh {
            let incoming = &mut self.edges[to.0];
            if incoming.unsorted && self.component[to.0] != OUTSIDE && self.component[to.0] != DIRTY {
                let degree = incoming.backward.len();
                work.charge(degree.saturating_mul(degree.ilog2() as usize), AFFINE_STAGE)?;
                incoming.backward.sort_unstable_by_key(|step| (step.affine, step.to));
                incoming.unsorted = false;
            }
        }
        // The dirty set is forward-closed: a changed SCC and every observation
        // whose backward traversal could see it are wholly inside this set.
        self.classify(work)
    }

    fn mark_descendants(&mut self, seed: Node, work: &mut FieldWork) -> Result<(), AnalysisError> {
        if self.component[seed.0] == DIRTY {
            return Ok(());
        }
        self.mark(seed, work)?;
        while let Some((at, cursor)) = self.pending.last_mut() {
            if let Some(&next) = self.edges[at.0].forward.get(*cursor) {
                *cursor += 1;
                if self.component[next.0] != DIRTY {
                    self.mark(next, work)?;
                }
            } else {
                self.finished.push(*at);
                self.pending.pop();
            }
        }
        Ok(())
    }

    fn mark(&mut self, node: Node, work: &mut FieldWork) -> Result<(), AnalysisError> {
        work.charge(1usize.saturating_add(self.edges[node.0].forward.len()), AFFINE_STAGE)?;
        self.component[node.0] = DIRTY;
        self.pending.push((node, 0));
        Ok(())
    }

    fn classify(&mut self, work: &mut FieldWork) -> Result<(), AnalysisError> {
        // Kosaraju's second pass, restricted to the changed part of the graph.
        // Using original node ids for component ids lets unaffected SCCs keep
        // their classifications even when the dirty SCCs merge.
        for &seed in self.finished.iter().rev() {
            if self.component[seed.0] != DIRTY {
                continue;
            }
            let id = seed.0;
            let mut sources = Cycle::NoShift;
            let mut displaces = false;
            self.component[seed.0] = id;
            self.pending.push((seed, 0));
            while let Some((at, _)) = self.pending.pop() {
                let incoming = &mut self.edges[at.0];
                let degree = incoming.backward.len();
                work.charge(1usize.saturating_add(degree), AFFINE_STAGE)?;
                if incoming.unsorted {
                    // Match a fresh graph's backward traversal order, including
                    // subtype edges indexed while the destination was outside.
                    work.charge(degree.saturating_mul(degree.ilog2() as usize), AFFINE_STAGE)?;
                    incoming.backward.sort_unstable_by_key(|step| (step.affine, step.to));
                    incoming.unsorted = false;
                }
                for step in &incoming.backward {
                    if self.component[step.to.0] == DIRTY {
                        self.component[step.to.0] = id;
                        self.pending.push((step.to, 0));
                    }
                    if self.component[step.to.0] == id && step.affine.is_some() {
                        displaces |= step.shifts();
                        sources = match sources {
                            Cycle::NoShift => Cycle::OneSource(at),
                            Cycle::OneSource(n) if n == at => sources,
                            Cycle::OneSource(_) | Cycle::General => Cycle::General,
                        };
                    }
                }
            }
            self.cycles[id] = if displaces { sources } else { Cycle::NoShift };
        }
        Ok(())
    }

    fn project_affected(
        &self,
        limits: FieldLimits,
        scratch: &mut ProjectionScratch,
        work: &mut FieldWork,
    ) -> Result<Projected, AnalysisError> {
        let observations = self.finished.iter().filter(|n| n.0 < self.original).flat_map(|n| {
            self.observations[self.observation_offsets[n.0]..self.observation_offsets[n.0 + 1]].iter().copied()
        });
        self.project(observations, limits, scratch, work)
    }

    fn project(
        &self,
        observations: impl Iterator<Item = ProjectionSeed<'a>>,
        limits: FieldLimits,
        scratch: &mut ProjectionScratch,
        work: &mut FieldWork,
    ) -> Result<Projected, AnalysisError> {
        // Acyclic joins can also have exponentially many candidate offsets. Fail
        // explicitly on such inputs rather than conflating independent paths.
        const MAX_DEMANDS: u32 = 1_000_000;
        let mut remaining = MAX_DEMANDS;
        let mut rows = 0;
        // A completed demand covers another visit with additional blocked paths:
        // widening only removes transitions. It does NOT cover a visit that can
        // bypass one of its original blockers. Keep the result until the deepest
        // such ancestor leaves the stack (all shallower ancestors stay with it).
        // The memo's storage is reused across passes, never its entries.
        // The traversal reads only the base and offset. Observations sharing both
        // (adjacent in field order) share one traversal and emit their own rows.
        let mut group: Vec<(Field, Node, Option<&Witnesses>)> = Vec::new();
        let mut observations = observations.peekable();
        let ProjectionScratch {
            pending,
            on_path,
            hub_preds,
            memo,
            direct: out_direct,
            inherited: out_inherited,
            sketches: out_sketches,
        } = scratch;
        pending.clear();
        out_direct.clear();
        out_inherited.clear();
        out_sketches.clear();
        hub_preds.clear();
        // A widened walk closes on its first same-cycle step. It cannot
        // revisit an open frame (an inter-component edge cannot return),
        // so its memo can admit open demands immediately without path state.
        let track_path = !limits.widen_general;
        while let Some(((at, field, target), origins)) = observations.next() {
            group.clear();
            group.push((field, target, origins));
            while let Some(((_, next, target), origins)) =
                observations.next_if(|&((base, next, _), _)| base == at && next.offset == field.offset)
            {
                group.push((next, target, origins));
            }
            if self.component[at.0] == OUTSIDE {
                continue;
            }
            if track_path && on_path.len() < self.component.len() {
                on_path.resize(self.component.len(), None);
            }
            memo.clear(self.original);
            debug_assert!(pending.is_empty());
            let seed = Demand::new(at, field.offset, ProjectionKind::Direct, false);
            if track_path && self.cycles[self.component[at.0]] == Cycle::General {
                on_path[at.0] = Some(0);
            } else {
                memo.insert(seed, Scope::Global);
            }
            work.charge(self.edges[at.0].backward.len(), AFFINE_STAGE)?;
            pending.push(Frame::new(seed, remaining));
            while !pending.is_empty() {
                let tip = pending.len() - 1;
                let frame = &mut pending[tip];
                let d = frame.demand;
                let here = self.component[d.node()];
                if let Some(step) = self.next_step(frame, hub_preds, work)? {
                    let there = self.component[step.to.0];
                    let same = here == there;
                    if same && d.widened() && step.shifts() {
                        continue;
                    }
                    let Some((offset, kind)) = step.translate(d.offset, d.kind()) else {
                        continue;
                    };
                    if step.affine.is_some() {
                        let dest = match kind {
                            ProjectionKind::Direct => &mut *out_direct,
                            ProjectionKind::Inherited => &mut *out_inherited,
                            ProjectionKind::Aligned | ProjectionKind::Logical => &mut *out_sketches,
                        };
                        // The walk is shared; each observation's row attempt is not.
                        work.charge(group.len(), AFFINE_STAGE)?;
                        for &(field, target, origins) in &group {
                            let witness = match dest.entry((step.to, Field { offset, ..field }, target)) {
                                std::collections::hash_map::Entry::Occupied(slot) => slot.into_mut(),
                                std::collections::hash_map::Entry::Vacant(slot) => {
                                    rows += 1;
                                    projection_space(rows, limits.projection_rows)?;
                                    slot.insert(Witnesses::default())
                                }
                            };
                            if let Some(origins) = origins {
                                witness.merge(origins);
                            }
                        }
                    }
                    if there == OUTSIDE {
                        continue;
                    }
                    // Copy-only cycles before the sole affine source need no
                    // path history. After leaving it, another shift would have
                    // to revisit it first, so zero-step closure suffices. The
                    // widening fallback closes every step inside a general cycle.
                    let mut closed = same
                        && (d.widened()
                            || self.cycles[here] == Cycle::OneSource(Node(d.node()))
                            || (limits.widen_general && self.cycles[here] == Cycle::General));
                    if track_path && same
                        && !closed
                        && let Some(depth) = on_path[step.to.0]
                    {
                        frame.blockers.insert(depth);
                        closed = true;
                    }
                    let next = Demand::new(step.to, offset, kind, closed);
                    debug_assert!(step.to.0 < self.original, "hubs are expanded in place");
                    match memo.get(next) {
                        Some(Scope::Global) => continue,
                        Some(Scope::Under { depth, visit })
                            if pending.get(depth as usize).is_some_and(|f| f.visit == visit) =>
                        {
                            pending[tip].blockers.insert(depth as usize);
                            continue;
                        }
                        _ => {}
                    }
                    remaining = remaining
                        .checked_sub(1)
                        .ok_or(AnalysisBudget::AffineState)?;
                    work.charge(self.edges[next.node()].backward.len(), AFFINE_STAGE)?;
                    if track_path && self.cycles[there] == Cycle::General && !closed {
                        on_path[step.to.0] = Some(pending.len());
                    } else {
                        memo.insert(next, Scope::Global);
                    }
                    pending.push(Frame::new(next, remaining));
                } else if track_path && self.cycles[here] == Cycle::General && !d.widened() {
                    let mut blockers = std::mem::take(&mut frame.blockers);
                    pending.pop();
                    on_path[d.node()] = None;
                    // This traversal recreates its own cut; only strict
                    // ancestors constrain reuse by another branch.
                    blockers.remove(pending.len());
                    let scope = blockers
                        .last()
                        .map_or(Scope::Global, |depth| Scope::Under {
                            // Each pushed frame spent one of MAX_DEMANDS.
                            depth: depth as u32,
                            visit: pending[depth].visit,
                        });
                    memo.insert(d, scope);
                    if let Some(parent) = pending.last_mut() {
                        parent.inherit(blockers);
                    }
                } else {
                    pending.pop();
                }
            }
        }
        Ok(Projected {
            direct: out_direct.drain().collect(),
            inherited: out_inherited.drain().collect(),
            sketches: out_sketches.drain().collect(),
        })
    }

    /// The frame's next backward step to a graph node, in the order an explicit
    /// pair graph would list them. A closure hub stands for explicit pairs: the
    /// graph nodes a hub-only path reaches backward are exactly the copy
    /// predecessors the pairs would give. They are merged, sorted and without
    /// duplicates, into the direct copy steps (which precede all affine steps),
    /// so hubs never become walk nodes and the walk is the explicit-pair walk.
    fn next_step(
        &self,
        frame: &mut Frame,
        hub_preds: &mut FxHashMap<usize, Vec<Node>>,
        work: &mut FieldWork,
    ) -> Result<Option<Step<'a>>, AnalysisError> {
        let at = frame.demand.node();
        let edges = &self.edges[at];
        let direct = &edges.backward;
        if !edges.has_hub {
            let step = direct.get(frame.cursor).copied();
            if step.is_some() {
                frame.cursor += 1;
            }
            return Ok(step);
        }
        let preds = match hub_preds.entry(at) {
            std::collections::hash_map::Entry::Occupied(slot) => slot.into_mut(),
            std::collections::hash_map::Entry::Vacant(slot) => slot.insert(self.through_hubs(at, work)?),
        };
        if frame.cursor == 0 && frame.via_hub == 0 {
            // A frame's push charged its direct steps; these are charged here.
            work.charge(preds.len(), AFFINE_STAGE)?;
        }
        loop {
            let step = direct.get(frame.cursor).filter(|step| step.to.0 < self.original);
            let hub = preds.get(frame.via_hub).copied();
            match (step, hub) {
                // A direct copy from the same node is the pair the hub path stands for.
                (Some(step), Some(hub)) if step.affine.is_none() && step.to == hub => {
                    frame.cursor += 1;
                    frame.via_hub += 1;
                    return Ok(Some(*step));
                }
                (Some(step), Some(hub)) if step.affine.is_none() && step.to < hub => {
                    frame.cursor += 1;
                    return Ok(Some(*step));
                }
                (_, Some(hub)) => {
                    frame.via_hub += 1;
                    return Ok(Some(Step { to: hub, affine: None }));
                }
                (Some(step), None) => {
                    frame.cursor += 1;
                    return Ok(Some(*step));
                }
                (None, None) if frame.cursor < direct.len() => frame.cursor += 1, // a hub entry
                (None, None) => return Ok(None),
            }
        }
    }

    /// Graph nodes other than `at` with a hub-only path to `at`, sorted and
    /// deduplicated. A path from `at` back to itself stands for no pair: explicit
    /// variance never relates a node to itself. Each hub is queued once and
    /// charged for its edges, so the walk is linear in the hub edges it reads.
    fn through_hubs(&self, at: usize, work: &mut FieldWork) -> Result<Vec<Node>, AnalysisError> {
        let mut found = Vec::new();
        let mut seen = FxHashSet::default();
        let mut pending: Vec<Node> = self.edges[at].backward.iter().map(|step| step.to)
            .filter(|&n| n.0 >= self.original && seen.insert(n)).collect();
        while let Some(hub) = pending.pop() {
            let steps = &self.edges[hub.0].backward;
            work.charge(steps.len().max(1), AFFINE_STAGE)?;
            for step in steps {
                if step.to.0 >= self.original {
                    if seen.insert(step.to) {
                        pending.push(step.to);
                    }
                } else if step.to.0 != at {
                    found.push(step.to);
                }
            }
        }
        work.charge(found.len().saturating_mul(1 + found.len().max(1).ilog2() as usize), AFFINE_STAGE)?;
        found.sort_unstable();
        found.dedup();
        Ok(found)
    }
}

fn validate(g: &Graph) -> Result<(), AnalysisError> {
    let check = |Node(id)| {
        if id < g.count {
            Ok(())
        } else {
            Err(AnalysisError::Internal(format!("graph node {id} is outside 0..{}", g.count)))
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
            return Err(AnalysisError::Internal(format!("invalid affine displacement: {a:?}")));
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
            return Err(AnalysisError::Internal(format!("invalid extension tag: {tag:?}")));
        }
    }
    i64::try_from(g.count)
        .map(|_| ())
        .map_err(|_| AnalysisError::Internal(format!("too many graph nodes: {}", g.count)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{AccessKind, Origin};
    use arch_common::registers::gba::ARM;
    use ir_core::{
        ast::{BlockId, Width},
        provenance::{Address, Site},
    };

    fn load(offset: i64) -> Field {
        Field {
            offset,
            width: Width::B32,
            access: AccessKind::Load,
            big_endian: false,
        }
    }

    fn check_budget(g: &Graph, limits: FieldLimits, diagnostic: &str) {
        match saturate_with_limits(g, limits) {
            Ok(_) => panic!("expected {diagnostic}"),
            Err(error) => assert!(error.to_string().contains(diagnostic), "{error}"),
        }
    }

    #[test]
    fn variance_preflights_the_store_load_join_but_not_disjoint_pairs() -> Result<(), AnalysisError> {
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
        check_budget(&g, limits, "field closure exceeds analysis relation budget");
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
            "field closure exceeds analysis relation budget",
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
            "field closure exceeds analysis field work budget",
        );
    }

    #[test]
    fn affine_projection_bounds_terminal_fanout() -> Result<(), AnalysisError> {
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

    /// A shifting cycle where every node is an affine source of every other has
    /// factorially many simple paths: exact projection runs out of work, while the
    /// widened fallback walks each first step once and keeps the one-step rows.
    #[test]
    fn widened_projection_bounds_dense_shifting_cycles() -> Result<(), AnalysisError> {
        let mut g = Graph::default();
        let target = g.fresh();
        let nodes: [Node; 10] = std::array::from_fn(|_| g.fresh());
        for &base in &nodes {
            for &result in nodes.iter().filter(|&&n| n != base) {
                g.affine(Affine { base, result, delta: 4, width: Width::B32, kind: AffineKind::Exact });
            }
        }
        g.field(nodes[0], load(0), target);
        let limits = FieldLimits { work: 1_000_000, ..FIELD_LIMITS };
        check_budget(&g, limits, "affine field projection exceeds");
        let solved = saturate_with_limits(&g, FieldLimits { widen_general: true, ..limits })?;
        for &base in &nodes[1..] {
            assert_eq!(solved.types[base.0][&load(4)], BTreeSet::from([target]));
            assert!(solved.types[base.0].field(&load(8)).is_none(), "two shifts inside the cycle are widened away");
        }
        Ok(())
    }

    #[test]
    fn shape_budget_counts_distinct_shared_targets_and_retained_witnesses() -> Result<(), AnalysisError> {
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
            image: None,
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
                view: FieldView::RelatedCandidate,
                ..FIELD_LIMITS
            },
            "field sketch materialization exceeds analysis shape budget",
        );
        let solved = saturate_with_limits(
            &g,
            FieldLimits {
                shape_slots: slots,
                view: FieldView::RelatedCandidate,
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
    fn shape_budget_counts_projection_duplicates_after_capping_origins() -> Result<(), AnalysisError> {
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
                    image: None,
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
        let limits = |shape_slots| FieldLimits { shape_slots, view: FieldView::RelatedCandidate, ..FIELD_LIMITS };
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
