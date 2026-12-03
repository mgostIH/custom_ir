//! Finite Retypd-style closure over the observed nodes and field labels.
use egglog::{Core, EGraph, Error, FullState, Read, Value, Write};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
};

use crate::model::{AccessKind, Affine, AffineKind, Field, Graph, Inferred, Node, Tag, Witnesses};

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
    validate(g)?;
    let mut types = Vec::new();
    types
        .try_reserve_exact(g.count)
        .map_err(|error| format!("allocating sketches for {} nodes: {error}", g.count))?;
    types.resize_with(g.count, Inferred::default);
    let mut subtypes = Cow::Borrowed(&g.subtypes);
    add_affine_identities(&g.affines, &mut subtypes);
    if !g.fields.is_empty() {
        let projected = saturate_fields(g, &mut subtypes)?;
        shape::record(g, &subtypes, &projected, &mut types);
    }
    evidence::propagate(g, &subtypes, &mut types);
    Ok(Saturation { types, subtypes })
}

fn saturate_fields(g: &Graph, subtypes: &mut Cow<'_, Subtypes>) -> Result<Projected, String> {
    // One observed target cannot generate variance, even after address projection.
    if g.fields.len() == 1 {
        return if g.affines.is_empty() {
            Ok(Projected::default())
        } else {
            AddressGraph::new(g.count, subtypes, &g.affines).project(g)
        };
    }
    let mut db = EGraph::default().with_num_threads(1);
    db.parse_and_run_program(Some("subtyping.egg".into()), RULES)
        .map_err(egg_error)?;
    db.update(|mut state| {
        for &(sub, sup) in subtypes.iter() {
            state.add("Sub", (sub.0 as i64, sup.0 as i64))?;
        }
        add_chain_shortcuts(&mut state, g)?;
        for &observation in &g.fields {
            add_field(&mut state, "FieldEdge", observation)?;
        }
        Ok(())
    })
    .map_err(egg_error)?;
    let mut projected = Projected::default();
    loop {
        if !g.affines.is_empty() {
            let incoming = AddressGraph::new(g.count, subtypes, &g.affines);
            let next = incoming.project(g)?;
            db.update(|mut state| projected.merge(next, &mut state))
                .map_err(egg_error)?;
        }
        db.parse_and_run_program(None, "(run-schedule (saturate (run)))")
            .map_err(egg_error)?;
        let before = subtypes.len();
        db.update(|state| {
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
    fn merge(&mut self, next: Self, state: &mut FullState<'_, '_>) -> Result<(), Error> {
        for (old, new, relation) in [
            (&mut self.direct, next.direct, Some("FieldEdge")),
            (&mut self.inherited, next.inherited, Some("SuperField")),
            (&mut self.sketches, next.sketches, None),
        ] {
            for (observation, origins) in new {
                match old.entry(observation) {
                    Entry::Vacant(slot) => {
                        if let Some(relation) = relation {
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

    fn project(&self, g: &Graph) -> Result<Projected, String> {
        // Acyclic joins can also have exponentially many candidate offsets. Fail
        // explicitly on such inputs rather than conflating independent paths.
        const MAX_DEMANDS: usize = 1_000_000;
        let mut remaining = MAX_DEMANDS;
        let mut out = Projected::default();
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
                        let witness = dest
                            .entry((step.to, Field { offset, ..field }, target))
                            .or_default();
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
fn add_chain_shortcuts(state: &mut FullState<'_, '_>, g: &Graph) -> Result<(), Error> {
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
                    state.add("Sub", (end.0 as i64, to.0 as i64))?;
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

fn read_relation<const N: usize>(
    state: &FullState<'_, '_>,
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
