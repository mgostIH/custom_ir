//! Golden and differential checks of cyclic affine field projection against an
//! independent reference. The reference enumerates every backward walk with its
//! explicit path; it has its own SCCs (mutual reachability), its own transfer
//! table and no cycle classification, memo scoping or zero-step shortcut.
//!
//! Walk semantics: from an observed field, follow copy (subtype) and affine
//! edges from result to base. Within one SCC the walk is a simple path until it
//! returns to a node already on that path; from then on it is *widened* and may
//! not take another displacing step inside the SCC. Leaving the SCC starts a
//! fresh path. Every affine step records the translated field on its base.
use super::{FIELD_LIMITS, FieldLimits, FieldWork, Observation, Projected, project_fields};
use crate::model::{AccessKind, Affine, AffineKind, Field, Graph, Node, Origin, Witnesses};
use arch_common::registers::gba::ARM;
use ir_core::{
    ast::{BlockId, Width},
    provenance::{Address, Site},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Kind {
    /// Reached through exact affine steps only.
    Direct,
    /// Reached through at least one copy, without alignment or ABI-word steps.
    Inherited,
    /// Behind an alignment step: a shape for the unmasked address.
    Aligned,
    /// Behind an ABI-word step: a logical object offset.
    Logical,
}

#[derive(Clone, Copy)]
enum Edge {
    Copy,
    Affine(Affine),
}

/// The documented transfer table, written out case by case.
fn transfer(edge: Edge, offset: i64, kind: Kind) -> Option<(i64, Kind)> {
    match (edge, kind) {
        (Edge::Copy, Kind::Aligned) => None,
        (Edge::Copy, Kind::Logical) => Some((offset, Kind::Logical)),
        (Edge::Copy, Kind::Direct | Kind::Inherited) => Some((offset, Kind::Inherited)),
        (Edge::Affine(a), kind) => match a.kind {
            AffineKind::Exact => Some((a.shift(offset), kind)),
            AffineKind::Alignment => matches!(kind, Kind::Direct | Kind::Aligned).then_some((offset, Kind::Aligned)),
            AffineKind::AbiWord | AffineKind::AbiCallStack => {
                // The offset must be a canonical word displacement, and the
                // logical sum must not wrap within the word.
                let bits = u32::from(a.width.bits());
                let canonical = bits >= 64 || {
                    let half = 1i64 << (bits - 1);
                    (-half..half).contains(&offset)
                };
                let sum = offset.checked_add(a.delta)?;
                (kind != Kind::Aligned && canonical && a.shift(offset) == sum).then_some((sum, Kind::Logical))
            }
        },
    }
}

fn displaces(edge: Edge) -> bool {
    match edge {
        Edge::Copy => false,
        Edge::Affine(a) => a.kind != AffineKind::Alignment && a.shift(0) != 0,
    }
}

type Rows = BTreeMap<(Kind, Observation), Witnesses>;

struct Reference<'g> {
    g: &'g Graph,
    /// Backward edges into each node: (base, edge).
    into: Vec<Vec<(Node, Edge)>>,
    /// Mutual reachability; a node is always in its own SCC.
    reach: Vec<Vec<bool>>,
    /// Forward-reachable from some affine result: the only nodes production projects from.
    affected: Vec<bool>,
}

impl<'g> Reference<'g> {
    fn new(g: &'g Graph) -> Self {
        let mut into = vec![Vec::new(); g.count];
        let mut forward = vec![Vec::new(); g.count];
        for &(sub, sup) in &g.subtypes {
            into[sup.0].push((sub, Edge::Copy));
            forward[sub.0].push(sup.0);
        }
        for &a in &g.affines {
            into[a.result.0].push((a.base, Edge::Affine(a)));
            forward[a.base.0].push(a.result.0);
        }
        let reach: Vec<Vec<bool>> = (0..g.count).map(|from| {
            let mut seen = vec![false; g.count];
            let mut stack = vec![from];
            seen[from] = true;
            while let Some(at) = stack.pop() {
                for &next in &forward[at] {
                    if !seen[next] {
                        seen[next] = true;
                        stack.push(next);
                    }
                }
            }
            seen
        }).collect();
        let affected = (0..g.count).map(|n| g.affines.iter().any(|a| reach[a.result.0][n])).collect();
        Self { g, into, reach, affected }
    }

    fn same(&self, a: Node, b: Node) -> bool {
        self.reach[a.0][b.0] && self.reach[b.0][a.0]
    }

    /// The SCC's least node, as its identity.
    fn representative(&self, n: Node) -> Node {
        (0..self.g.count).map(Node).find(|&m| self.same(n, m)).expect("a node is in its own SCC")
    }

    /// The class production's classifier should give an SCC, for coverage
    /// accounting only: the walks never consult it. Its sources are the distinct
    /// nodes receiving an internal affine edge; it shifts if any of those edges
    /// displaces.
    fn class(&self, representative: Node) -> Class {
        let mut sources = 0;
        let mut shifts = false;
        for m in (0..self.g.count).map(Node).filter(|&m| self.same(m, representative)) {
            let internal: Vec<Edge> = self.into[m.0].iter()
                .filter(|&&(base, edge)| self.same(base, m) && matches!(edge, Edge::Affine(_)))
                .map(|&(_, edge)| edge)
                .collect();
            sources += usize::from(!internal.is_empty());
            shifts |= internal.into_iter().any(displaces);
        }
        match (shifts, sources) {
            (false, _) => Class::NoShift,
            (true, 1) => Class::OneSource,
            (true, _) => Class::General,
        }
    }

    /// Projected rows, and the SCCs whose internal edges some walk took. With
    /// `widen`, a walk inside a `General` SCC is widened after its first step there
    /// (production's fallback, `saturate_widened_profiled`).
    fn project(&self, widen: bool) -> (Rows, BTreeSet<Node>) {
        let mut rows = Rows::new();
        let mut traversed = BTreeSet::new();
        for observation @ &(at, field, target) in &self.g.fields {
            let origins = self.g.field_origins.get(observation).cloned().unwrap_or_default();
            let mut widened = BTreeSet::new();
            let mut walk = Walk {
                reference: self, field, target, origins: &origins, rows: &mut rows,
                widened: &mut widened, traversed: &mut traversed, widen,
            };
            walk.visit(at, field.offset, Kind::Direct, Some(&[at]));
        }
        (rows, traversed)
    }

    /// Classes of the cycles the walks traversed, in SCC order.
    fn traversed_classes(&self) -> Vec<Class> {
        self.project(false).1.into_iter().map(|rep| self.class(rep)).collect()
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Class {
    NoShift,
    OneSource,
    General,
}

struct Walk<'a, 'g> {
    reference: &'a Reference<'g>,
    field: Field,
    target: Node,
    origins: &'a Witnesses,
    rows: &'a mut Rows,
    /// Widened states continue independently of their path, so they are visited once.
    widened: &'a mut BTreeSet<(Node, i64, Kind)>,
    traversed: &'a mut BTreeSet<Node>,
    widen: bool,
}

impl Walk<'_, '_> {
    /// `path` is the current simple path inside `at`'s SCC, or `None` once widened.
    fn visit(&mut self, at: Node, offset: i64, kind: Kind, path: Option<&[Node]>) {
        let r = self.reference;
        for &(base, edge) in &r.into[at.0] {
            let same = r.same(base, at);
            if same && path.is_none() && displaces(edge) {
                continue;
            }
            let Some((next, next_kind)) = transfer(edge, offset, kind) else { continue };
            if same && r.affected[at.0] {
                self.traversed.insert(r.representative(at));
            }
            if matches!(edge, Edge::Affine(_)) {
                let row = (next_kind, (base, Field { offset: next, ..self.field }, self.target));
                self.rows.entry(row).or_default().merge(self.origins);
            }
            match path {
                Some(path) if same && !path.contains(&base) && !(self.widen && r.class(r.representative(at)) == Class::General) => {
                    let longer = [path, &[base]].concat();
                    self.visit(base, next, next_kind, Some(&longer));
                }
                Some(_) | None if same => {
                    if self.widened.insert((base, next, next_kind)) {
                        self.visit(base, next, next_kind, None);
                    }
                }
                Some(_) | None => self.visit(base, next, next_kind, Some(&[base])),
            }
        }
    }
}

fn origin(index: usize) -> Origin {
    Origin { image: None, function: Address { context: ARM, pc: 0 }, site: Site::Inst(BlockId(0), index), address: None }
}

fn load(offset: i64) -> Field {
    Field { offset, width: Width::B32, access: AccessKind::Load, big_endian: false }
}

fn affine(g: &mut Graph, base: Node, result: Node, delta: i64, kind: AffineKind) {
    g.affine(Affine { base, result, delta, width: Width::B32, kind });
}

fn observe(g: &mut Graph, at: Node, offset: i64, target: Node, witness: Option<usize>) {
    g.field(at, load(offset), target);
    if let Some(index) = witness {
        g.field_origins.entry((at, load(offset), target)).or_default().insert(origin(index));
    }
}

/// Production rows, bucketed the way `Projected` stores them.
fn production(g: &Graph, limits: FieldLimits) -> Result<Projected, crate::AnalysisError> {
    let mut work = FieldWork { limit: limits.work, remaining: limits.work };
    project_fields(g, &g.subtypes, limits, &mut work)
}

fn bucket(rows: &Rows, kinds: &[Kind]) -> BTreeMap<Observation, Witnesses> {
    let mut out = BTreeMap::<_, Witnesses>::new();
    for ((kind, observation), witnesses) in rows {
        if kinds.contains(kind) {
            out.entry(*observation).or_default().merge(witnesses);
        }
    }
    out
}

fn agree_in(g: &Graph, case: &str, widen: bool) -> Result<Rows, String> {
    let (expected, _) = Reference::new(g).project(widen);
    let actual = production(g, FieldLimits { widen_general: widen, ..FIELD_LIMITS })
        .map_err(|error| error.to_string())?;
    assert_eq!(actual.direct, bucket(&expected, &[Kind::Direct]), "{case}: direct rows");
    assert_eq!(actual.inherited, bucket(&expected, &[Kind::Inherited]), "{case}: inherited rows");
    assert_eq!(actual.sketches, bucket(&expected, &[Kind::Aligned, Kind::Logical]), "{case}: sketch rows");
    Ok(expected)
}

fn agree(g: &Graph, case: &str) -> Result<Rows, String> {
    agree_in(g, case, false)
}

/// Hand-derived rows: (kind, base, offset, witness indices), all for `target`.
fn golden(g: &Graph, target: Node, case: &str, rows: &[(Kind, Node, i64, &[usize])]) -> Result<(), String> {
    let expected: Rows = rows.iter().map(|&(kind, base, offset, witnesses)| {
        let mut set = Witnesses::default();
        for &index in witnesses {
            set.insert(origin(index));
        }
        ((kind, (base, load(offset), target)), set)
    }).collect();
    assert_eq!(agree(g, case)?, expected, "{case}: golden rows");
    Ok(())
}

#[test]
fn copy_and_alignment_cycle_has_no_displacing_edge() -> Result<(), String> {
    let mut g = Graph::default();
    let [p, x, y, u, v, t] = std::array::from_fn(|_| g.fresh());
    g.flow(x, y);
    g.flow(y, x);
    affine(&mut g, x, y, 0, AffineKind::Alignment);
    affine(&mut g, p, x, 8, AffineKind::Exact);
    observe(&mut g, y, 4, t, Some(0));
    observe(&mut g, x, 0, t, Some(1));
    // A copy cycle no affine result reaches: production never projects it.
    g.flow(u, v);
    g.flow(v, u);
    observe(&mut g, u, 0, t, Some(2));
    assert_eq!(Reference::new(&g).traversed_classes(), [Class::NoShift]);
    golden(&g, t, "no shift", &[
        (Kind::Direct, p, 8, &[1]),
        (Kind::Inherited, p, 8, &[1]),
        (Kind::Inherited, p, 12, &[0]),
        (Kind::Aligned, x, 4, &[0]),
        (Kind::Aligned, p, 12, &[0]),
    ])
}

#[test]
fn one_source_cycle_shifts_once_per_visit() -> Result<(), String> {
    // y = x + 4 and x = y: the only displacing edge enters y.
    let mut g = Graph::default();
    let [p, x, y, t] = std::array::from_fn(|_| g.fresh());
    affine(&mut g, x, y, 4, AffineKind::Exact);
    g.flow(y, x);
    affine(&mut g, p, x, 16, AffineKind::Exact);
    observe(&mut g, y, 0, t, Some(0));
    observe(&mut g, x, 0, t, Some(1));
    assert_eq!(Reference::new(&g).traversed_classes(), [Class::OneSource]);
    golden(&g, t, "one exact source", &[
        (Kind::Direct, x, 4, &[0]),
        (Kind::Direct, p, 16, &[1]),
        (Kind::Direct, p, 20, &[0]),
        (Kind::Inherited, x, 4, &[1]),
        (Kind::Inherited, p, 20, &[1]),
    ])?;

    // The same cycle through an ABI word: a logical offset, never past the word.
    let mut g = Graph::default();
    let [x, y, t] = std::array::from_fn(|_| g.fresh());
    affine(&mut g, x, y, 4, AffineKind::AbiWord);
    g.flow(y, x);
    observe(&mut g, y, 0, t, Some(0));
    observe(&mut g, y, 0x7fff_fffe, t, Some(1)); // Wraps within the word.
    observe(&mut g, y, 1 << 32, t, Some(2)); // Not a canonical word offset.
    assert_eq!(Reference::new(&g).traversed_classes(), [Class::OneSource]);
    golden(&g, t, "one ABI-word source", &[(Kind::Logical, x, 4, &[0])])
}

#[test]
fn general_cycle_with_two_sources_closes_at_any_revisited_node() -> Result<(), String> {
    // y = x + 4, z = y + 8, x = z and x = y; p enters with +100.
    let mut g = Graph::default();
    let [p, x, y, z, t] = std::array::from_fn(|_| g.fresh());
    affine(&mut g, x, y, 4, AffineKind::Exact);
    affine(&mut g, y, z, 8, AffineKind::Exact);
    g.flow(z, x);
    g.flow(y, x);
    affine(&mut g, p, x, 100, AffineKind::Exact);
    observe(&mut g, z, 0, t, Some(0));
    observe(&mut g, y, 8, t, Some(1));
    observe(&mut g, x, 0, t, None);
    assert_eq!(Reference::new(&g).traversed_classes(), [Class::General]);
    golden(&g, t, "general", &[
        (Kind::Direct, y, 8, &[0]),
        (Kind::Direct, x, 12, &[0, 1]),
        (Kind::Direct, p, 100, &[]),
        (Kind::Direct, p, 112, &[0, 1]),
        (Kind::Inherited, y, 8, &[]),
        (Kind::Inherited, y, 20, &[1]),
        (Kind::Inherited, x, 4, &[]),
        (Kind::Inherited, x, 12, &[]),
        (Kind::Inherited, p, 104, &[]),
        (Kind::Inherited, p, 112, &[]),
    ])
}

#[test]
fn mixed_alignment_exact_and_abi_word_cycle() -> Result<(), String> {
    // y = x + 4 (exact), z = align(y), x = word(z + 8) and x = z inside the cycle.
    // Entering it: z = q + 16 (exact), z = word(r + 32), x = align(s); w = align(z) leaves it.
    let mut g = Graph::default();
    let [q, r, s, w, x, y, z, t] = std::array::from_fn(|_| g.fresh());
    affine(&mut g, x, y, 4, AffineKind::Exact);
    affine(&mut g, y, z, 0, AffineKind::Alignment);
    affine(&mut g, z, x, 8, AffineKind::AbiWord);
    g.flow(z, x);
    affine(&mut g, q, z, 16, AffineKind::Exact);
    affine(&mut g, r, z, 32, AffineKind::AbiWord);
    affine(&mut g, s, x, 0, AffineKind::Alignment);
    affine(&mut g, z, w, 0, AffineKind::Alignment);
    observe(&mut g, x, 0, t, Some(0));
    observe(&mut g, y, 0, t, Some(1));
    observe(&mut g, z, 0, t, Some(2));
    // An aligned demand reaches z here: it continues through q but never through r's ABI word.
    observe(&mut g, w, 0, t, Some(3));
    assert_eq!(Reference::new(&g).traversed_classes(), [Class::General]);
    golden(&g, t, "mixed", &[
        (Kind::Direct, x, 4, &[1]),
        (Kind::Direct, q, 16, &[2]),
        (Kind::Inherited, q, 16, &[0]),
        (Kind::Inherited, q, 20, &[1]),
        (Kind::Aligned, s, 0, &[0]),
        (Kind::Aligned, s, 4, &[1, 2, 3]),
        (Kind::Aligned, x, 4, &[2, 3]),
        (Kind::Aligned, y, 0, &[2, 3]),
        (Kind::Aligned, z, 0, &[3]),
        (Kind::Aligned, q, 16, &[3]),
        (Kind::Logical, z, 8, &[0]),
        (Kind::Logical, z, 12, &[1]),
        (Kind::Logical, q, 24, &[0]),
        (Kind::Logical, q, 28, &[1]),
        (Kind::Logical, r, 32, &[0, 2]),
        (Kind::Logical, r, 36, &[1]),
        (Kind::Logical, r, 40, &[0]),
        (Kind::Logical, r, 44, &[1]),
    ])
}

#[test]
fn seeded_cyclic_graphs_match_the_path_reference() -> Result<(), String> {
    let mut classes = BTreeMap::<Class, usize>::new();
    for seed in 0..600u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        let mut choose = |len: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as usize % len
        };
        let mut g = Graph { count: 7, ..Graph::default() };
        for _ in 0..3 + choose(4) {
            g.flow(Node(choose(6)), Node(choose(6)));
        }
        for _ in 0..2 + choose(4) {
            let kind = [AffineKind::Exact, AffineKind::Exact, AffineKind::AbiWord, AffineKind::Alignment][choose(4)];
            let delta = if kind == AffineKind::Alignment { 0 } else { [-8, -4, 0, 4, 8, 124][choose(6)] };
            let width = [Width::B32, Width::B8][choose(2)];
            g.affine(Affine { base: Node(choose(6)), result: Node(choose(6)), delta, width, kind });
        }
        for index in 0..1 + choose(3) {
            let at = Node(choose(6));
            let field = load([-4, 0, 4, 124][choose(4)]);
            g.field(at, field, Node(6));
            if choose(2) == 0 {
                g.field_origins.entry((at, field, Node(6))).or_default().insert(origin(index));
            }
        }
        for class in Reference::new(&g).traversed_classes() {
            *classes.entry(class).or_default() += 1;
        }
        agree(&g, &format!("seed {seed}"))?;
    }
    // Walks traverse cycles of every class, as production's rules would classify them.
    assert!([Class::NoShift, Class::OneSource, Class::General].iter().all(|c| classes.get(c).is_some_and(|&n| n >= 20)),
        "traversed cycle classes {classes:?}");
    Ok(())
}

/// The widening fallback: production matches the reference walk that widens
/// inside `General` SCCs after one step, and every row it keeps (with its
/// witnesses) is a row of the exact projection.
#[test]
fn widened_general_cycles_match_the_reference_and_keep_only_exact_rows() -> Result<(), String> {
    let (mut dropped, mut general) = (0, 0);
    for seed in 0..600u64 {
        let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        let mut choose = |len: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as usize % len
        };
        let mut g = Graph { count: 7, ..Graph::default() };
        for _ in 0..3 + choose(4) {
            g.flow(Node(choose(6)), Node(choose(6)));
        }
        for _ in 0..2 + choose(5) {
            let kind = [AffineKind::Exact, AffineKind::Exact, AffineKind::AbiWord, AffineKind::Alignment][choose(4)];
            let delta = if kind == AffineKind::Alignment { 0 } else { [-8, -4, 0, 4, 8, 124][choose(6)] };
            g.affine(Affine { base: Node(choose(6)), result: Node(choose(6)), delta, width: Width::B32, kind });
        }
        for index in 0..1 + choose(3) {
            let at = Node(choose(6));
            let field = load([-4, 0, 4, 124][choose(4)]);
            g.field(at, field, Node(6));
            if choose(2) == 0 {
                g.field_origins.entry((at, field, Node(6))).or_default().insert(origin(index));
            }
        }
        let case = format!("widened seed {seed}");
        let exact = agree_in(&g, &format!("exact seed {seed}"), false)?;
        let widened = agree_in(&g, &case, true)?;
        for (row, witnesses) in &widened {
            let full = exact.get(row).unwrap_or_else(|| panic!("{case}: {row:?} is not an exact row"));
            let mut union = full.clone();
            union.merge(witnesses);
            assert_eq!(&union, full, "{case}: witnesses of {row:?}");
        }
        dropped += usize::from(widened.len() < exact.len());
        general += usize::from(Reference::new(&g).traversed_classes().contains(&Class::General));
    }
    // The fallback is exercised: it drops rows on some graphs with general cycles.
    assert!(general >= 20 && dropped >= 5, "general {general}, dropped {dropped}");
    Ok(())
}

fn random_affine(g: &mut Graph, base: Node, result: Node, choose: &mut dyn FnMut(usize) -> usize) {
    let kind = [AffineKind::Exact, AffineKind::Exact, AffineKind::AbiWord, AffineKind::Alignment][choose(4)];
    let delta = if kind == AffineKind::Alignment { 0 } else { [-8, -4, 4, 8, 12][choose(5)] };
    g.affine(Affine { base, result, delta, width: Width::B32, kind });
}

/// Larger graphs: a chain of cyclic clusters, so walks cross several SCCs of
/// different classes, with mixed widths, accesses and targets sharing offsets.
#[test]
fn chained_cyclic_clusters_match_the_path_reference() -> Result<(), String> {
    const CLUSTERS: usize = 4;
    const SIZE: usize = 5;
    let mut classes = BTreeMap::<Class, usize>::new();
    let mut shared = 0;
    for seed in 0..400u64 {
        let mut state = seed.wrapping_mul(0xd1b5_4a32_d192_ed03) | 1;
        let mut choose = |len: usize| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) as usize % len
        };
        let targets = [Node(CLUSTERS * SIZE), Node(CLUSTERS * SIZE + 1)];
        let mut g = Graph { count: CLUSTERS * SIZE + 2, ..Graph::default() };
        for cluster in 0..CLUSTERS {
            let node = |i: usize| Node(cluster * SIZE + i);
            for _ in 0..2 + choose(3) {
                g.flow(node(choose(SIZE)), node(choose(SIZE)));
            }
            for _ in 0..1 + choose(3) {
                let (base, result) = (node(choose(SIZE)), node(choose(SIZE)));
                random_affine(&mut g, base, result, &mut choose);
            }
            // Walks run from results to bases: link this cluster's bases to the next one's results.
            if cluster + 1 < CLUSTERS {
                let (base, result) = (Node((cluster + 1) * SIZE + choose(SIZE)), node(choose(SIZE)));
                if choose(2) == 0 {
                    g.flow(base, result);
                } else {
                    random_affine(&mut g, base, result, &mut choose);
                }
            }
        }
        for index in 0..3 + choose(4) {
            let at = Node(choose(SIZE));
            let field = Field {
                offset: [0, 4, 8][choose(3)],
                width: [Width::B8, Width::B16, Width::B32][choose(3)],
                access: [AccessKind::Load, AccessKind::Store][choose(2)],
                big_endian: false,
            };
            let target = targets[choose(2)];
            g.field(at, field, target);
            if choose(3) != 0 {
                g.field_origins.entry((at, field, target)).or_default().insert(origin(index));
            }
        }
        let fields: Vec<_> = g.fields.iter().collect();
        shared += fields.windows(2).filter(|w| w[0].0 == w[1].0 && w[0].1.offset == w[1].1.offset).count();
        for class in Reference::new(&g).traversed_classes() {
            *classes.entry(class).or_default() += 1;
        }
        agree(&g, &format!("clustered seed {seed}"))?;
    }
    assert!([Class::NoShift, Class::OneSource, Class::General].iter().all(|c| classes.get(c).is_some_and(|&n| n >= 20)),
        "traversed cycle classes {classes:?}");
    // Observations sharing a base and offset share one production traversal.
    assert!(shared >= 50, "only {shared} adjacent observations share a base and offset");
    Ok(())
}
