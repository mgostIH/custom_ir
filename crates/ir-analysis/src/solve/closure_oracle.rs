use super::{
    AddressGraph, FIELD_LIMITS, FieldLimits, FieldWork, Observation, Projected, ProjectionScratch,
    Saturation, Subtypes, add_affine_identities, closure::Closure, evidence, project_fields,
    saturate_with_limits, shape,
};
use crate::AnalysisError;
use crate::model::{
    AccessKind, Affine, AffineKind, Claim, Direction, Field, Graph, Inferred, Node, Origin, Strength, Tag, Witnesses,
};
use arch_common::registers::gba::ARM;
use ir_core::{
    ast::{BlockId, Width},
    provenance::{Address, Site},
};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt::Debug,
};

// Interpret the six rules by rescanning the original-node tuples each round.
// There are no indexes, representatives, path shortcuts, or traversal order assumptions.
struct Naive {
    sub: Subtypes,
    direct: BTreeSet<Observation>,
    supers: BTreeSet<Observation>,
    variance: Subtypes,
}

impl Naive {
    fn new(sub: &Subtypes) -> Self {
        Self {
            sub: sub.clone(),
            direct: BTreeSet::new(),
            supers: BTreeSet::new(),
            variance: Subtypes::new(),
        }
    }

    fn field(&mut self, o: Observation, direct: bool) {
        if direct {
            self.direct.insert(o);
        } else {
            self.supers.insert(o);
        }
    }

    fn run(&mut self) -> Subtypes {
        let before = self.variance.clone();
        loop {
            // FieldEdge ⊆ SuperField; Sub copies SuperField from sup to sub.
            let mut supers = self.direct.clone();
            for &(sub, sup) in &self.sub {
                for &(base, field, target) in &self.supers {
                    if base == sup {
                        supers.insert((sub, field, target));
                    }
                }
            }

            // Match an observed projection with a same-label super projection.
            let mut variance = Subtypes::new();
            for &(base, field, x) in &self.direct {
                for &(other, label, y) in &self.supers {
                    if base == other && field == label && x != y {
                        variance.insert(match field.access {
                            AccessKind::Load => (x, y),
                            AccessKind::Store => (y, x),
                        });
                    }
                }
            }

            // A store and a load meeting at a common subtype yield store <: load.
            for &(p, store, x) in &self.supers {
                if store.access == AccessKind::Store {
                    let load = Field { access: AccessKind::Load, ..store };
                    for &(base, field, y) in &self.supers {
                        if p == base && load == field && x != y {
                            variance.insert((x, y));
                        }
                    }
                }
            }

            let sizes = (self.sub.len(), self.supers.len(), self.variance.len());
            self.sub.extend(self.variance.iter().copied());
            self.supers.extend(supers);
            self.variance.extend(variance);
            if sizes == (self.sub.len(), self.supers.len(), self.variance.len()) {
                return self.variance.difference(&before).copied().collect();
            }
        }
    }
}

struct Comparison {
    expected: Naive,
    actual: Closure,
    sub: Subtypes,
    work: FieldWork,
}

/// Limits that never create closure hubs, so every derived pair is an explicit edge.
const PAIRS: FieldLimits = FieldLimits { hub_threshold: usize::MAX, ..FIELD_LIMITS };

impl Comparison {
    fn new(count: usize, sub: &Subtypes) -> Result<Self, AnalysisError> {
        let mut work = field_work();
        Ok(Self {
            expected: Naive::new(sub),
            actual: Closure::new(count, sub, PAIRS, &mut work)?,
            sub: sub.clone(),
            work,
        })
    }

    fn field(&mut self, observation: Observation, direct: bool) -> Result<(), AnalysisError> {
        self.expected.field(observation, direct);
        self.actual.field(observation, direct, &mut self.work)
    }

    fn run(&mut self, case: impl Debug) -> Result<Subtypes, AnalysisError> {
        let expected = self.expected.run();
        let actual = self.actual.run(&mut self.work)?;
        assert_eq!(actual, expected, "{case:?}: newly derived Variance");
        self.sub.extend(actual.iter().copied());
        assert_eq!(self.sub, self.expected.sub, "{case:?}: Sub");
        assert_eq!(self.actual.supers(), self.expected.supers, "{case:?}: SuperField");
        Ok(actual)
    }
}

fn field_work() -> FieldWork {
    FieldWork { limit: FIELD_LIMITS.work, remaining: FIELD_LIMITS.work }
}

fn retain(old: &mut BTreeMap<Observation, Witnesses>, next: BTreeMap<Observation, Witnesses>) {
    for (observation, origins) in next {
        old.entry(observation).or_default().merge(&origins);
    }
}

// Rebuild the full projection on the oracle side and compare against delta
// evaluation of both stages. The shape oracle checks recording itself.
fn compare<'g>(g: &'g Graph, case: impl Debug) -> Result<Saturation<'g>, AnalysisError> {
    let mut seeds = Cow::Borrowed(&g.subtypes);
    add_affine_identities(&g.affines, &mut seeds);
    let mut check = Comparison::new(g.count, &seeds)?;
    for &o in &g.fields {
        check.field(o, true)?;
    }
    let mut projected = Projected::default();
    let mut work = field_work();
    for round in 0.. {
        if !g.affines.is_empty() {
            let next = project_fields(g, &check.expected.sub, FIELD_LIMITS, &mut work)?;
            for &o in next.direct.keys() {
                check.field(o, true)?;
            }
            for &o in next.inherited.keys() {
                check.field(o, false)?;
            }
            retain(&mut projected.direct, next.direct);
            retain(&mut projected.inherited, next.inherited);
            retain(&mut projected.sketches, next.sketches);
        }
        let before = check.expected.sub.len();
        check.run((&case, round))?;
        if g.affines.is_empty() || check.expected.sub.len() == before {
            break;
        }
    }
    assert!(check.run((&case, "idle run"))?.is_empty());

    let actual = saturate_with_limits(g, PAIRS)?;
    assert_eq!(actual.subtypes.as_ref(), &check.expected.sub, "{case:?}: solved Sub");
    let mut expected = vec![Inferred::default(); g.count];
    shape::record(g, &check.expected.sub, &projected, &mut expected, FIELD_LIMITS.shape_slots, FIELD_LIMITS.view)?;
    evidence::propagate(g, &check.expected.sub, &mut expected);
    assert_eq!(actual.types.len(), expected.len(), "{case:?}: node count");
    for (i, (actual, expected)) in actual.types.iter().zip(&expected).enumerate() {
        assert_eq!(actual.own_fields(), expected.own_fields(), "{case:?}: Node({i}) own fields");
        assert_eq!(actual, expected, "{case:?}: Node({i}) sketch");
    }
    Ok(actual)
}

fn load(offset: i64) -> Field {
    Field { offset, width: Width::B32, access: AccessKind::Load, big_endian: false }
}

fn store(offset: i64) -> Field {
    Field { access: AccessKind::Store, ..load(offset) }
}

#[test]
fn seeded_diamonds_and_cycles_match_the_six_rules() -> Result<(), AnalysisError> {
    for seed in 0..24u64 {
        let mut state = seed + 1;
        let mut choose = |len| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 32) as usize % len
        };
        let mut g = Graph { count: 13, ..Graph::default() };
        for (a, b) in [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 4)] {
            g.flow(Node(a), Node(b));
        }
        g.field(Node(1), load(0), Node(7));
        g.field(Node(2), load(0), Node(8));
        g.field(Node(3), store(0), Node(9));
        g.field(Node(4), load(0), Node(10));
        g.field(Node(6), store(0), Node(11));
        for _ in 0..6 {
            g.flow(Node(choose(12)), Node(choose(12)));
        }
        for _ in 0..16 {
            let field = Field {
                offset: [-4, 0, 4][choose(3)],
                width: [Width::B8, Width::B32][choose(2)],
                access: [AccessKind::Load, AccessKind::Store][choose(2)],
                big_endian: false,
            };
            g.field(Node(choose(12)), field, Node(choose(12)));
        }
        compare(&g, seed).map_err(|error| AnalysisError::Internal(format!("seed {seed}: {error}")))?;
    }
    Ok(())
}

#[test]
fn late_cycles_and_direct_witnesses_keep_original_node_ids() -> Result<(), AnalysisError> {
    let [a, b, x, y, low, high] = std::array::from_fn(Node);
    let mut check = Comparison::new(6, &Subtypes::from([(a, b), (low, high), (x, y)]))?;
    check.field((a, load(0), x), true)?;
    check.field((b, load(0), y), false)?;
    // Variance produced by a rule is observable even if Sub already had that edge.
    assert_eq!(check.run("initial")?, Subtypes::from([(x, y)]));

    check.field((low, load(4), b), true)?;
    check.field((high, load(4), a), true)?;
    assert_eq!(check.run("late base cycle")?, Subtypes::from([(b, a)]));

    // A row already in SuperField can become a FieldEdge. Only then can it
    // constrain the opposite direction and form another cycle.
    check.field((b, load(0), y), true)?;
    assert_eq!(check.run("late direct witness")?, Subtypes::from([(y, x)]));
    check.field((b, load(0), y), true)?;
    assert!(check.run("duplicate direct witness")?.is_empty());
    Ok(())
}

#[test]
fn variance_reopens_affine_projection_without_promoting_inherited_fields() -> Result<(), AnalysisError> {
    let mut g = Graph::default();
    let [low, high, base, address, source, stored, payload, second_base, output, leaf, own, aligned, guard] =
        std::array::from_fn(|_| g.fresh());
    g.flow(low, high);
    g.field(low, load(0), address);
    g.field(high, load(0), source);
    g.field(address, load(2), leaf); // Directly projected to base.load(10).
    g.field(source, load(0), payload);
    g.field(base, load(8), own); // Shadows the inherited shape, but still meets it for variance.
    g.field(base, store(8), stored);
    g.field(payload, load(4), leaf);
    g.field(second_base, store(20), output);
    g.field(aligned, store(4), guard);
    let origin = Origin {
        image: None,
        function: Address { context: ARM, pc: 0 },
        site: Site::Inst(BlockId(0), 0),
        address: None,
    };
    g.field_origins.entry((payload, load(4), leaf)).or_default().insert(origin);
    for (base, result, delta, kind) in [
        (base, address, 8, AffineKind::Exact),
        (second_base, stored, 16, AffineKind::Exact),
        (aligned, payload, 0, AffineKind::Alignment),
    ] {
        g.affine(Affine { base, result, delta, width: Width::B32, kind });
    }

    let actual = compare(&g, "alternating variance and affine projection")?;
    // Each stage unlocks the following one; the alignment projection contributes
    // a shape but must not constrain guard, and inheritance must not add payload <: own.
    assert_eq!(
        actual.subtypes.as_ref(),
        &Subtypes::from([
            (low, high),
            (address, source),
            (stored, own),
            (stored, payload),
            (own, payload),
            (output, leaf),
        ]),
    );
    assert_eq!(actual.types[base.0][&load(8)], BTreeSet::from([own, payload]));
    for view in [super::FieldView::Observed, super::FieldView::RelatedCandidate] {
        let types = super::solve_view(&g, view).map_err(AnalysisError::Internal)?;
        assert_eq!(types[base.0][&load(8)], BTreeSet::from([own]));
        assert_eq!(types[aligned.0].field(&load(4)).is_some(), view == super::FieldView::RelatedCandidate);
    }
    assert_eq!(actual.types[base.0][&load(10)], BTreeSet::from([leaf]));
    assert!(actual.types[aligned.0].field(&load(4)).is_none());
    {
        let (base, label) = (second_base, load(20));
        assert_eq!(actual.types[base.0][&label], BTreeSet::from([leaf]));
        assert_eq!(
            actual.types[base.0].field_origins(label, leaf),
            g.field_origins.get(&(payload, load(4), leaf)),
        );
    }
    Ok(())
}

#[test]
fn variance_closes_a_cycle_with_two_affine_sources() -> Result<(), AnalysisError> {
    let mut g = Graph::default();
    let [p, x, q, y, join, target] = std::array::from_fn(|_| g.fresh());
    for (base, result, delta) in [(p, x, 8), (q, y, 16)] {
        g.affine(Affine { base, result, delta, width: Width::B32, kind: AffineKind::Exact });
    }
    g.flow(x, y);
    g.field(x, load(0), target);
    g.field(join, store(100), y);
    g.field(join, load(100), p);
    g.field(join, load(100), q);

    let actual = compare(&g, "variance closes a two-source affine cycle")?;
    assert!(actual.subtypes.contains(&(y, p)));
    assert!(actual.subtypes.contains(&(y, q)));
    assert_eq!(actual.types[p.0][&load(8)], BTreeSet::from([target]));
    assert_eq!(actual.types[q.0][&load(24)], BTreeSet::from([target]));
    assert!(!actual.types[q.0].own_fields().targets.contains_key(&load(24)));
    Ok(())
}

#[test]
fn affine_delta_skips_unaffected_observations_and_retains_dormant_edges() -> Result<(), AnalysisError> {
    let mut g = Graph::default();
    let [bridge, read, entry, base, result, other_base, other_result, target, dormant] =
        std::array::from_fn(|_| g.fresh());
    for (base, result) in [(base, result), (other_base, other_result)] {
        g.affine(Affine { base, result, delta: 8, width: Width::B32, kind: AffineKind::Exact });
    }
    g.field(read, load(4), target);
    g.field(read, load(8), target);
    g.field(other_result, load(0), target);

    let mut work = field_work();
    let mut scratch = ProjectionScratch::default();
    let mut index = AddressGraph::new(&g, &g.subtypes, &mut work)?;
    let initial = index.project_affected(FIELD_LIMITS, &mut scratch, &mut work)?;
    assert_eq!(initial.direct.keys().copied().collect::<Vec<_>>(), [(other_base, load(8), target)]);
    assert!(initial.inherited.is_empty());

    index.add_subtypes(&Subtypes::from([(bridge, read), (dormant, other_result)]), &mut work)?;
    let before = work.remaining;
    let unaffected = index.project_affected(FIELD_LIMITS, &mut scratch, &mut work)?;
    assert_eq!(before, work.remaining);
    assert!(unaffected.direct.is_empty() && unaffected.inherited.is_empty() && unaffected.sketches.is_empty());

    // The first edge sorts before the one making its source reachable, and
    // neither new edge directly touches the original observation at `read`.
    index.add_subtypes(&Subtypes::from([(entry, bridge), (result, entry)]), &mut work)?;
    let changed = index.project_affected(FIELD_LIMITS, &mut scratch, &mut work)?;
    assert!(changed.direct.is_empty());
    assert_eq!(
        changed.inherited.keys().copied().collect::<Vec<_>>(),
        [(base, load(12), target), (base, load(16), target)],
    );
    Ok(())
}

#[test]
fn staged_affine_deltas_match_full_rescans() -> Result<(), AnalysisError> {
    for seed in 0..32u64 {
        let mut state = seed + 1;
        let mut choose = |len| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 32) as usize % len
        };
        let mut g = Graph { count: 10, ..Graph::default() };
        for _ in 0..4 {
            let kind = [AffineKind::Exact, AffineKind::AbiWord, AffineKind::Alignment][choose(3)];
            g.affine(Affine {
                base: Node(choose(8)),
                result: Node(choose(8)),
                delta: if kind == AffineKind::Alignment { 0 } else { [-4, 4, 8][choose(3)] },
                width: Width::B32,
                kind,
            });
        }
        for i in 0..8 {
            let row = (Node(i), load([-4, 0, 4][choose(3)]), Node(8 + choose(2)));
            g.field(row.0, row.1, row.2);
            g.field_origins.entry(row).or_default().insert(Origin {
                image: None,
                function: Address { context: ARM, pc: 0 },
                site: Site::Inst(BlockId(0), i),
                address: None,
            });
        }
        let mut sub = Subtypes::new();
        let mut work = field_work();
        let mut oracle_work = field_work();
        let mut index = AddressGraph::new(&g, &sub, &mut work)?;
        let mut scratch = ProjectionScratch::default();
        let mut actual = Projected::default();
        let mut expected = Projected::default();
        for stage in 0..5 {
            if stage != 0 {
                let fresh = (0..4)
                    .map(|_| (Node(choose(8)), Node(choose(8))))
                    .filter(|&(a, b)| a != b && sub.insert((a, b)))
                    .collect();
                index.add_subtypes(&fresh, &mut work)?;
            }
            let incremental = index.project_affected(FIELD_LIMITS, &mut scratch, &mut work)?;
            let rescan = project_fields(&g, &sub, FIELD_LIMITS, &mut oracle_work)?;
            retain(&mut actual.direct, incremental.direct);
            retain(&mut actual.inherited, incremental.inherited);
            retain(&mut actual.sketches, incremental.sketches);
            retain(&mut expected.direct, rescan.direct);
            retain(&mut expected.inherited, rescan.inherited);
            retain(&mut expected.sketches, rescan.sketches);
            assert_eq!(actual.direct, expected.direct, "seed {seed}, stage {stage}: direct");
            assert_eq!(actual.inherited, expected.inherited, "seed {seed}, stage {stage}: inherited");
            assert_eq!(actual.sketches, expected.sketches, "seed {seed}, stage {stage}: sketch");
        }
    }
    Ok(())
}

#[test]
fn dense_variance_fails_closed_with_tight_budgets() -> Result<(), AnalysisError> {
    let mut g = Graph::default();
    let base = g.fresh();
    for _ in 0..8 {
        let x = g.fresh();
        let y = g.fresh();
        g.field(base, store(0), x);
        g.field(base, load(0), y);
    }
    let actual = compare(&g, "dense store/load join")?;
    // The bridge contributes 8 × 8 pairs, plus both directions between distinct
    // store targets and between distinct load targets (two observed labels).
    assert_eq!(actual.subtypes.len(), 8 * 8 + 2 * 8 * 7);
    for (limits, diagnostic) in [
        (FieldLimits { relation_rows: 32, ..FIELD_LIMITS }, "analysis relation budget"),
        (FieldLimits { work: 0, ..FIELD_LIMITS }, "analysis field work budget"),
    ] {
        match saturate_with_limits(&g, limits) {
            Ok(_) => panic!("expected {diagnostic}, got a solved graph"),
            Err(error) => assert!(error.to_string().contains(diagnostic), "{error}"),
        }
    }
    Ok(())
}

/// Graph nodes each graph node reaches through any path, hubs included.
fn reach(solved: &Saturation<'_>, count: usize) -> Vec<BTreeSet<usize>> {
    let mut next = vec![Vec::new(); solved.nodes];
    for &(a, b) in solved.subtypes.iter() {
        next[a.0].push(b.0);
    }
    (0..count).map(|start| {
        let mut seen = BTreeSet::from([start]);
        let mut pending = vec![start];
        while let Some(n) = pending.pop() {
            for &m in &next[n] {
                if seen.insert(m) {
                    pending.push(m);
                }
            }
        }
        seen.into_iter().filter(|&n| n < count && n != start).collect()
    }).collect()
}

/// The weak component of each graph node, named by its smallest graph node.
fn weak(solved: &Saturation<'_>, count: usize) -> Vec<usize> {
    let mut sets = shape::Disjoint::new(solved.nodes);
    for &(a, b) in solved.subtypes.iter() {
        sets.join(a.0, b.0);
    }
    let mut name = BTreeMap::new();
    (0..count).map(|n| *name.entry(sets.find(n)).or_insert(n)).collect()
}

#[test]
fn hubs_preserve_pairs_weak_components_sketches_and_evidence() -> Result<(), AnalysisError> {
    // Small enough that exponential random walks fail fast on either side.
    const SMALL_WORK: usize = 1_000_000;
    let (mut decided, mut hubbed, mut exhausted) = (0, 0, 0);
    for seed in 0..64u64 {
        let mut state = seed + 1;
        let mut choose = |len| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 32) as usize % len
        };
        let mut g = Graph { count: 24, ..Graph::default() };
        // Acyclic seed flows: cycles come only from derived variance.
        for _ in 0..18 {
            let (a, b) = (choose(24), choose(24));
            if a < b {
                g.flow(Node(a), Node(b));
            }
        }
        // Few bases and labels, so slots hold many targets and hubs nest.
        for _ in 0..28 {
            let field = Field {
                offset: [0, 4][choose(2)],
                width: Width::B32,
                access: [AccessKind::Load, AccessKind::Store][choose(2)],
                big_endian: false,
            };
            g.field(Node(choose(6)), field, Node(choose(24)));
        }
        for _ in 0..3 {
            let kind = [AffineKind::Exact, AffineKind::AbiWord, AffineKind::Alignment][choose(3)];
            g.affine(Affine {
                base: Node(choose(24)),
                result: Node(choose(24)),
                delta: if kind == AffineKind::Alignment { 0 } else { [-4, 4, 8][choose(3)] },
                width: Width::B32,
                kind,
            });
        }
        // More origins than a witness set keeps exercise the cap across hubs.
        for i in 0..12 {
            let claim = Claim {
                direction: [Direction::Requires, Direction::Produces][choose(2)],
                strength: Strength::Strong,
                tag: [Tag::Signed, Tag::Pointer][choose(2)],
            };
            let origin = Origin { image: None, function: Address { context: ARM, pc: 0 }, site: Site::Inst(BlockId(0), i), address: None };
            let mut origins = Witnesses::default();
            origins.insert(origin);
            g.observe(Node(choose(24)), claim, &origins);
        }
        // Dense random affine cycles can exhaust the projection budget with or
        // without hubs; compare the graphs the explicit-pair solve decides.
        let Ok(pairs) = saturate_with_limits(&g, FieldLimits { work: SMALL_WORK, ..PAIRS }) else { continue };
        decided += 1;
        for threshold in [4, 2, 1] {
            let limits = FieldLimits { hub_threshold: threshold, work: SMALL_WORK, ..FIELD_LIMITS };
            let solved = match saturate_with_limits(&g, limits) {
                Ok(solved) => solved,
                // Hubs change which pairs reach each affine projection round. On
                // dense random cycles that walk is exponential, so a round can
                // exhaust the metered budget; that fails closed and is counted.
                Err(AnalysisError::Budget(_)) => {
                    exhausted += 1;
                    continue;
                }
                Err(error) => return Err(AnalysisError::Internal(format!("seed {seed}, threshold {threshold}: {error}"))),
            };
            hubbed += usize::from(solved.nodes > g.count);
            let case = format!("seed {seed}, threshold {threshold}");
            assert_eq!(reach(&solved, g.count), reach(&pairs, g.count), "{case}: reachability");
            assert_eq!(weak(&solved, g.count), weak(&pairs, g.count), "{case}: weak components");
            for (i, (actual, expected)) in solved.types.iter().zip(&pairs.types).enumerate() {
                assert_eq!(actual, expected, "{case}: Node({i}) sketch and evidence");
            }
        }
    }
    assert!(decided >= 40, "only {decided} of 64 cases solved without hubs");
    assert!(exhausted * 10 <= 3 * decided, "{exhausted} of {} hub solves exhausted a budget", 3 * decided);
    assert!(hubbed >= 2 * decided, "most cases must create hubs, got {hubbed} of {}", 3 * decided);
    Ok(())
}

#[test]
fn a_store_hub_through_a_node_and_back_adds_no_copy_step() -> Result<(), AnalysisError> {
    // `b` stores `t` and inherits the distinct stored targets of 20 bases: the
    // store slot becomes a hub with both `t -> H` (a super target) and `H -> t`
    // (the direct target). Explicit pairs never relate `t` to itself.
    let store = Field { offset: 0, width: Width::B32, access: AccessKind::Store, big_endian: false };
    let load = Field { access: AccessKind::Load, ..store };
    let (b, t, p, x) = (Node(0), Node(1), Node(2), Node(3));
    let mut g = Graph { count: 4, ..Graph::default() };
    g.field(b, store, t);
    for _ in 0..20 {
        let (base, target) = (g.fresh(), g.fresh());
        g.flow(b, base);
        g.field(base, store, target);
    }
    // An exact address step into `t` projects the field observed at `t` to `p`.
    g.affine(Affine { base: p, result: t, delta: 4, width: Width::B32, kind: AffineKind::Exact });
    g.field(t, load, x);
    let pairs = saturate_with_limits(&g, PAIRS)?;
    let hubbed = saturate_with_limits(&g, FIELD_LIMITS)?;
    assert!(hubbed.nodes > g.count, "the fixture must create a hub");
    assert!(!pairs.subtypes.contains(&(t, t)));
    // A self step would revisit `t` and project its field to `p` once more: the
    // tightest observation budget the pairs fit must fit the hub solve too.
    let fits = |limits: FieldLimits| (1..=64).find(|&rows| saturate_with_limits(&g, FieldLimits { projection_rows: rows, ..limits }).is_ok());
    assert_eq!(fits(FIELD_LIMITS), fits(PAIRS));
    for (i, (actual, expected)) in hubbed.types.iter().zip(&pairs.types).enumerate() {
        assert_eq!(actual, expected, "Node({i}) sketch and evidence");
    }
    Ok(())
}
