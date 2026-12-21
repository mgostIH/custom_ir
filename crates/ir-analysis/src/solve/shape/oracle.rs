use super::super::{
    FIELD_LIMITS, FieldLimits, Observation, Projected, Subtypes, add_affine_identities, evidence,
    saturate_fields, saturate_with_limits,
};
use super::record;
use crate::{
    AccessKind, Analysis, AnalysisError, Field, Graph, Inferred, Node, Origin, Witnesses, analyze_with_provenance,
    layout::Layout,
    model::{Affine, AffineKind, SketchFields},
};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_core::{
    ast::{BlockId, RegId, Width},
    provenance::{Address, Site, SourceInst},
    text::parse,
};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt::Debug,
    sync::Arc,
};

type Eager = BTreeMap<Field, BTreeMap<Node, Vec<Origin>>>;

// The projection/variance closure is unchanged. Check its output with an eager
// materializer that walks subtype edges separately for each recipient, then
// scans observations and caps witnesses after sorting the full union. It has no
// component cache, storage sharing, or dependency on Witnesses::merge.
fn eager(g: &Graph, subtypes: &Subtypes, projected: &Projected) -> Vec<Eager> {
    fn witnessed<'a>(
        (o, w): (&'a Observation, &'a Witnesses),
    ) -> (&'a Observation, Option<&'a Witnesses>) {
        (o, Some(w))
    }
    let raw = g.fields.iter().map(|o| (o, g.field_origins.get(o)));
    let direct = raw.chain(projected.direct.iter().map(witnessed));
    let all = direct.clone().chain(
        projected
            .inherited
            .iter()
            .chain(&projected.sketches)
            .map(witnessed),
    );
    (0..g.count)
        .map(|recipient| {
            let recipient = Node(recipient);
            let mut reachable = BTreeSet::from([recipient]);
            let mut pending = vec![recipient];
            while let Some(node) = pending.pop() {
                for &(a, b) in subtypes {
                    let next = if a == node {
                        b
                    } else if b == node {
                        a
                    } else {
                        continue;
                    };
                    if reachable.insert(next) {
                        pending.push(next);
                    }
                }
            }
            let mut own = Eager::new();
            let mut inherited = Eager::new();
            for (&(base, field, target), origins) in direct.clone() {
                if base == recipient {
                    let slot = own.entry(field).or_default().entry(target).or_default();
                    slot.extend(origins.into_iter().flat_map(Witnesses::iter).copied());
                }
            }
            for (&(base, field, target), origins) in all.clone() {
                if reachable.contains(&base) && !own.contains_key(&field) {
                    let slot = inherited.entry(field).or_default().entry(target).or_default();
                    slot.extend(origins.into_iter().flat_map(Witnesses::iter).copied());
                }
            }
            own.append(&mut inherited);
            for targets in own.values_mut() {
                for origins in targets.values_mut() {
                    origins.sort_unstable();
                    origins.dedup();
                    origins.truncate(4);
                }
            }
            own
        })
        .collect()
}

fn assert_sketches(types: &[Inferred], expected: &[Eager], case: impl Debug) {
    assert_eq!(types.len(), expected.len(), "{case:?}");
    let labels: BTreeSet<_> = expected
        .iter()
        .flat_map(BTreeMap::keys)
        .copied()
        .chain([load(i64::MAX)])
        .collect();
    for (node, (ty, expected)) in types.iter().zip(expected).enumerate() {
        let fields: Vec<_> = expected
            .iter()
            .map(|(field, targets)| (field, targets.keys().copied().collect::<BTreeSet<_>>()))
            .collect();
        assert_eq!(
            ty.fields().collect::<Vec<_>>(),
            fields.iter().map(|(f, t)| (*f, t)).collect::<Vec<_>>(),
            "{case:?}, node {node}"
        );
        for field in &labels {
            assert_eq!(
                ty.field(field),
                fields.iter().find_map(|(f, t)| (*f == field).then_some(t)),
                "{case:?}, node {node}, {field:?}"
            );
            // Include absent targets: an own field must also mask any origins
            // stored for inherited targets not present in the own target set.
            for target in (0..types.len()).map(Node) {
                let expected = expected
                    .get(field)
                    .and_then(|targets| targets.get(&target))
                    .filter(|origins| !origins.is_empty());
                assert_eq!(
                    field_origins(ty, *field, target).as_ref(),
                    expected,
                    "{case:?}, node {node}, {field:?}, target {target:?}"
                );
            }
        }
    }
}

// The reference compares one sketch per graph node, so derived pairs stay explicit edges.
fn closure(g: &Graph) -> Result<(Cow<'_, Subtypes>, Projected), AnalysisError> {
    let mut subtypes = Cow::Borrowed(&g.subtypes);
    add_affine_identities(&g.affines, &mut subtypes);
    let limits = FieldLimits { hub_threshold: usize::MAX, ..FIELD_LIMITS };
    let (projected, _) = saturate_fields(g, &mut subtypes, limits, None)?;
    Ok((subtypes, projected))
}

fn layout_input(constraints: Graph, types: Vec<Inferred>) -> Analysis {
    Analysis {
        signed_pointer_word: None,
        widths: (0..types.len()).map(|n| (Node(n), Width::B32)).collect(),
        types,
        constraints,
        values: BTreeMap::new(),
        signatures: BTreeMap::new(),
        return_stack_deltas: BTreeMap::new(),
        closed_writes: Default::default(),
        returning_preserved: Default::default(),
        fixed_writes: Default::default(),
        frames: BTreeMap::new(),
        scoped_nodes: BTreeMap::new(),
        calls: BTreeMap::new(),
        constant_accesses: BTreeMap::new(),
        immutable_literals: BTreeMap::new(),
        ranges: BTreeMap::new(),
        receipt_types: Default::default(),
        inductions: BTreeMap::new(),
        strided: BTreeMap::new(),
        strided_arguments: BTreeMap::new(),
        return_values: BTreeMap::new(),
        declared_noreturn: Default::default(),
        unmodeled: Default::default(),
        unmodeled_calls: Default::default(),
        facts: BTreeMap::new(),
    }
}

fn assert_layouts(
    g: Graph,
    types: Vec<Inferred>,
    expected: Vec<Eager>,
    case: impl Debug,
) -> Result<(), String> {
    let eager_types = types
        .iter()
        .zip(expected)
        .map(|(ty, fields)| {
            let mut eager = Inferred::default();
            eager.tags = ty.tags;
            eager.evidence.clone_from(&ty.evidence);
            let own = eager.own_fields_mut();
            for (field, targets) in fields {
                for (target, origins) in targets {
                    let mut witnesses = Witnesses::default();
                    for origin in origins {
                        witnesses.insert(origin);
                    }
                    own.targets.entry(field).or_default().insert(target);
                    if !witnesses.is_empty() {
                        own.origins.insert((field, target), witnesses);
                    }
                }
            }
            eager
        })
        .collect();
    let sharing = layout_input(g.clone(), types);
    let eager = layout_input(g, eager_types);
    let actual = Layout::build(&sharing)?;
    let expected = Layout::build(&eager)?;
    assert_eq!(actual, expected, "layout structure and provenance, {case:?}");
    for n in (0..sharing.types.len()).map(Node) {
        assert_eq!(
            actual.render_node(n),
            expected.render_node(n),
            "{case:?}, {n:?}"
        );
    }
    for shape in expected.shapes() {
        assert_eq!(
            actual.render_shape(shape.id),
            expected.render_shape(shape.id),
            "{case:?}, {}",
            shape.id
        );
    }
    Ok(())
}

fn load(offset: i64) -> Field {
    Field {
        offset,
        width: Width::B32,
        access: AccessKind::Load,
        big_endian: false,
    }
}

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn origin(site: usize) -> Origin {
    Origin {
        image: None,
        function: at(8192),
        site: Site::Inst(BlockId(0), site),
        address: None,
    }
}

fn observe(g: &mut Graph, base: Node, field: Field, target: Node, sites: &[usize]) {
    g.field(base, field, target);
    for &site in sites {
        g.field_origins
            .entry((base, field, target))
            .or_default()
            .insert(origin(site));
    }
}

fn shift(g: &mut Graph, base: Node, result: Node, delta: i64, kind: AffineKind) {
    g.affine(Affine {
        base,
        result,
        delta,
        width: Width::B32,
        kind,
    });
}

#[test]
fn affine_and_bidirectional_subtype_inheritance_preserve_own_precedence() -> Result<(), Box<dyn std::error::Error>> {
    // Exchange the order in which the opposing sites' witness sets are merged.
    for reverse in [false, true] {
        let mut g = Graph::default();
        let [
            sub, root, mut left, mut right, sup, derived, from, addr, source, from_sub,
            from_sup, target, alternate, stored_a, stored_b, direct_target, inherited_target,
        ] = std::array::from_fn(|_| g.fresh());
        if reverse {
            std::mem::swap(&mut left, &mut right);
        }
        for (a, b) in [
            (sub, root),
            (root, left),
            (root, right),
            (right, sup),
            (addr, source),
            (from_sub, from),
            (from, from_sup),
        ] {
            g.flow(a, b);
        }
        shift(&mut g, root, derived, 12, AffineKind::Exact);
        shift(&mut g, from, addr, 20, AffineKind::Exact);
        let f = load(4);
        observe(&mut g, root, f, target, &[]);
        observe(&mut g, left, f, target, &[12, 9, 7, 10]);
        observe(&mut g, left, f, alternate, &[21]);
        observe(&mut g, right, f, target, &[9, 7, 3, 1]);
        let store = Field {
            access: AccessKind::Store,
            ..f
        };
        observe(&mut g, root, store, stored_a, &[14]);
        observe(&mut g, right, store, stored_b, &[15]);
        observe(&mut g, root, load(12), direct_target, &[16, 20, 18]);
        observe(&mut g, derived, load(0), direct_target, &[19, 17, 16]);
        observe(&mut g, source, load(8), inherited_target, &[22]);

        let (subtypes, projected) = closure(&g)?;
        assert!(subtypes.contains(&(target, alternate)), "covariant load");
        assert!(subtypes.contains(&(stored_b, stored_a)), "contravariant store");
        let expected = eager(&g, &subtypes, &projected);
        let solved = saturate_with_limits(&g, FieldLimits { view: super::FieldView::RelatedCandidate, ..FIELD_LIMITS })?;
        assert_sketches(&solved.types, &expected, reverse);
        let ty = |n: Node| &solved.types[n.0];
        let witnesses = |n, f, target| field_origins(ty(n), f, target);
        let sites = |indices: &[usize]| Some(indices.iter().copied().map(origin).collect::<Vec<_>>());
        assert_eq!(ty(root).field(&f), Some(&BTreeSet::from([target])));
        assert_eq!(witnesses(root, f, target), None);
        assert_eq!(witnesses(root, f, alternate), None);
        for n in [sub, sup] {
            assert_eq!(ty(n).field(&f), Some(&BTreeSet::from([target, alternate])));
            assert_eq!(witnesses(n, f, target), sites(&[1, 3, 7, 9]));
            assert_eq!(witnesses(n, f, alternate), sites(&[21]));
        }
        for n in [sub, root, sup] {
            assert_eq!(ty(n).field(&load(12)), Some(&BTreeSet::from([direct_target])));
            assert_eq!(witnesses(n, load(12), direct_target), sites(&[16, 17, 18, 19]));
        }
        for n in [from_sub, from, from_sup] {
            assert_eq!(ty(n).field(&load(28)), Some(&BTreeSet::from([inherited_target])));
            assert_eq!(witnesses(n, load(28), inherited_target), sites(&[22]));
        }
        assert_eq!(ty(addr).field(&load(28)), None, "no forward shift");
    }
    Ok(())
}

#[test]
fn seeded_graphs_match_eager_targets_witnesses_and_layouts() -> Result<(), Box<dyn std::error::Error>> {
    for seed in 0..16u64 {
        let mut state = seed + 1;
        let mut choose = |len| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            ((state >> 32) as usize) % len
        };
        let mut g = Graph::default();
        let nodes: [Node; 18] = std::array::from_fn(|_| g.fresh());
        for group in nodes.as_chunks::<6>().0 {
            for _ in 0..5 {
                g.flow(group[choose(6)], group[choose(6)]);
            }
            // Acyclic affine definitions can still form cycles with subtype edges.
            for kind in [AffineKind::Exact, AffineKind::AbiWord, AffineKind::Alignment] {
                let a = choose(5);
                let b = a + 1 + choose(5 - a);
                let delta = if kind == AffineKind::Alignment {
                    0
                } else {
                    (choose(5) as i64 - 2) * 4
                };
                shift(&mut g, group[a], group[b], delta, kind);
            }
            for _ in 0..10 {
                let field = Field {
                    offset: choose(5) as i64 * 2 - 4,
                    width: [Width::B8, Width::B16, Width::B32][choose(3)],
                    access: [AccessKind::Load, AccessKind::Store][choose(2)],
                    big_endian: false,
                };
                let sites: [usize; 4] = std::array::from_fn(|_| choose(32));
                observe(&mut g, group[choose(6)], field, group[choose(6)], &sites[..choose(5)]);
            }
        }
        let (subtypes, projected) = closure(&g).map_err(|error| format!("seed {seed}: {error}"))?;
        let expected = eager(&g, &subtypes, &projected);
        let mut types = vec![Inferred::default(); g.count];
        record(&g, &subtypes, &projected, &mut types, FIELD_LIMITS.shape_slots, super::FieldView::RelatedCandidate)?;
        evidence::propagate(&g, &subtypes, &mut types);
        assert_sketches(&types, &expected, seed);
        assert_layouts(g, types, expected, seed)?;
    }
    Ok(())
}

#[test]
fn projected_calls_preserve_all_labels_and_rebase_fresh_payloads() -> Result<(), Box<dyn std::error::Error>> {
    let caller = parse("fn @caller() -> () {
        entry:
            %second: bv32 = read_reg[1, bv32]
            call 0:bv32, 8192:bv32, again
        again:
            write_reg[0, bv32] %second
            call 0:bv32, 8192:bv32, done
        done:
            ret
    }")?;
    let callee = parse("fn @callee() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %first: bv32 = add %base, 4:bv32
            %x: bv32 = read_mem[bv32, le, align=4] %first
            %second: bv32 = add %base, 12:bv32
            %y: bv32 = read_mem[bv32, le, align=4] %second
            ret
    }")?;
    let source = at(8196);
    let analysis = analyze_with_provenance(
        &BTreeMap::from([(at(4096), caller), (at(8192), callee)]),
        &AAPCS,
        &BTreeMap::from([(
            at(8192),
            ir_core::provenance::Provenance::from([(
                origin(2).site,
                vec![SourceInst {
                    address: source,
                    bytes: Box::new([0; 4]),
                }]
                .into(),
            )]),
        )]),
    )?;
    let g = &analysis.constraints;
    let (subtypes, projected) = closure(g)?;
    let candidates = crate::solve::solve_view(g, super::FieldView::RelatedCandidate)?;
    assert_sketches(&candidates, &eager(g, &subtypes, &projected), "related call schemes");
    let callee_base = analysis.signatures[&at(8192)].inputs[&RegId(0)];
    let caller_inputs = &analysis.signatures[&at(4096)].inputs;
    let mut payloads = BTreeSet::new();
    for base in [callee_base, caller_inputs[&RegId(0)], caller_inputs[&RegId(1)]] {
        let ty = &analysis.types[base.0];
        assert_eq!(
            ty.fields().map(|(field, _)| *field).collect::<Vec<_>>(),
            [load(4), load(12)]
        );
        for (field, expected) in [
            (load(4), Origin { address: Some(source), ..origin(2) }),
            (load(12), origin(4)),
        ] {
            let targets = ty.field(&field).expect("callee field reaches the fresh interface");
            let target = *targets.first().expect("observed field has a payload");
            assert_eq!(targets, &BTreeSet::from([target]));
            assert!(payloads.insert(target), "reused payload {target:?} at {base:?} {field:?}");
            assert_eq!(analysis.widths[&target], Width::B32);
            assert_eq!(field_origins(ty, field, target), Some(vec![expected]));
        }
    }
    Ok(())
}

fn field_origins(ty: &Inferred, field: Field, target: Node) -> Option<Vec<Origin>> {
    ty.field_origins(field, target)
        .map(|set| set.iter().copied().collect())
}

fn distinct_slots(types: &[Inferred]) -> (usize, usize) {
    fn slots(fields: &SketchFields) -> usize {
        fields.targets.values().map(BTreeSet::len).sum::<usize>()
            + fields.origins.values().map(|w| 1 + w.iter().len()).sum::<usize>()
    }
    let mut shared = BTreeSet::new();
    let mut total = 0;
    for ty in types {
        total += slots(ty.own_fields());
        if let Some(fields) = ty.inherited_fields() && shared.insert(Arc::as_ptr(fields)) {
            total += slots(fields);
        }
    }
    (total, shared.len())
}

#[test]
fn required_merge_charges_only_retained_targets_and_witnesses() -> Result<(), AnalysisError> {
    let mut g = Graph::default();
    let [base, relay, shared, left, right, target, extra, spare] = std::array::from_fn(|_| g.fresh());
    let subtypes = Subtypes::from([
        (base, left),
        (relay, shared),
        (base, right),
        (relay, base),
        (shared, base),
        (shared, relay),
    ]);
    let field = load(0);
    let distinct = load(4);
    observe(&mut g, left, field, target, &[5, 6, 7, 8]);
    observe(&mut g, left, field, extra, &[]);
    observe(&mut g, left, field, spare, &[]);
    observe(&mut g, right, field, target, &[0, 1, 2]);
    observe(&mut g, base, distinct, extra, &[3]);
    let mut projected = Projected::default();
    projected.inherited.insert((base, field, target), Witnesses::default());
    let run = |limit| {
        let mut types = vec![Inferred::default(); g.count];
        record(&g, &subtypes, &projected, &mut types, limit, super::FieldView::Required)?;
        Ok::<_, AnalysisError>(types)
    };

    // Seed slots: 8 left, 5 right, 4 base (including an empty projected seed).
    // Cloning the largest source starts with a full witness set: the smaller
    // witnesses evict older ones without charging more. The relay and shared
    // nodes add no charge.
    let slots = 8 + 5 + 4 + 6 + 2 + 3;
    let types = run(slots)?;
    let merged = &types[base.0];
    assert_eq!(merged.field(&field), Some(&BTreeSet::from([target, extra, spare])));
    assert_eq!(field_origins(merged, field, target), Some([0, 1, 2, 5].map(origin).to_vec()));
    assert!(merged.field_origins(field, extra).is_none());
    assert_eq!(field_origins(merged, distinct, extra), Some(vec![origin(3)]));
    for node in [relay, shared] {
        assert_eq!(types[node.0].inheritance_key(), merged.inheritance_key());
    }
    assert_eq!(
        run(slots - 1).expect_err("union is one slot over budget").to_string(),
        format!(
            "field sketch materialization exceeds analysis shape budget ({} target and provenance slots)",
            slots - 1,
        ),
    );
    Ok(())
}

#[test]
fn get_mon_data_shape_fanout_is_charged_once_for_all_missing_recipients() -> Result<(), AnalysisError> {
    const FIELDS: usize = 60;
    const CALLS: usize = 35;
    let mut g = Graph::default();
    let mon = g.fresh();
    let labels: [Field; FIELDS] = std::array::from_fn(|i| Field {
        width: [Width::B8, Width::B16, Width::B32][i % 3],
        ..load(4 * i as i64)
    });
    // Register-interface graph after instantiation: 35 calls pass the same mon
    // pointer to fresh formals; each callee's selector-dependent return can take
    // any of its 60 load results. Each instance retains the original load sites.
    let calls: [(Node, Node, [Node; FIELDS]); CALLS] = std::array::from_fn(|_| {
        let [arg, formal, returned, receiver] = std::array::from_fn(|_| g.fresh());
        g.flow(mon, arg);
        g.flow(arg, formal);
        g.flow(returned, receiver);
        let payloads = std::array::from_fn(|i| {
            let payload = g.fresh();
            observe(&mut g, formal, labels[i], payload, &[i]);
            g.flow(payload, returned);
            payload
        });
        (arg, formal, payloads)
    });
    let expected: Vec<_> = labels
        .iter()
        .enumerate()
        .map(|(i, label)| {
            let targets = calls
                .iter()
                .map(|(_, _, targets)| targets[i])
                .collect::<BTreeSet<_>>();
            (label, targets)
        })
        .collect();
    // Per instance/label: one target, a provenance entry, and its lone origin.
    // The own maps and the one inherited map each store those same three slots.
    let own_slots = 3 * CALLS * FIELDS;
    let limits = FieldLimits {
        shape_slots: 2 * own_slots,
        view: super::FieldView::RelatedCandidate,
        ..FIELD_LIMITS
    };
    let solved = saturate_with_limits(&g, limits)?;
    assert_eq!(distinct_slots(&solved.types), (2 * own_slots, 1));
    let shared = solved.types[mon.0].inheritance_key().expect("shared mon shape");
    for node in std::iter::once(mon).chain(calls.iter().map(|call| call.0)) {
        let ty = &solved.types[node.0];
        assert_eq!(ty.inheritance_key(), Some(shared));
        assert!(ty.fields().eq(expected.iter().map(|(f, t)| (*f, t))), "{node:?}");
        for (i, (field, targets)) in expected.iter().enumerate() {
            let origin = origin(i);
            for &target in targets {
                assert!(ty.field_origins(**field, target).is_some_and(|w| w.iter().eq([&origin])),
                    "{node:?}, {field:?}, {target:?}");
            }
        }
    }
    for (_, formal, targets) in calls {
        let ty = &solved.types[formal.0];
        assert_eq!(ty.inheritance_key(), None);
        let actual = ty.fields().map(|(&f, t)| (f, t.len(), t.first().copied()));
        let expected = labels.into_iter().zip(targets).map(|(f, t)| (f, 1, Some(t)));
        assert!(actual.eq(expected), "{formal:?}");
        for (i, (&field, target)) in labels.iter().zip(targets).enumerate() {
            assert_eq!(field_origins(ty, field, target), Some(vec![origin(i)]));
        }
    }
    // An eager shape is over this strict limit by 35 whole copies, but genuinely
    // storing one slot too many must still fail with the shape-budget diagnostic.
    let too_small = FieldLimits {
        shape_slots: limits.shape_slots - 1,
        ..limits
    };
    match saturate_with_limits(&g, too_small) {
        Err(error) => assert!(
            error.to_string().contains("field sketch materialization exceeds analysis shape budget"),
            "{error}"
        ),
        Ok(_) => panic!("expected a shape-budget error at {} slots", too_small.shape_slots),
    }
    Ok(())
}
