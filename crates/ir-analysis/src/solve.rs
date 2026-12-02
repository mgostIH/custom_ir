//! Finite Retypd-style closure over the observed nodes and field labels.
use egglog::{Core, EGraph, Error, FullState, Read, Value, Write};
use ir_core::ast::Width;

use crate::model::{AccessKind, Field, Graph, Inferred, Node, Tag};

// A projection is keyed by (base, access, offset, width), with access 0 = load, 1 = store.
// Sub holds generating edges, not all reachable pairs. Carry observed projections through
// those edges so that only paths relevant to variance are explored.
const RULES: &str = r#"
(relation Sub (i64 i64))
(relation FieldEdge (i64 i64 i64 i64 i64))
(relation SuperField (i64 i64 i64 i64 i64))
(relation Requires (i64 i64))
(relation Produces (i64 i64))
(relation Evidence (i64 i64))
(relation SketchEdge (i64 i64 i64 i64 i64))

(rule ((FieldEdge a k o w x)) ((SuperField a k o w x)))
(rule ((Sub a b) (SuperField b k o w x)) ((SuperField a k o w x)))

; Meet inherited supertype witnesses only at an observed projection of the same access.
; Two inherited loads (or two inherited stores) have no variance relation to each other.
(rule ((FieldEdge a 0 o w x) (SuperField a 0 o w y) (!= x y)) ((Sub x y)))
(rule ((FieldEdge a 1 o w x) (SuperField a 1 o w y) (!= x y)) ((Sub y x)))

; A common subtype p can accept a store through a and supply a load through b:
; a.store <: p.store <: p.load <: b.load. Neither missing projection needs a fresh node.
(rule ((SuperField p 1 o w x) (SuperField p 0 o w y) (!= x y)) ((Sub x y)))

(rule ((Sub a b) (Requires b t)) ((Requires a t)))
(rule ((Sub a b) (Produces a t)) ((Produces b t)))
(rule ((Requires a t)) ((Evidence a t)))
(rule ((Produces a t)) ((Evidence a t)))

; Retypd's shape inheritance runs in both directions. Keep this independent of Sub.
(rule ((FieldEdge a k o w x)) ((SketchEdge a k o w x)))
(rule ((Sub a b) (SketchEdge a k o w x)) ((SketchEdge b k o w x)))
(rule ((Sub a b) (SketchEdge b k o w x)) ((SketchEdge a k o w x)))
"#;

const TAGS: [Tag; 7] = [
    Tag::Integer,
    Tag::Signed,
    Tag::Unsigned,
    Tag::Pointer,
    Tag::Float32,
    Tag::Float64,
    Tag::Boolean,
];

const fn tag_code(tag: Tag) -> i64 {
    match tag {
        Tag::Integer => 0,
        Tag::Signed => 1,
        Tag::Unsigned => 2,
        Tag::Pointer => 3,
        Tag::Float32 => 4,
        Tag::Float64 => 5,
        Tag::Boolean => 6,
    }
}

/// Saturate the graph, returning one sketch per input node. Edges refer to those same
/// nodes, so recursive shapes remain finite. Scalar evidence is not checked for consistency.
pub fn solve(g: &Graph) -> Result<Vec<Inferred>, String> {
    let count = validate(g)?;
    let mut types = Vec::new();
    types
        .try_reserve_exact(g.count)
        .map_err(|error| format!("allocating sketches for {} nodes: {error}", g.count))?;
    types.resize_with(g.count, Inferred::default);
    if count == 0 {
        return Ok(types);
    }

    let mut db = EGraph::default().with_num_threads(1);
    db.parse_and_run_program(Some("subtyping.egg".into()), RULES)
        .map_err(egg_error)?;
    db.update(|mut state| {
        for &(sub, sup) in &g.subtypes {
            state.add("Sub", (sub.0 as i64, sup.0 as i64))?;
        }
        if !g.fields.is_empty() || !g.requires.is_empty() || !g.produces.is_empty() {
            add_chain_shortcuts(&mut state, g)?;
        }
        for &(base, field, target) in &g.fields {
            state.add(
                "FieldEdge",
                (
                    base.0 as i64,
                    i64::from(field.access == AccessKind::Store),
                    field.offset,
                    i64::from(field.width.bits()),
                    target.0 as i64,
                ),
            )?;
        }
        for &(node, tag) in &g.requires {
            state.add("Requires", (node.0 as i64, tag_code(tag)))?;
        }
        for &(node, tag) in &g.produces {
            state.add("Produces", (node.0 as i64, tag_code(tag)))?;
        }
        Ok(())
    })
    .map_err(egg_error)?;
    db.parse_and_run_program(None, "(run-schedule (saturate (run)))")
        .map_err(egg_error)?;

    for &(base, field, target) in &g.fields {
        record_field(&mut types, base, field, target)?;
    }
    db.update(|state| {
        read_relation(&state, "Evidence", |[n, tag]| {
            let tag = usize::try_from(tag)
                .ok()
                .and_then(|i| TAGS.get(i))
                .ok_or_else(|| format!("invalid inferred tag {tag}"))?;
            sketch(&mut types, node_id(n)?)?.tags.insert(*tag);
            Ok(())
        })?;
        read_relation(
            &state,
            "SketchEdge",
            |[n, access, offset, width, target]| {
                let base = node_id(n)?;
                let target = node_id(target)?;
                let width = u16::try_from(width)
                    .ok()
                    .and_then(Width::new)
                    .ok_or_else(|| format!("invalid inferred width {width}"))?;
                let access = match access {
                    0 => AccessKind::Load,
                    1 => AccessKind::Store,
                    _ => return Err(format!("invalid inferred access kind {access}")),
                };
                let field = Field {
                    offset,
                    width,
                    access,
                };
                // Prefer a base's own projection when it was observed. For absent labels,
                // use the existing witness nodes instead of inventing or unifying projections.
                if g.fields
                    .range((base, field, Node(0))..=(base, field, Node(usize::MAX)))
                    .next()
                    .is_none()
                {
                    record_field(&mut types, base, field, target)?;
                }
                Ok(())
            },
        )
    })
    .map_err(egg_error)?;
    Ok(types)
}

// Egglog propagates witnesses one edge per round. Along an unbranched path, add a link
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

fn validate(g: &Graph) -> Result<i64, String> {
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
    for &(node, _) in g.requires.iter().chain(&g.produces) {
        check(node)?;
    }
    i64::try_from(g.count).map_err(|_| format!("too many graph nodes: {}", g.count))
}

fn egg_error(error: Error) -> String {
    format!("egglog subtyping: {error}")
}

fn node_id(id: i64) -> Result<Node, String> {
    usize::try_from(id)
        .map(Node)
        .map_err(|_| format!("invalid inferred node {id}"))
}

fn sketch(types: &mut [Inferred], node: Node) -> Result<&mut Inferred, String> {
    types
        .get_mut(node.0)
        .ok_or_else(|| format!("invalid inferred node {}", node.0))
}

fn record_field(
    types: &mut [Inferred],
    base: Node,
    field: Field,
    target: Node,
) -> Result<(), String> {
    let ty = sketch(types, base)?;
    ty.tags.insert(Tag::Pointer);
    ty.fields.entry(field).or_default().insert(target);
    Ok(())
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
