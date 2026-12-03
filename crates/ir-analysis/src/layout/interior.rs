use super::{Label, Scalar, ScalarKind};
use crate::{
    Analysis,
    model::{Affine, AffineKind, Field, Node},
    module::components::callee_first,
};
use ir_core::ast::Width;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) struct Projection {
    pub root: Node,
    pub offset: i64,
    width: Width,
}

impl Projection {
    pub fn translate(self, field: Field) -> Option<Field> {
        Some(Field {
            offset: add_offset(self.width, field.offset, self.offset)?,
            ..field
        })
    }
}

fn add_offset(width: Width, offset: i64, delta: i64) -> Option<i64> {
    let extension = 64 - width.bits();
    let fits = |n: i64| (n << extension) >> extension == n;
    let sum = offset.checked_add(delta)?;
    // The affine is modular; a layout shows signed byte offsets, not a wrapped
    // interval. Keep the separate shape if its coordinates would wrap.
    (fits(offset) && fits(sum)).then_some(sum)
}

#[derive(Clone, Copy)]
enum Position {
    Pending,
    Root,
    At(Projection),
    Ambiguous,
}

#[derive(Default)]
struct Sources<'a> {
    affine: Vec<&'a Affine>,
    other: bool,
}

impl Sources<'_> {
    fn position(&self, positions: &[Position], scalars: &[Scalar<'_>]) -> Position {
        if self.affine.is_empty() {
            // A value with no affine definition is its own anchor, even if it
            // is a phi. We never look through it to choose one of its inputs.
            return Position::Root;
        }
        if self.other {
            return Position::Ambiguous;
        }
        let mut common = None;
        for &a in &self.affine {
            if a.kind != AffineKind::Exact
                || a.width.bits() > 64
                || [a.base, a.result]
                    .into_iter()
                    .any(|n| scalars[n.0].width.is_some_and(|width| width != a.width))
            {
                return Position::Ambiguous;
            }
            let (root, offset) = match positions[a.base.0] {
                Position::Root => (a.base, 0),
                Position::At(p) if p.width == a.width => (p.root, p.offset),
                Position::At(_) | Position::Pending | Position::Ambiguous => {
                    return Position::Ambiguous;
                }
            };
            let Some(offset) = add_offset(a.width, offset, a.shift(0)) else {
                return Position::Ambiguous;
            };
            let next = Projection {
                root,
                offset,
                width: a.width,
            };
            if common.replace(next).is_some_and(|previous| previous != next) {
                return Position::Ambiguous;
            }
        }
        Position::At(common.expect("nonempty affine definitions"))
    }
}

pub(super) fn candidates(
    analysis: &Analysis,
    scalars: &[Scalar<'_>],
    check: impl Fn(Node) -> Result<(), String>,
) -> Result<Vec<Option<Projection>>, String> {
    let graph = &analysis.constraints;
    let count = scalars.len();
    let mut candidates = vec![None; count];
    if !graph
        .affines
        .iter()
        .any(|a| a.kind == AffineKind::Exact && a.width.bits() <= 64 && !a.identity())
    {
        return Ok(candidates);
    }

    let mut sources: Vec<_> = (0..count).map(|_| Sources::default()).collect();
    let mut forward = vec![Vec::new(); count];
    for (from, to) in graph
        .subtypes
        .iter()
        .copied()
        .chain(graph.extensions.iter().map(|&(from, to, _)| (from, to)))
    {
        check(from)?;
        check(to)?;
        forward[from.0].push(to.0);
        // A subtype edge conveys capabilities, not necessarily address equality.
        sources[to.0].other = true;
    }
    for a in &graph.affines {
        check(a.base)?;
        check(a.result)?;
        forward[a.base.0].push(a.result.0);
        sources[a.result.0].affine.push(a);
    }

    let mut positions = vec![Position::Pending; count];
    // Work in source-first order. An affine dependency still pending within
    // this component is cyclic, even if its return path uses subtype edges.
    for members in callee_first(&forward).into_iter().rev() {
        let recurrent = members.iter().any(|&node| {
            sources[node]
                .affine
                .iter()
                .any(|a| matches!(positions[a.base.0], Position::Pending))
        });
        for node in members {
            let position = if recurrent {
                Position::Ambiguous
            } else {
                sources[node].position(&positions, scalars)
            };
            positions[node] = position;
            if let Position::At(view) = position
                && view.offset != 0
                && scalars[node].kind == ScalarKind::Pointer
                && scalars[view.root.0].kind == ScalarKind::Pointer
            {
                candidates[node] = Some(view);
            }
        }
    }
    Ok(candidates)
}

pub(super) fn accounted_for(
    view: Projection,
    node: usize,
    analysis: &Analysis,
    edges: &[Vec<(Label, Node)>],
    colors: &[usize],
) -> bool {
    let fields = &analysis.types[node].fields;
    // Indexed regions have their own base and observations (including bounds).
    // They are not represented by the root's fixed byte offsets.
    if edges[node].is_empty()
        || edges[node]
            .iter()
            .any(|(label, _)| matches!(label, Label::Indexed(..)))
        || edges[view.root.0].is_empty()
    {
        return false;
    }
    let root = &analysis.types[view.root.0];
    fields.iter().all(|(&field, payloads)| {
        view.translate(field)
            .and_then(|field| root.fields.get(&field))
            .is_some_and(|targets| {
                payloads.iter().all(|payload| {
                    targets.contains(payload)
                        || targets.iter().any(|target| colors[target.0] == colors[payload.0])
                })
            })
    })
}
