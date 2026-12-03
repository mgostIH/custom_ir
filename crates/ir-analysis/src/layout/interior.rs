use super::{Label, Scalar, ScalarKind, structure::FixedRows};
use crate::{
    Analysis,
    model::{Affine, AffineKind, Field, Node},
    module::components::callee_first,
};
use ir_core::ast::Width;
use std::collections::{BTreeMap, BTreeSet};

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

pub(super) fn verify(
    candidates: &mut [Option<Projection>],
    fixed: &FixedRows<'_>,
    indexed: &[Vec<(Label, Node)>],
    colors: &[usize],
) {
    let mut matched = BTreeMap::new();
    let mut target_colors = BTreeMap::<_, BTreeSet<usize>>::new();
    for (node, candidate) in candidates.iter_mut().enumerate() {
        let Some(view) = *candidate else { continue };
        // Indexed regions have their own base and observations (including bounds).
        // They are not represented by the root's fixed byte offsets.
        if fixed.is_empty(node) || !indexed[node].is_empty() || fixed.is_empty(view.root.0) {
            *candidate = None;
            continue;
        }
        let source = fixed.row(node);
        let root = fixed.row(view.root.0);
        // Equal structural rows can share the check, not the raw root identity
        // or the actual observations translated into the displayed shape.
        let accounted_for = *matched
            .entry((source, root, view.offset, view.width))
            .or_insert_with(|| {
                fixed.fields(source).all(|(&field, payloads)| {
                    let Some(field) = view.translate(field) else {
                        return false;
                    };
                    let Some(targets) = fixed.field(root, &field) else {
                        return false;
                    };
                    payloads.is_subset(targets) || {
                        let alternatives = target_colors.entry((root, field)).or_insert_with(|| {
                            targets.iter().map(|target| colors[target.0]).collect()
                        });
                        payloads
                            .iter()
                            .all(|target| alternatives.contains(&colors[target.0]))
                    }
                })
            });
        if !accounted_for {
            *candidate = None;
        }
    }
}
