//! Control structure is independent of submitted summaries. Cutting all
//! incoming edges to cuts must leave a DAG, not merely break the first cycle
//! in each SCC. DFS is iterative so a long straight-line phase is safe.

use super::{Cut, Error, Progress};
use crate::frontier::rpo_ranks;
use ir_core::ast::Function;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Boundary {
    Flow,
    Cut,
    Exit,
}

/// A transfer in the actual composed CFG. Parallel arms retain distinct
/// ordinals, even when both successors are the same block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Edge<const N: usize> {
    pub target: usize,
    /// Number of machine advances per component. Zero denotes stutter.
    pub steps: [usize; N],
}

#[derive(Debug)]
pub struct Phase<const N: usize> {
    pub locations: [usize; N],
    pub boundary: Boundary,
    pub edges: Vec<Edge<N>>,
}

/// Phase zero is entry. Nodes are in deterministic obligation order; back
/// edges are allowed in either direction, including self-edges at cuts.
#[derive(Debug)]
pub struct PhaseGraph<const N: usize> {
    pub(super) phases: Vec<Phase<N>>,
    pub(super) progress: Progress,
}

impl<const N: usize> PhaseGraph<N> {
    pub fn new(phases: Vec<Phase<N>>, progress: Progress) -> Result<Self, Error> {
        if N == 0 || phases.is_empty() {
            return Err(Error::EmptyGraph);
        }
        for (phase, node) in phases.iter().enumerate() {
            if node.edges.is_empty() != (node.boundary == Boundary::Exit) {
                return Err(Error::InvalidBoundary(phase));
            }
            for edge in &node.edges {
                let target = edge.target;
                let next = phases
                    .get(target)
                    .ok_or(Error::InvalidTarget { phase, target })?;
                for (side, &steps) in edge.steps.iter().enumerate() {
                    if steps == 0 && node.locations[side] != next.locations[side] {
                        return Err(Error::MovingStutter { phase, side });
                    }
                }
            }
        }
        check_cycles(
            phases.len(),
            |i| phases[i].boundary == Boundary::Cut,
            |i, arm| phases[i].edges.get(arm).map(|e| e.target),
        )?;
        // A disconnected phase can be the only remaining sign that a
        // transition was omitted from the plan itself.
        let mut reached = vec![false; phases.len()];
        let mut pending = vec![0];
        while let Some(i) = pending.pop() {
            if !std::mem::replace(&mut reached[i], true) {
                pending.extend(phases[i].edges.iter().map(|edge| edge.target));
            }
        }
        if let Some(i) = reached.iter().position(|&seen| !seen) {
            return Err(Error::UnreachablePhase(i));
        }
        Ok(Self { phases, progress })
    }

    pub(super) fn point<S>(&self, phase: usize, live: S) -> Cut<S, N> {
        Cut {
            phase,
            locations: self.phases[phase].locations,
            live,
        }
    }
}

fn check_cycles(
    n: usize,
    is_cut: impl Fn(usize) -> bool,
    successor: impl Fn(usize, usize) -> Option<usize>,
) -> Result<(), Error> {
    let mut color = vec![0u8; n];
    let mut stack = Vec::new();
    for root in 0..n {
        // Only incoming edges are cut. A cut's own successors still need
        // bounds checks, even when every vertex is a cut.
        if color[root] != 0 {
            continue;
        }
        stack.push((root, 0));
        color[root] = 1;
        while let Some((phase, arm)) = stack.last_mut() {
            let Some(target) = successor(*phase, *arm) else {
                color[*phase] = 2;
                stack.pop();
                continue;
            };
            *arm += 1;
            if target >= n {
                return Err(Error::InvalidTarget {
                    phase: *phase,
                    target,
                });
            }
            if is_cut(target) || color[target] == 2 {
                continue;
            }
            if color[target] == 1 {
                let cycle = stack
                    .iter()
                    .map(|&(i, _)| i)
                    .skip_while(|&i| i != target)
                    .chain([target])
                    .collect();
                return Err(Error::UncutCycle(cycle));
            }
            color[target] = 1;
            stack.push((target, 0));
        }
    }
    Ok(())
}

/// A factored product for executors which merge paths per machine. Each
/// reachable component CFG is acyclic between header visits. A positive,
/// finite header quota on every side therefore cuts the composed run too:
/// no Cartesian CFG construction or per-path expansion is needed.
pub(crate) struct Product<const N: usize> {
    locations: [usize; N],
    strides: [usize; N],
}

impl<const N: usize> Product<N> {
    pub(crate) fn new(
        fs: [&Function; N],
        locations: [usize; N],
        strides: [usize; N],
    ) -> Result<Self, Error> {
        if N == 0 {
            return Err(Error::EmptyGraph);
        }
        for (side, f) in fs.iter().enumerate() {
            let header = locations[side];
            let n = f.blocks.len();
            let ranks = rpo_ranks(f);
            if header >= n || ranks[header] == n {
                return Err(Error::InvalidCut(header));
            }
            if strides[side] == 0 {
                return Err(Error::MissingRank {
                    from: header,
                    to: header,
                });
            }
            // Dead IR blocks do not belong to the executable product.
            check_cycles(
                n,
                |i| i == header,
                |i, arm| {
                    if ranks[i] == n {
                        return None;
                    }
                    f.blocks[i]
                        .term
                        .edges()
                        .nth(arm)
                        .map(|e| e.block.0 as usize)
                },
            )?;
        }
        Ok(Self { locations, strides })
    }

    pub(crate) fn entry(&self) -> [(usize, usize); N] {
        self.locations.map(|header| (header, 1))
    }

    pub(crate) fn cut<S>(&self, live: S) -> Cut<S, N> {
        Cut {
            phase: 0,
            locations: self.locations,
            live,
        }
    }

    pub(crate) fn resume<S>(&self, cut: &Cut<S, N>) -> [(usize, usize); N] {
        std::array::from_fn(|i| (cut.locations[i], self.strides[i]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn product_checks_outgoing_header_targets() -> Result<(), String> {
        let mut f =
            ir_core::text::parse("fn @loop() -> () { entry: jump head\n head: jump head }")?;
        let edge = f.blocks[1].term.edges_mut().next().expect("header jump");
        edge.block = ir_core::ast::BlockId(2);
        assert!(matches!(
            Product::new([&f], [1], [1]),
            Err(Error::InvalidTarget {
                phase: 1,
                target: 2
            })
        ));
        Ok(())
    }
}
