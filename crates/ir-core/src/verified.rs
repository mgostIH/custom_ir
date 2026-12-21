//! Verified SSA metadata tied to the function that proved it.
use std::collections::{BTreeMap, BinaryHeap, HashMap};
use std::fmt;
use std::ops::Range;

use crate::ast::{BlockId, Function, Operand, RegId, ValueId, Width};
use crate::observation::ReplayLayout;
use crate::verify::{Cfg, bound_facts};

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct VerifyError(String);

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for VerifyError {}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum DefSite {
    FunctionParam,
    BlockParam(BlockId),
    InstResult { block: BlockId, inst: usize },
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct ValueDef {
    pub width: Width,
    pub site: DefSite,
}

#[derive(Debug)]
pub(crate) struct VerifiedFacts {
    block_count: usize,
    cfg: Cfg,
    dominance: std::sync::Arc<[Range<usize>]>,
    dominance_work: usize,
    dom_depth: Vec<usize>,
    defs: HashMap<ValueId, ValueDef>,
    reg_widths: BTreeMap<RegId, Width>,
    binding_count: usize,
}

impl VerifiedFacts {
    pub(crate) fn new(
        cfg: Cfg,
        dominance: Vec<Range<usize>>,
        dominance_work: usize,
        dom_depth: Vec<usize>,
        defs: HashMap<ValueId, ValueDef>,
        reg_widths: BTreeMap<RegId, Width>,
    ) -> Self {
        Self {
            block_count: dominance.len(),
            cfg,
            dominance: dominance.into(),
            dominance_work,
            dom_depth,
            binding_count: defs.len(),
            defs,
            reg_widths,
        }
    }

    fn block_live_ins(&self, function: &Function, block: BlockId) -> Option<Vec<ValueId>> {
        let index = block.0 as usize;
        let entry_preorder = self.dominance.get(index)?.start;
        let no_kill = self.dom_depth[index] + 1;
        let kill_rank: Vec<_> = self
            .dominance
            .iter()
            .zip(&self.dom_depth)
            .map(|(interval, &depth)| {
                if interval.start != entry_preorder && interval.contains(&entry_preorder) {
                    depth + 1
                } else {
                    no_kill
                }
            })
            .collect();

        let mut best = vec![0; self.block_count];
        best[index] = no_kill;
        let mut pending = BinaryHeap::from([(no_kill, block)]);
        let mut live = Vec::new();
        while let Some((score, at)) = pending.pop() {
            let index = at.0 as usize;
            if score != best[index] {
                continue;
            }

            // For a use of a strict-dominator definition, a path through any
            // ancestor of the definition must then cross the definition itself.
            // Thus its entry value survives iff some path's bottleneck exceeds
            // its rank. Non-dominating and local definitions cannot pass this test.
            let mut read = |operand: &Operand| {
                let Operand::Value(id) = *operand else { return };
                let def_rank = match self.defs[&id].site {
                    DefSite::FunctionParam => 0,
                    DefSite::BlockParam(block) | DefSite::InstResult { block, .. } => {
                        kill_rank[block.0 as usize]
                    }
                };
                if def_rank < score {
                    live.push(id);
                }
            };
            let body = &function.blocks[index];
            for operand in body.insts.iter().flat_map(|inst| &inst.args) {
                read(operand);
            }
            body.term.visit_operands(read);

            for edge in body.term.edges() {
                let next = edge.block.0 as usize;
                let candidate = score.min(kill_rank[next]);
                if candidate > best[next] {
                    best[next] = candidate;
                    pending.push((candidate, edge.block));
                }
            }
        }
        live.sort_unstable();
        live.dedup();
        Some(live)
    }
}

// Both ownership forms expose the same facts without a second reference wrapper.
macro_rules! fact_accessors {
    () => {
        pub fn block_count(&self) -> usize {
            self.facts.block_count
        }

        pub fn cfg(&self) -> VerifiedCfg<'_> {
            VerifiedCfg { facts: &self.facts }
        }

        pub fn reverse_postorder(&self) -> &[BlockId] {
            &self.facts.cfg.reverse_postorder
        }

        /// The incoming edges' source blocks, in block ID order. Includes parallel edges.
        pub fn predecessors(&self, block: BlockId) -> Option<impl Iterator<Item = BlockId> + '_> {
            ((block.0 as usize) < self.block_count()).then(|| self.facts.cfg.predecessors(block))
        }

        /// Whether `dominator` is on every path from entry to `block`, including itself.
        pub fn dominates(&self, dominator: BlockId, block: BlockId) -> bool {
            let intervals = &self.facts.dominance;
            intervals
                .get(dominator.0 as usize)
                .zip(intervals.get(block.0 as usize))
                .is_some_and(|(dom, at)| dom.contains(&at.start))
        }

        pub fn value_def(&self, id: ValueId) -> Option<ValueDef> {
            self.facts.defs.get(&id).copied()
        }

        pub fn value_width(&self, id: ValueId) -> Option<Width> {
            self.value_def(id).map(|def| def.width)
        }

        pub fn reg_width(&self, reg: RegId) -> Option<Width> {
            self.facts.reg_widths.get(&reg).copied()
        }

        pub fn binding_count(&self) -> usize {
            self.facts.binding_count
        }

        /// Compute the SSA values needed at block entry, excluding its own parameters.
        /// Values are returned in increasing ID order.
        pub fn block_live_ins(&self, block: BlockId) -> Option<Vec<ValueId>> {
            self.facts.block_live_ins(self.function(), block)
        }
    };
}

/// Structural facts borrowed from either ownership form. Sharing the intervals
/// lets a completed data-flow result outlive the verifier without another DFS.
#[derive(Clone, Copy)]
pub struct VerifiedCfg<'a> { pub(crate) facts: &'a VerifiedFacts }

impl<'a> VerifiedCfg<'a> {
    pub fn reverse_postorder(self) -> &'a [BlockId] { &self.facts.cfg.reverse_postorder }
    pub fn dominance(self) -> &'a std::sync::Arc<[Range<usize>]> { &self.facts.dominance }
    pub fn dominance_work(self) -> usize { self.facts.dominance_work }
    pub fn has_single_predecessor(self, block: BlockId) -> bool {
        (block.0 as usize) < self.facts.cfg.reverse_postorder.len()
            && self.facts.cfg.predecessors(block).take(2).count() == 1
    }
}

/// A borrowed function that passed the verifier, together with its verified facts.
#[derive(Debug)]
pub struct VerifiedFunction<'f> {
    function: &'f Function,
    layout: Option<&'f ReplayLayout>,
    facts: VerifiedFacts,
}

impl<'f> VerifiedFunction<'f> {
    pub fn verify(function: &'f Function) -> Result<Self, VerifyError> {
        Self::bind(function, None)
    }

    pub fn bind(function: &'f Function, layout: Option<&'f ReplayLayout>) -> Result<Self, VerifyError> {
        let facts = bound_facts(function, layout).map_err(VerifyError)?;
        Ok(Self { function, layout, facts })
    }

    pub fn layout(&self) -> Option<&'f ReplayLayout> { self.layout }

    pub fn function(&self) -> &'f Function {
        self.function
    }

    fact_accessors!();
}

/// An owned function that passed the verifier, together with its verified facts.
#[derive(Debug)]
pub struct OwnedVerifiedFunction {
    function: std::sync::Arc<Function>,
    layout: Option<ReplayLayout>,
    facts: VerifiedFacts,
}

impl OwnedVerifiedFunction {
    pub fn verify(function: Function) -> Result<Self, VerifyError> {
        Self::bind(function, None)
    }

    pub fn bind(function: Function, layout: Option<ReplayLayout>) -> Result<Self, VerifyError> {
        let facts = bound_facts(&function, layout.as_ref()).map_err(VerifyError)?;
        Ok(Self { function: std::sync::Arc::new(function), layout, facts })
    }

    pub fn shared_function(&self) -> std::sync::Arc<Function> { self.function.clone() }

    pub fn layout(&self) -> Option<&ReplayLayout> { self.layout.as_ref() }

    pub fn function(&self) -> &Function {
        &self.function
    }

    pub fn into_function(self) -> Function {
        std::sync::Arc::unwrap_or_clone(self.function)
    }

    fact_accessors!();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{text::parse, verify};

    #[test]
    fn owned_and_borrowed_replay_bindings_agree() -> Result<(), Box<dyn std::error::Error>> {
        let function = parse("fn @replay() -> () { entry: ret }")?;
        let layout = ReplayLayout::new([], [crate::ast::Width::B32])?;
        let borrowed = VerifiedFunction::bind(&function, Some(&layout))?;
        let owned = OwnedVerifiedFunction::bind(function.clone(), Some(layout.clone()))?;
        assert_eq!(owned.layout(), borrowed.layout());
        assert_eq!(owned.function(), borrowed.function());
        Ok(())
    }

    #[test]
    fn facts_cover_loops_diamonds_and_call_continuations() -> Result<(), Box<dyn std::error::Error>> {
        let function = parse(
            "fn @facts(%90: bv1, %80: bv32, %70: bv32, %60: bv64, %50: bv32, %40: bv32,
                       %30: bv64, %20: bv32, %15: bv32, %12: bv32, %14: bv32) -> bv32 {
                bb0:
                    %6: bv32 = read_reg[7, bv32]
                    %1: bv32 = const 5
                    jump bb1(0:bv32)
                bb1(%2: bv32):
                    %10: bv32 = add %2, 1:bv32
                    br_if %90, bb2(%50), bb3(%40)
                bb2(%3: bv32):
                    %4: bv32 = add %1, %80
                    %5: bv32 = add %10, %4
                    %7: bv32 = add %5, %3
                    jump bb1(%7)
                bb3(%8: bv32):
                    jump bb4(%20)
                bb4(%9: bv32):
                    call %70, %60, bb5(%15)
                bb5(%11: bv32):
                    br_if %90, bb6, bb7
                bb6:
                    jump bb8(%11)
                bb7:
                    jump bb8(%12)
                bb8(%13: bv32):
                    br_if %90, bb9, bb10
                bb9:
                    indirect_jump %40, %30
                bb10:
                    br_if %90, bb11, bb12
                bb11:
                    ret %14
                bb12:
                    trap_exit[unimplemented]
            }",
        )?;
        let verified = VerifiedFunction::verify(&function)?;
        let owned = OwnedVerifiedFunction::verify(function.clone())?;
        assert_eq!(verified.function(), &function);
        assert_eq!(owned.function(), &function);
        assert_eq!(verified.block_count(), 13);
        assert_eq!(verified.binding_count(), 23);
        assert_eq!(
            verified.reverse_postorder(),
            [0, 1, 3, 4, 5, 7, 6, 8, 10, 12, 11, 9, 2].map(BlockId)
        );
        for (block, expected) in [(0, &[][..]), (1, &[0, 2][..]), (5, &[4][..]), (8, &[6, 7][..])] {
            assert_eq!(
                verified.predecessors(BlockId(block)).expect("block exists").collect::<Vec<_>>(),
                expected.iter().copied().map(BlockId).collect::<Vec<_>>()
            );
        }
        assert!(verified.dominates(BlockId(1), BlockId(1)));
        assert!(verified.dominates(BlockId(1), BlockId(2)));
        assert!(verified.dominates(BlockId(5), BlockId(8)));
        assert!(!verified.dominates(BlockId(2), BlockId(1)));
        assert!(!verified.dominates(BlockId(6), BlockId(8)));
        for (id, width, site) in [
            (90, Width::B1, DefSite::FunctionParam),
            (2, Width::B32, DefSite::BlockParam(BlockId(1))),
            (1, Width::B32, DefSite::InstResult { block: BlockId(0), inst: 1 }),
        ] {
            assert_eq!(verified.value_def(ValueId(id)), Some(ValueDef { width, site }));
            assert_eq!(verified.value_width(ValueId(id)), Some(width));
        }
        assert_eq!(verified.value_def(ValueId(99)), None);
        assert_eq!(verified.value_width(ValueId(99)), None);
        assert_eq!(verified.reg_width(RegId(7)), Some(Width::B32));
        assert_eq!(verified.reg_width(RegId(8)), None);

        let live: &[&[u32]] = &[
            &[12, 14, 15, 20, 30, 40, 50, 60, 70, 80, 90],
            &[1, 12, 14, 15, 20, 30, 40, 50, 60, 70, 80, 90],
            &[1, 10, 12, 14, 15, 20, 30, 40, 50, 60, 70, 80, 90],
            &[12, 14, 15, 20, 30, 40, 60, 70, 90],
            &[12, 14, 15, 30, 40, 60, 70, 90],
            &[12, 14, 30, 40, 90],
            &[11, 14, 30, 40, 90],
            &[12, 14, 30, 40, 90],
            &[14, 30, 40, 90],
            &[30, 40],
            &[14, 90],
            &[14],
            &[],
        ];
        for (block, expected) in live.iter().enumerate() {
            let block = BlockId(block as u32);
            let expected: Vec<_> = expected.iter().copied().map(ValueId).collect();
            assert_eq!(verified.block_live_ins(block).as_deref(), Some(expected.as_slice()), "{block:?}");
            assert_eq!(owned.block_live_ins(block).as_deref(), Some(expected.as_slice()), "{block:?}");
        }
        let absent = BlockId(u32::MAX);
        assert!(!verified.dominates(absent, BlockId(0)));
        assert!(!verified.dominates(BlockId(0), absent));
        assert!(verified.predecessors(absent).is_none());
        assert_eq!(verified.block_live_ins(absent), None);
        assert_eq!(owned.into_function(), function);
        Ok(())
    }

    #[test]
    fn loop_backedge_kills_only_the_definitions_it_reexecutes() -> Result<(), Box<dyn std::error::Error>> {
        let function = parse(
            "fn @backedge(%1: bv1) -> bv32 {
                bb0:
                    %10: bv32 = const 7
                    jump bb1
                bb1:
                    %11: bv32 = const 8
                    %12: bv32 = const 9
                    %13: bv32 = add %10, %12
                    jump bb2
                bb2:
                    br_if %1, bb1, bb3
                bb3:
                    ret %11
            }",
        )?;
        let verified = VerifiedFunction::verify(&function)?;
        // %10 survives the backedge, %12 is redefined on that path, and %11
        // reaches its use without taking the backedge.
        assert_eq!(verified.block_live_ins(BlockId(2)), Some(vec![ValueId(1), ValueId(10), ValueId(11)]));
        Ok(())
    }

    #[test]
    fn typed_error_keeps_verifier_diagnostic() -> Result<(), String> {
        let function = parse("fn @invalid() -> bv32 { entry: ret %99 }")?;
        let legacy = verify::verify(&function).expect_err("undefined value");
        let borrowed: VerifyError = VerifiedFunction::verify(&function).expect_err("undefined value");
        let owned = OwnedVerifiedFunction::verify(function).expect_err("undefined value");
        assert_eq!(borrowed, owned);
        assert_eq!(borrowed.to_string(), legacy);
        assert_eq!(legacy, "bb0 terminator: undefined value %99");
        Ok(())
    }
}
