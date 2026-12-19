//! Correspondence between site indices in independent IR bodies.
use std::collections::{BTreeMap, HashMap, HashSet};

use ir_core::{ast::{BlockId, Edge, Function, Inst, Term}, provenance::{Provenance, Site}};

use crate::readonly::BlockOrigin;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteStatus {
    Preserved(Site),
    Rewritten(Site),
    Folded,
    Elided,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SiteMap(BTreeMap<Site, SiteStatus>);

impl SiteMap {
    pub fn identity(function: &Function) -> Self {
        Self(sites(function).map(|site| (site, SiteStatus::Preserved(site))).collect())
    }

    pub fn record(&mut self, origin: Site, status: SiteStatus) {
        self.0.insert(origin, status);
    }

    pub fn get(&self, origin: Site) -> Option<SiteStatus> {
        self.0.get(&origin).copied()
    }

    /// Join only known correspondences. Terminal statuses already need no downstream entry.
    pub fn compose(&self, next: &Self) -> Self {
        use SiteStatus::*;
        Self(self.0.iter().filter_map(|(&origin, &status)| {
            let status = match status {
                Preserved(at) => next.get(at)?,
                Rewritten(at) => match next.get(at)? {
                    Preserved(to) => Rewritten(to),
                    other @ (Rewritten(_) | Folded | Elided) => other,
                },
                terminal @ (Folded | Elided) => terminal,
            };
            Some((origin, status))
        }).collect())
    }

    /// Visit mapped entries in origin order, including folded and elided sites.
    /// Payloads stay in their original SSA namespace.
    pub fn remap<'a, T>(&self, entries: &'a BTreeMap<Site, T>) -> Vec<(Site, SiteStatus, &'a T)> {
        entries.iter().filter_map(|(&site, entry)| Some((site, self.get(site)?, entry))).collect()
    }
}

pub struct TransformedBody {
    pub function: Function,
    pub sites: SiteMap,
    pub provenance: Provenance,
}

impl TransformedBody {
    /// Track effects by their original position, pure definitions by surviving
    /// result IDs, and terminators by block origin. A removed definition with
    /// a substituted use was folded; a removed site with no witness was elided.
    pub fn simplify(input: &Function, source: &Provenance) -> Result<Self, String> {
        ir_core::verify::verify(input)?;
        let mut function = input.clone();
        let mut definitions = HashMap::new();
        let mut origins: Vec<_> = input.blocks.iter().enumerate().map(|(i, block)| {
            let term = BlockId(i as u32);
            let mut events = Vec::new();
            for (index, inst) in block.insts.iter().enumerate() {
                let site = Site::Inst(term, index);
                if inst.op.is_total_pure() {
                    definitions.extend(inst.results.iter().map(|r| (r.id, site)));
                } else {
                    events.push(site);
                }
            }
            BlockOrigin { entry: term, term, events, writes: Vec::new() }
        }).collect();
        let reserved = input.params.iter().chain(input.blocks.iter().flat_map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
        })).map(|r| r.id).collect();
        let mut folded = HashSet::new();
        crate::simplify::simplify_tracked(&mut function, |_, _| None, |id| {
            if let Some(&site) = definitions.get(&id) { folded.insert(site); }
        }, Some(&mut origins), Some(&reserved))?;
        ir_core::verify::verify(&function)?;

        let mut sites = SiteMap(sites(input).map(|site| {
            let status = if folded.contains(&site) { SiteStatus::Folded } else { SiteStatus::Elided };
            (site, status)
        }).collect());
        let mut provenance = Provenance::new();
        let mut record = |origin, to, unchanged| {
            sites.record(origin, if unchanged { SiteStatus::Preserved(to) } else { SiteStatus::Rewritten(to) });
            if let Some(bundle) = source.get(&origin) { provenance.insert(to, bundle.clone()); }
        };
        let new_to_old: Vec<_> = origins.iter().map(|origin| origin.entry).collect();
        for (i, (block, origin)) in function.blocks.iter().zip(origins).enumerate() {
            let at = BlockId(i as u32);
            let unchanged = same_terminator(&input.blocks[origin.term.0 as usize].term, &block.term, &new_to_old);
            record(Site::Term(origin.term), Site::Term(at), unchanged);
            let mut events = origin.events.into_iter();
            for (j, inst) in block.insts.iter().enumerate() {
                let before = if inst.op.is_total_pure() {
                    // A reduced multi-result operation can keep any one of its old IDs.
                    inst.results.iter().find_map(|r| definitions.get(&r.id).copied())
                } else {
                    Some(events.next().ok_or("simplification lost an effect origin")?)
                };
                if let Some(before) = before {
                    record(before, Site::Inst(at, j), instruction(input, before) == inst);
                }
            }
            if events.next().is_some() { return Err("simplification retained a stale effect origin".into()); }
        }
        Ok(Self { function, sites, provenance })
    }
}

fn same_terminator(old: &Term, new: &Term, new_to_old: &[BlockId]) -> bool {
    let edge = |old: &Edge, new: &Edge| old.block == new_to_old[new.block.0 as usize] && old.args == new.args;
    match (old, new) {
        (Term::Jump(a), Term::Jump(b)) => edge(a, b),
        (Term::BranchIf { cond: a, yes: ay, no: an }, Term::BranchIf { cond: b, yes: by, no: bn }) =>
            a == b && edge(ay, by) && edge(an, bn),
        (Term::Call { context: ac, target: at, continuation: ae }, Term::Call { context: bc, target: bt, continuation: be }) =>
            ac == bc && at == bt && edge(ae, be),
        (Term::IndirectJump { context: ac, target: at }, Term::IndirectJump { context: bc, target: bt }) =>
            ac == bc && at == bt,
        (Term::Return(a), Term::Return(b)) => a == b,
        (Term::TrapExit(a), Term::TrapExit(b)) => a == b,
        (_, _) => false,
    }
}

fn instruction(function: &Function, site: Site) -> &Inst {
    let Site::Inst(block, index) = site else { unreachable!("instruction origin") };
    &function.blocks[block.0 as usize].insts[index]
}

fn sites(function: &Function) -> impl Iterator<Item = Site> + '_ {
    function.blocks.iter().enumerate().flat_map(|(i, block)| {
        let at = BlockId(i as u32);
        (0..block.insts.len()).map(move |j| Site::Inst(at, j)).chain([Site::Term(at)])
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::provenance::{Address, SourceInst};
    use SiteStatus::*;

    #[test]
    fn substituted_cse_result_is_folded() -> Result<(), String> {
        let input = ir_core::text::parse("fn @f(%x:bv8) -> (bv8) {
            entry: %a:bv8 = add %x, 1:bv8
            %b:bv8 = add %x, 1:bv8
            ret %b }")?;
        let transformed = TransformedBody::simplify(&input, &Provenance::new())?;
        let a = Site::Inst(BlockId(0), 0);
        let b = Site::Inst(BlockId(0), 1);
        assert_eq!(transformed.sites.get(a), Some(Preserved(a)));
        assert_eq!(transformed.sites.get(b), Some(Folded));
        assert_eq!(transformed.function.blocks[0].term,
            Term::Return(vec![ir_core::ast::Operand::Value(input.blocks[0].insts[0].results[0].id)]));
        Ok(())
    }

    #[test]
    fn merging_head_and_tail_preserves_predecessor_branch_origin() -> Result<(), String> {
        let input = ir_core::text::parse("fn @f(%c:bv1) -> (bv8) {
            entry: br_if %c, head, other
            head: jump tail
            tail: ret 1:bv8
            other: ret 2:bv8 }")?;
        let transformed = TransformedBody::simplify(&input, &Provenance::new())?;
        assert_eq!(transformed.sites.get(Site::Term(BlockId(0))), Some(Preserved(Site::Term(BlockId(0)))));
        assert_eq!(transformed.sites.get(Site::Term(BlockId(1))), Some(Elided));
        assert_eq!(transformed.sites.get(Site::Term(BlockId(2))), Some(Preserved(Site::Term(BlockId(1)))));
        assert_eq!(transformed.sites.get(Site::Term(BlockId(3))), Some(Preserved(Site::Term(BlockId(2)))));
        Ok(())
    }

    #[test]
    fn forwarding_to_a_different_origin_rewrites_an_edge_with_the_same_index() -> Result<(), String> {
        let input = ir_core::text::parse("fn @f(%c:bv1, %d:bv1) -> (bv8) {
            entry: br_if %c, via, test
            test: br_if %d, join, other
            via: jump join
            join: ret 1:bv8
            other: ret 2:bv8 }")?;
        let transformed = TransformedBody::simplify(&input, &Provenance::new())?;
        assert_eq!(input.blocks[0].term, transformed.function.blocks[0].term);
        assert_eq!(transformed.sites.get(Site::Term(BlockId(0))), Some(Rewritten(Site::Term(BlockId(0)))));
        assert_eq!(transformed.sites.get(Site::Term(BlockId(1))), Some(Preserved(Site::Term(BlockId(1)))));
        assert_eq!(transformed.sites.get(Site::Term(BlockId(3))), Some(Preserved(Site::Term(BlockId(2)))));
        Ok(())
    }

    #[test]
    fn sparse_ssa_ids_leave_room_for_new_carry_operations() -> Result<(), String> {
        use ir_core::ast::{Bits, Op, Width};

        let input = ir_core::text::parse("fn @f(%4294967295:bv8, %c:bv1) -> (bv8) {
            entry: %r:bv8, %carry:bv1, %overflow:bv1 = adc %4294967295, 2:bv8, %c
            ret %r }")?;
        let transformed = TransformedBody::simplify(&input, &Provenance::new())?;
        let output = &transformed.function;
        let original = Site::Inst(BlockId(0), 0);
        let Some(Rewritten(Site::Inst(BlockId(0), replacement))) = transformed.sites.get(original)
            else { return Err("missing correspondence for lowered adc".into()); };
        assert_eq!(output.blocks[0].insts[replacement].results, input.blocks[0].insts[0].results[..1]);
        assert!(!output.blocks[0].insts.iter().any(|i| i.op == Op::Adc));
        let executable = ir_eval::Executable::new(output)?;
        for carry in [0, 1] {
            let args = [Bits::from_u64(Width::B8, 253), Bits::from_u64(Width::B1, carry)];
            let exit = executable.start(&args)?.run(&mut ir_eval::memory::Ram::default(), 16)?;
            assert_eq!(exit, ir_eval::Exit::Return(vec![Bits::from_u64(Width::B8, 255 + carry)]));
        }
        Ok(())
    }

    #[test]
    fn simplify_tracks_folds_elisions_and_moved_effects() -> Result<(), String> {
        let input = ir_core::text::parse("fn @f(%x:bv8) -> (bv8) {
            entry: %dead:bv8 = sub %x, 1:bv8
            %k:bv8 = add 2:bv8, 3:bv8
            %v:bv8 = add %x, %k
            jump next
            next: write_reg[1, bv8] %v
            ret %v }")?;
        let b0 = BlockId(0);
        let b1 = BlockId(1);
        let event = Site::Inst(b1, 0);
        let moved = Site::Inst(b0, 1);
        let source = [(event, [SourceInst {
            address: Address { context: ir_core::ast::ContextId(0), pc: 0x20 }, bytes: Box::default(),
        }].into())].into();
        let transformed = TransformedBody::simplify(&input, &source)?;
        let map = SiteMap::identity(&input).compose(&transformed.sites);
        assert_eq!(map.get(Site::Inst(b0, 0)), Some(Elided));
        assert_eq!(map.get(Site::Inst(b0, 1)), Some(Folded));
        assert_eq!(map.get(Site::Inst(b0, 2)), Some(Rewritten(Site::Inst(b0, 0))));
        assert_eq!(map.get(event), Some(Preserved(moved)));
        assert_eq!(map.get(Site::Term(b1)), Some(Preserved(Site::Term(b0))));
        assert_eq!(transformed.provenance[&moved], source[&event]);
        let mut next = SiteMap::identity(&transformed.function);
        next.record(moved, Elided);
        let twice = map.compose(&next);
        let entries = [(event, "write"), (Site::Inst(b0, 1), "constant"), (Site::Inst(b0, 2), "use")].into();
        assert_eq!(twice.remap(&entries), [
            (Site::Inst(b0, 1), Folded, &"constant"),
            (Site::Inst(b0, 2), Rewritten(Site::Inst(b0, 0)), &"use"),
            (event, Elided, &"write"),
        ]);
        Ok(())
    }
}
