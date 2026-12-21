//! Correspondence between site indices in independent IR bodies.
use std::collections::BTreeMap;

use ir_core::{ast::{BlockId, Edge, Function, Inst, Term}, provenance::{Provenance, Site}};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteStatus {
    Preserved(Site),
    Rewritten(Site),
    Folded,
    Elided,
}

impl SiteStatus {
    pub fn retained(to: Site, unchanged: bool) -> Self {
        if unchanged { Self::Preserved(to) } else { Self::Rewritten(to) }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SiteMap(BTreeMap<Site, SiteStatus>);

impl SiteMap {
    pub fn identity(function: &Function) -> Self {
        Self(sites(function).map(|site| (site, SiteStatus::Preserved(site))).collect())
    }

    pub(super) fn elided(function: &Function) -> Self {
        Self(sites(function).map(|site| (site, SiteStatus::Elided)).collect())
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

/// One admitted function with the observation contract and site namespace
/// that travel through a transformation together.
#[derive(Debug)]
pub struct VerifiedBody {
    verified: ir_core::verified::OwnedVerifiedFunction,
    provenance: Provenance,
    observation: crate::ObservationContract,
}

impl VerifiedBody {
    pub fn new(function: Function, provenance: Provenance, observation: &crate::ObservationContract) -> Result<Self, String> {
        let verified = ir_core::verified::OwnedVerifiedFunction::bind(function, observation.layout().cloned())
            .map_err(|e| e.to_string())?;
        for site in provenance.keys().copied().chain(provenance.records().map(|(site, ..)| site)) {
            let valid = match site {
                Site::Inst(block, i) => verified.function().blocks.get(block.0 as usize).is_some_and(|b| i < b.insts.len()),
                Site::Term(block) => (block.0 as usize) < verified.block_count(),
            };
            if !valid { return Err(format!("source site {site:?} is out of bounds")); }
        }
        Ok(Self { verified, provenance, observation: observation.clone() })
    }

    pub fn canonical(function: Function, provenance: Provenance) -> Result<Self, String> {
        Self::new(function, provenance, &crate::CANONICAL)
    }
    pub fn verified(&self) -> &ir_core::verified::OwnedVerifiedFunction { &self.verified }
    pub fn function(&self) -> &Function { self.verified.function() }
    pub fn provenance(&self) -> &Provenance { &self.provenance }
    pub fn observation(&self) -> &crate::ObservationContract { &self.observation }
    pub fn into_verified(self) -> (ir_core::verified::OwnedVerifiedFunction, Provenance, crate::ObservationContract) {
        (self.verified, self.provenance, self.observation)
    }
    pub fn into_parts(self) -> (Function, Provenance) { (self.verified.into_function(), self.provenance) }
}

#[derive(Debug)]
pub struct TransformedBody {
    pub body: VerifiedBody,
    pub sites: SiteMap,
}

impl TransformedBody {
    /// Track effects by their original position, pure definitions by surviving
    /// result IDs, and terminators by block origin. A removed definition with
    /// a substituted use was folded; a removed site with no witness was elided.
    pub fn simplify(subject: &VerifiedBody) -> Result<Self, String> {
        let input = subject.function();
        let source = subject.provenance();
        if subject.observation().commits() == ir_core::observation::CommitPoint::Instruction {
            return Ok(Self { body: VerifiedBody::new(input.clone(), source.clone(), subject.observation())?, sites: SiteMap::identity(input) });
        }
        Ok(crate::readonly::transform_borrowed(subject, false, |_, _| Ok(()), None)?.transformed)
    }
}

pub(super) fn same_terminator(old: &Term, new: &Term, new_to_old: &[BlockId]) -> bool {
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

pub(super) fn instruction(function: &Function, site: Site) -> &Inst {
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
    fn cleanup_preserves_surviving_pure_sites_without_byte_witnesses() -> Result<(), String> {
        let input = ir_core::text::parse("fn @keep(%x:bv32) -> bv32 {
            entry: %dead:bv32 = sub %x, 2:bv32
            %live:bv32 = add %x, 1:bv32
            ret %live }")?;
        let product = crate::cleanup_with_sources(VerifiedBody::canonical(input, Provenance::new())?)?.transformed;
        let inst = |i| Site::Inst(BlockId(0), i);
        let term = Site::Term(BlockId(0));
        assert_eq!(product.sites.get(inst(0)), Some(Elided));
        assert_eq!(product.sites.get(inst(1)), Some(Preserved(inst(0))));
        assert_eq!(product.sites.get(term), Some(Preserved(term)));
        let empty = ir_core::text::parse("fn @empty() -> () { entry: ret }")?;
        let result = crate::canonicalize(VerifiedBody::canonical(empty, Provenance::new())?, &crate::ReadOnlyImage::new(&[])?)?;
        assert_eq!(result.transformed.sites.get(term), Some(Preserved(term)));
        Ok(())
    }

    #[test]
    fn substituted_cse_result_is_folded() -> Result<(), String> {
        let input = ir_core::text::parse("fn @f(%x:bv8) -> (bv8) {
            entry: %a:bv8 = add %x, 1:bv8
            %b:bv8 = add %x, 1:bv8
            ret %b }")?;
        let transformed = TransformedBody::simplify(&VerifiedBody::canonical(input.clone(), Provenance::new())?)?;
        let a = Site::Inst(BlockId(0), 0);
        let b = Site::Inst(BlockId(0), 1);
        assert_eq!(transformed.sites.get(a), Some(Preserved(a)));
        assert_eq!(transformed.sites.get(b), Some(Folded));
        assert_eq!(transformed.body.function().blocks[0].term,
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
        let transformed = TransformedBody::simplify(&VerifiedBody::canonical(input.clone(), Provenance::new())?)?;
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
        let transformed = TransformedBody::simplify(&VerifiedBody::canonical(input.clone(), Provenance::new())?)?;
        assert_eq!(input.blocks[0].term, transformed.body.function().blocks[0].term);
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
        let transformed = TransformedBody::simplify(&VerifiedBody::canonical(input.clone(), Provenance::new())?)?;
        let output = transformed.body.function();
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
        let source: Provenance = [(event, [SourceInst {
            address: Address { context: ir_core::ast::ContextId(0), pc: 0x20 }, bytes: Box::default(),
        }].into())].into();
        let transformed = TransformedBody::simplify(&VerifiedBody::canonical(input.clone(), source.clone())?)?;
        let map = SiteMap::identity(&input).compose(&transformed.sites);
        assert_eq!(map.get(Site::Inst(b0, 0)), Some(Elided));
        assert_eq!(map.get(Site::Inst(b0, 1)), Some(Folded));
        assert_eq!(map.get(Site::Inst(b0, 2)), Some(Rewritten(Site::Inst(b0, 0))));
        assert_eq!(map.get(event), Some(Preserved(moved)));
        assert_eq!(map.get(Site::Term(b1)), Some(Preserved(Site::Term(b0))));
        assert_eq!(transformed.body.provenance()[&moved], source[&event]);
        let mut next = SiteMap::identity(transformed.body.function());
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
