//! Transient evidence at the resolver/publication seam. None of these types
//! changes the persisted transfer records or their channel-specific proofs.
use super::{Address, IndirectRecord, Pc};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ResolverResult<T, R> {
    Resolved(T),
    Blocked(R),
    Inapplicable,
}

impl<T, R> ResolverResult<T, R> {
    pub(super) fn is_resolved(&self) -> bool {
        matches!(self, Self::Resolved(_))
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct TransferId(u32);

#[derive(Debug, Eq, PartialEq)]
pub(super) struct TransferSite {
    pub id: TransferId,
    pub owner: Address,
    pub block: u32,
    pub source: Pc,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum InventoryError {
    Duplicate { owner: Address, block: u32 },
    TooManySites,
}

#[derive(Debug)]
pub(super) struct TransferInventory(Vec<TransferSite>);

impl TransferInventory {
    fn new(mut sites: Vec<TransferSite>) -> Result<Self, InventoryError> {
        sites.sort_unstable_by_key(|s| (s.owner, s.block, s.source));
        let mut prior = None;
        for (i, site) in sites.iter_mut().enumerate() {
            if prior.replace((site.owner, site.block)) == Some((site.owner, site.block)) {
                return Err(InventoryError::Duplicate { owner: site.owner, block: site.block });
            }
            site.id = TransferId(u32::try_from(i).map_err(|_| InventoryError::TooManySites)?);
        }
        Ok(Self(sites))
    }

    pub(super) fn from_records(records: &BTreeMap<Address, Vec<IndirectRecord>>,
        needs_site: impl Fn(&IndirectRecord) -> bool,
    ) -> Result<Self, InventoryError> {
        // Publication orders rows by block. Validate all sourced projections
        // of each block, allocating an ID only where the consumer needs one.
        let mut sites = Vec::new();
        for (&owner, rows) in records {
            for group in rows.chunk_by(|a, b| a.block == b.block) {
                let Some(block) = group[0].block else { continue };
                let mut sourced = group.iter().filter_map(|row| Some((row, row.source?)));
                let Some((row, source)) = sourced.next() else { continue };
                let mut needed = needs_site(row);
                for (other, pc) in sourced {
                    if pc != source { return Err(InventoryError::Duplicate { owner, block }); }
                    needed = needed || needs_site(other);
                }
                if needed { sites.push(TransferSite { id: TransferId(0), owner, block, source }); }
            }
        }
        Self::new(sites)
    }

    pub(super) fn get(&self, id: TransferId) -> Option<&TransferSite> {
        self.0.get(id.0 as usize)
    }

    pub(super) fn lookup(&self, owner: Address, block: u32) -> Option<&TransferSite> {
        let sites = self.iter().as_slice();
        let i = sites.binary_search_by_key(&(owner, block), |site| (site.owner, site.block)).ok()?;
        self.get(sites[i].id)
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, TransferSite> {
        self.0.iter()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FlowPurpose {
    IndirectCall,
    IndirectJump,
    Callback,
    TableDispatch,
    InstalledReturn,
    FreshWriter,
}

pub(super) struct CandidateEvidence<T> {
    pub purpose: FlowPurpose,
    pub site: TransferId,
    pub target: T,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct CandidateMismatch;

pub(super) struct CandidateSet<T> {
    site: TransferId,
    purpose: FlowPurpose,
    targets: Vec<T>,
}

impl<T: Ord> CandidateSet<T> {
    pub(super) fn new(site: TransferId, purpose: FlowPurpose, capacity: usize) -> Self {
        Self { site, purpose, targets: Vec::with_capacity(capacity) }
    }

    pub(super) fn append(&mut self, evidence: CandidateEvidence<impl IntoIterator<Item = T>>) -> Result<(), CandidateMismatch> {
        if evidence.site != self.site || evidence.purpose != self.purpose {
            return Err(CandidateMismatch);
        }
        for target in evidence.target {
            if self.targets.last().is_none_or(|last| *last < target) {
                self.targets.push(target);
            } else if let Err(i) = self.targets.binary_search(&target) {
                self.targets.insert(i, target);
            }
        }
        Ok(())
    }

    pub(super) fn into_targets(self) -> Vec<T> {
        self.targets
    }
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct BudgetExceeded;

#[derive(Debug, Eq, PartialEq)]
pub(super) enum PublicationError<E> {
    Budget(BudgetExceeded),
    Rejected(E),
}

pub(super) struct PublicationBudget {
    limit: usize,
    committed: usize,
    reserved: usize,
}

// A reservation borrows its budget, so it cannot be finalized on a different
// budget. Dropping it releases the hold, including during unwinding.
#[must_use]
pub(super) struct BudgetReservation<'a> {
    budget: &'a mut PublicationBudget,
    amount: usize,
}

impl PublicationBudget {
    pub(super) fn new(limit: usize) -> Self {
        Self { limit, committed: 0, reserved: 0 }
    }

    pub(super) fn remaining(&self) -> usize {
        self.limit.checked_sub(self.committed)
            .and_then(|left| left.checked_sub(self.reserved)).expect("publication budget invariant")
    }

    pub(super) fn reserve(&mut self, amount: usize) -> Result<BudgetReservation<'_>, BudgetExceeded> {
        let reserved = self.reserved.checked_add(amount).ok_or(BudgetExceeded)?;
        let total = self.committed.checked_add(reserved).ok_or(BudgetExceeded)?;
        if total > self.limit { return Err(BudgetExceeded); }
        self.reserved = reserved;
        Ok(BudgetReservation { budget: self, amount })
    }

    /// `stage` prepares evidence without publishing. Only `apply` writes it,
    /// after all fallible work and budget admission have succeeded.
    pub(super) fn stage_and_publish<S, R, E>(&mut self, amount: usize,
        stage: impl FnOnce() -> Result<S, E>, apply: impl FnOnce(S) -> R,
    ) -> Result<R, PublicationError<E>> {
        let reservation = self.reserve(amount).map_err(PublicationError::Budget)?;
        let staged = match stage() {
            Ok(value) => value,
            Err(error) => { reservation.rollback(); return Err(PublicationError::Rejected(error)); }
        };
        reservation.commit();
        Ok(apply(staged))
    }
}

impl BudgetReservation<'_> {
    pub(super) fn commit(self) {
        self.budget.committed += self.amount;
    }

    pub(super) fn rollback(self) {
        drop(self);
    }
}

impl Drop for BudgetReservation<'_> {
    fn drop(&mut self) {
        self.budget.reserved -= self.amount;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn address(pc: u64) -> Address { Pc(0, pc).into() }

    #[test]
    fn resolver_results_keep_blocked_and_inapplicable_distinct() {
        use ResolverResult::{Blocked, Inapplicable, Resolved};
        let success = Resolved(7);
        let blocked = Blocked("writer cap");
        let inapplicable = Inapplicable;
        assert!(success.is_resolved());
        assert!(!blocked.is_resolved());
        assert!(!inapplicable.is_resolved());
        assert_ne!(blocked, inapplicable);
        assert_ne!(success, blocked);
        assert_ne!(success, inapplicable);
    }

    #[test]
    fn inventory_assigns_sorted_ids_and_rejects_duplicate_blocks() -> Result<(), InventoryError> {
        let (a, b) = (address(0x10), address(0x20));
        let sites = [(b, 0, Pc(0, 0x20)), (a, 2, Pc(0, 0x15)), (a, 0, Pc(0, 0x19))];
        let site = |(owner, block, source)| TransferSite { id: TransferId(0), owner, block, source };
        let inventory = TransferInventory::new(sites.into_iter().map(site).collect())?;
        let reverse = TransferInventory::new(sites.into_iter().rev().map(site).collect())?;
        assert!(inventory.iter().eq(reverse.iter()));
        assert_eq!(inventory.iter().map(|s| (s.owner, s.block, s.source)).collect::<Vec<_>>(), [sites[2], sites[1], sites[0]]);
        assert_eq!(inventory.lookup(a, 2).map(|site| site.id), Some(TransferId(1)));
        assert_eq!(inventory.get(TransferId(1)).map(|s| (s.owner, s.block)), Some((a, 2)));
        assert!(inventory.get(TransferId(3)).is_none());
        assert!(inventory.lookup(b, 2).is_none());
        assert_eq!(TransferInventory::new(vec![site(sites[2]), site((a, 0, Pc(0, 0x22)))]).expect_err("duplicate block"),
            InventoryError::Duplicate { owner: a, block: 0 });
        Ok(())
    }

    #[test]
    fn inventory_merges_matching_projections_but_rejects_conflicting_sources() -> Result<(), InventoryError> {
        use crate::{Completeness, SiteKind, SiteOrigin};
        let owner = address(0x10);
        let source = Pc(0, 0x18);
        let row = |block, source, kind, completeness| IndirectRecord {
            block: Some(block), source, kind, completeness, origin: SiteOrigin::Unclassified,
            location: None, targets: Vec::new(), reason: None, evidence: Default::default(),
        };
        let mut records = BTreeMap::from([(owner, vec![
            row(0, Some(source), SiteKind::ComputedCall, Completeness::Exhaustive),
            row(0, None, SiteKind::ComputedCall, Completeness::Open),
            row(0, Some(source), SiteKind::IndirectJump, Completeness::Open),
            row(1, Some(source), SiteKind::ComputedCall, Completeness::Exhaustive),
        ])]);
        let inventory = TransferInventory::from_records(&records, |row| row.completeness == Completeness::Open)?;
        assert_eq!(inventory.iter().map(|s| (s.block, s.source)).collect::<Vec<_>>(), [(0, source)]);
        records.get_mut(&owner).expect("owner")[0].source = Some(Pc(0, 0x1c));
        assert_eq!(TransferInventory::from_records(&records, |row| row.completeness == Completeness::Open)
            .expect_err("conflicting projection"), InventoryError::Duplicate { owner, block: 0 });
        Ok(())
    }

    #[test]
    fn candidates_reject_foreign_evidence_and_deduplicate() -> Result<(), CandidateMismatch> {
        let site = TransferId(0);
        let purpose = FlowPurpose::Callback;
        let mut candidates = CandidateSet::new(site, purpose, 2);
        let local = |target| CandidateEvidence { site, purpose, target };
        candidates.append(local([9, 9]))?;
        assert_eq!(candidates.append(CandidateEvidence { site: TransferId(1), ..local([4, 6]) }), Err(CandidateMismatch));
        assert_eq!(candidates.append(CandidateEvidence { purpose: FlowPurpose::IndirectCall, ..local([5, 6]) }), Err(CandidateMismatch));
        candidates.append(local([7, 9]))?;
        assert_eq!(candidates.into_targets(), [7, 9]);
        Ok(())
    }

    #[test]
    fn publication_budget_fails_closed_at_the_limit_and_on_overflow() -> Result<(), BudgetExceeded> {
        let mut limited = PublicationBudget::new(7);
        assert!(limited.reserve(8).is_err());
        assert_eq!((limited.committed, limited.reserved, limited.remaining()), (0, 0, 7));
        let reservation = limited.reserve(7)?;
        assert_eq!((reservation.budget.reserved, reservation.budget.remaining()), (7, 0));
        reservation.rollback();
        assert_eq!((limited.committed, limited.reserved, limited.remaining()), (0, 0, 7));
        drop(limited.reserve(7)?);
        assert_eq!((limited.committed, limited.reserved, limited.remaining()), (0, 0, 7));
        limited.reserve(7)?.commit();
        assert!(limited.reserve(1).is_err());
        assert_eq!((limited.committed, limited.reserved, limited.remaining()), (7, 0, 0));

        let mut max = PublicationBudget::new(usize::MAX);
        max.reserve(1)?.commit();
        assert!(max.reserve(usize::MAX).is_err());
        assert_eq!((max.committed, max.reserved, max.remaining()), (1, 0, usize::MAX - 1));
        max.reserve(usize::MAX - 1)?.commit();
        assert_eq!((max.committed, max.reserved, max.remaining()), (usize::MAX, 0, 0));
        Ok(())
    }

    #[test]
    fn scoped_publication_rolls_back_rejections_and_never_runs_over_budget() {
        use PublicationError::{Budget, Rejected};
        let mut budget = PublicationBudget::new(2);
        let mut published = Vec::new();
        assert_eq!(budget.stage_and_publish(2, || Err("invalid evidence"), |target| published.push(target)),
            Err(Rejected("invalid evidence")));
        assert!(published.is_empty());
        assert_eq!((budget.committed, budget.reserved, budget.remaining()), (0, 0, 2));
        assert_eq!(budget.stage_and_publish(2, || Ok::<_, &str>(7), |target| published.push(target)), Ok(()));
        assert_eq!(budget.stage_and_publish(1, || -> Result<u32, &str> { panic!("staged after budget exhaustion") },
            |target| published.push(target)), Err(Budget(BudgetExceeded)));
        assert_eq!((budget.committed, budget.reserved, budget.remaining()), (2, 0, 0));
        assert_eq!(published, [7]);
    }
}
