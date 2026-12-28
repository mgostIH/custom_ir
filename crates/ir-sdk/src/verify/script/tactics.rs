//! Finite, one-pass expansions. Nothing generated here is a checker premise.
use super::{Error, Kind, Point, PointRole, Term, Terms, Universal, forall, label_ok};
use std::collections::BTreeSet;

impl Point<'_> {
    /// Update ghost `slot` on one arm and prove `post` with that map replaced
    /// by `store(slot, key, value)`. Express `post` over this point's **old**
    /// map, including the bounds and read base. Key and value are pre-state
    /// expressions independent of the binder. Only flow points can split;
    /// after a successful split, the block cannot become a cut.
    ///
    /// The bound and three cases are obligations at the point, not just on
    /// the selected arm. For a conditional write put them in the branch body.
    /// No `key + 1` is used to partition the interval, even at the last key.
    pub fn split_store(
        &mut self,
        s: &mut Terms,
        ordinal: usize,
        slot: &str,
        key: Term,
        value: Term,
        post: Universal,
    ) -> Result<&mut Self, Error> {
        if matches!(self.role, PointRole::Cut) {
            return Err(Error::InvalidCut(self.block.0 as usize));
        }
        label_ok(post.label())?;
        let map = self.state().ghosts().map(s, slot)?;
        let stored = map.store(s, key, value)?;
        let base = post.read_base();
        // relative_to validates arena, sort, QF_ABV and key independence.
        let post = post.relative_to(s, key)?;
        post.independent(s, &[value])?;
        let (lo, hi) = post.bounds();
        let hi = hi.ok_or(Error::InvalidTerm)?;
        let rewritten = s.substitute_pairs(
            &[lo, hi, post.body(), base.unwrap_or(lo)],
            &[(map.term(), stored.term())],
        );
        let (lo, hi, body) = (rewritten[0], rewritten[1], rewritten[2]);
        let lower = s.bvule(lo, key);
        let upper = s.bvult(key, hi);
        let inside = s.and2(lower, upper);
        let mut case = |op: &str, compare: fn(&mut Terms, Term, Term) -> Term| {
            let label = format!("{}: j {op} key", post.label());
            let fact = forall(s, label, lo, hi, |s, j| {
                let guard = compare(s, j, key);
                let holds = s.substitute_pairs(&[body], &[(post.binder(), j)])[0];
                Ok(s.implies(guard, holds))
            })?;
            if base.is_some() {
                fact.relative_to(s, rewritten[3])
            } else {
                Ok(fact)
            }
        };
        let cases = [
            case("<", Terms::bvult)?,
            case("==", Terms::eq)?,
            case(">", Terms::bvugt)?,
        ];
        self.update(ordinal, slot, stored.term())?;
        *self.role = PointRole::Split;
        self.inner
            .clauses
            .assert(format!("{}: lo <= key < hi", post.label()), inside);
        for case in cases {
            self.inner.clauses.for_all(case);
        }
        Ok(self)
    }

    /// Supplement the kernel's automatic per-lane `ReadMem` and block-parameter
    /// triggers. Scan this point's scalar assertions and extra ground `roots`
    /// once for array keys and unsigned loop comparisons; include scalar ghosts.
    /// Call after declaring the point's facts. No generated instance is scanned.
    ///
    /// RAM keys dispatch as reads against *all* in-scope facts, including those
    /// from earlier cuts and calls. Each fact uses its own base and range guards.
    /// Use [`Self::instantiate`] to demand a particular bound as a separate VC.
    pub fn auto_instantiate(&mut self, s: &mut Terms, roots: &[Term]) -> Result<&mut Self, Error> {
        let roots: Vec<_> = roots
            .iter()
            .copied()
            .chain(self.inner.clauses.assertions().iter().map(|&(_, t)| t))
            .collect();
        if roots.iter().any(|t| t.index() >= s.len()) {
            return Err(Error::InvalidTerm);
        }
        let mut cursors = BTreeSet::new();
        for &t in self.state().ghosts().slots().values() {
            if s.sort(t).is_bv() {
                cursors.insert(t);
            }
        }
        let mut reads = BTreeSet::new();
        // Operands precede their users, so each store chain is visited once.
        let mut ram = BTreeSet::from([self.entry_ram, self.state().ram()]);
        for term in s.topological(&roots) {
            if matches!(s.kind(term), Kind::BvUlt) {
                cursors.extend(s.args(term).iter().copied());
            }
            if !matches!(s.kind(term), Kind::Select | Kind::Store) {
                continue;
            }
            let key = s.arg(term, 1);
            if ram.contains(&s.arg(term, 0)) {
                if matches!(s.kind(term), Kind::Store) {
                    ram.insert(term);
                }
                reads.insert(key);
            } else {
                cursors.insert(key);
            }
        }
        for key in reads {
            self.inner.read_mem(key);
            // The kernel matches widths exactly. Preserve the extra local
            // cursor for narrower offsets into physical bv64 RAM.
            for fact in self.inner.clauses.universals() {
                let (Some(base), (_, Some(hi))) = (fact.read_base(), fact.bounds()) else {
                    continue;
                };
                let width = s.width(base);
                if width >= 64 {
                    continue;
                }
                let start = s.zext(base, 64 - width);
                let above = s.bvuge(key, start);
                let delta = s.bvsub(key, start);
                let index = s.extract(delta, width - 1, 0);
                let widened = s.zext(index, 64 - width);
                let fits = s.eq(widened, delta);
                let valid = s.and2(above, fits);
                // The exclusive upper bound can never fire this fact.
                cursors.insert(s.ite(valid, index, hi));
            }
        }
        for term in cursors {
            self.cursor(term);
        }
        Ok(self)
    }
}
