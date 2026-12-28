//! Finite, one-pass expansions. Nothing generated here is a checker premise.
use super::{Error, Kind, Point, Term, Terms, Universal, forall, label_ok};
use std::collections::BTreeSet;

impl Point<'_> {
    /// Update ghost `slot` on one arm and prove `post` with that map replaced
    /// by `store(slot, key, value)`. Express `post` over this point's **old**
    /// map and the desired new bounds. All other terms refer to the pre-state.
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
        label_ok(post.label())?;
        let map = self.state().ghosts().map(s, slot)?;
        let stored = map.store(s, key, value)?;
        let base = post.read_base();
        // Check the arena, index sort, QF_ABV and binder independence of the
        // split coordinate before substitution. Keep the original read base.
        let post = post.relative_to(s, key)?;
        let (lo, hi) = post.bounds();
        let hi = hi.ok_or(Error::InvalidTerm)?;
        let lower = s.bvule(lo, key);
        let upper = s.bvult(key, hi);
        let inside = s.and2(lower, upper);
        let mut cases = Vec::with_capacity(3);
        for (op, compare) in [
            ("<", Terms::bvult as fn(&mut Terms, Term, Term) -> Term),
            ("==", Terms::eq),
            (">", Terms::bvugt),
        ] {
            let label = format!("{}: j {op} key", post.label());
            let case = forall(s, label, lo, hi, |s, j| {
                let guard = compare(s, j, key);
                let holds = s.substitute_pairs(
                    &[post.body()],
                    &[(post.binder(), j), (map.term(), stored.term())],
                )[0];
                Ok(s.implies(guard, holds))
            })?;
            cases.push(if let Some(base) = base {
                case.relative_to(s, base)?
            } else {
                case
            });
        }
        self.update(ordinal, slot, stored.term())?;
        self.assert(format!("{}: lo <= key < hi", post.label()), inside)?;
        for case in cases {
            self.for_all(case)?;
        }
        Ok(self)
    }

    /// Supplement the kernel's automatic per-lane `ReadMem` and block-parameter
    /// triggers. Scan this point's scalar assertions and extra ground `roots`
    /// once for array keys and unsigned loop comparisons; include scalar ghosts.
    /// Call after declaring the point's facts. No generated instance is scanned.
    ///
    /// Every hint is conditional on both bounds. At a cut, RAM selections also
    /// try offsets from each declared read base, rejecting subtraction underflow.
    /// Use [`Self::instantiate`] to demand a particular bound as a separate VC.
    pub fn auto_instantiate(&mut self, s: &mut Terms, roots: &[Term]) -> Result<&mut Self, Error> {
        let roots: Vec<_> = roots
            .iter()
            .copied()
            .chain(self.0.clauses.assertions().iter().map(|&(_, t)| t))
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
        for term in s.topological(&roots) {
            if matches!(s.kind(term), Kind::BvUlt) {
                cursors.extend(s.args(term).iter().copied());
            }
            if !matches!(s.kind(term), Kind::Select | Kind::Store) {
                continue;
            }
            let key = s.arg(term, 1);
            if s.arg(term, 0) != self.state().ram() {
                cursors.insert(key);
                continue;
            }
            let mut relative = false;
            for fact in self.0.clauses.universals() {
                let (Some(base), (_, Some(hi))) = (fact.read_base(), fact.bounds()) else {
                    continue;
                };
                let width = s.width(base);
                if width > 64 {
                    continue;
                }
                relative = true;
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
            if !relative {
                cursors.insert(key);
            }
        }
        for term in cursors {
            self.cursor(term);
        }
        Ok(self)
    }
}
