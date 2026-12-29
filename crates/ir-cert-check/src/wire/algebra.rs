//! Core rule 23 is a BitwiseV1 demand plan. Rule 24 carries dense exchanges
//! and one terminal combination. Packed vectors have a bit count and exactly
//! ceil(count/64) LE words. Matrix scalars use the declared modulus width.
use std::num::NonZeroU16;

use super::{Reader, Writer};
use crate::array::ArrayRule;
use crate::circuit::BooleanRefutation;
use crate::error::{ErrorLocation, Result, Section};
use crate::lrat::{LratProof, LratStep, RatHint};
use crate::exchange::{
    Algebraic, Contradiction, Derivation, Destination, ProvenExchange, RowOrigin, WordFact, import,
};
use crate::gf2::{AffineConclusion, AffineEquality, Bit, Gf2Row, Gf2Rule, Gf2System, canonical};
use crate::modular::{ModAtom, ModRow, ModStep, ModSystem, ResizeRule};
use crate::{CheckedBitVector, CheckerBudget};

fn bytes(width: NonZeroU16) -> usize {
    usize::from(width.get()).div_ceil(8)
}

impl Reader<'_> {
    fn flag(&mut self) -> Result<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(self.at().malformed("invalid Boolean tag")),
        }
    }

    fn bit(&mut self) -> Result<Bit> {
        Ok(Bit {
            expr: self.expr()?,
            bit: self.small()?,
        })
    }

    pub(super) fn affine(&mut self, budget: &mut CheckerBudget) -> Result<AffineEquality> {
        let assertion = self.flag()?.then(|| self.expr()).transpose()?;
        let left = self.expr()?;
        let right = self.expr()?;
        let conclusion = if self.flag()? {
            AffineConclusion::Different { bit: self.small()? }
        } else {
            AffineConclusion::Equal
        };
        let demanded_roots = self.list(
            2,
            2.max(2 * usize::from(budget.limits.max_width)),
            budget,
            Self::bit,
        )?;
        let shared_atoms = self.list(2, budget.limits.max_work, budget, Self::bit)?;
        Ok(AffineEquality {
            assertion,
            left,
            right,
            conclusion,
            demanded_roots,
            shared_atoms,
        })
    }

    fn scalar(&mut self, w: NonZeroU16, budget: &mut CheckerBudget) -> Result<CheckedBitVector> {
        let at = self.at();
        let raw = self.take(bytes(w))?;
        let pad = w.get() % 8;
        if pad != 0 && raw[raw.len() - 1] >> pad != 0 {
            return Err(at.malformed("nonzero scalar padding"));
        }
        let mut data = budget.reserve(raw.len(), at)?;
        data.extend_from_slice(raw);
        CheckedBitVector::new(w, data).map_err(|e| at.malformed(e.reason))
    }

    fn scalars(
        &mut self,
        w: NonZeroU16,
        n: usize,
        budget: &mut CheckerBudget,
    ) -> Result<Vec<CheckedBitVector>> {
        if self.count(bytes(w))? != n {
            return Err(self.at().malformed("modular vector dimension"));
        }
        let mut values = budget.reserve(n, self.at())?;
        for _ in 0..n {
            values.push(self.scalar(w, budget)?);
        }
        Ok(values)
    }

    fn packed(&mut self, bits: usize, budget: &mut CheckerBudget) -> Result<Vec<u64>> {
        let at = self.at();
        if self.uint()? as usize != bits {
            return Err(at.malformed("packed vector dimension"));
        }
        let count = bits.div_ceil(64);
        let raw = self.take(count * 8)?;
        let mut words = budget.reserve(count, at)?;
        for &word in raw.as_chunks::<8>().0 {
            words.push(u64::from_le_bytes(word));
        }
        if !canonical(&words, bits) {
            return Err(at.malformed("nonzero packed padding"));
        }
        Ok(words)
    }

    fn origin(
        &mut self,
        prior: &[ProvenExchange],
        round: u32,
        dest: Destination,
    ) -> Result<RowOrigin> {
        if self.flag()? {
            let id = self.id(prior.len())?;
            let bit = self.small()?;
            import(prior, id, bit, round, dest, self.at())?;
            Ok(RowOrigin::Exchange { id, bit })
        } else {
            Ok(RowOrigin::Input {
                expr: self.expr()?,
                bit: self.small()?,
            })
        }
    }

    fn round(&mut self, minimum: u32) -> Result<u32> {
        let n = self.uint()?;
        if n < minimum {
            return Err(self.at().invalid("invalid system round"));
        }
        Ok(n)
    }

    fn gf2(
        &mut self,
        prior: &[ProvenExchange],
        min_round: u32,
        budget: &mut CheckerBudget,
    ) -> Result<Gf2System> {
        let round = self.round(min_round)?;
        let columns = self.list(2, budget.limits.max_work, budget, Self::bit)?;
        let n = self.count(6 + columns.len().div_ceil(64) * 8)?;
        if n > budget.limits.max_proofs {
            return Err(self.at().exceeded("GF row limit"));
        }
        let mut rows = budget.reserve(n, self.at())?;
        for _ in 0..n {
            let origin = self.origin(prior, round, Destination::Gf2)?;
            let rule = match self.byte()? {
                0 => Gf2Rule::PositiveWordEquality,
                1 => Gf2Rule::Boolean { positive: true },
                2 => Gf2Rule::Boolean { positive: false },
                3 => Gf2Rule::LowPrefix,
                _ => return Err(self.at().malformed("unknown GF extraction rule")),
            };
            let coefficients = self.packed(columns.len(), budget)?;
            let rhs = self.flag()?;
            rows.push(Gf2Row {
                origin,
                rule,
                coefficients,
                rhs,
            });
        }
        Ok(Gf2System {
            round,
            columns,
            rows,
        })
    }

    fn modular(
        &mut self,
        prior: &[ProvenExchange],
        min_round: u32,
        budget: &mut CheckerBudget,
    ) -> Result<(ModSystem, Vec<CheckedBitVector>)> {
        let round = self.round(min_round)?;
        let max = budget.limits.max_width;
        let width = self.width(max)?;
        let columns = self.list(4, self.bounds.expressions, budget, |r| {
            let expr = r.expr()?;
            let source_width = r.width(max)?;
            let matrix_width = r.width(max)?;
            let resize = match r.byte()? {
                0 => ResizeRule::Exact,
                1 => ResizeRule::ZeroExtend,
                2 => ResizeRule::LowBits,
                _ => return Err(r.at().malformed("unknown resize tag")),
            };
            if matrix_width != width {
                return Err(r.at().invalid("wrong column width"));
            }
            Ok(ModAtom {
                expr,
                source_width,
                matrix_width,
                resize,
            })
        })?;
        let min_row = columns
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(bytes(width)))
            .and_then(|n| n.checked_add(5))
            .ok_or_else(|| self.at().malformed("row size overflow"))?;
        let n = self.count(min_row)?;
        if n > budget.limits.max_proofs {
            return Err(self.at().exceeded("modular row limit"));
        }
        let mut rows = budget.reserve(n, self.at())?;
        for _ in 0..n {
            let origin = self.origin(prior, round, Destination::Modular(width))?;
            let count = self.count(bytes(width) + 2)?;
            if count > self.bounds.expressions
                || (matches!(origin, RowOrigin::Exchange { .. }) && count != 0)
            {
                return Err(self.at().malformed("excess modular steps"));
            }
            let mut steps = budget.reserve(count, self.at())?;
            for _ in 0..count {
                let expr = self.expr()?;
                let scale = self.scalar(width, budget)?;
                let carry_sum = if self.flag()? {
                    Some([self.expr()?, self.expr()?])
                } else {
                    None
                };
                steps.push(ModStep {
                    expr,
                    scale,
                    carry_sum,
                });
            }
            let coefficients = self.scalars(width, columns.len(), budget)?;
            let rhs = self.scalar(width, budget)?;
            rows.push(ModRow {
                origin,
                steps,
                coefficients,
                rhs,
            });
        }
        let lambda = self.scalars(width, n, budget)?;
        Ok((
            ModSystem {
                round,
                width,
                columns,
                rows,
            },
            lambda,
        ))
    }

    fn fact(&mut self, budget: &mut CheckerBudget) -> Result<WordFact> {
        let max = budget.limits.max_width;
        if self.flag()? {
            let left = self.expr()?;
            let right = self.expr()?;
            if left == right {
                return Err(self.at().invalid("reflexive prefix equality"));
            }
            Ok(WordFact::Equal {
                left,
                right,
                bits: self.width(max)?,
            })
        } else {
            let term = self.expr()?;
            let width = self.width(max)?;
            Ok(WordFact::Constant {
                term,
                value: self.scalar(width, budget)?,
            })
        }
    }

    fn signed_lit(&mut self) -> Result<i32> {
        let raw = self.take(4)?;
        let lit = i32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
        if lit == 0 || lit == i32::MIN {
            return Err(self.at().malformed("zero or overflowing DIMACS literal"));
        }
        Ok(lit)
    }

    pub(super) fn boolean_refutation(
        &mut self,
        budget: &mut CheckerBudget,
    ) -> Result<BooleanRefutation> {
        let num_vars = self.uint()?;
        if num_vars > budget.limits.max_lrat_vars {
            return Err(self.at().exceeded("LRAT variable limit"));
        }
        let step_count = self.count(2)?;
        if step_count > budget.limits.max_lrat_steps {
            return Err(self.at().exceeded("LRAT step limit"));
        }
        let mut steps = budget.reserve(step_count, self.at())?;
        for _ in 0..step_count {
            let tag = self.byte()?;
            let step = match tag {
                0 => {
                    let id_len = self.count(1)?;
                    if id_len > budget.limits.max_cnf_clauses {
                        return Err(self.at().exceeded("deletion list limit"));
                    }
                    let mut ids = budget.reserve(id_len, self.at())?;
                    for _ in 0..id_len {
                        ids.push(self.uint()?);
                    }
                    LratStep::Delete { ids }
                }
                1 => {
                    let id = self.uint()?;
                    let clause_len = self.count(4)?;
                    if clause_len > budget.limits.max_work {
                        return Err(self.at().exceeded("LRAT clause exceeds work limit"));
                    }
                    let mut clause = budget.reserve(clause_len, self.at())?;
                    for _ in 0..clause_len {
                        clause.push(self.signed_lit()?);
                    }
                    let hint_len = self.count(1)?;
                    if hint_len > budget.limits.max_lrat_hints {
                        return Err(self.at().exceeded("LRAT hint limit"));
                    }
                    let mut hints = budget.reserve(hint_len, self.at())?;
                    for _ in 0..hint_len {
                        hints.push(self.uint()?);
                    }
                    LratStep::AddRup { id, clause, hints }
                }
                2 => {
                    let id = self.uint()?;
                    let pivot = self.signed_lit()?;
                    let clause_len = self.count(4)?;
                    if clause_len > budget.limits.max_work {
                        return Err(self.at().exceeded("LRAT clause exceeds work limit"));
                    }
                    let mut clause = budget.reserve(clause_len, self.at())?;
                    for _ in 0..clause_len {
                        clause.push(self.signed_lit()?);
                    }
                    let rup_len = self.count(1)?;
                    if rup_len > budget.limits.max_lrat_hints {
                        return Err(self.at().exceeded("LRAT hint limit"));
                    }
                    let mut rup_hints = budget.reserve(rup_len, self.at())?;
                    for _ in 0..rup_len {
                        rup_hints.push(self.uint()?);
                    }
                    let rat_len = self.count(2)?;
                    let max_rat_wire = budget
                        .limits
                        .max_cnf_clauses
                        .saturating_add(budget.limits.max_lrat_steps);
                    if rat_len > max_rat_wire {
                        return Err(self.at().exceeded("RAT block count limit"));
                    }
                    let mut rat_hints = budget.reserve(rat_len, self.at())?;
                    for _ in 0..rat_len {
                        let clause_id = self.uint()?;
                        let h_len = self.count(1)?;
                        if h_len > budget.limits.max_lrat_hints {
                            return Err(self.at().exceeded("LRAT hint limit"));
                        }
                        let mut hints = budget.reserve(h_len, self.at())?;
                        for _ in 0..h_len {
                            hints.push(self.uint()?);
                        }
                        rat_hints.push(RatHint { clause_id, hints });
                    }
                    LratStep::AddRat {
                        id,
                        clause,
                        pivot,
                        rup_hints,
                        rat_hints,
                    }
                }
                _ => return Err(self.at().malformed("unknown LRAT step tag")),
            };
            steps.push(step);
        }
        Ok(BooleanRefutation {
            lrat: LratProof { num_vars, steps },
        })
    }

    pub(super) fn array_rule(&mut self, budget: &mut CheckerBudget) -> Result<ArrayRule> {
        let at = self.at();
        Ok(match self.byte()? {
            0 => ArrayRule::ReadOverWriteUncond,
            1 => ArrayRule::ConstArray,
            2 => ArrayRule::ArrayIte,
            3 => ArrayRule::ReadConsistency,
            4 => ArrayRule::EqInstantiation,
            5 => ArrayRule::Extensionality {
                left: self.expr()?,
                right: self.expr()?,
                fresh: self.decl()?,
            },
            6 => {
                let replacements = self.list(2, self.bounds.expressions, budget, |r| {
                    Ok((r.expr()?, r.decl()?))
                })?;
                if !replacements.is_sorted_by(|a, b| a.0.0 < b.0.0) {
                    return Err(at.malformed("unordered or duplicate abstraction expression ID"));
                }
                let retained_len = self.count(1)?;
                if retained_len > budget.limits.max_work {
                    return Err(at.exceeded("retained lemma list limit"));
                }
                let mut retained = budget.reserve(retained_len, at)?;
                for _ in 0..retained_len {
                    retained.push(self.proof()?);
                }
                ArrayRule::OneSidedAbstraction {
                    replacements,
                    retained,
                }
            }
            _ => return Err(at.malformed("unknown array rule")),
        })
    }

    pub(super) fn algebraic(&mut self, budget: &mut CheckerBudget) -> Result<Algebraic> {
        let n = self.count(11)?;
        if n > budget.limits.max_proofs {
            return Err(self.at().exceeded("exchange limit"));
        }
        let mut exchanges: Vec<ProvenExchange> = budget.reserve(n, self.at())?;
        let mut previous = 0;
        for i in 0..n {
            if self.uint()? as usize != i {
                return Err(self.at().malformed("non-dense exchange ID"));
            }
            let fact = self.fact(budget)?;
            let min = previous.max(1);
            let derivation = if self.flag()? {
                let (system, lambda) = self.modular(&exchanges, min, budget)?;
                previous = system.round;
                Derivation::Modular { system, lambda }
            } else {
                let width = self.width(budget.limits.max_width)?;
                if fact.bits() > width.get() {
                    return Err(self.at().invalid("prefix too wide"));
                }
                let system = self.gf2(&exchanges, min, budget)?;
                previous = system.round;
                let m = self.count(1 + system.rows.len().div_ceil(64) * 8)?;
                if m != usize::from(fact.bits()) {
                    return Err(self.at().malformed("GF prefix combination count"));
                }
                let mut lambdas = budget.reserve(m, self.at())?;
                for _ in 0..m {
                    lambdas.push(self.packed(system.rows.len(), budget)?);
                }
                Derivation::Gf2 {
                    system,
                    width,
                    lambdas,
                }
            };
            let dependencies = self.list(1, i, budget, |r| {
                let id = r.id(i)?;
                if exchanges[id as usize].round() >= previous {
                    return Err(r.at().invalid("dependency not earlier"));
                }
                Ok(id)
            })?;
            if !dependencies.is_sorted_by(|a, b| a < b) {
                return Err(self.at().malformed("noncanonical dependency list"));
            }
            exchanges.push(ProvenExchange {
                fact,
                derivation,
                dependencies,
            });
        }
        let min = previous
            .checked_add(1)
            .ok_or_else(|| self.at().malformed("terminal round overflow"))?;
        let contradiction = if self.flag()? {
            let (system, lambda) = self.modular(&exchanges, min, budget)?;
            let valuation = self.small()?;
            Contradiction::Modular {
                system,
                lambda,
                valuation,
            }
        } else {
            let system = self.gf2(&exchanges, min, budget)?;
            let lambda = self.packed(system.rows.len(), budget)?;
            Contradiction::Gf2 { system, lambda }
        };
        Ok(Algebraic {
            exchanges,
            contradiction,
        })
    }
}

impl Writer {
    fn bit_list(&mut self, bits: &[Bit]) -> Result<()> {
        self.count(bits.len())?;
        for bit in bits {
            self.uint(bit.expr.0);
            self.uint(bit.bit.into());
        }
        Ok(())
    }

    pub(super) fn affine(&mut self, p: &AffineEquality) -> Result<()> {
        self.0.push(p.assertion.is_some().into());
        if let Some(id) = p.assertion {
            self.uint(id.0);
        }
        self.uint(p.left.0);
        self.uint(p.right.0);
        match p.conclusion {
            AffineConclusion::Equal => self.0.push(0),
            AffineConclusion::Different { bit } => self.fields(1, &[bit.into()]),
        }
        self.bit_list(&p.demanded_roots)?;
        self.bit_list(&p.shared_atoms)
    }

    fn scalar(&mut self, w: NonZeroU16, v: &CheckedBitVector) -> Result<()> {
        if v.width() != w {
            return Err(ErrorLocation::new(Section::Proofs).malformed("scalar width mismatch"));
        }
        self.0.extend_from_slice(v.little_endian());
        Ok(())
    }

    fn scalars(&mut self, w: NonZeroU16, values: &[CheckedBitVector]) -> Result<()> {
        self.count(values.len())?;
        for v in values {
            self.scalar(w, v)?;
        }
        Ok(())
    }

    fn packed(&mut self, bits: usize, words: &[u64]) -> Result<()> {
        if words.len() != bits.div_ceil(64) {
            return Err(ErrorLocation::new(Section::Proofs).malformed("packed word count"));
        }
        self.count(bits)?;
        for word in words {
            self.0.extend_from_slice(&word.to_le_bytes());
        }
        Ok(())
    }

    fn origin(&mut self, origin: RowOrigin) {
        match origin {
            RowOrigin::Input { expr, bit } => self.fields(0, &[expr.0, bit.into()]),
            RowOrigin::Exchange { id, bit } => self.fields(1, &[id, bit.into()]),
        }
    }

    fn gf2(&mut self, s: &Gf2System) -> Result<()> {
        self.uint(s.round);
        self.bit_list(&s.columns)?;
        self.count(s.rows.len())?;
        for r in &s.rows {
            self.origin(r.origin);
            self.0.push(match r.rule {
                Gf2Rule::PositiveWordEquality => 0,
                Gf2Rule::Boolean { positive: true } => 1,
                Gf2Rule::Boolean { positive: false } => 2,
                Gf2Rule::LowPrefix => 3,
            });
            self.packed(s.columns.len(), &r.coefficients)?;
            self.0.push(r.rhs.into());
        }
        Ok(())
    }

    fn modular(&mut self, s: &ModSystem, lambda: &[CheckedBitVector]) -> Result<()> {
        self.uint(s.round);
        self.uint(s.width.get().into());
        self.count(s.columns.len())?;
        for c in &s.columns {
            self.uint(c.expr.0);
            self.uint(c.source_width.get().into());
            self.uint(c.matrix_width.get().into());
            self.0.push(match c.resize {
                ResizeRule::Exact => 0,
                ResizeRule::ZeroExtend => 1,
                ResizeRule::LowBits => 2,
            });
        }
        self.count(s.rows.len())?;
        for r in &s.rows {
            self.origin(r.origin);
            self.count(r.steps.len())?;
            for step in &r.steps {
                self.uint(step.expr.0);
                self.scalar(s.width, &step.scale)?;
                match step.carry_sum {
                    None => self.0.push(0),
                    Some([x, y]) => self.fields(1, &[x.0, y.0]),
                }
            }
            self.scalars(s.width, &r.coefficients)?;
            self.scalar(s.width, &r.rhs)?;
        }
        self.scalars(s.width, lambda)
    }

    pub(super) fn boolean_refutation(&mut self, proof: &BooleanRefutation) -> Result<()> {
        self.uint(proof.lrat.num_vars);
        self.count(proof.lrat.steps.len())?;
        for step in &proof.lrat.steps {
            match step {
                LratStep::Delete { ids } => {
                    self.0.push(0);
                    self.count(ids.len())?;
                    for &id in ids {
                        self.uint(id);
                    }
                }
                LratStep::AddRup { id, clause, hints } => {
                    self.0.push(1);
                    self.uint(*id);
                    self.count(clause.len())?;
                    for &lit in clause {
                        self.0.extend_from_slice(&lit.to_le_bytes());
                    }
                    self.count(hints.len())?;
                    for &hid in hints {
                        self.uint(hid);
                    }
                }
                LratStep::AddRat {
                    id,
                    clause,
                    pivot,
                    rup_hints,
                    rat_hints,
                } => {
                    self.0.push(2);
                    self.uint(*id);
                    self.0.extend_from_slice(&pivot.to_le_bytes());
                    self.count(clause.len())?;
                    for &lit in clause {
                        self.0.extend_from_slice(&lit.to_le_bytes());
                    }
                    self.count(rup_hints.len())?;
                    for &hid in rup_hints {
                        self.uint(hid);
                    }
                    self.count(rat_hints.len())?;
                    for rh in rat_hints {
                        self.uint(rh.clause_id);
                        self.count(rh.hints.len())?;
                        for &hid in &rh.hints {
                            self.uint(hid);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn array_rule(&mut self, rule: &ArrayRule) -> Result<()> {
        match rule {
            ArrayRule::ReadOverWriteUncond => self.0.push(0),
            ArrayRule::ConstArray => self.0.push(1),
            ArrayRule::ArrayIte => self.0.push(2),
            ArrayRule::ReadConsistency => self.0.push(3),
            ArrayRule::EqInstantiation => self.0.push(4),
            ArrayRule::Extensionality { left, right, fresh } => {
                self.fields(5, &[left.0, right.0, fresh.0]);
            }
            ArrayRule::OneSidedAbstraction {
                replacements,
                retained,
            } => {
                self.0.push(6);
                self.count(replacements.len())?;
                for (expr, decl) in replacements {
                    self.uint(expr.0);
                    self.uint(decl.0);
                }
                self.count(retained.len())?;
                for pid in retained {
                    self.uint(pid.0);
                }
            }
        }
        Ok(())
    }

    pub(super) fn algebraic(&mut self, p: &Algebraic) -> Result<()> {
        self.count(p.exchanges.len())?;
        for (i, e) in p.exchanges.iter().enumerate() {
            self.count(i)?;
            match &e.fact {
                WordFact::Constant { term, value } => {
                    self.fields(0, &[term.0, value.width().get().into()]);
                    self.scalar(value.width(), value)?;
                }
                WordFact::Equal { left, right, bits } => {
                    self.fields(1, &[left.0, right.0, bits.get().into()])
                }
            }
            match &e.derivation {
                Derivation::Gf2 {
                    system,
                    width,
                    lambdas,
                } => {
                    self.fields(0, &[width.get().into()]);
                    self.gf2(system)?;
                    self.count(lambdas.len())?;
                    for l in lambdas {
                        self.packed(system.rows.len(), l)?;
                    }
                }
                Derivation::Modular { system, lambda } => {
                    self.0.push(1);
                    self.modular(system, lambda)?;
                }
            }
            self.count(e.dependencies.len())?;
            for &id in &e.dependencies {
                self.uint(id);
            }
        }
        match &p.contradiction {
            Contradiction::Gf2 { system, lambda } => {
                self.0.push(0);
                self.gf2(system)?;
                self.packed(system.rows.len(), lambda)?;
            }
            Contradiction::Modular {
                system,
                lambda,
                valuation,
            } => {
                self.0.push(1);
                self.modular(system, lambda)?;
                self.uint((*valuation).into());
            }
        }
        Ok(())
    }
}
