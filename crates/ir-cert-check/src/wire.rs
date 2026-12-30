//! Core binary profile: `CIRTCERT`, LE u16 version and profile, four reserved
//! zero bytes, then declarations, expressions, contexts and proofs in order.
//! Each section is a LE u32 byte length, count, then dense `(id, record)` pairs.
//! Tags are bytes. All other integers are minimal unsigned LEB128 (at most u32).
//! Strings are length-prefixed UTF-8. Bit vectors are exactly ceil(width/8)
//! little-endian bytes. The last proof, not an arbitrary earlier step, is root.
mod algebra;
pub mod theorem_v2;
pub mod theorem_v3;

use std::num::NonZeroU16;

use crate::error::{ErrorLocation, Result, Section};
use crate::{
    Certificate, CheckedBitVector, CheckerBudget, ContextId, ContextNode, DeclId, Declaration,
    Expr, ExprId, Judgment, Op, Ownership, ProofId, ProofNode, Rule, Sort,
};

pub const VERSION: u16 = 2;
pub const CORE_PROFILE: u16 = 1;
const MAGIC: &[u8; 8] = b"CIRTCERT";

#[derive(Clone, Copy, Default)]
struct Bounds {
    symbolic: bool,
    declarations: usize,
    expressions: usize,
    contexts: usize,
    proofs: usize,
}

struct Reader<'a> {
    remaining: &'a [u8],
    end: usize,
    location: ErrorLocation,
    bounds: Bounds,
}

impl<'a> Reader<'a> {
    fn at(&self) -> ErrorLocation {
        ErrorLocation {
            byte_offset: Some(self.end - self.remaining.len()),
            ..self.location
        }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (bytes, rest) = self
            .remaining
            .split_at_checked(n)
            .ok_or_else(|| self.at().malformed("truncated input"))?;
        self.remaining = rest;
        Ok(bytes)
    }

    fn finish(&self) -> Result<()> {
        if !self.remaining.is_empty() {
            return Err(self.at().malformed("trailing bytes"));
        }
        Ok(())
    }

    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn uint(&mut self) -> Result<u32> {
        let at = self.at();
        let mut value = 0;
        let mut shift = 0;
        loop {
            let byte = self.byte()?;
            if shift == 28 && byte > 15 {
                return Err(at.malformed("integer overflow"));
            }
            value |= u32::from(byte & 0x7f) << shift;
            if byte < 128 {
                if shift != 0 && byte == 0 {
                    return Err(at.malformed("noncanonical integer"));
                }
                return Ok(value);
            }
            shift += 7;
        }
    }

    fn small(&mut self) -> Result<u16> {
        u16::try_from(self.uint()?).map_err(|_| self.at().malformed("integer exceeds u16"))
    }

    fn width(&mut self, max: u16) -> Result<NonZeroU16> {
        let at = self.at();
        let width = NonZeroU16::new(self.small()?).ok_or_else(|| at.malformed("zero width"))?;
        if width.get() > max {
            return Err(at.exceeded("bit width limit"));
        }
        Ok(width)
    }

    fn id(&mut self, bound: usize) -> Result<u32> {
        let at = self.at();
        let id = self.uint()?;
        if id as usize >= bound {
            return Err(at.malformed("unknown, forward or self reference"));
        }
        Ok(id)
    }

    fn decl(&mut self) -> Result<DeclId> {
        self.id(self.bounds.declarations).map(DeclId)
    }
    fn expr(&mut self) -> Result<ExprId> {
        self.id(self.bounds.expressions).map(ExprId)
    }
    fn ctx(&mut self) -> Result<ContextId> {
        self.id(self.bounds.contexts).map(ContextId)
    }
    fn proof(&mut self) -> Result<ProofId> {
        self.id(self.bounds.proofs).map(ProofId)
    }

    // Always check physical feasibility before operational limits: a tiny
    // packet with a huge count is malformed, not a request for a huge Vec.
    fn count(&mut self, minimum: usize) -> Result<usize> {
        let at = self.at();
        let count = self.uint()? as usize;
        if count > self.remaining.len() / minimum {
            return Err(at.malformed("count cannot fit in section"));
        }
        Ok(count)
    }

    fn blob(&mut self, n: usize, budget: &mut CheckerBudget) -> Result<Vec<u8>> {
        let at = self.at();
        let data = self.take(n)?;
        let mut owned = budget.reserve(n, at)?;
        owned.extend_from_slice(data);
        Ok(owned)
    }

    fn list<T>(
        &mut self,
        minimum: usize,
        max: usize,
        budget: &mut CheckerBudget,
        mut item: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        let at = self.at();
        let n = self.count(minimum)?;
        if n > max {
            return Err(at.malformed("list exceeds structural bound"));
        }
        let mut items = budget.reserve(n, at)?;
        for _ in 0..n {
            items.push(item(self)?);
        }
        Ok(items)
    }

    fn section<T>(
        &mut self,
        section: Section,
        limit: usize,
        budget: &mut CheckerBudget,
        item: fn(&mut Self, &mut CheckerBudget) -> Result<T>,
    ) -> Result<Vec<T>> {
        self.location = ErrorLocation::new(section);
        let at = self.at();
        let len = self.take(4)?;
        let length = u32::from_le_bytes([len[0], len[1], len[2], len[3]]) as usize;
        let remaining = self.take(length)?;
        let mut reader = Self {
            remaining,
            end: self.end - self.remaining.len(),
            location: self.location,
            bounds: self.bounds,
        };
        // Every table record needs at least four bytes, except the unique
        // context root (ID and tag). A non-root also needs parent and payload.
        let n = if section == Section::Contexts {
            let count = reader.uint()? as usize;
            let bytes = reader.remaining.len();
            if count == 0 || bytes < 2 || count - 1 > (bytes - 2) / 4 {
                return Err(reader.at().malformed("context count cannot fit in section"));
            }
            count
        } else {
            reader.count(4)?
        };
        if n > limit {
            return Err(at.exceeded("section record limit"));
        }
        let mut records = budget.reserve(n, at)?;
        for i in 0..n {
            reader.location = ErrorLocation::record(section, i);
            let at = reader.at();
            if reader.uint()? as usize != i {
                return Err(at.malformed("duplicate or non-dense record ID"));
            }
            match section {
                Section::Declarations => reader.bounds.declarations = i,
                Section::Expressions => reader.bounds.expressions = i,
                Section::Contexts => reader.bounds.contexts = i,
                Section::Proofs => reader.bounds.proofs = i,
                Section::Header | Section::Statement => {
                    return Err(at.malformed("not a table section"));
                }
            }
            records.push(item(&mut reader, budget)?);
        }
        reader.finish()?;
        Ok(records)
    }

    fn sort(&mut self, max: u16) -> Result<Sort> {
        let at = self.at();
        Ok(match self.byte()? {
            0 => Sort::Bool,
            1 => Sort::Bv(self.width(max)?),
            2 => Sort::Array {
                index: self.width(max)?,
                value: self.width(max)?,
            },
            _ => return Err(at.malformed("unknown sort")),
        })
    }

    fn declaration(&mut self, budget: &mut CheckerBudget) -> Result<Declaration> {
        let at = self.at();
        let ownership = match self.byte()? {
            0 => Ownership::ImmutableFormal,
            1 => Ownership::Mutable,
            2 => Ownership::Local,
            3 => Ownership::Witness,
            4 => Ownership::Auxiliary,
            _ => return Err(at.malformed("unknown declaration ownership")),
        };
        let sort = self.sort(budget.limits.max_width)?;
        let n = self.count(1)?;
        let name = String::from_utf8(self.blob(n, budget)?)
            .map_err(|_| at.malformed("invalid UTF-8 name"))?;
        Ok(Declaration {
            name,
            sort,
            ownership,
        })
    }

    fn expression(&mut self, budget: &mut CheckerBudget) -> Result<Expr> {
        use Op::*;
        let sort = self.sort(budget.limits.max_width)?;
        let at = self.at();
        let op = match self.byte()? {
            0 => Bool(false),
            1 => Bool(true),
            2 => {
                let Sort::Bv(w) = sort else {
                    return Err(at.malformed("literal requires a bit-vector sort"));
                };
                let bytes = self.blob(usize::from(w.get()).div_ceil(8), budget)?;
                Bits(CheckedBitVector::new(w, bytes).map_err(|e| at.malformed(e.reason))?)
            }
            3 => Var(self.decl()?),
            4 => Not,
            5 => And,
            6 => Or,
            7 => Xor,
            8 => Implies,
            9 => Eq,
            10 => Ite,
            11 => BvNot,
            12 => Neg,
            13 => BvAnd,
            14 => BvOr,
            15 => BvXor,
            16 => Add,
            17 => Sub,
            18 => Mul,
            19 => Udiv,
            20 => Urem,
            21 => Sdiv,
            22 => Srem,
            23 => Shl,
            24 => Lshr,
            25 => Ashr,
            26 => Ult,
            27 => Ule,
            28 => Slt,
            29 => Sle,
            30 => Concat,
            31 => Extract {
                high: self.small()?,
                low: self.small()?,
            },
            32 => ZeroExtend(self.small()?),
            33 => SignExtend(self.small()?),
            34 => Select,
            35 => Store,
            36 => ConstArray,
            _ => return Err(at.malformed("unknown operator")),
        };
        let n = self.count(1)?;
        if matches!(op, And | Or) {
            if n > budget.limits.max_work {
                return Err(at.exceeded("expression arity limit"));
            }
        } else if n > 3 {
            return Err(at.malformed("expression arity"));
        }
        let mut args = budget.reserve(n, at)?;
        for _ in 0..n {
            args.push(self.expr()?);
        }
        Ok(Expr { sort, op, args })
    }

    fn context(&mut self, _: &mut CheckerBudget) -> Result<ContextNode> {
        use ContextNode::*;
        let at = self.at();
        // Proof dependencies on contexts are cross-table edges. The scope's
        // inherited proof watermark is enforced on every use by ContextTree.
        Ok(match self.byte()? {
            0 if self.bounds.contexts == 0 => Root,
            1 => Assume {
                parent: self.ctx()?,
                proposition: self.expr()?,
            },
            2 => Introduce {
                parent: self.ctx()?,
                declaration: self.decl()?,
            },
            3 => Derived {
                parent: self.ctx()?,
                proposition: self.expr()?,
                proof: ProofId(self.uint()?),
            },
            4 => OpenWitness {
                parent: self.ctx()?,
                declaration: self.decl()?,
                theorem: ProofId(self.uint()?),
            },
            _ => return Err(at.malformed("unknown context or duplicate root")),
        })
    }

    fn judgment(&mut self, budget: &mut CheckerBudget) -> Result<Judgment> {
        use Judgment::*;
        let at = self.at();
        Ok(match self.byte()? {
            0 => TermEq {
                ctx: self.ctx()?,
                lhs: self.expr()?,
                rhs: self.expr()?,
            },
            1 => CondEq {
                ctx: self.ctx()?,
                guard: self.expr()?,
                lhs: self.expr()?,
                rhs: self.expr()?,
            },
            2 => Implies {
                ctx: self.ctx()?,
                premise: self.expr()?,
                conclusion: self.expr()?,
            },
            3 => DefExt {
                from: self.expr()?,
                to: self.expr()?,
                fresh: self.decl()?,
            },
            4 => {
                let (from, to) = (self.expr()?, self.expr()?);
                let preserved = self.list(1, self.bounds.declarations, budget, Self::decl)?;
                if !preserved.is_sorted_by(|a, b| a < b) {
                    return Err(at.malformed("unordered or duplicate preserved ID"));
                }
                ProjExt {
                    from,
                    to,
                    preserved,
                }
            }
            5 => SatPreserving {
                from: self.expr()?,
                to: self.expr()?,
            },
            6 => Refutation {
                formula: self.expr()?,
            },
            _ => return Err(at.malformed("unknown judgment")),
        })
    }

    fn step(&mut self, budget: &mut CheckerBudget) -> Result<ProofNode> {
        self.read_step(budget, false, false)
    }

    fn finite_step(&mut self, budget: &mut CheckerBudget) -> Result<ProofNode> {
        self.read_step(budget, true, false)
    }

    fn symbolic_step(&mut self, budget: &mut CheckerBudget) -> Result<ProofNode> {
        self.read_step(budget, false, true)
    }

    fn read_step(
        &mut self,
        budget: &mut CheckerBudget,
        finite: bool,
        symbolic: bool,
    ) -> Result<ProofNode> {
        use Rule::*;
        let conclusion = self.judgment(budget)?;
        let at = self.at();
        let rule = match self.byte()? {
            0 => Assumption(self.ctx()?),
            1 => Weaken(self.proof()?),
            2 => Refl,
            3 => Sym(self.proof()?),
            4 => Trans(self.proof()?, self.proof()?),
            5 => {
                let n = self.count(1)?;
                if n > budget.limits.max_work {
                    return Err(at.exceeded("congruence premise limit"));
                }
                let mut premises = budget.reserve(n, at)?;
                for _ in 0..n {
                    premises.push(self.proof()?);
                }
                Congruence(premises)
            }
            6 => AndIntro(self.proof()?, self.proof()?),
            7 => AndElim(self.proof()?),
            8 => ImpIntro(self.proof()?),
            9 => ImpElim(self.proof()?, self.proof()?),
            10 => CondIntro(self.proof()?),
            11 => CondElim(self.proof()?, self.proof()?),
            12 => Cases(self.proof()?, self.proof()?),
            13 => {
                let proof = self.proof()?;
                let bindings = self.list(2, self.bounds.declarations, budget, |r| {
                    Ok((r.decl()?, r.expr()?))
                })?;
                if !bindings.is_sorted_by(|a, b| a.0 < b.0) {
                    return Err(at.malformed("unordered or duplicate binding ID"));
                }
                Instantiate { proof, bindings }
            }
            14 => ReadOverWrite(self.proof()?),
            15 => CloseWitness(self.proof()?),
            16 => Define,
            17 => Project,
            18 => Reduce(self.proof()?),
            19 => Compose(self.proof()?, self.proof()?),
            20 => RefuteFalse,
            21 => Contradiction(self.proof()?),
            22 => Refute(self.proof()?, self.proof()?),
            23 => Affine(self.affine(budget)?),
            24 => Algebraic(self.algebraic(budget)?),
            25 => Array(self.array_rule(budget)?),
            26 if !symbolic => BooleanRefutation(self.boolean_refutation(budget)?),
            27 if !finite => {
                WeakenConjuncts(self.list(1, budget.limits.max_work, budget, Self::uint)?)
            }
            28 if !finite => {
                let n = self.count(3)?;
                let mut parts = budget.reserve(n, at)?;
                for _ in 0..n {
                    parts.push(crate::judgment::Partition {
                        premises: self.list(1, budget.limits.max_work, budget, Self::uint)?,
                        violations: self.list(1, budget.limits.max_work, budget, Self::uint)?,
                        proof: self.proof()?,
                    });
                }
                CompleteCover(parts)
            }
            29 if symbolic => {
                let split_top_and = match self.byte()? {
                    0 => false,
                    1 => true,
                    _ => return Err(at.malformed("SLR1 root policy")),
                };
                let n = self.count(1)?;
                Slr1 {
                    split_top_and,
                    bytes: self.blob(n, budget)?,
                }
            }
            30 if symbolic => Fold,
            31 if symbolic => {
                Conjuncts(self.list(1, budget.limits.max_proofs, budget, Self::proof)?)
            }
            32 if symbolic => {
                let pairs = self.list(3, budget.limits.max_expressions, budget, |r| {
                    let x = r.expr()?;
                    let y = r.expr()?;
                    let kind = r.at();
                    let proof = match r.byte()? {
                        0 => None,
                        1 => Some(r.proof()?),
                        _ => return Err(kind.malformed("invalid substitution kind")),
                    };
                    Ok((x, y, proof))
                })?;
                if pairs.is_empty() {
                    return Err(at.malformed("empty substitution"));
                }
                Substitute(pairs)
            }
            33 if symbolic => ByRefutation(self.proof()?),
            34 if symbolic => Discharge(self.proof()?),
            _ => return Err(at.malformed("unknown proof rule")),
        };
        Ok(ProofNode { conclusion, rule })
    }
}

/// Decode framing and topological references, not logical validity.
pub fn decode(bytes: &[u8], budget: &mut CheckerBudget) -> Result<Certificate> {
    let mut r = Reader {
        remaining: bytes,
        end: bytes.len(),
        location: ErrorLocation::new(Section::Header),
        bounds: Bounds::default(),
    };
    let at = r.at();
    let limits = budget.limits;
    budget.input(bytes.len(), at)?;
    if r.take(8)? != MAGIC
        || r.take(2)? != VERSION.to_le_bytes()
        || r.take(2)? != CORE_PROFILE.to_le_bytes()
        || r.take(4)? != [0; 4]
    {
        return Err(at.malformed("unsupported magic, version, profile or reserved bits"));
    }
    let declarations = r.section(
        Section::Declarations,
        limits.max_declarations,
        budget,
        Reader::declaration,
    )?;
    r.bounds.declarations = declarations.len();
    let expressions = r.section(
        Section::Expressions,
        limits.max_expressions,
        budget,
        Reader::expression,
    )?;
    r.bounds.expressions = expressions.len();
    let contexts = r.section(
        Section::Contexts,
        limits.max_contexts,
        budget,
        Reader::context,
    )?;
    r.bounds.contexts = contexts.len();
    let proofs = r.section(Section::Proofs, limits.max_proofs, budget, Reader::step)?;
    r.finish()?;
    if proofs.is_empty() {
        return Err(r.at().malformed("missing proof root"));
    }
    Ok(Certificate {
        declarations,
        expressions,
        contexts,
        proofs,
    })
}

struct Writer(Vec<u8>);

impl Writer {
    fn uint(&mut self, mut value: u32) {
        while value >= 128 {
            self.0.push((value as u8) | 0x80);
            value >>= 7;
        }
        self.0.push(value as u8);
    }

    fn count(&mut self, n: usize) -> Result<()> {
        self.uint(
            u32::try_from(n)
                .map_err(|_| ErrorLocation::new(Section::Header).malformed("count overflow"))?,
        );
        Ok(())
    }

    fn fields(&mut self, tag: u8, ids: &[u32]) {
        self.0.push(tag);
        for &id in ids {
            self.uint(id);
        }
    }

    fn section<T>(&mut self, records: &[T], write: fn(&mut Self, &T) -> Result<()>) -> Result<()> {
        let start = self.0.len();
        self.0.extend_from_slice(&[0; 4]);
        self.count(records.len())?;
        for (i, record) in records.iter().enumerate() {
            self.count(i)?;
            write(self, record)?;
        }
        let len = u32::try_from(self.0.len() - start - 4)
            .map_err(|_| ErrorLocation::new(Section::Header).malformed("section overflow"))?;
        self.0[start..start + 4].copy_from_slice(&len.to_le_bytes());
        Ok(())
    }

    fn sort(&mut self, sort: Sort) {
        match sort {
            Sort::Bool => self.0.push(0),
            Sort::Bv(w) => self.fields(1, &[w.get().into()]),
            Sort::Array { index, value } => {
                self.fields(2, &[index.get().into(), value.get().into()])
            }
        }
    }

    fn declaration(&mut self, d: &Declaration) -> Result<()> {
        self.0.push(match d.ownership {
            Ownership::ImmutableFormal => 0,
            Ownership::Mutable => 1,
            Ownership::Local => 2,
            Ownership::Witness => 3,
            Ownership::Auxiliary => 4,
        });
        self.sort(d.sort);
        self.count(d.name.len())?;
        self.0.extend_from_slice(d.name.as_bytes());
        Ok(())
    }

    fn expression(&mut self, e: &Expr) -> Result<()> {
        use Op::*;
        self.sort(e.sort);
        self.0.push(match e.op {
            Bool(false) => 0,
            Bool(true) => 1,
            Bits(_) => 2,
            Var(_) => 3,
            Not => 4,
            And => 5,
            Or => 6,
            Xor => 7,
            Implies => 8,
            Eq => 9,
            Ite => 10,
            BvNot => 11,
            Neg => 12,
            BvAnd => 13,
            BvOr => 14,
            BvXor => 15,
            Add => 16,
            Sub => 17,
            Mul => 18,
            Udiv => 19,
            Urem => 20,
            Sdiv => 21,
            Srem => 22,
            Shl => 23,
            Lshr => 24,
            Ashr => 25,
            Ult => 26,
            Ule => 27,
            Slt => 28,
            Sle => 29,
            Concat => 30,
            Extract { .. } => 31,
            ZeroExtend(_) => 32,
            SignExtend(_) => 33,
            Select => 34,
            Store => 35,
            ConstArray => 36,
        });
        match &e.op {
            Bits(bits) => {
                if e.sort != Sort::Bv(bits.width()) {
                    return Err(ErrorLocation::new(Section::Expressions)
                        .malformed("literal width mismatch"));
                }
                self.0.extend_from_slice(bits.little_endian());
            }
            Var(d) => self.uint(d.0),
            Extract { high, low } => {
                self.uint((*high).into());
                self.uint((*low).into());
            }
            ZeroExtend(k) | SignExtend(k) => self.uint((*k).into()),
            Bool(_) | Not | And | Or | Xor | Implies | Eq | Ite | BvNot | Neg | BvAnd | BvOr
            | BvXor | Add | Sub | Mul | Udiv | Urem | Sdiv | Srem | Shl | Lshr | Ashr | Ult
            | Ule | Slt | Sle | Concat | Select | Store | ConstArray => {}
        }
        self.count(e.args.len())?;
        for arg in &e.args {
            self.uint(arg.0);
        }
        Ok(())
    }

    fn context(&mut self, c: &ContextNode) -> Result<()> {
        use ContextNode::*;
        match *c {
            Root => self.0.push(0),
            Assume {
                parent,
                proposition,
            } => self.fields(1, &[parent.0, proposition.0]),
            Introduce {
                parent,
                declaration,
            } => self.fields(2, &[parent.0, declaration.0]),
            Derived {
                parent,
                proposition,
                proof,
            } => self.fields(3, &[parent.0, proposition.0, proof.0]),
            OpenWitness {
                parent,
                declaration,
                theorem,
            } => self.fields(4, &[parent.0, declaration.0, theorem.0]),
        }
        Ok(())
    }

    fn step(&mut self, p: &ProofNode) -> Result<()> {
        use Judgment::*;
        use Rule::*;
        match &p.conclusion {
            TermEq { ctx, lhs, rhs } => self.fields(0, &[ctx.0, lhs.0, rhs.0]),
            CondEq {
                ctx,
                guard,
                lhs,
                rhs,
            } => self.fields(1, &[ctx.0, guard.0, lhs.0, rhs.0]),
            Implies {
                ctx,
                premise,
                conclusion,
            } => self.fields(2, &[ctx.0, premise.0, conclusion.0]),
            DefExt { from, to, fresh } => self.fields(3, &[from.0, to.0, fresh.0]),
            ProjExt {
                from,
                to,
                preserved,
            } => {
                self.fields(4, &[from.0, to.0]);
                self.count(preserved.len())?;
                for d in preserved {
                    self.uint(d.0);
                }
            }
            SatPreserving { from, to } => self.fields(5, &[from.0, to.0]),
            Refutation { formula } => self.fields(6, &[formula.0]),
        }
        match &p.rule {
            Assumption(c) => self.fields(0, &[c.0]),
            Weaken(x) => self.fields(1, &[x.0]),
            Refl => self.0.push(2),
            Sym(x) => self.fields(3, &[x.0]),
            Trans(x, y) => self.fields(4, &[x.0, y.0]),
            Congruence(ids) => {
                self.0.push(5);
                self.count(ids.len())?;
                for id in ids {
                    self.uint(id.0);
                }
            }
            AndIntro(x, y) => self.fields(6, &[x.0, y.0]),
            AndElim(x) => self.fields(7, &[x.0]),
            ImpIntro(x) => self.fields(8, &[x.0]),
            ImpElim(x, y) => self.fields(9, &[x.0, y.0]),
            CondIntro(x) => self.fields(10, &[x.0]),
            CondElim(x, y) => self.fields(11, &[x.0, y.0]),
            Cases(x, y) => self.fields(12, &[x.0, y.0]),
            Instantiate { proof, bindings } => {
                self.fields(13, &[proof.0]);
                self.count(bindings.len())?;
                for (d, e) in bindings {
                    self.uint(d.0);
                    self.uint(e.0);
                }
            }
            ReadOverWrite(x) => self.fields(14, &[x.0]),
            CloseWitness(x) => self.fields(15, &[x.0]),
            Define => self.0.push(16),
            Project => self.0.push(17),
            Reduce(x) => self.fields(18, &[x.0]),
            Compose(x, y) => self.fields(19, &[x.0, y.0]),
            RefuteFalse => self.0.push(20),
            Contradiction(x) => self.fields(21, &[x.0]),
            Refute(x, y) => self.fields(22, &[x.0, y.0]),
            Affine(proof) => {
                self.0.push(23);
                self.affine(proof)?;
            }
            Algebraic(proof) => {
                self.0.push(24);
                self.algebraic(proof)?;
            }
            Array(rule) => {
                self.0.push(25);
                self.array_rule(rule)?;
            }
            BooleanRefutation(proof) => {
                self.0.push(26);
                self.boolean_refutation(proof)?;
            }
            Fold => self.0.push(30),
            Substitute(pairs) => {
                self.0.push(32);
                self.count(pairs.len())?;
                for &(x, y, proof) in pairs {
                    self.uint(x.0);
                    self.uint(y.0);
                    self.0.push(u8::from(proof.is_some()));
                    if let Some(p) = proof {
                        self.uint(p.0)
                    }
                }
            }
            Discharge(p) => {
                self.0.push(34);
                self.uint(p.0);
            }
            ByRefutation(p) => {
                self.0.push(33);
                self.uint(p.0);
            }
            Conjuncts(ids) => {
                self.0.push(31);
                self.count(ids.len())?;
                for id in ids {
                    self.uint(id.0);
                }
            }
            WeakenConjuncts(indices) => {
                self.0.push(27);
                self.count(indices.len())?;
                for &i in indices {
                    self.uint(i);
                }
            }
            CompleteCover(parts) => {
                self.0.push(28);
                self.count(parts.len())?;
                for part in parts {
                    for ids in [&part.premises, &part.violations] {
                        self.count(ids.len())?;
                        for &id in ids {
                            self.uint(id);
                        }
                    }
                    self.uint(part.proof.0);
                }
            }
            Slr1 {
                split_top_and,
                bytes,
            } => {
                self.0.extend_from_slice(&[29, u8::from(*split_top_and)]);
                self.count(bytes.len())?;
                self.0.extend_from_slice(bytes);
            }
        }
        Ok(())
    }
}

/// Serialize a producer's raw tables. This is not a validity check.
pub fn encode(certificate: &Certificate) -> Result<Vec<u8>> {
    let mut w = Writer(Vec::new());
    w.0.extend_from_slice(MAGIC);
    w.0.extend_from_slice(&VERSION.to_le_bytes());
    w.0.extend_from_slice(&CORE_PROFILE.to_le_bytes());
    w.0.extend_from_slice(&[0; 4]);
    w.section(&certificate.declarations, Writer::declaration)?;
    w.section(&certificate.expressions, Writer::expression)?;
    w.section(&certificate.contexts, Writer::context)?;
    w.section(&certificate.proofs, Writer::step)?;
    Ok(w.0)
}
