//! Reconstruct the original instruction in the checked core. The local DAG is
//! a suffix of the supplied arena; references below `start` are exact operands,
//! not pattern variables. A producer may share subterms, but not change them.
use super::{Access, Coverage, Operation, Slice};
use crate::error::{ErrorLocation, Result};
use crate::{CheckedBitVector, CheckerBudget, Expr, ExprId, Op, Section, Sort, TypedDag};
use std::num::NonZeroU16;

fn bv(width: u16) -> Sort {
    Sort::Bv(NonZeroU16::new(width).expect("nonzero operation width"))
}

pub(super) fn carry_width(width: u16, at: ErrorLocation) -> Result<u16> {
    width
        .checked_add(1)
        .ok_or_else(|| at.invalid("carry width overflow"))
}

pub(super) fn ram_sort() -> Sort {
    Sort::Array {
        index: NonZeroU16::new(64).expect("index"),
        value: NonZeroU16::new(8).expect("byte"),
    }
}

/// The transfer result is the loaded word or the new RAM. Safety is a
/// separate proposition: never an antecedent of the value equation.
#[derive(Debug)]
pub struct Expansion {
    pub nodes: Vec<Expr>,
    pub results: Vec<ExprId>,
    pub safe: Option<ExprId>,
}

impl Expansion {
    pub fn scalar(
        dag: &TypedDag<'_>,
        op: Operation,
        args: &[ExprId],
        budget: &mut CheckerBudget,
    ) -> Result<Self> {
        Builder::new(dag.nodes, budget, ErrorLocation::new(Section::Statement)).scalar(op, args)
    }

    /// The entry obligation for a nonliteral layout. No transfer, address
    /// permissions, phase facts or memory contents enter this proposition.
    pub fn layout(
        dag: &TypedDag<'_>,
        slices: &[Slice],
        budget: &mut CheckerBudget,
    ) -> Result<Self> {
        Builder::new(dag.nodes, budget, ErrorLocation::new(Section::Statement)).layout(slices)
    }

    pub fn transfer(
        dag: &TypedDag<'_>,
        access: Access,
        ram: ExprId,
        args: &[ExprId],
        slices: &[Slice],
        coverage: Coverage,
        budget: &mut CheckerBudget,
    ) -> Result<Self> {
        Builder::new(dag.nodes, budget, ErrorLocation::new(Section::Statement))
            .transfer(access, ram, args, slices, coverage)
    }

    pub(crate) fn check(
        &self,
        k: &mut crate::theorem_v2::Kernel<'_>,
        results: &[ExprId],
        safe: Option<ExprId>,
    ) -> Result<()> {
        if results.len() != self.results.len() || safe.is_some() != self.safe.is_some() {
            return Err(k.at.invalid("wrong expansion arity"));
        }
        let start = k.core.expressions.len();
        let mut images = k.budget.filled(self.nodes.len(), None, k.at)?;
        let bind = |images: &mut [Option<ExprId>], x: ExprId, y: ExprId| -> Result<()> {
            if let Some(i) = (x.0 as usize).checked_sub(start) {
                if images[i].replace(y).is_some_and(|old| old != y) {
                    return Err(k.at.invalid("inconsistent expansion image"));
                }
            } else if x != y {
                return Err(k.at.invalid("changed original operand or RAM snapshot"));
            }
            Ok(())
        };
        for (&x, &y) in self
            .results
            .iter()
            .zip(results)
            .chain(self.safe.iter().zip(&safe))
        {
            bind(&mut images, x, y)?;
        }
        for (i, expected) in self.nodes.iter().enumerate().rev() {
            let Some(id) = images[i] else { continue };
            let actual = k.expr(id)?;
            k.budget.charge(1 + expected.args.len(), k.at)?;
            if expected.sort != actual.sort
                || expected.op != actual.op
                || expected.args.len() != actual.args.len()
            {
                return Err(k.at.invalid("wrong machine expansion"));
            }
            for (&x, &y) in expected.args.iter().zip(&actual.args) {
                bind(&mut images, x, y)?;
            }
        }
        Ok(())
    }
}

/// Construct the exact proof DAG suffix for a checked symbolic obligation.
pub struct Builder<'a> {
    prefix: &'a [Expr],
    nodes: Vec<Expr>,
    budget: &'a mut CheckerBudget,
    at: ErrorLocation,
}

impl<'a> Builder<'a> {
    pub fn for_dag(dag: &TypedDag<'a>, budget: &'a mut CheckerBudget) -> Self {
        Self::new(dag.nodes, budget, ErrorLocation::new(Section::Statement))
    }

    /// Proposers may construct an expansion over an unfinished prefix. This
    /// is syntax construction only; verification checks the complete DAG.
    pub fn new(prefix: &'a [Expr], budget: &'a mut CheckerBudget, at: ErrorLocation) -> Self {
        Self {
            prefix,
            nodes: Vec::new(),
            budget,
            at,
        }
    }

    fn sort(&self, id: ExprId) -> Result<Sort> {
        self.prefix
            .get(id.0 as usize)
            .map(|e| e.sort)
            .ok_or_else(|| self.at.invalid("unknown machine operand"))
    }

    fn width(&self, id: ExprId) -> Result<u16> {
        match self.sort(id)? {
            Sort::Bv(w) => Ok(w.get()),
            Sort::Bool | Sort::Array { .. } => Err(self.at.invalid("expected word operand")),
        }
    }

    fn emit(&mut self, sort: Sort, op: Op, args: &[ExprId]) -> Result<ExprId> {
        let id = self
            .prefix
            .len()
            .checked_add(self.nodes.len())
            .and_then(|n| u32::try_from(n).ok())
            .ok_or_else(|| self.at.exceeded("expansion ID"))?;
        if self.nodes.len() >= self.budget.limits.max_expressions {
            return Err(self.at.exceeded("expansion size"));
        }
        sort.check_width(self.budget.limits.max_width, self.at)?;
        self.budget.charge(1 + args.len(), self.at)?;
        let mut children = self.budget.reserve(args.len(), self.at)?;
        children.extend_from_slice(args);
        self.budget.push(
            &mut self.nodes,
            Expr {
                sort,
                op,
                args: children,
            },
            self.at,
        )?;
        Ok(ExprId(id))
    }

    fn finish(self, results: &[ExprId], safe: Option<ExprId>) -> Result<Expansion> {
        let mut out = self.budget.reserve(results.len(), self.at)?;
        out.extend_from_slice(results);
        Ok(Expansion {
            nodes: self.nodes,
            results: out,
            safe,
        })
    }

    // Only metadata (lane offsets, bit indices, masks, and 0/1) uses u64.
    fn number(&mut self, width: u16, value: u64) -> Result<ExprId> {
        let mut bytes = self
            .budget
            .filled(usize::from(width).div_ceil(8), 0u8, self.at)?;
        let n = bytes.len().min(8);
        bytes[..n].copy_from_slice(&value.to_le_bytes()[..n]);
        let bits = CheckedBitVector::new(NonZeroU16::new(width).expect("word"), bytes)?;
        self.emit(bv(width), Op::Bits(bits), &[])
    }

    fn extract(&mut self, a: ExprId, low: u16, width: u16) -> Result<ExprId> {
        self.emit(
            bv(width),
            Op::Extract {
                high: low + (width - 1),
                low,
            },
            &[a],
        )
    }

    fn zext(&mut self, a: ExprId, width: u16, target: u16) -> Result<ExprId> {
        self.emit(bv(target), Op::ZeroExtend(target - width), &[a])
    }

    fn eq(&mut self, a: ExprId, b: ExprId) -> Result<ExprId> {
        self.emit(Sort::Bool, Op::Eq, &[a, b])
    }

    fn flag(&mut self, prop: ExprId) -> Result<ExprId> {
        let one = self.number(1, 1)?;
        let zero = self.number(1, 0)?;
        self.emit(bv(1), Op::Ite, &[prop, one, zero])
    }

    fn pack(&mut self, parts: &[ExprId], width: u16) -> Result<ExprId> {
        let mut out = parts[0];
        let mut bits = width;
        for &low in &parts[1..] {
            bits += width;
            out = self.emit(bv(bits), Op::Concat, &[out, low])?;
        }
        Ok(out)
    }

    pub fn scalar(mut self, op: Operation, args: &[ExprId]) -> Result<Expansion> {
        use Operation::*;
        let invalid = || {
            ErrorLocation::new(Section::Statement)
                .invalid("unsupported machine opcode or operand widths")
        };
        let w = self.width(*args.first().ok_or_else(invalid)?)?;
        let value = match (op, args) {
            (AddCarry | SubBorrow, &[a, b, c]) if self.width(b)? == w && self.width(c)? == 1 => {
                let wide = carry_width(w, self.at)?;
                let x = self.zext(a, w, wide)?;
                let y = self.zext(b, w, wide)?;
                let ci = self.zext(c, 1, wide)?;
                let arithmetic = if op == AddCarry { Op::Add } else { Op::Sub };
                let first = self.emit(bv(wide), arithmetic.clone(), &[x, y])?;
                let total = self.emit(bv(wide), arithmetic, &[first, ci])?;
                let value = self.extract(total, 0, w)?;
                let carry = self.extract(total, w, 1)?;
                let sa = self.extract(a, w - 1, 1)?;
                let sb = self.extract(b, w - 1, 1)?;
                let sr = self.extract(value, w - 1, 1)?;
                let equal = self.eq(sa, sb)?;
                let related = if op == SubBorrow {
                    self.emit(Sort::Bool, Op::Not, &[equal])?
                } else {
                    equal
                };
                let unchanged = self.eq(sr, sa)?;
                let flipped = self.emit(Sort::Bool, Op::Not, &[unchanged])?;
                let overflow = self.emit(Sort::Bool, Op::And, &[related, flipped])?;
                let overflow = self.flag(overflow)?;
                return self.finish(&[value, carry, overflow], None);
            }
            (NotEqual, &[a, b]) if self.width(b)? == w => {
                let equal = self.eq(a, b)?;
                let ne = self.emit(Sort::Bool, Op::Not, &[equal])?;
                self.flag(ne)?
            }
            (Select, &[c, a, b]) if w == 1 && self.width(a)? == self.width(b)? => {
                let one = self.number(1, 1)?;
                let condition = self.eq(c, one)?;
                self.emit(self.sort(a)?, Op::Ite, &[condition, a, b])?
            }
            (TrailingZeros, &[a]) => {
                // Start with the zero-input result. Visiting high to low
                // leaves precisely the index of the least significant set bit.
                let mut out = self.number(w, u64::from(w))?;
                let one = self.number(1, 1)?;
                for i in (0..w).rev() {
                    let bit = self.extract(a, i, 1)?;
                    let set = self.eq(bit, one)?;
                    let n = self.number(w, u64::from(i))?;
                    out = self.emit(bv(w), Op::Ite, &[set, n, out])?;
                }
                out
            }
            (PopCount, &[a]) => {
                let mut parts = self.budget.reserve(usize::from(w), self.at)?;
                for i in 0..w {
                    let bit = self.extract(a, i, 1)?;
                    parts.push(self.zext(bit, 1, w)?);
                }
                while parts.len() > 1 {
                    for i in 0..parts.len() / 2 {
                        parts[i] = self.emit(bv(w), Op::Add, &parts[2 * i..2 * i + 2])?;
                    }
                    let n = parts.len();
                    if n % 2 == 1 {
                        parts[n / 2] = parts[n - 1];
                    }
                    parts.truncate(parts.len().div_ceil(2));
                }
                parts[0]
            }
            (ByteSelect, &[source, indices])
                if self.width(indices)? == w && w.is_multiple_of(8) =>
            {
                // An eight-bit index reaches at most bit 2047. Shifting a
                // widened index, not a byte, prevents 32*8 from wrapping.
                let bits = w.clamp(16, 2048);
                let selected = if w > bits {
                    self.extract(source, 0, bits)?
                } else {
                    self.zext(source, w, bits)?
                };
                let three = self.number(bits, 3)?;
                let mut lanes = self.budget.reserve(usize::from(w / 8), self.at)?;
                for i in (0..w / 8).rev() {
                    let byte = self.extract(indices, 8 * i, 8)?;
                    let index = self.zext(byte, 8, bits)?;
                    let shift = self.emit(bv(bits), Op::Shl, &[index, three])?;
                    let moved = self.emit(bv(bits), Op::Lshr, &[selected, shift])?;
                    lanes.push(self.extract(moved, 0, 8)?);
                }
                self.pack(&lanes, 8)?
            }
            (LaneMap { lane, op }, &[a, b])
                if lane != 0 && w.is_multiple_of(lane) && self.width(b)? == w =>
            {
                let mut lanes = self.budget.reserve(usize::from(w / lane), self.at)?;
                for i in (0..w / lane).rev() {
                    let x = self.extract(a, i * lane, lane)?;
                    let y = self.extract(b, i * lane, lane)?;
                    let operation = match op {
                        13 => Op::BvAnd,
                        14 => Op::BvOr,
                        15 => Op::BvXor,
                        16 => Op::Add,
                        17 => Op::Sub,
                        18 => Op::Mul,
                        19 => Op::Udiv,
                        20 => Op::Urem,
                        21 => Op::Sdiv,
                        22 => Op::Srem,
                        23 => Op::Shl,
                        24 => Op::Lshr,
                        25 => Op::Ashr,
                        31 | 32 => {
                            let width = self.number(lane, u64::from(lane))?;
                            let n = self.emit(bv(lane), Op::Urem, &[y, width])?;
                            let rest = self.emit(bv(lane), Op::Sub, &[width, n])?;
                            let (l, r) = if op == 31 { (n, rest) } else { (rest, n) };
                            let left = self.emit(bv(lane), Op::Shl, &[x, l])?;
                            let right = self.emit(bv(lane), Op::Lshr, &[x, r])?;
                            lanes.push(self.emit(bv(lane), Op::BvOr, &[left, right])?);
                            continue;
                        }
                        _ => return Err(invalid()),
                    };
                    lanes.push(self.emit(bv(lane), operation, &[x, y])?);
                }
                self.pack(&lanes, lane)?
            }
            _ => return Err(invalid()),
        };
        self.finish(&[value], None)
    }

    // Widen *before* adding. For empty ranges the endpoint is the base,
    // which must still be canonical. Bit 47 belongs to the half test.
    fn span(&mut self, base: ExprId, length: ExprId, zero: ExprId, one: ExprId) -> Result<Span> {
        let empty = self.eq(length, zero)?;
        let delta = self.emit(bv(66), Op::Sub, &[length, one])?;
        let delta = self.emit(bv(66), Op::Ite, &[empty, zero, delta])?;
        let start = self.zext(base, 64, 66)?;
        let end = self.emit(bv(66), Op::Add, &[start, delta])?;
        let upper = self.extract(end, 64, 2)?;
        let clear = self.number(2, 0)?;
        let nowrap = self.eq(upper, clear)?;
        let low = self.extract(base, 0, 48)?;
        let extended = self.emit(bv(64), Op::SignExtend(16), &[low])?;
        let canonical = self.eq(base, extended)?;
        let first = self.extract(base, 47, 17)?;
        let last = self.extract(end, 47, 17)?;
        let same = self.eq(first, last)?;
        let valid = self.emit(Sort::Bool, Op::And, &[nowrap, canonical, same])?;
        let nonempty = self.emit(Sort::Bool, Op::Not, &[empty])?;
        Ok(Span {
            start,
            end,
            valid,
            nonempty,
        })
    }

    fn slice_span(&mut self, slice: &Slice, zero: ExprId, one: ExprId) -> Result<Span> {
        let w = self.width(slice.length)?;
        if self.width(slice.base)? != 64 || !matches!(w, 64 | 65) {
            return Err(self.at.invalid("symbolic slice width"));
        }
        let len = self.zext(slice.length, w, 66)?;
        self.span(slice.base, len, zero, one)
    }

    pub fn layout(mut self, slices: &[Slice]) -> Result<Expansion> {
        let (first, rest) = slices
            .split_first()
            .ok_or_else(|| self.at.invalid("empty layout proof"))?;
        let zero = self.number(66, 0)?;
        let one = self.number(66, 1)?;
        let mut valid = self.slice_span(first, zero, one)?.valid;
        for slice in rest {
            let next = self.slice_span(slice, zero, one)?.valid;
            valid = self.emit(Sort::Bool, Op::And, &[valid, next])?;
        }
        self.finish(&[], Some(valid))
    }

    fn covered(&mut self, spans: &[Span], start: ExprId, end: ExprId) -> Result<ExprId> {
        let mut allowed = self.emit(Sort::Bool, Op::Bool(false), &[])?;
        for s in spans {
            let above = self.emit(Sort::Bool, Op::Ule, &[s.start, start])?;
            let below = self.emit(Sort::Bool, Op::Ule, &[end, s.end])?;
            let inside = self.emit(Sort::Bool, Op::And, &[s.nonempty, above, below])?;
            allowed = self.emit(Sort::Bool, Op::Or, &[allowed, inside])?;
        }
        Ok(allowed)
    }

    pub fn frame_guard(mut self, index: ExprId, slices: &[Slice]) -> Result<Expansion> {
        if self.width(index)? != 64 {
            return Err(self.at.invalid("frame index width"));
        }
        let zero = self.number(66, 0)?;
        let one = self.number(66, 1)?;
        let lane = self.zext(index, 64, 66)?;
        let mut spans = Vec::new();
        for slice in slices.iter().filter(|s| s.write) {
            let span = self.slice_span(slice, zero, one)?;
            self.budget.push(&mut spans, span, self.at)?;
        }
        let allowed = self.covered(&spans, lane, lane)?;
        let guard = self.emit(Sort::Bool, Op::Not, &[allowed])?;
        self.finish(&[], Some(guard))
    }

    pub fn footprint(mut self, inner: &[Slice], outer: &[Slice]) -> Result<Expansion> {
        let zero = self.number(66, 0)?;
        let one = self.number(66, 1)?;
        let mut valid = self.emit(Sort::Bool, Op::Bool(true), &[])?;
        for write in [false, true] {
            let applies = |s: &&Slice| if write { s.write } else { s.read };
            let mut allowed = Vec::new();
            for s in outer.iter().filter(applies) {
                let span = self.slice_span(s, zero, one)?;
                self.budget.push(&mut allowed, span, self.at)?;
            }
            for s in inner.iter().filter(applies) {
                let span = self.slice_span(s, zero, one)?;
                let cover = self.covered(&allowed, span.start, span.end)?;
                let contains = self.emit(Sort::Bool, Op::Implies, &[span.nonempty, cover])?;
                valid = self.emit(Sort::Bool, Op::And, &[valid, span.valid, contains])?;
            }
        }
        self.finish(&[], Some(valid))
    }

    fn token(&mut self, ram: ExprId, sp: ExprId) -> Result<ExprId> {
        if self.sort(ram)? != ram_sort() || self.width(sp)? != 64 {
            return Err(self.at.invalid("stack pointer or RAM sort"));
        }
        let mut bytes = [sp; 8];
        for (i, slot) in bytes.iter_mut().rev().enumerate() {
            let n = self.number(64, i as u64)?;
            let address = self.emit(bv(64), Op::Add, &[sp, n])?;
            *slot = self.emit(bv(8), Op::Select, &[ram, address])?;
        }
        self.pack(&bytes, 8)
    }

    pub fn stack(
        mut self,
        abi: &crate::call::Abi,
        sp: ExprId,
        ram: ExprId,
        slices: &[Slice],
        resume: Option<u64>,
    ) -> Result<Expansion> {
        if !abi.alignment.is_power_of_two() || abi.residue >= abi.alignment {
            return Err(self.at.invalid("stack alignment"));
        }
        let token = self.token(ram, sp)?;
        let mask = self.number(64, u64::from(abi.alignment - 1))?;
        let low = self.emit(bv(64), Op::BvAnd, &[sp, mask])?;
        let residue = self.number(64, u64::from(abi.residue))?;
        let aligned = self.eq(low, residue)?;
        let zero = self.number(66, 0)?;
        let one = self.number(66, 1)?;
        let len = self.number(66, 8)?;
        let slot = self.span(sp, len, zero, one)?;
        let last = self.number(64, u64::MAX - 8)?;
        let pop = self.emit(Sort::Bool, Op::Ule, &[sp, last])?;
        let mut reads = Vec::new();
        for slice in slices.iter().filter(|s| s.read) {
            let span = self.slice_span(slice, zero, one)?;
            self.budget.push(&mut reads, span, self.at)?;
        }
        let read = self.covered(&reads, slot.start, slot.end)?;
        let mut valid = self.emit(Sort::Bool, Op::And, &[aligned, slot.valid, pop, read])?;
        if let Some(resume) = resume {
            let pc = self.number(64, resume)?;
            let linked = self.eq(token, pc)?;
            valid = self.emit(Sort::Bool, Op::And, &[valid, linked])?;
        }
        self.finish(&[token], Some(valid))
    }

    pub fn restoration(
        mut self,
        pre: [ExprId; 2],
        post: [ExprId; 2],
        target: ExprId,
        lifted: bool,
    ) -> Result<Expansion> {
        let [sp, ram] = pre;
        let token = self.token(ram, sp)?;
        let after = self.token(post[1], sp)?;
        let intact = self.eq(token, after)?;
        let linked = self.eq(token, target)?;
        let eight = self.number(64, 8)?;
        let adjusted = self.emit(bv(64), Op::Add, &[sp, eight])?;
        let pop = self.eq(post[0], adjusted)?;
        let mut valid = self.emit(Sort::Bool, Op::And, &[intact, linked, pop])?;
        if lifted {
            let low = self.extract(target, 0, 48)?;
            let extended = self.emit(bv(64), Op::SignExtend(16), &[low])?;
            let canonical = self.eq(target, extended)?;
            valid = self.emit(Sort::Bool, Op::And, &[valid, canonical])?;
        }
        self.finish(&[], Some(valid))
    }

    pub fn stream(
        mut self,
        snapshot: ExprId,
        base: ExprId,
        length: ExprId,
        cursor: ExprId,
        count: usize,
    ) -> Result<Expansion> {
        let w = self.width(length)?;
        if !matches!(w, 64 | 65)
            || self.width(cursor)? != w
            || self.width(base)? != 64
            || self.sort(snapshot)? != ram_sort()
        {
            return Err(self.at.invalid("logical stream widths"));
        }
        let start = self.zext(cursor, w, 66)?;
        let len = self.zext(length, w, 66)?;
        let n = self.number(66, count as u64)?;
        let end = self.emit(bv(66), Op::Add, &[start, n])?;
        let safe = self.emit(Sort::Bool, Op::Ule, &[end, len])?;
        let mut results = self.budget.reserve(
            count
                .checked_add(1)
                .ok_or_else(|| self.at.exceeded("stream length"))?,
            self.at,
        )?;
        results.push(if count == 0 {
            cursor
        } else {
            self.extract(end, 0, w)?
        });
        for i in 0..count {
            let n = self.number(66, i as u64)?;
            let offset = self.emit(bv(66), Op::Add, &[start, n])?;
            let relative = self.extract(offset, 0, 64)?;
            let address = self.emit(bv(64), Op::Add, &[base, relative])?;
            results.push(self.emit(bv(8), Op::Select, &[snapshot, address])?);
        }
        self.finish(&results, Some(safe))
    }

    pub fn transfer(
        mut self,
        access: Access,
        mut ram: ExprId,
        args: &[ExprId],
        slices: &[Slice],
        coverage: Coverage,
    ) -> Result<Expansion> {
        let bytes = access.width / 8;
        if coverage == Coverage::Layout
            || !matches!(args.len(), 1 | 2)
            || self.sort(ram)? != ram_sort()
            || self.width(args[0])? != 64
            || bytes == 0
            || !access.width.is_multiple_of(8)
            || !access.align.is_power_of_two()
            || (args.len() == 2 && self.width(args[1])? != access.width)
        {
            return Err(self.at.invalid("symbolic RAM access shape"));
        }
        let address = args[0];
        let store = args.get(1).copied();
        let mask = self.number(64, u64::from(access.align - 1))?;
        let residue = self.emit(bv(64), Op::BvAnd, &[address, mask])?;
        let zero64 = self.number(64, 0)?;
        let aligned = self.eq(residue, zero64)?;
        let zero = self.number(66, 0)?;
        let one = self.number(66, 1)?;
        let length = self.number(66, u64::from(bytes))?;
        let occupied = self.span(address, length, zero, one)?;
        let mut safe = self.emit(Sort::Bool, Op::And, &[aligned, occupied.valid])?;
        let mut spans = self.budget.reserve(slices.len(), self.at)?;
        for s in slices {
            let span = self.slice_span(s, zero, one)?;
            safe = self.emit(Sort::Bool, Op::And, &[safe, span.valid])?;
            if if store.is_some() { s.write } else { s.read } {
                spans.push(span);
            }
        }
        if coverage == Coverage::Single {
            let permitted = self.covered(&spans, occupied.start, occupied.end)?;
            safe = self.emit(Sort::Bool, Op::And, &[safe, permitted])?;
        }
        let mut lanes = self.budget.reserve(
            if store.is_some() {
                0
            } else {
                usize::from(bytes)
            },
            self.at,
        )?;
        for i in 0..bytes {
            let offset = self.number(64, u64::from(i))?;
            let addr = self.emit(bv(64), Op::Add, &[address, offset])?;
            if coverage == Coverage::Union {
                let lane = self.zext(addr, 64, 66)?;
                let permitted = self.covered(&spans, lane, lane)?;
                safe = self.emit(Sort::Bool, Op::And, &[safe, permitted])?;
            }
            if let Some(x) = store {
                let index = if access.big_endian { bytes - 1 - i } else { i };
                let byte = self.extract(x, 8 * index, 8)?;
                ram = self.emit(ram_sort(), Op::Store, &[ram, addr, byte])?;
            } else {
                lanes.push(self.emit(bv(8), Op::Select, &[ram, addr])?);
            }
        }
        let value = if store.is_some() {
            ram
        } else {
            if !access.big_endian {
                lanes.reverse();
            }
            self.pack(&lanes, 8)?
        };
        self.finish(&[value], Some(safe))
    }
}

struct Span {
    start: ExprId,
    end: ExprId,
    valid: ExprId,
    nonempty: ExprId,
}
