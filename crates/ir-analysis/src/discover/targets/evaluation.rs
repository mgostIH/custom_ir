use super::{*, covers::{dense_cover_exceeds_cap, enumerate, enumerate_matching}};
use crate::value::transfer_into;

struct Product<'a> {
    inst: &'a Inst,
    result: usize,
    bound: Option<AbsVal>,
    range: Option<(u64, u64)>,
    tuple: [AbsVal; 3],
}

impl<'f> Query<'_, 'f, '_> {
    pub(super) fn eval(&mut self, operand: &Operand, depth: usize, projection: Projection, scope: Scope<'_, 'f>) -> Rc<Values> {
        self.eval_bounded(operand, depth, projection, scope, Constraint::default())
    }

    fn eval_bounded(
        &mut self, operand: &Operand, depth: usize, projection: Projection, scope: Scope<'_, 'f>, constraint: Constraint<'f>,
    ) -> Rc<Values> {
        let Constraint { bound, distinct } = constraint;
        match operand {
            Operand::Imm(bits) if bits.width().bits() <= 64 => {
                let value = bits.low_u64();
                Rc::new(if bound.is_none_or(|bound| bound.contains(value)) {
                    Values::singleton(value)
                } else {
                    Values { exhaustive: true, ..Values::default() }
                })
            }
            Operand::Imm(_) => Rc::new(Values::default()),
            Operand::Value(id) => {
                if depth >= MAX_DEPTH {
                    return Rc::new(Values { depth_limited: true, ..Values::limited() });
                }
                let key = (scope.key, *id, projection);
                let cacheable = bound.is_none() && distinct.is_none();
                if cacheable && let Some(value) = self.memo.get(&key) { return Rc::clone(value); }
                if !self.spend() { return Rc::new(Values::limited()); }
                let values = self.project(operand, *id, depth, projection, scope, constraint);
                if cacheable && !values.truncated {
                    self.memo.insert(key, Rc::clone(&values));
                }
                values
            }
        }
    }

    fn project(
        &mut self, operand: &Operand, id: ValueId, depth: usize, projection: Projection, scope: Scope<'_, 'f>,
        constraint: Constraint<'f>,
    ) -> Rc<Values> {
        let Constraint { bound, distinct } = constraint;
        let prior = self.facts.operand(scope.block, operand);
        let fact = match (prior, bound) {
            (Some(prior), Some(bound)) => match prior.intersect(bound) {
                Some(fact) => Some(fact),
                None => return Rc::new(Values { exhaustive: true, ..Values::default() }),
            },
            (prior, bound) => prior.or(bound),
        };
        let definition = self.defs.values[&id];
        let selected = match scope.binding(id, definition.param) {
            Some(Choice::Value(_, value)) => Some(Rc::new(Values::singleton(value))),
            Some(Choice::Incoming(_, incoming)) => {
                let (_, index) = definition.param.expect("incoming binding is for a block parameter");
                // A backedge evaluates its arguments in the previous execution.
                // No destination assumptions may follow it to the predecessor.
                let frame = incoming.condition.map(|(id, bit)| Assumption { choice: Choice::Value(id, bit), prior: None });
                let pred = Scope {
                    block: incoming.from, key: ScopeKey::Edge(incoming.from, incoming.index),
                    assumptions: frame.as_ref(), evidence: Backed,
                };
                // Only the argument's result is constrained; its inputs use
                // predecessor facts and constraints implied by the producer.
                let constraint = Constraint { bound: nontrivial(fact), distinct };
                return self.eval_bounded(&incoming.edge.args[index], depth + 1, projection, pred, constraint);
            }
            _ => None,
        };
        if let Some(selected) = selected {
            return if let Some(fact) = fact && selected.values.iter().any(|&(_, value)| !fact.contains(value)) {
                let mut filtered = Values { exhaustive: true, ..Values::default() };
                filtered.merge_status(&selected);
                filtered.values.extend(selected.values.iter().copied().filter(|&(_, value)| fact.contains(value)));
                Rc::new(filtered)
            } else {
                selected
            };
        }
        if let Some((lo, hi)) = prior.and_then(AbsVal::unsigned) && lo == hi {
            return Rc::new(Values::singleton(lo));
        }
        let mut computed = match definition.producer {
            Some((inst, result)) => {
                if let Op::ReadMem(access) = inst.op && access.width.bits() <= 64 {
                    self.load(inst, access, depth + 1, scope)
                } else if matches!(inst.op, Op::ZExt(width) if width.bits() <= 64) {
                    // Candidate words store unsigned values, so widening
                    // changes their type, not their value or evidence.
                    // Do not pay a second enumeration for the same words.
                    let bound = if let Some(bound) = nontrivial(fact) {
                        let Some(input) = self.input_bound(inst, result, 0, bound, scope) else {
                            return Rc::new(Values { exhaustive: true, ..Values::default() });
                        };
                        nontrivial(Some(input))
                    } else {
                        None
                    };
                    self.eval_bounded(&inst.args[0], depth + 1, projection, scope, Constraint { bound, distinct: None })
                } else {
                    Rc::new(self.produce(inst, result, depth + 1, projection, scope, Constraint { bound: fact, distinct }))
                }
            }
            None => Rc::new(Values::default()),
        };
        // A cap on whole words need not limit a pure slice. Use the
        // result fact in this scope, but keep unresolved loads and hard limits.
        let sliced = if !computed.exhaustive && computed.can_fallback_to_slice(false)
            && self.budget != 0 && let (Some(fact), Some(slice)) = (fact, distinct)
        {
            let sliced = self.enumerate_slice(fact, slice);
            if sliced.exhaustive { return Rc::new(sliced); }
            Some(sliced)
        } else {
            None
        };
        if computed.exhaustive || computed.depends_on_memory || computed.truncated {
            // A narrow interval alone is not evidence that every value occurs in
            // a table. Prefer the actual checked projection, intersected with the
            // use-site constraint. A missing table cell never supplies a value.
            // A guarded selector can come from mutable memory. A finite address
            // superset is still sufficient: every possible cell must then be
            // supplied by the immutable image. Do not invent missing target words.
            if projection == Projection::LoadAddress
                && !computed.exhaustive
                && let Some(fact) = fact
            {
                // This enumeration is used only if it completes. Don't walk
                // a dense interval already known to exceed the cell cap.
                let mut bounded = if dense_cover_exceeds_cap(fact) {
                    Values::limited()
                } else {
                    enumerate(fact, &mut self.budget)
                };
                if bounded.exhaustive {
                    bounded.approximated = true;
                    bounded.depends_on_memory |= computed.depends_on_memory;
                    bounded.depth_limited |= computed.depth_limited;
                    for candidate in &mut bounded.values {
                        if computed.values.binary_search(candidate).is_err() { candidate.0 = Speculative; }
                    }
                    bounded.values.sort_unstable();
                    return Rc::new(bounded);
                }
                if bounded.truncated { Rc::make_mut(&mut computed).truncated = true; }
            }
            if let Some(fact) = fact && computed.values.iter().any(|&(_, v)| !fact.contains(v)) {
                Rc::make_mut(&mut computed).values.retain(|&(_, v)| fact.contains(v));
            }
            return computed;
        }
        if let Some(fact) = fact {
            let bounded = sliced.unwrap_or_else(|| enumerate(fact, &mut self.budget));
            if bounded.exhaustive || computed.values.is_empty() {
                return Rc::new(bounded);
            }
            let partial = Rc::make_mut(&mut computed);
            partial.merge_status(&bounded);
            partial.values.retain(|&(_, v)| fact.contains(v));
        }
        computed
    }

    fn produce(
        &mut self, inst: &'f Inst, result: usize, depth: usize, projection: Projection, scope: Scope<'_, 'f>,
        constraint: Constraint<'f>,
    ) -> Values {
        let bound = nontrivial(constraint.bound);
        match inst.op {
            Op::Select => self.select(&inst.args, depth, projection, scope, bound),
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
            | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) => {
                let distinct = if let Op::Extract { lo, .. } = inst.op {
                    Some(lo)
                } else {
                    matches!(inst.op, Op::Trunc(_)).then_some(0)
                }.filter(|_| self.defs.width(&inst.args[0]).bits() <= 64).map(|lo| Slice {
                    inst, lo, bound: bound.unwrap_or_else(|| AbsVal::top(inst.results[result].width)),
                });
                let mut inputs = [None, None, None];
                let mut out = Values { exhaustive: true, ..Values::default() };
                for (index, (slot, arg)) in inputs.iter_mut().zip(&inst.args).enumerate() {
                    let input_bound = if let Some(bound) = bound {
                        let Some(input) = self.input_bound(inst, result, index, bound, scope) else {
                            return out;
                        };
                        nontrivial(Some(input))
                    } else {
                        None
                    };
                    let constraint = Constraint { bound: input_bound, distinct };
                    let candidates = self.eval_bounded(arg, depth, projection, scope, constraint);
                    out.merge_status(&candidates);
                    *slot = Some(candidates);
                }
                if let Some(slice) = distinct {
                    let mask = u64::MAX >> (64 - slice.bound.width().bits());
                    let mut values = BTreeSet::new();
                    if let Some(input) = &inputs[0] {
                        for &(evidence, word) in &input.values {
                            let value = (word >> slice.lo) & mask;
                            if slice.bound.contains(value) {
                                let _ = insert_ranked(&mut values, (evidence, value));
                            }
                        }
                    }
                    // This is a bounded pass over words already recovered, not
                    // a transfer for each tuple. Charge the distinct results.
                    self.budget = self.budget.saturating_sub(values.len());
                    out.values.extend(values);
                    return out;
                }
                let inputs = &inputs[..inst.args.len()];
                if inputs.iter().all(|arg| arg.as_ref().is_some_and(|v| !v.values.is_empty())) {
                    let product_work = || {
                        // Each recursive entry costs one unit, including the root.
                        let (_, work) = inputs.iter().flatten().fold((1_usize, 1_usize), |(prefix, work), arg| {
                            let prefix = prefix.saturating_mul(arg.values.len());
                            (prefix, work.saturating_add(prefix))
                        });
                        work
                    };
                    // Use the fuel left after evaluating operands: keep exact
                    // products that fit, and use a finite cover that fits if they don't.
                    if let Some((fact, slice)) = constraint.bound.zip(constraint.distinct)
                        && let Some((lo, hi)) = slice.bound.unsigned()
                        && hi - lo < MAX_CELLS.min(self.budget) as u64
                        && out.can_fallback_to_slice(product_work() > self.budget)
                    {
                        return self.enumerate_slice(fact, slice);
                    }
                    // This product cannot reach the cell cap. If its tuple
                    // walk cannot finish, leave work for the finite address fact.
                    if projection == Projection::LoadAddress
                        && product_work() > self.budget
                        && (bound.and_then(AbsVal::unsigned).is_some_and(|(lo, hi)| {
                            hi - lo < (MAX_CELLS - 1).min(self.budget) as u64
                        }) || constraint.distinct.is_some() && {
                            // Even when the global fact is wide, the retained
                            // inputs can bound this partial product below the cap.
                            let mut envelopes = [AbsVal::top(Width::B1); 3];
                            for ((envelope, values), arg) in envelopes.iter_mut().zip(inputs.iter().flatten()).zip(&inst.args) {
                                let (lo, hi) = values.values.iter().fold((u64::MAX, 0), |(lo, hi), &(_, v)| {
                                    (lo.min(v), hi.max(v))
                                });
                                let top = AbsVal::top(self.defs.width(arg));
                                *envelope = top.restrict_unsigned(lo, hi).unwrap_or(top);
                            }
                            transfer_into(&inst.op, &envelopes[..inputs.len()], &inst.results, &mut self.results);
                            self.results[result].unsigned().is_some_and(|(lo, hi)| hi - lo < (MAX_CELLS - 1) as u64)
                        })
                    {
                        return Values { exhaustive: false, truncated: true, ..out };
                    }
                    let range = bound.unwrap_or_else(|| AbsVal::top(inst.results[result].width)).unsigned();
                    let mut product = Product { inst, result, bound, range, tuple: [AbsVal::top(Width::B1); 3] };
                    let mut values = BTreeSet::new();
                    self.product(inputs, &mut product, Backed, &mut out, &mut values);
                    out.values.extend(values);
                }
                out
            }
            Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..)
            | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_)
            | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => Values::default(),
        }
    }

    fn load(
        &mut self, inst: &Inst, access: Access, depth: usize, scope: Scope<'_, 'f>,
    ) -> Rc<Values> {
        let key = (scope.key, inst.results[0].id);
        if let Some(raw) = self.loads.get(&key) { return Rc::clone(raw); }

        // If the load's own ValueAnalysis address interval cannot overlap any
        // readable immutable range (or the section policy already gave this load
        // an empty range), skip evaluating its address arithmetic so complex RAM
        // indexing (e.g. `base + 40 * id`) never burns the switch-table budget.
        // Do not short-circuit on `self.sections.incomplete` alone: an unbounded
        // stack/register load (e.g. `ret`) previously yielded `missing_memory: false`.
        let bytes = u64::from(access.width.bits() / 8);
        let section_empty = self.sections.loads.get(&key.1).is_some_and(|&(lo, hi)| {
            lo.checked_add(bytes).is_none_or(|end| end > hi)
        });
        let disjoint_from_rom = bytes > 0 && (section_empty
            || self.facts.operand(scope.block, &inst.args[0])
                .and_then(AbsVal::unsigned)
                .is_some_and(|(lo, hi)| {
                    hi.checked_add(bytes - 1).is_some_and(|hi_end| {
                        self.image.ranges().iter().all(|&(base, span)| {
                            base.checked_add(span.len() as u64)
                                .is_some_and(|end| hi_end < base || lo >= end)
                        })
                    })
                }));
        if disjoint_from_rom {
            let miss = Rc::new(Values {
                exhaustive: false,
                depends_on_memory: true,
                missing_memory: true,
                ..Values::default()
            });
            return miss;
        }

        let addresses = self.eval(&inst.args[0], depth, Projection::LoadAddress, scope);
        let mut out = Values {
            exhaustive: true,
            depends_on_memory: true,
            ..Values::default()
        };
        out.merge_status(&addresses);
        let mut loaded = BTreeSet::new();
        for &(evidence, addr) in &addresses.values {
            if !self.spend() {
                out.exhaustive = false;
                out.truncated = true;
                break;
            }
            if !self.sections.allows(key.1, addr, u64::from(access.width.bits() / 8)) {
                out.exhaustive = false;
                out.missing_memory = true;
                continue;
            }
            if let Some(bits) = self.image.read(addr, access) {
                let value = bits.low_u64();
                let _ = insert_ranked(&mut loaded, (evidence, value));
            } else {
                out.exhaustive = false;
                out.missing_memory = true;
            }
        }
        out.values.extend(loaded);
        let raw = Rc::new(out);
        // Keep only complete words, before any use-site filtering.
        if raw.exhaustive { self.loads.insert(key, Rc::clone(&raw)); }
        raw
    }

    fn enumerate_slice(&mut self, input: AbsVal, slice: Slice<'f>) -> Values {
        transfer_into(&slice.inst.op, &[input], &slice.inst.results, &mut self.results);
        let Some(projected) = self.results[0].intersect(slice.bound) else {
            return Values { exhaustive: true, ..Values::default() };
        };
        let mask = (u64::MAX >> (64 - projected.width().bits())) << slice.lo;
        // Keep one input witness per distinct projected value. The projected
        // interval may span a wrap, so confirm membership against the input.
        let mut values = enumerate_matching(projected, &mut self.budget, |value| {
            let one = value << slice.lo;
            input.restrict_known_bits(mask ^ one, one).and_then(AbsVal::unsigned).map(|(lo, _)| lo)
        });
        values.values.sort_unstable();
        values
    }

    /// A sound preimage for producers whose result bounds can prune their inputs.
    #[expect(clippy::wildcard_enum_match_arm, reason = "only producers with a supported preimage constrain operands")]
    fn input_bound(&mut self, inst: &Inst, result: usize, index: usize, bound: AbsVal, scope: Scope<'_, 'f>) -> Option<AbsVal> {
        let arg = &inst.args[index];
        let width = self.defs.width(arg);
        let top = AbsVal::top(width);
        let Some((lo, hi)) = bound.unsigned() else { return Some(top) };
        if result != 0 || width.bits() > 64 || matches!(arg, Operand::Imm(_)) { return Some(top); }
        let (zero, one) = bound.known_bits()?;
        let mask = u64::MAX >> (64 - width.bits());
        match inst.op {
            Op::ZExt(_) => top.restrict_unsigned(lo, hi)?.restrict_known_bits(zero, one),
            Op::SExt(_) => {
                let (lo, hi) = bound.signed()?;
                top.restrict_signed(lo, hi)?.restrict_known_bits(zero & mask, one & mask)
            }
            Op::Trunc(_) | Op::Extract { .. } => {
                let shift = if let Op::Extract { lo, .. } = inst.op { lo } else { 0 };
                let input = top.restrict_known_bits(zero << shift, one << shift)?;
                let (first, last) = self.facts.operand(scope.block, arg).unwrap_or(top).unsigned()?;
                let field_mask = u64::MAX >> (64 - bound.width().bits());
                let tail_mask = (1u64 << shift) - 1;
                let prefix_mask = !((field_mask << shift) | tail_mask);
                let prefix = first & prefix_mask;
                if last & prefix_mask == prefix {
                    input.restrict_unsigned(prefix | (lo << shift), prefix | (hi << shift) | tail_mask)
                } else {
                    Some(input)
                }
            }
            Op::Binary(Binary::Add | Binary::Sub) | Op::Adc | Op::Sbb if index < 2 => {
                if inst.args.len() == 3 && immediate(&inst.args[2]) != Some(0) { return Some(top); }
                let Some(literal) = immediate(&inst.args[1 - index]) else { return Some(top) };
                let literal = AbsVal::constant(width, literal);
                let (op, args) = if matches!(inst.op, Op::Binary(Binary::Add) | Op::Adc) {
                    (Binary::Sub, [bound, literal])
                } else if index == 0 {
                    (Binary::Add, [bound, literal])
                } else {
                    (Binary::Sub, [literal, bound])
                };
                transfer_into(&Op::Binary(op), &args, &inst.results[..1], &mut self.results);
                Some(self.results[0])
            }
            _ => Some(top),
        }
    }

    fn select(
        &mut self, args: &[Operand], depth: usize, projection: Projection, scope: Scope<'_, 'f>,
        bound: Option<AbsVal>,
    ) -> Values {
        let condition = self.eval(&args[0], depth, Projection::Target, scope);
        let mut out = Values { exhaustive: true, ..Values::default() };
        out.merge_status(&condition);
        let mut values = BTreeSet::new();
        for (predicate, bit) in condition.cases(true) {
            let arm = self.eval_bounded(&args[if bit == 0 { 2 } else { 1 }], depth, projection, scope,
                Constraint { bound, distinct: None });
            out.merge_status(&arm);
            for &(evidence, value) in &arm.values {
                if !self.spend() {
                    out.truncated = true;
                    out.exhaustive = false;
                    break;
                }
                if !matches!(insert_ranked(&mut values, (predicate.max(evidence), value)), Retention::Kept) {
                    out.truncated = true;
                    out.exhaustive = false;
                }
            }
        }
        out.values.extend(values);
        out
    }

    fn product(
        &mut self,
        inputs: &[Option<Rc<Values>>],
        product: &mut Product<'_>,
        evidence: Evidence,
        out: &mut Values,
        values: &mut BTreeSet<Candidate>,
    ) {
        if !self.spend() {
            out.exhaustive = false;
            out.truncated = true;
            return;
        }
        let index = product.inst.args.len() - inputs.len();
        if let Some((slot, rest)) = inputs.split_first() {
            let width = self.defs.width(&product.inst.args[index]);
            let Some(slot) = slot else { return };
            let lower = product.range.map_or(0, |(lo, _)| lo);
            for &(support, v) in &slot.values {
                let evidence = evidence.max(support);
                // A full backed run can only improve by admitting a smaller
                // backed value. A contiguous prefix from the lower bound has none.
                if values.len() == MAX_CELLS && values.last().is_some_and(|&(rank, last)| {
                    rank == Backed && (evidence == Speculative
                        || last.checked_sub(lower) == Some((MAX_CELLS - 1) as u64))
                }) {
                    // With complete inputs, a full output domain leaves
                    // nothing for the skipped tuples to add.
                    if !out.exhaustive || product.range.is_none_or(|(lo, hi)| hi - lo != (MAX_CELLS - 1) as u64) {
                        out.exhaustive = false;
                        out.truncated = true;
                    }
                    break;
                }
                product.tuple[index] = AbsVal::constant(width, v);
                self.product(rest, product, evidence, out, values);
                if out.truncated && self.budget == 0 { break; }
            }
        } else {
            transfer_into(&product.inst.op, &product.tuple[..index], &product.inst.results, &mut self.results);
            if let Some((lo, hi)) = self.results[product.result].unsigned() && lo == hi {
                if product.bound.is_none_or(|bound| bound.contains(lo))
                    && !matches!(insert_ranked(values, (evidence, lo)), Retention::Kept)
                {
                    out.exhaustive = false;
                    out.truncated = true;
                }
            } else {
                out.exhaustive = false;
            }
        }
    }
}

pub(super) fn projectable(op: &Op) -> bool {
    matches!(op, Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
        | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_))
}

fn nontrivial(fact: Option<AbsVal>) -> Option<AbsVal> {
    fact.filter(|&fact| fact != AbsVal::top(fact.width()))
}
