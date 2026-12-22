use super::*;
use ast::Term as ExitTerm;

#[derive(Clone)]
struct Cursor {
    block: BlockId,
    next: usize,
    seen: BTreeSet<BlockId>,
    locals: BTreeMap<ValueId, Term>,
    state: State,
}
impl Cursor {
    fn enter(&mut self, s: &mut Terms, f: &Function, e: &Edge) -> Result<(), Refusal> {
        let values = e
            .args
            .iter()
            .map(|a| operand(s, &self.locals, a))
            .collect::<Result<Vec<_>, _>>()?;
        self.locals.extend(
            f.blocks[e.block.0 as usize]
                .params
                .iter()
                .map(|p| p.id)
                .zip(values),
        );
        self.block = e.block;
        self.next = 0;
        Ok(())
    }
}
impl Engine<'_> {
    pub fn run(
        &mut self,
        at: Address,
        f: &Function,
        entry: State,
        start: BlockId,
        args: &[Term],
    ) -> Result<Vec<Outcome>, Refusal> {
        if f.params.len() != args.len()
            || f.params
                .iter()
                .zip(args)
                .any(|(p, &t)| self.s.width(t) != u32::from(p.width.bits()))
        {
            return Err(Refusal::UnsupportedOperation);
        }
        let locals = f
            .params
            .iter()
            .map(|p| p.id)
            .zip(args.iter().copied())
            .collect();
        let mut pending = vec![Cursor {
            block: start,
            next: 0,
            seen: BTreeSet::new(),
            locals,
            state: entry,
        }];
        let mut out = Vec::new();
        'path: while let Some(mut c) = pending.pop() {
            if !self.feasible(c.state.path)? {
                continue;
            }
            if c.next == 0 && !c.seen.insert(c.block) {
                return Err(Refusal::OpenControl);
            }
            let b = f
                .blocks
                .get(c.block.0 as usize)
                .ok_or(Refusal::BodyMismatch)?;
            self.spend(1 + b.insts.len())?;
            for (index, i) in b.insts.iter().enumerate().skip(c.next) {
                let site = Site::Inst(c.block, index);
                let mut arg = |k: usize| operand(&mut self.s, &c.locals, &i.args[k]);
                match &i.op {
                    Op::ReadReg(r, w) | Op::WriteReg(r, w) => {
                        let v = c.state.regs.get_mut(r).ok_or(Refusal::HostMismatch)?;
                        if self.s.width(*v) != u32::from(w.bits()) {
                            return Err(Refusal::HostMismatch);
                        }
                        if matches!(i.op, Op::ReadReg(..)) {
                            c.locals.insert(i.results[0].id, *v);
                        } else {
                            *v = operand(&mut self.s, &c.locals, &i.args[0])?;
                        }
                    }
                    Op::ReadMem(access) | Op::WriteMem(access) => {
                        let a = arg(0)?;
                        let value = if matches!(i.op, Op::WriteMem(_)) {
                            Some(arg(1)?)
                        } else {
                            None
                        };
                        let (v, observed) =
                            self.transfer(&mut c.state, *access, a, value, site, &mut out)?;
                        if !self.feasible(c.state.path)? {
                            continue 'path;
                        }
                        if let Some(v) = v {
                            c.locals.insert(i.results[0].id, v);
                        }
                        if let Some(visible) = observed {
                            let hidden = self.s.not(visible);
                            let skip = self.s.and2(c.state.path, hidden);
                            if self.feasible(skip)? {
                                let mut other = c.clone();
                                other.state.path = skip;
                                other.state.events.pop();
                                other.next = index + 1;
                                pending.push(other);
                            }
                            c.state.path = self.s.and2(c.state.path, visible);
                            if !self.feasible(c.state.path)? {
                                continue 'path;
                            }
                        }
                    }
                    Op::ReadInput(source, w) => {
                        let h = &self.plan.bodies.observation.host;
                        let visible = HostEvent::Request.visible(h.events).ok_or(Refusal::UnsupportedOperation)?;
                        let ordinal = c.state.host_ordinal;
                        c.state.host_ordinal += 1;
                        let key = if matches!(h.events, EventPolicy::TrapNotifications | EventPolicy::HiddenHost) {
                            (None, ordinal, *w)
                        } else {
                            let src_ord = c.state.source_ordinals.entry(*source).or_insert(0);
                            let idx = *src_ord;
                            *src_ord += 1;
                            (Some(*source), idx, *w)
                        };
                        let v = *self.inputs.entry(key).or_insert_with(|| {
                            let name = match key.0 {
                                None => format!("input_{}_{}", key.1, w.bits()),
                                Some(src) => format!("input_s{src}_{}_{}", key.1, w.bits()),
                            };
                            self.s.declare_bv(&name, u32::from(w.bits()))
                        });
                        if let Some(host) = &mut self.path_host {
                            host.inputs.push(((c.block,index), *source, v, c.state.path, InvocationPath(host.stack.clone().into())));
                            c.state.ram = self.s.declare_array("callback_ram",64,8);
                            host.losses.push((c.state.path,crate::path::Cause::Event));
                        }
                        if visible {
                            c.state.events.push(Event {
                                kind: Kind::Input(*source, *w),
                                data: vec![v],
                                memory: (h.memory == MemoryObservation::PublicAtEventsAndFinal)
                                    .then_some(c.state.ram),
                            });
                        }
                        c.locals.insert(i.results[0].id, v);
                    }
                    Op::Trap(reason @ TrapReason::Arch(_)) => {
                        let h = &self.plan.bodies.observation.host;
                        if HostEvent::Notification.visible(h.events).ok_or(Refusal::UnsupportedOperation)? {
                            c.state.events.push(Event {
                                kind: Kind::Trap { ordinal: c.state.host_ordinal, reason: *reason },
                                data: vec![],
                                memory: (h.memory == MemoryObservation::PublicAtEventsAndFinal)
                                    .then_some(c.state.ram),
                            });
                        }
                        c.state.host_ordinal += 1;
                    }
                    Op::Fp(_)
                    | Op::Havoc(_) | Op::Observe(_)
                    | Op::Trap(_)
                    | Op::Barrier(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => return Err(Refusal::UnsupportedOperation),
                    op @ (Op::Const(_)
                    | Op::Unary(_)
                    | Op::Binary(_)
                    | Op::Adc
                    | Op::Sbb
                    | Op::Select
                    | Op::Extract { .. }
                    | Op::Concat
                    | Op::ZExt(_)
                    | Op::SExt(_)
                    | Op::Trunc(_)
                    | Op::LaneMap { .. }
                    | Op::ByteSelect) => {
                        let args = i
                            .args
                            .iter()
                            .map(|a| operand(&mut self.s, &c.locals, a))
                            .collect::<Result<Vec<_>, _>>()?;
                        let values = word::lower(&mut self.s, op, &args)
                            .map_err(|_| Refusal::UnsupportedOperation)?;
                        c.locals.extend(i.results.iter().map(|p| p.id).zip(values));
                    }
                }
            }
            let site = Site::Term(c.block);
            let mut value = |a: &Operand| operand(&mut self.s, &c.locals, a);
            let stop = match &b.term {
                ExitTerm::Jump(e) => {
                    c.enter(&mut self.s, f, e)?;
                    pending.push(c);
                    continue;
                }
                ExitTerm::BranchIf { cond, yes, no } => {
                    let flag = value(cond)?;
                    let t = word::is_set(&mut self.s, flag);
                    let n = self.s.not(t);
                    let mut other = c.clone();
                    other.state.path = self.s.and2(c.state.path, n);
                    other.enter(&mut self.s, f, no)?;
                    pending.push(other);
                    c.state.path = self.s.and2(c.state.path, t);
                    c.enter(&mut self.s, f, yes)?;
                    pending.push(c);
                    continue;
                }
                ExitTerm::Return(vs) => {
                    Stop::Return(vs.iter().map(value).collect::<Result<_, _>>()?)
                }
                ExitTerm::TrapExit(reason @ TrapReason::Arch(_)) => Stop::Trap(*reason),
                ExitTerm::TrapExit(_) => return Err(Refusal::UnsupportedOperation),
                ExitTerm::IndirectJump { context, target } => {
                    Stop::Indirect(value(context)?, value(target)?)
                }
                ExitTerm::Call {
                    context,
                    target,
                    continuation,
                } => {
                    let (ctx, pc) = (value(context)?, value(target)?);
                    let block = c.block;
                    // Capture the continuation before the callee mutates the bank.
                    c.enter(&mut self.s, f, continuation)?;
                    for end in self.call(at, block, ctx, pc, &c.state)? {
                        if matches!(end.stop, Stop::Return(_)) {
                            pending.push(Cursor {
                                state: end.state,
                                block: c.block,
                                next: 0,
                                seen: c.seen.clone(),
                                locals: c.locals.clone(),
                            });
                        } else {
                            out.push(end)
                        }
                    }
                    continue;
                }
            };
            out.push(Outcome {
                state: c.state,
                stop,
                site,
                locals: c.locals,
            });
        }
        Ok(out)
    }
}
