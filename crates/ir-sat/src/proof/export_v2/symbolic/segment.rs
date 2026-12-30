//! Unroll an acyclic segment, not a loop. A shared cut has one arbitrary
//! state and one outgoing proof. Every returning edge proves its full image
//! and strict unsigned lexicographic descent from the segment's source.
use super::*;
use k::monitor::{Consume, Finish, StreamAdvance, StreamPoint};
use logic::Seq;
use m::{Operation as O, Terminator as T};
use procedure::{Cut, Plan};

pub(super) struct Subject<'a> {
    pub statement: &'a Statement,
    pub body: &'a i::Procedure,
    pub slices: &'a [m::Slice],
    pub contract: &'a i::Contract,
}
impl<'a> Subject<'a> {
    pub fn new(statement: &'a Statement, id: usize) -> Result<Self> {
        let body = statement
            .problem
            .subjects
            .get(id)
            .ok_or(Error::InvalidTransition)?;
        let contract = statement
            .contracts
            .get(id)
            .ok_or(Error::InvalidTransition)?;
        let slices = &statement
            .machines
            .get(id)
            .ok_or(Error::InvalidTransition)?
            .ram
            .as_ref()
            .ok_or(Error::InvalidTerm)?
            .slices;
        Ok(Self {
            statement,
            body,
            slices,
            contract,
        })
    }
}
struct Path {
    source: usize,
    block: u32,
    env: i::Environment,
    seq: Seq,
    stream: Option<StreamPoint>,
}

pub(super) fn operand(env: &i::Environment, v: m::Operand) -> Result<X> {
    match v {
        m::Operand::Value(id) => env
            .ssa
            .binary_search_by_key(&id, |x| x.0)
            .map(|i| env.ssa[i].1)
            .map_err(|_| Error::InvalidTerm),
        m::Operand::Immediate(x) => Ok(x),
    }
}
fn bind(env: &mut i::Environment, id: u32, x: X) {
    match env.ssa.binary_search_by_key(&id, |x| x.0) {
        Ok(i) => env.ssa[i].1 = x,
        Err(i) => env.ssa.insert(i, (id, x)),
    }
}
fn edges(term: &T) -> [Option<&m::Edge>; 2] {
    match term {
        T::Jump(e)
        | T::Call {
            continuation: e, ..
        } => [Some(e), None],
        T::Branch { yes, no, .. } => [Some(yes), Some(no)],
        T::Return(_) | T::Transfer { .. } | T::Trap(_) => [None, None],
    }
}
fn slots(
    dag: &Dag,
    target: &Cut,
    env: &i::Environment,
    stream: Option<StreamPoint>,
) -> Result<Vec<(D, X)>> {
    let mut map = BTreeMap::new();
    let mut pair = |x: X, y: X| -> Result<()> {
        if let Op::Var(d) = dag.node(x).op
            && dag.decl[d.0 as usize].ownership == Ownership::Mutable
        {
            if map.insert(d, y).is_some_and(|old| old != y) {
                return Err(Error::InvalidTransition);
            }
        } else if x != y {
            return Err(invalid(("changed fixed slot", x, y)));
        }
        Ok(())
    };
    for (&x, &y) in target
        .env
        .regs
        .iter()
        .zip(&env.regs)
        .chain(target.env.memory.iter().zip(&env.memory))
        .chain(target.env.ghosts.iter().zip(&env.ghosts))
    {
        pair(x, y)?;
    }
    for &(id, x) in &target.env.ssa {
        pair(x, operand(env, m::Operand::Value(id))?)?;
    }
    if let (Some(a), Some(b)) = (target.stream, stream) {
        pair(a.cursor, b.cursor)?;
        pair(a.state, b.state)?;
    }
    Ok(map.into_iter().collect())
}
fn word(code: u8) -> Result<Op> {
    Ok(match code {
        9 => Op::Eq,
        11 => Op::BvNot,
        12 => Op::Neg,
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
        26 => Op::Ult,
        27 => Op::Ule,
        28 => Op::Slt,
        29 => Op::Sle,
        30 => Op::Concat,
        _ => return Err(invalid(("word", code))),
    })
}
impl Dag {
    fn scalar(&mut self, op: O, args: &[X], w: u16) -> Result<Vec<X>> {
        let result = match op {
            O::Constant(x) => x,
            O::Word(code @ (9 | 26..=29)) => {
                let b = self.prop(word(code)?, args);
                let yes = self.word(1, 1);
                let no = self.word(1, 0);
                self.app(bv(1), Op::Ite, &[b, yes, no])
            }
            O::Word(code) => self.app(bv(w), word(code)?, args),
            O::Extract(low) => self.app(
                bv(w),
                Op::Extract {
                    low,
                    high: low + w - 1,
                },
                args,
            ),
            O::Truncate => self.app(
                bv(w),
                Op::Extract {
                    low: 0,
                    high: w - 1,
                },
                args,
            ),
            O::ZeroExtend => self.app(bv(w), Op::ZeroExtend(w - self.width(args[0])), args),
            O::SignExtend => self.app(bv(w), Op::SignExtend(w - self.width(args[0])), args),
            O::ReadInput {
                kind: m::InputKind::Undefined,
                ..
            } => self.fresh(bv(w)),
            O::Select | O::NotEqual | O::PopCount | O::AddCarry | O::SubBorrow => {
                let (mut values, _) = self.expand(|b| b.scalar(op, args))?;
                if args.iter().all(|&x| matches!(self.node(x).op, Op::Bits(_))) {
                    for x in &mut values {
                        let (value, _) = self.normalize(*x)?;
                        if !matches!(self.node(value).op, Op::Bits(_)) {
                            return Err(invalid(("closed result", op)));
                        }
                        *x = value;
                    }
                }
                return Ok(values);
            }
            O::TrailingZeros
            | O::ByteSelect
            | O::LaneMap { .. }
            | O::ReadInput { .. }
            | O::ReadReg(_)
            | O::WriteReg(_)
            | O::Load(_)
            | O::Store(_) => return self.expand(|b| b.scalar(op, args)).map(|r| r.0),
            O::Trap(_) => return Err(Error::InvalidTransition),
        };
        // Closed pure operations can use the checker's literal-result rule.
        // This is especially important for loop control on fixed layouts.
        if !args.is_empty() && args.iter().all(|&x| matches!(self.node(x).op, Op::Bits(_))) {
            let (raw, root, _) = self.compact(result)?;
            let mut s = Terms::new();
            let lowered = raw.lower(&mut s, &[root])?;
            if let Some(v) = s.bv_value(lowered.term(&s, root)?) {
                return Ok(vec![self.literal(w, v.to_le_bytes())?]);
            }
        }
        Ok(vec![result])
    }
    fn execute(
        &mut self,
        sub: &Subject<'_>,
        block: &m::Block,
        env: &mut i::Environment,
        seq: &Seq,
    ) -> Result<Vec<m::InstructionDerivation>> {
        let mut steps = Vec::with_capacity(block.instructions.len());
        let reg = |r| {
            sub.body
                .registers
                .binary_search(&r)
                .map_err(|_| Error::AbiMismatch)
        };
        for (n, ins) in block.instructions.iter().enumerate() {
            let args = ins
                .args
                .iter()
                .map(|&v| operand(env, v))
                .collect::<Result<Vec<_>>>()?;
            let mut access = vec![];
            let results = match ins.op {
                O::ReadReg(r) => vec![env.regs[reg(r)?]],
                O::WriteReg(r) => {
                    env.regs[reg(r)?] = args[0];
                    vec![]
                }
                O::Load(a) | O::Store(a) => {
                    if matches!(ins.op, O::Store(_)) {
                        self.store_lemma(*args.get(1).ok_or(Error::InvalidTransition)?)?;
                    }
                    let mut coverage = m::Coverage::Single;
                    let (mut values, safe) =
                        self.expand(|b| b.transfer(a, env.memory[0], &args, sub.slices, coverage))?;
                    let mut safe = safe.ok_or(Error::InvalidTerm)?;
                    let evidence = if self
                        .reach(&[safe])
                        .iter()
                        .all(|&x| !matches!(self.node(x).op, Op::Var(_)))
                    {
                        Evidence::Direct
                    } else {
                        match self.establish(safe, &seq.facts) {
                            Ok(e) => e,
                            Err(e) if a.width <= 8 => return Err(e),
                            Err(_) => {
                                coverage = m::Coverage::Union;
                                let built = self.expand(|b| {
                                    b.transfer(a, env.memory[0], &args, sub.slices, coverage)
                                })?;
                                values = built.0;
                                safe = built.1.ok_or(Error::InvalidTerm)?;
                                self.establish(safe, &seq.facts)?
                            }
                        }
                    };
                    self.faults.push(m::FaultProof {
                        coverage,
                        safe,
                        evidence,
                    });
                    if matches!(ins.op, O::Store(_)) {
                        env.memory[0] = values[0];
                        access = values;
                        vec![]
                    } else {
                        values
                    }
                }
                // A trap has no result. Its arm must have been excluded
                // by a checked guard before reaching this block.
                O::Trap(_) => return Err(Error::InvalidTransition),
                op @ (O::Constant(_)
                | O::Word(_)
                | O::Extract(_)
                | O::Truncate
                | O::ZeroExtend
                | O::SignExtend
                | O::Select
                | O::NotEqual
                | O::PopCount
                | O::TrailingZeros
                | O::AddCarry
                | O::SubBorrow
                | O::ByteSelect
                | O::LaneMap { .. }
                | O::ReadInput { .. }) => self.scalar(
                    op,
                    &args,
                    ins.results.first().ok_or(Error::InvalidTransition)?.width,
                )?,
            };
            for (b, &x) in ins.results.iter().zip(&results) {
                bind(env, b.id, x);
            }
            steps.push(m::InstructionDerivation {
                ordinal: n as u32,
                results,
                access,
            });
        }
        Ok(steps)
    }
    fn updates(
        &mut self,
        sub: &Subject<'_>,
        path: &Path,
        env: &mut i::Environment,
        ordinal: u16,
    ) -> Result<Vec<(u32, X)>> {
        let mut out = vec![];
        for rule in sub
            .contract
            .updates
            .iter()
            .filter(|r| r.block == path.block && r.ordinal == ordinal)
        {
            let mut map = Vec::new();
            for &(d, src) in &rule.parameters {
                let x = match src {
                    m::Source::Ghost(j) => path.env.ghosts[j as usize],
                    m::Source::Register(r) => {
                        path.env.regs[sub.body.registers.binary_search(&r).map_err(invalid)?]
                    }
                    m::Source::Ssa(v) => operand(&path.env, m::Operand::Value(v))?,
                    m::Source::Literal(x) => x,
                };
                map.push((d, x));
            }
            let value = self.subst(rule.value, &map);
            out.push((rule.slot, value));
            env.ghosts[rule.slot as usize] = value;
        }
        Ok(out)
    }
    fn descend(&mut self, before: &[X], after: &[X], facts: &[X]) -> Result<Evidence> {
        if before.len() != after.len() {
            return Err(Error::RankArity);
        }
        let mut suffix = None;
        for (&a, &b) in before.iter().zip(after).rev() {
            let w = self.width(a).max(self.width(b));
            let a = self.extend(a, w);
            let b = self.extend(b, w);
            let lt = self.prop(Op::Ult, &[b, a]);
            suffix = Some(if let Some(tail) = suffix {
                let eq = self.prop(Op::Eq, &[b, a]);
                let tie = self.and(&[eq, tail]);
                self.prop(Op::Or, &[lt, tie])
            } else {
                lt
            });
        }
        self.establish(suffix.ok_or(Error::RankArity)?, facts)
    }
    fn advance(
        &mut self,
        spec: &k::monitor::StreamMonitor,
        point: StreamPoint,
        n: usize,
        seq: &Seq,
        last: Option<X>,
    ) -> Result<(StreamPoint, StreamAdvance)> {
        let (values, safe) = self
            .expand(|b| b.stream(spec.entry_snapshot, spec.base, spec.length, point.cursor, n))?;
        let cursor = values[0];
        let bounds = self.fact(safe.ok_or(Error::InvalidTerm)?, &seq.facts)?;
        let mut state = point.state;
        let mut consume = vec![];
        for &snapshot_byte in &values[1..] {
            let next = self.subst(
                spec.step,
                &[(spec.state, state), (spec.byte, snapshot_byte)],
            );
            consume.push(Consume {
                actual: m::Operand::Immediate(snapshot_byte),
                snapshot_byte,
                equal: Evidence::Direct,
                next,
            });
            state = next;
        }
        let finish = if let Some(result) = last {
            let consumed = Some(self.equal(cursor, spec.length, &seq.facts)?);
            let observe = self.subst(spec.observe, &[(spec.state, state)]);
            let result = self.equal(result, observe, &seq.facts)?;
            Some(Finish {
                absorbing: None,
                consumed,
                observe,
                result,
            })
        } else {
            None
        };
        Ok((
            StreamPoint { cursor, state },
            StreamAdvance {
                consume,
                cursor,
                bounds,
                finish,
            },
        ))
    }
    fn base(&mut self, sub: &Subject<'_>, cuts: &[Cut]) -> Result<Cut> {
        let len = cuts.first().map_or(1, |c| c.rank.len());
        if len == 0 {
            return Err(Error::RankArity);
        }
        let w = cuts
            .iter()
            .map(|c| {
                c.rank
                    .first()
                    .map(|&x| self.width(x))
                    .ok_or(Error::RankArity)
            })
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .max()
            .unwrap_or(1);
        let mut bytes = vec![0; usize::from(w) / 8 + 1];
        bytes[usize::from(w) / 8] = 1 << (w % 8);
        let mut rank = vec![self.word(1, 0); len];
        rank[0] = self.literal(w.checked_add(1).ok_or(Error::RankWidth)?, bytes)?;
        let stream = sub.contract.stream.as_ref().map(|s| StreamPoint {
            cursor: self.word(self.width(s.length), 0),
            state: s.initial,
        });
        Ok(Cut {
            block: 0,
            env: sub.body.entry.clone(),
            invariant: None,
            universal: vec![],
            rank,
            stream,
        })
    }
    pub(super) fn induct(
        &mut self,
        statement: &Statement,
        id: usize,
        mut plan: Plan,
    ) -> Result<(i::Induction, i::Derivation)> {
        let sub = Subject::new(statement, id)?;
        let contract = sub.contract.plan.as_ref().ok_or(Error::InvalidTerm)?;
        let domain = sub.body.domain.ok_or(Error::InvalidTerm)?;
        let seed = self.assignment(plan.seed)?;
        let inhabitation = Some(
            self.inhabit(domain, plan.seed, contract)
                .map_err(|e| invalid(("entry", e)))?,
        );
        if sub.slices.iter().any(|r| {
            [r.base, r.length]
                .iter()
                .any(|&x| !matches!(self.node(x).op, Op::Bits(_)))
        }) {
            let safe = self
                .expand(|b| b.layout(sub.slices))?
                .1
                .ok_or(Error::InvalidTerm)?;
            let evidence = self
                .establish(safe, &[domain])
                .map_err(|e| invalid(("layout", e)))?;
            self.faults.push(m::FaultProof {
                coverage: m::Coverage::Layout,
                safe,
                evidence,
            });
        }
        let cuts: Vec<_> = plan.cuts.iter().map(|c| c.block).collect();
        let base = self.base(&sub, &plan.cuts)?;
        plan.cuts.insert(0, base);
        let mut queue = std::collections::VecDeque::new();
        let mut phases = vec![];
        let mut traces = vec![];
        for (index, cut) in plan.cuts.iter().enumerate() {
            let mut facts = vec![domain];
            facts.extend(cut.invariant);
            facts.push(contract.required.scalar);
            let universal = contract
                .requested
                .iter()
                .chain(&contract.required.universal)
                .chain(&cut.universal)
                .copied()
                .collect();
            queue.push_back(Path {
                source: index,
                block: cut.block,
                env: cut.env.clone(),
                seq: Seq { facts, universal },
                stream: cut.stream,
            });
        }
        while let Some(mut path) = queue.pop_front() {
            let index = phases.len();
            if index >= 100_000 {
                return Err(Error::PathBudget { phase: index });
            }
            let source = &plan.cuts[path.source];
            let opening = index == path.source;
            let block = &sub.body.original.blocks[path.block as usize];
            let mut trace = i::PhaseProof {
                stream: path.stream,
                ..Default::default()
            };
            if opening {
                trace.rank = source
                    .rank
                    .iter()
                    .map(|&value| i::Unsigned {
                        value,
                        nonnegative: vec![],
                    })
                    .collect();
                trace.universal = source.universal.clone();
            }
            let mut after = path.env.clone();
            let instructions = self
                .execute(&sub, block, &mut after, &path.seq)
                .map_err(|e| invalid(("execute", path.block, e)))?;
            let mut roots = vec![];
            for ins in &instructions {
                roots.extend(&ins.results);
                roots.extend(&ins.access);
            }
            if matches!(block.term, T::Transfer { .. })
                && !path.seq.universal.is_empty()
                && let Some(abi) = &sub.body.original.abi
            {
                let sp = sub.body.entry.regs[sub
                    .body
                    .registers
                    .binary_search(&abi.stack)
                    .map_err(invalid)?];
                let ram = sub.body.entry.memory[0];
                roots.extend(self.expand(|b| b.stack(abi, sp, ram, sub.slices, None))?.0);
            }
            let hints = plan
                .hints
                .get(&path.block)
                .filter(|_| opening)
                .map_or(&[][..], Vec::as_slice);
            trace.instances = self.instances(&mut path.seq, &roots, hints);
            let mut outgoing = vec![];
            for (ord, edge) in edges(&block.term)
                .into_iter()
                .take(if matches!(block.term, T::Branch { .. }) {
                    2
                } else {
                    1
                })
                .enumerate()
            {
                let mut env = after.clone();
                let mut seq = path.seq.clone();
                let mut proof = i::ArmProof::default();
                let ordinal = ord as u16;
                let mut blocked = false;
                let guard = if let T::Branch { condition, .. } = block.term {
                    let cond = operand(&env, condition)?;
                    let enabled = self.word(1, u64::from(ord == 0));
                    if matches!(self.node(cond).op, Op::Bits(_)) {
                        blocked = cond != enabled;
                        None
                    } else {
                        let g = self.prop(Op::Eq, &[cond, enabled]);
                        seq.facts.push(g);
                        Some(g)
                    }
                } else {
                    None
                };
                let mut arguments = vec![];
                if let Some(e) = edge {
                    for (&arg, b) in e
                        .args
                        .iter()
                        .zip(&sub.body.original.blocks[e.block as usize].params)
                    {
                        let x = operand(&after, arg)?;
                        arguments.push(x);
                        bind(&mut env, b.id, x);
                    }
                }
                let target = edge.map(|e| e.block);
                let mut arm = i::ArmDerivation {
                    ordinal,
                    guard,
                    target,
                    arguments,
                    ghosts: vec![],
                    consume: vec![],
                    call: None,
                    conclusion: i::Conclusion::Exit(vec![]),
                };
                let trap = target.is_some_and(|n| {
                    let next = &sub.body.original.blocks[n as usize];
                    matches!(next.term, T::Trap(_))
                        || next
                            .instructions
                            .iter()
                            .any(|inst| matches!(inst.op, O::Trap(_)))
                });
                if blocked {
                    arm.conclusion = i::Conclusion::Unreachable(Evidence::Direct);
                } else if let Some(g) = guard
                    && let Some(impossible) = self.impossible(g)?
                {
                    arm.conclusion = i::Conclusion::Unreachable(impossible);
                } else if trap || matches!(block.term, T::Trap(_)) {
                    let formula = self.and(&seq.facts);
                    arm.conclusion = i::Conclusion::Unreachable(Evidence::Core(
                        self.refute(formula)
                            .map_err(|e| invalid(("trap", path.block, ord, e)))?,
                    ));
                } else {
                    arm.ghosts = self.updates(&sub, &path, &mut env, ordinal)?;
                    if let T::Call { site, .. } = &block.term {
                        let (inv, application) =
                            self.invocation(&sub, &mut env, site, index as u32, &mut seq)?;
                        arm.call = Some(inv);
                        proof.call = Some(application);
                    }
                    let mut stream = None;
                    if let (Some(spec), Some(point)) = (&sub.contract.stream, path.stream) {
                        let last = if target.is_none() {
                            Some(
                                env.regs[sub
                                    .body
                                    .registers
                                    .binary_search(&spec.result)
                                    .map_err(invalid)?],
                            )
                        } else {
                            None
                        };
                        let (next, action) = self
                            .advance(
                                spec,
                                point,
                                plan.consume.get(&path.block).copied().unwrap_or(0),
                                &seq,
                                last,
                            )
                            .map_err(|e| invalid(("monitor", path.block, e)))?;
                        proof.stream = Some(action);
                        stream = Some(next);
                    }
                    if let Some(block) = target {
                        if let Some(pos) = cuts.iter().position(|&b| b == block) {
                            let cut = &plan.cuts[pos + 1];
                            let bindings = slots(self, cut, &env, stream)?;
                            let image = self
                                .subst(cut.invariant.ok_or(Error::InvalidTransition)?, &bindings);
                            let invariant = Some((
                                image,
                                self.establish(image, &seq.facts).map_err(|e| {
                                    invalid(("invariant", source.block, path.block, block, e))
                                })?,
                            ));
                            proof.universal = self
                                .prove_all(&seq, &cut.universal, &bindings)
                                .map_err(|e| invalid(("edge", path.block, block, e)))?;
                            proof.rank =
                                cut.rank.iter().map(|&x| self.subst(x, &bindings)).collect();
                            let descent =
                                Some(self.descend(&source.rank, &proof.rank, &seq.facts)?);
                            arm.conclusion = i::Conclusion::Next {
                                phase: pos as u32 + 1,
                                bindings,
                                invariant,
                                descent,
                            };
                        } else {
                            let phase = (index + 1 + queue.len()) as u32;
                            queue.push_back(Path {
                                source: path.source,
                                block,
                                env,
                                seq,
                                stream,
                            });
                            arm.conclusion = i::Conclusion::Next {
                                phase,
                                bindings: vec![],
                                invariant: None,
                                descent: None,
                            };
                        }
                    } else {
                        self.terminal(&sub, &env, &block.term, &mut proof, &seq)
                            .map_err(|e| invalid(("exit", path.block, e)))?;
                    }
                }
                outgoing.push(arm);
                trace.arms.push(proof);
            }
            phases.push(i::BlockDerivation {
                block: path.block,
                entry_env: path.env,
                invariant: source.invariant.filter(|_| opening),
                rank: None,
                instructions,
                outgoing,
            });
            traces.push(trace);
        }
        Ok((
            i::Induction {
                seed,
                cuts,
                phases,
                summary: None,
            },
            i::Derivation {
                inhabitation,
                phases: traces,
            },
        ))
    }
}
