use super::*;
use ir_core::ast::{BlockId, RegId};
use k::monitor::{StreamMonitor, StreamPoint};
use p::{CheckedSummary, MachineSlot};

const CURSOR: &str = "@proof/stream/cursor";
const STATE: &str = "@proof/stream/state";

/// The supplied file must match the captured image key. For x86_bytes this
/// is the original code slice; mapped ELF programs take the full input file.
pub fn procedure(
    s: &Terms,
    summary: &CheckedSummary,
    file: &[u8],
    mode: LratProfile,
) -> Result<Packet> {
    elaborate(s, &[(summary, file)], None, None, mode)
}
/// Use the pre-rewrite boundary statement and the checked original program,
/// not the producer's auxiliary sequents, for the lifted theorem.
pub fn raw_procedure(
    s: &Terms,
    checked: &p::CheckedRawProcedure<'_>,
    file: &[u8],
    mode: LratProfile,
) -> Result<Packet> {
    let input = checked.checked();
    elaborate(
        s,
        &[(input.summary(), file)],
        Some(input.statement()),
        None,
        mode,
    )
}
/// Reference identity is shared; image namespaces remain independent.
pub fn simulation(
    s: &Terms,
    raw: &RawExprArena,
    eq: &p::CheckedEquivalence<'_>,
    files: [&[u8]; 2],
    mode: LratProfile,
) -> Result<Packet> {
    let (a, b) = eq.refinements();
    let (left, right) = (a.monitor(), b.monitor());
    if left.domain != right.domain
        || left.reference != right.reference
        || left.observation != right.observation
    {
        return Err(Error::InvalidContext);
    }
    elaborate(
        s,
        &[(a.summary(), files[0]), (b.summary(), files[1])],
        None,
        Some((raw, [left, right])),
        mode,
    )
}

#[derive(Clone)]
pub(super) struct Cut {
    pub block: u32,
    pub env: i::Environment,
    pub invariant: Option<X>,
    pub universal: Vec<i::Forall>,
    pub rank: Vec<X>,
    pub stream: Option<StreamPoint>,
}
pub(super) struct Plan {
    pub seed: X,
    pub cuts: Vec<Cut>,
    pub consume: BTreeMap<u32, usize>,
    pub hints: BTreeMap<u32, Vec<X>>,
}
struct Subject {
    body: i::Procedure,
    contract: i::Contract,
    machine: m::MachineContract,
    annotations: Annotations,
}
struct Annotations {
    names: BTreeMap<String, u32>,
    map: HashMap<Term, X>,
    consume: BTreeMap<u32, usize>,
}
fn closure<'a>(summary: &'a CheckedSummary, ordered: &mut Vec<&'a CheckedSummary>) -> Result<()> {
    if let Some(prior) = ordered.iter().find(|a| a.name() == summary.name()) {
        return if std::sync::Arc::ptr_eq(&prior.0, &summary.0) {
            Ok(())
        } else {
            Err(Error::InvalidContext)
        };
    }
    for child in summary.children() {
        closure(child, ordered)?;
    }
    ordered.push(summary);
    Ok(())
}
fn bind(map: &mut HashMap<Term, X>, term: Term, value: X) -> Result<()> {
    if map.insert(term, value).is_some_and(|prior| prior != value) {
        return Err(invalid(("aliased boundary term", term)));
    }
    Ok(())
}
type StreamInput<'a> = (&'a RawExprArena, [&'a p::StreamMonitor; 2]);
fn elaborate(
    s: &Terms,
    roots: &[(&CheckedSummary, &[u8])],
    raw: Option<&p::RawStatement<'_>>,
    stream: Option<StreamInput<'_>>,
    mode: LratProfile,
) -> Result<Packet> {
    let mut dag = Dag::new(mode);
    let mut subjects: Vec<i::Procedure> = vec![];
    let mut machines = vec![];
    let mut contracts: Vec<i::Contract> = vec![];
    let mut namespaces = vec![];
    let mut plans = vec![];
    let mut goals = vec![];
    for (ns, &(root, file)) in roots.iter().enumerate() {
        let mut ordered = vec![];
        closure(root, &mut ordered)?;
        let mut dependencies = BTreeMap::new();
        for summary in ordered {
            if s.arena_id() != summary.0.arena
                || summary.termination() != p::TerminationStatus::Total
            {
                return Err(Error::InvalidTransition);
            }
            let is_root = std::sync::Arc::ptr_eq(&summary.0, &root.0);
            let monitor = stream.filter(|_| is_root).map(|(r, m)| (r, m[ns]));
            let shared = if monitor.is_some() && ns != 0 {
                let n = goals[0] as usize;
                Some((&subjects[n], &contracts[n]))
            } else {
                None
            };
            let sub = dag
                .subject(
                    s,
                    summary,
                    file,
                    &dependencies,
                    raw.filter(|_| is_root),
                    monitor,
                    shared,
                )
                .map_err(|e| invalid((summary.name(), e)))?;
            let id = subjects.len() as u32;
            if dependencies.insert(summary.name(), id).is_some() {
                return Err(Error::InvalidContext);
            }
            namespaces.push(ns as u32);
            if is_root {
                goals.push(id)
            }
            subjects.push(sub.body);
            machines.push(sub.machine);
            contracts.push(sub.contract);
            plans.push((summary, sub.annotations));
        }
    }
    let goal = match goals.as_slice() {
        [id] => Goal::Procedure(*id),
        [a, b] => Goal::Simulation {
            left: *a,
            right: *b,
        },
        _ => return Err(Error::InvalidTransition),
    };
    let statement = dag.freeze(goal, subjects, namespaces, machines, contracts)?;
    let plans = plans
        .into_iter()
        .enumerate()
        .map(|(id, (summary, annotations))| {
            dag.plan(
                s,
                summary,
                annotations,
                &segment::Subject::new(&statement, id)?,
            )
        })
        .collect::<Result<Vec<_>>>()?;
    let mut inductions = vec![];
    let mut derivations = vec![];
    // Generate the obligations of a caller before spending time proving
    // subroutines it may not be entitled to invoke. The checker still opens
    // strictly earlier subjects only, in the original topological order.
    let mut faults = vec![];
    for (id, plan) in plans.into_iter().enumerate().rev() {
        let (proof, trace) = dag
            .induct(&statement, id, plan)
            .map_err(|e| invalid(("subject", id, e)))?;
        inductions.push(proof);
        derivations.push(trace);
        faults.push(std::mem::take(&mut dag.faults));
    }
    inductions.reverse();
    derivations.reverse();
    dag.faults = faults.into_iter().rev().flatten().collect();
    dag.package(statement, inductions, derivations, None)
}

struct Inputs {
    names: BTreeMap<String, u32>,
    map: HashMap<Term, X>,
    env: i::Environment,
    imports: u32,
    exports: Vec<u32>,
    sites: BTreeMap<BlockId, k::call::Site>,
}
impl Dag {
    fn inputs(
        &mut self,
        s: &Terms,
        summary: &CheckedSummary,
        dependencies: &BTreeMap<&str, u32>,
        shared: Option<&i::Procedure>,
        stream: bool,
    ) -> Result<Inputs> {
        let entry = summary.entry();
        let mut map = HashMap::new();
        let mut env = i::Environment::default();
        let mut input = |t: Term, name: &str, shared: Option<X>| -> Result<X> {
            let sort = dag::sort(s.sort(t))?;
            let v = shared.unwrap_or_else(|| self.var(sort, Ownership::ImmutableFormal, name));
            if self.node(v).sort != sort {
                return Err(Error::InvalidTerm);
            }
            bind(&mut map, t, v)?;
            Ok(v)
        };
        for (i, (reg, &term)) in entry.registers().iter().enumerate() {
            env.regs.push(input(
                term,
                &format!("r{}", reg.0),
                shared.and_then(|p| p.entry.regs.get(i).copied()),
            )?);
        }
        env.memory.push(input(
            entry.ram(),
            "ram",
            shared.map(|p| p.entry.memory[0]),
        )?);
        for (&v, &term) in entry.values() {
            env.ssa.push((v.0, input(term, "parameter", None)?));
        }
        let mut names = BTreeMap::new();
        for name in summary.witnesses().imports().keys() {
            names.insert(name.clone(), env.ghosts.len() as u32);
            env.ghosts.push(input(entry.ghost(name)?, name, None)?);
        }
        let imports = names.len() as u32;
        for (name, &t) in entry.ghosts().slots() {
            if names.contains_key(name) || stream && matches!(name.as_str(), CURSOR | STATE) {
                continue;
            }
            let x = self.template(s, t, &map)?;
            names.insert(name.clone(), env.ghosts.len() as u32);
            env.ghosts.push(x);
        }
        for (name, &(_, sort)) in &summary.witnesses().targets {
            names.insert(name.clone(), env.ghosts.len() as u32);
            env.ghosts
                .push(self.var(dag::sort(sort)?, Ownership::ImmutableFormal, "unopened"));
        }
        let mut exports: Vec<_> = summary
            .witnesses()
            .exports()
            .values()
            .map(|e| names[&e.source])
            .collect();
        if exports.is_empty() && !stream && summary.witnesses().targets.is_empty() {
            exports.extend(imports..env.ghosts.len() as u32)
        }
        let mut sites = BTreeMap::new();
        for (&site, call) in summary.invocations() {
            let callee = call.callee();
            let actuals: BTreeMap<_, _> = call.imports().collect();
            let targets: BTreeMap<_, _> = call.targets().collect();
            let mut args = vec![];
            for name in callee.witnesses().imports().keys() {
                args.push(match actuals[name.as_str()] {
                    p::ImportActual::Slot(slot) => names[slot],
                    p::ImportActual::Expression(x) => {
                        let value = self.template(s, x.term(s)?, &map)?;
                        let j = env.ghosts.len() as u32;
                        env.ghosts.push(value);
                        j
                    }
                });
            }
            let destinations = callee
                .witnesses()
                .exports()
                .keys()
                .map(|name| names[targets[name.as_str()]])
                .collect();
            let resume = summary
                .program()
                .machine_body()
                .and_then(|b| b.calls.get(&site))
                .ok_or(Error::InvalidTransition)?
                .resume()
                .pc;
            sites.insert(
                site,
                k::call::Site {
                    resume,
                    dependencies: vec![dependencies[callee.name()]],
                    imports: args,
                    exports: destinations,
                },
            );
        }
        Ok(Inputs {
            names,
            map,
            env,
            imports,
            exports,
            sites,
        })
    }
    fn stream_spec(
        &mut self,
        raw: &RawExprArena,
        mon: &p::StreamMonitor,
        summary: &CheckedSummary,
        map: &HashMap<Term, X>,
    ) -> Result<(X, StreamMonitor)> {
        let mut ids = HashMap::new();
        let entry = summary.entry();
        for (&slot, id) in &mon.domain.bindings {
            let t = match slot {
                MachineSlot::Ram => entry.ram(),
                MachineSlot::Register(r) => entry.reg(r)?,
                MachineSlot::Value(v) => entry.value(v)?,
            };
            ids.insert(id.expr(), map[&t]);
        }
        let spec = &mon.reference;
        let input = spec.input();
        let (state, byte, step) = spec.step();
        let (_, observe) = spec.observe();
        let initial = spec.initial();
        let state_x = self.mutable(dag::sort(spec.state_sort().solver_sort())?);
        let byte_x = self.mutable(bv(8));
        ids.insert(state.expr(), state_x);
        ids.insert(byte.expr(), byte_x);
        self.import_raw(
            raw,
            &[
                mon.domain.requested,
                input.base,
                input.length,
                initial,
                step,
                observe,
            ],
            &mut ids,
            None,
        )?;
        let result = match mon.observation {
            p::ObservationPolicy::Register(r) | p::ObservationPolicy::AbiRegister(r) => r.0,
            _ => return Err(Error::AbiMismatch),
        };
        Ok((
            ids[&mon.domain.requested],
            StreamMonitor {
                entry_snapshot: ids[&input.snapshot.expr()],
                base: ids[&input.base],
                length: ids[&input.length],
                initial: ids[&initial],
                state: self.id(state_x),
                byte: self.id(byte_x),
                step: ids[&step],
                observe: ids[&observe],
                result,
            },
        ))
    }
    #[allow(clippy::too_many_arguments)]
    fn subject(
        &mut self,
        s: &Terms,
        summary: &CheckedSummary,
        file: &[u8],
        dependencies: &BTreeMap<&str, u32>,
        raw: Option<&p::RawStatement<'_>>,
        monitor: Option<(&RawExprArena, &p::StreamMonitor)>,
        shared: Option<(&i::Procedure, &i::Contract)>,
    ) -> Result<Subject> {
        let stream = monitor.is_some();
        let mut inputs = self.inputs(s, summary, dependencies, shared.map(|(p, _)| p), stream)?;
        let original = self.original(summary.program(), file, std::mem::take(&mut inputs.sites))?;
        let registers: Vec<_> = summary.entry().registers().keys().map(|r| r.0).collect();
        let mut slices = vec![];
        for (list, write) in [
            (&summary.layout().reads, false),
            (&summary.layout().modifies, true),
        ] {
            for range in list {
                slices.push(m::Slice {
                    base: self.template(s, range.base(), &inputs.map)?,
                    length: self.template(s, range.length(), &inputs.map)?,
                    read: !write,
                    write,
                });
            }
        }
        let mut stream_domain = None;
        let mut spec = None;
        let mut consume = BTreeMap::new();
        if let Some((r, mon)) = monitor {
            let (request, reference) = if let Some((p, c)) = shared {
                (
                    p.domain.ok_or(Error::InvalidTerm)?,
                    c.stream.clone().ok_or(Error::InvalidTerm)?,
                )
            } else {
                self.stream_spec(r, mon, summary, &inputs.map)?
            };
            stream_domain = Some(request);
            if !slices
                .iter()
                .any(|a| a.read && a.base == reference.base && a.length == reference.length)
            {
                return Err(invalid("stream slice does not match raw input"));
            }
            for pt in &mon.points {
                if let Some(action) = &pt.consume {
                    consume.insert(pt.block.0, action.amount().get() as usize);
                }
            }
            spec = Some(reference);
        }
        let exit = summary.exit();
        let mut out = inputs.map.clone();
        let mut outputs = vec![];
        let mut claims = vec![];
        for (&reg, &term) in exit.registers() {
            let x = self.mutable(dag::sort(s.sort(term))?);
            outputs.push(self.id(x));
            if raw.is_none() {
                if summary.entry().reg(reg)? == term {
                    claims.push(self.prop(Op::Eq, &[x, inputs.map[&term]]));
                } else {
                    bind(&mut out, term, x)?;
                }
            }
        }
        let post = self.mutable(self.node(inputs.env.memory[0]).sort);
        if raw.is_none() && exit.ram() != summary.entry().ram() {
            bind(&mut out, exit.ram(), post)?;
        }
        let mut exported = vec![];
        for slot in &inputs.exports {
            let name = inputs
                .names
                .iter()
                .find(|(_, idx)| *idx == slot)
                .ok_or(Error::InvalidTerm)?
                .0;
            let term = exit.ghost(name)?;
            let value = self.mutable(dag::sort(s.sort(term))?);
            if raw.is_none() {
                bind(&mut out, term, value)?;
            }
            exported.push(self.id(value));
        }
        if raw.is_none()
            && let Some((context, target)) = exit.transfer()
        {
            let abi = original.abi.as_ref().ok_or(Error::AbiMismatch)?;
            let sp = inputs.map[&summary.entry().reg(RegId(abi.stack))?];
            let token = self
                .expand(|b| b.stack(abi, sp, inputs.env.memory[0], &slices, None))?
                .0[0];
            bind(&mut out, target, token)?;
            bind(&mut out, context, self.word(32, original.context.into()))?;
        }
        let (domain, plan, mut universal) = if let Some(raw) = raw {
            let mut map = HashMap::new();
            for &(decl, slot) in raw.bindings {
                use p::BoundarySlot::*;
                let x = match slot {
                    EntryRegister(r) => inputs.map[&summary.entry().reg(r)?],
                    Parameter(v) => inputs.map[&summary.entry().value(v)?],
                    EntryRam => inputs.env.memory[0],
                    ExitRam => post,
                    ExitRegister(r) => {
                        self.vars
                            [outputs[registers.binary_search(&r.0).map_err(invalid)?].0 as usize]
                    }
                    Return(_) => return Err(invalid(slot)),
                };
                if map.insert(decl.expr(), x).is_some() {
                    return Err(Error::InvalidContext);
                }
            }
            let mut roots = vec![raw.requested, raw.requires];
            roots.extend(raw.ensures.iter().map(|x| x.1));
            self.import_raw(raw.expressions, &roots, &mut map, None)?;
            claims.extend(raw.ensures.iter().map(|x| map[&x.1]));
            (
                map[&raw.requested],
                i::ContractPlan {
                    requested: vec![],
                    required: i::Predicate {
                        scalar: map[&raw.requires],
                        universal: vec![],
                    },
                },
                vec![],
            )
        } else {
            for (name, term) in summary.ensures().assertions() {
                if stream
                    && matches!(
                        name.as_str(),
                        "stream terminal cursor" | "stream observation"
                    )
                {
                    continue;
                }
                claims.push(
                    self.template(s, *term, &out)
                        .map_err(|e| invalid(("postcondition", name, e)))?,
                );
            }
            let domain = match stream_domain {
                Some(x) => x,
                None => self.template(s, summary.requires(), &inputs.map)?,
            };
            let plan = i::ContractPlan {
                requested: self.universals(
                    s,
                    summary.requested_contract().universals(),
                    &inputs.map,
                )?,
                required: i::Predicate {
                    scalar: self.template(s, summary.proposed(), &inputs.map)?,
                    universal: self.universals(
                        s,
                        summary.required_contract().universals(),
                        &inputs.map,
                    )?,
                },
            };
            (
                domain,
                plan,
                self.universals(s, summary.ensures().universals(), &out)?,
            )
        };
        // The physical frame is always checked. Only summary-based callers
        // also request its conditional form as a relational postcondition.
        let frame = self.frame(inputs.env.memory[0], post, &slices)?;
        if raw.is_none() && (!inputs.exports.is_empty() || summary.0.memory) {
            universal.push(self.conditional(frame));
        }
        let relation = k::call::Relation {
            registers: outputs,
            ram: self.id(post),
            exports: exported,
            ensures: i::Predicate {
                scalar: self.and(&claims),
                universal,
            },
            frame,
        };
        let mut contract = i::Contract {
            plan: Some(plan),
            stream: spec,
            relation: Some(relation),
            updates: vec![],
        };
        for (&block, point) in summary.0.points.iter() {
            self.ghost_updates(s, block, point, &inputs, &mut contract)?;
        }
        contract
            .updates
            .sort_unstable_by_key(|r| (r.block, r.ordinal, r.slot));
        let body = i::Procedure {
            original,
            registers,
            progress: i::Progress::Ranked,
            entry: inputs.env,
            domain: Some(domain),
            imports: inputs.imports,
            exports: inputs.exports,
            cells: vec![],
            post_regs: vec![],
            post_memory: vec![],
            post_return: vec![],
            reference: None,
        };
        let machine = m::MachineContract {
            ram: Some(m::Ram { slices, post: None }),
            responses: vec![],
        };
        Ok(Subject {
            body,
            contract,
            machine,
            annotations: Annotations {
                names: inputs.names,
                map: inputs.map,
                consume,
            },
        })
    }
    // Ghost assignments are part of the subject. Only the free parameters
    // of an actual assignment belong here, never a proof's cut environment.
    fn ghost_updates(
        &mut self,
        s: &Terms,
        block: BlockId,
        point: &p::Point,
        inputs: &Inputs,
        contract: &mut i::Contract,
    ) -> Result<()> {
        for (&ordinal, updates) in &point.updates {
            for (name, &term) in updates {
                if contract.stream.is_some() && matches!(name.as_str(), CURSOR | STATE) {
                    continue;
                }
                let used: HashSet<_> = s.topological(&[term]).into_iter().collect();
                let mut map = inputs.map.clone();
                let mut parameters = vec![];
                let mut parameter = |t, src| -> Result<()> {
                    if used.contains(&t) && !map.contains_key(&t) {
                        let x = self.mutable(dag::sort(s.sort(t))?);
                        map.insert(t, x);
                        parameters.push((self.id(x), src));
                    }
                    Ok(())
                };
                for (reg, &t) in point.state.registers() {
                    parameter(t, m::Source::Register(reg.0))?;
                }
                for (id, &t) in point.state.values() {
                    parameter(t, m::Source::Ssa(id.0))?;
                }
                for (slot, &t) in point.state.ghosts().slots() {
                    if let Some(&j) = inputs.names.get(slot) {
                        parameter(t, m::Source::Ghost(j))?;
                    }
                }
                contract.updates.push(i::GhostUpdate {
                    block: block.0,
                    ordinal: ordinal.try_into().map_err(invalid)?,
                    slot: *inputs.names.get(name).ok_or(Error::InvalidContext)?,
                    parameters,
                    value: self.template(s, term, &map)?,
                });
            }
        }
        Ok(())
    }
    fn plan(
        &mut self,
        s: &Terms,
        summary: &CheckedSummary,
        inputs: Annotations,
        sub: &segment::Subject<'_>,
    ) -> Result<Plan> {
        let seed = if let Some(proof) = summary.inhabitation() {
            self.template(s, proof.seed().predicate(s)?, &inputs.map)?
        } else {
            sub.body.domain.ok_or(Error::InvalidTerm)?
        };
        let mut cuts = vec![];
        let mut hints = BTreeMap::new();
        for (&block, point) in summary.0.points.iter().filter(|(_, point)| point.cut) {
            let (cut, indices) = self.point(s, block, point, &inputs, sub)?;
            cuts.push(cut);
            if !indices.is_empty() {
                hints.insert(block.0, indices);
            }
        }
        Ok(Plan {
            seed,
            cuts,
            hints,
            consume: inputs.consume,
        })
    }
    fn point(
        &mut self,
        s: &Terms,
        block: BlockId,
        point: &p::Point,
        inputs: &Annotations,
        sub: &segment::Subject<'_>,
    ) -> Result<(Cut, Vec<X>)> {
        let mut env = sub.body.entry.clone();
        let mut map = inputs.map.clone();
        let mut local = |t: Term| -> Result<X> {
            if let Some(&v) = map.get(&t) {
                return Ok(v);
            }
            let v = self.mutable(dag::sort(s.sort(t))?);
            map.insert(t, v);
            Ok(v)
        };
        for (dst, &t) in env.regs.iter_mut().zip(point.state.registers().values()) {
            *dst = local(t)?;
        }
        env.ssa.clear();
        for (&v, &t) in point.state.values() {
            env.ssa.push((v.0, local(t)?));
        }
        env.memory[0] = local(point.state.ram())?;
        for (name, &t) in point.state.ghosts().slots() {
            if let Some(&idx) = inputs.names.get(name) {
                env.ghosts[idx as usize] = local(t)?;
            }
        }
        let stream = if sub.contract.stream.is_some() {
            Some(StreamPoint {
                cursor: local(point.state.ghost(CURSOR)?)?,
                state: local(point.state.ghost(STATE)?)?,
            })
        } else {
            None
        };
        let mut rank = vec![];
        let mut assertions = vec![];
        for r in &point.rank {
            let [value, defined] = r.roots(s)?;
            let value = self.template(s, value, &map)?;
            let w = self.width(value);
            // Rank by the word's natural value. Definedness of the entire
            // source arithmetic (including unused tuple tails) is invariant.
            assertions.push(self.template(s, defined, &map)?);
            rank.push(
                if matches!(
                    self.node(value).op,
                    Op::Var(_) | Op::Bits(_) | Op::Extract { .. }
                ) {
                    value
                } else {
                    self.app(
                        bv(w),
                        Op::Extract {
                            low: 0,
                            high: w - 1,
                        },
                        &[value],
                    )
                },
            );
        }
        for (_, t) in point.clauses.assertions() {
            assertions.push(self.template(s, *t, &map)?);
        }
        let invariant = Some(self.and(&assertions));
        let mut universal = self.universals(s, point.clauses.universals(), &map)?;
        if sub.body.entry.memory != env.memory {
            let frame = self.frame(sub.body.entry.memory[0], env.memory[0], sub.slices)?;
            universal.push(self.conditional(frame));
        }
        let indices = point
            .candidates
            .iter()
            .map(|h| self.template(s, h.key_term(s), &map))
            .collect::<Result<_>>()?;
        Ok((
            Cut {
                block: block.0,
                env,
                invariant,
                universal,
                rank,
                stream,
            },
            indices,
        ))
    }
}
