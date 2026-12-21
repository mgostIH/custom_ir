//! The only site at which a checked executable can replace a call. Candidate
//! selection and guard queries precede the lowering of any callee effects.
use super::transition::{Engine, Outcome, State, Stop, eq64, low};
use super::*;
use ir_core::ast::{Op, Width};
use sat_smt::Term;
use std::rc::Rc;

mod boundary;
pub(super) use boundary::return_token;
pub(crate) use boundary::stack_range_valid;
mod path;
pub use path::{PathPlan, PathSite};
pub(crate) use path::PathState;
mod ram;
pub use ram::{RamHost, RamPlan};
pub(crate) use ram::RamActivation;
mod eliminate;
pub(super) use eliminate::Producer;
pub(crate) use eliminate::{Elimination, Snapshot};
mod verify;
pub use verify::CallPlan;
pub(crate) use verify::{SiteBinding, return_operand};
#[cfg(test)]
mod tests;

/// The borrow prevents escape, while pointer identity distinguishes two live
/// plans with identical block numbers. Terms are meaningful only in their arena.
#[derive(Debug)]
pub(super) struct PlanOwner<'p> {
    plan: &'p Plan,
    scope: Rc<()>,
    path: Term,
    ram: Term,
    regs: transition::Bank,
}
impl<'p> PlanOwner<'p> {
    pub fn plan(&self) -> &'p Plan {
        self.plan
    }
    fn new(plan: &'p Plan, e: &Engine<'_>, st: &State) -> Self {
        Self {
            plan,
            scope: Rc::clone(&e.scope),
            path: st.path,
            ram: st.ram,
            regs: st.regs.clone(),
        }
    }
    fn validate(&self, plan: &Plan, e: &Engine<'_>, st: &State) -> Result<(), Refusal> {
        if !std::ptr::eq(self.plan, plan) {
            return Err(Refusal::BodyMismatch);
        }
        if !Rc::ptr_eq(&self.scope, &e.scope)
            || (self.path, self.ram, &self.regs) != (st.path, st.ram, &st.regs)
        {
            return Err(Refusal::UnprovedGuard);
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BindingDecision {
    pub invocation: Key<InvocationTag>,
    pub target: Address,
    pub applied: Option<Key<ClaimTag>>,
    pub proof: Option<Key<ProofTag>>,
    pub discharged: bool,
}
#[derive(Debug)]
pub struct ControlClosure {
    subject: Key<SubjectTag>,
    visited: Box<[Address]>,
    extents: Box<[Extent]>,
    decisions: Vec<BindingDecision>,
}
impl ControlClosure {
    pub fn subject(&self) -> Key<SubjectTag> {
        self.subject
    }
    pub fn decisions(&self) -> &[BindingDecision] {
        &self.decisions
    }
    pub fn visited(&self) -> &[Address] {
        &self.visited
    }
    pub fn excludes(&self, at: Address) -> bool {
        !self.visited.contains(&at)
            && !self.extents.iter().any(|e| {
                e.start.context == at.context
                    && at
                        .pc
                        .checked_sub(e.start.pc)
                        .is_some_and(|d| d < e.bytes.get())
            })
    }
}

/// Candidate plans never supply the live program identity or the caller's
/// domain. Those come from the unmodified resolver, including on fallback.
pub struct Transition<'a> {
    pub(super) bodies: &'a OriginalBodies,
    plans: Vec<&'a Plan>,
    unavailable: BTreeSet<Address>,
}
impl<'a> Transition<'a> {
    pub fn new(bodies: &'a OriginalBodies) -> Self {
        Self {
            bodies,
            plans: vec![],
            unavailable: BTreeSet::new(),
        }
    }
    pub fn with_plan(mut self, plan: &'a Plan) -> Self {
        self.plans.push(plan);
        self
    }
    /// A lowerer can know the original identity but lack support for executing
    /// that body on the residual arm. This only removes authority.
    pub fn without_fallback(mut self, target: Address) -> Self {
        self.unavailable.insert(target);
        self
    }
    pub fn check_model(&self, model: &OwnedVerifiedFunction) -> Result<(), Refusal> {
        let f = model.function();
        if f.blocks.iter().any(|b| {
            matches!(b.term, ir_core::ast::Term::Call { .. })
                || b.insts.iter().any(|i| matches!(i.op, Op::Havoc(_) | Op::Observe(_)))
        }) {
            return Err(Refusal::UnsupportedOperation);
        }
        let mut e = Engine::new(self)?;
        let entry = e.entry()?;
        let original = e.original(&entry)?;
        if !self.plans.is_empty() || !self.unavailable.is_empty() {
            e.enabled = true;
            let lowered = e.original(&entry)?;
            e.compare(&entry, &original, &lowered)?;
        }
        let result = e.run(self.bodies.entry, f, entry.clone(), BlockId(0), &[])?;
        e.compare(&entry, &original, &result)
    }
    /// Re-establish coverage and transitive control on originals, even when the
    /// executable model hides every nested call. Unmatched exits stay open.
    pub fn check(&self) -> Result<ControlClosure, Refusal> {
        let mut e = Engine::new(self)?;
        let entry = e.entry()?;
        let original = e.original(&entry)?;
        e.closed(&entry, &original)?;
        if !self.plans.is_empty() || !self.unavailable.is_empty() {
            e.enabled = true;
            let lowered = e.original(&entry)?;
            e.compare(&entry, &original, &lowered)?;
        }
        let extents = e
            .visited
            .iter()
            .filter_map(|at| match self.bodies.programs[at].origin() {
                Origin::Machine(m) => Some(m.extents.iter().copied()),
                _ => None,
            })
            .flatten()
            .collect();
        Ok(ControlClosure {
            subject: self.bodies.subject(),
            visited: e.visited.into_iter().collect(),
            extents,
            decisions: e.decisions,
        })
    }
    /// Segment analysis only: there is deliberately no constructor here for an
    /// inductive proof. Modified cells are fresh, not caller-entry assumptions.
    pub fn analyze_cut(
        &self,
        block: BlockId,
        invariant: &Precondition,
    ) -> Result<Vec<BindingDecision>, Refusal> {
        let mut e = Engine::new(self)?;
        let mut state = e.entry()?;
        let mut regs = BTreeSet::new();
        let mut memory = false;
        for (&at, p) in &self.bodies.programs {
            for i in p.original().function().blocks.iter().flat_map(|b| &b.insts) {
                match i.op {
                    Op::WriteReg(r, _) => {
                        regs.insert(r);
                    }
                    Op::WriteMem(_) => memory = true,
                    Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                        return Err(Refusal::UnsupportedOperation);
                    }
                    Op::ReadReg(..) | Op::ReadMem(_) | Op::ReadInput(..) => (),
                    Op::Const(_)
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
                    | Op::ByteSelect
                    | Op::Fp(_) => (),
                    Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) => return Err(Refusal::UnsupportedOperation),
                }
            }
            for plan in &self.plans {
                if let Some(a) = plan.receipt(at) {
                    let effects = &a.statement().claim().effects;
                    memory |= effects.writes != WriteEffect::Preserve;
                    regs.extend(
                        state
                            .regs
                            .keys()
                            .filter(|&&r| effects.registers.effect(r) != RegisterEffect::Preserve),
                    );
                }
            }
        }
        for r in regs {
            let cell = state.regs.get_mut(&r).ok_or(Refusal::HostMismatch)?;
            let n = e.s.width(*cell);
            *cell = e.s.declare_bv(&format!("cut_{}", r.0), n);
        }
        if memory {
            e.may_write(&mut state, &ByteFootprint::All)?;
        }
        let inv = e.assumptions(&state, invariant)?;
        state.path = e.s.and2(state.path, inv);
        if !e.feasible(state.path)? {
            return Err(Refusal::UnprovedGuard);
        }
        e.enabled = true;
        let at = self.bodies.entry;
        e.active.push(at);
        let paths = e.run(
            at,
            self.bodies.programs[&at].original().function(),
            state.clone(),
            block,
            &[],
        )?;
        e.cover(&state, &paths)?;
        Ok(e.decisions)
    }
}

impl Engine<'_> {
    pub fn closed(&mut self, entry: &State, paths: &[Outcome]) -> Result<(), Refusal> {
        let b = self.plan.bodies;
        let p = &b.programs[&b.entry];
        for end in paths {
            match end.stop {
                Stop::Indirect(..) => {
                    let expected = b.domain.target.ok_or(Refusal::OpenControl)?;
                    self.machine_return(p, p.boundary().ok_or(Refusal::AbiMismatch)?, expected.into(), entry, end)?;
                }
                Stop::Return(_) if p.machine_body().is_some() => return Err(Refusal::OpenControl),
                Stop::Return(_) | Stop::Fault(..) | Stop::Trap(_) => (),
            }
        }
        Ok(())
    }
    pub fn call(
        &mut self,
        caller: Address,
        block: BlockId,
        context: Term,
        target: Term,
        st: &State,
    ) -> Result<Vec<Outcome>, Refusal> {
        let b = self.plan.bodies;
        if self.active.len() >= wire::MAX_DEPTH {
            return Err(Refusal::Budget("call depth"));
        }
        let mut out = Vec::new();
        let mut residual = st.path;
        let context = low(&mut self.s, context, 32);
        let target = low(&mut self.s, target, 64);
        for (&at, p) in &b.programs {
            let ctx = eq64(&mut self.s, context, u64::from(at.context.0));
            let pc = eq64(&mut self.s, target, at.pc);
            let matched = self.s.and2(ctx, pc);
            let path = self.s.and2(residual, matched);
            if !self.feasible(path)? {
                continue;
            }
            let other = self.s.not(matched);
            residual = self.s.and2(residual, other);
            if self.active.contains(&at) {
                return Err(Refusal::CyclicDependency);
            }
            let invocation = b.invocation(caller, block, at)?;
            self.active.push(at);
            let mut arm = st.clone();
            arm.path = path;
            if let Some(host) = &mut self.path_host {
                host.stack.push(CallOccurrence { site: *invocation.site(), occurrence: 0 });
            }
            let ends = self.bind(&invocation, p, &arm)?;
            if let Some(host) = &mut self.path_host { host.stack.pop(); }
            self.active.pop();
            self.cover(&arm, &ends)?;
            out.extend(ends);
        }
        if self.feasible(residual)? {
            return Err(Refusal::UnavailableComplement);
        }
        Ok(out)
    }
    fn bind(
        &mut self,
        inv: &Invocation,
        p: &Program,
        entry: &State,
    ) -> Result<Vec<Outcome>, Refusal> {
        let at = p.entry();
        let b = self.plan.bodies;
        self.visited.insert(at);
        if !self.enabled {
            let paths = self.run(at, p.original().function(), entry.clone(), BlockId(0), &[])?;
            return self.resume(inv, p, entry, paths);
        }
        let mut claims = BTreeMap::new();
        for &plan in &self.plan.plans {
            let Some(Admission::Closed(c)) = plan.receipt(at) else {
                continue;
            };
            let (o, d) = plan.contract(at).ok_or(Refusal::HostMismatch)?;
            // Reconstruct the entire dependency closure, not just the first
            // block. No image, descendant or ABI drift behind a matching key.
            let source = plan.originals(at)?;
            for (addr, expected) in &source.programs {
                let live = b.programs.get(addr).ok_or(Refusal::BodyMismatch)?;
                if Subject::new(live, o, &[], &[])?.id()
                    != Subject::new(expected, o, &[], &[])?.id()
                {
                    return Err(Refusal::BodyMismatch);
                }
            }
            let mut host = o.host.clone();
            host.mapping = b.observation.host.mapping;
            if host != b.observation.host
                || d.gba != b.domain.gba
                || d.regions.len() != b.domain.regions.len()
                || d.regions.iter().zip(&b.domain.regions).any(|(x, y)| {
                    (x.span, &x.kind, x.bytes.len()) != (y.span, &y.kind, y.bytes.len())
                })
            {
                return Err(Refusal::HostMismatch);
            }
            if c.statement().claim().exits.termination != Termination::Total
                || d.target
                    .map(Address::from)
                    .is_some_and(|a| a != inv.site().resume)
            {
                continue;
            }
            claims.insert((c.statement().id(), c.evidence().root()), (plan, c, d));
        }
        let mut rest = entry.clone();
        let mut ends = Vec::new();
        let projection = ProjectionProof {
            observation: b.observation.clone(),
        };
        for (_, (plan, c, d)) in claims {
            let pre = self.domain(&rest, d)?;
            let guard = self.assumptions(&rest, c.statement().domain())?;
            let pre = self.s.and2(pre, guard);
            let yes = self.s.and2(rest.path, pre);
            if !self.feasible(yes)? {
                continue;
            }
            let not = self.s.not(pre);
            let no = self.s.and2(rest.path, not);
            let discharged = !self.feasible(no)?;
            let mut taken = rest.clone();
            if !discharged {
                taken.path = yes;
            }
            let owner = PlanOwner::new(plan, self, &taken);
            let binding = Binding::Apply(Application {
                receipt: c,
                invocation: inv,
                projection: &projection,
                owner,
            });
            self.decisions.push(BindingDecision {
                invocation: inv.id(),
                target: at,
                applied: Some(c.statement().id()),
                proof: Some(c.evidence().root()),
                discharged,
            });
            ends.extend(self.lower(binding, Some(plan), taken)?);
            if discharged {
                return Ok(ends);
            }
            rest.path = no;
        }
        self.decisions.push(BindingDecision {
            invocation: inv.id(),
            target: at,
            applied: None,
            proof: None,
            discharged: false,
        });
        let fallback = if self.plan.unavailable.contains(&at) {
            Binding::Inconclusive(Refusal::UnavailableComplement)
        } else {
            Binding::Original(OriginalCall {
                invocation: inv,
                bodies: b,
            })
        };
        ends.extend(self.lower(fallback, None, rest)?);
        Ok(ends)
    }
    fn resume(
        &mut self,
        inv: &Invocation,
        p: &Program,
        entry: &State,
        mut paths: Vec<Outcome>,
    ) -> Result<Vec<Outcome>, Refusal> {
        for end in &mut paths {
            match &end.stop {
                Stop::Return(v) if !v.is_empty() || p.machine_body().is_some() => {
                    return Err(Refusal::AbiMismatch);
                }
                Stop::Indirect(..) if p.machine_body().is_some() => {
                    let boundary = inv.boundary();
                    self.machine_return(
                        p,
                        boundary.return_boundary.ok_or(Refusal::AbiMismatch)?,
                        boundary.continuation.resume,
                        entry,
                        end,
                    )?;
                    end.stop = Stop::Return(vec![]);
                }
                Stop::Return(_) | Stop::Fault(..) | Stop::Trap(_) | Stop::Indirect(..) => (),
            }
        }
        Ok(paths)
    }
    fn lower(
        &mut self,
        binding: Binding<'_, Executable, Closed>,
        owner: Option<&Plan>,
        state: State,
    ) -> Result<Vec<Outcome>, Refusal> {
        let (inv, model) = match binding {
            Binding::Apply(a) => {
                a.owner
                    .validate(owner.ok_or(Refusal::BodyMismatch)?, self, &state)?;
                (a.invocation(), Some(execute(&a).function()))
            }
            Binding::Original(o) => (o.invocation(), None),
            Binding::Inconclusive(reason) => return Err(reason),
        };
        let at = inv.site().linked_target;
        let p = self
            .plan
            .bodies
            .programs
            .get(&at)
            .ok_or(Refusal::UnavailableComplement)?;
        // Enter the fallback directly. Only child sites can bind again.
        let mut paths = self.run(
            at,
            model.unwrap_or(p.original().function()),
            state.clone(),
            BlockId(0),
            &[],
        )?;
        if model.is_some() && p.machine_body().is_some() {
            // Provenance/SSA for a real return can only come from the original.
            // Compare all exit pairs before transporting that boundary fact.
            let original = self.run(at, p.original().function(), state.clone(), BlockId(0), &[])?;
            self.compare(&state, &original, &paths)?;
            self.resume(inv, p, &state, original)?;
            for end in &mut paths {
                if matches!(end.stop, Stop::Indirect(..)) {
                    end.stop = Stop::Return(vec![]);
                }
            }
            return Ok(paths);
        }
        self.resume(inv, p, &state, paths)
    }
}
