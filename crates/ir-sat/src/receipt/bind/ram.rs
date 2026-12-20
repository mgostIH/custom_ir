//! A RAM projection must preserve *all* accesses, including fault prefixes and
//! writes unobserved by the producing specification. Structural identity is a
//! transport proof under either host: the guarded and residual arms coincide.
//! A narrower scalar model never authorizes erasing the original effects.
use super::*;
use arch_common::call::ReturnBoundary;
use ir_core::ast::{Operand, Term as Exit};
use sat_smt::Terms;

#[derive(Debug)]
struct SitePlan {
    invocation: Invocation,
    decision: BindingDecision,
    body: Arc<OwnedVerifiedFunction>,
}

#[derive(Debug)]
pub struct RamPlan {
    pub(crate) bodies: OriginalBodies,
    sites: BTreeMap<(Address, BlockId), SitePlan>,
}

fn contract(root: &Program) -> (Observation, wire::Domain) {
    let domain = wire::Domain {
        registers: vec![],
        regions: vec![],
        gba: false,
        target: None,
    };
    let observation = Observation {
        registers: Box::default(),
        words: Box::default(),
        returned: root.original().function().returns.clone().into(),
        exits: ExitObservation::NormalOnly,
        host: HostContract {
            address: AddressRule::Flat64,
            immutable_write: ImmutableWrite::FaultWholeAccess,
            fault: FaultPolicy::ObservableKind,
            stack: StackPolicy::Flat,
            events: EventPolicy::OrderedHost,
            memory: MemoryObservation::PublicAtEventsAndFinal,
            mapping: domain.key(),
            policy_version: VERSION.memory,
        },
    };
    (observation, domain)
}
impl Plan {
    pub fn ram_calls(&self, root: &Program) -> Result<RamPlan, Refusal> {
        let (obs, d) = contract(root);
        let (bodies, bindings) = self.resolve_sites(root, obs, d)?;
        RamPlan::bind(bodies, bindings, Some(self))
    }
}
impl RamPlan {
    /// Original bodies have no claim, certificate or projection authority.
    pub fn originals(
        root: Program,
        children: impl IntoIterator<Item = Program>,
    ) -> Result<Self, Refusal> {
        let (obs, d) = contract(&root);
        let bodies = OriginalBodies::new(
            root.entry(),
            std::iter::once(root).chain(children),
            obs,
            d,
            Precondition::default(),
        )?;
        let mut bindings = BTreeMap::new();
        for (&owner, p) in &bodies.programs {
            for (i, b) in p.original().function().blocks.iter().enumerate() {
                if let Exit::Call {
                    context: Operand::Imm(cx),
                    target: Operand::Imm(pc),
                    ..
                } = &b.term
                {
                    let at = Address {
                        context: ir_core::ast::ContextId(cx.low_u64() as u32),
                        pc: pc.low_u64(),
                    };
                    if bodies.programs.contains_key(&at) {
                        bindings.insert((owner, BlockId(i as u32)), at);
                    }
                }
            }
        }
        Self::bind(bodies, bindings, None)
    }
    fn bind(
        bodies: OriginalBodies,
        bindings: BTreeMap<(Address, BlockId), Address>,
        plan: Option<&Plan>,
    ) -> Result<Self, Refusal> {
        let mut sites = BTreeMap::new();
        for ((caller, block), target) in bindings {
            let invocation = bodies.invocation(caller, block, target)?;
            let child = &bodies.programs[&target];
            let f = child.original().function();
            if !f.params.is_empty()
                || !f.returns.is_empty()
                || invocation.boundary().return_boundary != child.boundary()
            {
                return Err(Refusal::AbiMismatch);
            }
            let mut decision = BindingDecision {
                invocation: invocation.id(),
                target,
                applied: None,
                proof: None,
                discharged: false,
            };
            let body = if let Some(plan) = plan {
                let Some(Admission::Closed(c)) = plan.receipt(target) else {
                    return Err(Refusal::UnavailableProof);
                };
                let model = &c.statement().claim().model;
                if model.function() == f {
                    decision.applied = Some(c.statement().id());
                    decision.proof = Some(c.evidence().root());
                    Arc::clone(model)
                } else {
                    child.shared_original()
                }
            } else {
                child.shared_original()
            };
            sites.insert(
                (caller, block),
                SitePlan {
                    invocation,
                    decision,
                    body,
                },
            );
        }
        Ok(Self { bodies, sites })
    }
    pub fn original(&self) -> &Function {
        self.bodies.programs[&self.bodies.entry]
            .original()
            .function()
    }
    pub fn decisions(&self) -> impl Iterator<Item = &BindingDecision> {
        self.sites.values().map(|s| &s.decision)
    }
    pub fn resolves(&self, block: BlockId, target: Address) -> bool {
        self.sites
            .get(&(self.bodies.entry, block))
            .is_some_and(|s| s.decision.target == target)
    }
    pub fn closed_transfers(&self) -> Result<(), Refusal> {
        for (&addr, p) in &self.bodies.programs {
            for (n, b) in p.original().function().blocks.iter().enumerate() {
                let id = BlockId(n as u32);
                if crate::prune::synthetic_exit(b) {
                    return Err(Refusal::OpenControl);
                }
                match b.term {
                    Exit::Call { .. } if !self.sites.contains_key(&(addr, id)) => {
                        return Err(Refusal::UnresolvedTarget);
                    }
                    Exit::IndirectJump { .. }
                        if !p
                            .machine_body()
                            .is_some_and(|m| m.ordinary_ret(Site::Term(id))) =>
                    {
                        return Err(Refusal::OpenControl);
                    }
                    Exit::Return(_)
                    | Exit::Call { .. }
                    | Exit::Jump(_)
                    | Exit::BranchIf { .. }
                    | Exit::IndirectJump { .. }
                    | Exit::TrapExit(_) => (),
                }
            }
        }
        Ok(())
    }
    pub(crate) fn functions(&self) -> impl Iterator<Item = &Function> {
        self.bodies
            .programs
            .values()
            .map(|p| p.original().function())
    }
    pub(crate) fn root(&self) -> Address {
        self.bodies.entry
    }
    pub(crate) fn validate(&self, root: &Function) -> Result<(), String> {
        if !std::ptr::eq(root, self.original()) {
            return Err("contract: RAM application owner mismatch".into());
        }
        Ok(())
    }
    pub(crate) fn enter(
        &self,
        owner: Address,
        block: BlockId,
        regs: &transition::Bank,
        ram: Term,
    ) -> Option<RamActivation> {
        let site = self.sites.get(&(owner, block))?;
        let target = site.decision.target;
        let mut saved = BTreeMap::new();
        if let Some(m) = self.bodies.programs[&target].machine_body() {
            saved.insert(m.sp, regs[&m.sp]);
            if let ReturnBoundary::Link { reg, .. } | ReturnBoundary::Interwork { reg } =
                site.invocation.boundary().return_boundary
            {
                saved.insert(reg, regs[&reg]);
            }
        }
        Some(RamActivation {
            owner,
            block,
            target,
            saved,
            ram,
        })
    }
    pub(crate) fn function(&self, call: &RamActivation) -> &Function {
        self.sites[&(call.owner, call.block)].body.function()
    }
    pub(crate) fn boundary_registers(&self) -> impl Iterator<Item = (RegId, Width)> + '_ {
        self.sites.values().flat_map(|site| {
            let m = self.bodies.programs[&site.decision.target].machine_body();
            let link = match site.invocation.boundary().return_boundary {
                ReturnBoundary::Interwork { reg } | ReturnBoundary::Link { reg, .. } => Some(reg),
                ReturnBoundary::StackSlot { .. } | ReturnBoundary::IrReturn => None,
            };
            m.into_iter().flat_map(move |m| {
                std::iter::once(m.sp)
                    .chain(link)
                    .map(|r| (r, m.registers[&r]))
            })
        })
    }
}

pub(crate) struct RamActivation {
    pub owner: Address,
    pub block: BlockId,
    pub target: Address,
    saved: transition::Bank,
    ram: Term,
}
impl RamActivation {
    pub fn machine(&self) -> bool {
        !self.saved.is_empty()
    }
    pub fn resume(&self, plan: &RamPlan) -> Address {
        plan.sites[&(self.owner, self.block)]
            .invocation
            .site()
            .resume
    }
    pub fn condition(
        &self,
        plan: &RamPlan,
        s: &mut Terms,
        block: BlockId,
        jump: (Term, Term),
        end: (&transition::Bank, Term),
        value: impl FnOnce(&mut Terms, &Operand) -> Result<Term, Refusal>,
    ) -> Result<Term, Refusal> {
        let boundary = plan.sites[&(self.owner, self.block)].invocation.boundary();
        boundary::return_condition(
            s,
            &plan.bodies.programs[&self.target],
            boundary.return_boundary,
            boundary.continuation.resume,
            Site::Term(block),
            jump,
            (&self.saved, self.ram),
            end,
            false,
            value,
        )
    }
}
