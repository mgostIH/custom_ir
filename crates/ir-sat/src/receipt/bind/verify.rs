//! Immutable site bindings for the spec backend. The checked projection has a
//! residual: every original instruction executes, including nested calls and
//! memory events. A transported output must equal its original at the actual
//! site. This is a new miter obligation, never an assumption about SP or LR.
use super::*;
use crate::spec::Contract;
use ir_core::ast::{ContextId, Operand, Term as Exit};

#[derive(Debug)]
pub struct CallPlan {
    pub(crate) bodies: OriginalBodies,
    sites: BTreeMap<(Address, BlockId), SiteBinding>,
    premises: BTreeSet<PremiseId>,
}
#[derive(Debug)]
pub(crate) struct SiteBinding {
    pub invocation: Invocation,
    pub program: Program,
    pub model: Arc<OwnedVerifiedFunction>,
    pub guards: Vec<(RegId, Width, Bits, Bits)>,
    pub projected: usize,
    pub prologue_len: usize,
    pub decision: BindingDecision,
    pub partial: bool,
}
/// A matching destination alone is not a return. Both root and nested
/// activations must consume the authentic, complete return operand.
pub(crate) fn return_operand(program: &Program, block: BlockId) -> Option<&Operand> {
        use arch_common::call::{ReturnStorage, TokenRule};
        use ir_core::verified::DefSite;
        let original = program.original();
        let f = original.function();
        let Exit::IndirectJump { context, target } = &f.blocks.get(block.0 as usize)?.term else {
            return None;
        };
        let def = |arg: &Operand| {
            let Operand::Value(id) = arg else { return None };
            let DefSite::InstResult { block, inst } = original.value_def(*id)?.site else {
                return None;
            };
            Some(&f.blocks[block.0 as usize].insts[inst])
        };
        let boundary = program.boundary()?;
        match boundary.storage() {
            ReturnStorage::Link { reg } if matches!(boundary.rule(), TokenRule::Interwork { .. }) => super::return_token(context, target, reg, def),
            ReturnStorage::Link { reg } => def(target)
                .is_some_and(|i| i.op == ir_core::ast::Op::ReadReg(reg, Width::B64))
                .then_some(target),
            ReturnStorage::Stack { adjust: 8, .. } => program.machine_body()?
                .ordinary_ret(Site::Term(block)).then_some(target),
            ReturnStorage::Stack { .. } => None,
        }
}
type Sites = BTreeMap<(Address, BlockId), Address>;

impl Plan {
    pub fn calls(&self, root: &Program, c: &Contract) -> Result<CallPlan, Refusal> {
        let d = interface::domain(c)?;
        let obs = interface::observation_for(c, &d, root.original().function(), root.machine())?;
        let premises = Precondition { conjuncts: interface::entry_guards(root.original().function(), c)?.into() };
        let (mut bodies, sites) = self.resolve_sites(root, obs, d, premises)?;
        bodies.bind_args(&c.binary_args);
        self.bind_verification(bodies, sites)
    }

    pub(super) fn resolve_sites(&self, root: &Program, obs: Observation, d: wire::Domain, premises: Precondition)
        -> Result<(OriginalBodies, Sites), Refusal> {
        let (selected, sites) = self.select_sites(root, &d)?;
        let bodies = OriginalBodies::new(root.entry(), selected.into_values(), obs, d, premises)?;
        Ok((bodies, sites))
    }

    pub(super) fn select_sites(&self, root: &Program, d: &wire::Domain)
        -> Result<(BTreeMap<Address, Program>, Sites), Refusal> {
        let mut selected = BTreeMap::new();
        let mut pending = vec![root];
        let mut sites = BTreeMap::new();
        while let Some(p) = pending.pop() {
            if selected.contains_key(&p.entry()) {
                continue;
            }
            selected.insert(p.entry(), p.clone());
            for (i, b) in p.original().function().blocks.iter().enumerate() {
                let Exit::Call {
                    context: Operand::Imm(cx),
                    target: Operand::Imm(t),
                    ..
                } = &b.term
                else {
                    continue;
                };
                let target = Address {
                    context: ContextId(cx.low_u64() as u32),
                    pc: t.low_u64(),
                };
                if target == root.entry() {
                    return Err(Refusal::CyclicDependency);
                }
                let Some(child) = self.programs.get(&target) else {
                    continue;
                };
                if !child.original().function().params.is_empty() || !child.original().function().returns.is_empty() {
                    return Err(Refusal::UnsupportedObservation);
                }
                pending.push(child);
                sites.insert((p.entry(), BlockId(i as u32)), target);
            }
        }
        // A register is one cell throughout the activation stack, including
        // residuals and guards that may mention cells absent from the caller.
        let mut widths: BTreeMap<_, _> = d.registers.iter().map(|r| (r.reg, r.width)).collect();
        let mut cell = |r, w| {
            if widths.insert(r,w).is_some_and(|prior| prior != w) {
                return Err(Refusal::AbiMismatch);
            }
            Ok(())
        };
        for (&at, p) in &selected {
            let model = if at != root.entry() {
                for r in &self.contracts[&at].1.registers { cell(r.reg, r.width)?; }
                Some(self.receipts[&at].statement().claim().model.function())
            } else { None };
            for f in std::iter::once(p.original().function()).chain(model) {
                for i in f.blocks.iter().flat_map(|b| &b.insts) {
                    if let Op::ReadReg(r,w) | Op::WriteReg(r,w) = i.op { cell(r,w)?; }
                }
            }
        }
        Ok((selected, sites))
    }

    fn bind_verification(&self, bodies: OriginalBodies, sites: Sites) -> Result<CallPlan, Refusal> {
        let mut bindings = BTreeMap::new();
        let mut premises = BTreeSet::new();
        for ((caller, block), target) in sites {
            let invocation = bodies.invocation(caller, block, target)?;
            let child = &self.programs[&target];
            let receipt = &self.receipts[&target];
            premises.extend(receipt.premises());
            let (o, dom) = &self.contracts[&target];
            if o.host.address != bodies.observation.host.address || o.host.events != bodies.observation.host.events {
                return Err(Refusal::HostMismatch);
            }
            let claim = receipt.statement().claim();
            let checked = self.interfaces.get(&target);
            // A relative ROM cannot be compared at plan construction. Execute
            // the original against the caller's live map, without importing
            // any child initialization or readonly assumptions.
            let relative_rom = dom.regions.iter().any(|r| r.kind == wire::RegionKind::ReadOnly
                && !matches!(r.span.base, Base::Absolute(_)));
            let projected = if relative_rom || dom.requires.is_some() || Arc::ptr_eq(&claim.model, &child.shared_original()) {
                0
            } else {
                checked.map_or(0, |iface| iface.contract.outputs.len())
            };
            for segment in dom.regions.iter().filter(|r| projected != 0 && r.kind == wire::RegionKind::ReadOnly) {
                let seg_base = segment.absolute_base()?;
                for (i, &byte) in segment.bytes.iter().enumerate() {
                    let a = seg_base.checked_add(i as u64).ok_or(Refusal::MappingMismatch)?;
                    let n = bodies.domain.regions.partition_point(|r| r.absolute_base().is_ok_and(|b| b <= a));
                    if n == 0 {
                        return Err(Refusal::MappingMismatch);
                    }
                    let parent = &bodies.domain.regions[n - 1];
                    let parent_base = parent.absolute_base()?;
                    if parent.kind != wire::RegionKind::ReadOnly
                        || parent.bytes.get((a - parent_base) as usize) != Some(&byte)
                    {
                        return Err(Refusal::MappingMismatch);
                    }
                }
            }
            let model = if projected == 0 {
                child.shared_original()
            } else {
                Arc::clone(&claim.model)
            };
            let mut guards = Vec::new();
            for r in &dom.registers {
                // The scalar argument guard splits the application. Non-input
                // facts (including fixed proof-point controls) are NOT assumed:
                // the residual checks the projection again at this invocation.
                let keep = !matches!(r.init, wire::RegisterInit::Full)
                    && (projected == 0
                        || checked.is_some_and(|i| {
                            i.contract
                                .spec_args
                                .iter()
                                .any(|arg| matches!(arg, crate::spec::Source::Register(id) if *id == r.reg))
                        }));
                if !keep {
                    continue;
                }
                let (lo, hi) = match &r.init {
                    wire::RegisterInit::Full => unreachable!(),
                    wire::RegisterInit::Fixed { bytes } => {
                        let b = wire::decode_bits_le(r.width, bytes)?;
                        (b.clone(), b)
                    }
                    wire::RegisterInit::Range { lo, hi } => (
                        wire::decode_bits_le(r.width, lo)?,
                        wire::decode_bits_le(r.width, hi)?,
                    ),
                };
                guards.push((r.reg, r.width, lo, hi));
            }
            let decision = BindingDecision {
                invocation: invocation.id(),
                target,
                applied: Some(receipt.statement().id()),
                proof: Some(receipt.root()),
                discharged: false,
            };
            bindings.insert(
                (caller, block),
                SiteBinding {
                    invocation,
                    program: child.clone(),
                    model,
                    guards,
                    projected,
                    prologue_len: checked.map_or(0, |iface| iface.contract.spec_args.len() + iface.spec.function().blocks[0].insts.len()),
                    decision,
                    partial: claim.exits.termination == Termination::Partial,
                },
            );
        }
        Ok(CallPlan {
            bodies,
            sites: bindings,
            premises,
        })
    }
}
impl CallPlan {
    pub fn premises(&self) -> &BTreeSet<PremiseId> { &self.premises }
    pub fn decisions(&self) -> impl Iterator<Item = &BindingDecision> {
        self.sites.values().map(|b| &b.decision)
    }
    pub(crate) fn root(&self) -> Address {
        self.bodies.entry
    }
    pub(crate) fn site(&self, at: Address, block: BlockId) -> Option<&SiteBinding> {
        self.sites.get(&(at, block))
    }
    pub(crate) fn partial(&self) -> bool {
        self.sites.values().any(|b| b.partial)
    }
    pub(crate) fn validate(&self, f: &Function, c: &Contract) -> Result<(), Refusal> {
        if ir_key(f) != ir_key(self.bodies.programs[&self.root()].original().function()) {
            return Err(Refusal::BodyMismatch);
        }
        let d = interface::domain(c)?;
        let machine = self.bodies.programs[&self.root()].machine();
        if d != self.bodies.domain || self.bodies.binary_args.as_ref() != c.binary_args
            || interface::observation_for(c, &d, f, machine)?.id() != self.bodies.observation.id() {
            return Err(Refusal::HostMismatch);
        }
        Ok(())
    }
    pub(crate) fn effects(&self, block: BlockId) -> impl Iterator<Item = &Function> {
        let mut visited = BTreeSet::new();
        let mut work: Vec<_> = self
            .site(self.root(), block)
            .map(|b| b.program.entry())
            .into_iter()
            .collect();
        while let Some(at) = work.pop() {
            if visited.insert(at) {
                work.extend(
                    self.sites
                        .range((at, BlockId(0))..=(at, BlockId(u32::MAX)))
                        .map(|(_, b)| b.program.entry()),
                );
            }
        }
        visited
            .into_iter()
            .map(|at| self.bodies.programs[&at].original().function())
    }
}
