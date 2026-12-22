//! Rebuild complete-run miters, never solver status strings. Register ranges
//! and variable initial memory bits are the only free inputs of this profile.
use super::{admit::Store, *};
use crate::spec::{self, Certificate, ExactLimits, Output, Verdict};
use ir_core::ast::{Endian, Op, Operand, Term};
use sat_types::dimacs::{ParseOptions, parse_dimacs};
use std::borrow::Cow;
use wire::{ExactRecord, Obligation, RegionKind};
const SOLVER: &str = include_str!("../../../../sat_solver.rev");
const CHECK_WORK: u64 = 1 << 34;
const CASE_LIMIT: u64 = 1 << 20;

pub(super) struct Task<'a> {
    request: &'a Request,
    binary: &'a Function,
    model: Cow<'a, Function>,
    pub contract: spec::Contract,
    pub precise: bool,
    range_guards: usize,
    pub statement: Statement<Executable>,
    pub observation: Observation,
}

fn guard(domain: &wire::Domain) -> Result<Precondition, Refusal> {
    let widths = domain.registers.iter().map(|r| (r.reg, r.width)).collect();
    let mut conjuncts = Vec::new();
    for entry in &domain.registers {
        let width = entry.width;
        let (lo, hi) = match &entry.init {
            wire::RegisterInit::Full => continue,
            wire::RegisterInit::Fixed { bytes } => {
                let b = wire::decode_bits_le(width, bytes)?;
                (b.clone(), b)
            }
            wire::RegisterInit::Range { lo, hi } => (
                wire::decode_bits_le(width, lo)?,
                wire::decode_bits_le(width, hi)?,
            ),
        };
        let predicate = ir_core::text::parse(&format!(
            "fn @range(%x:{width}) -> bv1 {{ entry:
            %a:bv1 = ule {lo}:{width}, %x
            %b:bv1 = ule %x, {hi}:{width}
            %ok:bv1 = and %a, %b
            ret %ok
        }}"
        ))?;
        let body = OwnedVerifiedFunction::verify(predicate).map_err(|e| Refusal::Invalid(e.to_string()))?;
        let source = ValueSource::Register {
            when: Moment::Entry,
            reg: entry.reg,
        };
        conjuncts.push(Requirement::Predicate(Predicate::check(
            Arc::new(body),
            Box::new([source]),
            Moment::Entry,
            &widths,
            &[],
        )?));
    }
    Ok(Precondition {
        conjuncts: conjuncts.into(),
    })
}

// A machine target remains an indirect exit, not a certified return. The spec
// backend expects a bare return on the model side; remove only identical,
// constant target/context pairs after explicitly checking the exit contract.
fn lower_model(r: &Request) -> Result<Cow<'_, Function>, Refusal> {
    let f = r.model.function();
    if f.blocks
        .iter()
        .any(|b| matches!(b.term, Term::Call { .. }) || b.insts.iter().any(|i| matches!(i.op, Op::Havoc(_) | Op::Observe(_))))
    {
        return Err(Refusal::UnsupportedOperation);
    }
    match (r.program.origin(), r.domain.target) {
        (Origin::SuppliedIr { .. }, None) => Ok(Cow::Borrowed(f)),
        (Origin::Machine(_), Some(pc)) => {
            let mut model = f.clone();
            for b in &mut model.blocks {
                match &b.term {
                    Term::IndirectJump {
                        context: Operand::Imm(c),
                        target: Operand::Imm(t),
                    } if c.low_u64() as u32 == pc.0 && t.low_u64() == pc.1 => b.term = Term::Return(vec![]),
                    Term::BranchIf { .. } | Term::Jump(_) => {}
                    Term::IndirectJump { .. } | Term::Call { .. } | Term::TrapExit(_) | Term::Return(_) => {
                        return Err(Refusal::OpenControl);
                    }
                }
            }
            Ok(Cow::Owned(model))
        }
        (Origin::Machine(_), None) | (Origin::SuppliedIr { .. }, Some(_)) => Err(Refusal::HostMismatch),
    }
}

impl<'a> Task<'a> {
    pub fn new(
        r: &'a Request,
        binary: &'a Function,
        links: &[wire::Dependency],
        premises: &mut BTreeSet<PremiseId>,
        plan: &Plan,
    ) -> Result<Self, Refusal> {
        let domain = &r.domain;
        interface::validate_registers(domain)?;
        if r.interface.is_none() && domain.requires.is_some() {
            return Err(Refusal::Invalid("domain preconditions require an interface verification request".into()));
        }
        if !domain.registers.is_sorted_by(|l, r| l.reg < r.reg)
            || !domain.regions.is_sorted_by(|l, r| l.span <= r.span)
        {
            return Err(Refusal::Invalid("noncanonical domain".into()));
        }
        if domain
            .regions
            .iter()
            .try_fold(0usize, |n, v| n.checked_add(v.bytes.len()))
            .is_none_or(|n| n > ExactLimits::default().max_bytes)
        {
            return Err(Refusal::Budget("mapped bytes"));
        }
        if (r.method == ExactMethod::ExactInductive) == r.loops.is_empty()
            || !r.loops.is_sorted_by(|a, b| a.header < b.header)
        {
            return Err(Refusal::Invalid("method and cuts disagree".into()));
        }
        let model = match &r.interface {
            Some(i) => {
                if interface::domain(&i.contract)? != r.domain
                    || !Arc::ptr_eq(&r.model, &r.program.shared_original())
                {
                    return Err(Refusal::BodyMismatch);
                }
                Cow::Borrowed(i.spec.function())
            }
            None => lower_model(r)?,
        };
        if r.interface.is_none()
            && (!binary.params.is_empty() || !model.params.is_empty() || model.returns != binary.returns)
        {
            return Err(Refusal::UnsupportedObservation);
        }
        let bus = if domain.gba { spec::Bus::Gba } else { spec::Bus::Flat };
        let mut c = spec::Contract {
            binary_bus: bus,
            spec_bus: bus,
            binary_exit: domain
                .target
                .map_or(spec::BinaryExit::Return, |p| spec::BinaryExit::Indirect(p.into())),
            loops: r.loops.clone(),
            ..Default::default()
        };
        let mut entries = BTreeMap::new();
        for entry in &domain.registers {
            let init = interface::to_word_init(entry)?;
            c.registers.insert(entry.reg, init);
            c.outputs.push((Output::Register(entry.reg), Output::Register(entry.reg)));
            entries.insert(entry.reg, RegisterEffect::Defined);
        }
        for f in [binary, model.as_ref()] {
            for i in f.blocks.iter().flat_map(|b| &b.insts) {
                if r.interface.is_none()
                    && let Op::ReadReg(reg, w) | Op::WriteReg(reg, w) = i.op
                    && c.registers.get(&reg).map(spec::WordInit::width) != Some(w)
                {
                    return Err(Refusal::UnsupportedObservation);
                }
            }
        }
        for i in 0..binary.returns.len() {
            c.outputs.push((Output::Return(i), Output::Return(i)));
        }
        let mut words = Vec::new();
        let mut writes = Vec::new();
        let mut reads = Vec::new();
        for region in &domain.regions {
            region.validate().map_err(Refusal::Invalid)?;
            let span = region.span;
            if region.kind != RegionKind::MmioWrite {
                reads.push(span);
            }
            if region.kind != RegionKind::ReadOnly {
                writes.push(span);
            }
            if r.interface.is_none() && matches!(region.kind, RegionKind::Ram | RegionKind::ObservedRam) {
                words.push(span);
                for i in 0..region.bytes.len() {
                    let displacement = span.displacement.checked_add(i as i64).ok_or(Refusal::MappingMismatch)?;
                    let out = Output::Memory(spec::MemoryWord {
                        span: ByteSpan { displacement, len: std::num::NonZeroU64::MIN, ..span },
                        endian: Endian::Little,
                    });
                    c.outputs.push((out, out));
                }
            }
            c.regions.push(super::region(region)?);
        }
        let mut requirements = guard(domain)?.conjuncts.into_vec();
        let range_guards = requirements.len();
        let observation = if let Some(i) = &r.interface {
            c = i.contract.clone();
            requirements.extend(interface::entry_guards(binary, &c)?);
            let observation = interface::observation_for(&c, domain, binary, r.program.machine())?;
            c.loops.clone_from(&r.loops);
            if !links.is_empty() {
                c.calls = Some(Arc::new(plan.calls(&r.program, &c)?));
            }
            for f in std::iter::once(binary).chain(
                c.calls
                    .iter()
                    .flat_map(|calls| (0..binary.blocks.len()).flat_map(|n| calls.effects(BlockId(n as u32)))),
            ) {
                for inst in f.blocks.iter().flat_map(|b| &b.insts) {
                    if let Op::WriteReg(reg, _) = inst.op {
                        entries.insert(reg, RegisterEffect::Defined);
                    }
                }
            }
            observation
        } else {
            Observation {
                registers: entries.keys().copied().collect(),
                words: words.into(),
                returned: binary.returns.clone().into(),
                exits: ExitObservation::ReturnAndTarget,
                host: HostContract {
                    address: if domain.gba {
                        AddressRule::GbaPhysical
                    } else if r.program.machine() == MachineKind::MipsO32N64 {
                        AddressRule::MipsSignExtended32
                    } else {
                        AddressRule::Flat64
                    },
                    immutable_write: ImmutableWrite::RejectContractViolation,
                    fault: FaultPolicy::RequireCompletion,
                    stack: StackPolicy::Flat,
                    events: EventPolicy::OrderedStores,
                    memory: MemoryObservation::Selected,
                    mapping: domain.key(),
                    policy_version: VERSION.memory,
                },
            }
        };
        if r.interface.is_none() && !links.is_empty() {
            c.calls = Some(Arc::new(plan.calls(&r.program, &c)?));
        }
        if r.interface.is_none() && r.program.machine_body().is_some() {
            c.machine = Some(r.program.clone());
        }
        c.validate(binary, &model)?;
        let mut own = BTreeSet::new();
        for axiom in &r.premises {
            if !own.insert(PremiseId(premise_key(axiom))) {
                return Err(Refusal::Invalid("duplicate premise".into()));
            }
        }
        premises.extend(own);
        if r.program.lift_policy().default_mxcsr {
            premises.insert(PremiseId::default_mxcsr());
        }
        let subject = Subject::new(
            &r.program,
            &observation,
            links,
            &premises.iter().map(|p| p.key()).collect::<Vec<_>>(),
        )?;
        // These proposed bounds become evidence only after Task::check proves
        // every original access, cut and return against them. Fixed targets
        // alone are not authentic machine-return theorems.
        let mut control = ControlEffect::Open;
        let mut precise = false;
        if r.interface.is_some() && r.method != ExactMethod::ExactExhaustive {
            let bounds = spec::producer_bounds(binary, &c)?;
            precise = !bounds.permitted_union;
            reads = bounds.reads;
            writes = bounds.writes;
            for &reg in &c.preserved { entries.insert(reg, RegisterEffect::Preserve); }
            if !matches!(c.binary_exit, spec::BinaryExit::Indirect(_))
                && r.loops.iter().all(|l| l.variant.is_some())
                && !c.calls.as_ref().is_some_and(|p| p.partial()) && premises.is_empty()
                && c.regions.iter().all(|r| matches!(r.kind, spec::RegionKind::Ram | spec::RegionKind::ReadOnly))
            {
                let mut visited = BTreeSet::new();
                let programs = c.calls.iter().flat_map(|p| p.bodies.programs().values());
                for p in std::iter::once(&r.program).chain(programs) {
                    visited.insert(p.entry());
                    if let Origin::Machine(m) = p.origin() {
                        for extent in &m.extents {
                            for i in 0..extent.bytes.get() {
                                let pc = extent.start.pc.checked_add(i).ok_or(Refusal::MappingMismatch)?;
                                visited.insert(Address { pc, ..extent.start });
                            }
                        }
                    }
                }
                control = ControlEffect::Closed(visited.into_iter().collect());
            }
        }
        let effects = Effects {
            reads: ByteFootprint::bounded(reads)?,
            writes: ByteFootprint::bounded(writes)?.into(),
            registers: RegisterEffects { entries },
            escape: EscapeEffect::MayCapture,
            lifetime: LifetimeEffect::MayRetire,
            control,
        };
        effects.validate(true)?;
        let termination =
            if r.loops.iter().all(|l| l.variant.is_some()) && !c.calls.as_ref().is_some_and(|p| p.partial()) {
                Termination::Total
            } else {
                Termination::Partial
            };
        let exits = ExitContract {
            boundary: r.program.boundary(),
            finite: [match c.binary_exit {
                spec::BinaryExit::Indirect(_) => FiniteExit::Indirect,
                spec::BinaryExit::Return | spec::BinaryExit::MachineReturn => FiniteExit::Return,
            }]
            .into(),
            termination,
        };
        let statement = Statement::transition(
            subject,
            Precondition { conjuncts: requirements.into() },
            Executable {
                model: Arc::clone(&r.model),
                effects,
                exits,
            },
        );
        let statement = if let Some(i) = &r.interface {
            i.record()?.bind(statement)
        } else {
            statement
        };
        Ok(Self {
            request: r,
            binary,
            model,
            contract: c,
            precise,
            range_guards,
            statement,
            observation,
        })
    }
    pub fn claim_record(&self, store: &mut Store<'_>) -> Result<wire::ClaimRecord, Refusal> {
        let mut guards = Vec::new();
        // Parameter and stack premises are reconstructed from the interface
        // and original frame. Only range predicates have separate wire IR.
        for requirement in &self.statement.domain().conjuncts[..self.range_guards] {
            let Requirement::Predicate(p) = requirement else {
                return Err(Refusal::UnsupportedOperation);
            };
            let [
                ValueSource::Register {
                    when: Moment::Entry,
                    reg,
                },
            ] = p.arguments()
            else {
                return Err(Refusal::UnsupportedOperation);
            };
            guards.push(wire::Expression {
                body: store.ir(p.body().function())?,
                args: vec![wire::CutValue::Entry(*reg)],
            });
        }
        let mut declarations: Vec<_> = self.request.premises.iter().map(wire::Declaration::from).collect();
        declarations.sort_by_key(|d| d.premise);
        let observation = wire::ObservationRecord {
            profile: if self.request.domain.gba {
                wire::Profile::VerifyGbaPhysical
            } else {
                wire::Profile::VerifyFlat
            },
            registers: self.observation.registers.to_vec(),
            words: self.observation.words.to_vec(),
            returned: self.observation.returned.to_vec(),
        };
        Ok(wire::ClaimRecord {
            interface: if let Some(i) = &self.request.interface {
                store.ir(i.spec.function())?;
                if let Some(req) = &i.contract.requires {
                    for item in &req.conjuncts {
                        if let Requirement::Predicate(p) = item {
                            store.ir(p.body().function())?;
                        }
                    }
                }
                if let Some(p) = &i.contract.postcondition {
                    store.ir(p.body().function())?;
                }
                Some(i.record()?)
            } else {
                None
            },
            id: *self.statement.id().bytes(),
            subject: *self.statement.subject().id().bytes(),
            model: *ir_key(self.request.model.function()).bytes(),
            domain: self.request.domain.clone(),
            guards,
            observation,
            declarations,
            exits: (&self.statement.claim().exits).into(),
            effects: (&self.statement.claim().effects).into(),
        })
    }

    fn exhaustive(&self) -> Result<u64, Refusal> {
        let domain = &self.request.domain;
        let budget = Refusal::Budget("exhaustive domain");
        let mut cases = 1u128;
        let mut multiply = |n: u128| -> Result<(), Refusal> {
            cases = cases
                .checked_mul(n)
                .filter(|&v| v <= u128::from(CASE_LIMIT))
                .ok_or_else(|| budget.clone())?;
            Ok(())
        };
        let mut radices = Vec::with_capacity(domain.registers.len());
        for entry in &domain.registers {
            let (lo, hi) = match &entry.init {
                wire::RegisterInit::Full => {
                    if entry.width.bits() > 64 { return Err(budget); }
                    (0u64, u64::MAX >> (64 - entry.width.bits()))
                }
                wire::RegisterInit::Fixed { bytes } => {
                    let b = wire::decode_bits_le(entry.width, bytes)?;
                    if entry.width.bits() > 64 {
                        radices.push((entry.reg, entry.width, b.clone(), 1u64));
                        continue;
                    }
                    (b.low_u64(), b.low_u64())
                }
                wire::RegisterInit::Range { lo, hi } => {
                    let lo_b = wire::decode_bits_le(entry.width, lo)?;
                    let hi_b = wire::decode_bits_le(entry.width, hi)?;
                    if entry.width.bits() > 64 {
                        let hi_u = hi_b.as_biguint().cloned().unwrap_or_else(|| num_bigint::BigUint::from(hi_b.low_u64()));
                        let lo_u = lo_b.as_biguint().cloned().unwrap_or_else(|| num_bigint::BigUint::from(lo_b.low_u64()));
                        let diff = hi_u - lo_u;
                        let count = u64::try_from(diff).ok()
                            .and_then(|d| d.checked_add(1))
                            .filter(|&n| u128::from(n) <= u128::from(CASE_LIMIT))
                            .ok_or_else(|| budget.clone())?;
                        multiply(u128::from(count))?;
                        radices.push((entry.reg, entry.width, lo_b, count));
                        continue;
                    }
                    (lo_b.low_u64(), hi_b.low_u64())
                }
            };
            let count_u128 = u128::from(hi - lo) + 1;
            multiply(count_u128)?;
            let count = u64::try_from(count_u128).map_err(|_| budget.clone())?;
            radices.push((entry.reg, entry.width, Bits::from_u64(entry.width, lo), count));
        }
        for &(_, free) in domain.regions.iter().flat_map(|r| &r.bytes) {
            multiply(1u128 << free.count_ones())?;
        }
        let cases = cases as u64;
        // The byte enumerator skips inconsistent assignments to aliases.
        // First prove that no admissible layout mixes backing policies;
        // those are invalid contracts, not individual rejected samples.
        if self.contract.dynamic_layout()
            || self.contract.address_rule() == spec::AddressRule::MipsSignExtended32
        {
            spec::check_entry(&self.contract, &spec::solver_config(ExactLimits::default()))?;
        }
        // Exhaustive replay does not enumerate dynamic input/undefined-flag choices.
        let calls = self
            .contract
            .calls
            .iter()
            .flat_map(|plan| plan.bodies.programs().values().map(|p| p.original().function()));
        if std::iter::once(self.binary)
            .chain(calls)
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| &b.insts)
            .any(|inst| matches!(inst.op, Op::ReadInput(..)))
        {
            return Err(Refusal::UnsupportedOperation);
        }
        let mut case = spec::Case {
            registers: BTreeMap::new(),
            memory: domain.regions.iter().map(|r| vec![0; r.bytes.len()]).collect(),
        };
        // Mixed radix, one digit per independent register and per free bit.
        let mut checked = 0u64;
        for index in 0..cases {
            let mut digits = index;
            for (reg, width, lo, radix) in &radices {
                let offset = digits % *radix;
                let value = if *radix == 1 {
                    lo.clone()
                } else {
                    let lo_u = lo.as_biguint().cloned().unwrap_or_else(|| num_bigint::BigUint::from(lo.low_u64()));
                    Bits::from_biguint(*width, lo_u + num_bigint::BigUint::from(offset))
                };
                case.registers.insert(*reg, value);
                digits /= *radix;
            }
            for (region, bytes) in domain.regions.iter().zip(&mut case.memory) {
                for (&(value, mut free), byte) in region.bytes.iter().zip(bytes) {
                    *byte = value;
                    while free != 0 {
                        let bit = free.trailing_zeros();
                        *byte |= ((digits & 1) as u8) << bit;
                        digits >>= 1;
                        free &= free - 1;
                    }
                }
            }
            if self.contract.validate_case(&case).is_err() || !spec::entry_requires_hold(&self.contract, &case)? {
                continue;
            }
            let (left, right) = spec::replay(
                self.binary,
                &self.model,
                &self.contract,
                &case,
                ExactLimits::default().max_blocks as u64,
            )?;
            if left != right {
                return Err(Refusal::UnavailableProof);
            }
            checked += 1;
        }
        if checked == 0 {
            return Err(Refusal::Invalid("unsatisfiable entry precondition".into()));
        }
        Ok(checked)
    }
    pub fn check(
        &self,
        store: &mut Store<'_>,
        stored: Option<&wire::ProofRecord>,
        dependencies: Vec<wire::Dependency>,
        premises: &BTreeSet<PremiseId>,
        force_original: bool,
        telemetry: &mut crate::spec::EliminationTelemetry,
    ) -> Result<wire::ProofRecord, Refusal> {
        use ExactMethod::*;
        let method = self.request.method;
        let mut obligations = vec![
            obligation(ObligationKind::Coverage, None, None),
            obligation(ObligationKind::Postcondition, None, None),
            obligation(ObligationKind::Fault, None, None),
            obligation(ObligationKind::Exit, None, None),
            obligation(ObligationKind::Frame, None, None),
            obligation(ObligationKind::Trace, None, None),
        ];
        if matches!(self.statement.claim().effects.control, ControlEffect::Closed(_)) {
            obligations.push(obligation(ObligationKind::Control, None, None));
        }
        for link in &dependencies {
            for kind in [ObligationKind::Guard, ObligationKind::Projection] {
                obligations.push(Obligation {
                    kind,
                    source: Some(link.block),
                    destination: None,
                    case: None,
                });
            }
        }
        let id = *obligations[0].id(self.statement.id()).bytes();
        let exact = if method == ExactExhaustive {
            ExactRecord::ExactExhaustive {
                obligation: id,
                domain: *self.request.domain.key().bytes(),
                enumerator_version: 1,
                cases: self.exhaustive()?,
            }
        } else {
            let mut trace = Vec::new();
            let limits = ExactLimits {
                drat: method == ExactSatDrat,
                exhaustive_limit: 0,
                force_original,
                ..Default::default()
            };
            let result =
                spec::exact_with_telemetry(self.binary, &self.model, &self.contract, limits, &mut trace, Some(telemetry)).map_err(|e| {
                    if e.contains("budget") || e.contains("limit") {
                        Refusal::Budget("exact solver")
                    } else {
                        Refusal::Invalid(e)
                    }
                })?;
            let certificate = match result {
                Verdict::ProvedEquivalent { certificate }
                    if self.statement.claim().exits.termination == Termination::Total =>
                {
                    certificate
                }
                Verdict::ProvedPartial { certificate }
                    if self.statement.claim().exits.termination == Termination::Partial =>
                {
                    certificate
                }
                Verdict::ProvedEquivalent { .. }
                | Verdict::ProvedPartial { .. }
                | Verdict::Counterexample(_)
                | Verdict::InvariantFailed(_)
                | Verdict::DifferentialPassed { .. } => return Err(Refusal::UnavailableProof),
            };
            match (method, certificate) {
                (ExactSatDrat, Certificate::Drat(proof)) => {
                    let (cnf, drat) = match stored.map(|p| &p.evidence) {
                        Some(EvidenceRecord::Exact(ExactRecord::ExactSatDrat { cnf, drat, .. })) => {
                            (Some(*cnf), Some(*drat))
                        }
                        None => (None, None),
                        Some(_) => return Err(Refusal::UnavailableProof),
                    };
                    let (cnf, dimacs) = store.artifact("cnf", proof.dimacs, cnf)?;
                    let (drat, bytes) = store.artifact("drat", proof.drat, drat)?;
                    check_drat(&dimacs, &bytes, CHECK_WORK)?;
                    ExactRecord::ExactSatDrat {
                        obligation: id,
                        cnf,
                        drat,
                        encoding_version: wire::ENCODING,
                    }
                }
                (ExactSmtUnsat, Certificate::SmtUnsat) => ExactRecord::ExactSmtUnsat {
                    obligation: id,
                    solver_revision: SOLVER.trim().into(),
                    encoding_version: wire::ENCODING,
                },
                (ExactInductive, Certificate::Inductive(proof)) => {
                    if proof
                        .cuts
                        .iter()
                        .copied()
                        .ne(self.request.loops.iter().map(|l| l.header))
                        || proof.termination != (self.statement.claim().exits.termination == Termination::Total)
                        || proof.queries.len() != trace.len()
                        || proof
                            .queries
                            .iter()
                            .any(|q| !matches!(q.certificate, Certificate::SmtUnsat))
                    {
                        return Err(Refusal::UnavailableProof);
                    }
                    let cuts = annotations(&self.request.loops, store)?;
                    // Retain even the obligations eliminated by exact rewriting.
                    obligations.push(obligation(ObligationKind::Initiation, None, None));
                    obligations.push(obligation(ObligationKind::UncutCycle, None, None));
                    for cut in &cuts {
                        let from = Some(cut.header);
                        let mut segment = |case| {
                            for kind in [
                                ObligationKind::Consecution,
                                ObligationKind::Frame,
                                ObligationKind::Postcondition,
                                ObligationKind::Fault,
                                ObligationKind::UncutCycle,
                            ] {
                                obligations.push(obligation(kind, from, case));
                            }
                            if proof.termination {
                                obligations.push(obligation(ObligationKind::Termination, from, case));
                            }
                        };
                        if let Some((_, cases)) = &cut.split {
                            for &case in cases {
                                segment(Some(case));
                            }
                            obligations.push(obligation(ObligationKind::SplitRange, from, None));
                        } else {
                            segment(None);
                        }
                    }
                    let children = trace
                        .into_iter()
                        .map(|t| {
                            obligation(
                                match t.obligation {
                                    spec::Obligation::Initiation => ObligationKind::Initiation,
                                    spec::Obligation::Consecution => ObligationKind::Consecution,
                                    spec::Obligation::Termination => ObligationKind::Termination,
                                    spec::Obligation::Postcondition => ObligationKind::Postcondition,
                                    spec::Obligation::Fault => ObligationKind::Fault,
                                    spec::Obligation::SplitRange => ObligationKind::SplitRange,
                                    spec::Obligation::UncutCycle => ObligationKind::UncutCycle,
                                },
                                t.from.map(|i| BlockId(i as u32)),
                                t.case,
                            )
                        })
                        .collect();
                    ExactRecord::ExactInductive {
                        cuts,
                        children,
                        solver_revision: SOLVER.trim().into(),
                    }
                }
                _ => return Err(Refusal::UnavailableProof),
            }
        };
        Ok(wire::ProofRecord {
            format: wire::DAG.into(),
            subject: *self.statement.subject().id().bytes(),
            claim: *self.statement.id().bytes(),
            dependencies,
            premises: premises.iter().map(|p| *p.key().bytes()).collect(),
            obligations,
            evidence: EvidenceRecord::Exact(exact),
        })
    }
}
fn obligation(kind: ObligationKind, source: Option<BlockId>, case: Option<u64>) -> Obligation {
    Obligation {
        kind,
        source,
        destination: None,
        case,
    }
}

pub(super) fn check_drat(dimacs: &[u8], bytes: &[u8], work: u64) -> Result<(), Refusal> {
    let formula = parse_dimacs(dimacs, ParseOptions { relaxed: false }).map_err(|_| Refusal::UnavailableProof)?;
    if bytes != b"0\n" && !bytes.ends_with(b"\n0\n") {
        return Err(Refusal::UnavailableProof);
    }
    let text = std::str::from_utf8(bytes).map_err(|_| Refusal::UnavailableProof)?;
    sat_testkit::rup::check_drat_bounded(&formula.cnf, text, work).map_err(|e| Refusal::Invalid(e.to_string()))?;
    Ok(())
}
fn cut_value(value: spec::CutValue) -> Result<wire::CutValue, Refusal> {
    use spec::CutValue::*;
    Ok(match value {
        Entry(r) => wire::CutValue::Entry(r),
        Register(r) => wire::CutValue::Register(r),
        Param(i) => wire::CutValue::Param(u32::try_from(i).map_err(|_| Refusal::UnsupportedOperation)?),
        Memory(w) => wire::CutValue::Memory(w),
        EntryMemory(w) => wire::CutValue::EntryMemory(w),
    })
}
fn annotations(loops: &[spec::LoopAnnotation], store: &mut Store<'_>) -> Result<Vec<wire::Cut>, Refusal> {
    let mut expression = |f: &Function, args: &[spec::CutValue]| {
        Ok::<_, Refusal>(wire::Expression {
            body: store.ir(f)?,
            args: args.iter().copied().map(cut_value).collect::<Result<_, _>>()?,
        })
    };
    loops
        .iter()
        .map(|l| {
            let invariants = std::iter::once(&l.invariant)
                .chain(&l.extra)
                .map(|p| expression(&p.function, &p.args))
                .collect::<Result<_, _>>()?;
            let ranking = if let Some(v) = &l.variant {
                Some((expression(&v.function, &v.args)?, v.signed))
            } else {
                None
            };
            let split = if let Some(s) = &l.split {
                Some((cut_value(s.value)?, s.cases.clone()))
            } else {
                None
            };
            Ok(wire::Cut {
                header: BlockId(l.header as u32),
                invariants,
                ranking,
                split,
            })
        })
        .collect()
}
