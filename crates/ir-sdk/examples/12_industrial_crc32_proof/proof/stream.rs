//! Total refinement of each original ELF body. The kernel alone initializes
//! and advances the stream state and cursor; the script only proposes links
//! to architectural registers at program points.
use super::{Result, algebra, image::Image, lemmas, projection, scripts};
use ir_sdk::verify::script::*;
use std::{num::NonZeroU16, time::Instant};

fn word(raw: &mut RawExprArena, n: u64) -> ExprId {
    raw.bv(BvVal::from_u64(n, 64))
}

fn canonical(raw: &mut RawExprArena, addr: ExprId) -> Result<ExprId, Error> {
    let lo = projection::extract(raw, addr, 0, 48)?;
    let extended = raw.apply(RawOp::Sext(16), &[lo])?;
    raw.apply(RawOp::Eq, &[addr, extended])
}

// Inclusive endpoints: an empty slice only needs a canonical base, and
// the last valid occupied byte may be u64::MAX. Do not cross the x86 gap.
fn interval(raw: &mut RawExprArena, base: ExprId, last: ExprId) -> Result<ExprId, Error> {
    let valid = canonical(raw, base)?;
    let start_half = projection::extract(raw, base, 47, 17)?;
    let end_half = projection::extract(raw, last, 47, 17)?;
    let same = raw.apply(RawOp::Eq, &[start_half, end_half])?;
    let nowrap = raw.apply(RawOp::Ule, &[base, last])?;
    let span = raw.apply(RawOp::And, &[same, nowrap])?;
    raw.apply(RawOp::And, &[valid, span])
}

fn reads(
    raw: &mut RawExprArena,
    ram: DeclId,
    base: ExprId,
    cursor: ExprId,
    count: u64,
) -> Result<Vec<ExprId>, Error> {
    let start = raw.apply(RawOp::Add, &[base, cursor])?;
    (0..count)
        .map(|i| {
            let offset = word(raw, i);
            let addr = raw.apply(RawOp::Add, &[start, offset])?;
            raw.apply(RawOp::Select, &[ram.expr(), addr])
        })
        .collect()
}

// Independent requested domain, checked against the plan's actual slice,
// SysV layout and lossless RET. Both ranges are read-only: aliasing is safe.
fn requested(raw: &mut RawExprArena, input: StreamInput, sp: ExprId) -> Result<ExprId, Error> {
    let zero = word(raw, 0);
    let one = word(raw, 1);
    let eight = word(raw, 8);
    let empty = raw.apply(RawOp::Eq, &[input.length, zero])?;
    let delta = raw.apply(RawOp::Sub, &[input.length, one])?;
    let last = raw.apply(RawOp::Add, &[input.base, delta])?;
    let last = raw.apply(RawOp::Ite, &[empty, input.base, last])?;
    let valid = interval(raw, input.base, last)?;
    let popped = raw.apply(RawOp::Add, &[sp, eight])?;
    let stack = interval(raw, sp, popped)?;
    let low = projection::extract(raw, sp, 0, 4)?;
    let residue = raw.bv(BvVal::from_u64(8, 4));
    let aligned = raw.apply(RawOp::Eq, &[low, residue])?;
    let token = reads(raw, input.snapshot, sp, zero, 8)?;
    let token = projection::concat(raw, &token)?;
    let ret = canonical(raw, token)?;
    let layout = raw.apply(RawOp::And, &[valid, stack])?;
    let continuation = raw.apply(RawOp::And, &[aligned, ret])?;
    raw.apply(RawOp::And, &[layout, continuation])
}

struct CRC32CSpec {
    reference: StreamSpec,
    domain: StreamDomain,
    observation: ObservationPolicy,
}

impl CRC32CSpec {
    fn new(raw: &mut RawExprArena) -> Result<Self, Error> {
        let width = |n| NonZeroU16::new(n).ok_or(Error::InvalidTerm);
        let snapshot = raw.declare(
            "entry RAM",
            RawSort::Array {
                index: width(64)?.try_into()?,
                value: width(8)?,
            },
        );
        let u64_sort = RawSort::bv(64)?;
        let seed = raw.declare("entry RDI", u64_sort);
        let ptr = raw.declare("bytes", u64_sort);
        let len = raw.declare("n", u64_sort);
        let sp = raw.declare("entry SP", u64_sort);
        let df = raw.declare("entry DF", RawSort::bv(1)?);
        let input = StreamInput {
            snapshot,
            base: ptr.expr(),
            length: len.expr(),
            element_width: 8,
        };
        let layout = requested(raw, input, sp.expr())?;
        let zero = raw.bv(BvVal::zero(1));
        let forward = raw.apply(RawOp::Eq, &[df.expr(), zero])?;
        let domain = StreamDomain {
            bindings: MachineBindings::from([
                (MachineSlot::Ram, snapshot),
                (MachineSlot::Register(X86Reg::RDI.id()), seed),
                (MachineSlot::Register(X86Reg::RSI.id()), ptr),
                (MachineSlot::Register(X86Reg::RDX.id()), len),
                (MachineSlot::Register(X86Reg::RSP.id()), sp),
                (MachineSlot::Register(X86Reg::DF.id()), df),
            ]),
            requested: raw.apply(RawOp::And, &[layout, forward])?,
        };
        let external = projection::extract(raw, seed.expr(), 0, 32)?;
        let initial = raw.apply(RawOp::BvNot, &[external])?;
        let state = raw.declare("raw CRC32C", RawSort::bv(32)?);
        let byte = raw.declare("octet", RawSort::bv(8)?);
        let step = lemmas::byte(raw, state.expr(), byte.expr(), algebra::POLY)?;
        let result = raw.apply(RawOp::BvNot, &[state.expr()])?;
        let result = raw.apply(RawOp::Zext(32), &[result])?;
        Ok(Self {
            reference: StreamSpec::new(raw, input, initial, state, byte, step, result)?,
            domain,
            observation: ObservationPolicy::AbiRegister(X86Reg::RAX.id()),
        })
    }

    fn monitor(&self) -> StreamMonitor {
        StreamMonitor {
            reference: self.reference.clone(),
            domain: self.domain.clone(),
            observation: self.observation,
            points: Vec::new(),
        }
    }
}

fn rank(s: &mut Terms, plan: &mut ProofPlan<'_>, block: BlockId, phase: u128) -> Result<()> {
    let sp = plan.entry().reg(X86Reg::RSP.id())?;
    let n = plan.entry().reg(X86Reg::RDX.id())?;
    let mut cut = plan.cut(s, block)?;
    let live_sp = cut.state().reg(X86Reg::RSP.id())?;
    let i = cut.state().reg(X86Reg::RCX.id())?;
    let n = Unsigned::word(s, n)?;
    let i = Unsigned::word(s, i)?;
    cut.assert("SP", s.eq(sp, live_sp))?
        .decreases([n.minus(s, i)?, Unsigned::constant(s, phase)]);
    Ok(())
}

struct Sites<'a> {
    raw: &'a mut RawExprArena,
    s: &'a mut Solver,
    monitor: StreamMonitor,
    budget: &'a mut AttemptBudget,
}

impl Sites<'_> {
    fn install(
        &mut self,
        plan: &mut ProofPlan<'_>,
        point: &StreamPoint,
        name: &str,
        lemma: &CheckedTermLemma,
        args: &[ExprId],
    ) -> Result<()> {
        let mut slots = point.bindings.clone();
        slots.extend(
            self.monitor
                .domain
                .bindings
                .iter()
                .map(|(&slot, &d)| (slot, d)),
        );
        let app = lemmas::apply(self.s, self.raw, lemma, args)?;
        let used = plan.use_lemma(self.s, self.raw, point.block, name, &app, &slots)?;
        assert_eq!(used.lemma(), lemma.id());
        assert_eq!(used.site().0, point.block);
        Ok(())
    }

    fn consume(&mut self, cursor: ExprId, n: u64) -> Result<Consume, Error> {
        let input = self.monitor.reference.input();
        Consume::new(reads(self.raw, input.snapshot, input.base, cursor, n)?)
    }

    fn scalar(
        &mut self,
        plan: &mut ProofPlan<'_>,
        head: BlockId,
        byte: BlockId,
        hardware: &CheckedTermLemma,
    ) -> Result<()> {
        rank(self.s, plan, head, 0)?;
        let i = self.raw.declare("i", RawSort::bv(64)?);
        let rax = self.raw.declare("RAX", RawSort::bv(64)?);
        let state = projection::extract(self.raw, rax.expr(), 0, 32)?;
        let point = StreamPoint {
            block: head,
            bindings: MachineBindings::from([
                (MachineSlot::Register(X86Reg::RCX.id()), i),
                (MachineSlot::Register(X86Reg::RAX.id()), rax),
            ]),
            cursor: i.expr(),
            state,
            consume: None,
        };
        self.monitor.points.push(point.clone());
        let action = self.consume(i.expr(), 1)?;
        let octet = action.bytes()[0];
        let point = StreamPoint {
            block: byte,
            consume: Some(action),
            ..point
        };
        self.install(plan, &point, "HardwareByte", hardware, &[state, octet])?;
        self.monitor.points.push(point);
        Ok(())
    }

    fn chunk(
        &mut self,
        plan: &mut ProofPlan<'_>,
        mut point: StreamPoint,
        lemma: &CheckedTermLemma,
        prior: ExprId,
    ) -> Result<()> {
        let action = self.consume(point.cursor, 64)?;
        let mut lanes = [prior; 4];
        for (lane, input) in lanes.iter_mut().zip(action.bytes().as_chunks::<16>().0) {
            *lane = projection::concat(self.raw, input)?;
        }
        let data = projection::concat(self.raw, &lanes)?;
        self.install(plan, &point, "64-byte transport", lemma, &[prior, data])?;
        point.consume = Some(action);
        self.monitor.points.push(point);
        Ok(())
    }

    fn bulk(
        &mut self,
        plan: &mut ProofPlan<'_>,
        image: &Image,
        body: &Body,
        m: &AffineMap,
        proofs: &lemmas::Lemmas,
    ) -> Result<()> {
        let block = |label| image.block(body, label);
        let i = self.raw.declare("block cursor", RawSort::bv(64)?);
        let rax = self.raw.declare("initial RAX", RawSort::bv(64)?);
        let seed = projection::extract(self.raw, rax.expr(), 0, 32)?;
        let init = StreamPoint {
            block: block("init64")?,
            bindings: MachineBindings::from([
                (MachineSlot::Register(X86Reg::RCX.id()), i),
                (MachineSlot::Register(X86Reg::RAX.id()), rax),
            ]),
            cursor: i.expr(),
            state: seed,
            consume: None,
        };
        self.chunk(plan, init, &proofs.initial, seed)?;
        let head = block("fold_head")?;
        rank(self.s, plan, head, 2)?;
        let mut bindings = MachineBindings::from([(MachineSlot::Register(X86Reg::RCX.id()), i)]);
        let mut lanes = Vec::with_capacity(4);
        for reg in [X86Reg::XMM0, X86Reg::XMM1, X86Reg::XMM2, X86Reg::XMM3] {
            let x = self.raw.declare(format!("{reg:?}"), RawSort::bv(128)?);
            bindings.insert(MachineSlot::Register(reg.id()), x);
            lanes.push(x.expr());
        }
        let z = projection::concat(self.raw, &lanes)?;
        let state = projection::project(self.raw, m, z)?;
        let point = StreamPoint {
            block: head,
            bindings,
            cursor: i.expr(),
            state,
            consume: None,
        };
        self.monitor.points.push(point.clone());
        self.chunk(
            plan,
            StreamPoint {
                block: block("fold64")?,
                ..point.clone()
            },
            &proofs.bulk,
            z,
        )?;
        let collapse = StreamPoint {
            block: block("collapse")?,
            ..point
        };
        // Bind once to fresh architectural lanes. Rebinding an already
        // lowered Barrett DAG would repeatedly distribute the XOR slices.
        rank(self.s, plan, collapse.block, 1)?;
        // The only new equation at this PC is the checked instance over the
        // current four XMM registers. There is no Barrett assertion to prove.
        self.install(plan, &collapse, "Collapse", &proofs.collapse, &[z])?;
        self.monitor.points.push(collapse);
        Ok(())
    }

    fn check(
        mut self,
        image: &Image,
        body: &Body,
        proofs: &lemmas::Lemmas,
        projection: Option<&AffineMap>,
    ) -> Result<CheckedRefinement> {
        let name = if projection.is_some() {
            "crc32c_fold"
        } else {
            "crc32c_scalar"
        };
        let start = Instant::now();
        let before = self.s.stats();
        let mut plan = ProofPlan::new(self.s, body)?;
        let base = plan.entry().reg(X86Reg::RSI.id())?;
        let n = plan.entry().reg(X86Reg::RDX.id())?;
        let input = plan.slice(self.s, base, n)?;
        plan.reads(input).sysv_layout(self.s, 0, &[])?;
        let (head, byte) = if let Some(m) = projection {
            self.bulk(&mut plan, image, body, m, proofs)?;
            ("tail_head", "tail_byte")
        } else {
            ("scalar_head", "scalar_byte")
        };
        self.scalar(
            &mut plan,
            image.block(body, head)?,
            image.block(body, byte)?,
            &proofs.hardware,
        )?;
        let result = plan.check_refinement_with_budget(
            self.s,
            self.raw,
            self.monitor,
            scripts::EDGES,
            self.budget,
        );
        let delta = self.s.stats().delta_since(&before);
        let proof = result.map_err(|e| {
            format!(
                "{name}: {e}; {}; {:?}",
                super::work(&delta),
                self.budget.spent()
            )
        })?;
        proof
            .summary()
            .require(TerminationStatus::Total, Scope::Conditional)?;
        let actions: Vec<_> = proof
            .consumes()
            .map(|p| p.action().amount().get())
            .collect();
        println!(
            "  {name} <= CRC32CSpec: Total, {} obligations, Consume{actions:?}, gates={}, CDCL ticks={}, packed work={}, {:.2?}",
            proof.summary().proof().obligations().len(),
            delta.fresh_gates,
            delta.cdcl_ticks,
            delta.gf2_packed_work,
            start.elapsed()
        );
        Ok(proof)
    }
}

pub(super) fn prove(
    image: &Image,
    scalar: &Body,
    fold: &Body,
    checker: &super::Standalone,
) -> Result<()> {
    let mut raw = RawExprArena::new();
    let spec = CRC32CSpec::new(&mut raw)?;
    let request = EquivalenceProblem {
        left: scalar.subject_key(),
        right: fold.subject_key(),
        reference: spec.reference.clone(),
        domain: spec.domain.clone(),
        observation: spec.observation,
        assumptions: [
            "ordinary flat data RAM (unaliased canonical addresses; no bus mirror folding)"
                .to_string(),
            "fixed decoded instruction fetch".to_string(),
        ]
        .into(),
        callees: Default::default(),
        termination: TerminationRequirement::Total,
    };
    for (path, produce) in [
        ("manual", algebra::manual as fn() -> _),
        ("513-sample fit", algebra::synthesize),
    ] {
        let start = Instant::now();
        let m: AffineMap = produce()?;
        println!("CRC32CSpec / {path}: candidate in {:.2?}", start.elapsed());
        // Separate checkers: the fitted candidate inherits neither cached
        // solver results nor live theorem handles from the manual path.
        let mut s = scripts::solver();
        let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
        let proofs = lemmas::prove(&mut s, &mut raw, &spec.reference, &m, &mut budget, checker)?;
        let clock = Instant::now();
        let mut refine = |body, projection| {
            Sites {
                raw: &mut raw,
                s: &mut s,
                monitor: spec.monitor(),
                budget: &mut budget,
            }
            .check(image, body, &proofs, projection)
        };
        let left = refine(scalar, None)?;
        let right = refine(fold, Some(&m))?;
        let root = compose_refinements(&left, &right, &request)?;
        assert_eq!(root.request().termination, TerminationRequirement::Total);
        checker.gate("crc32c_scalar == crc32c_fold", clock.elapsed(), || {
            super::symbolic::simulation(
                &s,
                &raw,
                &root,
                [&image.file; 2],
                super::symbolic::LratProfile::RupOnly,
            )
        })?;
        let stats = s.stats();
        println!(
            "  {path}: crc32c_scalar == crc32c_fold, CheckedEquivalence Total, {} checked term lemmas (9 + 2 transport), 2 refinements; peak live nodes={}, packed work={}, SAT gates={}, CDCL ticks={}, {:.2?}",
            proofs.count,
            budget.peaks().live_nodes,
            stats.gf2_packed_work,
            stats.fresh_gates,
            stats.cdcl_ticks,
            start.elapsed()
        );
    }
    Ok(())
}
