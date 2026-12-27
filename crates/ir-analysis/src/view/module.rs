use crate::{
    Analysis,
    body::{BodyMap, BodyOrigin, CanonicalBody},
    discover::{Discovery, IndirectResolver, Limits, discover_for_check},
    frame::{self, Frame, FrameContract},
    l3,
    value::{self, ValueAnalysis},
    view::IrView,
};
use arch_common::{Abi, Lifted, Lifter, Window};
use ir_core::{
    ast::Function,
    provenance::{Address, Provenance},
};
use ir_passes::ReadOnlyImage;
use std::{
    borrow::Cow,
    sync::Arc,
    collections::{BTreeMap, BTreeSet},
};

/// Auxiliary bodies witness incoming argument-register reads; they do not
/// become reported roots, substituted callees or evidence of termination.
#[derive(Default)]
pub struct SupportInputs {
    pub inputs: l3::CalleeInputs,
    /// The bounds the auxiliary scan ran under (absent if none ran).
    pub limits: Option<Limits>,
    pub scanned: usize,
    pub direct: Vec<(Address, Vec<u16>)>,
    pub diagnostic: Option<String>,
}

/// Bounds for the auxiliary argument-read scan. A switch-table callee must
/// close within the target limit or every caller sees all ABI arguments as
/// possibly read (Emerald `GetMonData2`: 34 arms, `GetBoxMonData2`: 69).
pub const SUPPORT_LIMITS: Limits = Limits {
    max_functions: 64,
    max_blocks_per_function: 512,
    max_indirect_targets: crate::discover::DEFAULT_INDIRECT_TARGETS,
};

pub fn support_inputs(
    d: &Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    scan: impl FnOnce(&[Address], Limits) -> Result<Discovery, String>,
) -> SupportInputs {
    let roots: BTreeSet<_> = d.bodies.values().flat_map(|body| &body.function().blocks)
        .filter_map(|b| crate::extract::destination(&b.term)).collect();
    let roots: Vec<_> = roots.into_iter().take(SUPPORT_LIMITS.max_functions).collect();
    if roots.is_empty() {
        return SupportInputs::default();
    }
    let result = scan(&roots, SUPPORT_LIMITS)
    .and_then(|d| {
        let scanned = d.bodies.len();
        let inputs = l3::CalleeInputs::recover_for_frame(&d, abi, frame)?;
        let direct = roots
            .iter()
            .filter_map(|at| Some((*at, inputs.get(at)?.iter().map(|r| r.0).collect())))
            .collect();
        Ok(SupportInputs {
            inputs,
            limits: Some(SUPPORT_LIMITS),
            scanned,
            direct,
            diagnostic: None,
        })
    });
    result.unwrap_or_else(|e| SupportInputs {
        limits: Some(SUPPORT_LIMITS),
        diagnostic: Some(e),
        ..SupportInputs::default()
    })
}

enum PreparedIr<'a> {
    Standalone(Cow<'a, Function>),
    Canonical(Arc<CanonicalBody>),
}

/// An immutable proof subject. Its facts and optional frame can only be derived
/// from the body stored here, under the memory assumptions stored alongside it.
pub struct PreparedFunction<'a, 'i> {
    function: PreparedIr<'a>,
    facts: ValueAnalysis,
    frame: Option<Frame>,
    readonly: &'a ReadOnlyImage<'i>,
    ordinary_ram: bool,
    owner: std::sync::Arc<()>,
}

impl<'a, 'i> PreparedFunction<'a, 'i> {
    /// Prepare a single body without module-derived facts. Supplying an ABI
    /// asserts a private stack and recovers its frame from this same body.
    pub fn new(
        function: Cow<'a, Function>,
        readonly: &'a ReadOnlyImage<'i>,
        private_stack: Option<&Abi<'_>>,
        ordinary_ram: bool,
    ) -> Result<Self, String> {
        let facts = value::analyze(&function)?;
        let frame = private_stack.map(|abi| frame::recover(&function, abi)).transpose()?;
        Ok(Self { function: PreparedIr::Standalone(function), facts, frame, readonly, ordinary_ram, owner: Default::default() })
    }

    pub fn from_body(body: Arc<CanonicalBody>, readonly: &'a ReadOnlyImage<'i>, private_stack: Option<&Abi<'_>>,
        ordinary_ram: bool) -> Result<Self, String> {
        let facts = value::analyze_owned(body.verified())?;
        let frame = private_stack.map(|abi| {
            if let Some(layout) = body.verified().layout() {
                frame::validate_observe_layout(body.function(), abi, layout)?;
            }
            // The owned verifier already checked the exact replay layout.
            frame::recover_verified(body.function(), abi, FrameContract::AbiPrivateLocals, None)
        }).transpose()?;
        Ok(Self { function: PreparedIr::Canonical(body), facts, frame, readonly, ordinary_ram, owner: Default::default() })
    }

    pub fn canonical_body(&self) -> Option<&CanonicalBody> {
        match &self.function { PreparedIr::Standalone(_) => None, PreparedIr::Canonical(body) => Some(body) }
    }

    pub fn owner(&self) -> &std::sync::Arc<()> { &self.owner }
    pub fn function(&self) -> &Function {
        match &self.function { PreparedIr::Standalone(f) => f, PreparedIr::Canonical(body) => body.function() }
    }
    pub fn facts(&self) -> &ValueAnalysis { &self.facts }
    pub fn frame(&self) -> Option<&Frame> { self.frame.as_ref() }
    pub fn readonly(&self) -> &'a ReadOnlyImage<'i> { self.readonly }
    pub fn ordinary_ram(&self) -> bool { self.ordinary_ram }

    /// Consume the preparation before changing the body.
    pub fn into_function(self) -> Function {
        match self.function { PreparedIr::Standalone(f) => f.into_owned(), PreparedIr::Canonical(body) => CanonicalBody::unwrap_parts(body).0 }
    }
}

/// An immutable map from executable addresses and modes to bytes in one image.
pub struct ExecutableMap<'i> {
    image: &'i [u8],
    spans: Vec<(Window<'i>, u8)>,
    scopes: Vec<(crate::Pc, u64, u64)>,
}

impl<'i> ExecutableMap<'i> {
    /// Each span gives a starting address and the instruction alignment in bytes.
    pub fn new(image: &'i [u8], spans: impl IntoIterator<Item = (Window<'i>, u8)>) -> Result<Self, String> {
        let mut spans: Vec<_> = spans.into_iter().collect();
        spans.sort_unstable_by_key(|(span, _)| span.address);
        let mut previous = None;
        for &(span, alignment) in &spans {
            if span.bytes.is_empty() || !alignment.is_power_of_two()
                || !span.address.pc.is_multiple_of(u64::from(alignment))
                || !crate::project::is_backed_by(image, span.bytes)
            {
                return Err("invalid executable span".into());
            }
            if previous.is_some_and(|(context, last)| context == span.address.context && last >= span.address.pc) {
                return Err("overlapping executable spans in one execution mode".into());
            }
            let last = span
                .address
                .pc
                .checked_add((span.bytes.len() - 1) as u64)
                .ok_or("executable span crosses the address space")?;
            previous = Some((span.address.context, last));
        }
        Ok(Self { image, spans, scopes: Vec::new() })
    }

    /// Construct an executable map over one contiguous backing slice.
    pub fn from_contiguous(
        address: Address,
        bytes: &'i [u8],
        alignment: u8,
    ) -> Result<Self, String> {
        Self::new(bytes, [(Window { address, bytes }, alignment)])
    }

    /// Return whether `address` falls on an aligned start inside a mapped span.
    pub fn contains_address(&self, address: Address) -> bool {
        self.window(address).is_some()
    }

    /// Per-root extents constrain discovery without changing the underlying executable map.
    pub fn with_scopes(mut self, scopes: Vec<(crate::Pc,u64,u64)>) -> Self {
        self.scopes = scopes;
        self
    }

    pub fn scopes(&self) -> &[(crate::Pc,u64,u64)] { &self.scopes }

    pub fn decode_scoped(&self, root: Address, at: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>,String> {
        let Ok(i) = self.scopes.binary_search_by_key(&root.into(), |s| s.0) else { return self.decode(at, lifter) };
        let (_,start,end) = self.scopes[i];
        if !(start..end).contains(&at.pc) { return Ok(None); }
        Ok(self.decode(at, lifter)?.filter(|unit| unit.len as u64 <= end - at.pc))
    }

    fn window(&self, address: Address) -> Option<&'i [u8]> {
        let index = self.spans.partition_point(|(span, _)| span.address <= address).checked_sub(1)?;
        let (span, alignment) = self.spans[index];
        if address.context != span.address.context || !address.pc.is_multiple_of(u64::from(alignment)) { return None; }
        let offset = usize::try_from(address.pc - span.address.pc).ok()?;
        span.bytes.get(offset..).filter(|bytes| !bytes.is_empty())
    }

    pub fn decode(&self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        self.window(address).map(|bytes| lifter.lift(Window { address, bytes })).transpose()
    }
}

/// Canonical IR for proof use, discovered under one executable mapping, lifter and ABI.
pub struct CheckDiscovery<'a, 'i> {
    body: Discovery,
    image: &'a ReadOnlyImage<'i>,
    abi: &'a Abi<'a>,
    commits: ir_core::observation::CommitPoint,
}

pub struct CheckContract {
    pub frame: FrameContract,
    pub ordinary_ram: bool,
    /// Observe the register bank beyond the ABI exit projection.
    pub registers: bool,
}

impl<'a, 'i> CheckDiscovery<'a, 'i> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(entry: Address, abi: &'a Abi<'a>, image: &'a ReadOnlyImage<'i>, code: &ExecutableMap<'i>, limits: Limits,
        lifter: &dyn Lifter, resolver: Option<&mut dyn IndirectResolver>,
        observation: &ir_core::observation::ObservationContract) -> Result<Self, String> {
        if !image.ranges().iter().all(|(_,span)|crate::project::is_backed_by(code.image, span)) {
            return Err("discovery immutable ranges must be slices of the proof image".into());
        }
        let body = discover_for_check(entry, abi, image.ranges(), limits, |root, at| code.decode_scoped(root, at, lifter), resolver, observation)?;
        Ok(Self { body, image, abi, commits: observation.commits() })
    }

    pub fn discovery(&self) -> &Discovery { &self.body }

    /// Prepare the unmodified discovery body; proof consumers bind applications separately.
    pub fn proof_function(&self, entry: Address, limit: usize, contract: CheckContract)
        -> Result<PreparedFunction<'a,'i>, String> {
        let CheckContract { frame, ordinary_ram, registers } = contract;
        if registers && self.commits == ir_core::observation::CommitPoint::Exit {
            return Err("register proofs require discovery with terminator observation enabled".into());
        }
        let body = self.body.bodies.get(&entry).filter(|b| b.origin() == BodyOrigin::Decoded)
            .ok_or("missing decoded proof body")?;
        if frame == FrameContract::AbiPrivateLocals {
            prepare_module(&self.body, self.abi, frame, IrView::Canonical)?
                .into_check_function(entry, self.abi, limit, self.image)
        } else {
            PreparedFunction::from_body(body.clone(), self.image, None, ordinary_ram)
        }
    }
}

pub struct PreparedModule<'a> {
    pub bodies: Cow<'a, BodyMap>,
}

pub fn prepare_module<'a>(
    d: &'a Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    view: IrView,
) -> Result<PreparedModule<'a>, String> {
    if view == IrView::Canonical { return Ok(PreparedModule { bodies: Cow::Borrowed(&d.bodies) }); }
    let mut bodies = BodyMap::new();
    for (&entry, canonical) in &d.bodies {
        if canonical.origin() == BodyOrigin::Declared {
            bodies.insert(entry, canonical.clone());
            continue;
        }
        let input = ir_passes::VerifiedBody::new(canonical.function().clone(), canonical.provenance().clone(), canonical.observation())?;
        let prepared = super::prepare_verified(input, abi, frame, view)
            .map_err(|e| format!("prepare {view:?} at {entry:?}: {e}"))?;
        bodies.insert(entry, Arc::new(CanonicalBody::standalone_with_authority(entry, prepared, canonical.static_only_reads())));
    }
    Ok(PreparedModule { bodies: Cow::Owned(bodies) })
}

impl<'d> PreparedModule<'d> {
    /// Project exactly one discovered entry without re-verifying raw IR or
    /// detaching its provenance, observation contract, or canonical owner.
    pub fn canonical_entry(discovery: &'d Discovery, entry: Address) -> Result<Self, String> {
        let body = discovery.bodies.get(&entry).filter(|body| body.address() == entry)
            .ok_or_else(|| format!("missing canonical body at {entry:?}"))?;
        let bodies = if discovery.bodies.len() == 1 {
            Cow::Borrowed(&discovery.bodies)
        } else {
            Cow::Owned(BTreeMap::from([(entry, Arc::clone(body))]))
        };
        Ok(Self { bodies })
    }

    pub fn single(address: Address, function: Function, source: Provenance) -> Result<Self, String> {
        let body = CanonicalBody::new(address, function, source).map_err(|e| e.to_string())?;
        Ok(Self { bodies: Cow::Owned(BTreeMap::from([(address, Arc::new(body))])) })
    }

    pub fn analyze(
        &self,
        abi: &Abi<'_>,
        limit: usize,
        frame: FrameContract,
        readonly: &[(u64, &[u8])],
    ) -> Result<Analysis, String> {
        self.analyze_with_image(abi, limit, frame, &ReadOnlyImage::new(readonly)?)
    }

    /// Live inspection may present partial field types without weakening its IR
    /// or effect analysis. The returned diagnostics must be shown by the report.
    pub fn analyze_for_report(
        &self, abi: &Abi<'_>, limit: usize, frame: FrameContract, readonly: &[(u64, &[u8])],
    ) -> Result<(Analysis, crate::module::AnalysisTimes), String> {
        let image = ReadOnlyImage::new(readonly)?;
        crate::module::analyze_for_report(&self.bodies, abi, limit, frame,
            (!image.is_empty()).then_some(&image))
            .map_err(|error| error.to_string())
    }

    fn analyze_with_image(
        &self,
        abi: &Abi<'_>,
        limit: usize,
        frame: FrameContract,
        image: &ReadOnlyImage<'_>,
    ) -> Result<Analysis, String> {
        crate::module::analyze_canonical(
            &self.bodies,
            abi,
            limit,
            frame,
            (!image.is_empty()).then_some(image),
        )
        .map_err(|error| error.to_string())
    }

    /// Analyze the exact selected body in its prepared module, with the
    /// ABI-private frame and immutable image used for subsequent checks.
    fn into_check_function<'a, 'i>(
        self,
        entry: Address,
        abi: &Abi<'_>,
        limit: usize,
        readonly: &'a ReadOnlyImage<'i>,
    ) -> Result<PreparedFunction<'a, 'i>, String> {
        let mut analysis = self.analyze_with_image(abi, limit, FrameContract::AbiPrivateLocals, readonly)?;
        let frame = analysis.frames.remove(&entry).ok_or("no private stack frame was proved for the function")?;
        let facts = analysis.ranges.remove(&entry).ok_or("missing value analysis")?;
        let function = self.bodies.get(&entry).cloned().ok_or("prepared module lost the function")?;
        Ok(PreparedFunction { function: PreparedIr::Canonical(function), facts, frame: Some(frame), readonly, ordinary_ram: true, owner: Default::default() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_stack_preserves_replay_layout() -> Result<(), String> {
        use ir_core::{MemoryContract, ast::{Inst, ObservationOp, Op, RegId}, observation::*};
        let entry = Address { context: arch_common::registers::x86::LONG, pc: 0x1000 };
        let slot = StatusSlot::new(0).expect("first status slot");
        let layout = ReplayLayout::new([StatusBinding::new(slot, RegId(11))], []).map_err(|e| e.to_string())?;
        let observation = ObservationContract::replay(ExecutionPolicy::new(MemoryContract::PreciseFaults,
            ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::PlainRam), layout.clone())
            .map_err(|e| e.to_string())?;
        let mut f = ir_core::text::parse("fn @status() -> () { entry: ret }")?;
        f.blocks[0].insts.push(Inst { results: vec![], op: Op::Observe(ObservationOp::RequireValid(slot)), args: vec![] });
        assert!(ir_core::verify::verify(&f).is_err());
        let input = ir_passes::VerifiedBody::new(f, Provenance::new(), &observation)?;
        let body = Arc::new(CanonicalBody::standalone(entry, input));
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::from_body(body, &image, Some(&arch_common::abi::SYSV), false)?;
        assert!(prepared.frame().is_some());
        assert_eq!(prepared.canonical_body().ok_or("missing verified body")?.verified().layout(), Some(&layout));
        Ok(())
    }

    #[test]
    fn canonical_entry_projects_only_the_selected_owner_and_context() -> Result<(), String> {
        use crate::body::BodyTable;
        let arm = Address { context: arch_common::registers::gba::ARM, pc: 0x0800_0000 };
        let thumb = Address { context: arch_common::registers::gba::THUMB, ..arm };
        let mut discovery = Discovery::declared(arm, ir_core::text::parse("fn @arm() -> () { entry: ret }")?)?;
        assert!(PreparedModule::canonical_entry(&discovery, thumb).is_err());
        discovery.insert_standalone(thumb, ir_core::text::parse("fn @thumb() -> () { entry: ret }")?, Provenance::new())?;
        let module = PreparedModule::canonical_entry(&discovery, thumb)?;
        let owner = &discovery.bodies[&thumb];
        let functions: &dyn BodyTable<Function> = &module;
        let provenance: &dyn BodyTable<Provenance> = &module;
        assert!(!functions.contains_key(&arm));
        assert_eq!(functions.body_id(&thumb), Some(owner.id()));
        assert_eq!(provenance.body_id(&thumb), Some(owner.id()));
        assert!(std::ptr::eq(&functions[&thumb], owner.function()));
        assert!(std::ptr::eq(&provenance[&thumb], owner.provenance()));
        Ok(())
    }

    #[test]
    fn declarations_stay_unsourced_across_views() -> Result<(), String> {
        let entry = Address { context: arch_common::registers::gba::THUMB, pc: 0x1000 };
        let d = Discovery::declared(entry, ir_core::text::parse("fn @leaf() -> () { entry: ret }")?)?;
        for view in [IrView::Canonical, IrView::FactGuided] {
            let m = prepare_module(&d, &arch_common::abi::AAPCS, FrameContract::default(), view)?;
            assert_eq!(m.bodies[&entry].origin(), BodyOrigin::Declared);
            assert!(m.bodies[&entry].provenance().is_empty());
        }
        Ok(())
    }

    #[test]
    fn register_proof_rejects_discovery_without_terminator_observation() -> Result<(), String> {

        let entry = Address { context: arch_common::registers::gba::THUMB, pc: 0x0800_0000 };
        let bytes = [0x70, 0x47]; // bx lr
        let ranges = [(entry.pc, bytes.as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let code = ExecutableMap::new(&bytes, [(Window { address: entry, bytes: &bytes }, 2)])?;
        let discovery = CheckDiscovery::new(entry, &arch_common::abi::AAPCS, &image, &code,
            Limits::default(), &arch_gba::Gba, None, &ir_passes::CANONICAL)?;
        let contract = CheckContract { frame: FrameContract::StrictFlatMemory, ordinary_ram: false, registers: true };
        let err = discovery.proof_function(entry, 1, contract)
            .err().ok_or("accepted a register proof without terminator observation")?;
        assert_eq!(err, "register proofs require discovery with terminator observation enabled");
        Ok(())
    }
}
