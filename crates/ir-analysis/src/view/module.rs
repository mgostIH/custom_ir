use crate::{
    Analysis,
    discover::{Discovery, IndirectResolver, Limits, Tails, discover_scoped, discover_for_check},
    frame::{self, Frame, FrameContract},
    l3::{self, Application, RetainedCall, StatefulDisposition},
    project::BoundSummaries,
    value::{self, ValueAnalysis},
    view::IrView,
};
use arch_common::{Abi, Lifted, Lifter, RegDesc, Window};
use ir_core::{
    ast::{Binding, BlockId, Function, Inst, Op, Operand, RegId, ValueId, Width},
    provenance::{Address, Provenance},
};
use ir_passes::ReadOnlyImage;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
    sync::Arc,
};

/// The exact decisions for this presentation, never a modification of discovery edges.
pub struct SummaryLog<'a> {
    pub bound: &'a BoundSummaries,
    pub applied: Vec<(Address, Application)>,
    pub retained: Vec<(Address, RetainedCall)>,
    pub frame: FrameContract,
    pub support: SupportInputs,
}

/// Auxiliary bodies witness incoming argument-register reads; they do not
/// become reported roots, substituted callees or evidence of termination.
#[derive(Default)]
pub struct SupportInputs {
    inputs: l3::CalleeInputs,
    /// The bounds the auxiliary scan ran under (absent if none ran).
    pub limits: Option<Limits>,
    pub scanned: usize,
    pub direct: Vec<(Address, Vec<u16>)>,
    pub diagnostic: Option<String>,
}

impl SupportInputs {
    /// Explain before substitution and cleanup, using the same support evidence as L3.
    pub fn explain(
        &self, body: &Function, source: &Provenance, abi: &Abi<'_>, bound: &BoundSummaries,
        frame: FrameContract,
    ) -> Result<(Vec<Application>, Vec<RetainedCall>), String> {
        l3::explain_calls(body, source, abi, bound, l3_projection(frame), &self.inputs)
    }
}

fn l3_projection(frame: FrameContract) -> l3::Projection {
    match frame {
        FrameContract::AbiPrivateLocals => l3::Projection::AbiPrivate,
        FrameContract::StrictFlatMemory => l3::Projection::NoPrivateStack,
    }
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
    bound: Option<&BoundSummaries>,
    scan: impl FnOnce(&[Address], Limits) -> Result<Discovery, String>,
) -> SupportInputs {
    support_inputs_with_outputs(d, abi, frame, bound, &[], scan)
}

fn support_inputs_with_outputs(
    d: &Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    bound: Option<&BoundSummaries>,
    registers: &[RegDesc],
    scan: impl FnOnce(&[Address], Limits) -> Result<Discovery, String>,
) -> SupportInputs {
    let Some(bound) = bound.filter(|b| !b.is_empty() && (frame == FrameContract::AbiPrivateLocals || !registers.is_empty()))
    else {
        return SupportInputs::default();
    };
    let mut roots = BTreeSet::new();
    let mut receipted = BTreeSet::new();
    for f in d.functions.values() {
        let calls = || {
            f.blocks
                .iter()
                .filter_map(|b| crate::extract::destination(&b.term))
        };
        if calls().any(|at| bound.get(&at).is_some()) {
            for at in calls() {
                // A receipt can still execute the actual body on guard failure
                // or when scalar substitution was refused.
                if bound.get(&at).is_some() { receipted.insert(at); } else { roots.insert(at); }
            }
        }
    }
    // Prioritize unreceipted direct callees in the bounded support scan.
    let roots: Vec<_> = roots.into_iter().chain(receipted).collect();
    if roots.is_empty() {
        return SupportInputs::default();
    }
    let result = scan(&roots, SUPPORT_LIMITS)
    .and_then(|d| {
        let scanned = d.functions.len();
        let inputs = l3::CalleeInputs::recover_with_outputs(&d, abi, frame, (!registers.is_empty()).then_some(bound))?;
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
    let mut support = result.unwrap_or_else(|e| SupportInputs {
        limits: Some(SUPPORT_LIMITS),
        diagnostic: Some(e),
        ..SupportInputs::default()
    });
    support.inputs.output_widths.extend(registers.iter().map(|reg| (reg.id, reg.width)));
    support
}

/// An immutable proof subject. Its facts and optional frame can only be derived
/// from the body stored here, under the memory assumptions stored alongside it.
pub struct PreparedFunction<'a, 'i> {
    function: Cow<'a, Function>,
    facts: ValueAnalysis,
    frame: Option<Frame>,
    readonly: &'a ReadOnlyImage<'i>,
    ordinary_ram: bool,
    origin: Option<Box<ProofOrigin<'a>>>,
}

struct ProofOrigin<'a> {
    receipts: Arc<()>,
    abi: &'a Abi<'a>,
    provenance: Provenance,
    guarded_subject: Option<Arc<()>>,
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
        Ok(Self { function, facts, frame, readonly, ordinary_ram, origin: None })
    }

    pub fn function(&self) -> &Function { &self.function }
    pub fn facts(&self) -> &ValueAnalysis { &self.facts }
    pub fn frame(&self) -> Option<&Frame> { self.frame.as_ref() }
    pub fn readonly(&self) -> &'a ReadOnlyImage<'i> { self.readonly }
    pub fn ordinary_ram(&self) -> bool { self.ordinary_ram }

    /// Consume the preparation before changing the body.
    pub fn into_function(self) -> Function { self.function.into_owned() }
}

/// Receipt validation tied to this exact immutable image and mapping. Repeated
/// subjects can reuse the validation, but cannot attach it to a different image.
pub struct ValidatedSummaries<'a, 'i> {
    bound: &'a BoundSummaries,
    image: &'a ReadOnlyImage<'i>,
    bytes: &'i [u8],
    identity: Arc<()>,
}

impl<'a, 'i> ValidatedSummaries<'a, 'i> {
    pub fn new(bound: &'a BoundSummaries, image: &'a ReadOnlyImage<'i>, bytes: &'i [u8]) -> Result<Self, String> {
        bound.check_proof_image(bytes, image)?;
        Ok(Self { bound, image, bytes, identity: Arc::new(()) })
    }

    pub fn image(&self) -> &'a ReadOnlyImage<'i> { self.image }

    pub fn bound(&self) -> &'a BoundSummaries { self.bound }
}

/// A normal-return relation with its divisor read before the call.
pub struct GuardedCall {
    pub divisor: Operand,
    pub result: RegId,
    pub width: Width,
    pub minimum: u64,
}

/// Normal-return relations admitted for one executable proof subject.
pub struct GuardedCalls {
    subject: Arc<()>,
    calls: BTreeMap<BlockId, GuardedCall>,
}

impl GuardedCalls {
    /// Use the executable bytes, mapping, ABI and caller provenance sealed by
    /// discovery, not caller-supplied substitutes. Insert a read of each actual
    /// entry divisor and seal the resulting preparation with a fresh identity.
    pub fn from_receipts<'a, 'i>(
        prepared: PreparedFunction<'a, 'i>, receipts: &ValidatedSummaries<'_, 'i>,
    ) -> Result<(PreparedFunction<'a, 'i>, Option<Self>), String> {
        let origin = prepared.origin.as_ref().ok_or("guarded receipts require an executable proof origin")?;
        if !Arc::ptr_eq(&origin.receipts, &receipts.identity) {
            return Err("guarded receipts were bound to a different proof image or mapping".into());
        }
        let contract = if prepared.frame.is_some() { FrameContract::AbiPrivateLocals } else { FrameContract::StrictFlatMemory };
        let claims = receipts.bound.guarded_calls(prepared.function(), &origin.provenance, origin.abi, contract)?;
        if claims.is_empty() { return Ok((prepared, None)); }

        let PreparedFunction { function, frame, readonly, ordinary_ram, origin, .. } = prepared;
        let mut origin = origin.ok_or("missing executable proof origin")?;
        let mut function = function.into_owned();
        let fresh = function.params.iter().chain(function.blocks.iter().flat_map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
        })).map(|v| u64::from(v.id.0) + 1).max().unwrap_or(0);
        let mut calls = BTreeMap::new();
        for (fresh, (site, claim)) in (fresh..).zip(claims) {
            let width = claim.scoped.width().ok_or("invalid guarded receipt width")?;
            let value::RemainderObligations::EntryDivisorAtLeast { min } = claim.scoped.obligations
                else { return Err("invalid guarded receipt premise".into()); };
            let id = ValueId(u32::try_from(fresh).map_err(|_| "receipt SSA identifier space exhausted")?);
            function.blocks[site.0 as usize].insts.push(Inst {
                results: vec![Binding { id, width }],
                op: Op::ReadReg(RegId(claim.divisor), width),
                args: Vec::new(),
            });
            calls.insert(site, GuardedCall { divisor: Operand::Value(id), result: RegId(claim.register), width, minimum: min });
        }
        let mut prepared = PreparedFunction::new(Cow::Owned(function), readonly, frame.is_some().then_some(origin.abi), ordinary_ram)?;
        let subject = Arc::new(());
        origin.guarded_subject = Some(subject.clone());
        prepared.origin = Some(origin);
        Ok((prepared, Some(Self { subject, calls })))
    }

    pub fn calls(&self) -> &BTreeMap<BlockId, GuardedCall> { &self.calls }

    pub fn for_subject(&self, prepared: &PreparedFunction<'_, '_>) -> Result<&BTreeMap<BlockId, GuardedCall>, String> {
        let origin = prepared.origin.as_deref().and_then(|origin| origin.guarded_subject.as_ref());
        if !origin.is_some_and(|origin| Arc::ptr_eq(origin, &self.subject)) {
            return Err("guarded relations do not match the executable proof subject".into());
        }
        Ok(&self.calls)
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
            if previous.is_some_and(|(context, end)| context == span.address.context && end > span.address.pc) {
                return Err("overlapping executable spans in one execution mode".into());
            }
            let end = span.address.pc.checked_add(span.bytes.len() as u64).ok_or("executable span crosses the address space")?;
            previous = Some((span.address.context, end));
        }
        Ok(Self { image, spans, scopes: Vec::new() })
    }

    /// Per-root extents constrain discovery, not the underlying executable
    /// byte map used for validating separately bound receipt bodies.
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

    /// Stable identity of all executable bytes' addresses, modes, backing
    /// offsets and decode alignments. The receipt binds image contents separately.
    pub fn fingerprint(&self) -> String {
        let tag = b"ir-analysis-executable-map-v1";
        let mut bytes = Vec::with_capacity(tag.len() + self.spans.len() * 29);
        bytes.extend_from_slice(tag);
        for &(span, alignment) in &self.spans {
            let offset = span.bytes.as_ptr().addr() - self.image.as_ptr().addr();
            bytes.extend_from_slice(&span.address.context.0.to_le_bytes());
            bytes.extend_from_slice(&span.address.pc.to_le_bytes());
            bytes.extend_from_slice(&(offset as u64).to_le_bytes());
            bytes.extend_from_slice(&(span.bytes.len() as u64).to_le_bytes());
            bytes.push(alignment);
        }
        crate::project::sha1(&bytes)
    }

    fn window(&self, address: Address) -> Option<&'i [u8]> {
        let index = self.spans.partition_point(|(span, _)| span.address <= address).checked_sub(1)?;
        let (span, alignment) = self.spans[index];
        if address.context != span.address.context || !address.pc.is_multiple_of(u64::from(alignment)) { return None; }
        let offset = usize::try_from(address.pc - span.address.pc).ok()?;
        span.bytes.get(offset..).filter(|bytes| !bytes.is_empty())
    }

    fn matches_extent(&self, entry: Address, body: &[u8]) -> bool {
        let Some(end) = entry.pc.checked_add(body.len() as u64) else { return false; };
        if !self.window(entry).is_some_and(|bytes| bytes.as_ptr() == body.as_ptr()) {
            return false;
        }
        // A receipt's ELF function extent can include literal pools or mode
        // boundaries. Check every mapped fragment, not just the entry window;
        // unmapped bytes are not decoded by this executable mapping.
        self.spans.iter().all(|(span, _)| {
            let start = span.address.pc.max(entry.pc);
            let stop = (span.address.pc + span.bytes.len() as u64).min(end);
            if start >= stop { return true; }
            let bytes = (stop - start) as usize;
            let mapped = (start - span.address.pc) as usize;
            let original = (start - entry.pc) as usize;
            std::ptr::eq(&span.bytes[mapped..mapped + bytes], &body[original..original + bytes])
        })
    }

    pub fn decode(&self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        self.window(address).map(|bytes| lifter.lift(Window { address, bytes })).transpose()
    }
}

/// Canonical IR for proof use. All discovery and receipt checks use one executable
/// mapping, lifter, and ABI.
pub struct CheckDiscovery<'m, 'a, 'i> {
    body: Discovery,
    image: &'a ReadOnlyImage<'i>,
    code: &'m ExecutableMap<'i>,
    lifter: &'m dyn Lifter,
    abi: &'a Abi<'a>,
    observe_terminators: bool,
}

type DiscoveredProof<'m,'a,'i> = (PreparedFunction<'a,'i>, Provenance, Option<SummaryLog<'m>>);

pub struct CheckContract<'a> {
    pub frame: FrameContract,
    pub ordinary_ram: bool,
    /// Empty for proofs that can only observe the ABI register projection.
    pub registers: &'a [RegDesc],
}

impl<'m, 'a, 'i> CheckDiscovery<'m, 'a, 'i> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(entry: Address, abi: &'a Abi<'a>, image: &'a ReadOnlyImage<'i>, code: &'m ExecutableMap<'i>, limits: Limits,
        lifter: &'m dyn Lifter, resolver: Option<&mut dyn IndirectResolver>,
        observe_terminators: bool) -> Result<Self, String> {
        let observation = if observe_terminators { super::Observation::Terminator } else { super::Observation::None };
        Self::new_observing(entry, abi, image, code, limits, lifter, resolver, observation)
    }

    /// Retain the order and provenance of register effects inside each block.
    pub fn new_phase(entry: Address, abi: &'a Abi<'a>, image: &'a ReadOnlyImage<'i>, code: &'m ExecutableMap<'i>, limits: Limits,
        lifter: &'m dyn Lifter, resolver: Option<&mut dyn IndirectResolver>) -> Result<Self, String> {
        Self::new_observing(entry, abi, image, code, limits, lifter, resolver, super::Observation::Instruction)
    }

    #[allow(clippy::too_many_arguments)]
    fn new_observing(entry: Address, abi: &'a Abi<'a>, image: &'a ReadOnlyImage<'i>, code: &'m ExecutableMap<'i>, limits: Limits,
        lifter: &'m dyn Lifter, resolver: Option<&mut dyn IndirectResolver>, observation: super::Observation) -> Result<Self, String> {
        if !image.ranges().iter().all(|(_,span)|crate::project::is_backed_by(code.image, span)) {
            return Err("discovery immutable ranges must be slices of the proof image".into());
        }
        let body = discover_for_check(entry, abi, image.ranges(), limits, |root, at| code.decode_scoped(root, at, lifter), resolver, observation)?;
        Ok(Self { body, image, code, lifter, abi, observe_terminators: !matches!(observation, super::Observation::None) })
    }

    pub fn discovery(&self) -> &Discovery { &self.body }

    /// With a register bank, replace every output not established by a receipt
    /// with a known machine value or havoc. An empty bank keeps the ABI projection.
    /// A nonempty bank requires discovery with terminator observation enabled.
    pub fn proof_function<'s>(&'s self, entry: Address, limit: usize,
        validated: Option<&ValidatedSummaries<'s, 'i>>, contract: CheckContract<'_>)
        -> Result<DiscoveredProof<'s,'a,'i>, String> {
        let CheckContract { frame, ordinary_ram, registers } = contract;
        if !registers.is_empty() && !self.observe_terminators {
            return Err("register proofs require discovery with terminator observation enabled".into());
        }
        let abi = self.abi;
        let bound = if let Some(set) = validated {
            if !std::ptr::eq(self.code.image, set.bytes) || !std::ptr::eq(self.image, set.image) {
                return Err("validated receipts were bound to a different proof image or mapping".into());
            }
            if !set.bound.is_empty() {
                set.bound.check_executable(self.code.image, abi, &self.code.fingerprint(), |at, body| self.code.matches_extent(at, body))?;
            }
            Some(set.bound)
        } else { None };
        let support = support_inputs_with_outputs(&self.body, abi, frame, bound, registers, |roots, limits|
            discover_scoped(roots, abi, self.image.ranges(), limits, |root, at| self.code.decode_scoped(root, at, self.lifter), None, Tails::REFUSED));
        // Check can observe registers outside the ABI result set, at any block.
        let module = prepare_module_with_observation(&self.body, abi, frame, IrView::Canonical, bound, support, true)?;
        let source = module.provenance.get(&entry).cloned().ok_or("missing proof provenance")?;
        let (mut proof, log) = if frame == FrameContract::AbiPrivateLocals {
            module.into_check_function(entry, abi, limit, self.image)?
        } else {
            let mut functions = module.functions.into_owned();
            let function = functions.remove(&entry).ok_or("prepared module lost the function")?;
            (PreparedFunction::new(Cow::Owned(function), self.image, None, ordinary_ram)?, module.summary)
        };
        if let Some(validated) = validated {
            proof.origin = Some(Box::new(ProofOrigin {
                receipts: validated.identity.clone(), abi, provenance: source.clone(), guarded_subject: None,
            }));
        }
        Ok((proof, source, log))
    }
}

pub struct PreparedModule<'a> {
    pub functions: Cow<'a, BTreeMap<Address, Function>>,
    pub provenance: Cow<'a, BTreeMap<Address, Provenance>>,
    pub summary: Option<SummaryLog<'a>>,
}

pub fn prepare_module<'a>(
    d: &'a Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    view: IrView,
    bound: Option<&'a BoundSummaries>,
    support: SupportInputs,
) -> Result<PreparedModule<'a>, String> {
    prepare_module_with_observation(d, abi, frame, view, bound, support, false)
}

fn prepare_module_with_observation<'a>(
    d: &'a Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    view: IrView,
    bound: Option<&'a BoundSummaries>,
    support: SupportInputs,
    preserve_writes: bool,
) -> Result<PreparedModule<'a>, String> {
    if view == IrView::Canonical && bound.is_none() {
        if let Some(entry) = d.functions.keys().find(|e| !d.provenance.contains_key(e)) {
            return Err(format!("missing provenance for {entry:?}"));
        }
        return Ok(PreparedModule {
            functions: Cow::Borrowed(&d.functions),
            provenance: Cow::Borrowed(&d.provenance),
            summary: None,
        });
    }
    let mut functions = BTreeMap::new();
    let mut provenance = BTreeMap::new();
    let mut summary = bound.map(|bound| SummaryLog {
        bound,
        applied: Vec::new(),
        retained: Vec::new(),
        frame,
        support,
    });
    for (&entry, canonical) in &d.functions {
        // A declared body is the project's statement, every read in it on
        // purpose: no view rewrites it, and no receipt stands in for it.
        if d.is_declared(entry) {
            functions.insert(entry, canonical.clone());
            provenance.insert(entry, Provenance::default());
            continue;
        }
        let canonical_source = d.provenance.get(&entry)
            .ok_or_else(|| format!("missing provenance for {entry:?}"))?;
        let (mut body, mut source) =
            super::prepare(canonical, canonical_source, abi, frame, view)
                .map_err(|e| format!("prepare {view:?} at {entry:?}: {e}"))?;
        if let Some(log) = &mut summary {
            let projection = l3_projection(frame);
            let decisions = l3::substitute_observing_writes(
                &mut body, &source, abi, log.bound, projection, &log.support.inputs, preserve_writes,
            )
            .map_err(|e| format!("summary projection at {entry:?}: {e}"))?;
            source = decisions.provenance;
            log.applied
                .extend(decisions.applied.into_iter().map(|a| (entry, a)));
            log.retained
                .extend(decisions.retained.into_iter().map(|r| (entry, r)));
        }
        functions.insert(entry, body);
        provenance.insert(entry, source);
    }
    Ok(PreparedModule {
        functions: Cow::Owned(functions),
        provenance: Cow::Owned(provenance),
        summary,
    })
}

impl<'m> PreparedModule<'m> {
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
        let bound = self.summary.as_ref().map(|log| log.bound);
        crate::module::analyze_for_report(&self.functions, abi, limit, &self.provenance, frame,
            (bound.is_some() || !image.is_empty()).then_some(&image), bound)
            .map_err(|error| error.to_string())
    }

    fn analyze_with_image(
        &self,
        abi: &Abi<'_>,
        limit: usize,
        frame: FrameContract,
        image: &ReadOnlyImage<'_>,
    ) -> Result<Analysis, String> {
        if let Some(log) = &self.summary {
            l3::analyze(
                &self.functions,
                abi,
                limit,
                &self.provenance,
                frame,
                Some(image),
                log.bound,
            )
        } else {
            crate::module::analyze_with_error(
                &self.functions,
                abi,
                limit,
                &self.provenance,
                frame,
                (!image.is_empty()).then_some(image),
            )
            .map_err(|error| error.to_string())
        }
    }

    /// Analyze the exact selected body in its prepared module, with the
    /// ABI-private frame and immutable image used for subsequent checks.
    fn into_check_function<'a, 'i>(
        self,
        entry: Address,
        abi: &Abi<'_>,
        limit: usize,
        readonly: &'a ReadOnlyImage<'i>,
    ) -> Result<(PreparedFunction<'a, 'i>, Option<SummaryLog<'m>>), String> {
        let mut analysis = self.analyze_with_image(abi, limit, FrameContract::AbiPrivateLocals, readonly)?;
        let frame = analysis.frames.remove(&entry).ok_or("no private stack frame was proved for the function")?;
        let facts = analysis.ranges.remove(&entry).ok_or("missing value analysis")?;
        let function = match self.functions {
            Cow::Borrowed(functions) => functions.get(&entry).cloned(),
            Cow::Owned(mut functions) => functions.remove(&entry),
        }.ok_or("prepared module lost the function")?;
        Ok((PreparedFunction { function: Cow::Owned(function), facts, frame: Some(frame), readonly, ordinary_ram: true, origin: None }, self.summary))
    }
}

impl SummaryLog<'_> {
    pub fn contract(&self) -> &'static str {
        match self.frame {
            FrameContract::AbiPrivateLocals => l3::ABI_PRIVATE_PROJECTION_CONTRACT,
            FrameContract::StrictFlatMemory => l3::ABI_REGISTER_PROJECTION_CONTRACT,
        }
    }

    /// Count local inlines, admitted stateful call interfaces, and remaining executable calls separately.
    pub fn counts(&self, analysis: &Analysis) -> BTreeMap<Address, (usize, usize, usize)> {
        let mut counts = BTreeMap::<Address, (usize, usize, usize)>::new();
        for (_, a) in &self.applied {
            counts.entry(a.callee).or_default().0 += 1;
        }
        for (_, r) in &self.retained {
            if let Some(at) = r.callee
                && self.bound.get(&at).is_some()
            {
                counts.entry(at).or_default().2 += 1;
            }
        }
        for (_, call) in analysis.stateful_calls() {
            if matches!(call.disposition, StatefulDisposition::Applied) {
                counts.entry(call.callee).or_default().1 += 1;
            }
        }
        counts
    }

    pub fn write_text(&self, out: &mut impl Write, analysis: &Analysis) -> io::Result<()> {
        writeln!(
            out,
            "L3 conditional summary projection; canonical executable unchanged. {}",
            self.contract()
        )?;
        writeln!(
            out,
            "  Image/target/spec/receipt hashes checked, not authenticated. Verification was recorded for the tested domain; differential is not a proof of the projection."
        )?;
        if self.support.scanned != 0 {
            let limits = self.support.limits.unwrap_or(SUPPORT_LIMITS);
            writeln!(
                out,
                "  Auxiliary static argument-read analysis: {} canonical bodies, limit {} functions / {} blocks / {} targets; no additional call substitution",
                self.support.scanned, limits.max_functions, limits.max_blocks_per_function, limits.max_indirect_targets
            )?;
            for (at, args) in &self.support.direct {
                writeln!(
                    out,
                    "    {:#x}/ctx{} may read incoming ABI argument registers {:?} before replacement",
                    at.pc, at.context.0, args
                )?;
            }
        } else if let Some(reason) = &self.support.diagnostic {
            writeln!(
                out,
                "  Auxiliary argument-read analysis unavailable: {reason}"
            )?;
        }
        for (addr, (scalar, stateful, retained)) in self.counts(analysis) {
            let Some(s) = self.bound.get(&addr) else {
                continue;
            };
            let r = &s.record;
            writeln!(
                out,
                "  {:#x}/ctx{} {}: {scalar} scalar inlines; {stateful} stateful interfaces; {retained} retained call sites; {}",
                addr.pc,
                addr.context.0,
                r.spec,
                serde_json::to_string(&r.verification).map_err(io::Error::other)?
            )?;
            writeln!(
                out,
                "    contract: {}; verified domain: {}",
                r.contract.domain, r.contract.test_domain
            )?;
        }
        let mut reasons = BTreeMap::new();
        for (_, r) in &self.retained {
            *reasons.entry(r.reason.as_str()).or_insert(0usize) += 1;
        }
        for (_, call) in analysis.stateful_calls() {
            if let StatefulDisposition::Retained { reason } = &call.disposition {
                *reasons.entry(reason.as_str()).or_insert(0usize) += 1;
            }
        }
        for (why, n) in reasons {
            writeln!(out, "  retained ({n}): {why}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_provenance_rejects_borrowed_and_rewritten_views() -> Result<(), String> {
        let mut d = Discovery::default();
        let entry = Address { context: arch_gba::THUMB, pc: 0x1000 };
        d.functions.insert(entry, ir_core::text::parse("fn @leaf() -> () { entry: ret }")?);
        for view in [IrView::Canonical, IrView::FactGuided] {
            let err = prepare_module(&d, &arch_gba::AAPCS, FrameContract::default(), view, None,
                SupportInputs::default()).err().ok_or("accepted missing provenance")?;
            assert_eq!(err, format!("missing provenance for {entry:?}"));
        }
        Ok(())
    }

    #[test]
    fn register_proof_rejects_discovery_without_terminator_observation() -> Result<(), String> {
        use arch_common::Lifter;

        let entry = Address { context: arch_gba::THUMB, pc: 0x0800_0000 };
        let bytes = [0x70, 0x47]; // bx lr
        let ranges = [(entry.pc, bytes.as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let code = ExecutableMap::new(&bytes, [(Window { address: entry, bytes: &bytes }, 2)])?;
        let discovery = CheckDiscovery::new(entry, &arch_gba::AAPCS, &image, &code,
            Limits::default(), &arch_gba::Gba, None, false)?;
        let registers = [arch_gba::Gba.register(ir_core::ast::RegId(0)).ok_or("missing r0")?];
        let contract = CheckContract { frame: FrameContract::StrictFlatMemory, ordinary_ram: false, registers: &registers };
        let err = discovery.proof_function(entry, 1, None, contract)
            .err().ok_or("accepted a register proof without terminator observation")?;
        assert_eq!(err, "register proofs require discovery with terminator observation enabled");
        Ok(())
    }
}
