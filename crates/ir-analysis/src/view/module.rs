use crate::{
    Analysis,
    discover::{Discovery, IndirectResolver, Limits, discover_for_check},
    frame::{self, Frame, FrameContract},
    l3,
    value::{self, ValueAnalysis},
    view::IrView,
};
use arch_common::{Abi, Lifted, Lifter, RegDesc, Window};
use ir_core::{
    ast::Function,
    provenance::{Address, Provenance},
};
use ir_passes::ReadOnlyImage;
use std::{
    borrow::Cow,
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
    let roots: BTreeSet<_> = d.functions.values().flat_map(|f| &f.blocks)
        .filter_map(|b| crate::extract::destination(&b.term)).collect();
    let roots: Vec<_> = roots.into_iter().take(SUPPORT_LIMITS.max_functions).collect();
    if roots.is_empty() {
        return SupportInputs::default();
    }
    let result = scan(&roots, SUPPORT_LIMITS)
    .and_then(|d| {
        let scanned = d.functions.len();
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

/// An immutable proof subject. Its facts and optional frame can only be derived
/// from the body stored here, under the memory assumptions stored alongside it.
pub struct PreparedFunction<'a, 'i> {
    function: Cow<'a, Function>,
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
        Ok(Self { function, facts, frame, readonly, ordinary_ram, owner: Default::default() })
    }

    pub fn owner(&self) -> &std::sync::Arc<()> { &self.owner }
    pub fn function(&self) -> &Function { &self.function }
    pub fn facts(&self) -> &ValueAnalysis { &self.facts }
    pub fn frame(&self) -> Option<&Frame> { self.frame.as_ref() }
    pub fn readonly(&self) -> &'a ReadOnlyImage<'i> { self.readonly }
    pub fn ordinary_ram(&self) -> bool { self.ordinary_ram }

    /// Consume the preparation before changing the body.
    pub fn into_function(self) -> Function { self.function.into_owned() }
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
    observe_terminators: bool,
}

pub struct CheckContract<'a> {
    pub frame: FrameContract,
    pub ordinary_ram: bool,
    /// Empty for proofs that can only observe the ABI register projection.
    pub registers: &'a [RegDesc],
}

impl<'a, 'i> CheckDiscovery<'a, 'i> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(entry: Address, abi: &'a Abi<'a>, image: &'a ReadOnlyImage<'i>, code: &ExecutableMap<'i>, limits: Limits,
        lifter: &dyn Lifter, resolver: Option<&mut dyn IndirectResolver>,
        observe_terminators: bool) -> Result<Self, String> {
        let observation = if observe_terminators { super::Observation::Terminator } else { super::Observation::None };
        Self::new_observing(entry, abi, image, code, limits, lifter, resolver, observation)
    }

    /// Retain the order and provenance of register effects inside each block.
    pub fn new_phase(entry: Address, abi: &'a Abi<'a>, image: &'a ReadOnlyImage<'i>, code: &ExecutableMap<'i>, limits: Limits,
        lifter: &dyn Lifter, resolver: Option<&mut dyn IndirectResolver>) -> Result<Self, String> {
        Self::new_observing(entry, abi, image, code, limits, lifter, resolver, super::Observation::Instruction)
    }

    #[allow(clippy::too_many_arguments)]
    fn new_observing(entry: Address, abi: &'a Abi<'a>, image: &'a ReadOnlyImage<'i>, code: &ExecutableMap<'i>, limits: Limits,
        lifter: &dyn Lifter, resolver: Option<&mut dyn IndirectResolver>, observation: super::Observation) -> Result<Self, String> {
        if !image.ranges().iter().all(|(_,span)|crate::project::is_backed_by(code.image, span)) {
            return Err("discovery immutable ranges must be slices of the proof image".into());
        }
        let body = discover_for_check(entry, abi, image.ranges(), limits, |root, at| code.decode_scoped(root, at, lifter), resolver, observation)?;
        Ok(Self { body, image, abi, observe_terminators: !matches!(observation, super::Observation::None) })
    }

    pub fn discovery(&self) -> &Discovery { &self.body }

    /// Prepare the unmodified discovery body; proof consumers bind applications separately.
    pub fn proof_function(&self, entry: Address, limit: usize, contract: CheckContract<'_>)
        -> Result<(PreparedFunction<'a,'i>, Provenance), String> {
        let CheckContract { frame, ordinary_ram, registers } = contract;
        if !registers.is_empty() && !self.observe_terminators {
            return Err("register proofs require discovery with terminator observation enabled".into());
        }
        let source = self.body.provenance.get(&entry).cloned().ok_or("missing proof provenance")?;
        let proof = if frame == FrameContract::AbiPrivateLocals {
            prepare_module(&self.body, self.abi, frame, IrView::Canonical)?
                .into_check_function(entry, self.abi, limit, self.image)?
        } else {
            let function = self.body.functions.get(&entry).ok_or("missing proof function")?;
            PreparedFunction::new(Cow::Owned(function.clone()), self.image, None, ordinary_ram)?
        };
        Ok((proof, source))
    }
}

pub struct PreparedModule<'a> {
    pub functions: Cow<'a, BTreeMap<Address, Function>>,
    pub provenance: Cow<'a, BTreeMap<Address, Provenance>>,
}

pub fn prepare_module<'a>(
    d: &'a Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    view: IrView,
) -> Result<PreparedModule<'a>, String> {
    if view == IrView::Canonical {
        if let Some(entry) = d.functions.keys().find(|e| !d.provenance.contains_key(e)) {
            return Err(format!("missing provenance for {entry:?}"));
        }
        return Ok(PreparedModule {
            functions: Cow::Borrowed(&d.functions),
            provenance: Cow::Borrowed(&d.provenance),
        });
    }
    let mut functions = BTreeMap::new();
    let mut provenance = BTreeMap::new();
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
        let (body, source) =
            super::prepare(canonical, canonical_source, abi, frame, view)
                .map_err(|e| format!("prepare {view:?} at {entry:?}: {e}"))?;
        functions.insert(entry, body);
        provenance.insert(entry, source);
    }
    Ok(PreparedModule {
        functions: Cow::Owned(functions),
        provenance: Cow::Owned(provenance),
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
        crate::module::analyze_for_report(&self.functions, abi, limit, &self.provenance, frame,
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
        let function = match self.functions {
            Cow::Borrowed(functions) => functions.get(&entry).cloned(),
            Cow::Owned(mut functions) => functions.remove(&entry),
        }.ok_or("prepared module lost the function")?;
        Ok(PreparedFunction { function: Cow::Owned(function), facts, frame: Some(frame), readonly, ordinary_ram: true, owner: Default::default() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_provenance_rejects_borrowed_and_rewritten_views() -> Result<(), String> {
        let mut d = Discovery::default();
        let entry = Address { context: arch_common::registers::gba::THUMB, pc: 0x1000 };
        d.functions.insert(entry, ir_core::text::parse("fn @leaf() -> () { entry: ret }")?);
        for view in [IrView::Canonical, IrView::FactGuided] {
            let err = prepare_module(&d, &arch_common::abi::AAPCS, FrameContract::default(), view).err().ok_or("accepted missing provenance")?;
            assert_eq!(err, format!("missing provenance for {entry:?}"));
        }
        Ok(())
    }

    #[test]
    fn register_proof_rejects_discovery_without_terminator_observation() -> Result<(), String> {
        use arch_common::Lifter;

        let entry = Address { context: arch_common::registers::gba::THUMB, pc: 0x0800_0000 };
        let bytes = [0x70, 0x47]; // bx lr
        let ranges = [(entry.pc, bytes.as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let code = ExecutableMap::new(&bytes, [(Window { address: entry, bytes: &bytes }, 2)])?;
        let discovery = CheckDiscovery::new(entry, &arch_common::abi::AAPCS, &image, &code,
            Limits::default(), &arch_gba::Gba, None, false)?;
        let registers = [arch_gba::Gba.register(ir_core::ast::RegId(0)).ok_or("missing r0")?];
        let contract = CheckContract { frame: FrameContract::StrictFlatMemory, ordinary_ram: false, registers: &registers };
        let err = discovery.proof_function(entry, 1, contract)
            .err().ok_or("accepted a register proof without terminator observation")?;
        assert_eq!(err, "register proofs require discovery with terminator observation enabled");
        Ok(())
    }
}
