use ir_image::ImageBytes;
use super::*;

use cartridge::{LiftMode, discovery_limits, lift_original};
use executable_view::{with_executable_subject, with_loaded_executable};
use render::report;
use request::ImageKind;

pub(crate) fn check_inline(
    out: &mut impl Write,
    (function, names): (Function, Names),
    request: ValidatedInlineCheck<'_>,
) -> Result<ReportStatus, String> {
    let request = request.into_request();
    let budget = request.budget();
    let options = Options::new(Source::Ir, request, &budget);
    let image = ReadOnlyImage::new(&[])?;
    let label = format!("standalone IR (@{})", function.name);
    let prepared = PreparedFunction::new(Cow::Owned(function), &image, None, options.ordinary_ram)?;
    let subject = Subject {
        label,
        prepared,
        names: Some(names),
        entry: None,
        image_sha1: None,
        admission: None,
        placement: Default::default(),
        boot_mapping: None,
        provenance: Provenance::new(),
        reentry_call: None,
        redirected_calls: Vec::new(),
        inlined: Vec::new(),
        retained: Vec::new(),
        calls: None,
        trampolines: BTreeMap::new(),
    };
    report(out, &options, &subject)
}

impl CheckRequest<'_> {
    fn budget(&self) -> SolverBudget {
        SolverBudget::new(self.config.settings.limits.max_calls, self.config.settings.limits.max_ticks)
    }
}

impl<'a> Options<'a> {
    fn new(source: Source<'a>, request: CheckRequest<'a>, budget: &'a SolverBudget) -> Self {
        let config = request.config;
        let settings = config.settings;
        Self {
            source,
            queries: request.queries,
            limits: settings.limits,
            budget: Some(budget),
            replay_steps: Some(settings.replay_steps),
            require_reachable: settings.require_reachable,
            synthesize: settings.synthesize,
            private_stack: settings.private_stack,
            ordinary_ram: settings.ordinary_ram,
            inline_depth: settings.inline_depth,
            emit_ir: config.emit_ir,
            seed: config.seed,
            telemetry: config.telemetry,
            json: config.format == crate::format::TextFormat::Json,
            caller_index: None,
            summary_requested: false,
        }
    }
}

fn indirect_sink(options: &Options<'_>) -> bool {
    options.queries.iter().any(|q| matches!(q, CheckQuery::Sink { selector: "indirect" }))
}

fn with_n64_subject<T>(
    options: &Options<'_>,
    root: crate::n64::CheckRoot,
    boot: Option<&VerifiedBoot<'_>>,
    use_subject: impl FnOnce(&mut Subject<'_, '_>, &crate::audit::DivisionAudit) -> Result<T, String>,
) -> Result<T, String> {
    let crate::n64::CheckRoot {
        function: f,
        entry: root,
        digest,
        provenance,
        reentry_call,
        boot_entry,
        mapping,
        admission,
        divisions,
    } = root;
    let image = ReadOnlyImage::new(boot.map_or(&[][..], |b| &b.spans))?;
    let prepared =
        PreparedFunction::new(Cow::Owned(f), &image, options.private_stack.then_some(&O32), options.ordinary_ram)?;
    let aligned = options.source.aligned();
    let mut subject = Subject {
        label: format!("N64 {:#018x} sha1={digest} aligned_loads={aligned}", root.pc),
        entry: Some(root),
        image_sha1: Some(digest),
        admission: Some(admission),
        prepared,
        names: None,
        provenance,
        reentry_call,
        placement: boot.map_or(
            ir_index::ImagePlacement::MappedBoot { entry: boot_entry, memory: ir_index::BootMemory::Mutable },
            |b| b.placement,
        ),
        boot_mapping: Some(mapping),
        redirected_calls: Vec::new(),
        inlined: Vec::new(),
        retained: Vec::new(),
        trampolines: BTreeMap::new(),
        calls: None,
    };
    use_subject(&mut subject, &divisions)
}

impl BoundImage<'_, '_> {
    pub(crate) fn abi(&self) -> &'static arch_common::Abi<'static> {
        self.image.abi()
    }

    /// The arithmetic lifter uses concrete loader bytes, not the static
    /// import model. Compute this once, outside the per-function budget.
    pub(crate) fn audit_admission<'a>(
        &self,
        index: &'a ir_index::Index,
        boot: Option<&VerifiedBoot<'_>>,
    ) -> NumericAdmission<'a> {
        let placement = boot.map_or_else(|| self.image.placement(), |b| b.placement);
        ir_index::AdmissionCapabilities::numeric(index, placement, false, ir_index::MxcsrAssumption::Checked, || {
            match self.image.bytes() {
                ImageBytes::Elf(image) => {
                    executable_view::admission(LoadedExecutable::Elf(image), None, &crate::eval::concrete_readonly(self.image))
                }
                ImageBytes::Pe(image) => {
                    executable_view::admission(LoadedExecutable::Pe(image), None, &crate::eval::concrete_readonly(self.image))
                }
                ImageBytes::Gba { .. } => {
                    let cartridge = self.cartridge.ok_or(NumericRejection::MissingMatchedElf)?;
                    Some(cartridge_admission(cartridge, cartridge.readonly()))
                }
                // A verified mutable boot mapping has code evidence but no immutable spans.
                ImageBytes::N64(_) => boot.map(|b| b.admission),
            }
            .ok_or(NumericRejection::MissingConcreteEvidence)
        })
    }

    pub(crate) fn check(
        out: &mut impl Write,
        root: BoundRoot<'_>,
        request: ValidatedImageCheck<'_, '_, '_, '_>,
        caller_index: Option<CallerSource<'_>>,
    ) -> Result<ReportStatus, AnalysisError> {
        let (image, request) = request.into_parts();
        if request.config.use_caller_ranges != caller_index.is_some() {
            return Err("caller ranges require an index".into());
        }
        let budget = request.budget();
        let source = image.source(root, request.config.settings)?;
        let mut options = Options::new(source, request, &budget);
        options.caller_index = caller_index;
        options.summary_requested = image.receipts.is_some();
        if image.receipts.is_some() { options.private_stack = true; options.ordinary_ram = true; }
        image.prepare_subject(&options, false, |subject| report(out, &options, subject))
    }

    pub(crate) fn has_overrides(&self) -> bool {
        self.project_data.is_some() || self.receipts.is_some()
    }

    pub(super) fn image_kind(&self) -> ImageKind {
        match self.image.bytes() {
            ImageBytes::Gba { .. } => ImageKind::Cartridge,
            ImageBytes::N64(_) => ImageKind::N64,
            ImageBytes::Elf(_) | ImageBytes::Pe(_) => ImageKind::X86,
        }
    }

    pub(crate) fn with_subject<T>(
        &self,
        root: BoundRoot<'_>,
        settings: BoundOptions,
        phase: bool,
        use_subject: impl FnOnce(&Subject<'_, '_>, &dyn Lifter, &SolverBudget) -> Result<T, String>,
    ) -> Result<T, String> {
        let budget = SolverBudget::new(settings.limits.max_calls, settings.limits.max_ticks);
        let options = self.options(root, settings, &budget)?;
        let arch = options.source.arch().expect("bound guest architecture");
        self.prepare_subject(&options, phase, |subject| use_subject(subject, arch, &budget)).map_err(|e| e.to_string())
    }

    /// Keep discovery and all projections for an index prefix on one allowance.
    pub(crate) fn with_budget<T>(
        &self,
        entry: ir_index::GuestCodePc,
        settings: BoundOptions,
        budget: &SolverBudget,
        boot: Option<&VerifiedBoot<'_>>,
        use_subject: impl FnOnce(&Subject<'_, '_>, &crate::audit::DivisionAudit) -> Result<T, String>,
    ) -> Result<T, String> {
        let code = entry;
        let entry = code.address();
        let thumb = matches!(self.image.bytes(), ImageBytes::Gba { .. }) && entry.context == arch_common::registers::gba::THUMB;
        let root = format!("{:#x}", entry.pc | u64::from(thumb));
        let options = self.options(root.as_str().into(), settings, budget)?;
        if matches!(self.image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)) {
            // Index labels and analysis-only thunk redirects are not
            // executable facts. Use replay's admission and immutable spans.
            let lifter = ir_image::elf::analysis_lifter(false);
            let spans = crate::eval::concrete_readonly(self.image);
            let proof = std::cell::RefCell::new(crate::eval_status::ProofStatus::default());
            return with_executable_subject(
                &options,
                entry,
                self.abi(),
                &spans,
                (root.clone(), self.image.digest(), self.image.placement(), None),
                (false, None, true),
                |root, at| {
                    let mut unit = crate::eval::guard_loader_bytes(
                        self.image,
                        at,
                        || match self.image.bytes() {
                            ImageBytes::Elf(image) => executable::elf_decode(image, root, at, &lifter),
                            ImageBytes::Pe(image) => image.decode_scoped(root, at, &lifter),
                            ImageBytes::Gba { .. } | ImageBytes::N64(_) => unreachable!(),
                        },
                        |_, _| Err("instruction overlaps unverified loader bytes".into()),
                    )?;
                    if let Some(unit) = &mut unit {
                        proof.borrow_mut().prepare(unit, at)?;
                    }
                    Ok(unit)
                },
                |s, audit| {
                    proof.borrow().check()?;
                    use_subject(s, audit)
                },
            );
        }
        if let ImageBytes::N64(image) = self.image.bytes() {
            let root = crate::n64::check_loaded_root(
                image,
                code,
                self.project_data,
                options.source.aligned(),
                discovery_limits(true),
                false,
                (true, boot),
            )?;
            return with_n64_subject(&options, root, boot, |s, audit| use_subject(s, audit));
        }
        self.prepare_subject(&options, false, |subject| use_subject(subject, &Default::default())).map_err(|e| e.to_string())
    }

    fn source<'a>(&'a self, root: BoundRoot<'a>, settings: BoundOptions) -> Result<Source<'a>, String> {
        let root = match (self.image.bytes(), root) {
            (ImageBytes::N64(_), BoundRoot::Auto(text)) => {
                BoundRoot::Explicit(crate::n64::automatic(text, self.project_data)?)
            }
            _ => root,
        };
        Ok(Source::Bound { image: self.image, root, aligned: settings.aligned, mxcsr: settings.mxcsr })
    }

    fn options<'a>(
        &'a self,
        root: BoundRoot<'a>,
        settings: BoundOptions,
        budget: &'a SolverBudget,
    ) -> Result<Options<'a>, String> {
        self.image_kind().validate_contract(settings, self.has_overrides())?;
        let source = self.source(root, settings)?;
        let request = CheckRequest::new(&[], settings, crate::format::TextFormat::Text);
        Ok(Options::new(source, request, budget))
    }

    fn prepare_subject<T>(
        &self,
        options: &Options<'_>,
        phase: bool,
        use_subject: impl FnOnce(&Subject<'_, '_>) -> Result<T, String>,
    ) -> Result<T, AnalysisError> {
        let Source::Bound { root, mxcsr, aligned, .. } = options.source else { unreachable!("bound source") };
        let use_subject = |subject: &mut Subject<'_, '_>| {
            if let Some(session) = self.receipts {
                if phase || options.inline_depth != 0 { return Err("checked applications require original, unexpanded calls".into()); }
                if let Err(why) = session.bind(self.image, self.cartridge, subject, mxcsr, aligned) {
                    return Ok(Err(AnalysisError::Receipt(why)));
                }
            }
            use_subject(subject).map(Ok)
        };
        match self.image.bytes() {
            ImageBytes::Elf(image) => with_loaded_executable(
                options,
                root.executable(self.abi())?,
                mxcsr,
                LoadedExecutable::Elf(image),
                (phase, self.project_data),
                use_subject,
            ),
            ImageBytes::Pe(image) => with_loaded_executable(
                options,
                root.executable(self.abi())?,
                mxcsr,
                LoadedExecutable::Pe(image),
                (phase, self.project_data),
                use_subject,
            ),
            ImageBytes::Gba { .. } => {
                let cartridge = self.cartridge.ok_or("guest analysis requires a matched cartridge ELF and ROM")?;
                let fallback_image;
                let readonly = if let Some(readonly) = self.readonly {
                    readonly
                } else {
                    fallback_image = ReadOnlyImage::new(cartridge.readonly())?;
                    &fallback_image
                };
                let memory =
                    Memory { readonly, private_stack: options.private_stack, ordinary_ram: options.ordinary_ram };
                let mut subject = lift_original(
                    cartridge,
                    root.executable(self.abi())?,
                    memory,
                    options.inline_depth,
                    indirect_sink(options),
                    LiftMode {
                        solver: options.budget.map(|budget| (options.limits, budget)),
                        bounded: true,
                        phase,
                    },
                )?;
                subject.image_sha1 = Some(self.image.digest().to_owned());
                subject.admission =
                    options.caller_index.as_ref().map(|_| cartridge_admission(cartridge, readonly.ranges()));
                use_subject(&mut subject)
            }
            ImageBytes::N64(image) => {
                let target = match root.executable(self.abi())? {
                    ElfRoot::Entry(site) => site.code(),
                    ElfRoot::Symbol(name) => crate::n64::project_entry(name, self.project_data)?,
                };
                let root = crate::n64::check_loaded_root(
                    image,
                    target,
                    self.project_data,
                    aligned,
                    discovery_limits(true),
                    phase,
                    (false, None),
                )?;
                with_n64_subject(options, root, None, |subject, _| use_subject(subject))
            }
        }?
    }
}

use crate::inspect::cartridge_admission;
