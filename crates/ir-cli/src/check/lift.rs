use super::*;
use ir_core::observation::CommitPoint;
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
    let subject = IrSubject::new(function, Some(names), &image, options.ordinary_ram)?;
    report(out, &options, &Subject::Ir(&subject))
}

impl CheckRequest<'_> {
    fn budget(&self) -> SolverBudget {
        SolverBudget::new(
            self.config.settings.limits.max_calls,
            self.config.settings.limits.max_ticks,
        )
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
    options
        .queries
        .iter()
        .any(|q| matches!(q, CheckQuery::Sink { selector: "indirect" }))
}

impl BoundImage<'_, '_> {
    pub(crate) fn abi(&self) -> &'static arch_common::Abi<'static> {
        self.image.abi()
    }
    pub(crate) fn check(
        out: &mut impl Write,
        root: BoundRoot<'_>,
        request: ValidatedImageCheck<'_, '_, '_, '_>,
        caller_index: Option<&Path>,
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
        if image.receipts.is_some() {
            options.private_stack = true;
            options.ordinary_ram = true;
        }
        let observe = if options.queries.iter().any(CheckQuery::observes_registers) {
            CommitPoint::Terminator
        } else {
            CommitPoint::Exit
        };
        image.prepare_subject(&options, observe, false, |subject| {
            report(out, &options, &Subject::Machine(subject))
        })
    }

    pub(crate) fn has_overrides(&self) -> bool {
        self.project_data.is_some() || self.receipts.is_some() || self.image.is_patched()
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
        observe: CommitPoint,
        use_subject: impl FnOnce(&MachineSubject<'_>, &dyn Lifter, &SolverBudget) -> Result<T, String>,
    ) -> Result<T, String> {
        let budget = SolverBudget::new(settings.limits.max_calls, settings.limits.max_ticks);
        let options = self.options(root, settings, &budget)?;
        let arch = options.source.arch().expect("bound guest architecture");
        self.prepare_subject(&options, observe, settings.include_exceptions, |subject| use_subject(subject, arch, &budget))
            .map_err(|e| e.to_string())
    }

    fn source<'a>(&'a self, root: BoundRoot<'a>, settings: BoundOptions) -> Result<Source<'a>, String> {
        let root = match (self.image.bytes(), root) {
            (ImageBytes::N64(_), BoundRoot::Auto(text) | BoundRoot::Explicit(ElfRoot::Symbol(text))) => {
                BoundRoot::Explicit(crate::n64::automatic(text, self.project_data)?)
            }
            _ => root,
        };
        Ok(Source::Bound {
            image: self.image,
            root,
            aligned: settings.aligned,
            mxcsr: settings.mxcsr,
        })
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
        observe: CommitPoint,
        include_exceptions: bool,
        use_subject: impl FnOnce(&MachineSubject<'_>) -> Result<T, String>,
    ) -> Result<T, AnalysisError> {
        let Source::Bound {
            root, mxcsr, aligned, ..
        } = options.source
        else {
            unreachable!("bound source")
        };
        let entry = match (self.image.bytes(), root.executable(self.abi())?) {
            (ImageBytes::Elf(image), ElfRoot::Symbol(name)) => executable::elf_symbol(image, name)?,
            (ImageBytes::Elf(image), ElfRoot::Entry(pc)) => executable::code_entry(pc.code(), |pc| image.code_end(pc))?,
            (ImageBytes::Pe(image), ElfRoot::Symbol(name)) => executable::pe_symbol(image, name)?,
            (ImageBytes::Pe(image), ElfRoot::Entry(pc)) => executable::code_entry(pc.code(), |pc| image.code_end(pc))?,
            (ImageBytes::Gba { .. }, selector)
                if self.image.is_patched() && self.image.identity().matched_symbols() =>
            {
                match selector {
                    ElfRoot::Symbol(name) => {
                        let hits: Vec<_> = self
                            .image
                            .symbols()
                            .functions()
                            .iter()
                            .filter(|(_, (n, _))| n == name)
                            .map(|(&at, _)| at)
                            .collect();
                        match hits.as_slice() {
                            &[entry] => entry,
                            [] => return Err(format!("unknown patched GBA symbol {name:?}").into()),
                            _ => return Err(format!("ambiguous patched GBA symbol {name:?}").into()),
                        }
                    }
                    ElfRoot::Entry(site) => {
                        let sel = site.selector();
                        let ctx = match sel.context {
                            Some(c) => ir_core::ast::ContextId(c),
                            None => {
                                let matches: Vec<u32> = self
                                    .image
                                    .executable()
                                    .ranges()
                                    .iter()
                                    .filter(|r| (r.start..r.end).contains(&sel.pc))
                                    .map(|r| r.context)
                                    .collect::<std::collections::BTreeSet<_>>()
                                    .into_iter()
                                    .collect();
                                match matches.as_slice() {
                                    &[c] => ir_core::ast::ContextId(c),
                                    _ => return Err(format!("patched GBA entry {:#x} requires explicit ARM/Thumb context", sel.pc).into()),
                                }
                            }
                        };
                        self.image
                            .target()
                            .pc(ctx, sel.pc)
                            .map_err(|e| e.to_string())?
                            .address()
                    }
                }
            }
            (ImageBytes::Gba { .. }, selector) => {
                let cart = self
                    .cartridge
                    .ok_or("guest analysis requires a matched cartridge ELF and ROM")?;
                let selection = match selector {
                    ElfRoot::Symbol(name) => cart.select(&[name.to_owned()], &[], None)?,
                    ElfRoot::Entry(site) => {
                        let selector = site.selector();
                        cart.select(&[], &[selector.pc], selector.context.map(ir_core::ast::ContextId))?
                    }
                };
                let &[entry] = selection.roots.as_slice() else {
                    return Err("select one executable entry".into());
                };
                entry
            }
            (ImageBytes::N64(_), ElfRoot::Entry(site)) => site.code().address(),
            (ImageBytes::N64(_), ElfRoot::Symbol(name)) => {
                crate::n64::project_entry(name, self.project_data)?.address()
            }
        };
        let memory = MachineMemory::new(self.image, self.project_data)?;
        let mut request = MachinePreparation::new(&memory, entry);
        request.private_stack = options.private_stack;
        request.ordinary_ram = options.ordinary_ram;
        request.aligned = aligned;
        request.mxcsr = mxcsr;
        request.include_exceptions = include_exceptions;
        request.inline_depth = options.inline_depth;
        request.observe = observe;
        request.trampolines = indirect_sink(options);
        request.caller_ranges = options.caller_index.is_some();
        request.solver = options.budget.map(|budget| (options.limits, budget));
        request.receipts = self.receipts.map(|session| &session.checked);
        let subject = claim::prepare_machine(self.image, request)?;
        use_subject(&subject).map_err(Into::into)
    }
}
