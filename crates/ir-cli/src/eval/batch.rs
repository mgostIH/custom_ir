use super::*;

#[derive(Deserialize)]
struct IndexedFunction {
    function: PublishedSummary,
}

fn indexed_function(index: &mut WorkspaceSession, selector: &str) -> Result<IndexedFunction, String> {
    index_query(index, "--function", selector)
}

fn index_query<T: DeserializeOwned>(index: &mut WorkspaceSession, query: &str, selector: &str) -> Result<T, String> {
    struct Capped(Vec<u8>);
    impl Write for Capped {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if bytes.len() > MAX_INDEX_QUERY_BYTES - self.0.len() {
                return Err(io::Error::other("index query exceeds the eval evidence byte cap"));
            }
            self.0.extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut out = Capped(Vec::new());
    index.query_json(query, Some(selector), &mut out)?;
    serde_json::from_slice(&out.0).map_err(|err| format!("cannot decode indexed evaluation evidence: {err}"))
}

#[derive(Deserialize)]
struct Sites {
    target: Pc,
    call_sites: Vec<Site>,
    call_args_truncated: bool,
}

#[derive(Deserialize)]
pub(super) struct Site {
    pub(super) caller: Pc,
    pub(super) caller_name: String,
    pub(super) call_pc: Pc,
    pub(super) args: Vec<CallSiteArg>,
    #[serde(default)]
    pub(super) call_args_truncated: bool,
}

#[derive(Clone, Copy, Serialize)]
struct EvidenceProvenance {
    declared: bool,
    proved_receipt: bool,
    linked_library: bool,
}

impl From<&PublishedSummary> for EvidenceProvenance {
    fn from(row: &PublishedSummary) -> Self {
        Self { declared: row.machine().declared, proved_receipt: row.local().proved_receipt, linked_library: row.local().linked_library }
    }
}

fn lifted_inputs(guest: &Guest<'_, '_>, entry: Address, body: &ResolvedFunction) -> Result<Vec<u16>, String> {
    let widths = eval_lift::token_widths(guest.abi, guest.lifter);
    let observation = status::replay(status::layout(guest.x86(), &widths));
    let analysis = ir_analysis::module::analyze_observed(
        &BTreeMap::from([(entry, (*body.function).clone())]), guest.abi, 100_000,
        &BTreeMap::new(), Default::default(), &observation,
    ).map_err(|error| error.to_string())?;
    let signature = analysis.signatures.get(&entry).ok_or("no lifted entry signature")?;
    Ok(signature.inputs.keys().filter(|&&id| guest.abi.is_arg_register(id)).map(|id| id.0).collect())
}

impl ValidatedBatch {
    pub(crate) fn evaluate(self, image: &Image, index: &mut WorkspaceSession) -> Result<Value, String> {
        batch(image, index, self.0)
    }
}

fn batch(image: &Image, index: &mut WorkspaceSession, mut opts: BatchOptions) -> Result<Value, String> {
    let requested = Literal::Text(std::mem::take(&mut opts.target));
    image.check_index(index.header())?;
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let selected = guest.select(&requested, Some(index))?;
    let Literal::Text(requested) = requested else { unreachable!("batch target is a string") };
    let selector = Pc::from(selected).to_string();
    let target = match indexed_function(index, &selector) {
        Ok(row) => Some(row.function),
        Err(error) if error.ends_with(": no indexed body") => None,
        Err(error) => return Err(error),
    };
    let blockers = eligibility_blockers(target.as_ref());
    if !opts.force && !blockers.is_empty() {
        return Err(format!(
            "target {requested:?} is not eligible: {}; use --force to override indexed eligibility only",
            blockers.join(", ")
        ));
    }
    let sites: Sites = index_query(index, "--call-sites", &selector)?;
    if Pc::from(selected) != sites.target {
        return Err("indexed call-site target changed".into());
    }
    let cfg = guest.config(opts.max_steps, opts.assume_default_mxcsr, opts.include_initial_data)?;
    let mut contracts = contracts(&guest, &cfg, opts.include_initial_data);
    contracts["caller_frame"] = json!({"initial_contents":"unknown", "bytes_after_last_pointer":FRAME_BUFFER,
        "max_bytes":MAX_BUFFER, "relative_offsets":"preserved", "coordinates":"re-lifted caller under the ABI frame contract"});
    contracts["declared_index_evidence"] = json!("conditional on indexed declarations; execution uses guest bytes");
    contracts["call_site_arguments"] =
        json!("constants and frame offsets re-verified from guest code and concrete immutable bytes");
    let mut run = BatchRun::new(&guest, cfg, selected, &opts);
    let lifted_inputs = if target.is_none() && !sites.call_sites.is_empty() {
        run.root()?.map(|body| lifted_inputs(&guest, selected, body))
    } else {
        None
    };
    contracts["required_inputs_source"] = json!(if target.is_some() {
        Some("indexed-summary")
    } else if lifted_inputs.is_some() {
        Some("lifted-register-live-ins")
    } else {
        None
    });
    let inputs = target
        .as_ref()
        .map(|target| Ok(target.local().inputs.as_slice()))
        .or_else(|| lifted_inputs.as_ref().map(|inputs| inputs.as_deref().map_err(String::as_str)));
    let mut call_sites = sites.call_sites;
    call_sites.sort_by_key(|s| (s.caller, s.call_pc));
    let omitted = call_sites.len().saturating_sub(opts.max_sites);
    let rows = call_sites
        .into_iter()
        .take(opts.max_sites)
        .map(|site| run.site(index, &site, inputs))
        .collect::<Result<Vec<_>, _>>()?;
    let failed = rows.len() - run.returned - run.skipped;
    Ok(json!({"image_sha1":image.digest(), "entry":sites.target, "target":requested,
        "index_sha1":index.header().semantic_contract.sha1, "index_version":ir_index::CURRENT_SCHEMA_VERSION, "forced":opts.force,
        "target_provenance":target.as_ref().map(EvidenceProvenance::from),
        "blocking_effects":blockers, "contracts":contracts, "call_sites":rows, "grouped_results":render::grouped_results(&rows),
        "call_args_truncated":sites.call_args_truncated,
        "summary":{"returned":run.returned, "skipped":run.skipped, "failed":failed, "omitted":omitted, "steps":run.steps,
            "lifted_functions":run.resolver.lift_count(),
            "max_steps":opts.max_steps, "max_total_steps":opts.max_total_steps, "max_sites":opts.max_sites}}))
}

fn eligibility_blockers(target: Option<&PublishedSummary>) -> Vec<&'static str> {
    let Some(f) = target else { return vec!["missing_function_summary"] };
    [
        (f.local().unmodeled, "unmodeled"),
        (f.machine().effects.device_read, "device_read"),
        (f.machine().effects.device_write, "device_write"),
        (f.machine().effects.barrier, "barrier"),
        (f.machine().effects.unknown_call, "unknown_call"),
        (f.failure().is_some(), "failure"),
        (f.machine().declared, "declared"),
    ]
    .into_iter()
    .filter_map(|(set, flag)| set.then_some(flag))
    .collect()
}

struct BatchRun<'g, 'a, 'e> {
    resolver: Resolver<'g, 'a, 'e>,
    config: SandboxConfig,
    entry: Address,
    max_steps: usize,
    max_total_steps: usize,
    include_initial_data: bool,
    root: Option<Option<ResolvedFunction>>,
    caller_layout: Option<(Pc, Option<CallerFacts>)>,
    predecessor_budget: usize,
    callers: BTreeMap<Pc, EvidenceProvenance>,
    steps: usize,
    returned: usize,
    skipped: usize,
}

impl<'g, 'a, 'e> BatchRun<'g, 'a, 'e> {
    fn new(guest: &'g Guest<'a, 'e>, config: SandboxConfig, entry: Address, opts: &BatchOptions) -> Self {
        Self {
            resolver: Resolver::new(guest, &[]),
            config,
            entry,
            max_steps: opts.max_steps,
            max_total_steps: opts.max_total_steps,
            include_initial_data: opts.include_initial_data,
            root: None,
            caller_layout: None,
            predecessor_budget: MAX_PREDECESSOR_LIFTS,
            callers: BTreeMap::new(),
            steps: 0,
            returned: 0,
            skipped: 0,
        }
    }

    fn root(&mut self) -> Result<Option<&ResolvedFunction>, String> {
        if self.root.is_none() {
            self.root = Some(self.resolver.resolve(self.entry)?);
        }
        Ok(self.root.as_ref().and_then(Option::as_ref))
    }

    fn site(
        &mut self,
        index: &mut WorkspaceSession,
        site: &Site,
        inputs: Option<Result<&[u16], &str>>,
    ) -> Result<Value, String> {
        let guest = self.resolver.guest;
        self.config.initial_regs.retain(|id, _| guest.lifter.register(*id).is_none());
        self.config.buffers.clear();
        self.config.buffer_aliases.clear();
        self.config.stack_buffer = None;
        self.config.max_steps = self.max_steps.min(self.max_total_steps - self.steps);
        let needs_caller = self.config.max_steps != 0
            && site.args.iter().any(|arg| matches!(arg.value, CallArgValue::Frame { .. } | CallArgValue::Const { .. }));
        if needs_caller && self.caller_layout.as_ref().is_none_or(|(caller, _)| *caller != site.caller) {
            self.root()?;
            self.caller_layout = Some((site.caller, CallerFacts::new(&mut self.resolver, site.caller.into()).ok()));
        }
        let provenance = match self.callers.entry(site.caller) {
            std::collections::btree_map::Entry::Occupied(slot) => *slot.get(),
            std::collections::btree_map::Entry::Vacant(slot) => {
                let caller = indexed_function(index, &site.caller.to_string())?;
                *slot.insert(EvidenceProvenance::from(&caller.function))
            }
        };
        let mut row = json!({"caller":site.caller, "caller_name":site.caller_name, "call_pc":site.call_pc,
            "inputs":site.args, "call_args_truncated":site.call_args_truncated, "caller_provenance":provenance,
            "steps":0, "output_regs":{}, "buffers":{}, "preview":null});
        let proof = if needs_caller {
            self.caller_layout.as_mut().and_then(|(_, caller)| {
                caller.as_mut()?.prove(&mut self.resolver, self.entry, site, &mut self.predecessor_budget)
            })
        } else {
            None
        };
        let eligibility = if self.config.max_steps == 0 {
            Err("total step budget exhausted".into())
        } else {
            match inputs {
                Some(Ok(inputs)) => site_inputs(guest, &mut self.config, inputs, site, proof),
                Some(Err(error)) => Err(format!("cannot establish required arguments: {error}")),
                None => Ok(()),
            }
        };
        if let Err(reason) = eligibility {
            row["verdict"] = json!({"kind":"Skipped", "reason":reason});
            self.skipped += 1;
        } else {
            self.execute_site(site, &mut row)?;
        }
        Ok(row)
    }

    fn execute_site(&mut self, site: &Site, row: &mut Value) -> Result<(), String> {
        self.root()?;
        let Some(body) = self.root.as_ref().and_then(Option::as_ref) else {
            row["verdict"] =
                declared_verdict(&Verdict::UnmodeledCall { target: self.entry, pc: Some(site.call_pc.into()) });
            return Ok(());
        };
        let guest = self.resolver.guest;
        let run = sandbox::evaluate(&body.function, &body.provenance, self.entry, &self.config, &mut self.resolver)?;
        self.steps += run.steps;
        self.returned += usize::from(run.verdict == Verdict::Returned);
        row["steps"] = json!(run.steps);
        row["verdict"] = guest.verdict(&run.verdict, !self.include_initial_data);
        row["output_regs"] = json!(registrations(guest, &run.state.registers, Some(&run.state.observations)));
        let buffers = buffers(&run);
        if let Some(buffer) = buffers.values().next() {
            row["preview"] = buffer["preview"].clone();
        }
        row["buffers"] = json!(buffers);
        Ok(())
    }
}
