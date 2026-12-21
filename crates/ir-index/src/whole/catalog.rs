//! Discover canonical bodies and admit roots in catalog order.
use super::*;
use ir_analysis::{discover::{Diagnostic, DiagnosticKind, EdgeEvidence, ObservedTargetKind}, project::{TargetKind, TargetOrigin}};
use std::{collections::VecDeque, sync::atomic::AtomicBool};

#[derive(Default, PartialEq, Eq)]
pub(super) struct Footprint {
    pub(super) blocks: u32,
    pub(super) ops: u32,
    pub(super) items: usize,
}

impl Footprint {
    pub(super) fn of(f: &Function) -> Self {
        let blocks = u32::try_from(f.blocks.len()).unwrap_or(u32::MAX);
        let mut ops = 0u32;
        let mut items = f.params.len().saturating_add(f.blocks.len());
        for b in &f.blocks {
            ops = ops.saturating_add(b.insts.len().try_into().unwrap_or(u32::MAX));
            items = items.saturating_add(b.params.len());
            for edge in b.term.edges() {
                items = items.saturating_add(edge.args.len());
            }
            if let Term::Return(values) = &b.term {
                items = items.saturating_add(values.len());
            }
            for i in &b.insts {
                items = items.saturating_add(1 + i.args.len() + i.results.len());
            }
        }
        Self { blocks, ops, items }
    }
}

pub(super) fn direct_calls(f: &Function) -> impl Iterator<Item = (BlockId, Address)> + '_ {
    f.blocks.iter().enumerate().filter_map(|(n, b)| {
        Some((BlockId(n as u32), destination(&b.term)?))
    })
}

pub(super) struct LocatedEdge {
    pub(super) site: Option<BlockId>,
    // Survives even when a block limit prevents code-pointer collection.
    pub(super) folded_call: bool,
    pub(super) wire: CallEdge,
}

/// Facts available before an analysis attempt. Authority is a property of
/// the freshly discovered graph, not a mutable property of an analyzed row.
#[derive(serde::Serialize)]
pub(super) struct Discovered {
    pub(super) identity: summary::FunctionIdentity,
    pub(super) machine: summary::RetainedMachineEvidence,
    pub(super) notes: summary::ComponentNotes,
    pub(super) redirects: Vec<(Pc, Pc, Pc)>,
    pub(super) failure: Option<String>,
    pub(super) authority: ReadAuthority,
    #[serde(skip)]
    pub(super) ready: Option<Arc<ComponentSummary>>,
}

impl Discovered {
    pub(super) fn fail(&mut self, error: String, boundary: bool) -> ComponentSummary {
        summary::fail_component(std::mem::take(&mut self.identity), self.authority.after_failure(boundary),
            std::mem::take(&mut self.machine), std::mem::take(&mut self.notes), error)
    }
}

pub(super) type JoinedEntry = CatalogEntry<PublishedSummary>;

pub(super) struct CatalogEntry<P = Discovered> {
    pub(super) analysis: P,
    pub(super) size: Footprint,
    pub(super) body: Option<BodyStore>,
    pub(super) direct: Vec<(BlockId, Address)>,
    /// Canonical call blocks eligible for computed arguments on SCC replay.
    pub(super) computed: Vec<u32>,
    pub(super) guarded: specialization::Catalog,
    pub(super) edges: Vec<LocatedEdge>,
    pub(super) diagnostics: Vec<Diagnostic>,
    pub(super) times: Times,
    pub(super) scc_members: usize,
    pub(super) materialized_nodes: Option<usize>,
    /// The pure register trampoline this function is, if it is one.
    pub(super) trampoline: Option<ir_analysis::codeptr::Trampoline>,
    /// Code-pointer facts from the function's region analysis.
    pub(super) code: Option<codeptr::Collected>,
    /// Local L1 slices, rebuilt during discovery even when the SCC replays.
    pub(super) flow: Option<ir_analysis::codeptr::flow::Body>,
    pub(super) flow_rejection: FlowRejection,
    /// Normal-return proofs for saved size lanes, not just explicit restorations.
    pub(super) returning_saved: u64,
    pub(super) code_discovery: codeptr::Discovered,
    pub(super) bounded_returns: ir_analysis::frame::LoanReturns,
    /// Residual transfers proved to have no feasible target ([`Discovery::dead_transfers`]).
    pub(super) dead: BTreeSet<BlockId>,
    /// Discovery reported a gap not accounted for by a retained opaque terminator.
    pub(super) missing_register_paths: bool,
    /// Non-control constants collected from fresh discovery even on replay.
    pub(super) data_literals: Vec<u64>,
    /// Canonical discovery read a static-only word, possibly now folded away.
    pub(super) static_only_reads: bool,
    /// Recomputed from the canonical view, never serialized into SCC records.
    pub(super) forwarded_tails: Vec<BlockId>,
}

impl CatalogEntry {
    pub(super) fn new(entry: Address, name: String) -> Self {
        Self {
            analysis: Discovered {
                identity: summary::FunctionIdentity { entry: entry.into(), name, ..Default::default() },
                machine: summary::RetainedMachineEvidence::default(), notes: summary::ComponentNotes::default(),
                redirects: Vec::new(), failure: None, authority: ReadAuthority::Numeric, ready: None,
            },
            size: Footprint::default(),
            body: None,
            direct: Vec::new(),
            computed: Vec::new(),
            guarded: specialization::Catalog::default(),
            edges: Vec::new(),
            diagnostics: Vec::new(),
            times: Times::default(),
            scc_members: 0,
            materialized_nodes: None,
            trampoline: None,
            code: None,
            code_discovery: codeptr::Discovered::default(),
            bounded_returns: BTreeMap::new(),
            flow: None,
            flow_rejection: FlowRejection::NoBody,
            returning_saved: 0,
            dead: BTreeSet::new(),
            missing_register_paths: false,
            data_literals: Vec::new(),
            static_only_reads: false,
            forwarded_tails: Vec::new(),
        }
    }

    pub(super) fn into_join(self) -> JoinedEntry {
        let Self { mut analysis,
            size, body, direct, computed, guarded, edges, diagnostics, times, scc_members, materialized_nodes,
            trampoline, code, flow, flow_rejection, returning_saved, code_discovery, bounded_returns, dead,
            missing_register_paths, data_literals, static_only_reads, forwarded_tails,
        } = self;
        let component = analysis.ready.take().unwrap_or_else(|| {
            let error = analysis.failure.take().expect("discovery failed or component analyzed");
            Arc::new(analysis.fail(error, true))
        });
        CatalogEntry { analysis: PublishedSummary::begin_join(component),
            size, body, direct, computed, guarded, edges, diagnostics, times, scc_members, materialized_nodes,
            trampoline, code, flow, flow_rejection, returning_saved, code_discovery, bounded_returns, dead,
            missing_register_paths, data_literals, static_only_reads, forwarded_tails,
        }
    }

    fn failed(&mut self, why: String) { self.analysis.failure = Some(why); }

    fn catalog(&mut self, entry: Address, found: &Discovery, limit: usize, abi: &Abi<'_>) {
        self.diagnostics.extend(found.graph.diagnostics.iter().filter(|d| d.function == entry).cloned());
        self.dead = found.graph.dead_transfers.range((entry, BlockId(0))..=(entry, BlockId(u32::MAX))).map(|&(_, b)| b).collect();
        let Some(f) = found.function(&entry) else {
            self.failed("no canonical function body".into());
            return;
        };
        self.size = Footprint::of(f);
        self.analysis.identity.blocks = self.size.blocks;
        self.analysis.identity.ops = self.size.ops;
        if f.blocks.len() > limit {
            self.failed("canonical function exceeds block limit".into());
            // Keep the already discovered call witnesses, but never publish liveness or types.
        }
        if self.analysis.failure.is_none() {
            let start = Instant::now();
            self.trampoline = ir_analysis::codeptr::Trampoline::recognize(f, abi);
            self.code_discovery = codeptr::Discovered::new(entry, found, f);
            self.times.abstract_analysis += start.elapsed();
        }
        self.direct.extend(direct_calls(f));
        self.analysis.machine.local_unresolved |= f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }) && destination(&b.term).is_none());
        for edge in found.edges().iter().filter(|e| e.function == entry) {
            let block = edge.analysis_site.and_then(|site| match site {
                Site::Term(block) => Some(block),
                Site::Inst(..) => None,
            });
            let term = block.and_then(|b| f.blocks.get(b.0 as usize)).map(|b| &b.term);
            let kind = match edge.evidence {
                EdgeEvidence::Direct if term.and_then(destination) == Some(edge.target) => EdgeKind::Direct,
                EdgeEvidence::RomStatic { .. } if matches!(term, Some(Term::Call { .. })) => EdgeKind::StaticCall,
                EdgeEvidence::Direct | EdgeEvidence::RomStatic { .. } => EdgeKind::StaticLocal,
                EdgeEvidence::SatExhaustive => EdgeKind::SatLocal,
                EdgeEvidence::ExternallyResolved { .. } => EdgeKind::ResolverLocal,
                EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) => EdgeKind::TraceBranch,
                EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) if matches!(term, Some(Term::Call { .. })) => EdgeKind::TraceCall,
                EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) => EdgeKind::TraceEntry,
                EdgeEvidence::ObservedReturn => EdgeKind::TraceReturn,
                EdgeEvidence::ProjectHint { origin, kind } => match (origin, kind) {
                    (TargetOrigin::Human, TargetKind::Call) => EdgeKind::HumanCall,
                    (TargetOrigin::Human, TargetKind::Branch) => EdgeKind::HumanBranch,
                    (TargetOrigin::Human, TargetKind::Entry) => EdgeKind::HumanEntry,
                    (TargetOrigin::Observed, TargetKind::Call) => EdgeKind::TraceProjectCall,
                    (TargetOrigin::Observed, TargetKind::Branch) => EdgeKind::TraceProjectBranch,
                    (TargetOrigin::Observed, TargetKind::Entry) => EdgeKind::TraceProjectEntry,
                },
            };
            self.edges.push(LocatedEdge {
                site: block,
                folded_call: kind == EdgeKind::Direct && block.is_some_and(|b|
                    found.folded_computed_calls(entry).binary_search_by_key(&b, |c| c.0).is_ok()),
                wire: CallEdge { target: edge.target.into(), source: edge.source.into(), kind, reads: None, location: None, args: Vec::new() },
            });
        }
        // A canonical discovery provides a witnessed source for every direct call.
        let witnessed: BTreeSet<_> = self.edges.iter()
            .filter(|e| e.wire.kind == EdgeKind::Direct).filter_map(|e| e.site).collect();
        for &(block, target) in &self.direct {
            if !witnessed.contains(&block) {
                self.analysis.notes.0.push(format!("direct call to {} lacks source provenance", address(target)));
                self.analysis.machine.local_unresolved = true;
            }
        }
    }
}

impl<P> CatalogEntry<P> {

    pub(super) fn set_flow(&mut self, result: Result<ir_analysis::codeptr::flow::Body, FlowRejection>) {
        self.flow = match result {
            Ok(body) => Some(body),
            Err(reason) => { self.flow_rejection = reason; None }
        };
    }
}
impl JoinedEntry {
    #[cfg(test)]
    pub(super) fn fixture(entry: Address, name: String) -> Self {
        let mut item = CatalogEntry::new(entry, name.clone());
        let analysis = summary::Analysis {
            identity: summary::FunctionIdentity { entry: entry.into(), name, ..Default::default() },
            ..Default::default()
        };
        item.analysis.ready = Some(Arc::new(ComponentSummary::success(analysis, ReadAuthority::Numeric).expect("test row")));
        item.into_join()
    }


    pub(super) fn verify_flow_exits(&mut self) {
        let Some(body) = &mut self.flow else { return };
        let verified = |block: &ir_analysis::codeptr::flow::Block| block.machine_exit
            .is_none_or(|pc| self.analysis.local().machine_return_sites.contains(&pc.into()));
        body.exits.retain(|&id| {
            let block = &mut body.blocks[id.0 as usize];
            if verified(block) { return true; }
            // A sourced jump that is not a return still transfers control.
            block.unresolved_tail = block.callee.is_none();
            false
        });
        body.results.retain(|&(id, ..)| verified(&body.blocks[id.0 as usize]));
    }
}

pub(super) fn diagnostic_message(d: Diagnostic) -> String {
    use ir_analysis::discover::{DiagnosticKind::*, ResolverStop};
    // These labels persist in component notes and therefore in replay evidence.
    let (label, detail) = match d.kind {
        Unavailable => ("Unavailable", None),
        DecodeFailed(s) => ("DecodeFailed", Some(s)),
        InvalidLift(s) => ("InvalidLift", Some(s)),
        UnsupportedInstruction => ("UnsupportedInstruction", None),
        MxcsrControlGuard => ("MxcsrControlGuard", None),
        InvalidTarget => ("InvalidTarget", None),
        FunctionLimit => ("FunctionLimit", None),
        BlockLimit => ("BlockLimit", None),
        IndirectLimit => ("IndirectLimit", None),
        IndirectAnalysisLimit => ("IndirectAnalysisLimit", None),
        ReadOnlyBytesUnavailable => ("ReadOnlyBytesUnavailable", None),
        ValueBudgetExceeded => ("ValueBudgetExceeded", None),
        ValueAnalysisFailed(s) => ("ValueAnalysisFailed", Some(s)),
        ResolverFailed(s) => ("ResolverFailed", Some(s)),
        ResolverStopped(ResolverStop::Unsupported) => ("ResolverStopped(Unsupported)", None),
        ResolverStopped(ResolverStop::BudgetExhausted) => ("ResolverStopped(BudgetExhausted)", None),
        ResolverStopped(ResolverStop::TargetLimit) => ("ResolverStopped(TargetLimit)", None),
        MachineReturn => ("MachineReturn", None),
        ResidualIndirect => ("ResidualIndirect", None),
        ObservedGuard => ("ObservedGuard", None),
        ObservedExternalEntry => ("ObservedExternalEntry", None),
    };
    let mut message = String::from(label);
    if let Some(detail) = detail {
        message.push('(');
        message.push_str(&serde_json::to_string(&detail).expect("diagnostic text serializes"));
        message.push(')');
    }
    message.push_str(" at ");
    message.push_str(&address(d.source));
    if let Some(target) = d.target {
        message.push_str(" -> ");
        message.push_str(&address(target));
    }
    message
}

fn informative(kind: &DiagnosticKind) -> bool {
    matches!(kind, DiagnosticKind::MachineReturn | DiagnosticKind::ObservedGuard | DiagnosticKind::ObservedExternalEntry)
}

/// Results the discovery workers may hold ahead of the in-order catalog loop,
/// and the encoded cache artifacts among them, at most.
const DISCOVERY_AHEAD: usize = 512;
const DISCOVERY_AHEAD_BYTES: usize = 256 << 20;

/// One entry's discovery and the catalog record it gives, before the
/// in-order steps (cache, admission) take it.
struct Prefetched {
    found: Result<Discovery, String>,
    item: Result<CatalogEntry, IntegrityError>,
    /// The body's cache artifact, encoded off the in-order loop.
    encoded: Option<cache::Encoded>,
    elapsed: Duration,
}

#[allow(clippy::too_many_arguments)]
fn catalog_entry(
    entry: Address, name: String, load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    limits: Limits, guarded: specialization::RegisterContext<'_, '_>, contract: FrameContract, guard_dispatch: Option<u64>,
    digests: bool, encode: Option<usize>,
) -> Prefetched {
    let mut item = CatalogEntry::new(entry, name);
    let start = Instant::now();
    let mut found = load(entry);
    let mut encoded = None;
    if let Ok(found) = &mut found {
        item.catalog(entry, found, limits.max_blocks_per_function, guarded.abi);
        item.static_only_reads = found.graph.static_only_reads || found.bodies.values().any(|b| b.static_only_reads());
        if item.analysis.failure.is_none() {
            let redirects = &mut item.analysis.redirects;
            redirects.extend(found.take_redirected_calls(entry).into_iter().map(|call|
                (call.source.into(), call.linked_target.into(), call.original_target.into())));
            redirects.sort_unstable();
            redirects.dedup();
        }
        if item.analysis.failure.is_none() && let Some(body) = found.bodies.get(&entry) {
            let f = body.function();
            if guarded.image.is_some() {
                item.data_literals = crate::numeric::data_literals(f,guarded.abi);
            }
            if guarded.image.is_some() && !found.is_declared(entry) {
                let source = body.provenance();
                let start = Instant::now();
                item.set_flow(ir_analysis::codeptr::flow::collect_with_dispatch(f, guarded.abi, contract, source, &|_, _| None, guard_dispatch));
                if let Some(body) = &mut item.flow && !body.extents.is_empty()
                    && (body.exits.is_empty() || body.blocks[0].machine_exit.is_some_and(|pc|
                        !item.diagnostics.iter().any(|d| d.source == pc && d.kind == DiagnosticKind::MachineReturn))) {
                    body.extents.clear();
                }
                item.times.abstract_analysis += start.elapsed();
            }
            if digests {
                if let Some(slot) = guard_dispatch {
                    item.forwarded_tails = ir_analysis::codeptr::forwarded_tails(f, guarded.abi, slot);
                }
                item.computed = f.blocks.iter().enumerate().filter_map(|(i,b)| {
                    let block = BlockId(i as u32);
                    (matches!(b.term,Term::Call { .. }) &&
                        (destination(&b.term).is_none() || item.code_discovery.folded_call(block))).then_some(block.0)
                }).collect();
            }
            let start = Instant::now();
            item.guarded = specialization::Catalog::inspect(f, guarded.abi);
            item.times.abstract_analysis += start.elapsed();
        }
    }
    let item = if let Ok(found) = &found && item.analysis.failure.is_none() {
        BodyStore::admit(entry, found).and_then(|store| {
            encoded = encode.map(|limit| store.encode(&found.bodies[&entry], limit)).transpose()?;
            item.body = Some(store);
            Ok(item)
        })
    } else { Ok(item) };
    Prefetched { found, item, encoded, elapsed: start.elapsed() }
}

/// Discovery on worker threads ahead of the in-order catalog loop: the loop
/// hands over each entry it queues, in its order, and takes each result in
/// its own order. Workers run at most [`DISCOVERY_AHEAD`] results (and
/// [`DISCOVERY_AHEAD_BYTES`] of artifacts, a running discovery counted at the
/// largest artifact it may encode) ahead, except for the entry the loop
/// waits on.
struct Prefetcher<'a> {
    state: Mutex<Ahead>,
    work: std::sync::Condvar,
    ready: std::sync::Condvar,
    run: &'a (dyn Fn(Address) -> Prefetched + Sync),
    /// The largest artifact one discovery may encode.
    reserve: usize,
}

#[derive(Default)]
struct Ahead {
    queue: VecDeque<Address>,
    /// Queued, running or done, and not yet taken.
    submitted: std::collections::HashSet<Address>,
    running: std::collections::HashSet<Address>,
    done: std::collections::HashMap<Address, Prefetched>,
    /// Encoded artifact bytes in `done`.
    bytes: usize,
    wanted: Option<Address>,
    closed: bool,
    panicked: bool,
}

impl<'a> Prefetcher<'a> {
    fn new(run: &'a (dyn Fn(Address) -> Prefetched + Sync), reserve: usize) -> Self {
        Self { state: Mutex::new(Ahead::default()), work: std::sync::Condvar::new(), ready: std::sync::Condvar::new(), run, reserve }
    }

    fn submit(&self, entries: impl IntoIterator<Item = Address>) {
        let mut state = schedule::lock(&self.state);
        for entry in entries {
            if state.submitted.insert(entry) {
                state.queue.push_back(entry);
            }
        }
        self.work.notify_all();
    }

    fn take(&self, entry: Address) -> Option<Prefetched> {
        let mut state = schedule::lock(&self.state);
        if !state.done.contains_key(&entry) && !state.running.contains(&entry) {
            if state.submitted.insert(entry) {
                state.queue.push_front(entry);
            } else if state.queue.front() != Some(&entry) && let Some(at) = state.queue.iter().position(|&a| a == entry) {
                state.queue.remove(at);
                state.queue.push_front(entry);
            }
        }
        state.wanted = Some(entry);
        self.work.notify_all();
        loop {
            if state.closed { return None; }
            if let Some(found) = state.done.remove(&entry) {
                state.bytes -= found.encoded.as_ref().map_or(0, cache::Encoded::bytes);
                state.submitted.remove(&entry);
                state.wanted = None;
                self.work.notify_all();
                return Some(found);
            }
            if state.panicked {
                drop(state);
                self.close();
                panic!("a discovery worker panicked");
            }
            state = self.ready.wait(state).unwrap_or_else(PoisonError::into_inner);
        }
    }

    fn worker(&self) {
        // A panicking worker wakes the loop and the other workers.
        struct Signal<'s, 'a>(&'s Prefetcher<'a>);
        impl Drop for Signal<'_, '_> {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    schedule::lock(&self.0.state).panicked = true;
                    self.0.ready.notify_all();
                    self.0.work.notify_all();
                }
            }
        }
        let _signal = Signal(self);
        let mut state = schedule::lock(&self.state);
        loop {
            if state.closed || state.panicked {
                return;
            }
            let room = state.running.len() + state.done.len() < DISCOVERY_AHEAD
                && state.bytes + (state.running.len() + 1) * self.reserve < DISCOVERY_AHEAD_BYTES;
            if let Some(&entry) = state.queue.front() && (room || state.wanted == Some(entry)) {
                state.queue.pop_front();
                state.running.insert(entry);
                drop(state);
                let found = (self.run)(entry);
                state = schedule::lock(&self.state);
                state.running.remove(&entry);
                state.bytes += found.encoded.as_ref().map_or(0, cache::Encoded::bytes);
                state.done.insert(entry, found);
                self.ready.notify_all();
            } else {
                state = self.work.wait(state).unwrap_or_else(PoisonError::into_inner);
            }
        }
    }

    fn close(&self) {
        schedule::lock(&self.state).closed = true;
        self.work.notify_all();
        self.ready.notify_all();
    }
}

type Catalog = (BTreeMap<Address, CatalogEntry>, BTreeSet<Address>, usize);

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_catalog(
    entries: &BTreeMap<Address, String>,
    limits: Limits,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    parallel: Option<(&Discover<'_>, usize)>,
    replacement: &dyn Fn(&Address) -> bool,
    replay: Option<&crate::driver::ReplayInput>,
    peaks: &mut memory::Tracker,
    cache: &mut cache::Cache,
    guarded: ir_analysis::specialization::RegisterContext<'_, '_>,
    contract: FrameContract,
    guard_dispatch: Option<u64>,
    planning: &mut Planning,
    seed_code: Option<(FrameContract, &dyn Fn(Address) -> bool)>,
    digests: bool,
) -> Result<Catalog, IntegrityError> {
    let cancelled = AtomicBool::new(false);
    let Some((discover, jobs)) = parallel.filter(|_| !entries.is_empty()) else {
        return catalog_loop(entries, limits, load, None, replacement, &cancelled, peaks, cache, guarded, contract, guard_dispatch, planning, seed_code, digests);
    };
    let encode = cache.enabled().then(|| cache.ahead_limit());
    let run = |a: Address| catalog_entry(a, entry_name(entries, a), &mut |a| discover(a), limits, guarded, contract, guard_dispatch, digests, encode);
    let pool = Prefetcher::new(&run, encode.unwrap_or(0));
    std::thread::scope(|scope| {
        struct Closing<'p, 'a>(&'p Prefetcher<'a>);
        impl Drop for Closing<'_, '_> {
            fn drop(&mut self) {
                self.0.close();
            }
        }
        let closing = Closing(&pool);
        let spawn = |n: usize| (0..n)
            .take_while(|_| std::thread::Builder::new().spawn_scoped(scope, || pool.worker()).is_ok()).count();
        // Lend a share of the discovery workers to the reader. Its calling
        // thread counts as one job, and joins discovery after validation.
        let mut available = jobs.min(DISCOVERY_AHEAD);
        if let Some(input) = replay {
            let readers = available.div_ceil(3).min(12);
            let (pool, cancelled) = (&pool, &cancelled);
            let read = move || {
                if input.load(readers).is_ok() {
                    spawn(readers - 1);
                    pool.worker();
                } else {
                    cancelled.store(true, Ordering::Relaxed);
                    pool.close();
                }
            };
            if std::thread::Builder::new().spawn_scoped(scope, read).is_ok() {
                available -= readers;
            } else if input.load(available).is_err() {
                return Ok(Default::default());
            }
        }
        let pool = (spawn(available) != 0).then_some(closing.0);
        catalog_loop(entries, limits, load, pool, replacement, &cancelled, peaks, cache, guarded, contract, guard_dispatch, planning, seed_code, digests)
    })
}

fn entry_name(entries: &BTreeMap<Address, String>, a: Address) -> String {
    entries.get(&a).cloned().unwrap_or_else(|| format!("sub_{}_{:x}", a.context.0, a.pc))
}

/// The catalog in admission order; `pool` discovers queued entries ahead.
#[allow(clippy::too_many_arguments)]
fn catalog_loop(
    entries: &BTreeMap<Address, String>,
    limits: Limits,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    pool: Option<&Prefetcher<'_>>,
    replacement: &dyn Fn(&Address) -> bool,
    cancelled: &AtomicBool,
    peaks: &mut memory::Tracker,
    cache: &mut cache::Cache,
    guarded: ir_analysis::specialization::RegisterContext<'_, '_>,
    contract: FrameContract,
    guard_dispatch: Option<u64>,
    planning: &mut Planning,
    seed_code: Option<(FrameContract, &dyn Fn(Address) -> bool)>,
    digests: bool,
) -> Result<Catalog, IntegrityError> {
    let submit = |queued: &mut dyn Iterator<Item = Address>| {
        if let Some(pool) = pool {
            pool.submit(queued);
        }
    };
    let mut loans = (contract == FrameContract::AbiPrivateLocals
        && guarded.abi.return_address != arch_common::ReturnAddress::None)
        .then(ir_analysis::frame::LinkLoans::default);
    let mut admitted: BTreeSet<_> = entries.keys().take(limits.max_functions).copied().collect();
    let mut pending: VecDeque<_> = admitted.iter().copied().collect();
    submit(&mut pending.iter().copied());
    let mut catalog = BTreeMap::new();
    let mut seed_code = seed_code;
    let mut seeds = BTreeMap::new();
    let mut rejected_seeds = BTreeSet::new();
    let mut seeded = 0;
    // Admitted targets the image holds no bytes for: they take no slot of the function cap,
    // and a callee the cap turned away meanwhile gets the slot back, in the order refused.
    let mut external = 0;
    let mut refused = VecDeque::new();
    loop {
        // Even when spawning a discovery worker failed, stop promptly and
        // let the caller propagate the reader's original archive error.
        if cancelled.load(Ordering::Relaxed) { return Ok(Default::default()); }
        let Some(entry) = pending.pop_front() else {
            let Some((frame, in_code)) = seed_code.take() else { break };
            let free = limits.max_functions.saturating_sub(admitted.len() - external);
            if free == 0 { break; }
            if let Some(image) = guarded.image {
                let trampolines = catalog.iter().filter_map(|(&a, row): (&Address, &CatalogEntry)| {
                    Some((a, row.trampoline.clone()?))
                }).collect();
                let evaluations = ir_analysis::codeptr::Evaluations::new(&trampolines, codeptr::MAX_TRAMPOLINE_EVALUATIONS);
                let mut facts = codeptr::ParameterSeeds::default();
                for (&a, item) in &mut catalog {
                    if cancelled.load(Ordering::Relaxed) { return Ok(Default::default()); }
                    if item.analysis.failure.is_some() || (item.direct.is_empty() && !item.analysis.machine.local_unresolved) { continue; }
                    let start = Instant::now();
                    let body = item.store().plan(a, cache, load).optional()?;
                    item.times.lift += start.elapsed();
                    let Some(body) = body else { continue };
                    let start = Instant::now();
                    if let Ok(local) = ir_analysis::codeptr::catalog_parameter_facts(body.function(), a, guarded.abi, image, frame, &evaluations) {
                        facts.record(a, local);
                    }
                    item.times.abstract_analysis += start.elapsed();
                }
                seeds = facts.targets(image, &evaluations, in_code, &admitted, free);
                admitted.extend(seeds.keys().copied());
                pending.extend(seeds.keys().copied());
                submit(&mut seeds.keys().copied());
            }
            continue;
        };
        let prefetched = match pool {
            Some(pool) => match pool.take(entry) {
                Some(found) => found,
                None => return Ok(Default::default()),
            },
            None => catalog_entry(entry, entry_name(entries, entry), load, limits, guarded, contract, guard_dispatch, digests, None),
        };
        let Prefetched { found, item, encoded, elapsed } = prefetched;
        let mut item = item?;
        let start = Instant::now();
        match found {
            // A callee the image holds no bytes for (an import bound outside it, a
            // constant that is no code address) is an external target of its
            // callers' edges, not a function whose analysis failed.
            Ok(found) if !entries.contains_key(&entry) && !seeds.contains_key(&entry) && !found.bodies.contains_key(&entry)
                && found.graph.diagnostics.iter().any(|d| d.function == entry && d.source == entry && d.kind == DiagnosticKind::Unavailable) =>
            {
                external += 1;
                while admitted.len() - external < limits.max_functions && let Some(callee) = refused.pop_front() {
                    if admitted.insert(callee) {
                        pending.push_back(callee);
                        submit(&mut std::iter::once(callee));
                    }
                }
                continue;
            }
            Ok(found) => {
                if found.is_declared(entry) && !replacement(&entry) {
                    item = CatalogEntry::new(entry, entry_name(entries, entry));
                    item.failed(format!("discovery: unregistered declaration at {}", address(entry)));
                }
                if let Some(store) = &mut item.body {
                    let body = &found.bodies[&entry];
                    let f = body.function();
                    if let Some(loans) = &mut loans && item.direct.len() <= 1 && !replacement(&entry) && !found.is_declared(entry)
                        && !item.static_only_reads
                        && item.diagnostics.iter().all(|d| d.kind == DiagnosticKind::MachineReturn
                            || d.kind == DiagnosticKind::FunctionLimit && d.target.is_some_and(|a| item.direct.iter().any(|&(_, t)| t == a))) {
                        loans.record(entry,f,guarded.abi);
                    }
                    store.keep(cache, body, encoded)?;
                    if !store.cached() {
                        let start = Instant::now();
                        let lanes = item.guarded.capture_uncached(f, guarded);
                        let elapsed = start.elapsed();
                        item.times.abstract_analysis += elapsed;
                        if lanes != 0 {
                            planning.uncached += 1;
                            planning.scan(lanes, elapsed);
                        }
                    }
                }
            }
            Err(err) => item.failed(format!("discovery: {err}")),
        }
        item.times.lift += (elapsed + start.elapsed()).saturating_sub(item.times.abstract_analysis);
        if let Some(witness) = seeds.remove(&entry) {
            if item.analysis.failure.is_some() {
                rejected_seeds.insert(entry);
            } else {
                seeded += 1;
            }
            item.analysis.notes.0.push(format!(
                "parameter-table candidate: caller {}, consumer {}, base {:#x}, immutable word {:#x}",
                address(witness.caller), address(witness.consumer), witness.base, witness.word,
            ));
        }
        peaks.sample("catalog",Some(entry),1);
        // Hints and witnessed external entries can add independent roots. They
        // never contribute a call graph edge or strengthen a caller's semantics.
        let additional = item.edges.iter().filter(|e| e.wire.kind.independent_target())
            .map(|e| Address::from(e.wire.target));
        for callee in item.direct.iter().map(|&(_, target)| target).chain(additional) {
            if admitted.len() - external >= limits.max_functions {
                if !admitted.contains(&callee) { refused.push_back(callee); }
            } else if admitted.insert(callee) {
                pending.push_back(callee);
                submit(&mut std::iter::once(callee));
            }
        }
        catalog.insert(entry, item);
    }
    for (&entry, name) in entries.iter().skip(limits.max_functions) {
        let mut item = CatalogEntry::new(entry, name.clone());
        item.failed("whole-image function limit".into());
        catalog.insert(entry, item);
    }
    if let Some(loans) = loans {
        // This depends on the admitted callees, so do it after discovery
        // and before both the diagnostic inventory and SCC replay checks.
        for (&entry,item) in &mut catalog {
            if item.analysis.failure.is_some() || item.direct.is_empty() || item.static_only_reads
                || !item.diagnostics.iter().any(|d| d.kind == DiagnosticKind::ResidualIndirect) { continue; }
            let start = Instant::now();
            let body = item.store().plan(entry, cache, load).optional()?;
            item.times.lift += start.elapsed();
            let Some(body) = body else { continue };
            let start = Instant::now();
            if let Ok(returns) = loans.classify(body.function(),guarded.abi,entry.context) {
                item.bounded_returns = returns.into_iter().filter(|&(block, verdict)| {
                    if verdict.is_err() { return true; }
                    item.code_discovery.take_return(block, |pc| {
                        if item.edges.iter().any(|e| e.wire.source == pc) { return false; }
                        let Some(d) = item.diagnostics.iter_mut().find(|d|
                            d.kind == DiagnosticKind::ResidualIndirect && d.source == pc.into()) else { return false };
                        d.kind = DiagnosticKind::MachineReturn;
                        true
                    }).is_some()
                }).collect();
            }
            item.times.abstract_analysis += start.elapsed();
        }
    }
    for item in catalog.values_mut() {
        for d in std::mem::take(&mut item.diagnostics) {
            // Counted in the body row; don't serialize a diagnostic string per SSE instruction.
            if d.kind == DiagnosticKind::MxcsrControlGuard { continue; }
            if d.kind == DiagnosticKind::FunctionLimit && d.target.is_some_and(|a| admitted.contains(&a)) {
                // The single-root discovery could not admit it; the outer catalog did.
                continue;
            }
            // A cap on admitting a named callee does not hide the local outgoing edge.
            let known_external = d.kind == DiagnosticKind::FunctionLimit
                && d.target.is_some_and(|target| item.direct.iter().any(|&(_, a)| a == target));
            item.analysis.machine.local_unresolved |= !known_external && !informative(&d.kind);
            item.missing_register_paths |= !known_external && matches!(d.kind,
                DiagnosticKind::Unavailable | DiagnosticKind::DecodeFailed(_) | DiagnosticKind::InvalidLift(_)
                | DiagnosticKind::UnsupportedInstruction | DiagnosticKind::InvalidTarget
                | DiagnosticKind::FunctionLimit | DiagnosticKind::BlockLimit);
            if d.kind == DiagnosticKind::UnsupportedInstruction {
                item.analysis.machine.discovery_unsupported = true;
            }
            if d.kind == DiagnosticKind::IndirectAnalysisLimit {
                item.analysis.machine.indirect_analysis_limits.push(d.source.into());
            }
            let is_local_blocker = matches!(
                d.kind,
                DiagnosticKind::BlockLimit
                    | DiagnosticKind::IndirectLimit
                    | DiagnosticKind::IndirectAnalysisLimit
                    | DiagnosticKind::ValueBudgetExceeded
                    | DiagnosticKind::ResolverStopped(
                        ir_analysis::discover::ResolverStop::BudgetExhausted
                            | ir_analysis::discover::ResolverStop::TargetLimit
                    )
            );
            let message = diagnostic_message(d);
            if is_local_blocker {
                item.analysis.machine.local_blockers.push(message.clone());
            }
            item.analysis.notes.0.push(message);
        }
        item.analysis.machine.indirect_analysis_limits.sort_unstable();
        item.analysis.machine.indirect_analysis_limits.dedup();
        item.analysis.machine.local_blockers.sort_unstable();
        item.analysis.machine.local_blockers.dedup();
    }
    Ok((catalog, rejected_seeds, seeded))
}
