//! Callee demands determined before resident type and effect analysis.
use super::{authority::ComponentDirectory, *};

pub(super) struct Inputs<'a, 'image> {
    pub(super) addresses: &'a [Address],
    pub(super) directory: &'a ComponentDirectory,
    pub(super) guarded: specialization::RegisterContext<'a, 'image>,
    pub(super) jobs: usize,
}

pub(super) fn specialize(input: Inputs<'_, '_>, catalog: &mut [CatalogEntry], mut cache: cache::Cache,
    planning: &mut Planning, load: &mut impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<specialization::Demand>, cache::Cache, Duration), String> {
    let Inputs { addresses, directory, guarded, jobs } = input;
    let abi = guarded.abi;
    let mut hints: Vec<_> = catalog.iter_mut().map(|item| std::mem::take(&mut item.guarded)).collect();
    let mut plan_reads = Duration::ZERO;
    // With workers to spare, every body planning may scan is scanned at once,
    // beforehand: the keys a call passes do not depend on the lanes its callees
    // will ask for. A body the prescan could not read is read (and any failure
    // reported) by planning itself, only if planning asks for it.
    let mut prescans: Vec<Option<(specialization::Prescan, Duration)>> = (0..catalog.len()).map(|_| None).collect();
    if jobs > 1 {
        let wanted: Vec<usize> = (0..catalog.len()).filter(|&i| catalog[i].body.as_ref().is_some_and(BodyStore::cached)
            && hints[i].may_resolve()).collect();
        let shared = Mutex::new(cache);
        let next = AtomicUsize::new(0);
        type Scanned = (Result<Option<(specialization::Prescan, Duration)>, IntegrityError>, Duration);
        let done: Vec<Mutex<Option<Scanned>>> = wanted.iter().map(|_| Mutex::new(None)).collect();
        let work = || {
            let mut scratch = Vec::new();
            loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                let Some(&i) = wanted.get(k) else { break };
                let start = Instant::now();
                let body = catalog[i].store().ahead(addresses[i], &shared, &mut scratch);
                let read = start.elapsed();
                let scanned = body.map(|hit| hit.and_then(|body| {
                    let start = Instant::now();
                    let prescan = hints[i].prescan(body.function(), guarded).ok()?;
                    Some((prescan, start.elapsed()))
                }));
                *schedule::lock(&done[k]) = Some((scanned, read));
            }
        };
        // Bodies no worker took stay unscanned: planning reads them itself.
        std::thread::scope(|scope| {
            for _ in 0..jobs.min(wanted.len()) {
                if std::thread::Builder::new().spawn_scoped(scope, work).is_err() {
                    break;
                }
            }
        });
        cache = shared.into_inner().unwrap_or_else(PoisonError::into_inner);
        for (&i, slot) in wanted.iter().zip(done) {
            let Some((scanned, read)) = slot.into_inner().unwrap_or_else(PoisonError::into_inner) else { continue };
            let scanned = scanned?;
            plan_reads += read;
            catalog[i].times.lift += read;
            if let Some((_, elapsed)) = &scanned {
                catalog[i].times.abstract_analysis += *elapsed;
            }
            prescans[i] = scanned;
        }
    }
    // The plan callback has no error channel. Latch mismatches and reject
    // the entire plan before it can feed a single analysis or replay decision.
    let mut integrity = None;
    let demands = specialization::plan(&mut hints, directory.indices(), directory.components(), &directory.component_indices(), abi,
        |i, hints, masks, lanes| {
            let item = &mut catalog[i];
            if integrity.is_some() || !item.body.as_ref().is_some_and(BodyStore::cached) { return; }
            if let Some((prescan, elapsed)) = prescans[i].take() && hints.resolve_prescanned(&prescan, masks).is_ok() {
                planning.scan(lanes, elapsed);
                return;
            }
            let start = Instant::now();
            let before = cache.profile.reloads;
            let body = match item.store().plan(addresses[i], &mut cache, load) {
                Ok(body) => Some(body),
                Err(ReloadError::Integrity(error)) => { integrity = Some(error); return; }
                Err(ReloadError::Unavailable(err)) => {
                    item.analysis.notes.0.push(format!("specialization planning: canonical cache read failed and rediscovery failed ({err}); \
                        call sites keep generic callee summaries"));
                    None
                }
            };
            let reloaded = cache.profile.reloads != before;
            let elapsed = start.elapsed();
            plan_reads += elapsed;
            item.times.lift += elapsed;
            let Some(f) = body else { return; };
            let start = Instant::now();
            let resolved = hints.resolve(f.function(), guarded, masks);
            drop(f);
            let elapsed = start.elapsed();
            item.times.abstract_analysis += elapsed;
            match resolved {
                Ok(()) => {
                    if reloaded {
                        item.analysis.notes.0.push("specialization planning: canonical cache read failed; planned from a rediscovered body".into());
                    }
                    planning.scan(lanes, elapsed);
                }
                Err(error) => {
                    let reason = match error {
                        specialization::PrescanError::CatalogMismatch => "CatalogMismatch",
                        specialization::PrescanError::UncoveredLane => "UncoveredLane",
                    };
                    item.analysis.notes.0.push(format!(
                        "specialization planning: body or ABI no longer matches the call catalog ({reason}); call sites keep generic callee summaries"));
                }
            }
        });
    if let Some(error) = integrity { return Err(error.into()); }
    let demands = demands.map_err(|error| format!("specialization planning: ABI mismatch at {}", address(addresses[error.catalog])))?;
    drop(hints);

    Ok((demands, cache, plan_reads))
}
