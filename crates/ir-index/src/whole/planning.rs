//! Callee demands determined before resident type and effect analysis.
use super::*;

pub(super) struct Inputs<'a, 'image> {
    pub(super) addresses: &'a [Address],
    pub(super) indices: &'a BTreeMap<Address, usize>,
    pub(super) components: &'a [Vec<usize>],
    pub(super) component: &'a [usize],
    pub(super) guarded: specialization::RegisterContext<'a, 'image>,
    pub(super) jobs: usize,
}

pub(super) fn specialize(input: Inputs<'_, '_>, catalog: &mut [CatalogEntry], mut cache: cache::Cache,
    planning: &mut Planning, load: &mut impl FnMut(Address) -> Result<Discovery, String>,
) -> (Vec<specialization::Demand>, cache::Cache, Duration) {
    let Inputs { addresses, indices, components, component, guarded, jobs } = input;
    let abi = guarded.abi;
    let mut hints: Vec<_> = catalog.iter_mut().map(|item| std::mem::take(&mut item.guarded)).collect();
    let mut plan_reads = Duration::ZERO;
    // With workers to spare, every body planning may scan is scanned at once,
    // beforehand: the keys a call passes do not depend on the lanes its callees
    // will ask for. A body the prescan could not read is read (and any failure
    // reported) by planning itself, only if planning asks for it.
    let mut prescans: Vec<Option<(specialization::Prescan, Duration)>> = (0..catalog.len()).map(|_| None).collect();
    if jobs > 1 {
        let wanted: Vec<usize> = (0..catalog.len()).filter(|&i| catalog[i].canonical.is_some() && hints[i].may_resolve()).collect();
        let shared = Mutex::new(cache);
        let next = AtomicUsize::new(0);
        type Scanned = (Option<(specialization::Prescan, Duration)>, Duration);
        let done: Vec<Mutex<Option<Scanned>>> = wanted.iter().map(|_| Mutex::new(None)).collect();
        let work = || {
            let mut scratch = Vec::new();
            loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                let Some(&i) = wanted.get(k) else { break };
                let start = Instant::now();
                let body = catalog[i].canonical.as_ref().and_then(|stored| cache::Cache::body_ahead(&shared, stored, &mut scratch));
                let read = start.elapsed();
                let scanned = body.map(|f| {
                    let start = Instant::now();
                    let prescan = hints[i].prescan(&f, guarded);
                    (prescan, start.elapsed())
                });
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
            plan_reads += read;
            catalog[i].times.lift += read;
            if let Some((_, elapsed)) = &scanned {
                catalog[i].times.abstract_analysis += *elapsed;
            }
            prescans[i] = scanned;
        }
    }
    let demands = specialization::plan(&mut hints, indices, components, component, abi,
        |i, hints, masks, lanes| {
            let item = &mut catalog[i];
            let Some(stored) = item.canonical.as_ref() else { return; };
            if let Some((prescan, elapsed)) = prescans[i].take() && hints.resolve_prescanned(&prescan, masks).is_ok() {
                planning.scan(lanes, elapsed);
                return;
            }
            let start = Instant::now();
            let read = cache.body(stored);
            let body = match read {
                Some(f) => Some(f),
                None => {
                    // Rediscover instead of planning without the body, so call-site demand
                    // does not depend on a transient cache failure. The cached record stays:
                    // the region pass retries it and rediscovers only if that read fails too.
                    cache.profile.reloads += 1;
                    let reloaded = reload_uncached(addresses[i], item, load);
                    item.wire.diagnostics.push(match &reloaded {
                        Ok(_) => "specialization planning: canonical cache read failed; planned from a rediscovered body".into(),
                        Err(err) => format!("specialization planning: canonical cache read failed and rediscovery failed ({err}); \
                            call sites keep generic callee summaries"),
                    });
                    reloaded.ok().map(|(f, _)| f)
                }
            };
            let elapsed = start.elapsed();
            plan_reads += elapsed;
            item.times.lift += elapsed;
            let Some(f) = body else { return; };
            let start = Instant::now();
            hints.resolve(&f, guarded, masks).expect("planner supplies masks for this catalog");
            drop(f);
            let elapsed = start.elapsed();
            item.times.abstract_analysis += elapsed;
            planning.scan(lanes, elapsed);
        });
    drop(hints);

    (demands, cache, plan_reads)
}
