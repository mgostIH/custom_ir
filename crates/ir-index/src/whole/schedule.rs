//! Callee-first scheduling of components on worker threads. A component starts
//! once every component it calls has finished, so it reads only what its
//! callees published; the order in which independent components run cannot
//! change what any of them computes. One worker visits components in exactly
//! the serial callee-first order.

use ir_analysis::discover::Discovery;
use ir_core::provenance::Address;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet, BinaryHeap},
    sync::{Condvar, Mutex, MutexGuard, PoisonError, mpsc},
};

pub(super) fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

type Request = (Address, mpsc::Sender<Result<Discovery, String>>);

/// Rediscovers a body for a worker on the scheduling thread, which owns the
/// discovery callback.
pub(super) struct Reloader(mpsc::Sender<Request>);

impl Reloader {
    pub(super) fn load(&self, entry: Address) -> Result<Discovery, String> {
        let (reply, answer) = mpsc::channel();
        self.0.send((entry, reply)).map_err(|_| "the scheduling thread stopped serving rediscovery")?;
        answer.recv().map_err(|_| "the scheduling thread dropped a rediscovery request")?
    }
}

struct State {
    ready: ReadyQueue,
    remaining: Vec<usize>,
    finished: usize,
    next_merge: usize,
    active: usize,
    limit: usize,
    error: Option<String>,
}

#[derive(Clone, Copy)]
enum QueueOrder {
    Ascending,
    #[cfg(test)]
    Descending,
    #[cfg(test)]
    Seeded(u64),
}

enum ReadyQueue {
    /// Logarithmic min-heap for deterministic production dispatch.
    Asc(BinaryHeap<Reverse<usize>>),
    #[cfg(test)]
    Desc(BinaryHeap<usize>),
    #[cfg(test)]
    Seeded { items: Vec<usize>, seed: u64 },
}

impl ReadyQueue {
    fn new(order: QueueOrder, initial: impl Iterator<Item = usize>) -> Self {
        match order {
            QueueOrder::Ascending => Self::Asc(initial.map(Reverse).collect()),
            #[cfg(test)]
            QueueOrder::Descending => Self::Desc(initial.collect()),
            #[cfg(test)]
            QueueOrder::Seeded(seed) => Self::Seeded { items: initial.collect(), seed },
        }
    }

    fn push(&mut self, id: usize) {
        match self {
            Self::Asc(heap) => heap.push(Reverse(id)),
            #[cfg(test)]
            Self::Desc(heap) => heap.push(id),
            #[cfg(test)]
            Self::Seeded { items, .. } => items.push(id),
        }
    }

    fn peek(&self) -> Option<usize> {
        match self {
            Self::Asc(heap) => heap.peek().map(|&Reverse(id)| id),
            #[cfg(test)]
            Self::Desc(heap) => heap.peek().copied(),
            #[cfg(test)]
            Self::Seeded { items, seed } => {
                if items.is_empty() {
                    return None;
                }
                let mut x = seed.wrapping_add(items.len() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                x ^= x >> 30;
                x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
                x ^= x >> 27;
                Some(items[(x as usize) % items.len()])
            }
        }
    }

    fn pop(&mut self) -> Option<usize> {
        match self {
            Self::Asc(heap) => heap.pop().map(|Reverse(id)| id),
            #[cfg(test)]
            Self::Desc(heap) => heap.pop(),
            #[cfg(test)]
            Self::Seeded { items, seed } => {
                if items.is_empty() {
                    return None;
                }
                let mut x = seed.wrapping_add(items.len() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                x ^= x >> 30;
                x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
                x ^= x >> 27;
                let idx = (x as usize) % items.len();
                *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                Some(items.swap_remove(idx))
            }
        }
    }
}

/// Shared worker-capacity pool for sub-tasks (such as side-by-side SCC-fallback
/// singleton retries) so active analysis threads never exceed `jobs`.
pub(super) struct Permits<'a> {
    state: &'a Mutex<State>,
    wake: &'a Condvar,
}

pub(super) struct Permit<'a> {
    state: &'a Mutex<State>,
    wake: &'a Condvar,
}

impl<'a> Permits<'a> {
    pub(super) fn enlist(&self, want: usize) -> Vec<Permit<'a>> {
        let mut s = lock(self.state);
        let count = if s.error.is_some() { 0 } else { want.min(s.limit.saturating_sub(s.active)) };
        s.active += count;
        (0..count).map(|_| Permit { state: self.state, wake: self.wake }).collect()
    }
}

impl Drop for Permit<'_> {
    fn drop(&mut self) {
        let mut s = lock(self.state);
        s.active = s.active.saturating_sub(1);
        drop(s);
        self.wake.notify_all();
    }
}

/// Marks the run failed if a worker unwinds, so that the others stop waiting.
struct Unwinding<'a>(&'a Mutex<State>, &'a Condvar);

impl Drop for Unwinding<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let mut s = lock(self.0);
            s.error.get_or_insert_with(|| "a component worker panicked".into());
            drop(s);
            self.1.notify_all();
        }
    }
}

/// Releases one active component slot even if `task` unwinds.
struct ActiveSlot<'a>(&'a Mutex<State>, &'a Condvar, bool);

impl<'a> ActiveSlot<'a> {
    fn finish(mut self) {
        self.2 = false;
    }
}

impl Drop for ActiveSlot<'_> {
    fn drop(&mut self) {
        if self.2 {
            let mut s = lock(self.0);
            s.active = s.active.saturating_sub(1);
            drop(s);
            self.1.notify_all();
        }
    }
}

const MIN_DISPATCH_WINDOW: usize = 1024;
// The ordinary merge buffer is separate from discovery's artifact budget.
// Give light components room to finish behind an early expensive component.
const PENDING_BYTE_BUDGET: usize = 64 * 1024 * 1024;

/// Run `task` once per component on up to `jobs` threads (at least one), each
/// after every component of `callees[id]`, while this thread answers the
/// workers' rediscovery requests with `load`. `merge` takes the results in
/// component order as soon as each earlier one has merged. For topological
/// IDs (`callee < id`), dispatch is bounded by component count or, when
/// `byte_offsets` is supplied, by estimated bytes (a prefix sum by ID).
/// The first error stops the run.
pub(super) fn run<T: Send>(
    jobs: usize,
    callees: &[BTreeSet<usize>],
    byte_offsets: Option<&[usize]>,
    task: &(dyn Fn(usize, &Reloader, &Permits<'_>) -> Result<T, String> + Sync),
    merge: &mut (dyn FnMut(T) + Send),
    load: &mut dyn FnMut(Address) -> Result<Discovery, String>,
) -> Result<(), String> {
    let limit = jobs.clamp(1, callees.len().max(1));
    let window = limit.saturating_mul(128).max(MIN_DISPATCH_WINDOW);
    run_with_window(jobs, window, callees, byte_offsets, QueueOrder::Ascending, task, merge, load)
}

#[allow(clippy::too_many_arguments, reason = "internal scheduler entry parameterized by test queue order")]
fn run_with_window<T: Send>(
    jobs: usize,
    window: usize,
    callees: &[BTreeSet<usize>],
    byte_offsets: Option<&[usize]>,
    order: QueueOrder,
    task: &(dyn Fn(usize, &Reloader, &Permits<'_>) -> Result<T, String> + Sync),
    merge: &mut (dyn FnMut(T) + Send),
    load: &mut dyn FnMut(Address) -> Result<Discovery, String>,
) -> Result<(), String> {
    let n = callees.len();
    if n == 0 {
        return Ok(());
    }
    let limit = jobs.clamp(1, n);
    let window = window.max(limit);
    let topological = callees.iter().enumerate().all(|(id, set)| set.iter().all(|&c| c < id));
    let mut users = vec![Vec::new(); n];
    for (id, set) in callees.iter().enumerate() {
        for &callee in set {
            users[callee].push(id);
        }
    }
    let state = Mutex::new(State {
        ready: ReadyQueue::new(order, (0..n).filter(|&id| callees[id].is_empty())),
        remaining: callees.iter().map(BTreeSet::len).collect(),
        finished: 0,
        next_merge: 0,
        active: 0,
        limit,
        error: None,
    });
    let wake = Condvar::new();
    // The next component to merge, and finished results waiting for it.
    let merged = Mutex::new((0usize, BTreeMap::<usize, T>::new(), merge));
    let (requests, served) = mpsc::channel::<Request>();
    std::thread::scope(|scope| {
        for _ in 0..limit {
            let reloader = Reloader(requests.clone());
            let (state, wake, merged, users) = (&state, &wake, &merged, &users);
            let spawned = std::thread::Builder::new().spawn_scoped(scope, move || {
                let _unwinding = Unwinding(state, wake);
                let permits = Permits { state, wake };
                loop {
                    let id = {
                        let mut s = lock(state);
                        loop {
                            if s.error.is_some() || s.finished == n {
                                return;
                            }
                            if s.active < s.limit
                                && let Some(id) = s.ready.peek()
                                && (!topological || match byte_offsets {
                                    // Let the first `limit` IDs progress even if one of
                                    // those components alone exceeds the estimate budget.
                                    Some(offsets) => id < s.next_merge.saturating_add(limit)
                                        || offsets[id + 1] - offsets[s.next_merge] <= PENDING_BYTE_BUDGET,
                                    None => id < s.next_merge.saturating_add(window),
                                })
                            {
                                let _ = s.ready.pop();
                                s.active += 1;
                                break id;
                            }
                            s = wake.wait(s).unwrap_or_else(PoisonError::into_inner);
                        }
                    };
                    let active_slot = ActiveSlot(state, wake, true);
                    let result = task(id, &reloader, &permits);
                    let ok = result.is_ok();
                    let mut advanced = None;
                    match result {
                        Ok(value) => {
                            let mut m = lock(merged);
                            let (next, pending, merge) = &mut *m;
                            pending.insert(id, value);
                            while let Some(value) = pending.remove(next) {
                                merge(value);
                                *next += 1;
                            }
                            advanced = Some(*next);
                        }
                        Err(error) => {
                            lock(state).error.get_or_insert(error);
                        }
                    }
                    active_slot.finish();
                    let mut s = lock(state);
                    s.active = s.active.saturating_sub(1);
                    if let Some(next) = advanced {
                        s.next_merge = s.next_merge.max(next);
                    }
                    if ok {
                        s.finished += 1;
                        for &user in &users[id] {
                            s.remaining[user] -= 1;
                            if s.remaining[user] == 0 {
                                s.ready.push(user);
                            }
                        }
                    }
                    drop(s);
                    wake.notify_all();
                }
            });
            if let Err(error) = spawned {
                lock(state).error.get_or_insert_with(|| format!("starting a component worker: {error}"));
                wake.notify_all();
                break;
            }
        }
        drop(requests);
        for (entry, reply) in served {
            // A worker that stopped waiting no longer needs the answer.
            let _ = reply.send(load(entry));
        }
    });
    let state = state.into_inner().unwrap_or_else(PoisonError::into_inner);
    match state.error {
        Some(error) => Err(error),
        None if state.finished == n => Ok(()),
        None => Err("a component was never analyzed".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::run;
    use std::{collections::BTreeSet, sync::Mutex};

    #[test]
    fn components_start_after_their_callees_and_one_worker_keeps_the_serial_order() -> Result<(), String> {
        // 0 <- 2, 1 <- 2, 2 <- 3, 1 <- 4
        let callees: Vec<BTreeSet<usize>> = vec![
            BTreeSet::new(), BTreeSet::new(), BTreeSet::from([0, 1]), BTreeSet::from([2]), BTreeSet::from([1]),
        ];
        for jobs in [1, 3] {
            let started = Mutex::new(Vec::new());
            let finished = Mutex::new(BTreeSet::new());
            let task = |id: usize, _: &super::Reloader, _: &super::Permits<'_>| {
                if !callees[id].iter().all(|c| super::lock(&finished).contains(c)) {
                    return Err(format!("component {id} started before a callee finished"));
                }
                super::lock(&started).push(id);
                super::lock(&finished).insert(id);
                Ok(id * 10)
            };
            let mut out = Vec::new();
            run(jobs, &callees, None, &task, &mut |value| out.push(value), &mut |_| Err("no rediscovery".into()))?;
            // Results merge in component order whatever order they finish in.
            assert_eq!(out, [0, 10, 20, 30, 40]);
            if jobs == 1 {
                assert_eq!(*super::lock(&started), [0, 1, 2, 3, 4]);
            }
        }
        let failing = |id: usize, _: &super::Reloader, _: &super::Permits<'_>| if id == 2 { Err("boom".to_owned()) } else { Ok(()) };
        assert_eq!(run(4, &callees, None, &failing, &mut |()| {}, &mut |_| Err("none".into())), Err("boom".into()));
        // More threads than components, and no components, both run.
        assert_eq!(run(1 << 20, &callees[..1], None, &failing, &mut |()| {}, &mut |_| Err("none".into())), Ok(()));
        assert_eq!(run(8, &[], None, &failing, &mut |()| {}, &mut |_| Err("none".into())), Ok(()));
        Ok(())
    }

    #[test]
    fn workers_rediscover_through_the_scheduling_thread() -> Result<(), String> {
        let callees = vec![BTreeSet::new(); 4];
        let mut served = 0;
        let task = |_: usize, reloader: &super::Reloader, _: &super::Permits<'_>| reloader.load(ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 4 })
            .map(|found| found.functions.len());
        let mut out = Vec::new();
        run(2, &callees, None, &task, &mut |value| out.push(value), &mut |_| { served += 1; Ok(Default::default()) })?;
        assert_eq!((out, served), (vec![0; 4], 4));
        Ok(())
    }

    #[test]
    fn permits_and_dispatch_window_bound_concurrency_and_unmerged_results() -> Result<(), String> {
        use std::sync::{Barrier, atomic::{AtomicUsize, Ordering}};
        let n = 80usize;
        let window = 16usize;
        let callees = vec![BTreeSet::new(); n];
        let running = AtomicUsize::new(0);
        let peak_running = AtomicUsize::new(0);
        let unmerged = AtomicUsize::new(0);
        let peak_unmerged = AtomicUsize::new(0);
        let hold_zero = Barrier::new(2);
        let jobs = 4usize;
        let task = |id: usize, _: &super::Reloader, permits: &super::Permits<'_>| {
            let now = running.fetch_add(1, Ordering::AcqRel) + 1;
            peak_running.fetch_max(now, Ordering::AcqRel);
            if id == 0 {
                // Enlist helper threads while holding component 0: total active threads must stay <= jobs.
                let helpers = permits.enlist(8);
                let with_helpers = running.fetch_add(helpers.len(), Ordering::AcqRel) + helpers.len();
                peak_running.fetch_max(with_helpers, Ordering::AcqRel);
                running.fetch_sub(helpers.len(), Ordering::AcqRel);
                drop(helpers);
                hold_zero.wait();
            } else if id == window - 1 {
                // Component `window - 1` is inside the initial window (`0 + window`), so it runs and releases 0.
                hold_zero.wait();
            }
            unmerged.fetch_add(1, Ordering::AcqRel);
            running.fetch_sub(1, Ordering::AcqRel);
            Ok(id)
        };
        let mut merged = Vec::with_capacity(n);
        super::run_with_window(jobs, window, &callees, None, super::QueueOrder::Ascending, &task, &mut |id| {
            let waiting = unmerged.fetch_sub(1, Ordering::AcqRel);
            peak_unmerged.fetch_max(waiting, Ordering::AcqRel);
            merged.push(id);
        }, &mut |_| Err("none".into()))?;
        assert_eq!(merged, (0..n).collect::<Vec<_>>());
        assert!(peak_running.load(Ordering::Acquire) <= jobs, "exceeded jobs: {}", peak_running.load(Ordering::Acquire));
        assert!(peak_unmerged.load(Ordering::Acquire) <= window, "unbounded pending merge buffer: {}", peak_unmerged.load(Ordering::Acquire));
        Ok(())
    }

    #[test]
    fn small_component_outputs_do_not_idle_workers_behind_an_early_straggler() -> Result<(), String> {
        use std::{sync::mpsc, time::Duration};
        let n = 4096;
        let callees = vec![BTreeSet::new(); n];
        let offsets: Vec<_> = (0..=n).map(|id| id * 3 * 1024).collect();
        let (send, receive) = mpsc::channel();
        let receive = Mutex::new(receive);
        let task = |id: usize, _: &super::Reloader, _: &super::Permits<'_>| {
            if id == 0 {
                super::lock(&receive).recv_timeout(Duration::from_secs(5))
                    .map_err(|err| format!("worker stalled behind component 0: {err}"))?;
            } else if id == n - 1 {
                send.send(()).map_err(|err| err.to_string())?;
            }
            Ok(id)
        };
        let mut merged = Vec::new();
        run(2, &callees, Some(&offsets), &task, &mut |id| merged.push(id),
            &mut |_| Err("none".into()))?;
        assert_eq!(merged, (0..n).collect::<Vec<_>>());
        Ok(())
    }

    #[test]
    fn schedule_permutation_produces_identical_merged_output() -> Result<(), String> {
        use std::collections::BTreeMap;
        // 24-component diamond/fan-in/fan-out DAG (strictly topological: callee < id).
        let n = 24usize;
        let mut callees = vec![BTreeSet::new(); n];
        for (id, set) in callees.iter_mut().enumerate().take(14).skip(6) {
            set.insert(id % 6);
            set.insert((id + 2) % 6);
        }
        for (id, set) in callees.iter_mut().enumerate().take(20).skip(14) {
            set.insert(6 + (id % 8));
            set.insert(6 + ((id + 3) % 8));
            set.insert(id % 3);
        }
        for (id, set) in callees.iter_mut().enumerate().take(n).skip(20) {
            set.insert(14 + (id % 6));
            set.insert(14 + ((id + 1) % 6));
            set.insert(6 + (id % 4));
        }

        let mut baseline = None;
        let mut asc_order = None;
        let mut desc_order = None;
        for order in [
            super::QueueOrder::Ascending,
            super::QueueOrder::Descending,
            super::QueueOrder::Seeded(0x1),
            super::QueueOrder::Seeded(0x5eed_2121),
            super::QueueOrder::Seeded(0xdee9_5eed),
        ] {
            for jobs in [1, 4] {
                let published = Mutex::new(BTreeMap::<usize, u64>::new());
                let dispatch = Mutex::new(Vec::<usize>::new());
                let task = |id: usize, _: &super::Reloader, _: &super::Permits<'_>| {
                    super::lock(&dispatch).push(id);
                    let mut hash = (id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xcbf2_9ce4_8422_2325;
                    let p = super::lock(&published);
                    for &callee in &callees[id] {
                        let Some(&val) = p.get(&callee) else {
                            return Err(format!("component {id} ran before callee {callee} published"));
                        };
                        hash = hash.rotate_left(7) ^ val;
                    }
                    drop(p);
                    super::lock(&published).insert(id, hash);
                    Ok((id, hash))
                };
                let mut merged = Vec::new();
                let window = if matches!(order, super::QueueOrder::Ascending) { 8 } else { n };
                super::run_with_window(jobs, window, &callees, None, order, &task, &mut |row| merged.push(row),
                    &mut |_| Err("none".into()))?;
                if jobs == 1 {
                    let seq = super::lock(&dispatch).clone();
                    match order {
                        super::QueueOrder::Ascending => asc_order = Some(seq),
                        super::QueueOrder::Descending => desc_order = Some(seq),
                        super::QueueOrder::Seeded(_) => {}
                    }
                }
                match &baseline {
                    None => baseline = Some(merged),
                    Some(expected) => assert_eq!(&merged, expected),
                }
            }
        }
        assert_ne!(asc_order, desc_order, "permutation test must exercise distinct dispatch orders");
        Ok(())
    }
}
