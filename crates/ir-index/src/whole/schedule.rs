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
    ready: BinaryHeap<Reverse<usize>>,
    remaining: Vec<usize>,
    finished: usize,
    error: Option<String>,
}

/// Marks the run failed if a worker unwinds, so that the others stop waiting.
struct Unwinding<'a>(&'a Mutex<State>, &'a Condvar);

impl Drop for Unwinding<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            lock(self.0).error.get_or_insert_with(|| "a component worker panicked".into());
            self.1.notify_all();
        }
    }
}

/// Run `task` once per component on up to `jobs` threads (at least one), each
/// after every component of `callees[id]`, while this thread answers the
/// workers' rediscovery requests with `load`. `merge` takes the results in
/// component order as soon as each earlier one has merged, so at most the
/// out-of-order window waits. The first error stops the run.
pub(super) fn run<T: Send>(
    jobs: usize,
    callees: &[BTreeSet<usize>],
    task: &(dyn Fn(usize, &Reloader) -> Result<T, String> + Sync),
    merge: &mut (dyn FnMut(T) + Send),
    load: &mut dyn FnMut(Address) -> Result<Discovery, String>,
) -> Result<(), String> {
    let n = callees.len();
    if n == 0 {
        return Ok(());
    }
    let mut users = vec![Vec::new(); n];
    for (id, set) in callees.iter().enumerate() {
        for &callee in set {
            users[callee].push(id);
        }
    }
    let state = Mutex::new(State {
        ready: (0..n).filter(|&id| callees[id].is_empty()).map(Reverse).collect(),
        remaining: callees.iter().map(BTreeSet::len).collect(),
        finished: 0,
        error: None,
    });
    let wake = Condvar::new();
    // The next component to merge, and finished results waiting for it.
    let merged = Mutex::new((0usize, BTreeMap::<usize, T>::new(), merge));
    let (requests, served) = mpsc::channel::<Request>();
    std::thread::scope(|scope| {
        for _ in 0..jobs.clamp(1, n) {
            let reloader = Reloader(requests.clone());
            let (state, wake, merged, users) = (&state, &wake, &merged, &users);
            let spawned = std::thread::Builder::new().spawn_scoped(scope, move || {
                let _unwinding = Unwinding(state, wake);
                loop {
                    let id = {
                        let mut s = lock(state);
                        loop {
                            if s.error.is_some() || s.finished == n {
                                return;
                            }
                            if let Some(Reverse(id)) = s.ready.pop() {
                                break id;
                            }
                            s = wake.wait(s).unwrap_or_else(PoisonError::into_inner);
                        }
                    };
                    let result = task(id, &reloader);
                    let ok = result.is_ok();
                    match result {
                        Ok(value) => {
                            let mut m = lock(merged);
                            let (next, pending, merge) = &mut *m;
                            pending.insert(id, value);
                            while let Some(value) = pending.remove(next) {
                                merge(value);
                                *next += 1;
                            }
                        }
                        Err(error) => {
                            lock(state).error.get_or_insert(error);
                        }
                    }
                    let mut s = lock(state);
                    if ok {
                        s.finished += 1;
                        for &user in &users[id] {
                            s.remaining[user] -= 1;
                            if s.remaining[user] == 0 {
                                s.ready.push(Reverse(user));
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
            let task = |id: usize, _: &super::Reloader| {
                if !callees[id].iter().all(|c| super::lock(&finished).contains(c)) {
                    return Err(format!("component {id} started before a callee finished"));
                }
                super::lock(&started).push(id);
                super::lock(&finished).insert(id);
                Ok(id * 10)
            };
            let mut out = Vec::new();
            run(jobs, &callees, &task, &mut |value| out.push(value), &mut |_| Err("no rediscovery".into()))?;
            // Results merge in component order whatever order they finish in.
            assert_eq!(out, [0, 10, 20, 30, 40]);
            if jobs == 1 {
                assert_eq!(*super::lock(&started), [0, 1, 2, 3, 4]);
            }
        }
        let failing = |id: usize, _: &super::Reloader| if id == 2 { Err("boom".to_owned()) } else { Ok(()) };
        assert_eq!(run(4, &callees, &failing, &mut |()| {}, &mut |_| Err("none".into())), Err("boom".into()));
        // More threads than components, and no components, both run.
        assert_eq!(run(1 << 20, &callees[..1], &failing, &mut |()| {}, &mut |_| Err("none".into())), Ok(()));
        assert_eq!(run(8, &[], &failing, &mut |()| {}, &mut |_| Err("none".into())), Ok(()));
        Ok(())
    }

    #[test]
    fn workers_rediscover_through_the_scheduling_thread() -> Result<(), String> {
        let callees = vec![BTreeSet::new(); 4];
        let mut served = 0;
        let task = |_: usize, reloader: &super::Reloader| reloader.load(ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 4 })
            .map(|found| found.functions.len());
        let mut out = Vec::new();
        run(2, &callees, &task, &mut |value| out.push(value), &mut |_| { served += 1; Ok(Default::default()) })?;
        assert_eq!((out, served), (vec![0; 4], 4));
        Ok(())
    }
}
