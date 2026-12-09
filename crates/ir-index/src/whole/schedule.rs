//! Callee-first scheduling of components on worker threads. A component starts
//! once every component it calls has finished, so it reads only what its
//! callees published; the order in which independent components run cannot
//! change what any of them computes. One worker visits components in exactly
//! the serial callee-first order.

use ir_analysis::discover::Discovery;
use ir_core::provenance::Address;
use std::{
    cmp::Reverse,
    collections::{BTreeSet, BinaryHeap},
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

/// Run `task` once per component on `jobs` threads (at least one), each
/// after every component of `callees[id]`, while this thread answers the
/// workers' rediscovery requests with `load`. The first error stops the run.
pub(super) fn run<T: Send>(
    jobs: usize,
    callees: &[BTreeSet<usize>],
    task: &(dyn Fn(usize, &Reloader) -> Result<T, String> + Sync),
    load: &mut dyn FnMut(Address) -> Result<Discovery, String>,
) -> Result<Vec<T>, String> {
    let n = callees.len();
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
    let results: Vec<Mutex<Option<T>>> = (0..n).map(|_| Mutex::new(None)).collect();
    let (requests, served) = mpsc::channel::<Request>();
    std::thread::scope(|scope| {
        for _ in 0..jobs.max(1) {
            let reloader = Reloader(requests.clone());
            let (state, wake, results, users) = (&state, &wake, &results, &users);
            scope.spawn(move || {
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
                    let mut s = lock(state);
                    match result {
                        Ok(value) => {
                            *lock(&results[id]) = Some(value);
                            s.finished += 1;
                            for &user in &users[id] {
                                s.remaining[user] -= 1;
                                if s.remaining[user] == 0 {
                                    s.ready.push(Reverse(user));
                                }
                            }
                        }
                        Err(error) => {
                            s.error.get_or_insert(error);
                        }
                    }
                    drop(s);
                    wake.notify_all();
                }
            });
        }
        drop(requests);
        for (entry, reply) in served {
            // A worker that stopped waiting no longer needs the answer.
            let _ = reply.send(load(entry));
        }
    });
    let state = state.into_inner().unwrap_or_else(PoisonError::into_inner);
    if let Some(error) = state.error {
        return Err(error);
    }
    results.into_iter()
        .map(|slot| slot.into_inner().unwrap_or_else(PoisonError::into_inner).ok_or_else(|| "a component was never analyzed".to_owned()))
        .collect()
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
            let out = run(jobs, &callees, &task, &mut |_| Err("no rediscovery".into()))?;
            assert_eq!(out, [0, 10, 20, 30, 40]);
            if jobs == 1 {
                assert_eq!(*super::lock(&started), [0, 1, 2, 3, 4]);
            }
        }
        let failing = |id: usize, _: &super::Reloader| if id == 2 { Err("boom".to_owned()) } else { Ok(()) };
        assert_eq!(run(4, &callees, &failing, &mut |_| Err("none".into())), Err("boom".into()));
        Ok(())
    }

    #[test]
    fn workers_rediscover_through_the_scheduling_thread() -> Result<(), String> {
        let callees = vec![BTreeSet::new(); 4];
        let mut served = 0;
        let task = |_: usize, reloader: &super::Reloader| reloader.load(ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 4 })
            .map(|found| found.functions.len());
        let out = run(2, &callees, &task, &mut |_| { served += 1; Ok(Default::default()) })?;
        assert_eq!((out, served), (vec![0; 4], 4));
        Ok(())
    }
}
