//! Bounded storage for opaque checkpoint state and scoped rollback.

use std::{collections::BTreeMap, mem, panic::{AssertUnwindSafe, catch_unwind, resume_unwind}, thread};

use crate::{CheckpointId, ReversibleMachine, RuntimeError};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckpointBudget {
    pub max_checkpoints: usize,
    pub max_total_bytes: usize,
}

/// Count and byte budgets for active checkpoints. The backend supplies each
/// state's retained-size estimate; rejected insertions do not consume an ID.
pub struct CheckpointStore<S> {
    budget: CheckpointBudget,
    states: BTreeMap<u64, (S, usize)>,
    active_bytes: usize,
    next_id: u64,
}

impl<S> CheckpointStore<S> {
    pub fn new(budget: CheckpointBudget) -> Self {
        Self { budget, states: BTreeMap::new(), active_bytes: 0, next_id: 1 }
    }

    pub fn insert(&mut self, state: S, state_bytes: usize) -> Result<CheckpointId, RuntimeError> {
        self.insert_with(state_bytes, || state)
    }

    // Admit the checkpoint before cloning potentially large execution state.
    pub(crate) fn insert_with(&mut self, state_bytes: usize, state: impl FnOnce() -> S) -> Result<CheckpointId, RuntimeError> {
        let count = self.active_count();
        let total = self.active_bytes.checked_add(state_bytes);
        let Some(total) = total.filter(|&bytes| count < self.budget.max_checkpoints && bytes <= self.budget.max_total_bytes) else {
            return Err(RuntimeError::CheckpointBudgetExceeded {
                limit_checkpoints: self.budget.max_checkpoints as u64,
                limit_bytes: self.budget.max_total_bytes as u64,
                active_checkpoints: count as u64,
                active_bytes: self.active_bytes as u64,
                requested_bytes: state_bytes as u64,
            });
        };
        let id = self.next_id;
        let next = id.checked_add(1).ok_or(RuntimeError::IdExhausted)?;
        self.states.insert(id, (state(), state_bytes));
        self.next_id = next;
        self.active_bytes = total;
        Ok(CheckpointId(id))
    }

    pub fn get(&self, id: CheckpointId) -> Result<&S, RuntimeError> {
        self.states.get(&id.0).map(|(state, _)| state).ok_or(RuntimeError::UnknownCheckpoint(id))
    }

    pub fn remove(&mut self, id: CheckpointId) -> Result<S, RuntimeError> {
        let (state, bytes) = self.states.remove(&id.0).ok_or(RuntimeError::UnknownCheckpoint(id))?;
        self.active_bytes -= bytes;
        Ok(state)
    }

    pub fn active_count(&self) -> usize { self.states.len() }
    pub fn active_bytes(&self) -> usize { self.active_bytes }
    pub fn budget(&self) -> CheckpointBudget { self.budget }

    pub(crate) fn set_budget(&mut self, budget: CheckpointBudget) { self.budget = budget; }
}

pub(crate) struct CheckpointGuard<'a, M: ReversibleMachine> {
    machine: &'a mut M,
    id: Option<CheckpointId>,
    drain_on_exit: bool,
}

impl<'a, M: ReversibleMachine> CheckpointGuard<'a, M> {
    pub(crate) fn new(machine: &'a mut M) -> Result<Self, RuntimeError> {
        let id = machine.checkpoint()?;
        Ok(Self { machine, id: Some(id), drain_on_exit: false })
    }

    pub(crate) fn with_event_drain(mut self) -> Self {
        self.drain_on_exit = true;
        self
    }

    pub(crate) fn machine(&mut self) -> &mut M { self.machine }

    pub(crate) fn rewind(&mut self) -> Result<(), RuntimeError> {
        self.machine.restore(self.id.expect("active checkpoint guard"))
    }

    pub(crate) fn finish(mut self) -> Result<(), RuntimeError> { self.cleanup() }

    fn cleanup(&mut self) -> Result<(), RuntimeError> {
        let Some(id) = self.id.take() else { return Ok(()); };
        let restored = catch_unwind(AssertUnwindSafe(|| self.machine.restore(id)));
        let released = catch_unwind(AssertUnwindSafe(|| self.machine.release_checkpoint(id)));
        let drained = if self.drain_on_exit {
            catch_unwind(AssertUnwindSafe(|| self.machine.drain_events().map(drop)))
        } else { Ok(Ok(())) };
        let mut panic = Ok(());
        let mut errors = [restored, released, drained].map(|outcome| match outcome {
            Ok(result) => result.err(),
            Err(payload) => {
                keep_first_panic(&mut panic, Err(payload));
                None
            }
        }).into_iter().flatten();
        let first = errors.next();
        for error in errors {
            keep_first_panic(&mut panic, catch_unwind(AssertUnwindSafe(|| drop(error))));
        }
        match panic {
            Ok(()) => first.map_or(Ok(()), Err),
            Err(payload) => {
                if let Err(secondary) = catch_unwind(AssertUnwindSafe(|| drop(first))) {
                    mem::forget(secondary);
                }
                resume_unwind(payload);
            }
        }
    }
    pub(crate) fn finish_with<R>(self, result: R) -> Result<R, RuntimeError> {
        let mut panic = Ok(());
        let mut outcome = Ok(());
        keep_first_panic(&mut panic, catch_unwind(AssertUnwindSafe(|| {
            outcome = self.finish();
        })));
        match (panic, outcome) {
            (Ok(()), Ok(())) => Ok(result),
            (Ok(()), Err(error)) => {
                // Dropping a failing result during normal return must not panic past cleanup's error.
                let mut drop_panic = Ok(());
                keep_first_panic(&mut drop_panic, catch_unwind(AssertUnwindSafe(|| drop(result))));
                if let Err(payload) = drop_panic {
                    if thread::panicking() { mem::forget(payload); }
                    else { resume_unwind(payload); }
                }
                Err(error)
            }
            (Err(payload), _) => {
                let mut first = Err(payload);
                keep_first_panic(&mut first, catch_unwind(AssertUnwindSafe(|| drop(result))));
                if let Err(payload) = first { resume_unwind(payload); }
                unreachable!()
            }
        }
    }
}

fn keep_first_panic(first: &mut thread::Result<()>, next: thread::Result<()>) {
    if let Err(payload) = next {
        // Suppressed panic payloads may themselves panic on drop.
        if thread::panicking() || first.is_err() {
            mem::forget(payload);
        } else {
            *first = Err(payload);
        }
    }
}

impl<M: ReversibleMachine> Drop for CheckpointGuard<'_, M> {
    fn drop(&mut self) {
        let mut panic = Ok(());
        keep_first_panic(&mut panic, catch_unwind(AssertUnwindSafe(|| drop(self.cleanup()))));
        if let Err(payload) = panic { resume_unwind(payload); }
    }
}

/// Run `f` and restore and release the checkpoint, including when `f` unwinds.
/// Both cleanup operations are attempted; on normal return a cleanup error takes
/// precedence over the closure's result, and a restore error over a release error.
/// A cleanup panic propagates unless the closure already panicked; if both
/// cleanup calls panic, the restore panic takes precedence. The backend defines
/// which state a restore affects.
pub fn with_checkpoint<M: ReversibleMachine, R>(machine: &mut M, f: impl FnOnce(&mut M) -> R) -> Result<R, RuntimeError> {
    let mut guard = CheckpointGuard::new(machine)?;
    let result = f(guard.machine());
    guard.finish_with(result)
}

#[cfg(test)]
mod tests {
    use ir_core::ast::{Bits, RegId, Width};

    use super::*;
    use arch_common::MachineTarget;
    use crate::{Coord, Epoch, ImageContract, ImageDigest, IrEvalMachine, IrProgram, MemoryMap, MutableMachine, ObservableMachine, PartialState, Placement, ProbeId, ProbeSpec, RunUntil, RuntimeEvent, StateDelta, StateQuery, StopReport};

    #[test]
    fn count_limit_reclaims_bytes_and_never_reuses_ids() {
        let budget = CheckpointBudget { max_checkpoints: 1, max_total_bytes: 20 };
        let mut store = CheckpointStore::new(budget);
        let first = store.insert("first", 3).expect("first checkpoint");
        assert!(matches!(store.insert("rejected", 4), Err(RuntimeError::CheckpointBudgetExceeded {
            limit_checkpoints: 1, limit_bytes: 20, active_checkpoints: 1, active_bytes: 3, requested_bytes: 4,
        })));
        assert_eq!(store.get(first).expect("stored checkpoint"), &"first");
        assert_eq!(store.remove(first).expect("release"), "first");
        assert!(matches!(store.get(first), Err(RuntimeError::UnknownCheckpoint(id)) if id == first));
        assert!(matches!(store.remove(first), Err(RuntimeError::UnknownCheckpoint(id)) if id == first));
        assert_eq!((store.active_count(), store.active_bytes(), store.budget()), (0, 0, budget));
        let second = store.insert("second", 20).expect("reuse capacity");
        assert_eq!(second.0, first.0 + 1);
    }

    #[test]
    fn byte_limit_rejects_excess_and_overflow_without_consuming_capacity() {
        for (limit, requested) in [(12, 9), (usize::MAX, usize::MAX)] {
            let mut store = CheckpointStore::new(CheckpointBudget { max_checkpoints: 2, max_total_bytes: limit });
            let first = store.insert(1, 4).expect("first checkpoint");
            assert!(matches!(store.insert(2, requested), Err(RuntimeError::CheckpointBudgetExceeded {
                limit_checkpoints: 2, limit_bytes, active_checkpoints: 1, active_bytes: 4, requested_bytes,
            }) if limit_bytes == limit as u64 && requested_bytes == requested as u64));
            let second = store.insert(3, limit - 4).expect("fill budget exactly");
            assert_eq!(store.active_bytes(), limit);
            assert_eq!(store.remove(first).expect("release first"), 1);
            assert_eq!(store.active_bytes(), limit - 4);
            assert_eq!(store.remove(second).expect("release second"), 3);
            assert_eq!(store.active_bytes(), 0);
        }
    }

    const RAX: RegId = RegId(0);

    fn machine(epoch: Epoch) -> IrEvalMachine<'static, impl IrProgram<'static>> {
        let contract = ImageContract { arch: MachineTarget::X86_SYSV, sha1: ImageDigest([0; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } };
        let initial = PartialState { location: Coord { context: 0, addr: 0x100 }.into(), epoch, regs: [(RAX, Bits::from_u64(Width::B64, 42))].into(), mem: MemoryMap::default(), chase_ends: vec![] };
        let program = |_: Coord| None::<crate::IrUnit<'static>>;
        IrEvalMachine::new(contract, program, initial).expect("machine")
            .with_checkpoint_budget(CheckpointBudget { max_checkpoints: 1, max_total_bytes: 4096 })
    }

    fn value(machine: &mut impl ObservableMachine) -> u64 {
        machine.snapshot(&StateQuery { regs: vec![RAX], mem_spans: vec![] }).expect("snapshot").regs[&RAX].low_u64()
    }

    fn change(machine: &mut impl MutableMachine) {
        machine.apply(&StateDelta { regs: [(RAX, Bits::from_u64(Width::B64, 99))].into(), ..StateDelta::default() }).expect("mutate");
    }

    #[test]
    fn scoped_checkpoint_restores_and_releases_on_return_error_and_unwind() {
        let mut machine = machine(Epoch(0));
        assert_eq!(with_checkpoint(&mut machine, |machine| { change(machine); value(machine) }).expect("scope"), 99);
        assert_eq!(value(&mut machine), 42);
        let result = with_checkpoint(&mut machine, |machine| { change(machine); Err::<(), _>("operation failed") });
        assert_eq!(result.expect("cleanup after error"), Err("operation failed"));
        assert_eq!(value(&mut machine), 42);
        let panic = catch_unwind(AssertUnwindSafe(|| with_checkpoint(&mut machine, |machine| {
            change(machine);
            panic!("operation panicked");
        })));
        assert_eq!(panic.expect_err("preserved panic").downcast_ref::<&str>(), Some(&"operation panicked"));
        assert_eq!(value(&mut machine), 42);
        let id = machine.checkpoint().expect("only checkpoint slot is free after unwind");
        machine.release_checkpoint(id).expect("release last checkpoint");
    }

    struct FailingCleanup<M> {
        machine: M,
        restore: fn() -> Result<(), RuntimeError>,
        release: fn() -> Result<(), RuntimeError>,
    }

    impl<M: ObservableMachine> ObservableMachine for FailingCleanup<M> {
        fn contract(&self) -> &ImageContract { self.machine.contract() }
        fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> { self.machine.snapshot(query) }
        fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> { self.machine.install(spec) }
        fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> { self.machine.remove(id) }
        fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> { self.machine.run(until) }
        fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { self.machine.drain_events() }
    }

    impl<M: ReversibleMachine> ReversibleMachine for FailingCleanup<M> {
        fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> { self.machine.checkpoint() }
        fn restore(&mut self, _: CheckpointId) -> Result<(), RuntimeError> { (self.restore)() }
        fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
            self.machine.release_checkpoint(id)?;
            (self.release)()
        }
    }

    #[test]
    fn scoped_checkpoint_releases_when_restore_panics_and_preserves_first_panic() {
        for (operation_panics, release_panics) in [(false, false), (false, true), (true, false), (true, true)] {
            let mut backend = FailingCleanup {
                machine: machine(Epoch(0)),
                restore: || panic!("restore panicked"),
                release: if release_panics { || panic!("release panicked") } else { || Ok(()) },
            };
            let panic = catch_unwind(AssertUnwindSafe(|| with_checkpoint(&mut backend, |_| {
                assert!(!operation_panics, "operation panicked");
            }))).expect_err("first panic propagates");
            let expected = if operation_panics { "operation panicked" } else { "restore panicked" };
            assert_eq!(panic.downcast_ref::<&str>(), Some(&expected));
            let id = backend.checkpoint().expect("restore panic did not leak the only checkpoint slot");
            backend.machine.release_checkpoint(id).expect("release last checkpoint");
        }
    }

    #[test]
    fn scoped_checkpoint_drops_panicking_cleanup_errors_without_masking_unwind() {
        use std::{fmt, io, sync::atomic::{AtomicUsize, Ordering}};

        static DROPS: AtomicUsize = AtomicUsize::new(0);

        #[derive(Debug)]
        struct PanicOnDrop;
        impl fmt::Display for PanicOnDrop {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str("cleanup error") }
        }
        impl std::error::Error for PanicOnDrop {}
        impl Drop for PanicOnDrop {
            fn drop(&mut self) {
                DROPS.fetch_add(1, Ordering::Relaxed);
                panic!("error payload panicked on drop");
            }
        }

        let fail = || Err(RuntimeError::Io(io::Error::other(PanicOnDrop)));
        let mut backend = FailingCleanup { machine: machine(Epoch(0)), restore: fail, release: fail };
        let panic = catch_unwind(AssertUnwindSafe(|| with_checkpoint(&mut backend, |_| panic!("operation panicked"))))
            .expect_err("operation panic propagates");
        assert_eq!(panic.downcast_ref::<&str>(), Some(&"operation panicked"));
        assert_eq!(DROPS.load(Ordering::Relaxed), 2);
        let id = backend.checkpoint().expect("only checkpoint slot is free after unwind");
        backend.machine.release_checkpoint(id).expect("release replacement checkpoint");
    }

    #[test]
    fn scoped_checkpoint_surfaces_restore_failure_and_still_releases() {
        let mut machine = machine(Epoch(u64::MAX));
        assert!(matches!(with_checkpoint(&mut machine, |_| 42), Err(RuntimeError::EpochExhausted)));
        let id = machine.checkpoint().expect("released after failed restore");
        machine.release_checkpoint(id).expect("release last checkpoint");
    }
}
