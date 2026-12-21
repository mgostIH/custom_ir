//! Backend-agnostic `ReversibleMachine` conformance suite exercised identically
//! over `IrEvalMachine` and `TransportMachine` (and ready for future mGBA backends).

use std::collections::BTreeMap;

use ir_core::ast::{Bits, Function, RegId, Width};
use arch_common::MachineTarget;
use ir_runtime::{IrEvalMachine, engines::{Comparison, find_branch_divergence}};
use ir_protocol::{
    AddrSpan, CheckpointBudget, CheckpointId, Coord, ImageContract, ImageDigest,
    MemoryMap, MutableMachine, Placement, ReversibleMachine, RunUntil,
    RuntimeError, StateDelta, StateQuery, StopReason,
    transport::{CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, ServerLimits, TransportMachine, serve_with_limits},
};

static FLAT: std::sync::LazyLock<ir_core::observation::ObservationContract> = std::sync::LazyLock::new(|| {
    use ir_core::observation::{Addressing, ExecutionPolicy, HostBus, IoPolicy, ObservationContract, ReadPolicy};
    ObservationContract::instruction(ExecutionPolicy::new(
        ir_core::MemoryContract::PreciseFaults, ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::GenericBus,
    )).expect("fallible instruction policy")
});

fn contract() -> ImageContract {
    ImageContract {
        target: MachineTarget::X86_SYSV,
        sha1: ImageDigest([0x11; 20]),
        placement: Placement {
            static_base: 0,
            runtime_base: 0,
            mapping_spans: vec![AddrSpan { start: 0x1000, len: 0x100 }],
        },
    }
}

fn program() -> BTreeMap<Coord, Function> {
    let f = ir_core::text::parse(
        "fn @branch() -> () {
            entry: %x: bv64 = read_reg[0, bv64]
            %z: bv1 = eq %x, 0:bv64
            br_if %z, left, right
            left: write_reg[3, bv64] 10:bv64
            ret
            right: write_reg[3, bv64] 20:bv64
            ret
        }",
    )
    .expect("parse fixture");
    BTreeMap::from([(Coord { context: 0, addr: 0x1000 }, f)])
}

fn eval_machine(prog: &BTreeMap<Coord, Function>, budget: CheckpointBudget) -> IrEvalMachine<'_, (&BTreeMap<Coord, Function>, &ir_core::observation::ObservationContract)> {
    let mut mem = MemoryMap::default();
    mem.insert(0x2000, 0x1000u64.to_le_bytes().to_vec(), true).expect("return slot");
    let state = ir_protocol::PartialState {
        location: Coord { context: 0, addr: 0x1000 }.into(),
        regs: BTreeMap::from([
            (RegId(0), Bits::from_u64(Width::B64, 0)),
            (RegId(3), Bits::from_u64(Width::B64, 0)),
            (RegId(4), Bits::from_u64(Width::B64, 0x2000)),
            (arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, 0x1000)),
        ]),
        mem,
        epoch: ir_protocol::Epoch(0),
        chase_ends: Vec::new(),
    };
    IrEvalMachine::new(contract(), (prog, &*FLAT), state)
        .expect("eval machine")
        .with_checkpoint_budget(budget)
}
fn check_reversible_contract<M: MutableMachine + ReversibleMachine>(machine: &mut M) {
    let query = StateQuery { regs: vec![RegId(0), RegId(3)], mem_spans: Vec::new() };
    let initial = machine.snapshot(&query).expect("initial snapshot");

    // 1. Checkpoint, mutate, restore, release round-trip.
    let cp = machine.checkpoint().expect("first checkpoint");
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([(RegId(3), Bits::from_u64(Width::B64, 0xdead))]),
            ..StateDelta::default()
        })
        .expect("mutate rbx");
    assert_eq!(machine.snapshot(&query).expect("after mutate").regs[&RegId(3)], Bits::from_u64(Width::B64, 0xdead));
    machine.restore(cp).expect("restore checkpoint");
    assert_eq!(machine.snapshot(&query).expect("after restore").regs, initial.regs);
    machine.release_checkpoint(cp).expect("release checkpoint");

    // 2. Unknown / double release rejected.
    assert!(matches!(machine.release_checkpoint(cp), Err(RuntimeError::UnknownCheckpoint(id)) if id == cp));
    assert!(matches!(machine.restore(CheckpointId(u64::MAX)), Err(RuntimeError::UnknownCheckpoint(_))));

    // 3. Budget exhaustion (max_checkpoints = 1).
    let cp_only = machine.checkpoint().expect("single slot checkpoint");
    assert!(matches!(machine.checkpoint(), Err(RuntimeError::CheckpointBudgetExceeded { .. })));
    machine.release_checkpoint(cp_only).expect("release single slot");

    // 4. Branch divergence restores state and preserves monotonic epochs.
    let a = StateDelta { regs: BTreeMap::from([(RegId(0), Bits::from_u64(Width::B64, 0))]), ..StateDelta::default() };
    let b = StateDelta { regs: BTreeMap::from([(RegId(0), Bits::from_u64(Width::B64, 1))]), ..StateDelta::default() };
    let outcome = find_branch_divergence(machine, &a, &b, RunUntil::Steps(16)).expect("branch divergence");
    assert!(matches!(outcome, Comparison::Equal | Comparison::Diverged(_)));
    let after = machine.snapshot(&query).expect("restored snapshot");
    assert_eq!(after.regs, initial.regs);
    assert!(machine.drain_events().expect("drain after divergence").is_empty());

    // 5. Step limit stays well-formed and emitted event epochs remain monotonic.
    let stop = machine.run(RunUntil::Steps(1)).expect("one step");
    assert!(matches!(stop.reason, StopReason::StepLimit | StopReason::Returned(_) | StopReason::Fault(_) | StopReason::ExternalBoundary(_)));
    let drained = machine.drain_events().expect("drain after step");
    assert!(drained.windows(2).all(|w| w[0].epoch <= w[1].epoch), "event epochs must be monotonic");
    assert!(stop.epoch >= drained.last().map_or(stop.epoch, |e| e.epoch));
}

#[test]
fn ir_eval_machine_satisfies_reversible_conformance() {
    let prog = program();
    let budget = CheckpointBudget { max_checkpoints: 1, max_total_bytes: 16 * 1024 * 1024 };
    let mut machine = eval_machine(&prog, budget);
    check_reversible_contract(&mut machine);
}

#[test]
fn transport_machine_satisfies_reversible_conformance() {
    use std::{
        io::{Read, Write},
        sync::mpsc,
        thread,
    };

    struct ChanReader(mpsc::Receiver<Vec<u8>>, Vec<u8>, usize);
    impl Read for ChanReader {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            while self.2 >= self.1.len() {
                match self.0.recv() {
                    Ok(chunk) => {
                        self.1 = chunk;
                        self.2 = 0;
                    }
                    Err(_) => return Ok(0),
                }
            }
            let n = buf.len().min(self.1.len() - self.2);
            buf[..n].copy_from_slice(&self.1[self.2..self.2 + n]);
            self.2 += n;
            Ok(n)
        }
    }
    struct ChanWriter(mpsc::Sender<Vec<u8>>);
    impl Write for ChanWriter {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            self.0.send(buf.to_vec()).map_err(|_| std::io::ErrorKind::BrokenPipe)?;
            Ok(buf.len())
        }
        fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
    }

    let (c2s_tx, c2s_rx) = mpsc::channel();
    let (s2c_tx, s2c_rx) = mpsc::channel();
    let server = thread::spawn(move || {
        let prog = program();
        let budget = CheckpointBudget { max_checkpoints: 1, max_total_bytes: 16 * 1024 * 1024 };
        let mut backend = eval_machine(&prog, budget);
        let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("caps");
        serve_with_limits(
            ChanReader(c2s_rx, Vec::new(), 0),
            ChanWriter(s2c_tx),
            &mut backend,
            caps,
            ServerLimits::default(),
        )
    });

    let mut client = TransportMachine::connect(
        ChanReader(s2c_rx, Vec::new(), 0),
        ChanWriter(c2s_tx),
        &contract(),
    )
    .expect("connect transport machine");
    check_reversible_contract(&mut client);
    drop(client);
    server.join().expect("server thread").expect("clean server exit");
}
