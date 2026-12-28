//! Synthetic machine instructions only. Every scenario runs first against
//! the refetch interpreter, then against the bounded decoded-unit cache. The
//! expected architectural observations also guard against shared model bugs.

use std::collections::BTreeMap;

use ir_core::{
    ast::{BarrierReason, Bits, Op, RegId, Width},
    provenance::Address,
};
use ir_sdk::{
    ByteLen, DynamicCursor, DynamicExec, DynamicExecError, DynamicLimits, DynamicRun, DynamicStep,
    DynamicStop, Elf64, Gba, GbaReg, MipsReg, N64, Register, Target, X86Reg,
    dynamic_exec::{
        CacheOp, CoherenceProfile, DmaTiming, DynamicMapping, FetchMode, GbaMode, MemoryAccess,
        MemoryError, Permissions as P, PhysicalAddress, PhysicalExtent, UnknownVisibility,
    },
};

type Test<T = ()> = Result<T, DynamicExecError>;
const RW: u64 = 0x1_0000;
const RX: u64 = 0x2_0000;
const OTHER: u64 = 0x3_0000;
const ARM: u64 = 0x0300_0000;
const MIRROR: u64 = ARM + 0x8000;
const K0: u64 = 0x8000_1000;
const K1: u64 = 0xa000_1000;

trait Inspect: Target {
    const REG: fn(RegId) -> Option<Self::Reg>;
}

impl Inspect for Elf64 {
    const REG: fn(RegId) -> Option<X86Reg> = X86Reg::from_id;
}
impl Inspect for Gba {
    const REG: fn(RegId) -> Option<GbaReg> = GbaReg::from_id;
}
impl Inspect for N64 {
    const REG: fn(RegId) -> Option<MipsReg> = MipsReg::from_id;
}

// RuntimeError includes io::Error and is not Eq. Debug preserves variant and
// complete payload (including permissions and decode boundaries), unlike Display.
// Each failure also has an independent typed assertion at its call site.
type Observed<T> = Result<T, String>;

fn payload(error: DynamicExecError) -> String {
    format!("{error:?}")
}

#[derive(Debug, Eq, PartialEq)]
enum Outcome {
    Step {
        pc: u64,
        physical: PhysicalAddress,
        step: DynamicStep,
    },
    Run(DynamicRun),
    Error(String),
}

#[derive(Debug, Eq, PartialEq)]
struct MemoryView {
    mapping: DynamicMapping,
    data: Observed<Vec<u8>>,
    // The D-cache view alone cannot detect an unintended writeback.
    uncached: Option<Observed<Vec<u8>>>,
}

#[derive(Debug, Eq, PartialEq)]
struct NextFetch {
    slot_fault: Option<MemoryError>,
    extents: Vec<PhysicalExtent>,
    instructions: BTreeMap<Address, Box<[u8]>>,
}

#[derive(Debug, Eq, PartialEq)]
struct Observation {
    outcome: Outcome,
    cursor: DynamicCursor,
    epoch: u64,
    registers: BTreeMap<RegId, Observed<Bits>>,
    memory: Vec<MemoryView>,
    storage: BTreeMap<PhysicalExtent, Vec<u8>>,
    next: Observed<NextFetch>,
}

#[derive(Debug, Default, Eq, PartialEq)]
struct Trace(Vec<Observation>);

impl Trace {
    fn record<T: Inspect>(&mut self, g: &DynamicExec<T>, outcome: Outcome) {
        let registers = T::MACHINE
            .bank()
            .physical()
            .filter_map(|(id, _)| {
                let result = g.register(T::REG(id).expect("physical register"));
                match result {
                    Err(DynamicExecError::Runtime(ir_protocol::RuntimeError::MissingRegister(
                        _,
                    ))) => None,
                    other => Some((id, other.map_err(payload))),
                }
            })
            .collect();
        let memory = g
            .mappings()
            .map(|mapping| {
                let read = |address| {
                    g.read_bytes_at(address, ByteLen::new(mapping.physical.len))
                        .map(|bytes| bytes.into_owned())
                        .map_err(payload)
                };
                MemoryView {
                    mapping,
                    data: read(mapping.start),
                    uncached: (g.profile() == CoherenceProfile::N64Coherence)
                        .then(|| read(mapping.start | 0x2000_0000)),
                }
            })
            .collect();
        // PermissionDenied and unpublished data are observable, but neither
        // proves what was stored (or rolled back) in the underlying RAM.
        let mut storage = BTreeMap::new();
        for (start, bytes) in g.mapped_storage() {
            storage
                .entry(PhysicalExtent {
                    start,
                    len: bytes.len(),
                })
                .or_insert_with(|| bytes.to_vec());
        }
        // Inspect through the fetch view, not RAM: stale prefetch/I-cache bytes
        // and a delay slot can differ despite identical data observations.
        let next = g
            .fetch()
            .map(|unit| NextFetch {
                slot_fault: unit.slot_fault,
                extents: unit.physical_extents().collect(),
                instructions: unit
                    .lifted
                    .provenance
                    .values()
                    .flat_map(|bundle| bundle.iter())
                    .map(|source| (source.address, source.bytes.clone()))
                    .collect(),
            })
            .map_err(payload);
        self.0.push(Observation {
            outcome,
            cursor: g.cursor(),
            epoch: g.epoch(),
            registers,
            memory,
            storage,
            next,
        });
    }

    fn checked<T: Inspect, U>(&mut self, result: Test<U>, g: &DynamicExec<T>) -> Test<U> {
        if let Err(error) = &result {
            self.record(g, Outcome::Error(format!("{error:?}")));
        }
        result
    }

    fn run<T: Inspect>(&mut self, g: &mut DynamicExec<T>, budget: u64) -> Test<DynamicRun> {
        let run = self.checked(g.run(budget), g)?;
        self.record(g, Outcome::Run(run));
        Ok(run)
    }

    fn step<T: Inspect>(&mut self, g: &mut DynamicExec<T>, reg: T::Reg, expected: u64) -> Test {
        let pc = g.cursor().pc;
        let physical = g.physical_address(pc).expect("mapped PC");
        let step = self.checked(g.step(), g)?;
        assert_eq!(g.register(reg)?.low_u64(), expected, "execution at {pc:#x}");
        self.record(g, Outcome::Step { pc, physical, step });
        Ok(())
    }

    fn at<T: Inspect>(
        &mut self,
        g: &mut DynamicExec<T>,
        pc: u64,
        reg: T::Reg,
        expected: u64,
    ) -> Test {
        g.set_pc(pc)?;
        self.step(g, reg, expected)
    }
}

fn differential(scenario: impl Fn(FetchMode, &mut Trace) -> Test) -> Test {
    let mut reference = Trace::default();
    scenario(FetchMode::Refetch, &mut reference)?;
    let mut cached = Trace::default();
    scenario(FetchMode::Cached, &mut cached)?;
    assert_eq!(cached, reference);
    Ok(())
}

fn unknown<T>(result: Test<T>, expected: UnknownVisibility) {
    assert!(
        matches!(result, Err(DynamicExecError::UnknownVisibility { reason, .. }) if reason == expected)
    );
}

fn mov(value: u8) -> [u8; 5] {
    [0xb8, value, 0, 0, 0]
}

#[test]
fn run_compares_step_limits_returns_and_faults_after_partial_progress() -> Test {
    differential(|mode, trace| {
        let stack = 0x5000;
        let target = 0x6000u64;
        let wide = Bits::from_le_bytes(Width::new(128).expect("XMM"), &[0x5a; 16]);
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .reg_u64(X86Reg::RAX, 99)?
            .reg_u64(X86Reg::RSP, stack)?
            .reg_u64(X86Reg::RDI, RW)?
            .reg_u64(X86Reg::RFLAGS, 0x203)?
            .reg(X86Reg::XMM0, wide)?
            .map(stack, target.to_le_bytes(), P::RW)?
            .map(RW, [0xff; 4], P::RW)?
            .map(RX, [0x31, 0xc0, 0x89, 7, 0xc3], P::RX)? // xor eax,eax; mov [rdi],eax; ret
            .return_to(target)
            .build()?;
        let initial = g.checkpoint()?;
        for budget in [0, 1] {
            let run = trace.run(&mut g, budget)?;
            assert_eq!((run.stop, run.steps), (DynamicStop::StepLimit, budget));
        }
        let run = trace.run(&mut g, 5)?;
        assert_eq!(
            (run.stop, run.steps, run.cursor.pc),
            (DynamicStop::Returned, 2, target)
        );
        assert_eq!(g.read_bytes_at(RW, ByteLen::new(4))?.as_ref(), [0; 4]);
        g.restore(&initial)?;
        g.protect(RW, P::R)?;
        assert!(matches!(
            trace.run(&mut g, 3),
            Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
                address: RW,
                access: MemoryAccess::Write,
                permissions: P::R
            }))
        ));
        assert_eq!(
            g.cursor(),
            DynamicCursor {
                pc: RX + 2,
                instructions: 1
            }
        );
        assert_eq!(g.read_bytes_at(RW, ByteLen::new(4))?.as_ref(), [0xff; 4]);
        g.protect(RW, P::RW)?;
        assert_eq!(trace.run(&mut g, 2)?.stop, DynamicStop::Returned);
        g.release_checkpoint(&initial)
    })
}

#[test]
fn x86_fences_order_but_do_not_publish_foreign_stores() -> Test {
    differential(|mode, trace| {
        for suffix in [0xf0, 0xe8, 0xf8] {
            // MFENCE, LFENCE, SFENCE
            let mut g = DynamicExec::x86_64(RX - 3)
                .fetch_mode(mode)
                .map(RX - 3, [0x0f, 0xae, suffix], P::RX)?
                .map(RW, mov(1), P::RW)?
                .build()?;
            g.alias(RW, RX, ByteLen::new(5), P::RX)?;
            g.patch_cross_agent(RW + 1, &[77])?;
            assert!(
                g.fetch()?
                    .lifted
                    .function
                    .blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .any(|i| i.op == Op::Barrier(BarrierReason::Fence))
            );
            for _ in 0..2 {
                g.set_pc(RX - 3)?;
                let run = trace.run(&mut g, 1)?;
                assert_eq!((run.stop, run.cursor.pc), (DynamicStop::StepLimit, RX));
                assert!(matches!(
                    trace.run(&mut g, 1),
                    Err(DynamicExecError::UnknownVisibility {
                        address: RX,
                        reason: UnknownVisibility::UnpublishedWrite
                    })
                ));
            }
            assert_eq!(g.cache_hits(), u64::from(mode == FetchMode::Cached));
            g.publish_and_serialize()?;
            trace.step(&mut g, X86Reg::RAX, 77)?;
        }
        Ok(())
    })
}

#[test]
fn byte_identical_replacement_of_only_the_instruction_tail_misses() -> Test {
    differential(|mode, trace| {
        let suffix = [0, 0, 0, 0x90, 0x90];
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .map(RX, [0xb8, 42], P::RX)?
            .map(RX + 2, suffix, P::RX)?
            .map(RX + 7, [0x90], P::RX)?
            .build()?;
        let first = g.physical_address(RX).expect("opcode");
        let tail = g.physical_address(RX + 2).expect("tail");
        let coverage = |at| {
            [
                PhysicalExtent {
                    start: first,
                    len: 2,
                },
                PhysicalExtent { start: at, len: 3 },
            ]
        };
        let old = g.fetch()?;
        assert_eq!(old.physical_extents().collect::<Vec<_>>(), coverage(tail));
        trace.step(&mut g, X86Reg::RAX, 42)?;
        trace.at(&mut g, RX, X86Reg::RAX, 42)?;
        let hits = g.cache_hits();
        assert_eq!(hits, u64::from(mode == FetchMode::Cached));
        g.replace(RX + 2, suffix, P::RX)?;
        g.set_pc(RX)?;
        let replacement = g.physical_address(RX + 2).expect("replacement");
        assert_ne!(replacement.incarnation, tail.incarnation);
        assert_eq!(
            g.fetch()?.physical_extents().collect::<Vec<_>>(),
            coverage(replacement)
        );
        assert_eq!(old.physical_extents().collect::<Vec<_>>(), coverage(tail));
        trace.step(&mut g, X86Reg::RAX, 42)?;
        assert_eq!(g.cache_hits(), hits, "the old tail must not hit");
        trace.at(&mut g, RX, X86Reg::RAX, 42)?;
        assert_eq!(g.cache_hits(), 2 * hits, "new tail can now hit");
        Ok(())
    })
}

#[test]
fn x86_changed_replaced_and_inaccessible_lookahead_still_hits() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .map(RX, [0xb8, 42], P::RX)?
            .map(RX + 2, [0, 0, 0, 0x90, 0x90], P::RWX)?
            .build()?;
        trace.step(&mut g, X86Reg::RAX, 42)?;
        let suffix = RX + 5;
        let hit = u64::from(mode == FetchMode::Cached);
        g.patch(suffix, &[0xcc])?;
        trace.at(&mut g, RX, X86Reg::RAX, 42)?;
        assert_eq!(g.cache_hits(), hit);
        g.replace(suffix, [0xcc], P::RWX)?;
        trace.at(&mut g, RX, X86Reg::RAX, 42)?;
        assert_eq!(g.cache_hits(), 2 * hit);
        g.protect(suffix, P::W)?;
        trace.at(&mut g, RX, X86Reg::RAX, 42)?;
        assert_eq!(g.cache_hits(), 3 * hit);
        g.unmap(suffix)?;
        trace.at(&mut g, RX, X86Reg::RAX, 42)?;
        assert_eq!(g.cache_hits(), 4 * hit);
        // The last consumed byte, unlike the lookahead, participates.
        g.patch(suffix - 1, &[1])?;
        trace.at(&mut g, RX, X86Reg::RAX, 0x0100_002a)?;
        assert_eq!(g.cache_hits(), 4 * hit);
        Ok(())
    })
}

#[test]
fn entry_owned_cells_and_duplicate_registers_are_rejected() -> Test {
    fn rejected<T>(binding: Test<T>, expected: impl Register) -> Test<String> {
        match binding {
            Err(error @ DynamicExecError::InvalidRegister { reg, .. }) if reg == expected.id() => {
                Ok(payload(error))
            }
            Err(other) => Err(other),
            Ok(_) => panic!("accepted reserved or duplicate binding: {expected:?}"),
        }
    }
    let bindings = |mode| -> Test<_> {
        let gba = || DynamicExec::gba(ARM, GbaMode::Arm).fetch_mode(mode);
        let n64 = || DynamicExec::n64(K0).fetch_mode(mode);
        Ok([
            rejected(gba().reg_u64(GbaReg::T, 1), GbaReg::T)?,
            rejected(gba().reg_u64(GbaReg::PC, ARM), GbaReg::PC)?,
            rejected(n64().reg_u64(MipsReg::ZERO, 0), MipsReg::ZERO)?,
            rejected(n64().reg_u64(MipsReg::PC, K0), MipsReg::PC)?,
            rejected(
                gba().reg_u64(GbaReg::R1, 1)?.reg_u64(GbaReg::R1, 2),
                GbaReg::R1,
            )?,
            rejected(
                n64().reg_u64(MipsReg::A0, 1)?.reg_u64(MipsReg::A0, 2),
                MipsReg::A0,
            )?,
            rejected(
                DynamicExec::x86_64(RX)
                    .fetch_mode(mode)
                    .reg_u64(X86Reg::RIP, RX),
                X86Reg::RIP,
            )?,
        ])
    };
    assert_eq!(bindings(FetchMode::Refetch)?, bindings(FetchMode::Cached)?);
    Ok(())
}

#[test]
fn micro_jit_checks_execute_even_on_a_hot_unit() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RW)
            .fetch_mode(mode)
            .map(RW, [0; 5], P::RW)?
            .build()?;
        assert_eq!(g.profile(), CoherenceProfile::X86Coherent);
        g.patch(RW, &mov(17))?;
        for value in [17, 91] {
            g.protect(RW, P::RX)?;
            trace.at(&mut g, RW, X86Reg::RAX, value)?;
            trace.at(&mut g, RW, X86Reg::RAX, value)?;
            assert!(matches!(
                trace.checked(g.patch(RW, &[0]), &g),
                Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
                    access: MemoryAccess::Write,
                    ..
                }))
            ));
            g.protect(RW, P::RW)?;
            g.set_pc(RW)?;
            assert!(matches!(
                trace.checked(g.step(), &g),
                Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
                    access: MemoryAccess::Execute,
                    ..
                }))
            ));
            g.patch(RW + 1, &[91])?;
        }
        assert_eq!(
            g.cache_hits(),
            if mode == FetchMode::Cached { 2 } else { 0 }
        );
        Ok(())
    })
}

#[test]
fn dual_arena_shares_storage_including_late_rep_rollback() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .reg_u64(X86Reg::RCX, 6)?
            .reg_u64(X86Reg::RDI, RW)?
            .reg_u64(X86Reg::DF, 0)?
            .map(RW, vec![0; 65536], P::RW)?
            .map(OTHER, [0xf3, 0xaa], P::X)? // rep stosb, sixth byte will fault
            .build()?;
        let single = g.retained_bytes();
        g.alias(RW, RX, ByteLen::new(65536), P::RX)?;
        assert!(
            (1..512).contains(&(g.retained_bytes() - single)),
            "metadata only"
        );
        g.protect_range(RW + 5, ByteLen::new(1), P::R)?;
        g.patch(RW, &mov(7))?;
        assert_eq!(g.physical_address(RW), g.physical_address(RX));
        trace.step(&mut g, X86Reg::RAX, 7)?;
        let saved = g.checkpoint()?;
        g.set_pc(OTHER)?;
        let before = (g.cursor(), g.epoch(), g.retained_bytes());
        assert!(
            matches!(trace.checked(g.step(), &g), Err(DynamicExecError::Memory(MemoryError::PermissionDenied { address, .. })) if address == RW + 5)
        );
        assert_eq!((g.cursor(), g.epoch(), g.retained_bytes()), before);
        for base in [RW, RX] {
            assert_eq!(g.read_bytes_at(base, ByteLen::new(5))?.as_ref(), mov(7));
        }
        trace.at(&mut g, RX, X86Reg::RAX, 7)?;
        g.patch(RW + 1, &[55])?;
        trace.at(&mut g, RX, X86Reg::RAX, 55)?;
        g.restore(&saved)?;
        trace.at(&mut g, RX, X86Reg::RAX, 7)?;
        g.release_checkpoint(&saved)
    })
}

#[test]
fn oracle_retains_guest_stores_when_only_a_write_only_alias_survives() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .reg_u64(X86Reg::RDI, OTHER)?
            .reg_u64(X86Reg::RAX, 0x4433_2211)?
            .map(RX, [0x89, 7], P::X)? // mov [rdi],eax
            .map(RW, vec![0xaa; 8192], P::RW)?
            .build()?;
        g.alias(RW + 4094, OTHER, ByteLen::new(4), P::W)?;
        g.unmap(RW)?;
        trace.step(&mut g, X86Reg::RAX, 0x4433_2211)?;
        let observed = trace.0.last().expect("store observation");
        for (address, expected) in [(OTHER, [0x11, 0x22]), (OTHER + 2, [0x33, 0x44])] {
            let at = g.physical_address(address).expect("mapped write-only lane");
            assert_eq!(
                observed.storage[&PhysicalExtent { start: at, len: 2 }],
                expected
            );
        }
        assert!(matches!(
            trace.checked(g.read_bytes_at(OTHER, ByteLen::new(4)), &g),
            Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
                address: OTHER,
                access: MemoryAccess::Read,
                permissions: P::W
            }))
        ));
        g.protect(OTHER, P::R)?;
        assert_eq!(
            g.read_bytes_at(OTHER, ByteLen::new(4))?.as_ref(),
            [0x11, 0x22, 0x33, 0x44]
        );
        Ok(())
    })
}

#[test]
fn reused_virtual_address_and_restored_branches_never_recycle_an_incarnation() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .map(RX, mov(1), P::RX)?
            .build()?;
        let a = g.fetch()?.physical;
        let saved = g.checkpoint()?;
        trace.step(&mut g, X86Reg::RAX, 1)?;
        g.replace(RX, mov(2), P::RX)?;
        let b = g.physical_address(RX).expect("B");
        trace.at(&mut g, RX, X86Reg::RAX, 2)?;
        g.unmap(RX)?;
        g.map(RX, mov(1), P::RX)?;
        let again = g.physical_address(RX).expect("new A");
        assert!(a.incarnation < b.incarnation && b.incarnation < again.incarnation);
        trace.at(&mut g, RX, X86Reg::RAX, 1)?;
        assert_eq!(
            g.cache_hits(),
            0,
            "even byte-identical A has a new lifetime"
        );
        g.restore(&saved)?;
        assert_eq!(g.fetch()?.physical, a);
        g.replace(RX, mov(3), P::RX)?;
        assert!(g.fetch()?.physical.incarnation > again.incarnation);
        trace.step(&mut g, X86Reg::RAX, 3)?;
        g.release_checkpoint(&saved)
    })
}

#[test]
fn cow_splits_an_owner_not_its_aliases_and_detaches_only_a_dirty_page() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .reg_u64(X86Reg::RAX, 0)?
            .map(RW, vec![0; 32768], P::RW)?
            .build()?;
        g.patch(RW, &mov(10))?;
        g.alias(RW, RX, ByteLen::new(5), P::RX)?;
        g.fork_mapping(RW, OTHER, ByteLen::new(32768), P::RWX)?;
        g.protect_range(OTHER + 3, ByteLen::new(1), P::RX)?;
        let shared = g.retained_bytes();
        let saved = g.checkpoint()?;
        let parent = g.fetch()?.physical;
        assert_eq!(g.physical_address(OTHER), Some(parent));
        trace.at(&mut g, OTHER, X86Reg::RAX, 10)?;
        assert!(matches!(
            trace.checked(g.patch(OTHER, &mov(99)), &g),
            Err(DynamicExecError::Memory(
                MemoryError::PermissionDenied { .. }
            ))
        ));
        assert_eq!(
            g.physical_address(OTHER),
            Some(parent),
            "failed split rolled back"
        );
        assert_eq!(g.retained_bytes(), shared);
        g.patch(OTHER + 1, &[22])?;
        let child = g.physical_address(OTHER).expect("child");
        assert_eq!(child.backing_id, parent.backing_id);
        assert!(child.incarnation > parent.incarnation);
        assert_eq!(
            g.physical_address(OTHER + 4)
                .expect("right fragment")
                .incarnation,
            child.incarnation
        );
        assert!((4096..6144).contains(&(g.retained_bytes() - shared)));
        trace.at(&mut g, OTHER, X86Reg::RAX, 22)?;
        trace.at(&mut g, RX, X86Reg::RAX, 10)?;
        g.restore(&saved)?;
        assert_eq!(g.physical_address(OTHER), Some(parent));
        g.patch(RW + 1, &[33])?; // split in the opposite direction
        assert_eq!(g.physical_address(RX), g.physical_address(RW));
        assert!(g.fetch()?.physical.incarnation > child.incarnation);
        trace.step(&mut g, X86Reg::RAX, 33)?;
        trace.at(&mut g, OTHER, X86Reg::RAX, 10)?;
        g.restore(&saved)?;
        trace.step(&mut g, X86Reg::RAX, 10)?;
        g.release_checkpoint(&saved)
    })
}

#[test]
fn checkpoint_page_charges_survive_out_of_order_release() -> Test {
    differential(|mode, trace| {
        let mut limits = DynamicLimits::default();
        limits.checkpoints.max_total_bytes = 80 * 1024;
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .limits(limits)
            .map(RW, vec![0; 65536], P::RW)?
            .build()?;
        g.alias(RW, RX, ByteLen::new(65536), P::RX)?;
        let first = g.checkpoint()?;
        let second = g.checkpoint()?;
        g.release_checkpoint(&first)?;
        g.patch(RW, &mov(33))?;
        let third = g.checkpoint()?; // new metadata and exactly one dirty page
        g.patch(RW, &vec![1; 32768])?;
        assert!(matches!(
            trace.checked(g.checkpoint(), &g),
            Err(DynamicExecError::Runtime(
                ir_protocol::RuntimeError::CheckpointBudgetExceeded { .. }
            ))
        ));
        g.restore(&second)?;
        assert_eq!(g.read_bytes_at(RX, ByteLen::new(5))?.as_ref(), [0; 5]);
        g.restore(&third)?;
        assert_eq!(g.read_bytes_at(RX, ByteLen::new(5))?.as_ref(), mov(33));
        g.release_checkpoint(&third)?;
        g.release_checkpoint(&second)?;
        g.patch(RW, &vec![2; 65536])?;
        let fresh = g.checkpoint()?;
        g.release_checkpoint(&fresh)
    })
}

#[test]
fn subranges_preserve_backing_offsets_and_recheck_interior_execute_access() -> Test {
    differential(|mode, trace| {
        let mut bytes = vec![0x90; 8192];
        bytes[4094..4099].copy_from_slice(&mov(7));
        let pc = RX + 4094;
        let mut g = DynamicExec::x86_64(pc)
            .fetch_mode(mode)
            .map(RX, bytes, P::RWX)?
            .build()?;
        let start = g.fetch()?.physical;
        trace.step(&mut g, X86Reg::RAX, 7)?;
        g.protect_range(pc + 2, ByteLen::new(2), P::R)?;
        g.set_pc(pc)?;
        assert!(
            matches!(trace.checked(g.step(), &g), Err(DynamicExecError::Decode { boundary: Some(MemoryError::PermissionDenied { address, .. }), .. }) if address == pc+2)
        );
        g.protect_range(pc + 1, ByteLen::new(4), P::RX)?;
        g.alias(pc, OTHER, ByteLen::new(5), P::W)?;
        g.patch(OTHER + 1, &[11])?;
        trace.step(&mut g, X86Reg::RAX, 11)?;
        g.unmap_range(pc + 2, ByteLen::new(1))?;
        let tail = g.physical_address(pc + 3).expect("right fragment");
        assert_eq!((tail.incarnation, tail.offset), (start.incarnation, 4097));
        assert_eq!(g.physical_address(pc + 2), None);
        let before = g.epoch();
        assert!(
            matches!(trace.checked(g.protect_range(pc + 1, ByteLen::new(4), P::NONE), &g), Err(DynamicExecError::Memory(MemoryError::MappingGap(at))) if at == pc + 2)
        );
        assert_eq!(g.epoch(), before);
        assert_eq!(g.permissions(pc + 1), Some(P::RX));
        g.set_pc(pc)?;
        assert!(
            matches!(trace.checked(g.step(), &g), Err(DynamicExecError::Decode { boundary: Some(MemoryError::Unmapped { address, .. }), .. }) if address == pc+2)
        );
        g.map(pc + 2, [1], P::X)?;
        trace.step(&mut g, X86Reg::RAX, 267)?;
        g.patch(OTHER + 2, &[2])?; // only the now-detached old middle byte
        trace.at(&mut g, pc, X86Reg::RAX, 267)
    })
}

#[test]
fn inclusive_last_byte_and_canonical_gap_do_not_wrap_lookahead() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(u64::MAX)
            .fetch_mode(mode)
            .map(u64::MAX - 2, [1, 2, 0x90], P::RWX)?
            .map(RX, mov(8), P::RX)?
            .build()?;
        assert_eq!(g.fetch()?.lifted.len, 1);
        g.protect_range(u64::MAX, ByteLen::new(1), P::RW)?;
        g.patch(u64::MAX, &[3])?;
        assert_eq!(
            g.read_bytes_at(u64::MAX - 2, ByteLen::new(3))?.as_ref(),
            [1, 2, 3]
        );
        for start in [u64::MAX, 0x7fff_ffff_ffff] {
            assert!(matches!(
                trace.checked(g.patch(start, &[4, 5]), &g),
                Err(DynamicExecError::Memory(MemoryError::InvalidSpan { .. }))
            ));
        }
        g.unmap_range(u64::MAX, ByteLen::new(1))?;
        assert_eq!(g.physical_address(u64::MAX), None);
        assert_eq!(
            g.physical_address(u64::MAX - 1).expect("left byte").offset,
            1
        );
        trace.at(&mut g, RX, X86Reg::RAX, 8)
    })
}

#[test]
fn overlapping_guest_writes_invalidate_original_and_interior_starts() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .reg_u64(X86Reg::RDI, RW)?
            .map(RW, [0xb8, 0x11, 0xb4, 0x55, 0x44], P::RW)?
            .map(
                OTHER,
                [0x66, 0xc7, 0x47, 2, 0xb0, 7, 0xc6, 0x47, 3, 42],
                P::X,
            )?
            .build()?;
        g.alias(RW, RX, ByteLen::new(5), P::X)?;
        trace.step(&mut g, X86Reg::RAX, 0x4455_b411)?;
        trace.at(&mut g, RX + 2, X86Reg::RAX, 0x4455_5511)?;
        trace.at(&mut g, OTHER, X86Reg::RAX, 0x4455_5511)?;
        trace.step(&mut g, X86Reg::RAX, 0x4455_5511)?;
        trace.at(&mut g, RX + 2, X86Reg::RAX, 0x4455_552a)?;
        trace.at(&mut g, RX, X86Reg::RAX, 0x442a_b011)
    })
}

#[test]
fn suspended_caller_returns_to_patched_alias_not_a_decoded_continuation() -> Test {
    differential(|mode, trace| {
        let stack = 0x5000;
        let mut g = DynamicExec::x86_64(RX + 2)
            .fetch_mode(mode)
            .reg_u64(X86Reg::RSP, stack)?
            .reg_u64(X86Reg::RDI, OTHER)?
            .map(stack - 8, [0; 8], P::RW)?
            .map(OTHER, [0xc3], P::X)?
            .map(RW, [0xff, 0xd7, 0xb8, 1, 0, 0, 0], P::RW)?
            .build()?;
        g.alias(RW, RX, ByteLen::new(7), P::RX)?;
        trace.step(&mut g, X86Reg::RAX, 1)?; // warm the resume site
        trace.at(&mut g, RX, X86Reg::RSP, stack - 8)?;
        assert_eq!(g.cursor().pc, OTHER);
        let suspended = g.checkpoint()?;
        g.patch(RW + 3, &[77])?;
        trace.step(&mut g, X86Reg::RSP, stack)?;
        assert_eq!(g.cursor().pc, RX + 2);
        trace.step(&mut g, X86Reg::RAX, 77)?;
        g.restore(&suspended)?;
        trace.step(&mut g, X86Reg::RSP, stack)?;
        trace.step(&mut g, X86Reg::RAX, 1)?;
        g.release_checkpoint(&suspended)
    })
}

#[test]
fn publication_is_physical_and_cannot_be_bypassed_by_cache_or_restore() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::x86_64(RX)
            .fetch_mode(mode)
            .map(RW, mov(4), P::RW)?
            .map(RX - 1, [0x90], P::RWX)?
            .build()?;
        g.alias(RW, RX, ByteLen::new(5), P::RX)?;
        trace.step(&mut g, X86Reg::RAX, 4)?;
        g.patch_cross_agent(RW + 1, &[44])?;
        trace.at(&mut g, RX - 1, X86Reg::RAX, 4)?; // NOP needs no lookahead
        let pending = g.checkpoint()?;
        let before = (g.cursor(), g.epoch());
        unknown(
            trace.checked(g.fetch(), &g),
            UnknownVisibility::UnpublishedWrite,
        );
        unknown(
            trace.checked(g.step(), &g),
            UnknownVisibility::UnpublishedWrite,
        );
        unknown(
            trace.checked(g.read_bytes_at(RX, ByteLen::new(1)), &g),
            UnknownVisibility::UnpublishedWrite,
        );
        assert_eq!((g.cursor(), g.epoch()), before);
        g.publish_and_serialize()?;
        trace.step(&mut g, X86Reg::RAX, 44)?;
        g.restore(&pending)?;
        unknown(
            trace.checked(g.step(), &g),
            UnknownVisibility::UnpublishedWrite,
        );
        g.patch(RX - 1, &[0xb8])?;
        g.set_pc(RX - 1)?;
        unknown(
            trace.checked(g.step(), &g),
            UnknownVisibility::UnpublishedWrite,
        ); // consumed interior byte
        g.release_checkpoint(&pending)
    })
}

fn arm(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn r0(value: u32) -> u32 {
    0xe3a0_0000 | value
} // mov r0,#imm8
const DMA: DmaTiming = DmaTiming::BetweenInstructions;

#[test]
fn gba_dma_preserves_both_younger_stages_but_not_bytes_ahead() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::gba(ARM, GbaMode::Arm)
            .fetch_mode(mode)
            .map(ARM, arm(&[r0(1), r0(2), r0(3), r0(4)]), P::RWX)?
            .build()?;
        assert_eq!(g.profile(), CoherenceProfile::GbaCoherence);
        assert_eq!(g.physical_address(ARM + 4), g.physical_address(MIRROR + 4));
        trace.step(&mut g, GbaReg::R0, 1)?;
        g.dma_write(MIRROR + 4, &arm(&[r0(22), r0(33), r0(44)]), DMA)?;
        assert_eq!(
            g.read_bytes_at(ARM + 4, ByteLen::new(4))?.as_ref(),
            r0(22).to_le_bytes()
        );
        let pending = g.checkpoint()?;
        for value in [2, 3, 44] {
            trace.step(&mut g, GbaReg::R0, value)?;
        }
        trace.at(&mut g, ARM + 4, GbaReg::R0, 22)?;
        g.restore(&pending)?;
        trace.step(&mut g, GbaReg::R0, 2)?;
        assert_eq!(g.cache_hits() > 0, mode == FetchMode::Cached);
        g.release_checkpoint(&pending)
    })
}

#[test]
fn gba_remapping_one_lane_invalidates_its_whole_stage_but_not_its_neighbor() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::gba(ARM, GbaMode::Arm)
            .fetch_mode(mode)
            .map(ARM, arm(&[r0(0), r0(1), r0(3)]), P::RWX)?
            .build()?;
        trace.step(&mut g, GbaReg::R0, 0)?;
        g.dma_write(MIRROR + 4, &arm(&[r0(2), r0(33)]), DMA)?;
        let staged = g.checkpoint()?;
        for replace in [true, false] {
            if replace {
                g.replace(MIRROR + 5, [0x10], P::RX)?;
            } else {
                g.unmap_range(ARM + 5, ByteLen::new(1))?;
                g.map(MIRROR + 5, [0x10], P::RX)?;
            }
            // The replacement changes Rd. Mixing a staged immediate with the
            // live destination would execute MOV r1,#1, which never existed.
            trace.step(&mut g, GbaReg::R1, 2)?;
            trace.step(&mut g, GbaReg::R0, 3)?;
            g.restore(&staged)?;
        }
        trace.step(&mut g, GbaReg::R0, 1)?;
        g.release_checkpoint(&staged)
    })
}

#[test]
fn gba_incomplete_thumb_prefetch_cannot_retain_a_stale_first_byte() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::gba(ARM, GbaMode::Thumb)
            .fetch_mode(mode)
            .map(ARM, [1, 0x20, 2], P::RWX)?
            .build()?;
        trace.step(&mut g, GbaReg::R0, 1)?;
        g.patch(MIRROR + 2, &[4])?;
        g.map(ARM + 3, [0x21], P::RX)?;
        trace.step(&mut g, GbaReg::R1, 4)
    })
}

#[test]
fn gba_taken_branch_to_sequential_pc_flushes_even_when_target_was_prefetched() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::gba(ARM, GbaMode::Arm)
            .fetch_mode(mode)
            .map(ARM, arm(&[r0(1), 0xeaff_ffff, r0(3)]), P::RWX)?
            .build()?; // B pc+4
        trace.step(&mut g, GbaReg::R0, 1)?;
        g.dma_write(MIRROR + 8, &arm(&[r0(77)]), DMA)?;
        trace.step(&mut g, GbaReg::R0, 1)?;
        assert_eq!(g.cursor().pc, ARM + 8);
        trace.step(&mut g, GbaReg::R0, 77)
    })
}

#[test]
fn gba_prefetch_survives_temporary_permission_change() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::gba(ARM, GbaMode::Arm)
            .fetch_mode(mode)
            .map(ARM, arm(&[r0(1), r0(2), r0(3)]), P::RWX)?
            .build()?;
        // Step A (prefetches B and C), DMA-overwrite C, temporarily drop X on C,
        // step B (must carry C forward), restore X on C, and assert C runs 3 (not 99).
        trace.step(&mut g, GbaReg::R0, 1)?;
        g.dma_write(MIRROR + 8, &arm(&[r0(99)]), DMA)?;
        g.protect_range(ARM + 8, ByteLen::new(4), P::R)?;
        trace.step(&mut g, GbaReg::R0, 2)?;
        assert!(matches!(
            trace.checked(g.step(), &g),
            Err(DynamicExecError::Memory(MemoryError::PermissionDenied { .. }))
        ));
        g.protect_range(ARM + 8, ByteLen::new(4), P::RX)?;
        trace.step(&mut g, GbaReg::R0, 3)
    })
}

#[test]
fn gba_cpu_store_prefetches_before_write_and_thumb_uses_halfword_stages() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::gba(ARM, GbaMode::Arm)
            .fetch_mode(mode)
            .reg_u64(GbaReg::R1, MIRROR + 4)?
            .reg_u64(GbaReg::R2, u64::from(r0(9)))?
            .map(ARM, arm(&[0xe581_2000, r0(2)]), P::RWX)?
            .build()?; // str r2,[r1]
        trace.step(&mut g, GbaReg::R1, MIRROR + 4)?;
        trace.step(&mut g, GbaReg::R0, 2)?;
        trace.at(&mut g, ARM + 4, GbaReg::R0, 9)?;
        let ewram = 0x0200_0000;
        let mut thumb = DynamicExec::gba(ewram, GbaMode::Thumb)
            .fetch_mode(mode)
            .map(ewram, [1, 0x20, 2, 0x20, 3, 0x20, 4, 0x20], P::RWX)?
            .build()?;
        trace.step(&mut thumb, GbaReg::R0, 1)?;
        thumb.dma_write(ewram + 0x40002, &[5, 0x20, 6, 0x20, 7, 0x20], DMA)?;
        for value in [2, 3, 7] {
            trace.step(&mut thumb, GbaReg::R0, value)?;
        }
        Ok(())
    })
}

#[test]
fn gba_unknown_bus_timing_and_swi_are_not_ram_fallbacks() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::gba(ARM, GbaMode::Arm)
            .fetch_mode(mode)
            .map(ARM, arm(&[r0(6), 0xef00_0000]), P::RWX)?
            .build()?;
        let before = g.epoch();
        unknown(
            trace.checked(g.dma_write(ARM, &[8, 0], DmaTiming::Unspecified), &g),
            UnknownVisibility::UnsupportedDmaTiming,
        );
        for address in [0x0400_0000, 0x0600_0000, MIRROR - 2, ARM + 1] {
            unknown(
                trace.checked(g.dma_write(address, &[8; 4], DMA), &g),
                UnknownVisibility::UnsupportedBus,
            );
        }
        assert_eq!(g.epoch(), before);
        trace.step(&mut g, GbaReg::R0, 6)?;
        unknown(
            trace.checked(g.step(), &g),
            UnknownVisibility::UnsupportedBarrier,
        );
        g.set_pc(0x0400_0000)?;
        unknown(
            trace.checked(g.fetch(), &g),
            UnknownVisibility::UnsupportedBus,
        );
        Ok(())
    })
}

fn mips(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes()).collect()
}
fn v0(value: u32) -> u32 {
    0x2402_0000 | value
} // addiu v0,zero,imm
fn cache(op: u32) -> u32 {
    0xbd00_0000 | (op << 16)
} // cache op,0(t0)

#[test]
fn n64_cross_segment_branch_is_unknown_before_any_slot_fetch_or_cache_insert() -> Test {
    differential(|mode, trace| {
        for branch in [0x9fff_fffc, 0xffff_ffff_9fff_fffc] {
            let mut g = DynamicExec::n64(branch)
                .fetch_mode(mode)
                .map(branch, mips(&[0x1000_0001]), P::RX)?
                .map(branch + 4, mips(&[v0(7)]), P::RX)?
                .build()?;
            let before = (g.cursor(), g.epoch(), g.retained_bytes());
            assert!(
                matches!(trace.checked(g.fetch(), &g), Err(DynamicExecError::UnknownVisibility {
                address, reason: UnknownVisibility::UnsupportedBus
            }) if address == branch)
            );
            for _ in 0..2 {
                unknown(
                    trace.checked(g.step(), &g),
                    UnknownVisibility::UnsupportedBus,
                );
                unknown(trace.run(&mut g, 1), UnknownVisibility::UnsupportedBus);
            }
            assert_eq!(g.cache_hits(), 0);
            assert_eq!((g.cursor(), g.epoch(), g.retained_bytes()), before);
            g.unmap(branch + 4)?;
            // Segment rejection takes precedence over an unmapped slot.
            unknown(
                trace.checked(g.fetch(), &g),
                UnknownVisibility::UnsupportedBus,
            );
            g.replace(branch, mips(&[0x5400_0001]), P::RX)?; // even an annulled BNEL
            unknown(
                trace.checked(g.step(), &g),
                UnknownVisibility::UnsupportedBus,
            );
            assert_eq!(g.cache_hits(), 0);
            g.replace(branch, mips(&[v0(11)]), P::RX)?;
            trace.step(&mut g, MipsReg::V0, 11)?; // scalar needs only the cached word
        }
        Ok(())
    })
}

#[test]
fn n64_hit_cache_ops_use_the_resident_tag_not_the_addressed_lane() -> Test {
    differential(|mode, trace| {
        let ops = K1 + 0x100;
        let mut g = DynamicExec::n64(K0 + 4)
            .fetch_mode(mode)
            .reg_u64(MipsReg::T0, K0)?
            .map(K0 + 4, mips(&[v0(1)]), P::RWX)?
            .map(ops, mips(&[cache(0x19), cache(0x10)]), P::RX)?
            .build()?;
        assert_eq!(g.physical_address(K0), None);
        trace.step(&mut g, MipsReg::V0, 1)?;
        g.patch(K0 + 4, &mips(&[v0(2)]))?;
        // A different tag at the same D index must not write back or evict.
        g.cache_op(K0 + 0x2000, CacheOp::WritebackInvalidateData)?;
        trace.at(&mut g, K1 + 4, MipsReg::V0, 1)?;
        g.cache_op(K0, CacheOp::WritebackData)?;
        trace.at(&mut g, K1 + 4, MipsReg::V0, 2)?;
        trace.at(&mut g, K0 + 4, MipsReg::V0, 1)?;
        g.patch(K0 + 4, &mips(&[v0(3)]))?;
        trace.at(&mut g, ops, MipsReg::V0, 1)?; // guest writeback to line + 0
        trace.at(&mut g, K1 + 4, MipsReg::V0, 3)?;
        trace.at(&mut g, ops + 4, MipsReg::V0, 3)?; // guest I invalidate
        trace.at(&mut g, K0 + 4, MipsReg::V0, 3)
    })
}

#[test]
fn n64_hit_invalidate_data_discards_dirty_line_without_writing_back() -> Test {
    differential(|mode, trace| {
        let ops = K1 + 0x100;
        let mut g = DynamicExec::n64(ops)
            .fetch_mode(mode)
            .reg_u64(MipsReg::T0, K0)?
            .map(K0, mips(&[v0(1), v0(2)]), P::RWX)?
            .map(ops, mips(&[cache(0x11)]), P::RX)?
            .build()?;
        for guest_cache in [false, true] {
            g.patch(K0 + 4, &mips(&[v0(8)]))?;
            assert_eq!(
                g.read_bytes_at(K0 + 4, ByteLen::new(4))?.as_ref(),
                v0(8).to_be_bytes()
            );
            trace.at(&mut g, K1 + 4, MipsReg::V0, 2)?;
            if guest_cache {
                trace.at(&mut g, ops, MipsReg::V0, 2)?;
            } else {
                g.cache_op(K0, CacheOp::InvalidateData)?;
            }
            assert_eq!(
                g.read_bytes_at(K0 + 4, ByteLen::new(4))?.as_ref(),
                v0(2).to_be_bytes()
            );
            g.cache_op(K0, CacheOp::WritebackData)?;
            trace.at(&mut g, K1 + 4, MipsReg::V0, 2)?;
        }
        Ok(())
    })
}

#[test]
fn n64_uncached_alias_sees_ram_not_dirty_data_and_icache_survives_writeback() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::n64(K0)
            .fetch_mode(mode)
            .map(K0, mips(&[v0(1), v0(2)]), P::RWX)?
            .build()?;
        assert_eq!(g.profile(), CoherenceProfile::N64Coherence);
        assert_eq!(g.physical_address(K0), g.physical_address(K1));
        assert_eq!(
            g.physical_address(K0),
            g.physical_address(0xffff_ffff_a000_1000)
        );
        trace.step(&mut g, MipsReg::V0, 1)?;
        g.patch(K1 + 4, &mips(&[v0(3)]))?;
        trace.step(&mut g, MipsReg::V0, 2)?; // stale neighboring lane
        trace.at(&mut g, K1 + 4, MipsReg::V0, 3)?;
        g.cache_op(K0, CacheOp::InvalidateInstruction)?;
        trace.at(&mut g, K0 + 4, MipsReg::V0, 3)?;
        g.patch(K0 + 4, &mips(&[v0(4)]))?;
        assert_eq!(
            g.read_bytes_at(K0 + 4, ByteLen::new(4))?.as_ref(),
            v0(4).to_be_bytes()
        );
        assert_eq!(
            g.read_bytes_at(K1 + 4, ByteLen::new(4))?.as_ref(),
            v0(3).to_be_bytes()
        );
        g.cache_op(K0 + 4, CacheOp::InvalidateInstruction)?;
        trace.at(&mut g, K0 + 4, MipsReg::V0, 3)?;
        trace.at(&mut g, K1 + 4, MipsReg::V0, 3)?;
        let saved = g.checkpoint()?;
        g.cache_op(K0, CacheOp::WritebackData)?;
        trace.at(&mut g, K1 + 4, MipsReg::V0, 4)?;
        trace.at(&mut g, K0 + 4, MipsReg::V0, 3)?;
        g.cache_op(K0, CacheOp::InvalidateInstruction)?;
        trace.at(&mut g, K0 + 4, MipsReg::V0, 4)?;
        g.restore(&saved)?;
        trace.at(&mut g, K1 + 4, MipsReg::V0, 3)?;
        trace.at(&mut g, K0 + 4, MipsReg::V0, 3)?;
        g.cache_op(K0, CacheOp::WritebackInvalidateData)?;
        trace.at(&mut g, K1 + 4, MipsReg::V0, 4)?;
        g.patch(K1 + 4, &mips(&[v0(5)]))?;
        assert_eq!(
            g.read_bytes_at(K0 + 4, ByteLen::new(4))?.as_ref(),
            v0(5).to_be_bytes()
        );
        assert_eq!(g.cache_hits() > 0, mode == FetchMode::Cached);
        g.release_checkpoint(&saved)
    })
}

#[test]
fn n64_guest_store_sync_and_cache_are_distinct_ordered_effects() -> Test {
    differential(|mode, trace| {
        let ops = K1 + 0x100;
        let mut g = DynamicExec::n64(K0)
            .fetch_mode(mode)
            .reg_u64(MipsReg::T0, K0)?
            .reg_u64(MipsReg::T1, u64::from(v0(9)))?
            .map(K0, mips(&[v0(1)]), P::RWX)?
            .map(
                ops,
                mips(&[0xad09_0000, 0xf, cache(0x19), cache(0x10)]),
                P::X,
            )?
            .build()?;
        trace.step(&mut g, MipsReg::V0, 1)?;
        trace.at(&mut g, ops, MipsReg::V0, 1)?; // sw t1,0(t0)
        trace.step(&mut g, MipsReg::V0, 1)?; // SYNC alone does not publish
        trace.at(&mut g, K1, MipsReg::V0, 1)?;
        g.set_pc(ops + 8)?;
        let writeback = g.fetch()?;
        assert!(
            writeback
                .lifted
                .provenance
                .values()
                .all(|bundle| bundle[0].bytes.as_ref() == cache(0x19).to_be_bytes())
        );
        trace.step(&mut g, MipsReg::V0, 1)?;
        trace.at(&mut g, K1, MipsReg::V0, 9)?;
        trace.at(&mut g, K0, MipsReg::V0, 1)?;
        trace.at(&mut g, ops + 12, MipsReg::V0, 1)?;
        trace.at(&mut g, K0, MipsReg::V0, 9)
    })
}

#[test]
fn n64_annulled_likely_slots_need_neither_mapping_nor_execute_permission() -> Test {
    differential(|mode, trace| {
        let branch = K0 + 28;
        let slot = branch + 4;
        for mapped in [0, 2, 4] {
            let mut g = DynamicExec::n64(branch)
                .fetch_mode(mode)
                .map(branch, mips(&[0x5400_0002]), P::RX)? // bnel zero,zero,+2
                .build()?;
            let expected = if mapped == 4 {
                g.map(slot, mips(&[v0(77)]), P::R)?;
                MemoryError::PermissionDenied {
                    address: slot,
                    access: MemoryAccess::Execute,
                    permissions: P::R,
                }
            } else {
                if mapped != 0 {
                    g.map(slot, [0x24, 2], P::RX)?;
                }
                MemoryError::Unmapped {
                    address: slot + mapped,
                    access: MemoryAccess::Execute,
                }
            };
            let unit = g.fetch()?;
            assert_eq!(unit.slot_fault, Some(expected));
            assert_eq!(
                unit.physical_extents().collect::<Vec<_>>(),
                [PhysicalExtent {
                    start: unit.physical,
                    len: 4
                }]
            );
            assert!(
                unit.lifted
                    .provenance
                    .values()
                    .flat_map(|bundle| bundle.iter())
                    .all(|source| source.address.pc == branch
                        && source.bytes.as_ref() == 0x5400_0002u32.to_be_bytes())
            );
            let run = trace.run(&mut g, 1)?;
            assert_eq!(
                (run.stop, run.steps, run.cursor.pc),
                (DynamicStop::StepLimit, 1, branch + 8)
            );
            // No slot-line allocation or partial decoded entry may survive.
            g.set_pc(branch)?;
            trace.step(&mut g, MipsReg::PC, branch + 8)?;
            assert_eq!(g.cache_hits(), 0);
            g.cache_op(branch, CacheOp::InvalidateInstruction)?;
            g.replace(branch, mips(&[0x5000_0002]), P::RX)?; // beql zero,zero,+2
            g.set_pc(branch)?;
            let before = (g.cursor(), g.epoch(), g.retained_bytes());
            assert!(
                matches!(trace.run(&mut g, 1), Err(DynamicExecError::Memory(error)) if error == expected)
            );
            assert_eq!((g.cursor(), g.epoch(), g.retained_bytes()), before);
            if mapped != 0 {
                g.unmap(slot)?;
            }
            g.map(slot, mips(&[v0(77)]), P::RX)?;
            trace.step(&mut g, MipsReg::V0, 77)?;
            assert_eq!(g.cursor().pc, branch + 12);
        }
        Ok(())
    })
}

#[test]
fn n64_likely_slot_fault_tracks_live_predicate_after_a_warm_bundle() -> Test {
    differential(|mode, trace| {
        let branch = K0 + 28;
        let ops = K1 + 0x100;
        let mut g = DynamicExec::n64(branch)
            .fetch_mode(mode)
            .reg_u64(MipsReg::T0, 0)?
            .reg_u64(MipsReg::V0, 0)?
            .map(branch, mips(&[0x5500_0002]), P::RX)? // bnel t0,zero,+2
            .map(branch + 4, mips(&[v0(88)]), P::RX)?
            .map(ops, mips(&[0x2408_0001]), P::RX)? // addiu t0,zero,1
            .build()?;
        trace.step(&mut g, MipsReg::V0, 0)?;
        g.protect(branch + 4, P::R)?;
        trace.at(&mut g, branch, MipsReg::PC, branch + 8)?;
        trace.at(&mut g, ops, MipsReg::T0, 1)?;
        g.set_pc(branch)?;
        assert!(matches!(trace.checked(g.step(), &g),
            Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
                address, access: MemoryAccess::Execute, permissions: P::R
            })) if address == branch + 4));
        assert_eq!(g.cursor().pc, branch);
        assert_eq!(g.register(MipsReg::V0)?.low_u64(), 0);
        g.protect(branch + 4, P::RX)?;
        trace.step(&mut g, MipsReg::V0, 88)?;
        assert_eq!(g.cursor().pc, branch + 12);
        assert_eq!(g.cache_hits(), u64::from(mode == FetchMode::Cached));
        Ok(())
    })
}

#[test]
fn n64_delay_slot_uses_its_own_line_and_annulment_skips_maintenance() -> Test {
    differential(|mode, trace| {
        let branch = K0 + 28;
        let ops = K1 + 0x100;
        let mut g = DynamicExec::n64(branch)
            .fetch_mode(mode)
            .reg_u64(MipsReg::T0, K0 + 32)?
            .map(branch, mips(&[0x1000_0002]), P::RWX)? // beq zero,zero,+2
            .map(branch + 4, mips(&[v0(1)]), P::RWX)?
            .map(
                ops,
                mips(&[0x5400_0001, cache(0x10), 0x1000_0001, cache(0x10)]),
                P::X,
            )?
            .build()?;
        let expected = [branch, branch + 4].map(|address| PhysicalExtent {
            start: g.physical_address(address).expect("mapped bundle word"),
            len: 4,
        });
        assert_eq!(g.fetch()?.physical_extents().collect::<Vec<_>>(), expected);
        trace.step(&mut g, MipsReg::V0, 1)?;
        assert_eq!(
            g.cursor(),
            DynamicCursor {
                pc: branch + 12,
                instructions: 1
            }
        );
        g.patch(K1 + 32, &mips(&[v0(7)]))?;
        g.cache_op(branch, CacheOp::InvalidateInstruction)?;
        trace.at(&mut g, branch, MipsReg::V0, 1)?;
        trace.at(&mut g, K1 + 28, MipsReg::V0, 7)?;
        trace.at(&mut g, ops, MipsReg::V0, 7)?; // bnel zero,zero: annul slot
        assert_eq!(g.cursor().pc, ops + 8);
        trace.at(&mut g, branch, MipsReg::V0, 1)?;
        trace.at(&mut g, ops + 8, MipsReg::V0, 1)?; // taken: invalidate slot line
        trace.at(&mut g, branch, MipsReg::V0, 7)
    })
}

#[test]
fn n64_direct_mapped_collisions_write_back_data_and_evict_instructions() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::n64(K0)
            .fetch_mode(mode)
            .map(K0, mips(&[v0(1)]), P::RWX)?
            .map(K0 + 8192, [0; 4], P::RW)?
            .map(K0 + 16384, mips(&[v0(3)]), P::RX)?
            .build()?;
        trace.step(&mut g, MipsReg::V0, 1)?;
        g.patch(K0, &mips(&[v0(2)]))?;
        g.patch(K0 + 8192, &[7])?;
        trace.at(&mut g, K1, MipsReg::V0, 2)?;
        trace.at(&mut g, K0, MipsReg::V0, 1)?;
        trace.at(&mut g, K0 + 16384, MipsReg::V0, 3)?;
        trace.at(&mut g, K0, MipsReg::V0, 2)
    })
}

#[test]
fn n64_unsupported_transitions_and_late_errors_rollback_the_cache() -> Test {
    differential(|mode, trace| {
        let mut g = DynamicExec::n64(K0)
            .fetch_mode(mode)
            .reg_u64(MipsReg::T0, K0)?
            .map(K0, mips(&[cache(0), v0(2)]), P::RWX)?
            .build()?;
        unknown(
            trace.checked(g.step(), &g),
            UnknownVisibility::UnsupportedCacheOperation,
        );
        assert_eq!(g.epoch(), 0);
        g.patch(K1, &mips(&[v0(8)]))?;
        trace.step(&mut g, MipsReg::V0, 8)?; // failed CACHE did not leave an I fill
        unknown(
            trace.checked(g.cache_op(K1, CacheOp::WritebackData), &g),
            UnknownVisibility::UnsupportedCacheOperation,
        );
        unknown(
            trace.checked(g.replace(K0, mips(&[v0(5)]), P::RX), &g),
            UnknownVisibility::ChangedCacheLine,
        );
        let before = g.epoch();
        assert!(matches!(
            trace.checked(g.patch(K0 + 7, &[42, 42]), &g),
            Err(DynamicExecError::Memory(MemoryError::Unmapped { .. }))
        ));
        assert_eq!(g.epoch(), before);
        assert_eq!(
            g.read_bytes_at(K0 + 4, ByteLen::new(4))?.as_ref(),
            v0(2).to_be_bytes()
        );
        g.set_pc(0x4000_0000)?;
        unknown(
            trace.checked(g.step(), &g),
            UnknownVisibility::UnsupportedBus,
        );
        Ok(())
    })
}
