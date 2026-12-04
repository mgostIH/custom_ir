//! Compare a binary and a specification under an explicit, successful-run interface.
//! Unlisted registers are not zero inputs. Final values are compared only at declared
//! outputs and preserved registers; monitored stores are additionally ordered events.
//! Unsupported behavior or a resource limit is an error, never an equivalence verdict.
use std::collections::BTreeMap;
use ir_core::{ast::{Access, Bits, Endian, Function, RegId, Width}, provenance::Address};

mod exact;
mod native;
mod proof;
pub use exact::exact;
pub use native::{differential, differential_with_register_cases, replay};

#[derive(Clone, Debug)]
pub enum WordInit {
    Fixed(Bits),
    /// Inclusive independent unsigned domain for an entry register (up to 64 bits).
    Range { width: Width, lo: u64, hi: u64 },
}
impl WordInit {
    pub fn width(&self) -> Width {
        match self { Self::Fixed(value) => value.width(), Self::Range { width, .. } => *width }
    }
}

/// One independent byte: `value | (fresh & free)`. Fixed bits and free bits must be disjoint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Byte { pub value: u8, pub free: u8 }
impl Byte {
    pub const ANY: Self = Self { value: 0, free: 255 };
    pub const fn fixed(value: u8) -> Self { Self { value, free: 0 } }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RegionKind {
    /// Ordinary byte RAM. Only selected final values are observable.
    Ram,
    ReadOnly,
    /// Byte RAM whose writes are also externally visible in order.
    ObservedRam,
    /// A write-only output port, not emulated RAM. No read or final-memory observation.
    MmioWrite,
}
#[derive(Clone, Debug)]
pub struct Region { pub base: u64, pub bytes: Vec<Byte>, pub kind: RegionKind }

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Bus {
    /// Sequential bytes in the access's endianness; respect the IR alignment.
    #[default]
    Flat,
    /// GBA ordinary RAM/ROM data bus: naturally aligned-down physical transfers for
    /// little-endian 8/16/32-bit CPU events. `align=1` permits the hardware
    /// round-down; `align=natural` first checks the specialized lift's input
    /// precondition. Instruction rotations are IR, not host byte swaps.
    /// Supply only the actual modeled windows (no implicit Game Pak peripherals/mirrors).
    Gba,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MemoryWord { pub address: u64, pub width: Width, pub endian: Endian }
#[derive(Clone, Debug)]
pub enum Source { Constant(Bits), Register(RegId), Memory(MemoryWord) }
#[derive(Clone, Copy, Debug)]
pub enum Output { Return(usize), Register(RegId), Memory(MemoryWord) }
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BinaryExit { #[default] Return, Indirect(Address) }

/// Same entry register bank and bytes on both sides, independent executions. Parameters
/// read raw *initial* RAM (no bus events), returns/RAM/register mappings read final state.
/// The spec must return; a guest machine return can instead have an exact expected PC/mode.
#[derive(Clone, Debug, Default)]
pub struct Contract {
    pub registers: BTreeMap<RegId, WordInit>,
    pub regions: Vec<Region>,
    pub binary_args: Vec<Source>,
    pub spec_args: Vec<Source>,
    pub outputs: Vec<(Output, Output)>,
    pub preserved: Vec<RegId>,
    pub binary_exit: BinaryExit,
    pub binary_bus: Bus,
    pub spec_bus: Bus,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Case { pub registers: BTreeMap<RegId, Bits>, pub memory: Vec<Vec<u8>> }
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Store { pub address: u64, pub access: Access, pub value: Bits }
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Observations {
    pub outputs: Vec<Bits>,
    /// Actual final guest bank on the binary side; required entry bank on the spec side.
    pub preserved: Vec<Bits>,
    pub stores: Vec<Store>,
}
#[derive(Clone, Debug)]
pub struct Counterexample { pub inputs: Case, pub binary_outputs: Observations, pub spec_outputs: Observations, pub case: Option<usize> }
#[derive(Debug)]
pub struct Proof { pub dimacs: Vec<u8>, pub drat: Vec<u8> }
/// How an equivalence was established.
#[derive(Debug)]
pub enum Certificate {
    /// A text DRAT refutation of exactly the eagerly instantiated miter CNF, from a
    /// fresh proof-logging solve: checkable offline.
    Drat(Proof),
    /// `sat-smt` UNSAT: word-level rewriting, then CDCL with lazily added theory lemmas.
    SmtUnsat,
    /// `sat-smt` evaluated every point of a finite over-approximation of the inputs.
    Exhaustive { domain_size: u128 },
}
#[derive(Debug)]
pub enum Verdict {
    ProvedEquivalent { certificate: Certificate },
    Counterexample(Box<Counterexample>),
    DifferentialPassed { cases: usize, elapsed_ms: u128 },
}
#[derive(Clone, Copy, Debug)]
pub struct ExactLimits {
    pub max_blocks: usize,
    pub max_states: usize,
    pub max_gates: usize,
    /// Deterministic SAT work (CDCL ticks).
    pub max_ticks: u64,
    pub max_bytes: usize,
    /// Largest input domain `sat-smt` may enumerate on the CPU instead of solving.
    pub exhaustive_limit: u128,
    /// Prove with a DRAT certificate ([`Certificate::Drat`]): every theory lemma is
    /// instantiated up front and a fresh proof-logging solver refutes the CNF.
    pub drat: bool,
}
impl Default for ExactLimits {
    fn default() -> Self {
        Self {
            max_blocks: 512, max_states: 4096, max_gates: 1_000_000, max_ticks: 1_000_000_000, max_bytes: 64 * 1024,
            exhaustive_limit: 1 << 20, drat: false,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct DifferentialOptions { pub cases: usize, pub seed: u64, pub block_budget: u64 }
impl Default for DifferentialOptions {
    fn default() -> Self { Self { cases: 10_000, seed: 0x5eed_cafe, block_budget: 8192 } }
}

mod contract;
