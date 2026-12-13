//! Function bodies a project declares in place of the lifted ones.
//!
//! A declared body is an assumption about the image, not a fact read from
//! it: nothing here checks it against the bytes at its address. It exists
//! for code the lifter cannot model (a host or firmware call) and for
//! helpers whose result bound no analysis of their body finds. Whatever is
//! analyzed against one says so.
use super::{ByteRange, Manifest, Pc, RelativeRange, label};
use ir_core::ast::{Function, RegId, Width};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeSet, fmt::Write as _};

/// The manifest contract that admits `facts/contracts.jsonl`.
pub const DECLARED_CALLEE_CONTRACTS: &str = "declared-callee-contracts";
/// Bytes one bounded range may name: the body touches them as one access at
/// a bounded index, as wide as a bounded range of the effect analysis may be.
pub const MAX_DECLARED_RANGE_BYTES: u64 = 1 << 16;
/// Ranges and walks one contract may name per direction.
pub const MAX_DECLARED_RANGES: usize = 16;
/// Bytes of one contract's evidence, and contracts per project: an index
/// header names every declared body with its evidence.
pub const MAX_EVIDENCE_BYTES: usize = 1024;
pub const MAX_DECLARED_CONTRACTS: usize = 4096;

/// What a project declares one function to do, to any caller: the registers
/// it may depend on and may change, the memory it may touch, and bounds on
/// what it returns. The function is analyzed as the body [`Self::model`]
/// builds from this, never as its lifted instructions.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CalleeContract {
    pub address: Pc,
    /// Where the claim comes from. Shown, never interpreted.
    pub evidence: String,
    /// Registers whose entry values it may depend on.
    pub reads: Vec<u16>,
    /// Registers that may hold something else when it returns, apart from the
    /// stack adjustment performed by the ABI's machine return.
    pub writes: Vec<u16>,
    /// Those of `writes` given a new value on every path to the return.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub must_write: Vec<u16>,
    pub memory_reads: DeclaredMemory,
    pub memory_writes: DeclaredMemory,
    /// Bounds on what registers of `must_write` hold at the return.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub returns: Vec<DeclaredReturn>,
    /// Declared storage lifetime operation on a normal return, independent of
    /// the ordinary may-read and may-write footprint.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allocator: Option<Allocation>,
    /// It never returns: its effects are those it has before it stops, and
    /// a caller's code after the call never runs. Nothing is written at a
    /// return, so `writes`, `must_write` and `returns` are empty.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub noreturn: bool,
}

/// Each successful nonempty allocation starts a distinct dynamic lifetime.
/// A retired object's address may be reused, including by in-place resize.
/// Extents bound only bytes a client may claim, not an inferred object type.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Allocation {
    Allocate {
        bytes: u16, count: Option<u16>, result: u16, nullable: bool, zeroed: bool,
        /// On success the result is the only program-visible reference,
        /// including all registers, private state and ABI home slots.
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        exclusive: bool,
    },
    /// Zero size confers no ownership facts. On nonzero-size failure the
    /// old lifetime remains; on success it ends even at the same address.
    Resize { old: u16, bytes: u16, result: u16 },
    /// A valid non-null allocation ends on return. No live objects overlap
    /// merely because their allocation calls came from the same site.
    Release { pointer: u16, null_noop: bool },
    /// Zero status installs a fresh pointer in a caller-supplied slot.
    AlignedOut {
        slot: u16, alignment: u16, bytes: u16, status: u16,
        /// Significant low bits of the status register, independent of pointer width.
        status_bits: u16,
        /// As for Allocate, with the out-cell as the sole reference.
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        exclusive: bool,
    },
}

/// One dynamic normal-return event, never an identity keyed by call site or
/// by address. Apply retirement before birth (in-place resize may do both).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LifetimeEvent {
    pub retire: Option<u64>,
    /// (base, maximum claimable bytes); a new generation even at a reused base.
    pub fresh: Option<(u64, u64)>,
}

/// No event can be assumed when any required operand is unknown. A client
/// tracking old generations must invalidate them in that case.
impl Allocation {
    /// Lifetime alone does not exclude additional aliases on return.
    pub fn exclusive(self) -> bool {
        matches!(self, Self::Allocate { exclusive: true, .. } | Self::AlignedOut { exclusive: true, .. })
    }

    fn ports(self) -> ([Option<u16>; 3], Option<u16>) {
        match self {
            Self::Allocate { bytes, count, result, .. } => ([Some(bytes), count, None], Some(result)),
            Self::Resize { old, bytes, result } => ([Some(old), Some(bytes), None], Some(result)),
            Self::Release { pointer, .. } => ([Some(pointer), None, None], None),
            Self::AlignedOut { slot, alignment, bytes, status, .. } => ([Some(slot), Some(alignment), Some(bytes)], Some(status)),
        }
    }

    /// Maximum claimable extent on a successful return. A zero or overflowing
    /// request cannot justify any accessible cell. Register values are unsigned.
    pub fn requested_extent(self, pointer: Width, mut entry: impl FnMut(u16) -> Option<u64>) -> Option<u64> {
        let (bytes, count) = match self {
            Self::Allocate { bytes, count, .. } => (bytes, count),
            Self::Resize { bytes, .. } | Self::AlignedOut { bytes, .. } => (bytes, None),
            Self::Release { .. } => return None,
        };
        let n = entry(bytes)?.checked_mul(match count { Some(r) => entry(r)?, None => 1 })?;
        (n != 0 && pointer.bits() <= 64 && (pointer.bits() == 64 || n < (1u64 << pointer.bits()))).then_some(n)
    }

    pub fn normal_return(self, pointer: Width, mut entry: impl FnMut(u16) -> Option<u64>,
        mut exit: impl FnMut(u16) -> Option<u64>, out_pointer: Option<u64>) -> Option<LifetimeEvent> {
        let mut event = LifetimeEvent::default();
        let base = match self {
            Self::Release { pointer, null_noop } => {
                let old = entry(pointer)?;
                if old == 0 && !null_noop { return None; }
                event.retire = (old != 0).then_some(old);
                return Some(event);
            }
            Self::Allocate { result, nullable, .. } => match exit(result)? {
                0 => return nullable.then_some(event),
                base => base,
            },
            Self::Resize { old, bytes, result } => {
                let (old, n, new) = (entry(old)?, entry(bytes)?, exit(result)?);
                if n == 0 { return None; }
                if new == 0 { return Some(event); }
                event.retire = (old != 0).then_some(old);
                new
            }
            Self::AlignedOut { status, status_bits, .. } => {
                if !(1..=64).contains(&status_bits) { return None; }
                if exit(status)? & (u64::MAX >> (64 - status_bits)) != 0 { return Some(event); }
                out_pointer?
            }
        };
        let extent = self.requested_extent(pointer, entry)?;
        let last = base.checked_add(extent - 1)?;
        if base == 0 || (pointer.bits() < 64 && last >= 1u64 << pointer.bits()) { return None; }
        event.fresh = Some((base, extent));
        Some(event)
    }
}

/// The memory a declared body may read, or may write.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DeclaredMemory {
    None,
    /// Anywhere.
    Unknown,
    /// Only these bytes.
    Ranges(Vec<DeclaredRange>),
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(untagged)]
pub enum DeclaredRange {
    /// Bytes `[start, end)` from the entry value of a register of `reads`.
    Relative(RelativeRange),
    /// The bytes a walk from the entry value of a register reaches, one
    /// after another with no bound: a copy or scan of undeclared length.
    Walk(DeclaredWalk),
    /// Bytes at the constant addresses `[start, end)`.
    Absolute(ByteRange),
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct DeclaredWalk {
    /// The register of `reads` the walk starts from.
    pub walk: u16,
}

/// One bound on a register of `must_write` at the return: exactly one of
/// `max` and `remainder_by`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct DeclaredReturn {
    pub register: u16,
    /// The value is at most this, unsigned.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max: Option<u64>,
    /// The value is an unsigned remainder by the entry value of this
    /// register of `reads`: below it wherever that value is not zero.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub remainder_by: Option<u16>,
}

impl CalleeContract {
    pub(super) fn validate_for(&self, manifest: &Manifest) -> Result<(), String> {
        manifest.address(self.address)?;
        label(&self.evidence)?;
        if self.evidence.len() > MAX_EVIDENCE_BYTES {
            return Err(format!("declared contract evidence exceeds {MAX_EVIDENCE_BYTES} bytes"));
        }
        let set = |registers: &[u16], what: &str| {
            let set: BTreeSet<u16> = registers.iter().copied().collect();
            if set.len() == registers.len() { Ok(set) } else { Err(format!("declared contract repeats a register in {what}")) }
        };
        let (reads, writes, must) = (set(&self.reads, "reads")?, set(&self.writes, "writes")?, set(&self.must_write, "must_write")?);
        if !must.is_subset(&writes) {
            return Err("declared contract must_write names a register outside writes".into());
        }
        if let Some(op) = self.allocator {
            if let Allocation::AlignedOut { status_bits, .. } = op && !(1..=64).contains(&status_bits) {
                return Err("invalid allocation status width".into());
            }
            let (inputs, output) = op.ports();
            if self.noreturn || inputs.into_iter().flatten().any(|r| !reads.contains(&r))
                || output.is_some_and(|r| !must.contains(&r)) {
                return Err("allocator operands must be declared reads and result must be written on every return".into());
            }
        }
        if self.noreturn && !(writes.is_empty() && self.returns.is_empty()) {
            return Err("a declared contract that never returns writes no register at a return".into());
        }
        let mut bounded = BTreeSet::new();
        for bound in &self.returns {
            if !must.contains(&bound.register) || !bounded.insert(bound.register) {
                return Err(format!("declared return bound on register {}: one bound, on a must_write register", bound.register));
            }
            match (bound.max, bound.remainder_by) {
                (Some(_), None) => {}
                (None, Some(divisor)) if reads.contains(&divisor) => {}
                (None, Some(divisor)) => return Err(format!("declared remainder by register {divisor}, which is not in reads")),
                (None, None) | (Some(_), Some(_)) => return Err("declared return bound needs exactly one of max and remainder_by".into()),
            }
        }
        for memory in [&self.memory_reads, &self.memory_writes] {
            let DeclaredMemory::Ranges(ranges) = memory else { continue };
            if ranges.is_empty() || ranges.len() > MAX_DECLARED_RANGES {
                return Err(format!("declared memory names 1 to {MAX_DECLARED_RANGES} ranges; use \"none\" for no access"));
            }
            for range in ranges {
                let (register, length) = match *range {
                    DeclaredRange::Relative(RelativeRange { register, start, end }) => (Some(register), end.checked_sub(start).and_then(|n| u64::try_from(n).ok())),
                    DeclaredRange::Walk(DeclaredWalk { walk }) => (Some(walk), Some(1)),
                    DeclaredRange::Absolute(ByteRange { start, end }) => {
                        manifest.memory_address(start)?;
                        manifest.memory_address(end.saturating_sub(1))?;
                        (None, end.checked_sub(start))
                    }
                };
                if !length.is_some_and(|bytes| (1..=MAX_DECLARED_RANGE_BYTES).contains(&bytes)) {
                    return Err(format!("declared range {range:?} is not 1 to {MAX_DECLARED_RANGE_BYTES} bytes"));
                }
                if register.is_some_and(|register| !reads.contains(&register)) {
                    return Err(format!("declared range {range:?} is from a register that is not in reads"));
                }
            }
        }
        Ok(())
    }

    /// The body this contract declares, for a machine whose addresses are
    /// `pointer` wide and whose registers are as wide as `width` says. It
    /// reads each register of `reads`, touches each declared range with one
    /// byte access somewhere in it, may or does give each written register
    /// a value the model leaves open (`havoc`, never a host input), and
    /// returns, or with `noreturn` stops there for good.
    pub fn model(&self, pointer: Width, width: &dyn Fn(RegId) -> Option<Width>) -> Result<Function, String> {
        self.model_with_pop(pointer, width, None)
    }

    /// Model the declaration with the stack effect of an ABI machine return.
    /// The return target itself is the call's structural IR continuation.
    pub fn model_for_abi(&self, abi: &arch_common::Abi<'_>, width: &dyn Fn(RegId) -> Option<Width>) -> Result<Function, String> {
        if let Some(op) = self.allocator.filter(|op| op.exclusive()) {
            let mut out = if let Allocation::AlignedOut { slot, .. } = op { Some(slot) } else { None };
            let home = i64::from(abi.call_return_stack_adjust);
            let allowed = |memory: &DeclaredMemory, out: &mut Option<u16>| match memory {
                DeclaredMemory::None => true,
                DeclaredMemory::Unknown => false,
                DeclaredMemory::Ranges(ranges) => ranges.iter().all(|range| {
                    let DeclaredRange::Relative(r) = range else { return false };
                    if Some(r.register) == *out && r.start == 0 && r.end == i64::from(abi.pointer_width.bits() / 8) {
                        *out = None;
                        true
                    } else {
                        r.register == abi.stack_pointer.0 && r.start >= home && r.end <= home + i64::from(abi.call_stack_home)
                    }
                }),
            };
            if !allowed(&self.memory_reads, &mut None) || !allowed(&self.memory_writes, &mut out) || out.is_some()
                || self.noreturn || op.ports().1.is_none_or(|r| !self.must_write.contains(&r) || !self.writes.contains(&r))
                || op.ports().0.into_iter().flatten().any(|r| !self.reads.contains(&r) || !abi.args.contains(&RegId(r)))
            {
                return Err(format!("exclusive allocation at {} requires complete ports and only ABI home/out-cell accesses", self.address));
            }
        }
        let pop = (abi.call_return_stack_adjust != 0 && !self.noreturn)
            .then_some((abi.stack_pointer, abi.call_return_stack_adjust));
        if pop.is_some_and(|(sp, _)| self.writes.contains(&sp.0)) {
            return Err(format!("declared contract at {} cannot clobber the ABI's return stack pointer", self.address));
        }
        self.model_with_pop(abi.pointer_width, width, pop)
    }

    fn model_with_pop(
        &self, pointer: Width, width: &dyn Fn(RegId) -> Option<Width>, pop: Option<(RegId, u16)>,
    ) -> Result<Function, String> {
        let wide = |register: u16| width(RegId(register)).map(Width::bits)
            .ok_or_else(|| format!("declared contract at {} names unknown register {register}", self.address));
        let address_bits = pointer.bits();
        let based = |register: u16| match wide(register) {
            Ok(bits) if bits == address_bits => Ok(()),
            Ok(_) => Err(format!("declared contract at {}: register {register} is not address-wide", self.address)),
            Err(error) => Err(error),
        };
        if let Some(op) = self.allocator {
            let (inputs, output) = op.ports();
            for r in inputs.into_iter().flatten() { based(r)?; }
            if let Allocation::AlignedOut { status, status_bits, .. } = op {
                if !(1..=wide(status)?.min(64)).contains(&status_bits) {
                    return Err(format!("declared contract at {}: invalid allocation status width", self.address));
                }
            } else if let Some(r) = output { based(r)?; }
        }
        let mut body = Body { text: "fn @declared() -> () {\nentry:\n".into(), values: 0 };
        for &register in &self.reads {
            let bits = wide(register)?;
            body.line(format_args!("%r{register}: bv{bits} = read_reg[{register}, bv{bits}]"));
        }
        let mut walks = Vec::new();
        for (memory, write) in [(&self.memory_reads, false), (&self.memory_writes, true)] {
            match memory {
                DeclaredMemory::None => {}
                DeclaredMemory::Unknown => {
                    let anywhere = body.any(address_bits);
                    body.access(&anywhere, write);
                }
                DeclaredMemory::Ranges(ranges) => for range in ranges {
                    match *range {
                        DeclaredRange::Relative(RelativeRange { register, start, end }) => {
                            based(register)?;
                            let first = body.value();
                            let offset = start as u64 & (u64::MAX >> (64 - address_bits.min(64)));
                            body.line(format_args!("{first}: bv{address_bits} = add %r{register}, {offset}:bv{address_bits}"));
                            let at = body.within(&first, end.abs_diff(start), address_bits);
                            body.access(&at, write);
                        }
                        DeclaredRange::Absolute(ByteRange { start, end }) => {
                            let at = body.within(&format!("{start}:bv{address_bits}"), end - start, address_bits);
                            body.access(&at, write);
                        }
                        DeclaredRange::Walk(DeclaredWalk { walk }) => {
                            based(walk)?;
                            walks.push((walk, write));
                        }
                    }
                },
            }
        }
        for (n, (register, write)) in walks.into_iter().enumerate() {
            body.line(format_args!("jump walk{n}(%r{register})"));
            body.label(format_args!("walk{n}(%w{n}: bv{address_bits})"));
            body.access(&format!("%w{n}"), write);
            let (next, more) = (body.value(), body.any(1));
            body.line(format_args!("{next}: bv{address_bits} = add %w{n}, 1:bv{address_bits}"));
            body.line(format_args!("br_if {more}, walk{n}({next}), walked{n}"));
            body.label(format_args!("walked{n}"));
        }
        for (n, &register) in self.writes.iter().filter(|register| !self.must_write.contains(register)).enumerate() {
            let bits = wide(register)?;
            let written = body.any(1);
            body.line(format_args!("br_if {written}, set{n}, kept{n}"));
            body.label(format_args!("set{n}"));
            let value = body.any(bits);
            body.line(format_args!("write_reg[{register}, bv{bits}] {value}"));
            body.line(format_args!("jump kept{n}"));
            body.label(format_args!("kept{n}"));
        }
        for &register in &self.must_write {
            let bits = wide(register)?;
            // A bound is drawn at no more than 64 bits, the width of `max`,
            // and widened to the register: below 2^64 either way.
            let narrow = bits.min(64);
            let mask = u64::MAX >> (64 - narrow);
            let value = match self.returns.iter().find(|bound| bound.register == register) {
                // At most zero is zero.
                Some(&DeclaredReturn { max: Some(0), .. }) => format!("0:bv{bits}"),
                Some(&DeclaredReturn { max: Some(max), .. }) if max < mask || bits > 64 => {
                    let value = if max < mask {
                        let (any, value) = (body.any(narrow), body.value());
                        body.line(format_args!("{value}: bv{narrow} = urem {any}, {}:bv{narrow}", max + 1));
                        value
                    } else {
                        body.any(narrow)
                    };
                    if bits > 64 {
                        let widened = body.value();
                        body.line(format_args!("{widened}: bv{bits} = zext[bv{bits}] {value}"));
                        widened
                    } else {
                        value
                    }
                }
                Some(&DeclaredReturn { remainder_by: Some(divisor), .. }) => {
                    if wide(divisor)? != bits {
                        return Err(format!("declared contract at {}: registers {register} and {divisor} differ in width", self.address));
                    }
                    let (any, value) = (body.any(bits), body.value());
                    body.line(format_args!("{value}: bv{bits} = urem {any}, %r{divisor}"));
                    value
                }
                Some(_) | None => body.any(bits),
            };
            body.line(format_args!("write_reg[{register}, bv{bits}] {value}"));
        }
        if let Some((sp, adjust)) = pop {
            // The machine return's pop, without its read of the return
            // address: that slot holds only what the call itself pushed, so no
            // fact about the caller's memory rests on the read. (Modeled as a
            // read through the entry stack pointer, it would leave every
            // caller's reads unknown, as a callee access no rebase places.)
            based(sp.0)?;
            let (old, next) = (body.value(), body.value());
            body.line(format_args!("{old}: bv{address_bits} = read_reg[{}, bv{address_bits}]", sp.0));
            body.line(format_args!("{next}: bv{address_bits} = add {old}, {adjust}:bv{address_bits}"));
            body.line(format_args!("write_reg[{}, bv{address_bits}] {next}", sp.0));
        }
        // Stopping for good is a block that only jumps to itself: control
        // never leaves it, and nothing else happens there.
        body.text.push_str(if self.noreturn { "    jump halt\nhalt:\n    jump halt\n}\n" } else { "    ret\n}\n" });
        let function = ir_core::text::parse(&body.text).map_err(|error| format!("declared contract at {}: {error}", self.address))?;
        ir_core::verify::verify(&function).map_err(|error| format!("declared contract at {}: {error}", self.address))?;
        Ok(function)
    }
}

/// The text of a declared body under construction.
struct Body {
    text: String,
    values: u32,
}

impl Body {
    fn line(&mut self, line: std::fmt::Arguments<'_>) {
        writeln!(self.text, "    {line}").expect("writing to a string");
    }

    fn label(&mut self, label: std::fmt::Arguments<'_>) {
        writeln!(self.text, "{label}:").expect("writing to a string");
    }

    fn value(&mut self) -> String {
        self.values += 1;
        format!("%v{}", self.values)
    }

    /// A value the model leaves open: nothing is known of it, and nothing
    /// is read to get it.
    fn any(&mut self, bits: u16) -> String {
        let value = self.value();
        self.line(format_args!("{value}: bv{bits} = havoc[bv{bits}]"));
        value
    }

    /// Some address of the `bytes` bytes from `first` on: `first` for one
    /// byte, else `first` plus a value the model leaves open below `bytes`,
    /// so the effect analysis places the access as one bounded range.
    fn within(&mut self, first: &str, bytes: u64, bits: u16) -> String {
        if bytes == 1 {
            return first.to_owned();
        }
        let (any, index, at) = (self.any(bits), self.value(), self.value());
        self.line(format_args!("{index}: bv{bits} = urem {any}, {bytes}:bv{bits}"));
        self.line(format_args!("{at}: bv{bits} = add {first}, {index}"));
        at
    }

    /// One byte read at `address`, or written there with an unknown value.
    fn access(&mut self, address: &str, write: bool) {
        if write {
            let byte = self.any(8);
            self.line(format_args!("write_mem[bv8, le, align=1] {address}, {byte}"));
        } else {
            let byte = self.value();
            self.line(format_args!("{byte}: bv8 = read_mem[bv8, le, align=1] {address}"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::{Op, Operand};

    /// The operation that defines what the body writes to `register`.
    fn written(body: &Function, register: u16) -> Op {
        let insts: Vec<_> = body.blocks.iter().flat_map(|b| &b.insts).collect();
        let Some(Operand::Value(value)) = insts.iter().find(|i| matches!(i.op, Op::WriteReg(r, _) if r.0 == register)).map(|i| &i.args[0])
            else { panic!("no write of r{register}") };
        insts.iter().find(|i| i.results.iter().any(|r| r.id == *value)).expect("defined value").op.clone()
    }

    /// A bound on a register wider than 64 bits is drawn at 64 and widened:
    /// `u64::MAX` is a bound there, not the whole register.
    #[test]
    fn a_bound_on_a_wide_register_is_kept() -> Result<(), String> {
        for (max, reduced) in [(u64::MAX, false), (1000, true)] {
            let contract = CalleeContract {
                allocator: None,
                address: Pc(0, 0x1000), evidence: "test".into(), reads: vec![], writes: vec![0], must_write: vec![0],
                memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::None,
                returns: vec![DeclaredReturn { register: 0, max: Some(max), remainder_by: None }], noreturn: false,
            };
            let wide = Width::new(128).expect("a register width");
            let body = contract.model(Width::B64, &|_| Some(wide))?;
            assert_eq!(written(&body, 0), Op::ZExt(wide), "max {max}");
            let urem = body.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.op, Op::Binary(ir_core::ast::Binary::URem)));
            assert_eq!(urem.count(), usize::from(reduced), "max {max}");
        }
        Ok(())
    }
}
