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
/// Bytes one bounded range may name: each is a separate access of the body.
pub const MAX_DECLARED_RANGE_BYTES: u64 = 64;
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
    /// Registers that may hold something else when it returns. Every other
    /// register, the stack pointer among them, then holds its entry value.
    pub writes: Vec<u16>,
    /// Those of `writes` given a new value on every path to the return.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub must_write: Vec<u16>,
    pub memory_reads: DeclaredMemory,
    pub memory_writes: DeclaredMemory,
    /// Bounds on what registers of `must_write` hold at the return.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub returns: Vec<DeclaredReturn>,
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
    /// reads each register of `reads`, touches the declared memory a byte at
    /// a time, may or does give each written register a value from outside
    /// the model, and returns.
    pub fn model(&self, pointer: Width, width: &dyn Fn(RegId) -> Option<Width>) -> Result<Function, String> {
        let wide = |register: u16| width(RegId(register)).map(Width::bits)
            .ok_or_else(|| format!("declared contract at {} names unknown register {register}", self.address));
        let address_bits = pointer.bits();
        let based = |register: u16| match wide(register) {
            Ok(bits) if bits == address_bits => Ok(()),
            Ok(_) => Err(format!("declared contract at {}: register {register} is not address-wide", self.address)),
            Err(error) => Err(error),
        };
        let mut body = Body { text: "fn @declared() -> () {\nentry:\n".into(), inputs: 0, values: 0 };
        for &register in &self.reads {
            let bits = wide(register)?;
            body.line(format_args!("%r{register}: bv{bits} = read_reg[{register}, bv{bits}]"));
        }
        let mut walks = Vec::new();
        for (memory, write) in [(&self.memory_reads, false), (&self.memory_writes, true)] {
            match memory {
                DeclaredMemory::None => {}
                DeclaredMemory::Unknown => {
                    let anywhere = body.input(address_bits);
                    body.access(&anywhere, write);
                }
                DeclaredMemory::Ranges(ranges) => for range in ranges {
                    match *range {
                        DeclaredRange::Relative(RelativeRange { register, start, end }) => {
                            based(register)?;
                            for offset in start..end {
                                let at = body.value();
                                let offset = offset as u64 & (u64::MAX >> (64 - address_bits.min(64)));
                                body.line(format_args!("{at}: bv{address_bits} = add %r{register}, {offset}:bv{address_bits}"));
                                body.access(&at, write);
                            }
                        }
                        DeclaredRange::Absolute(ByteRange { start, end }) => for address in start..end {
                            body.access(&format!("{address}:bv{address_bits}"), write);
                        },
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
            let (next, more) = (body.value(), body.input(1));
            body.line(format_args!("{next}: bv{address_bits} = add %w{n}, 1:bv{address_bits}"));
            body.line(format_args!("br_if {more}, walk{n}({next}), walked{n}"));
            body.label(format_args!("walked{n}"));
        }
        for (n, &register) in self.writes.iter().filter(|register| !self.must_write.contains(register)).enumerate() {
            let bits = wide(register)?;
            let written = body.input(1);
            body.line(format_args!("br_if {written}, set{n}, kept{n}"));
            body.label(format_args!("set{n}"));
            let value = body.input(bits);
            body.line(format_args!("write_reg[{register}, bv{bits}] {value}"));
            body.line(format_args!("jump kept{n}"));
            body.label(format_args!("kept{n}"));
        }
        for &register in &self.must_write {
            let bits = wide(register)?;
            let mask = u64::MAX >> (64 - bits.min(64));
            let value = match self.returns.iter().find(|bound| bound.register == register) {
                // At most zero is zero.
                Some(&DeclaredReturn { max: Some(0), .. }) => format!("0:bv{bits}"),
                Some(&DeclaredReturn { max: Some(max), .. }) if max < mask => {
                    let (any, value) = (body.input(bits), body.value());
                    body.line(format_args!("{value}: bv{bits} = urem {any}, {}:bv{bits}", max + 1));
                    value
                }
                Some(&DeclaredReturn { remainder_by: Some(divisor), .. }) => {
                    if wide(divisor)? != bits {
                        return Err(format!("declared contract at {}: registers {register} and {divisor} differ in width", self.address));
                    }
                    let (any, value) = (body.input(bits), body.value());
                    body.line(format_args!("{value}: bv{bits} = urem {any}, %r{divisor}"));
                    value
                }
                Some(_) | None => body.input(bits),
            };
            body.line(format_args!("write_reg[{register}, bv{bits}] {value}"));
        }
        body.text.push_str("    ret\n}\n");
        let function = ir_core::text::parse(&body.text).map_err(|error| format!("declared contract at {}: {error}", self.address))?;
        ir_core::verify::verify(&function).map_err(|error| format!("declared contract at {}: {error}", self.address))?;
        Ok(function)
    }
}

/// The text of a declared body under construction.
struct Body {
    text: String,
    inputs: u32,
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

    /// A value from outside the model: nothing is known of it.
    fn input(&mut self, bits: u16) -> String {
        let value = self.value();
        let id = self.inputs;
        self.line(format_args!("{value}: bv{bits} = read_input[{id}, bv{bits}]"));
        self.inputs += 1;
        value
    }

    /// One byte read at `address`, or written there with an unknown value.
    fn access(&mut self, address: &str, write: bool) {
        if write {
            let byte = self.input(8);
            self.line(format_args!("write_mem[bv8, le, align=1] {address}, {byte}"));
        } else {
            let byte = self.value();
            self.line(format_args!("{byte}: bv8 = read_mem[bv8, le, align=1] {address}"));
        }
    }
}
