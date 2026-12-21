use super::{Base, BodyTag, ByteSpan, Key};
use ir_core::{
    ast::{Bits, Endian, RegId, Term, Width},
    verified::OwnedVerifiedFunction,
};
use std::{collections::BTreeMap, num::NonZeroU64, sync::Arc};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Moment {
    Entry,
    Exit,
}
#[derive(Clone, Debug)]
pub enum ValueSource {
    Register {
        when: Moment,
        reg: RegId,
    },
    Bytes {
        when: Moment,
        range: ByteSpan,
        endian: Endian,
    },
    Parameter(u32),
    Constant(Bits),
}
#[derive(Clone, Debug)]
pub struct Predicate {
    body: Arc<OwnedVerifiedFunction>,
    arguments: Box<[ValueSource]>,
}
impl Predicate {
    pub fn body(&self) -> &OwnedVerifiedFunction {
        &self.body
    }
    pub fn arguments(&self) -> &[ValueSource] {
        &self.arguments
    }
    pub fn check(
        body: Arc<OwnedVerifiedFunction>,
        arguments: Box<[ValueSource]>,
        at: Moment,
        registers: &BTreeMap<RegId, Width>,
        params: &[Width],
    ) -> Result<Self, String> {
        Self::check_mapped(body, arguments, at, registers, params, &[])
    }
    /// Re-validate an already-constructed predicate against a target contract's
    /// registers, parameters, and readable mapped byte spans.
    pub fn validate_against(
        &self,
        at: Moment,
        registers: &BTreeMap<RegId, Width>,
        params: &[Width],
        mapped: &[ByteSpan],
    ) -> Result<(), String> {
        let f = self.body.function();
        if f.returns != [Width::B1] || f.params.len() != self.arguments.len() {
            return Err("predicate signature".into());
        }
        for (binding, value) in f.params.iter().zip(&self.arguments) {
            let width = match value {
                ValueSource::Register {
                    when: Moment::Exit, ..
                }
                | ValueSource::Bytes {
                    when: Moment::Exit, ..
                } if at == Moment::Entry => return Err("exit value in entry predicate".into()),
                ValueSource::Register { reg, .. } => registers.get(reg).copied(),
                ValueSource::Bytes { range, .. } => {
                    let contains = |outer: &ByteSpan| {
                        let position = |s: &ByteSpan| match s.base {
                            Base::Absolute(a) => {
                                Some(i128::from(a.checked_add_signed(s.displacement)?))
                            }
                            Base::EntryReg(_) | Base::EntrySp => {
                                (s.base == range.base).then_some(i128::from(s.displacement))
                            }
                        };
                        if matches!(outer.base, Base::Absolute(_))
                            != matches!(range.base, Base::Absolute(_))
                        {
                            return false;
                        }
                        let (Some(a), Some(b)) = (position(outer), position(range)) else {
                            return false;
                        };
                        let end = a + i128::from(outer.len.get());
                        a <= b
                            && b + i128::from(range.len.get()) <= end
                            && (!matches!(outer.base, Base::Absolute(_)) || end <= 1i128 << 64)
                    };
                    if !mapped.iter().any(contains) {
                        return Err("unavailable snapshot bytes".into());
                    }
                    if let Base::EntryReg(reg) = range.base
                        && !registers.contains_key(&reg)
                    {
                        return Err("unknown byte base".into());
                    }
                    range
                        .len
                        .get()
                        .checked_mul(8)
                        .and_then(|n| u16::try_from(n).ok())
                        .and_then(Width::new)
                }
                ValueSource::Parameter(i) => params.get(*i as usize).copied(),
                ValueSource::Constant(v) => Some(v.width()),
            };
            if width != Some(binding.width) {
                return Err("missing or wrong-width predicate argument".into());
            }
        }
        Ok(())
    }
    /// `mapped` lists raw, readable snapshot intervals, never device ranges.
    /// Dynamic bases need an explicit matching range in the entry contract.
    pub fn check_mapped(
        body: Arc<OwnedVerifiedFunction>,
        arguments: Box<[ValueSource]>,
        at: Moment,
        registers: &BTreeMap<RegId, Width>,
        params: &[Width],
        mapped: &[ByteSpan],
    ) -> Result<Self, String> {
        let candidate = Self { body, arguments };
        candidate.validate_against(at, registers, params, mapped)?;
        let f = candidate.body.function();
        let mut incoming = vec![0usize; f.blocks.len()];
        for block in &f.blocks {
            if block.insts.iter().any(|i| !i.op.is_total_pure())
                || !matches!(
                    block.term,
                    Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_)
                )
            {
                return Err("predicate must be pure and total".into());
            }
            for edge in block.term.edges() {
                incoming[edge.block.0 as usize] += 1;
            }
        }
        let mut ready: Vec<_> = (0..incoming.len()).filter(|&i| incoming[i] == 0).collect();
        while let Some(i) = ready.pop() {
            for edge in f.blocks[i].term.edges() {
                let to = edge.block.0 as usize;
                incoming[to] -= 1;
                if incoming[to] == 0 {
                    ready.push(to);
                }
            }
        }
        if incoming.iter().any(|&n| n != 0) {
            return Err("cyclic predicate".into());
        }
        Ok(candidate)
    }
}
#[derive(Clone, Debug)]
pub enum Requirement {
    Predicate(Predicate),
    Mapped {
        range: ByteSpan,
        write: bool,
    },
    Aligned {
        base: Base,
        alignment: NonZeroU64,
    },
    NonWrapping(ByteSpan),
    Disjoint(ByteSpan, ByteSpan),
    StackCongruent,
    ValidReturnToken,
    Immutable {
        range: ByteSpan,
        content: Key<BodyTag>,
    },
}
#[derive(Clone, Debug, Default)]
pub struct Precondition {
    pub conjuncts: Box<[Requirement]>,
}
