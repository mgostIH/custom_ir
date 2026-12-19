//! Bounds on physical byte effects. These are not an executable store language.
use ir_core::{ast::RegId, provenance::Address};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, num::NonZeroU64};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub enum Base {
    Absolute(u64),
    EntryReg(RegId),
    EntrySp,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ByteSpan {
    pub base: Base,
    pub displacement: i64,
    pub len: NonZeroU64,
}

impl ByteSpan {
    pub fn absolute(start: u64, len: u64) -> Result<Self, String> {
        let len = NonZeroU64::new(len).ok_or("empty byte span")?;
        start
            .checked_add(len.get() - 1)
            .ok_or("wrapping byte span")?;
        Ok(Self {
            base: Base::Absolute(start),
            displacement: 0,
            len,
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ByteFootprint {
    Empty,
    Bounded(Box<[ByteSpan]>),
    All,
}
impl ByteFootprint {
    pub fn bounded(mut spans: Vec<ByteSpan>) -> Result<Self, String> {
        for span in &mut spans {
            if let Base::Absolute(base) = span.base {
                *span = ByteSpan::absolute(
                    base.checked_add_signed(span.displacement)
                        .ok_or("invalid absolute displacement")?,
                    span.len.get(),
                )?;
            }
        }
        spans.sort_unstable();
        spans.dedup();
        Ok(if spans.is_empty() {
            Self::Empty
        } else {
            Self::Bounded(spans.into())
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum WriteEffect {
    Preserve,
    MayWrite(ByteFootprint),
}
impl From<ByteFootprint> for WriteEffect {
    fn from(bound: ByteFootprint) -> Self {
        if bound == ByteFootprint::Empty {
            Self::Preserve
        } else {
            Self::MayWrite(bound)
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum RegisterEffect {
    Preserve,
    Defined,
    Unknown,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegisterEffects {
    pub entries: BTreeMap<RegId, RegisterEffect>,
}
impl RegisterEffects {
    pub fn effect(&self, reg: RegId) -> RegisterEffect {
        self.entries
            .get(&reg)
            .copied()
            .unwrap_or(RegisterEffect::Unknown)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum EscapeEffect {
    None,
    MayCapture,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum LifetimeEffect {
    PreservesGeneration,
    MayRetire,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ControlEffect {
    Closed(Box<[Address]>),
    Open,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Effects {
    pub reads: ByteFootprint,
    pub writes: WriteEffect,
    pub registers: RegisterEffects,
    pub escape: EscapeEffect,
    pub lifetime: LifetimeEffect,
    pub control: ControlEffect,
}
impl Effects {
    pub fn validate(&self, executable: bool) -> Result<(), String> {
        let validate = |b: &ByteFootprint| -> Result<(), String> {
            if let ByteFootprint::Bounded(spans) = b
                && ByteFootprint::bounded(spans.to_vec())? != *b
            {
                return Err("noncanonical footprint".into());
            }
            Ok(())
        };
        validate(&self.reads)?;
        if let WriteEffect::MayWrite(b) = &self.writes {
            if *b == ByteFootprint::Empty {
                return Err("empty write bound must be Preserve".into());
            }
            validate(b)?;
        }
        if !executable
            && self
                .registers
                .entries
                .values()
                .any(|e| *e == RegisterEffect::Defined)
        {
            return Err("undefined relation register".into());
        }
        if let ControlEffect::Closed(a) = &self.control
            && !a.is_sorted_by(|l, r| l < r)
        {
            return Err("noncanonical control set".into());
        }
        Ok(())
    }
}
