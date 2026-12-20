//! Human-readable machine contract scalars; never truncate an address or guess an ABI.
use arch_common::Lifter;
use ir_core::ast::RegId;
use serde::{Deserialize, Deserializer, Serialize, de::Error};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

#[derive(Deserialize)]
#[serde(untagged)]
enum Number {
    Integer(u64),
    String(String),
}
#[derive(Deserialize, Serialize)]
#[serde(untagged)]
pub(super) enum Entry {
    Address(u64),
    Text(String),
}

impl Entry {
    pub(super) fn address(&self) -> Result<u64, String> {
        match self {
            Self::Address(n) => Ok(*n),
            Self::Text(s) => integer(s),
        }
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Offset { Unsigned(u64), Signed(i64), Text(String) }

pub(super) fn optional_offset<'de, D: Deserializer<'de>>(d: D) -> Result<Option<i128>, D::Error> {
    let value = match Offset::deserialize(d)? {
        Offset::Unsigned(n) => i128::from(n),
        Offset::Signed(n) => i128::from(n),
        Offset::Text(s) => {
            let (sign, digits) = s.strip_prefix('-').map_or((1, s.as_str()), |n| (-1, n));
            let value = i128::from(integer(digits).map_err(D::Error::custom)?) * sign;
            if value < i128::from(i64::MIN) { return Err(D::Error::custom("negative offset is below i64::MIN")); }
            value
        }
    };
    Ok(Some(value))
}

pub(super) fn optional_scalar<'de, D: Deserializer<'de>>(d: D) -> Result<Option<u64>, D::Error> {
    scalar(d).map(Some)
}

fn integer(s: &str) -> Result<u64, String> {
    if let Some(hex) = s.strip_prefix("0x") {
        u64::from_str_radix(hex, 16)
    } else {
        s.parse()
    }
    .map_err(|_| format!("invalid unsigned integer {s:?}"))
}
impl Number {
    fn get(self) -> Result<u64, String> {
        match self {
            Self::Integer(n) => Ok(n),
            Self::String(s) => integer(&s),
        }
    }
}
pub(super) fn scalar<'de, D: Deserializer<'de>>(d: D) -> Result<u64, D::Error> {
    Number::deserialize(d)?.get().map_err(D::Error::custom)
}
pub(super) fn numbers<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u64>, D::Error> {
    Vec::<Number>::deserialize(d)?
        .into_iter()
        .map(|n| n.get().map_err(D::Error::custom))
        .collect()
}
pub(super) fn addresses<'de, D: Deserializer<'de>>(d: D) -> Result<BTreeSet<u64>, D::Error> {
    Ok(numbers(d)?.into_iter().collect())
}
pub(super) fn optional_numbers<'de, D: Deserializer<'de>>(
    d: D,
) -> Result<Option<Vec<u64>>, D::Error> {
    numbers(d).map(Some)
}
pub(super) fn bodies<'de, D: Deserializer<'de>>(d: D) -> Result<BTreeMap<u64, PathBuf>, D::Error> {
    let mut result = BTreeMap::new();
    for (s, path) in BTreeMap::<String, PathBuf>::deserialize(d)? {
        if result
            .insert(integer(&s).map_err(D::Error::custom)?, path)
            .is_some()
        {
            return Err(D::Error::custom("duplicate body address"));
        }
    }
    Ok(result)
}
pub(super) fn registers<'de, D: Deserializer<'de>>(
    d: D,
) -> Result<BTreeMap<String, u64>, D::Error> {
    BTreeMap::<String, Number>::deserialize(d)?
        .into_iter()
        .map(|(k, n)| Ok((k, n.get().map_err(D::Error::custom)?)))
        .collect()
}
#[derive(Clone, Copy, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Abi {
    O32,
    Aapcs,
    Sysv,
    Win64,
}
impl Abi {
    pub(crate) fn frame(self) -> &'static arch_common::Abi<'static> {
        match self {
            Self::O32 => &arch_common::abi::O32,
            Self::Aapcs => &arch_common::abi::AAPCS,
            Self::Sysv => &arch_common::abi::SYSV,
            Self::Win64 => &arch_common::abi::WIN64,
        }
    }

    pub(crate) fn lifter(self) -> &'static dyn Lifter {
        match self {
            Self::O32 => &arch_mips::Vr4300,
            Self::Aapcs => &arch_gba::Gba,
            Self::Sysv | Self::Win64 => &arch_x86::X86,
        }
    }
}
#[derive(Deserialize, Serialize)]
#[serde(untagged)]
pub(super) enum Register {
    Id(u16),
    Name(String),
}

pub(super) fn optional_register<'de, D: Deserializer<'de>>(d: D) -> Result<Option<Register>, D::Error> {
    Register::deserialize(d).map(Some)
}
impl Register {
    pub(super) fn resolve(&self, abi: Option<Abi>) -> Result<u16, String> {
        match self {
            Self::Id(id) => Ok(*id),
            Self::Name(s) => register(s, abi),
        }
    }
}
pub(super) fn register(name: &str, abi: Option<Abi>) -> Result<u16, String> {
    if let Ok(id) = name.parse() {
        return Ok(id);
    }
    let lifter = abi.ok_or_else(|| format!("register {name:?} requires an ABI"))?.lifter();
    (0..=u16::from(u8::MAX))
        .filter_map(|id| lifter.register(RegId(id)))
        .find(|r| r.name.trim_start_matches('$') == name.trim_start_matches('$'))
        .map(|r| r.id.0)
        .ok_or_else(|| format!("unknown ABI register {name:?}"))
}
