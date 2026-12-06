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
#[derive(Clone, Copy, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "lowercase")]
pub(super) enum Abi {
    O32,
    Aapcs,
}
impl Abi {
    pub(super) fn frame(self) -> &'static arch_common::Abi<'static> {
        match self {
            Self::O32 => &arch_mips::O32,
            Self::Aapcs => &arch_gba::AAPCS,
        }
    }
}
#[derive(Deserialize, Serialize)]
#[serde(untagged)]
pub(super) enum Register {
    Id(u16),
    Name(String),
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
    let lifter: &dyn Lifter =
        match abi.ok_or_else(|| format!("register {name:?} requires an ABI"))? {
            Abi::O32 => &arch_mips::Vr4300,
            Abi::Aapcs => &arch_gba::Gba,
        };
    (0..=u16::MAX)
        .map_while(|id| lifter.register(RegId(id)))
        .find(|r| r.name.trim_start_matches('$') == name.trim_start_matches('$'))
        .map(|r| r.id.0)
        .ok_or_else(|| format!("unknown ABI register {name:?}"))
}
