//! Named frontiers for inspection; positional fields on the V26 wire.
use crate::{BudgetKind, Completeness, PublishedSummary, IndirectRecord, Pc, SiteKind};
use ir_analysis::codeptr::flow::{At, Base, Blocker};
use serde::{Deserialize, Serialize};

/// Retain the first frontiers in deterministic inventory order.
pub(crate) const MAX_PER_FUNCTION: usize = 1024;

/// Structured frontier receiver kind preserving lossless V31 round-tripping
/// for noncanonical or historical wire strings via [`Self::Raw`].
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum LossReceiver {
    Entry(u16),
    Result { block: u32, reg: u16 },
    Load { block: u32, index: usize },
    Static(u64),
    Null,
    Raw(String),
}

/// Ordered identically to the V31 wire labels (`"absent" < "entry" < "load" < "null" < "result" < "static"`).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ReceiverKind {
    Absent,
    Entry,
    Load,
    Null,
    Result,
    Static,
}

impl ReceiverKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Absent => "absent",
            Self::Entry => "entry",
            Self::Load => "load",
            Self::Null => "null",
            Self::Result => "result",
            Self::Static => "static",
        }
    }
}

impl std::fmt::Display for ReceiverKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl LossReceiver {
    pub fn kind(&self) -> ReceiverKind {
        match self {
            Self::Static(0) | Self::Null => ReceiverKind::Null,
            Self::Entry(_) => ReceiverKind::Entry,
            Self::Result { .. } => ReceiverKind::Result,
            Self::Load { .. } => ReceiverKind::Load,
            Self::Static(_) => ReceiverKind::Static,
            Self::Raw(s) => match s.as_str() {
                "static:0x0" | "null" => ReceiverKind::Null,
                s if s.starts_with("entry:") => ReceiverKind::Entry,
                s if s.starts_with("result:") => ReceiverKind::Result,
                s if s.starts_with("load:") => ReceiverKind::Load,
                s if s.starts_with("static:") => ReceiverKind::Static,
                _ => ReceiverKind::Absent,
            },
        }
    }

    pub fn parse_lossless(s: &str) -> Self {
        if s == "null" {
            return Self::Null;
        }
        if let Some(rest) = s.strip_prefix("entry:r")
            && let Ok(reg) = rest.parse::<u16>()
        {
            let parsed = Self::Entry(reg);
            if parsed.to_string() == s {
                return parsed;
            }
        }
        if let Some(rest) = s.strip_prefix("result:bb")
            && let Some((block, reg)) = rest.split_once(":r")
            && let (Ok(block), Ok(reg)) = (block.parse::<u32>(), reg.parse::<u16>())
        {
            let parsed = Self::Result { block, reg };
            if parsed.to_string() == s {
                return parsed;
            }
        }
        if let Some(rest) = s.strip_prefix("load:bb")
            && let Some((block, index)) = rest.split_once(':')
            && let (Ok(block), Ok(index)) = (block.parse::<u32>(), index.parse::<usize>())
        {
            let parsed = Self::Load { block, index };
            if parsed.to_string() == s {
                return parsed;
            }
        }
        if let Some(rest) = s.strip_prefix("static:0x")
            && let Ok(cell) = u64::from_str_radix(rest, 16)
        {
            let parsed = Self::Static(cell);
            if parsed.to_string() == s {
                return parsed;
            }
        }
        Self::Raw(s.to_owned())
    }
}

impl std::fmt::Display for LossReceiver {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Entry(r) => write!(f, "entry:r{r}"),
            Self::Result { block, reg } => write!(f, "result:bb{block}:r{reg}"),
            Self::Load { block, index } => write!(f, "load:bb{block}:{index}"),
            Self::Static(cell) => write!(f, "static:{cell:#x}"),
            Self::Null => f.write_str("null"),
            Self::Raw(s) => f.write_str(s),
        }
    }
}

impl std::str::FromStr for LossReceiver {
    type Err = std::convert::Infallible;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Self::parse_lossless(s))
    }
}

impl Serialize for LossReceiver {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for LossReceiver {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let text = String::deserialize(d)?;
        Ok(Self::parse_lossless(&text))
    }
}

// Declare the inspection schema and compact row in one place. The archive
// carries no nested JSON text and the query path never reparses a frontier.
macro_rules! frontier {
    ($( $(#[$attr:meta])* $field:ident: $ty:ty, )*) => {
        #[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
        #[serde(deny_unknown_fields)]
        pub struct FlowLoss { $( $(#[$attr])* pub $field: $ty, )* }

        pub(super) fn serialize<S: serde::Serializer>(losses: &[FlowLoss], s: S) -> Result<S::Ok, S::Error> {
            s.collect_seq(losses.iter().map(|l| ($(&l.$field,)*)))
        }

        pub(super) fn deserialize<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<FlowLoss>, D::Error> {
            use serde::de::{Error, SeqAccess, Visitor};
            struct Losses;
            impl<'de> Visitor<'de> for Losses {
                type Value = Vec<FlowLoss>;
                fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { out.write_str("bounded flow frontiers") }
                fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                    let mut losses = Vec::new();
                    while let Some(($($field,)*)) = seq.next_element()? {
                        if losses.len() == MAX_PER_FUNCTION { return Err(A::Error::custom("too many flow frontiers")); }
                        losses.push(FlowLoss { $($field,)* });
                    }
                    Ok(losses)
                }
            }
            d.deserialize_seq(Losses)
        }
    }
}

frontier! {
    source: Option<Pc>,
    block: Option<u32>,
    kind: SiteKind,
    blocker: Blocker,
    owner: Pc,
    at_block: Option<u32>,
    instruction: Option<usize>,
    receiver: Option<LossReceiver>,
    field: Option<i64>,
    publications: usize,
    coordinate: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    callee: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    store: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stack_interval: Option<(i64, i64)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    budget: Option<BudgetKind>,
}

/// Require an unambiguous one-to-one subsequence of the open inventory.
/// Source-only folded sites have no block; their PC remains part of the key.
pub(super) fn valid_inventory(row: &PublishedSummary) -> bool {
    if row.joined().flow_losses.is_empty() { return true; }
    if row.joined().flow_losses.len() > MAX_PER_FUNCTION { return false; }
    let mut keys = std::collections::BTreeMap::new();
    for (index, loss) in row.joined().flow_losses.iter().enumerate() {
        if !loss.valid(row) || keys.insert((loss.source, loss.block, loss.kind), index).is_some() { return false; }
    }
    let mut next = 0;
    for site in row.joined().indirect_sites.iter().flatten() {
        if let Some(&index) = keys.get(&(site.source, site.block, site.kind)) {
            if index != next || site.completeness != Completeness::Open { return false; }
            next += 1;
        }
    }
    next == row.joined().flow_losses.len()
}

impl FlowLoss {
    pub(crate) fn new(row: &IndirectRecord, owner: Pc, blocker: Blocker) -> Self {
        Self { source: row.source, block: row.block, kind: row.kind, owner, blocker,
            callee: None, store: None, stack_interval: None, budget: None,
            at_block: row.block, instruction: None, receiver: None, field: None, publications: 0, coordinate: row.location }
    }

    pub(crate) fn limited(row: &IndirectRecord, owner: Pc, tag: BudgetKind) -> Self {
        let mut loss = Self::new(row, owner, Blocker::BudgetExhausted);
        loss.budget = Some(tag);
        loss
    }

    pub(crate) fn point(&mut self, at: At, base: Option<Base>) {
        self.at_block = Some(at.block.0);
        self.instruction = (at.index != usize::MAX).then_some(at.index);
        self.receiver = base.map(|base| match base {
            Base::Entry(r) => LossReceiver::Entry(r.0),
            Base::Result(b, r) => LossReceiver::Result { block: b.0, reg: r.0 },
            Base::Load(p) => LossReceiver::Load { block: p.block.0, index: p.index },
            Base::Static(cell) => LossReceiver::Static(cell),
        });
    }

    fn valid(&self, row: &PublishedSummary) -> bool {
        (self.blocker == Blocker::BudgetExhausted) == self.budget.is_some()
            && (self.instruction.is_none() || self.at_block.is_some())
            && (self.owner != row.entry || self.within(row))
            && self.stack_interval.is_none_or(|(lo, hi)| lo < hi)
    }

    pub(super) fn within(&self, owner: &PublishedSummary) -> bool {
        self.at_block.is_none_or(|b| b < owner.blocks) && self.instruction.is_none_or(|i| i < owner.ops as usize)
    }

    fn matches(&self, row: &IndirectRecord) -> bool {
        (self.source, self.block, self.kind) == (row.source, row.block, row.kind)
    }

    pub fn for_site<'a>(row: &IndirectRecord, losses: &'a [Self]) -> Option<&'a Self> {
        losses.iter().find(|loss| loss.matches(row))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receiver_codec_preserves_static_zero_vs_null_order_and_raw_strings() {
        for (raw, expected, kind) in [
            ("entry:r3", LossReceiver::Entry(3), ReceiverKind::Entry),
            ("result:bb2:r7", LossReceiver::Result { block: 2, reg: 7 }, ReceiverKind::Result),
            ("load:bb4:12", LossReceiver::Load { block: 4, index: 12 }, ReceiverKind::Load),
            ("static:0x0", LossReceiver::Static(0), ReceiverKind::Null),
            ("static:0x1040", LossReceiver::Static(0x1040), ReceiverKind::Static),
            ("null", LossReceiver::Null, ReceiverKind::Null),
            ("entry:r01", LossReceiver::Raw("entry:r01".into()), ReceiverKind::Entry),
            ("entry:r1\n    fake", LossReceiver::Raw("entry:r1\n    fake".into()), ReceiverKind::Entry),
            ("other:r0", LossReceiver::Raw("other:r0".into()), ReceiverKind::Absent),
        ] {
            let json = serde_json::to_string(raw).expect("encode raw");
            let parsed: LossReceiver = serde_json::from_str(&json).expect("lossless decode");
            assert_eq!(parsed, expected);
            assert_eq!(parsed.kind(), kind);
            assert_eq!(serde_json::to_string(&parsed).expect("serialize"), json);
        }
        assert_ne!(LossReceiver::Static(0), LossReceiver::Null);
        let ordered = [
            ReceiverKind::Absent,
            ReceiverKind::Entry,
            ReceiverKind::Load,
            ReceiverKind::Null,
            ReceiverKind::Result,
            ReceiverKind::Static,
        ];
        assert!(ordered.windows(2).all(|w| w[0] < w[1] && w[0].as_str() < w[1].as_str()));
    }
}
