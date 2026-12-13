//! Compact archival fields. Queries can still render the named evidence.
use std::fmt;

use ir_analysis::Pc;
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::{Error, IgnoredAny, SeqAccess, Visitor}, ser::{SerializeSeq, SerializeTuple}};

use crate::{CallArgValue, CallSiteArg, DataRef, MAX_CALL_SITE_ARGS, MAX_DATA_REFS};
use crate::{CallEdge, EdgeKind};

pub(super) mod calls {
    use super::*;

    #[derive(Serialize, Deserialize)]
    #[serde(untagged)]
    enum Coordinate<T> { Default(T), Context(u32, T) }

    impl<T> Coordinate<T> {
        fn new(context: u32, default: u32, value: T) -> Self {
            if context == default { Self::Default(value) } else { Self::Context(context, value) }
        }

        fn pair(self, default: u32) -> (u32, T) {
            match self {
                Self::Default(value) => (default, value),
                Self::Context(context, value) => (context, value),
            }
        }
    }

    #[derive(Serialize)]
    #[serde(untagged)]
    enum Kind { Direct(u8), Other(EdgeKind) }

    impl Kind {
        fn new(kind: EdgeKind) -> Self {
            if kind.is_direct() { Self::Direct(u8::from(kind == EdgeKind::DirectExternal)) } else { Self::Other(kind) }
        }

        fn decode<E: Error>(self) -> Result<EdgeKind, E> {
            match self {
                Self::Direct(0) => Ok(EdgeKind::Direct),
                Self::Direct(1) => Ok(EdgeKind::DirectExternal),
                Self::Other(kind) if !kind.is_direct() => Ok(kind),
                Self::Direct(_) | Self::Other(_) => Err(E::custom("invalid compact call-site kind")),
            }
        }
    }

    impl<'de> Deserialize<'de> for Kind {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            use serde::de::IntoDeserializer;

            struct EdgeKindVisitor;
            impl Visitor<'_> for EdgeKindVisitor {
                type Value = Kind;

                fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
                    out.write_str("a compact call-site kind")
                }

                fn visit_u64<E: Error>(self, n: u64) -> Result<Kind, E> {
                    let n = u8::try_from(n).map_err(|_| E::custom("invalid compact call-site kind"))?;
                    Ok(Kind::Direct(n))
                }

                fn visit_str<E: Error>(self, text: &str) -> Result<Kind, E> {
                    EdgeKind::deserialize(text.into_deserializer()).map(Kind::Other)
                }
            }
            deserializer.deserialize_any(EdgeKindVisitor)
        }
    }

    #[derive(Deserialize)]
    struct Args(#[serde(with = "call_args")] Vec<CallSiteArg>);

    struct ArgsRef<'a>(&'a [CallSiteArg]);
    impl Serialize for ArgsRef<'_> {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            call_args::serialize(self.0, serializer)
        }
    }

    // [source delta, target address, kind, continuation reads?, location?, args?]
    // An override context accompanies source/target only if different from
    // the previous source/current source respectively. Preserve interior nulls.
    #[derive(Deserialize)]
    struct Edge(
        Coordinate<i64>, Coordinate<u64>, Kind,
        #[serde(default)] Option<Vec<u16>>,
        #[serde(default)] Option<u64>,
        #[serde(default)] Option<Args>,
    );

    struct EdgeRef<'a>(&'a CallEdge, Pc);
    impl Serialize for EdgeRef<'_> {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            let (edge, prev) = (self.0, self.1);
            let has_args = !edge.args.is_empty();
            let has_location = edge.location.is_some() || has_args;
            let has_reads = edge.reads.is_some() || has_location;
            let mut tuple = serializer.serialize_tuple(3 + usize::from(has_reads) + usize::from(has_location) + usize::from(has_args))?;
            tuple.serialize_element(&Coordinate::new(edge.source.0, prev.0, edge.source.1.wrapping_sub(prev.1) as i64))?;
            tuple.serialize_element(&Coordinate::new(edge.target.0, edge.source.0, edge.target.1))?;
            tuple.serialize_element(&Kind::new(edge.kind))?;
            if has_reads { tuple.serialize_element(&edge.reads)?; }
            if has_location { tuple.serialize_element(&edge.location)?; }
            if has_args { tuple.serialize_element(&ArgsRef(&edge.args))?; }
            tuple.end()
        }
    }

    pub(crate) fn serialize<S: Serializer>(edges: &[CallEdge], serializer: S) -> Result<S::Ok, S::Error> {
        let mut source = Pc(0, 0);
        serializer.collect_seq(edges.iter().map(|edge| {
            let prev = std::mem::replace(&mut source, edge.source);
            EdgeRef(edge, prev)
        }))
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<CallEdge>, D::Error> {
        struct Edges;
        impl<'de> Visitor<'de> for Edges {
            type Value = Vec<CallEdge>;

            fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result { out.write_str("compact call edges") }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut edges = Vec::new();
                let mut prev = Pc(0, 0);
                while let Some(Edge(source, target, kind, reads, location, args)) = seq.next_element()? {
                    let (context, delta) = source.pair(prev.0);
                    let source = Pc(context, prev.1.wrapping_add_signed(delta));
                    let (context, pc) = target.pair(source.0);
                    edges.push(CallEdge { target: Pc(context, pc), source, kind: kind.decode()?,
                        reads, location, args: args.map_or_else(Vec::new, |Args(args)| args) });
                    prev = source;
                }
                Ok(edges)
            }
        }
        deserializer.deserialize_seq(Edges)
    }
}

pub(super) mod diagnostics {
    use super::*;

    pub(crate) const NOTES: [&str; 4] = [
        "type analysis is widened: the region or an import omitted offsets from repeated shifts in affine cycles",
        "type analysis is partial: callee type constraints were withheld or reduced for a budget",
        "type summary reduced: callers get it without its oversized callee summaries",
        "type summary withheld: callers analyze calls to it without its type constraints",
    ];

    #[derive(Serialize, Deserialize)]
    #[serde(untagged)]
    enum Note<T> { Known(u8), Text(T) }

    pub(crate) fn serialize<S: Serializer>(notes: &[String], serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(notes.iter().map(|n| NOTES.iter().position(|&text| text == n)
            .map_or_else(|| Note::Text(n), |i| Note::Known(i as u8))))
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<String>, D::Error> {
        Vec::<Note<String>>::deserialize(deserializer)?.into_iter().map(|note| match note {
            Note::Known(i) => NOTES.get(usize::from(i)).map(|&text| text.to_owned())
                .ok_or_else(|| D::Error::custom("unknown compact type diagnostic")),
            Note::Text(text) => Ok(text),
        }).collect()
    }
}

pub(super) mod cause_sites {
    use super::*;
    use crate::{CauseSite, MAX_CAUSE_SITES, UnknownCause};

    // [block, cause, op?, source delta?, source context?]
    #[derive(Serialize, Deserialize)]
    struct Site(u32, UnknownCause,
        #[serde(default)] Option<u32>,
        #[serde(default, skip_serializing_if = "Option::is_none")] Option<i64>,
        #[serde(default, skip_serializing_if = "Option::is_none")] Option<u32>);

    pub(crate) fn serialize<S: Serializer>(sites: &[CauseSite], serializer: S) -> Result<S::Ok, S::Error> {
        let mut prev = Pc(0, 0);
        serializer.collect_seq(sites.iter().map(|site| {
            let (delta, context) = site.source.map_or((None, None), |source| {
                let prev = std::mem::replace(&mut prev, source);
                (Some(source.1.wrapping_sub(prev.1) as i64), (source.0 != prev.0).then_some(source.0))
            });
            Site(site.block, site.cause, site.op, delta, context)
        }))
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<CauseSite>, D::Error> {
        struct Sites;
        impl<'de> Visitor<'de> for Sites {
            type Value = Vec<CauseSite>;
            fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result { out.write_str("bounded unknown-cause sites") }
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut sites = Vec::new();
                let mut prev = Pc(0, 0);
                while let Some(Site(block, cause, op, delta, ctx)) = seq.next_element()? {
                    if sites.len() == MAX_CAUSE_SITES || delta.is_none() && ctx.is_some() {
                        return Err(A::Error::custom("invalid compact unknown-cause site"));
                    }
                    let source = delta.map(|delta| {
                        prev = Pc(ctx.unwrap_or(prev.0), prev.1.wrapping_add_signed(delta));
                        prev
                    });
                    sites.push(CauseSite { block, cause, op, source });
                }
                Ok(sites)
            }
        }
        deserializer.deserialize_seq(Sites)
    }
}

pub(super) mod data_refs {
    use super::*;

    // [address delta, optional PC delta, optional new context]. Address and PC
    // deltas are from the preceding respective values, starting at zero.
    #[derive(Serialize, Deserialize)]
    struct Delta(u64,
        #[serde(default, skip_serializing_if = "Option::is_none")] Option<i64>,
        #[serde(default, skip_serializing_if = "Option::is_none")] Option<u32>);

    pub(crate) fn serialize<S: Serializer>(refs: &[DataRef], serializer: S) -> Result<S::Ok, S::Error> {
        let mut seq = serializer.serialize_seq(Some(refs.len()))?;
        let (mut addr, mut source) = (0, Pc(0, 0));
        for reference in refs {
            let delta = reference.addr.checked_sub(addr).ok_or_else(|| serde::ser::Error::custom("unsorted exact data references"))?;
            addr = reference.addr;
            let (pc, context) = reference.source.map_or((None, None), |next| {
                let delta = (Some(next.1.wrapping_sub(source.1) as i64), (next.0 != source.0).then_some(next.0));
                source = next;
                delta
            });
            seq.serialize_element(&Delta(delta, pc, context))?;
        }
        seq.end()
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<DataRef>, D::Error> {
        struct References;
        impl<'de> Visitor<'de> for References {
            type Value = Vec<DataRef>;

            fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result { out.write_str("bounded exact data references") }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut refs = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(MAX_DATA_REFS));
                let (mut addr, mut source) = (0u64, Pc(0, 0));
                while let Some(Delta(delta, pc, ctx)) = seq.next_element()? {
                    if refs.len() == MAX_DATA_REFS || pc.is_none() && ctx.is_some() {
                        return Err(A::Error::custom("invalid exact data references"));
                    }
                    addr = addr.checked_add(delta).ok_or_else(|| A::Error::custom("data reference address overflows"))?;
                    let source = pc.map(|delta| {
                        source = Pc(ctx.unwrap_or(source.0), source.1.wrapping_add_signed(delta));
                        source
                    });
                    refs.push(DataRef { addr, source });
                }
                Ok(refs)
            }
        }
        deserializer.deserialize_seq(References)
    }
}

pub(super) mod call_args {
    use super::*;

    // [4*register + kind, operands...], with kinds const/frame/global/param.
    // Omit zero trailing offsets and the register of a straight forwarding.
    struct Argument(CallSiteArg);

    impl Serialize for Argument {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            let CallSiteArg { register, value } = self.0;
            let key = 4 * u32::from(register);
            let (tag, len) = match value {
                CallArgValue::Const { .. } => (0, 2),
                CallArgValue::Frame { off } => (1, 1 + usize::from(off != 0)),
                CallArgValue::GlobalWord { off, .. } => (2, 2 + usize::from(off != 0)),
                CallArgValue::Param { reg, off, arithmetic } => (3, if crate::native(&arithmetic) {
                    1 + usize::from(reg != register || off != 0) + usize::from(off != 0)
                } else { 4 }),
            };
            let mut tuple = serializer.serialize_tuple(len)?;
            tuple.serialize_element(&(key + tag))?;
            match value {
                CallArgValue::Const { v } => tuple.serialize_element(&v)?,
                CallArgValue::Frame { off } => {
                    if off != 0 { tuple.serialize_element(&off)?; }
                }
                CallArgValue::GlobalWord { base, off } => {
                    tuple.serialize_element(&base)?;
                    if off != 0 { tuple.serialize_element(&off)?; }
                }
                CallArgValue::Param { reg, off, arithmetic } => {
                    if len > 1 { tuple.serialize_element(&reg)?; }
                    if len > 2 { tuple.serialize_element(&off)?; }
                    if !crate::native(&arithmetic) { tuple.serialize_element(&arithmetic)?; }
                }
            }
            tuple.end()
        }
    }

    impl<'de> Deserialize<'de> for Argument {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            struct Arg;
            impl<'de> Visitor<'de> for Arg {
                type Value = Argument;
                fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result { out.write_str("a compact direct call-site argument") }
                fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                    let missing = || A::Error::custom("missing call-site argument operand");
                    let key: u32 = seq.next_element()?.ok_or_else(missing)?;
                    let register = u16::try_from(key >> 2).map_err(A::Error::custom)?;
                    let value = match key & 3 {
                        0 => CallArgValue::Const { v: seq.next_element()?.ok_or_else(missing)? },
                        1 => CallArgValue::Frame { off: seq.next_element()?.unwrap_or(0) },
                        2 => CallArgValue::GlobalWord { base: seq.next_element()?.ok_or_else(missing)?, off: seq.next_element()?.unwrap_or(0) },
                        3 => {
                            let reg = seq.next_element()?.unwrap_or(register);
                            let off = seq.next_element()?.unwrap_or(0);
                            let arithmetic = seq.next_element()?.unwrap_or_default();
                            CallArgValue::Param { reg, off, arithmetic }
                        }
                        _ => unreachable!("two-bit tag"),
                    };
                    if seq.next_element::<IgnoredAny>()?.is_some() {
                        return Err(A::Error::custom("extra call-site argument operand"));
                    }
                    Ok(Argument(CallSiteArg { register, value }))
                }
            }
            deserializer.deserialize_seq(Arg)
        }
    }

    pub(crate) fn serialize<S: Serializer>(args: &[CallSiteArg], serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(args.iter().copied().map(Argument))
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<CallSiteArg>, D::Error> {
        struct Arguments;
        impl<'de> Visitor<'de> for Arguments {
            type Value = Vec<CallSiteArg>;

            fn expecting(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result { out.write_str("bounded direct call-site arguments") }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut args = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(MAX_CALL_SITE_ARGS));
                while let Some(Argument(arg)) = seq.next_element()? {
                    if args.len() == MAX_CALL_SITE_ARGS { return Err(A::Error::custom("too many call-site arguments")); }
                    args.push(arg);
                }
                Ok(args)
            }
        }
        deserializer.deserialize_seq(Arguments)
    }
}
