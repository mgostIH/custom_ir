//! Portable query and original-execution identities. None of these is evidence.
use super::*;
use ir_core::{ast::Bits, provenance::Site};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Phase {
    Before,
    After,
}

/// Occurrences count visits to this original site across all activations, from zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReplayPoint {
    pub owner: Address,
    pub site: Site,
    pub phase: Phase,
    pub occurrence: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Probe {
    Reached,
    Register(RegId),
    Byte(u64),
    /// A result of the selected instruction, only at After.
    Result(u32),
    Returned(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Dimension {
    Parameter(u32),
    Register(RegId),
    Byte(u64),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReplayClaim {
    Equals {
        point: Option<ReplayPoint>,
        probe: Probe,
        expected: Bits,
    },
    Independent {
        point: ReplayPoint,
        probe: Probe,
        varied: BTreeMap<Dimension, Bits>,
    },
    Equivalent(Key<SubjectTag>),
}

fn encode_point(e: &mut Encoder, p: ReplayPoint) {
    e.address(p.owner);
    e.site(p.site);
    e.tag(match p.phase {
        Phase::Before => 0,
        Phase::After => 1,
    });
    e.u64(p.occurrence);
}
fn encode_probe(e: &mut Encoder, p: Probe) {
    match p {
        Probe::Reached => e.tag(0),
        Probe::Register(r) => {
            e.tag(1);
            e.u16(r.0)
        }
        Probe::Byte(a) => {
            e.tag(2);
            e.u64(a)
        }
        Probe::Result(i) => {
            e.tag(3);
            e.u32(i)
        }
        Probe::Returned(i) => {
            e.tag(4);
            e.u32(i)
        }
    }
}
impl ReplayClaim {
    pub fn id(&self, subject: Key<SubjectTag>) -> Key<ClaimTag> {
        let mut e = Encoder::new(b"replay-claim");
        e.key(subject);
        match self {
            Self::Equals {
                point,
                probe,
                expected,
            } => {
                e.tag(0);
                e.option(*point, encode_point);
                encode_probe(&mut e, *probe);
                e.bits(expected);
            }
            Self::Independent {
                point,
                probe,
                varied,
            } => {
                e.tag(1);
                encode_point(&mut e, *point);
                encode_probe(&mut e, *probe);
                e.len(varied.len());
                for (d, bits) in varied {
                    match d {
                        Dimension::Parameter(i) => {
                            e.tag(0);
                            e.u32(*i)
                        }
                        Dimension::Register(r) => {
                            e.tag(1);
                            e.u16(r.0)
                        }
                        Dimension::Byte(a) => {
                            e.tag(2);
                            e.u64(*a)
                        }
                    }
                    e.bits(bits);
                }
            }
            Self::Equivalent(other) => {
                e.tag(2);
                e.key(*other);
            }
        }
        e.finish()
    }
}

/// An unreceipted replay may include computed or recursive calls. Bind the
/// complete resolver, in entry order, without recursively hashing a call SCC.
pub fn replay_subject(
    root: Key<SubjectTag>,
    originals: &BTreeMap<Address, Key<SubjectTag>>,
    entry: &Precondition,
) -> Key<SubjectTag> {
    let mut e = Encoder::new(b"original-closure");
    e.key(root);
    e.len(originals.len());
    for (&at, &id) in originals {
        e.address(at);
        e.key(id);
    }
    e.precondition(entry);
    e.finish()
}

/// Stream layered comparison mappings without materializing a wire domain
/// for each immutable byte. Overlay priority is part of the identity.
pub fn ram_mapping(image: &[(u64, &[u8])], overlay: Option<(u64, &[u8])>,
    widths: &BTreeMap<RegId, Width>, zero_extend: &BTreeMap<RegId, u16>) -> Key<MapTag> {
    let mut e = Encoder::new(b"comparison-ram");
    e.seq(image, |e, (base, data)| { e.u64(*base); e.bytes(data); });
    e.option(overlay, |e, (base, data)| { e.u64(base); e.bytes(data); });
    e.len(widths.len());
    for (&r, &w) in widths { e.u16(r.0); e.u16(w.bits()); }
    e.len(zero_extend.len());
    for (&r, &n) in zero_extend { e.u16(r.0); e.u16(n); }
    e.finish()
}

pub fn immutable_key(bytes: &[u8]) -> Key<BodyTag> {
    let mut e = Encoder::new(b"immutable-bytes");
    e.bytes(bytes);
    e.finish()
}

/// The validated entry and every executed original site and consumed response
/// determine the trace. Steps are streamed; a loop cannot grow a site vector.
pub struct ReplayTrace(Encoder);
impl ReplayTrace {
    pub fn new(
        subject: Key<SubjectTag>,
        params: &[Bits],
        regs: &BTreeMap<RegId, Bits>,
        memory: &BTreeMap<u64, u8>,
        default: Option<u8>,
    ) -> Self {
        let mut e = Encoder::new(b"original-trace");
        e.key(subject);
        e.seq(params, Encoder::bits);
        Self::registers(&mut e, regs);
        e.len(memory.len());
        for (&a, &b) in memory {
            e.u64(a);
            e.tag(b);
        }
        e.option(default, Encoder::tag);
        Self(e)
    }
    fn registers(e: &mut Encoder, regs: &BTreeMap<RegId, Bits>) {
        e.len(regs.len());
        for (r, b) in regs {
            e.u16(r.0);
            e.bits(b);
        }
    }
    pub fn step(&mut self, owner: Address, site: Site) {
        self.0.tag(0);
        self.0.address(owner);
        self.0.site(site);
    }
    pub fn response(&mut self, value: Option<&Bits>, regs: Option<&BTreeMap<RegId, Bits>>) {
        self.0.tag(1);
        self.0.option(value, Encoder::bits);
        self.0.option(regs, Self::registers);
    }
    pub fn finish(mut self, point: Option<ReplayPoint>) -> Key<ProofTag> {
        self.0.tag(2);
        self.0.option(point, encode_point);
        self.0.finish()
    }
}
