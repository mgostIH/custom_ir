//! Untrusted v5 transport. Digests on this side are ordinary bytes. No map
//! decoding: singleton fields are checked by serde; inventories are sequences
//! checked for duplicate identities and references by admission.
use super::*;
use crate::Pc;
use ir_core::ast::{Bits, BlockId, Endian};
use serde::{Deserialize, Serialize, de::DeserializeOwned};

pub const PACKAGE: &str = "custom-ir-receipts-v5";
pub const DAG: &str = "custom-ir-proof-dag-v5";
pub const REPORT: &str = "custom-ir-verify-v5";
pub const ENCODING: u32 = 1;

/// Exact byte length of a canonical little-endian bitvector encoding.
pub fn width_byte_len(width: Width) -> usize {
    usize::from(width.bits()).div_ceil(8)
}

/// Mask of valid low bits in the final little-endian byte for `width`.
pub fn width_top_mask(width: Width) -> u8 {
    let rem = width.bits() % 8;
    if rem == 0 { 0xff } else { (1u8 << rem) - 1 }
}

/// Encode `bits` as exact-width canonical little-endian bytes (zero unused high bits).
pub fn encode_bits_le(bits: &Bits) -> Vec<u8> {
    let width = bits.width();
    let len = width_byte_len(width);
    let mut out = bits.to_le_bytes();
    out.resize(len, 0);
    if let Some(last) = out.last_mut() {
        *last &= width_top_mask(width);
    }
    out
}

/// Decode exact-width canonical little-endian bytes into `Bits`, rejecting
/// wrong byte lengths or nonzero unused high bits before constructing `Bits`.
pub fn decode_bits_le(width: Width, bytes: &[u8]) -> Result<Bits, String> {
    let expected = width_byte_len(width);
    if bytes.len() != expected {
        return Err(format!("expected {expected} bytes for {width}, got {}", bytes.len()));
    }
    if let Some(&last) = bytes.last() {
        let mask = width_top_mask(width);
        if last & !mask != 0 {
            return Err(format!("nonzero unused high bits in {width} value"));
        }
    }
    Ok(Bits::from_le_bytes(width, bytes))
}

fn is_zero_le(bytes: &[u8]) -> bool {
    bytes.iter().all(|&b| b == 0)
}

fn is_max_le(width: Width, bytes: &[u8]) -> bool {
    match bytes.split_last() {
        None => true,
        Some((&last, rest)) => rest.iter().all(|&b| b == 0xff) && last == width_top_mask(width),
    }
}

fn cmp_le(a: &[u8], b: &[u8]) -> std::cmp::Ordering {
    a.iter().rev().cmp(b.iter().rev())
}
pub const MAX_RECORD: usize = 16 << 20;
pub const MAX_NODES: usize = 4096;
pub const MAX_EDGES: usize = 65536;
pub const MAX_DEPTH: usize = 128;
pub const MAX_METADATA: u64 = 256 << 20;
pub const MAX_PAYLOAD: u64 = 256 << 20;
pub const MAX_ARTIFACTS: u64 = 2 << 30;
pub type Digest = [u8; 32];
pub fn encode<T: Serialize>(v: &T) -> Result<Vec<u8>, String> {
    let data = serde_json::to_vec(v).map_err(|e| e.to_string())?;
    if data.len() > MAX_RECORD {
        return Err("metadata limit".into());
    }
    Ok(data)
}
pub fn decode<T: DeserializeOwned>(data: &[u8]) -> Result<T, String> {
    if data.len() > MAX_RECORD {
        return Err("metadata limit".into());
    }
    serde_json::from_slice(data).map_err(|e| e.to_string())
}
pub fn parse_ir(data: &[u8]) -> Result<OwnedVerifiedFunction, String> {
    if data.len() > MAX_RECORD {
        return Err("IR limit".into());
    }
    let body = ir_core::text::parse(std::str::from_utf8(data).map_err(|_| "IR is not UTF-8")?)?;
    OwnedVerifiedFunction::verify(body).map_err(|e| e.to_string())
}
macro_rules! records { ($($kind:ident $name:ident $body:tt)*) => { $(#[derive(Clone,Debug,Eq,PartialEq,Serialize,Deserialize)] #[serde(deny_unknown_fields)] pub $kind $name $body)* }; }
records! {
    struct Manifest { pub format:String,pub encoding:u32,pub roots:Vec<Digest>,pub nodes:Vec<Node> }
    struct Node { pub subject:Digest,pub claim:Digest,pub proof:Digest }
    struct SubjectRecord {
        pub id:Digest,pub entry:Pc,pub machine:u8,pub abi:Digest,pub layer:u8,
        pub canonical_memory:bool,pub canonical_control_targets:bool,pub assume_default_mxcsr:bool,
        pub original:Digest,pub canonical:Digest,pub provenance:Digest,pub versions:[u32;6],
        pub host:Digest,pub observation:Digest,pub dependencies:Digest,pub machine_bytes:Option<(Digest,Digest,Digest)>
    }
    struct ClaimRecord {
        pub id:Digest, pub subject:Digest, pub model:Digest, pub domain:Domain,
        pub guards:Vec<Expression>, pub observation:ObservationRecord,
        pub exits:ExitRecord, pub effects:EffectRecord, pub declarations:Vec<Declaration>,
        pub interface:Option<Interface>
    }
    struct MemoryWord { pub span: ByteSpan, pub endian: Endian }
    enum Input {Register(RegId),Memory(MemoryWord),Constant(Width,Vec<u8>)}
    enum Output {Register(RegId),Memory(MemoryWord),Return(u32)}
    struct Interface {
        pub spec:Digest,pub spec_gba:bool,pub binary_args:Vec<Input>,pub spec_args:Vec<Input>,
        pub outputs:Vec<(Output,Output)>,pub preserved:Vec<RegId>,pub predicate:Option<Expression>,
        pub stack_return:bool
    }
    enum Profile {VerifyFlat,VerifyGbaPhysical}
    struct ObservationRecord {pub profile:Profile,pub registers:Vec<RegId>,pub words:Vec<ByteSpan>,pub returned:Vec<Width>}
    enum Boundary {
        StackSlot{sp:RegId,offset:i64,width:Width,endian:Endian,context:u32,adjust:u16},
        Link{reg:RegId,context:u32},Interwork{reg:RegId},IrReturn
    }
    struct ExitRecord {pub boundary:Boundary,pub finite:Vec<FiniteExit>,pub total:bool}
    struct EffectRecord {
        pub reads:ByteFootprint,pub writes:WriteEffect,pub registers:Vec<(RegId,RegisterEffect)>,
        pub escape:EscapeEffect,pub lifetime:LifetimeEffect,pub closed:Option<Vec<Pc>>
    }
    struct Declaration {pub premise:Digest,pub symbol:Digest,pub signature:Signature}
    enum Signature {
        Pure{arguments:Vec<Width>,results:Vec<Width>},
        Entropy{width:Width,coupling:Coupling,status:EntropyStatus},
        External{arguments:Vec<RegId>,effects:EffectRecord,exits:ExitRecord,coupling:Coupling},
        ConditionalDispatch{site:Pc,targets:Vec<Pc>}
    }
    enum RegionKind {Ram,ReadOnly,ObservedRam,MmioWrite}
    struct Region {pub span:ByteSpan,pub kind:RegionKind,pub bytes:Vec<(u8,u8)>}
    enum RegisterInit {
        Full,
        Fixed{bytes:Vec<u8>},
        Range{lo:Vec<u8>,hi:Vec<u8>},
    }
    struct RegisterDomain {pub reg:RegId,pub width:Width,pub init:RegisterInit}
    enum MomentRecord {Entry,Exit}
    enum ValueSourceRecord {
        Register{when:MomentRecord,reg:RegId},
        Bytes{when:MomentRecord,range:ByteSpan,endian:Endian},
        Parameter(u32),
        Constant{width:Width,bytes:Vec<u8>},
    }
    struct PredicateRecord {pub body:Digest,pub arguments:Vec<ValueSourceRecord>}
    enum RequirementRecord {
        Predicate(PredicateRecord),
        Mapped{range:ByteSpan,write:bool},
        Aligned{base:Base,alignment:std::num::NonZeroU64},
        NonWrapping(ByteSpan),
        Disjoint(ByteSpan,ByteSpan),
        StackCongruent,
        ValidReturnToken,
        Immutable{range:ByteSpan,content:Digest},
    }
    struct PreconditionRecord {pub conjuncts:Vec<RequirementRecord>}
    struct Domain {
        pub registers:Vec<RegisterDomain>,
        pub regions:Vec<Region>,
        pub gba:bool,
        pub target:Option<Pc>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub requires:Option<PreconditionRecord>,
    }
    struct Dependency {pub block:BlockId,pub subject:Digest,pub claim:Digest,pub proof:Digest}
    enum CutValue {Entry(RegId),Register(RegId),Param(u32),Memory(MemoryWord),EntryMemory(MemoryWord)}
    struct Expression {pub body:Digest,pub args:Vec<CutValue>}
    struct Cut {pub header:BlockId,pub invariants:Vec<Expression>,pub ranking:Option<(Expression,bool)>,pub split:Option<(CutValue,Vec<u64>)>}
    enum ObligationKind {Coverage,Initiation,Consecution,Termination,Postcondition,Exit,Fault,Trace,Frame,Capture,Lifetime,Control,SplitRange,UncutCycle,Guard,Projection}
    struct Obligation {pub kind:ObligationKind,pub source:Option<BlockId>,pub destination:Option<BlockId>,pub case:Option<u64>}
    enum ExactRecord {
        ExactSatDrat{obligation:Digest,cnf:Digest,drat:Digest,encoding_version:u32},
        ExactSmtUnsat{obligation:Digest,solver_revision:String,encoding_version:u32},
        ExactExhaustive{obligation:Digest,domain:Digest,enumerator_version:u32,cases:u64},
        ExactInductive{cuts:Vec<Cut>,children:Vec<Obligation>,solver_revision:String},
    }
    struct PremiseRecord {pub declaration:Digest,pub scope:Digest}
    struct SampleRecord {pub seed:u64,pub cases:u64,pub corpus:Digest}
    enum EvidenceRecord { Exact(ExactRecord),DeclaredPremise(PremiseRecord),EmpiricalSample(SampleRecord) }
    struct ProofRecord {pub format:String,pub subject:Digest,pub claim:Digest,pub dependencies:Vec<Dependency>,pub premises:Vec<Digest>,pub obligations:Vec<Obligation>,pub evidence:EvidenceRecord}
    struct VerifyRecord {pub format:String,pub roots:Vec<Digest>,pub premises:Vec<Digest>,pub methods:Vec<ExactRecord>}
}
impl From<Option<ReturnBoundary>> for Boundary {
    fn from(boundary: Option<ReturnBoundary>) -> Self {
        use arch_common::call::{ReturnStorage, TokenRule};
        let Some(b) = boundary else { return Self::IrReturn };
        match (b.storage(), b.rule()) {
            (ReturnStorage::Stack { sp, offset, width, endian, adjust }, TokenRule::Exact { context }) =>
                Self::StackSlot { sp, offset, width, endian, context: context.0, adjust },
            (ReturnStorage::Link { reg }, TokenRule::Exact { context }) => Self::Link { reg, context: context.0 },
            (ReturnStorage::Link { reg }, TokenRule::Interwork { .. }) => Self::Interwork { reg },
            (ReturnStorage::Stack { .. }, TokenRule::Interwork { .. }) => unreachable!("checked machine boundary"),
        }
    }
}
impl From<&ExitContract> for ExitRecord {
    fn from(x: &ExitContract) -> Self {
        let boundary = Boundary::from(x.boundary);
        Self {
            boundary,
            finite: x.finite.iter().copied().collect(),
            total: x.termination == Termination::Total,
        }
    }
}
impl From<&Effects> for EffectRecord {
    fn from(x: &Effects) -> Self {
        Self {
            reads: x.reads.clone(),
            writes: x.writes.clone(),
            registers: x.registers.entries.iter().map(|(&r, &v)| (r, v)).collect(),
            escape: x.escape,
            lifetime: x.lifetime,
            closed: match &x.control {
                ControlEffect::Open => None,
                ControlEffect::Closed(a) => Some(a.iter().copied().map(Pc::from).collect()),
            },
        }
    }
}
impl From<&Axiom> for Declaration {
    fn from(a: &Axiom) -> Self {
        let (id, signature) = match a {
            Axiom::Pure(p) => (
                p.id,
                Signature::Pure {
                    arguments: p.arguments.to_vec(),
                    results: p.results.to_vec(),
                },
            ),
            Axiom::Entropy(p) => (
                p.id,
                Signature::Entropy {
                    width: p.width,
                    coupling: p.coupling,
                    status: p.status,
                },
            ),
            Axiom::External(p) => (
                p.id,
                Signature::External {
                    arguments: p.arguments.to_vec(),
                    effects: (&p.effects).into(),
                    exits: (&p.exits).into(),
                    coupling: p.coupling,
                },
            ),
            Axiom::ConditionalDispatch(p) => (
                p.id,
                Signature::ConditionalDispatch {
                    site: p.site.into(),
                    targets: p.targets.iter().copied().map(Pc::from).collect(),
                },
            ),
        };
        Self {
            premise: premise_key(a).0,
            symbol: *id.0.bytes(),
            signature,
        }
    }
}
impl TryFrom<&Declaration> for Axiom {
    type Error = String;
    fn try_from(d: &Declaration) -> Result<Self, String> {
        let id = SymbolId(Key(d.symbol, PhantomData));
        let axiom = match &d.signature {
            Signature::Pure { arguments, results } => {
                if results.is_empty() { return Err("empty pure signature".into()); }
                Axiom::Pure(PureSymbol { id, arguments: arguments.as_slice().into(), results: results.as_slice().into() })
            }
            Signature::Entropy { width, coupling, status } => Axiom::Entropy(EntropySource {
                id, width: *width, coupling: *coupling, status: *status,
            }),
            Signature::External { arguments, effects, exits, coupling } => {
                let effects = Effects {
                    reads: effects.reads.clone(), writes: effects.writes.clone(),
                    registers: RegisterEffects { entries: effects.registers.iter().copied().collect() },
                    escape: effects.escape, lifetime: effects.lifetime,
                    control: effects.closed.as_ref().map_or(ControlEffect::Open, |a|
                        ControlEffect::Closed(a.iter().copied().map(Address::from).collect())),
                };
                effects.validate(false)?;
                // External declarations have no machine identity. Wire fields
                // cannot mint a machine return convention.
                if exits.boundary != Boundary::IrReturn { return Err("external machine boundary".into()); }
                let boundary = None;
                let exits = ExitContract { boundary, finite: exits.finite.iter().copied().collect(),
                    termination: if exits.total { Termination::Total } else { Termination::Partial } };
                Axiom::External(ExternalTransition { id, arguments: arguments.as_slice().into(), effects, exits, coupling: *coupling })
            }
            Signature::ConditionalDispatch { site, targets } => {
                if targets.is_empty() {
                    return Err("empty conditional dispatch target set".into());
                }
                let targets: Box<[Address]> = targets.iter().copied().map(Address::from).collect();
                if !targets.windows(2).all(|w| w[0] < w[1]) {
                    return Err("conditional dispatch targets must be strictly sorted and unique".into());
                }
                Axiom::ConditionalDispatch(DispatchRestriction {
                    id,
                    site: Address::from(*site),
                    targets,
                })
            }
        };
        // Recompute the premise identity and reject duplicate or reordered
        // set/map entries rather than accepting a lossy normalization.
        if Declaration::from(&axiom) != *d { return Err("invalid declaration identity or signature".into()); }
        Ok(axiom)
    }
}
impl Copy for MemoryWord {}
impl MemoryWord {
    pub fn absolute(address: u64, width: Width, endian: Endian) -> Result<Self, String> {
        let bits = width.bits();
        if !bits.is_multiple_of(8) || bits == 0 {
            return Err(format!("non-byte memory word width {width}"));
        }
        Ok(Self { span: ByteSpan::absolute(address, u64::from(bits / 8))?, endian })
    }

    pub fn width(&self) -> Result<Width, String> {
        let bits = self.span.len.get().checked_mul(8)
            .and_then(|n| u16::try_from(n).ok())
            .and_then(Width::new)
            .ok_or_else(|| format!("invalid memory word span length {}", self.span.len))?;
        Ok(bits)
    }

    pub fn absolute_address(&self) -> Result<u64, String> {
        let start = match self.span.base {
            Base::Absolute(base) => base
                .checked_add_signed(self.span.displacement)
                .ok_or_else(|| String::from("wrapping absolute memory word displacement"))?,
            Base::EntryReg(_) | Base::EntrySp => {
                return Err("expected absolute memory word span".into());
            }
        };
        start
            .checked_add(self.span.len.get() - 1)
            .ok_or_else(|| String::from("wrapping absolute memory word span"))?;
        Ok(start)
    }

    fn encode(&self, e: &mut Encoder) {
        e.span(&self.span);
        e.endian(self.endian);
    }
}

impl Region {
    pub fn absolute_base(&self) -> Result<u64, String> {
        let start = match self.span.base {
            Base::Absolute(base) => base
                .checked_add_signed(self.span.displacement)
                .ok_or_else(|| String::from("wrapping absolute region displacement"))?,
            Base::EntryReg(_) | Base::EntrySp => {
                return Err("expected absolute region span".into());
            }
        };
        start
            .checked_add(self.span.len.get() - 1)
            .ok_or_else(|| String::from("wrapping absolute region span"))?;
        Ok(start)
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.span.len.get() != self.bytes.len() as u64 {
            return Err(format!("region span length {} != byte count {}", self.span.len, self.bytes.len()));
        }
        if matches!(self.span.base, Base::Absolute(_)) {
            self.absolute_base()?;
        }
        if self.bytes.iter().any(|&(v, f)| v & f != 0) {
            return Err("fixed and free bits overlap in region initializer".into());
        }
        if self.kind == RegionKind::MmioWrite && self.bytes.iter().any(|&b| b != (0, 0)) {
            return Err("write-only MMIO region must use fixed zero initializer bytes".into());
        }
        Ok(())
    }
}

impl RegisterDomain {
    pub fn validate(&self) -> Result<(), String> {
        let Self { reg, width, init } = self;
        match init {
            RegisterInit::Full => Ok(()),
            RegisterInit::Fixed { bytes } => {
                decode_bits_le(*width, bytes)?;
                Ok(())
            }
            RegisterInit::Range { lo, hi } => {
                decode_bits_le(*width, lo)?;
                decode_bits_le(*width, hi)?;
                match cmp_le(lo, hi) {
                    std::cmp::Ordering::Greater => {
                        Err(format!("reversed range for register {}", reg.0))
                    }
                    std::cmp::Ordering::Equal => {
                        Err(format!("singleton range for register {} must use Fixed", reg.0))
                    }
                    std::cmp::Ordering::Less => {
                        if is_zero_le(lo) && is_max_le(*width, hi) {
                            Err(format!("full-width range for register {} must use Full", reg.0))
                        } else {
                            Ok(())
                        }
                    }
                }
            }
        }
    }
}

impl PreconditionRecord {
    fn encode(&self, e: &mut Encoder) {
        e.seq(&self.conjuncts, |e, req| match req {
            RequirementRecord::Predicate(pred) => {
                e.tag(0);
                let PredicateRecord { body, arguments } = pred;
                e.bytes(body);
                e.seq(arguments, |e, arg| match arg {
                    ValueSourceRecord::Register { when, reg } => {
                        e.tag(0);
                        e.tag(matches!(when, MomentRecord::Exit) as u8);
                        e.u16(reg.0);
                    }
                    ValueSourceRecord::Bytes { when, range, endian } => {
                        e.tag(1);
                        e.tag(matches!(when, MomentRecord::Exit) as u8);
                        e.span(range);
                        e.endian(*endian);
                    }
                    ValueSourceRecord::Parameter(i) => {
                        e.tag(2);
                        e.u32(*i);
                    }
                    ValueSourceRecord::Constant { width, bytes } => {
                        e.tag(3);
                        e.u16(width.bits());
                        e.bytes(bytes);
                    }
                });
            }
            RequirementRecord::Mapped { range, write } => {
                e.tag(1);
                e.span(range);
                e.tag(*write as u8);
            }
            RequirementRecord::Aligned { base, alignment } => {
                e.tag(2);
                match base {
                    Base::Absolute(a) => { e.tag(0); e.u64(*a); }
                    Base::EntryReg(r) => { e.tag(1); e.u16(r.0); }
                    Base::EntrySp => e.tag(2),
                }
                e.u64(alignment.get());
            }
            RequirementRecord::NonWrapping(b) => {
                e.tag(3);
                e.span(b);
            }
            RequirementRecord::Disjoint(a, b) => {
                e.tag(4);
                e.span(a);
                e.span(b);
            }
            RequirementRecord::StackCongruent => e.tag(5),
            RequirementRecord::ValidReturnToken => e.tag(6),
            RequirementRecord::Immutable { range, content } => {
                e.tag(7);
                e.span(range);
                e.bytes(content);
            }
        });
    }
}

impl Domain {
    pub fn key(&self) -> Key<MapTag> {
        let Self { registers, regions, gba, target, requires } = self;
        let mut e = Encoder::new(b"verification-domain");
        e.seq(registers, |e, entry| {
            let RegisterDomain { reg, width, init } = entry;
            e.u16(reg.0);
            e.u16(width.bits());
            match init {
                RegisterInit::Full => e.tag(0),
                RegisterInit::Fixed { bytes } => {
                    e.tag(1);
                    e.bytes(bytes);
                }
                RegisterInit::Range { lo, hi } => {
                    e.tag(2);
                    e.bytes(lo);
                    e.bytes(hi);
                }
            }
        });
        e.seq(regions, |e, r| {
            let Region { span, kind, bytes } = r;
            e.span(span);
            e.tag(match kind {
                RegionKind::Ram => 0,
                RegionKind::ReadOnly => 1,
                RegionKind::ObservedRam => 2,
                RegionKind::MmioWrite => 3,
            });
            e.seq(bytes, |e, (v, f)| {
                e.tag(*v);
                e.tag(*f)
            })
        });
        e.tag(*gba as u8);
        e.option(*target, |e, pc| e.address(pc.into()));
        e.option(requires.as_ref(), |e, req| req.encode(e));
        e.finish()
    }
}
impl Dependency {
    pub(super) fn encode(&self, e: &mut Encoder) {
        e.u32(self.block.0);
        e.bytes(&self.subject);
        e.bytes(&self.claim);
        e.bytes(&self.proof)
    }
}
impl Obligation {
    fn encode(&self, e: &mut Encoder) {
        use ObligationKind::*;
        e.tag(match self.kind {
            Coverage => 0,
            Initiation => 1,
            Consecution => 2,
            Termination => 3,
            Postcondition => 4,
            Exit => 5,
            Fault => 6,
            Trace => 7,
            Frame => 8,
            Capture => 9,
            Lifetime => 10,
            Control => 11,
            SplitRange => 12,
            UncutCycle => 13,
            Guard => 14,
            Projection => 15,
        });
        e.option(self.source, |e, b| e.u32(b.0));
        e.option(self.destination, |e, b| e.u32(b.0));
        e.option(self.case, Encoder::u64)
    }
    pub fn id(&self, claim: Key<ClaimTag>) -> Key<ProofTag> {
        let mut e = Encoder::new(b"obligation");
        e.key(claim);
        self.encode(&mut e);
        e.finish()
    }
}
impl CutValue {
    fn encode(&self, e: &mut Encoder) {
        match self {
            Self::Entry(r) => {
                e.tag(0);
                e.u16(r.0)
            }
            Self::Register(r) => {
                e.tag(1);
                e.u16(r.0)
            }
            Self::Param(p) => {
                e.tag(2);
                e.u32(*p)
            }
            Self::Memory(m) | Self::EntryMemory(m) => {
                e.tag(if matches!(self, Self::Memory(..)) {
                    3
                } else {
                    4
                });
                m.encode(e)
            }
        }
    }
}
impl Expression {
    fn encode(&self, e: &mut Encoder) {
        e.bytes(&self.body);
        e.seq(&self.args, |e, x| x.encode(e))
    }
}
impl Cut {
    fn encode(&self, e: &mut Encoder) {
        e.u32(self.header.0);
        e.seq(&self.invariants, |e, x| x.encode(e));
        e.option(self.ranking.as_ref(), |e, (x, s)| {
            x.encode(e);
            e.tag(*s as u8)
        });
        e.option(self.split.as_ref(), |e, (x, cases)| {
            x.encode(e);
            e.seq(cases, |e, c| e.u64(*c))
        })
    }
}
impl Interface {
    pub fn bind(&self, mut statement: Statement<Executable>) -> Statement<Executable> {
        let mut e = Encoder::new(b"verify-interface");
        e.key(statement.id);
        e.bytes(&self.spec);
        e.tag(self.spec_gba as u8);
        for args in [&self.binary_args, &self.spec_args] {
            e.seq(args, |e, source| match source {
                Input::Register(r) => { e.tag(0); e.u16(r.0) }
                Input::Memory(m) => { e.tag(1); m.encode(e) }
                Input::Constant(w,b) => { e.tag(2); e.u16(w.bits()); e.bytes(b) }
            });
        }
        e.seq(&self.outputs, |e,(a,b)| {
            for out in [a,b] {
                match out {
                    Output::Register(r) => { e.tag(0); e.u16(r.0) }
                    Output::Memory(m) => { e.tag(1); m.encode(e) }
                    Output::Return(n) => { e.tag(2); e.u32(*n) }
                }
            }
        });
        e.regs(&self.preserved);
        e.option(self.predicate.as_ref(), |e,p| p.encode(e));
        e.tag(self.stack_return as u8);
        statement.id = e.finish();
        statement
    }
}
impl ProofRecord {
    pub fn key(&self) -> Key<ProofTag> {
        let mut e = Encoder::new(b"proof-dag");
        e.bytes(self.format.as_bytes());
        e.bytes(&self.subject);
        e.bytes(&self.claim);
        e.seq(&self.dependencies, |e, x| x.encode(e));
        e.seq(&self.premises, |e, x| e.bytes(x));
        e.seq(&self.obligations, |e, x| x.encode(e));
        match &self.evidence {
            EvidenceRecord::Exact(exact) => match exact {
                ExactRecord::ExactSatDrat {
                    obligation,
                    cnf,
                    drat,
                    encoding_version,
                } => {
                    e.tag(0);
                    e.bytes(obligation);
                    e.bytes(cnf);
                    e.bytes(drat);
                    e.u32(*encoding_version)
                }
                ExactRecord::ExactSmtUnsat {
                    obligation,
                    solver_revision,
                    encoding_version,
                } => {
                    e.tag(1);
                    e.bytes(obligation);
                    e.bytes(solver_revision.as_bytes());
                    e.u32(*encoding_version)
                }
                ExactRecord::ExactExhaustive {
                    obligation,
                    domain,
                    enumerator_version,
                    cases,
                } => {
                    e.tag(2);
                    e.bytes(obligation);
                    e.bytes(domain);
                    e.u32(*enumerator_version);
                    e.u64(*cases)
                }
                ExactRecord::ExactInductive {
                    cuts,
                    children,
                    solver_revision,
                } => {
                    e.tag(3);
                    e.seq(cuts, |e, c| c.encode(e));
                    e.seq(children, |e, o| o.encode(e));
                    e.bytes(solver_revision.as_bytes())
                }
            },
            EvidenceRecord::DeclaredPremise(x) => {
                e.tag(4);
                e.bytes(&x.declaration);
                e.bytes(&x.scope)
            }
            EvidenceRecord::EmpiricalSample(x) => {
                e.tag(5);
                e.u64(x.seed);
                e.u64(x.cases);
                e.bytes(&x.corpus)
            }
        }
        e.finish()
    }
}
