//! Untrusted v3 transport. Digests on this side are ordinary bytes. No map
//! decoding: singleton fields are checked by serde; inventories are sequences
//! checked for duplicate identities and references by admission.
use super::*;
use crate::Pc;
use ir_core::ast::{BlockId, Endian};
use serde::{Deserialize, Serialize, de::DeserializeOwned};

pub const PACKAGE: &str = "custom-ir-receipts-v3";
pub const DAG: &str = "custom-ir-proof-dag-v3";
pub const REPORT: &str = "custom-ir-verify-v3";
pub const ENCODING: u32 = 1;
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
    struct SubjectRecord {pub id:Digest,pub entry:Pc,pub machine:u8,pub abi:Digest,pub layer:u8,pub original:Digest,pub canonical:Digest,pub provenance:Digest,pub versions:[u32;6],pub host:Digest,pub observation:Digest,pub dependencies:Digest,pub machine_bytes:Option<(Digest,Digest,Digest)>}
    struct ClaimRecord {
        pub id:Digest, pub subject:Digest, pub model:Digest, pub domain:Domain,
        pub guards:Vec<Expression>, pub observation:ObservationRecord,
        pub exits:ExitRecord, pub effects:EffectRecord, pub declarations:Vec<Declaration>,
        pub interface:Option<Interface>
    }
    enum Input {Register(RegId),Memory(u64,Width,Endian),Constant(Width,Vec<u8>)}
    enum Output {Register(RegId),Memory(u64,Width,Endian),Return(u32)}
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
    struct Region {pub base:u64,pub kind:RegionKind,pub bytes:Vec<(u8,u8)>}
    struct Domain {pub registers:Vec<(RegId,Width,u64,u64)>,pub regions:Vec<Region>,pub gba:bool,pub target:Option<Pc>}
    struct Dependency {pub block:BlockId,pub subject:Digest,pub claim:Digest,pub proof:Digest}
    enum CutValue {Entry(RegId),Register(RegId),Param(u32),Memory(u64,Width,Endian),EntryMemory(u64,Width,Endian)}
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
impl From<&ExitContract> for ExitRecord {
    fn from(x: &ExitContract) -> Self {
        let boundary = match x.boundary {
            ReturnBoundary::StackSlot {
                sp,
                offset,
                width,
                endian,
                context,
                adjust,
            } => Boundary::StackSlot {
                sp,
                offset,
                width,
                endian,
                context: context.0,
                adjust,
            },
            ReturnBoundary::Link { reg, context } => Boundary::Link {
                reg,
                context: context.0,
            },
            ReturnBoundary::Interwork { reg } => Boundary::Interwork { reg },
            ReturnBoundary::IrReturn => Boundary::IrReturn,
        };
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
                let boundary = match exits.boundary {
                    Boundary::StackSlot { sp, offset, width, endian, context, adjust } => ReturnBoundary::StackSlot {
                        sp, offset, width, endian, context: ir_core::ast::ContextId(context), adjust,
                    },
                    Boundary::Link { reg, context } => ReturnBoundary::Link { reg, context: ir_core::ast::ContextId(context) },
                    Boundary::Interwork { reg } => ReturnBoundary::Interwork { reg },
                    Boundary::IrReturn => ReturnBoundary::IrReturn,
                };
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
impl Domain {
    pub fn key(&self) -> Key<MapTag> {
        let mut e = Encoder::new(b"verification-domain");
        e.seq(&self.registers, |e, (r, w, lo, hi)| {
            e.u16(r.0);
            e.u16(w.bits());
            e.u64(*lo);
            e.u64(*hi)
        });
        e.seq(&self.regions, |e, r| {
            e.u64(r.base);
            e.tag(match r.kind {
                RegionKind::Ram => 0,
                RegionKind::ReadOnly => 1,
                RegionKind::ObservedRam => 2,
                RegionKind::MmioWrite => 3,
            });
            e.seq(&r.bytes, |e, (v, f)| {
                e.tag(*v);
                e.tag(*f)
            })
        });
        e.tag(self.gba as u8);
        e.option(self.target, |e, pc| e.address(pc.into()));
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
            Self::Memory(a, w, endian) | Self::EntryMemory(a, w, endian) => {
                e.tag(if matches!(self, Self::Memory(..)) {
                    3
                } else {
                    4
                });
                e.u64(*a);
                e.u16(w.bits());
                e.endian(*endian)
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
                Input::Memory(a,w,endian) => { e.tag(1); e.u64(*a); e.u16(w.bits()); e.endian(*endian) }
                Input::Constant(w,b) => { e.tag(2); e.u16(w.bits()); e.bytes(b) }
            });
        }
        e.seq(&self.outputs, |e,(a,b)| {
            for out in [a,b] {
                match out {
                    Output::Register(r) => { e.tag(0); e.u16(r.0) }
                    Output::Memory(a,w,endian) => { e.tag(1); e.u64(*a); e.u16(w.bits()); e.endian(*endian) }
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
