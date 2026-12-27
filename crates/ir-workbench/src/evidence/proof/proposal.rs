//! Strict v2 wire boundary. Deserializing or checking these records never
//! constructs an authenticated observation or a verified claim.
use super::hex;
use super::{Address, AxiomFile, AxiomSpec, SiteBindingSpec};
use crate::evidence::Exclusion;
use crate::evidence::UntrustedProposal;
use ir_protocol::{
    AddrSpan, ChaseEnd, ChaseMode, ContextId, Coord, Endian, ImageContract, MachineTarget,
    MemSpanQuery, Placement, RegId, StateQuery,
};
use ir_protocol::{Completeness, TargetAddr, TransferKind, TruncationReason};
use ir_runtime::journal::{BranchCause, Gap};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    num::NonZeroU64,
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Coordinate {
    pub context: u32,
    #[serde(with = "address")]
    pub addr: u64,
}
impl From<Coord> for Coordinate {
    fn from(c: Coord) -> Self {
        Self {
            context: c.context,
            addr: c.addr,
        }
    }
}
impl From<Coordinate> for Coord {
    fn from(c: Coordinate) -> Self {
        Self {
            context: c.context,
            addr: c.addr,
        }
    }
}
impl From<Coordinate> for Address {
    fn from(c: Coordinate) -> Self {
        Coord::from(c).into()
    }
}
impl From<Address> for Coordinate {
    fn from(a: Address) -> Self {
        Coord::from(a).into()
    }
}
mod address {
    use serde::{Deserialize, Deserializer, Serializer, de::Error};
    pub fn serialize<S: Serializer>(value: &u64, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&format_args!("{value:#x}"))
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u64, D::Error> {
        let text = String::deserialize(d)?;
        let digits = text
            .strip_prefix("0x")
            .filter(|s| s.bytes().all(|b| b.is_ascii_hexdigit()))
            .ok_or_else(|| D::Error::custom("expected 0x-prefixed coordinate"))?;
        u64::from_str_radix(digits, 16).map_err(D::Error::custom)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Span {
    #[serde(with = "address")]
    start: u64,
    len: u64,
}
impl From<AddrSpan> for Span {
    fn from(s: AddrSpan) -> Self {
        Self {
            start: s.start,
            len: s.len,
        }
    }
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Image {
    isa: String,
    abi: String,
    sha1: String,
    #[serde(with = "address")]
    static_base: u64,
    #[serde(with = "address")]
    runtime_base: u64,
    mapping_spans: Vec<Span>,
}
impl Image {
    fn contract(&self) -> Result<ImageContract, String> {
        let target = [
            MachineTarget::X86_SYSV,
            MachineTarget::X86_WIN64,
            MachineTarget::GBA,
            MachineTarget::MIPS_O32,
        ]
        .into_iter()
        .find(|t| t.identity() == (self.isa.as_str(), self.abi.as_str()))
        .ok_or("unknown proposal machine")?;
        let placement = Placement {
            static_base: self.static_base,
            runtime_base: self.runtime_base,
            mapping_spans: self
                .mapping_spans
                .iter()
                .map(|s| AddrSpan {
                    start: s.start,
                    len: s.len,
                })
                .collect(),
        };
        placement.validate().map_err(|e| e.to_string())?;
        if placement.mapping_spans.is_empty() {
            return Err("missing proposal mapping".into());
        }
        Ok(ImageContract {
            target,
            sha1: self.sha1.parse().map_err(|_| "invalid proposal digest")?,
            placement,
        })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Register {
    id: u16,
    width: u16,
    little_endian_hex: String,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Memory {
    #[serde(with = "address")]
    addr: u64,
    hex: String,
    writable: bool,
}
#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Query {
    Absolute {
        span: Span,
    },
    RegRelative {
        reg: u16,
        offset: i64,
        len: u32,
    },
    PointerChase {
        reg: u16,
        offsets: Vec<i64>,
        required: bool,
        node_len: u32,
        width: u16,
        little_endian: bool,
        offset: i64,
        len: u32,
    },
}
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum End {
    Null,
    DepthLimit,
    Unavailable(u64),
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Seed {
    id: NonZeroU64,
    branch: u64,
    at: u64,
    mapping: u64,
    entry: Coordinate,
    epoch: u64,
    query_regs: Vec<u16>,
    query_memory: Vec<Query>,
    registers: Vec<Register>,
    memory: Vec<Memory>,
    chase_ends: Vec<End>,
}
impl Seed {
    fn validate_query(&self, contract: &ImageContract) -> Result<(), String> {
        let target = contract.target;
        let mut query = StateQuery {
            regs: self.query_regs.iter().copied().map(RegId).collect(),
            mem_spans: Vec::with_capacity(self.query_memory.len()),
        };
        let address_reg = |id| {
            let reg = RegId(id);
            target
                .bank()
                .width(reg)
                .filter(|w| w.bits() <= 64)
                .map(|_| reg)
                .ok_or("invalid query address register")
        };
        for span in &self.query_memory {
            query.mem_spans.push(match span {
                Query::Absolute { span } => MemSpanQuery::Absolute(AddrSpan {
                    start: span.start,
                    len: span.len,
                }),
                Query::RegRelative { reg, offset, len } => {
                    if *len == 0 {
                        return Err("empty relative memory query".into());
                    }
                    MemSpanQuery::RegRelative {
                        reg: address_reg(*reg)?,
                        offset: *offset,
                        len: *len,
                    }
                }
                Query::PointerChase {
                    reg,
                    offsets,
                    required,
                    node_len,
                    width,
                    little_endian,
                    offset,
                    len,
                } => MemSpanQuery::PointerChase {
                    reg: address_reg(*reg)?,
                    offsets: offsets.clone(),
                    node_len: *node_len,
                    width: super::parse_width(*width)?,
                    mode: if *required {
                        ChaseMode::Required
                    } else {
                        ChaseMode::ReadablePrefix
                    },
                    endian: if *little_endian {
                        Endian::Little
                    } else {
                        Endian::Big
                    },
                    offset: *offset,
                    len: *len,
                },
            });
        }
        let decode = |hex: &str| -> Result<Vec<u8>, String> {
            if hex.is_empty()
                || !hex.len().is_multiple_of(2)
                || !hex.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err("invalid entry seed bytes".into());
            }
            (0..hex.len())
                .step_by(2)
                .map(|i| {
                    u8::from_str_radix(&hex[i..i + 2], 16)
                        .map_err(|_| "invalid entry seed hex".to_string())
                })
                .collect()
        };
        let mut regs = BTreeMap::new();
        for r in &self.registers {
            let id = RegId(r.id);
            let width = target
                .bank()
                .width(id)
                .filter(|w| w.bits() == r.width)
                .ok_or("invalid seed register")?;
            let bytes = decode(&r.little_endian_hex)?;
            if bytes.len() != usize::from(r.width.div_ceil(8))
                || !r.width.is_multiple_of(8) && bytes[bytes.len() - 1] >> (r.width % 8) != 0
                || regs
                    .insert(id, ir_protocol::Bits::from_le_bytes(width, &bytes))
                    .is_some()
            {
                return Err("invalid or duplicate seed register".into());
            }
        }
        let entry = Coord::from(self.entry);
        ir_protocol::validate_regs(target, &regs).map_err(|e| e.to_string())?;
        ir_protocol::validate_position(target, entry, &regs, Some(&contract.placement))
            .map_err(|e| e.to_string())?;
        let mut mem = ir_protocol::MemoryMap::default();
        let mut end = 0;
        for m in &self.memory {
            if m.addr < end {
                return Err("overlapping or unordered seed memory permissions".into());
            }
            let bytes = decode(&m.hex)?;
            end = m
                .addr
                .checked_add(bytes.len() as u64)
                .ok_or("wrapping seed memory")?;
            mem.insert(m.addr, bytes, m.writable)
                .map_err(|e| e.to_string())?;
        }
        let chase_ends = self
            .chase_ends
            .iter()
            .map(|end| match end {
                End::Null => ChaseEnd::Null,
                End::DepthLimit => ChaseEnd::DepthLimit,
                End::Unavailable(addr) => ChaseEnd::Unavailable(*addr),
            })
            .collect();
        query
            .validate_result(&ir_protocol::PartialState {
                location: entry.into(),
                epoch: ir_protocol::Epoch(self.epoch),
                regs,
                mem,
                chase_ends,
            })
            .map_err(|e| format!("invalid entry seed query: {e}"))
    }
}

fn registers(regs: &BTreeMap<ir_protocol::RegId, ir_protocol::Bits>) -> Vec<Register> {
    regs.iter()
        .map(|(r, v)| Register {
            id: r.0,
            width: v.width().bits(),
            little_endian_hex: hex(&v.to_le_bytes()),
        })
        .collect()
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Cause {
    Root,
    Restore {
        checkpoint: u64,
    },
    Mutation {
        registers: Vec<Register>,
        memory: Vec<(u64, String)>,
        inputs: BTreeMap<u32, u64>,
    },
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Ancestor {
    branch: u64,
    start: u64,
    through: u64,
    cause: Cause,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Interval {
    after: u64,
    through: u64,
}
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Loss {
    StepLimit,
    EventLimit,
    RetentionLimit,
    InvalidDrain,
    Transport,
    OmittedProjections,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct LossRecord {
    through: u64,
    reason: Loss,
    omitted_projections: usize,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Coverage {
    complete: bool,
    losses: Vec<LossRecord>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Dispatch {
    branch: u64,
    owner: Coordinate,
    site: Coordinate,
    targets: Vec<Coordinate>,
    occurrences: Vec<u64>,
}
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Kind {
    DirectCall,
    IndirectCall,
    IndirectJump,
    CallSample,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Excluded {
    branch: u64,
    occurrence: u64,
    probe_id: u64,
    owner: Option<Coordinate>,
    site: Coordinate,
    kind: Kind,
    destination: Coordinate,
    external: bool,
    reason: Exclusion,
}
#[derive(Serialize, Deserialize)]
enum Format {
    #[serde(rename = "custom-ir-proof-propose-v2")]
    V2,
}
#[derive(Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    #[default]
    UntrustedProposal,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProposeRequest {
    format: Format,
    #[serde(default)]
    epistemic_status: Status,
    label: Option<String>,
    candidate_spec_ir: Option<String>,
    image: Option<Image>,
    session: Option<NonZeroU64>,
    branch: Option<NonZeroU64>,
    interval: Option<Interval>,
    #[serde(default)]
    ancestry: Vec<Ancestor>,
    #[serde(default)]
    dispatches: Vec<Dispatch>,
    #[serde(default)]
    excluded: Vec<Excluded>,
    completeness: Option<Coverage>,
    seed: Option<Seed>,
}

pub fn render_proposal(p: &UntrustedProposal<'_>, label: Option<String>) -> Result<Value, String> {
    let c = p.image();
    let (isa, abi) = c.target.identity();
    let image = Image {
        isa: isa.into(),
        abi: abi.into(),
        sha1: c.sha1.to_string(),
        static_base: c.placement.static_base,
        runtime_base: c.placement.runtime_base,
        mapping_spans: c
            .placement
            .mapping_spans
            .iter()
            .copied()
            .map(Into::into)
            .collect(),
    };
    let l = p.lineage();
    let tip = l.interval.through;
    let ancestry = l
        .ancestry
        .iter()
        .map(|(b, limit)| Ancestor {
            branch: b.id.get(),
            start: b.start.sequence.get(),
            through: limit.sequence.get(),
            cause: match &b.cause {
                BranchCause::Root => Cause::Root,
                BranchCause::Restore(id) => Cause::Restore { checkpoint: id.0 },
                BranchCause::Mutation { delta, .. } => Cause::Mutation {
                    registers: registers(&delta.regs),
                    memory: delta
                        .mem
                        .iter()
                        .map(|(at, bytes)| (*at, hex(bytes)))
                        .collect(),
                    inputs: delta.inputs.clone(),
                },
            },
        })
        .collect();
    let losses = l
        .segments
        .iter()
        .filter_map(|s| {
            let reason = match (s.gap, s.completeness) {
                (Some(Gap::Transport), _) => Loss::Transport,
                (Some(Gap::InvalidDrain), _) => Loss::InvalidDrain,
                (Some(Gap::RetentionLimit), _) => Loss::RetentionLimit,
                (_, Completeness::Truncated(TruncationReason::StepLimit)) => Loss::StepLimit,
                (_, Completeness::Truncated(TruncationReason::EventLimit)) => Loss::EventLimit,
                (_, Completeness::Complete) if s.omitted_projections > 0 => {
                    Loss::OmittedProjections
                }
                (_, Completeness::Complete) => return None,
            };
            Some(LossRecord {
                through: s.through.sequence.get(),
                reason,
                omitted_projections: s.omitted_projections,
            })
        })
        .collect();
    let dispatches = p
        .dispatches()
        .iter()
        .map(|d| Dispatch {
            branch: d.branch.get(),
            owner: d.owner.into(),
            site: d.site.into(),
            targets: d.targets.iter().copied().map(Into::into).collect(),
            occurrences: d.occurrences.iter().map(|c| c.sequence.get()).collect(),
        })
        .collect();
    let excluded = p
        .excluded()
        .iter()
        .map(|e| {
            let (destination, external) = match e.destination {
                TargetAddr::Module(c) => (c.into(), false),
                TargetAddr::External { context, addr } => (Coordinate { context, addr }, true),
            };
            let kind = match e.kind {
                None => Kind::CallSample,
                Some(TransferKind::DirectCall) => Kind::DirectCall,
                Some(TransferKind::IndirectCall) => Kind::IndirectCall,
                Some(TransferKind::IndirectJump) => Kind::IndirectJump,
            };
            Excluded {
                branch: e.cursor.branch.get(),
                occurrence: e.cursor.sequence.get(),
                probe_id: e.probe.0,
                owner: e.owner.map(Into::into),
                site: e.site.into(),
                kind,
                destination,
                external,
                reason: e.reason,
            }
        })
        .collect();
    let seed = p.seed().map(|s| Seed {
        id: NonZeroU64::new(s.id.get()).expect("checked snapshot"),
        branch: s.at.branch.get(),
        at: s.at.sequence.get(),
        mapping: s.mapping.get(),
        entry: s.state.module_coord().expect("selected module seed").into(),
        epoch: s.state.epoch.0,
        query_regs: s.query.regs.iter().map(|r| r.0).collect(),
        query_memory: s
            .query
            .mem_spans
            .iter()
            .map(|q| match q {
                MemSpanQuery::Absolute(span) => Query::Absolute {
                    span: (*span).into(),
                },
                MemSpanQuery::RegRelative { reg, offset, len } => Query::RegRelative {
                    reg: reg.0,
                    offset: *offset,
                    len: *len,
                },
                MemSpanQuery::PointerChase {
                    reg,
                    offsets,
                    mode,
                    node_len,
                    width,
                    endian,
                    offset,
                    len,
                } => Query::PointerChase {
                    reg: reg.0,
                    offsets: offsets.clone(),
                    required: *mode == ChaseMode::Required,
                    node_len: *node_len,
                    width: width.bits(),
                    little_endian: *endian == Endian::Little,
                    offset: *offset,
                    len: *len,
                },
            })
            .collect(),
        registers: registers(&s.state.regs),
        memory: s
            .state
            .mem
            .segments()
            .map(|(addr, m)| Memory {
                addr,
                hex: hex(&m.bytes),
                writable: m.writable,
            })
            .collect(),
        chase_ends: s
            .state
            .chase_ends
            .iter()
            .map(|end| match end {
                ChaseEnd::Null => End::Null,
                ChaseEnd::DepthLimit => End::DepthLimit,
                ChaseEnd::Unavailable(n) => End::Unavailable(*n),
            })
            .collect(),
    });
    run_propose(ProposeRequest {
        format: Format::V2,
        epistemic_status: Status::UntrustedProposal,
        label,
        candidate_spec_ir: None,
        image: Some(image),
        session: NonZeroU64::new(tip.session.get()),
        branch: NonZeroU64::new(tip.branch.get()),
        interval: Some(Interval {
            after: l.interval.after.sequence.get(),
            through: tip.sequence.get(),
        }),
        ancestry,
        dispatches,
        excluded,
        completeness: Some(Coverage {
            complete: p.complete(),
            losses,
        }),
        seed,
    })
}

impl ProposeRequest {
    pub fn validate(&self) -> Result<(), String> {
        if let Some(ir) = &self.candidate_spec_ir {
            let parsed = ir_core::text::parse(ir).map_err(|e| format!("candidate_spec_ir: {e}"))?;
            ir_core::verified::OwnedVerifiedFunction::verify(parsed)
                .map_err(|e| format!("candidate_spec_ir: {e}"))?;
        }
        let Some(image) = &self.image else {
            if self.candidate_spec_ir.is_none()
                || self.session.is_some()
                || self.branch.is_some()
                || self.interval.is_some()
                || !self.ancestry.is_empty()
                || !self.dispatches.is_empty()
                || !self.excluded.is_empty()
                || self.seed.is_some()
                || self.completeness.is_some()
            {
                return Err("dynamic proposal requires image and lineage; for an IR-only proposal supply candidate_spec_ir without runtime metadata".into());
            }
            return Ok(());
        };
        let contract = image.contract()?;
        let valid = |c: Coordinate| {
            contract.placement.module_rva(c.addr).is_some()
                && contract
                    .target
                    .pc(ContextId(c.context), c.addr)
                    .is_ok_and(|at| at.address() == c.into())
        };
        let interval = self.interval.as_ref().ok_or("missing execution interval")?;
        let coverage = self.completeness.as_ref().ok_or("missing completeness")?;
        let mut previous = (0, 0);
        for a in &self.ancestry {
            if a.branch <= previous.0
                || a.start <= previous.1
                || a.start > a.through
                || matches!(a.cause, Cause::Root) != (previous.0 == 0)
                || previous.0 == 0 && (a.branch, a.start) != (1, 1)
            {
                return Err("invalid ancestry: start with root branch 1 at sequence 1, then list increasing branches with non-overlapping sequence ranges".into());
            }
            previous = (a.branch, a.through);
        }
        let on_path = |n: u64| {
            self.ancestry
                .iter()
                .find(|a| (a.start..=a.through).contains(&n))
        };
        let occurrence =
            |b, n| n > interval.after && on_path(n).is_some_and(|a| a.branch == b && n > a.start);
        if self.session.is_none()
            || self.branch.map(NonZeroU64::get) != Some(previous.0)
            || interval.through != previous.1
            || on_path(interval.after).is_none()
            || coverage.complete != coverage.losses.is_empty()
            || coverage
                .losses
                .iter()
                .any(|r| r.through <= interval.after || on_path(r.through).is_none())
        {
            return Err("invalid proposal lineage or coverage: check session, final branch, interval and losses against ancestry; complete must mean no losses".into());
        }
        let mut blocked = BTreeSet::new();
        for e in &self.excluded {
            if !occurrence(e.branch, e.occurrence) {
                return Err("excluded occurrence outside selection".into());
            }
            if e.external || matches!(e.kind, Kind::IndirectCall) {
                blocked.insert(e.site);
            }
        }
        let mut seen = BTreeSet::new();
        for d in &self.dispatches {
            if !valid(d.owner)
                || !valid(d.site)
                || d.targets.is_empty()
                || !d.targets.iter().copied().all(valid)
                || d.occurrences.is_empty()
                || d.occurrences.iter().any(|&n| !occurrence(d.branch, n))
                || !d.targets.windows(2).all(|p| p[0] < p[1])
                || !d.occurrences.windows(2).all(|p| p[0] < p[1])
                || blocked.contains(&d.site)
                || !seen.insert((d.branch, d.site))
            {
                return Err("invalid, ambiguous or incomplete dispatch domain: check image coordinates and exclusions; use one record per branch and site with nonempty, strictly increasing targets and in-range occurrences".into());
            }
        }
        if let Some(s) = &self.seed {
            s.validate_query(&contract)?;
            if !valid(s.entry)
                || s.mapping == 0
                || s.at > interval.after
                || interval.after >= interval.through
                || on_path(s.at).is_none_or(|a| a.branch != s.branch)
                || self
                    .ancestry
                    .iter()
                    .any(|a| a.start > s.at && matches!(a.cause, Cause::Mutation { .. }))
                || coverage
                    .losses
                    .iter()
                    .any(|r| !matches!(r.reason, Loss::StepLimit) || r.omitted_projections != 0)
            {
                return Err("invalid entry seed".into());
            }
        }
        Ok(())
    }

    pub fn bindings(
        self,
        program: &ir_sat::receipt::Program,
        elf: &ir_image::elf::Executable,
    ) -> Result<AxiomFile, String> {
        self.validate()?;
        let image = self.image.ok_or("binding requires a runtime proposal with an image; candidate_spec_ir alone cannot bind call sites")?;
        let contract = image.contract()?;
        let placement = elf.placement();
        if program.stack_abi().is_none()
            || program.machine().target() != contract.target
            || image.sha1 != elf.digest
            || program
                .machine_body()
                .is_none_or(|body| body.base != elf.base)
            || !crate::evidence::matches_mapping(&contract.placement, &placement)
        {
            return Err("unsupported binary ABI or mismatched proposal image/placement".into());
        }
        let translate = |c: Coordinate| -> Result<Coordinate, String> {
            let addr = contract
                .placement
                .module_rva(c.addr)
                .and_then(|rva| elf.base.checked_add(rva))
                .ok_or("dispatch coordinate outside image")?;
            if !matches!(
                placement.classify(arch_common::RuntimeVa(addr)),
                arch_common::MappedAddress::Static(_)
            ) || contract.target.pc(ContextId(c.context), addr).is_err()
            {
                return Err("invalid translated dispatch coordinate".into());
            }
            Ok(Coordinate { addr, ..c })
        };
        // Branches retain their own occurrences in the proposal. A binary
        // call has one premise across the selected lineage, not one per branch.
        let mut groups = BTreeMap::<_, BTreeSet<_>>::new();
        for d in self.dispatches {
            let owner = translate(d.owner)?;
            if Address::from(owner) != program.entry() {
                return Err("dispatch owner does not match bound program".into());
            }
            let targets = groups.entry((owner, translate(d.site)?)).or_default();
            for target in d.targets {
                targets.insert(translate(target)?);
            }
        }
        let mut file = AxiomFile {
            axioms: Vec::new(),
            sites: Vec::new(),
        };
        for (i, ((_, site), targets)) in groups.into_iter().enumerate() {
            let label = format!("observed_dispatch_{i}");
            file.sites.push(SiteBindingSpec {
                call: Some(site),
                target: None,
                axiom: label.clone(),
                arg_regs: vec![],
                result_regs: vec![],
            });
            file.axioms.push(AxiomSpec::ConditionalDispatch {
                label,
                domain: 1000,
                id: i as u64 + 1,
                site,
                targets: targets.into_iter().collect(),
            });
        }
        Ok(file)
    }
}

pub fn run_propose(request: ProposeRequest) -> Result<Value, String> {
    request.validate()?;
    serde_json::to_value(request).map_err(|e| e.to_string())
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::evidence::{SelectionRequest, propose, select};
    use ir_image::{AdmissionPolicy, ImageSource, PlacementRequest, admit};
    use ir_protocol::{
        Epoch, EventPayload, MemoryMap, PartialState, ProbeId, RuntimeEvent, StateQuery,
    };
    use ir_runtime::journal::{EventJournal, SessionId};
    use serde_json::json;

    fn seeded_proposal() -> Result<Value, Box<dyn std::error::Error>> {
        let mut rom = vec![0; 0x1020];
        rom[..4].copy_from_slice(&0x8037_1240_u32.to_be_bytes());
        rom[8..12].copy_from_slice(&0x1000_u32.to_be_bytes());
        rom[0x1000..0x1004].copy_from_slice(&0x0320_f809_u32.to_be_bytes()); // jalr $ra, $t9; nop
        let image = admit(
            ImageSource::N64(rom),
            PlacementRequest::default(),
            AdmissionPolicy::default(),
        )?;
        let contract = ImageContract {
            target: image.target(),
            sha1: image.digest().parse()?,
            placement: Placement {
                static_base: 0x1000,
                runtime_base: 0x1000,
                mapping_spans: vec![AddrSpan::new(0x1000, 0x20)?],
            },
        };
        let mut journal = EventJournal::new_with_attestation(
            SessionId::FIRST,
            contract,
            vec![],
            ir_protocol::AttestationReport::verified_interval(0x20),
        )?;
        let src = Coord {
            context: 0,
            addr: 0x1000,
        };
        let seed = journal.capture(
            StateQuery::default(),
            PartialState {
                location: src.into(),
                chase_ends: vec![],
                regs: Default::default(),
                mem: MemoryMap::default(),
                epoch: Epoch(0),
            },
        )?;
        let rows = [0, 1].map(|context| RuntimeEvent {
            epoch: Epoch(context.into()),
            probe_id: ProbeId(7),
            payload: EventPayload::Transfer {
                src,
                dst: Coord {
                    context,
                    addr: 0x1010,
                }
                .into(),
                owner: Some(src),
                kind: TransferKind::IndirectCall,
                vptr: None,
                vptr_offset: None,
            },
        });
        journal.append(rows.into(), None, Completeness::Complete, None)?;
        let selection = select(
            &journal,
            SelectionRequest {
                seed: Some((seed, src)),
                ..Default::default()
            },
        )?;
        Ok(render_proposal(&propose(selection, &image)?, None)?)
    }

    #[test]
    fn imported_seed_checks_query_geometry_and_chase_termination()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut out = seeded_proposal()?;
        let check = |v: &Value| run_propose(serde_json::from_value(v.clone()).expect("wire"));
        out["seed"]["query_memory"] =
            json!([{"kind":"absolute","span":{"start":"0x1000","len":0}}]);
        assert!(check(&out).is_err());
        out["seed"]["query_memory"][0]["span"]["len"] = json!(4);
        assert!(check(&out).is_err(), "empty capture");
        out["seed"]["memory"] = json!([{"addr":"0x1000","hex":"0102","writable":false},
            {"addr":"0x1002","hex":"0304","writable":true}]);
        assert_eq!(check(&out)?, out);
        out["seed"]["memory"][1]["addr"] = json!("0x1001");
        assert!(check(&out).is_err(), "conflicting permissions");
        out["seed"]["memory"] = json!([]);
        out["seed"]["query_memory"] = json!([]);
        out["seed"]["chase_ends"] = json!(["null"]);
        assert!(check(&out).is_err());
        out["seed"]["query_memory"] = json!([{"kind":"pointer_chase","reg":1,"offsets":[0],"required":true,
            "node_len":4,"width":32,"little_endian":false,"offset":0,"len":4}]);
        out["seed"]["chase_ends"] = json!([]);
        assert!(check(&out).is_err());
        out["seed"]["chase_ends"] = json!([{"unavailable":4096}]);
        assert!(check(&out).is_err());
        out["seed"]["query_memory"][0]["required"] = json!(false);
        assert!(check(&out).is_err(), "unbound chase root");
        out["seed"]["registers"] =
            json!([{"id":1,"width":64,"little_endian_hex":"0010000000000000"}]);
        assert_eq!(check(&out)?, out);
        out["seed"]["query_memory"][0]["width"] = json!(1);
        assert!(check(&out).is_err());
        Ok(())
    }

    #[test]
    fn same_pc_different_contexts_survive_journal_proposal_and_wire_import()
    -> Result<(), Box<dyn std::error::Error>> {
        let out = seeded_proposal()?;
        assert_eq!(
            out["dispatches"][0]["targets"],
            json!([{"context":0,"addr":"0x1010"},{"context":1,"addr":"0x1010"}])
        );
        assert_eq!(out["dispatches"][0]["occurrences"], json!([2, 3]));
        assert_eq!(out["seed"]["entry"], json!({"context":0,"addr":"0x1000"}));
        assert_eq!(run_propose(serde_json::from_value(out.clone())?)?, out);
        let mut malformed = out.clone();
        malformed["dispatches"][0]["targets"][0] = json!("0x1010");
        assert!(serde_json::from_value::<ProposeRequest>(malformed).is_err());
        let mut late = out;
        late["seed"]["at"] = json!(3);
        assert!(run_propose(serde_json::from_value(late)?).is_err());
        Ok(())
    }
}
