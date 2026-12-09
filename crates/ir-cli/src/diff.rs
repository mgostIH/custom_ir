//! Compare snapshot evidence, not the semantics of the binaries.
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fmt,
    fs::File,
    io::{self, BufReader, Write},
    path::Path,
};

use ir_analysis::Pc;
use ir_index::{
    Access, CallerArgument, CodePtrConditions, DispatchSlot, FLAGS, FunctionSummary, Header, Index, IndirectRecord,
    LinkModeEffects, ObjectName, OriginKind, OutWrite, PlaceRoot, RegisterFact, RelativePlaces, RemainderUse,
    ReturnPlace, ReturnRemainder, UnknownCause, UnknownCauses,
};
use serde::Serialize;

pub(super) const USAGE: &str = "\
Usage: custom-ir diff A.index B.index [--format text|json] [--summary [--top N]]

Compare two index snapshots of the same ISA, without lifting or loading a ROM.
In the same image, match functions by entry (including context). Otherwise, match
unique symbol names first; use exact entries for remaining equal names or when
at least one label is synthetic. No fuzzy matching of relocated stripped code.
Compare touch geometry rather than witness PCs, normalizing shared object names
across images. Indirect sites pair by position relative to the function, then by
kind only when unique among remaining sites, comparing targets, provenance
conditions and dispatch slots. Indexed targets use function matches;
other targets keep their raw PCs. Effect flags and local unknown memory causes
compare per row. Proved return values compare per register, with the link mode
they are conditional on; return
origins compare per register as the set of places. Known-caller argument evidence
compares per register: its constants and origin bases are named like touches, its
bounds are the raw values of each image. Rendered structural type signatures
(input_types, output_types, shapes) are totaled across matched rows without
counting toward changed_functions. Deltas are structural evidence, not
equivalence.
  --summary   Totals only: per flag the rows that have it in each snapshot and the
              matched rows that gained or lost it, per kind of fact the changed rows
              and items, the via_call witness totals, and the most changed functions
  --top N     Functions listed by --summary (default 10; 0 lists none)";

pub(super) fn run(args: &[OsString], mut out: impl Write) -> Result<(), String> {
    let (mut paths, mut format, mut summary, mut top) = (Vec::new(), "text", false, None);
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        match arg.to_str() {
            Some("--format") => format = match rest.next().and_then(|value| value.to_str()) {
                Some("text") => "text",
                Some("json") => "json",
                other => return Err(format!("expected --format text or json, got {other:?}")),
            },
            Some("--summary") => summary = true,
            Some("--top") => top = Some(rest.next().and_then(|value| value.to_str()?.parse::<usize>().ok())
                .ok_or("--top requires a count")?),
            _ if arg.as_encoded_bytes().starts_with(b"-") => return Err(USAGE.into()),
            _ => paths.push(arg),
        }
    }
    let [a, b] = paths.as_slice() else { return Err(USAGE.into()) };
    if top.is_some() && !summary {
        return Err("--top requires --summary".into());
    }
    let load = |path: &OsString| {
        let file = File::open(Path::new(path)).map_err(|e| format!("open index {path:?}: {e}"))?;
        Index::read(BufReader::new(file)).map_err(|e| format!("read index {path:?}: {e}"))
    };
    let (before, after) = (load(a)?, load(b)?);
    let diff = compare(&before, &after)?;
    let io = |e: io::Error| e.to_string();
    match (summary, format == "json") {
        (true, json) => {
            let summary = Summary::new(&diff, &before, &after, top.unwrap_or(10));
            if json {
                serde_json::to_writer_pretty(&mut out, &summary).map_err(|e| e.to_string())?;
                writeln!(out).map_err(io)
            } else {
                summary.text(&mut out).map_err(io)
            }
        }
        (false, true) => {
            serde_json::to_writer_pretty(&mut out, &diff).map_err(|e| e.to_string())?;
            writeln!(out).map_err(io)
        }
        (false, false) => diff.text(&mut out).map_err(io),
    }
}

#[derive(Clone, Copy, Serialize)]
struct FunctionId<'a> {
    name: &'a str,
    entry: Pc,
}

impl<'a> From<&'a FunctionSummary> for FunctionId<'a> {
    fn from(f: &'a FunctionSummary) -> Self {
        Self { name: &f.name, entry: f.entry }
    }
}

impl fmt::Display for FunctionId<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{}@{}", self.name, self.entry)
    }
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
enum FunctionMatch { Name, Entry }

fn symbol(f: &FunctionSummary) -> Option<&str> {
    let name = f.name.trim();
    if name.is_empty() { return None; }
    let generated = name.strip_prefix("sub_").and_then(|s| s.split_once('_'))
        .is_some_and(|(ctx, pc)| ctx.parse() == Ok(f.entry.0) && u64::from_str_radix(pc, 16) == Ok(f.entry.1));
    let address_label = name.strip_prefix("0x")
        .is_some_and(|pc| u64::from_str_radix(pc, 16) == Ok(f.entry.1));
    (!generated && !address_label).then_some(name)
}

/// The map distinguishes absent keys from ambiguous ones.
fn unique<K: Ord, V>(items: impl IntoIterator<Item = (K, V)>) -> BTreeMap<K, Option<V>> {
    let mut keys = BTreeMap::new();
    for (key, value) in items {
        keys.entry(key).and_modify(|v| *v = None).or_insert(Some(value));
    }
    keys
}

#[derive(Serialize)]
struct Change<T> { before: T, after: T }

fn changed<T: PartialEq>(before: T, after: T) -> Option<Change<T>> {
    (before != after).then_some(Change { before, after })
}

#[derive(Serialize)]
struct Delta<T> { removed: Vec<T>, added: Vec<T> }

impl<T> Delta<T> {
    fn is_empty(&self) -> bool { self.removed.is_empty() && self.added.is_empty() }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(untagged)]
enum Location<'a> {
    Object { object: &'a str, displacement: u64 },
    Absolute { address: u64 },
}

impl fmt::Display for Location<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Object { object, displacement: 0 } => write!(out, "{object}"),
            Self::Object { object, displacement } => write!(out, "{object}+{displacement:#x}"),
            Self::Absolute { address } => write!(out, "{address:#x}"),
        }
    }
}

type Objects<'a> = BTreeMap<u64, Option<&'a ObjectName>>;

fn locate<'a>(objects: &Objects<'a>, address: u64) -> Location<'a> {
    // Use the nearest shared symbol base only if it is unambiguous and either
    // exact or known to cover the address; a zero-size label covers only itself.
    if let Some((&base, Some(object))) = objects.range(..=address).next_back() {
        let displacement = address - base;
        if displacement == 0 || displacement < object.size {
            return Location::Object { object: &object.name, displacement };
        }
    }
    Location::Absolute { address }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Touch<'a> {
    location: Location<'a>,
    via_call: bool,
    cell: bool,
    write: bool,
    width: u16,
    offset: i64,
    stride: i64,
    bounds: Option<(u64, u64)>,
    field_offset: Option<i64>,
    cell_width: Option<u16>,
    index_kind: Option<&'a str>,
    address_bits: u16,
    arithmetic: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    places: Option<u8>,
}

fn touches<'a>(f: &'a FunctionSummary, objects: &Objects<'a>, access_places: bool) -> BTreeSet<Touch<'a>> {
    let touch = |a: &'a Access, via_call: bool| Touch {
        location: locate(objects, a.base), via_call, cell: a.cell, write: a.write, width: a.width,
        offset: a.offset, stride: a.stride, bounds: a.bounds, field_offset: a.field_offset,
        cell_width: a.cell_width, index_kind: a.index_kind.as_deref(), address_bits: a.address_bits,
        arithmetic: &a.arithmetic,
        places: (access_places && !via_call && a.places != 0).then_some(a.places),
    };
    f.accesses.iter().map(|a| touch(a, false))
        .chain(f.delegated_accesses.iter().map(|a| touch(&a.access, true))).collect()
}

impl fmt::Display for Touch<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let base = self.location;
        let use_ = if self.write { "write" } else { "read" };
        let kind = if self.cell { "pointer-cell" } else { "global" };
        write!(out, "{use_} bv{} {kind} {base}", self.width)?;
        if self.offset != 0 {
            let sign = if self.offset < 0 { '-' } else { '+' };
            write!(out, " offset={sign}{:#x}", self.offset.unsigned_abs())?;
        }
        if self.stride != 0 { write!(out, " stride={}", self.stride)?; }
        if let Some((lo, hi)) = self.bounds { write!(out, " index={lo}..={hi}")?; }
        if let Some(kind) = self.index_kind { write!(out, " index-kind={kind}")?; }
        if let Some(field) = self.field_offset { write!(out, " field={field:+}")?; }
        if let Some(width) = self.cell_width { write!(out, " cell=bv{width}")?; }
        if let Some(places) = self.places { write!(out, " places={places}")?; }
        if self.via_call { write!(out, " via call")?; }
        write!(out, " [{} bv{}]", self.arithmetic, self.address_bits)
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Position { Source(u32, i128), Block(u32), Unknown }

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum TargetKey { Matched(Pc), Raw(Pc) }

#[derive(Clone, Copy, Serialize)]
struct Target<'a> {
    entry: Pc,
    name: Option<&'a str>,
}

impl fmt::Display for Target<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(name) = self.name { write!(out, "{name}@")?; }
        fmt::Display::fmt(&self.entry, out)
    }
}

type Entries<'a> = BTreeMap<Pc, &'a FunctionSummary>;

struct Side<'a> {
    entries: Entries<'a>,
    objects: Objects<'a>,
    target_keys: BTreeMap<Pc, Pc>,
}

struct Site<'a> {
    record: &'a IndirectRecord,
    position: Position,
    location: Option<Location<'a>>,
    slot: Option<DispatchSlot>,
    targets: BTreeMap<TargetKey, Target<'a>>,
    conditions: CodePtrConditions,
}

#[derive(Serialize)]
struct SiteReport<'a> {
    source: Option<Pc>,
    block: Option<u32>,
    kind: ir_index::SiteKind,
    origin: ir_index::SiteOrigin,
    completeness: ir_index::Completeness,
    location: Option<Location<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    slot: Option<DispatchSlot>,
    reason: Option<&'a str>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    stack_frame: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    open_call_preservation: bool,
    /// The candidates rest on a declared body (schema V8).
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    declared_body: bool,
    /// The candidates use evidence from a proved receipt (schema V12).
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    proved_receipt: bool,
    /// The candidates rest on a linked library's summary (schema V14).
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    linked_library: bool,
    targets: Vec<Target<'a>>,
}

impl<'a> Site<'a> {
    fn new(record: &'a IndirectRecord, entry: Pc, side: &Side<'a>, compared: CodePtrConditions, dispatch_slots: bool) -> Self {
        let CodePtrConditions { stack_frame, open_call_preservation, declared_body, proved_receipt, linked_library } = record.evidence.conditions;
        Self {
            record,
            position: match (record.source, record.block) {
                (Some(at), _) => Position::Source(at.0, i128::from(at.1) - i128::from(entry.1)),
                (None, Some(block)) => Position::Block(block),
                (None, None) => Position::Unknown,
            },
            location: record.location.map(|base| locate(&side.objects, base)),
            slot: dispatch_slots.then_some(record.evidence.slot).flatten(),
            targets: record.targets.iter().map(|&entry| {
                let key = side.target_keys.get(&entry).copied().map_or(TargetKey::Raw(entry), TargetKey::Matched);
                (key, Target { entry, name: side.entries.get(&entry).and_then(|f| symbol(f)) })
            }).collect(),
            conditions: CodePtrConditions {
                stack_frame: compared.stack_frame && stack_frame,
                open_call_preservation: compared.open_call_preservation && open_call_preservation,
                declared_body: compared.declared_body && declared_body,
                proved_receipt: compared.proved_receipt && proved_receipt,
                linked_library: compared.linked_library && linked_library,
            },
        }
    }

    fn cmp(&self, other: &Self) -> Ordering {
        let key = |site: &Self| {
            let CodePtrConditions { stack_frame, open_call_preservation, declared_body, proved_receipt, linked_library } = site.conditions;
            (site.position, site.record.kind as u8, site.record.origin as u8, site.record.completeness as u8,
                site.location, site.slot, site.record.reason.as_deref(), stack_frame, open_call_preservation,
                declared_body, proved_receipt, linked_library)
        };
        key(self).cmp(&key(other)).then_with(|| self.targets.keys().cmp(other.targets.keys()))
    }

    fn report(&self) -> SiteReport<'a> {
        let r = self.record;
        let mut targets: Vec<_> = self.targets.values().copied().collect();
        targets.sort_unstable_by_key(|t| t.entry);
        let CodePtrConditions { stack_frame, open_call_preservation, declared_body, proved_receipt, linked_library } = self.conditions;
        SiteReport { source: r.source, block: r.block, kind: r.kind, origin: r.origin, completeness: r.completeness,
            location: self.location, slot: self.slot, reason: r.reason.as_deref(), stack_frame, open_call_preservation,
            declared_body, proved_receipt, linked_library, targets }
    }
}

impl fmt::Display for SiteReport<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{:?} {:?} {:?}", self.kind, self.origin, self.completeness)?;
        if let Some(source) = self.source { write!(out, " at {source}")?; }
        if let Some(block) = self.block { write!(out, " bb{block}")?; }
        if let Some(location) = self.location { write!(out, " from {location}")?; }
        if let Some(slot) = self.slot { write!(out, " {slot}")?; }
        if let Some(reason) = self.reason { write!(out, " ({reason})")?; }
        if self.stack_frame { write!(out, " stack-frame")?; }
        if self.open_call_preservation { write!(out, " open-call-preservation")?; }
        if self.declared_body { write!(out, " declared-contract")?; }
        if self.proved_receipt { write!(out, " proved-receipt")?; }
        if self.linked_library { write!(out, " linked-library")?; }
        write!(out, " targets={}", self.targets.len())?;
        for target in &self.targets { write!(out, " {target}")?; }
        Ok(())
    }
}

#[derive(Serialize)]
struct SiteChange<'a> {
    #[serde(flatten)]
    site: Change<SiteReport<'a>>,
    targets: Delta<Target<'a>>,
}

#[derive(Serialize)]
struct Sites<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    available: Option<Change<bool>>,
    #[serde(flatten)]
    sites: Delta<SiteReport<'a>>,
    changed: Vec<SiteChange<'a>>,
}

impl Sites<'_> {
    fn is_empty(&self) -> bool { self.available.is_none() && self.sites.is_empty() && self.changed.is_empty() }
}

fn pair_sites<'a, K: Ord>(
    left: &mut [Option<Site<'a>>], right: &mut [Option<Site<'a>>],
    key: impl Fn(&Site<'a>) -> Option<K>, changes: &mut Vec<SiteChange<'a>>,
) {
    let keys = |side: &[Option<Site<'a>>]| unique(side.iter().enumerate().filter_map(|(i, s)| Some((key(s.as_ref()?)?, i))));
    let right_keys = keys(right);
    for (k, li) in keys(left) {
        if let (Some(li), Some(Some(ri))) = (li, right_keys.get(&k)) {
            let (l, r) = (left[li].take().expect("unique left site"), right[*ri].take().expect("unique right site"));
            let removed = l.targets.iter().filter(|(k, _)| !r.targets.contains_key(*k)).map(|(_, t)| *t).collect();
            let added = r.targets.iter().filter(|(k, _)| !l.targets.contains_key(*k)).map(|(_, t)| *t).collect();
            changes.push(SiteChange { site: Change { before: l.report(), after: r.report() }, targets: Delta { removed, added } });
        }
    }
}

fn sites<'a>(
    a: &'a FunctionSummary, b: &'a FunctionSummary, left: &Side<'a>, right: &Side<'a>,
    compared: CodePtrConditions, dispatch_slots: bool,
) -> Sites<'a> {
    let mut diff = Sites { available: changed(a.indirect_sites.is_some(), b.indirect_sites.is_some()),
        sites: Delta { removed: Vec::new(), added: Vec::new() }, changed: Vec::new() };
    // Missing inventories are unknown, not empty.
    let (Some(a_sites), Some(b_sites)) = (&a.indirect_sites, &b.indirect_sites) else { return diff };
    let mut l: Vec<_> = a_sites.iter().map(|s| Site::new(s, a.entry, left, compared, dispatch_slots)).collect();
    let mut r: Vec<_> = b_sites.iter().map(|s| Site::new(s, b.entry, right, compared, dispatch_slots)).collect();
    l.sort_unstable_by(Site::cmp);
    r.sort_unstable_by(Site::cmp);
    let (mut li, mut ri) = (l.into_iter().peekable(), r.into_iter().peekable());
    let (mut l, mut r) = (Vec::new(), Vec::new());
    while let (Some(a), Some(b)) = (li.peek(), ri.peek()) {
        match a.cmp(b) {
            Ordering::Less => l.push(li.next()),
            Ordering::Greater => r.push(ri.next()),
            Ordering::Equal => { li.next(); ri.next(); }
        }
    }
    l.extend(li.map(Some));
    r.extend(ri.map(Some));
    pair_sites(&mut l, &mut r, |s| (s.position != Position::Unknown).then_some(s.position), &mut diff.changed);
    pair_sites(&mut l, &mut r, |s| Some(s.record.kind as u8), &mut diff.changed);
    diff.sites.removed = l.iter().flatten().map(Site::report).collect();
    diff.sites.added = r.iter().flatten().map(Site::report).collect();
    diff
}

#[derive(Serialize)]
struct FunctionChange<'a> {
    #[serde(flatten)]
    function: Change<FunctionId<'a>>,
    matched_by: FunctionMatch,
    #[serde(skip_serializing_if = "Option::is_none")]
    blocks: Option<Change<u32>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    ops: Option<Change<u32>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    failure: Option<Change<Option<&'a str>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    inputs: Option<Change<Vec<u16>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    outputs: Option<Change<Vec<u16>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    preserved: Option<Change<Vec<u16>>>,
    /// The row's caveat that its code holds an instruction the lifter did not model.
    #[serde(skip_serializing_if = "Option::is_none")]
    unmodeled: Option<Change<bool>>,
    /// Effect and completeness flags the row lost and gained, by display name.
    #[serde(skip_serializing_if = "Delta::is_empty")]
    flags: Delta<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unknown_causes: Option<Change<UnknownCauses>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    effects_mode: Option<Change<Option<LinkModeEffects>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unlisted: Option<Change<RelativePlaces>>,
    /// The row's known-caller evidence was observed in rows resting on a declared body.
    #[serde(skip_serializing_if = "Option::is_none")]
    declared_callers: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_receipt_here: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_receipt_callers: Option<Change<bool>>,
    /// Where a returned address points at every modeled return: a changed
    /// set of places is one removed and one added for the same register.
    #[serde(skip_serializing_if = "Delta::is_empty")]
    return_origins: Delta<Returned<'a>>,
    #[serde(skip_serializing_if = "Delta::is_empty")]
    return_remainders: Delta<ReturnRemainder>,
    #[serde(skip_serializing_if = "Delta::is_empty")]
    remainder_uses: Delta<&'a RemainderUse>,
    #[serde(skip_serializing_if = "Delta::is_empty")]
    out_writes: Delta<&'a OutWrite>,
    /// Register values proved at every modeled return: a changed fact is one
    /// removed and one added for the same register.
    #[serde(skip_serializing_if = "Delta::is_empty")]
    returns: Delta<&'a RegisterFact>,
    /// The link-mode bit the return values are conditional on, if any.
    #[serde(skip_serializing_if = "Option::is_none")]
    returns_mode: Option<Change<Option<bool>>>,
    /// What known direct call sites hold in each input register; evidence
    /// about those sites, not a fact about the function.
    #[serde(skip_serializing_if = "Delta::is_empty")]
    caller_arguments: Delta<Argument<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    caller_arguments_incomplete: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Delta::is_empty")]
    touches: Delta<Touch<'a>>,
    #[serde(skip_serializing_if = "Sites::is_empty")]
    indirect_sites: Sites<'a>,
}

fn registers(a: &[u16], b: &[u16]) -> Option<Change<Vec<u16>>> {
    let set = |xs: &[u16]| {
        let mut xs = xs.to_vec();
        xs.sort_unstable();
        xs.dedup();
        xs
    };
    if a == b { None } else { changed(set(a), set(b)) }
}

struct Fact<'a>(&'a RegisterFact);

impl fmt::Display for Fact<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let RegisterFact { register, bits, unsigned, signed, known_zero, known_one } = *self.0;
        write!(out, "r{register}:bv{bits} unsigned [{:#x}, {:#x}] signed [{}, {}]", unsigned.0, unsigned.1, signed.0, signed.1)?;
        if known_zero != 0 || known_one != 0 { write!(out, " known-zero {known_zero:#x} known-one {known_one:#x}")?; }
        Ok(())
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Origin<'a> {
    kind: OriginKind,
    /// The cell or sequence the origin names; absent for the caller's own registers and frame.
    base: Option<Location<'a>>,
    register: u16,
    offset: i64,
    stride: i64,
    word: u16,
    bounds: Option<(u64, u64)>,
    sites: u32,
}

#[derive(Clone, Eq, PartialEq, Serialize)]
struct Argument<'a> {
    register: u16,
    sites: u32,
    value: Option<&'a RegisterFact>,
    constants: BTreeSet<Location<'a>>,
    constants_truncated: bool,
    nonconstant_sites: u32,
    origins: BTreeSet<Origin<'a>>,
    origins_truncated: bool,
}

fn arguments<'a>(f: &'a FunctionSummary, objects: &Objects<'a>) -> Vec<Argument<'a>> {
    f.caller_arguments.iter().map(|argument| {
        let CallerArgument { register, sites, value, constants, constants_truncated, nonconstant_sites, origins, origins_truncated } = argument;
        Argument {
            register: *register, sites: *sites, value: value.as_ref(),
            constants: constants.iter().map(|&constant| locate(objects, constant)).collect(),
            constants_truncated: *constants_truncated, nonconstant_sites: *nonconstant_sites,
            origins: origins.iter().map(|origin| Origin {
                kind: origin.kind,
                base: match origin.kind {
                    OriginKind::LoadedWord | OriginKind::GlobalElement | OriginKind::CellElement => Some(locate(objects, origin.base)),
                    OriginKind::CallerParameter | OriginKind::CallerFrame => None,
                },
                register: origin.register, offset: origin.offset, stride: origin.stride, word: origin.word,
                bounds: origin.bounds, sites: origin.sites,
            }).collect(),
            origins_truncated: *origins_truncated,
        }
    }).collect()
}

impl fmt::Display for Argument<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "r{} at {} known sites", self.register, self.sites)?;
        match self.value {
            Some(fact) => write!(out, "; joined {}", Fact(fact))?,
            None => write!(out, "; no joined bound")?,
        }
        if !self.constants.is_empty() || self.constants_truncated {
            write!(out, "; constants {{")?;
            for (n, constant) in self.constants.iter().enumerate() {
                write!(out, "{}{constant}", if n == 0 { "" } else { ", " })?;
            }
            write!(out, "{}}}", if self.constants_truncated { ", …" } else { "" })?;
        }
        if self.nonconstant_sites != 0 { write!(out, "; {} sites not one constant", self.nonconstant_sites)?; }
        for origin in &self.origins {
            let kind = match origin.kind {
                OriginKind::LoadedWord => "loaded word",
                OriginKind::CallerParameter => "caller parameter",
                OriginKind::CallerFrame => "caller frame",
                OriginKind::GlobalElement => "global element",
                OriginKind::CellElement => "cell element",
            };
            write!(out, "; origin {kind}")?;
            if let Some(base) = origin.base { write!(out, " {base}")?; }
            if origin.kind == OriginKind::CallerParameter { write!(out, " r{}", origin.register)?; }
            if origin.offset != 0 {
                write!(out, " offset={}{:#x}", if origin.offset < 0 { '-' } else { '+' }, origin.offset.unsigned_abs())?;
            }
            if origin.stride != 0 { write!(out, " stride={}", origin.stride)?; }
            if origin.word != 0 { write!(out, " word=bv{}", origin.word)?; }
            if let Some((lo, hi)) = origin.bounds { write!(out, " index={lo}..={hi}")?; }
            write!(out, " ({} sites)", origin.sites)?;
        }
        if self.origins_truncated { write!(out, "; further origins omitted")?; }
        Ok(())
    }
}

/// Items of one side that the other does not have.
fn delta<T: PartialEq>(before: Vec<T>, after: Vec<T>) -> Delta<T> {
    let (kept_before, kept_after): (Vec<bool>, Vec<bool>) = (
        before.iter().map(|item| after.contains(item)).collect(),
        after.iter().map(|item| before.contains(item)).collect(),
    );
    let only = |items: Vec<T>, kept: Vec<bool>| items.into_iter().zip(kept).filter(|(_, kept)| !kept).map(|(item, _)| item).collect();
    Delta { removed: only(before, kept_before), added: only(after, kept_after) }
}

/// One place a returned address may be, its constant bases named like touches.
#[derive(Clone, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Place<'a> {
    root: PlaceRoot,
    #[serde(skip_serializing_if = "Option::is_none")]
    base: Option<Location<'a>>,
    register: u16,
    offset: i64,
    stride: i64,
    word: u16,
    loaded_bits: u16,
    #[serde(skip_serializing_if = "Option::is_none")]
    through: Option<Cell<'a>>,
    /// The cells read before `through`, first first (schema V9).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    inner: Vec<Cell<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    bounds: Option<(u64, u64)>,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Cell<'a> {
    root: PlaceRoot,
    #[serde(skip_serializing_if = "Option::is_none")]
    base: Option<Location<'a>>,
    register: u16,
    offset: i64,
    step: u64,
    word: u16,
    bits: u16,
    loaded_bits: u16,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    repeated: bool,
}

#[derive(Clone, Eq, PartialEq, Serialize)]
struct Returned<'a> {
    register: u16,
    places: BTreeSet<Place<'a>>,
}

fn returned<'a>(f: &'a FunctionSummary, objects: &Objects<'a>, skip: &BTreeSet<u16>) -> Vec<Returned<'a>> {
    let named = |root, base| matches!(root, PlaceRoot::Constant | PlaceRoot::LoadedWord).then(|| locate(objects, base));
    let cell = |cell: &ir_index::PlaceCell| Cell {
        root: cell.root, base: named(cell.root, cell.base), register: cell.register, offset: cell.offset,
        step: cell.step, word: cell.word, bits: cell.bits, loaded_bits: cell.loaded_bits,
        repeated: cell.repeated,
    };
    f.return_origins.iter().filter(|origin| !skip.contains(&origin.register)).map(|origin| Returned {
        register: origin.register,
        places: origin.places.iter().map(|ReturnPlace { root, base, register, offset, stride, word, loaded_bits, through, inner, bounds }| Place {
            root: *root, base: named(*root, *base), register: *register, offset: *offset, stride: *stride, word: *word,
            loaded_bits: *loaded_bits, through: through.as_ref().map(cell), inner: inner.iter().map(cell).collect(), bounds: *bounds,
        }).collect(),
    }).collect()
}

struct Displaced(i64);

impl fmt::Display for Displaced {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 == 0 { return Ok(()); }
        write!(out, " offset={}{:#x}", if self.0 < 0 { '-' } else { '+' }, self.0.unsigned_abs())
    }
}

impl fmt::Display for Returned<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rooted = |out: &mut fmt::Formatter<'_>, root, base: Option<Location<'_>>, register: u16, loaded: u16| match (root, base) {
            (PlaceRoot::Constant, Some(Location::Absolute { address: 0 })) => write!(out, "null"),
            (PlaceRoot::Constant, Some(base)) => write!(out, "{base}"),
            (PlaceRoot::LoadedWord, Some(base)) => write!(out, "loaded bv{loaded} word {base}"),
            (PlaceRoot::EntryRegister, _) => write!(out, "entry r{register}"),
            (PlaceRoot::Constant | PlaceRoot::LoadedWord | PlaceRoot::LoadedThrough, _) => write!(out, "undescribed"),
        };
        write!(out, "r{} at", self.register)?;
        for (n, place) in self.places.iter().enumerate() {
            write!(out, "{} ", if n == 0 { "" } else { " |" })?;
            // A pointer read through cells, each cell's own base inside it.
            let cells = place.inner.iter().chain(&place.through);
            match cells.clone().next() {
                Some(first) => {
                    for _ in cells.clone().filter(|cell| !cell.repeated) { write!(out, "word loaded through [")?; }
                    rooted(out, first.root, first.base, first.register, first.loaded_bits)?;
                    for cell in cells {
                        if cell.repeated {
                            write!(out, " -> ({}", ir_index::display::Offset(i128::from(cell.offset)))?;
                        } else {
                            write!(out, "{}", Displaced(cell.offset))?;
                        }
                        if cell.step != 0 { write!(out, " step={}", cell.step)?; }
                        if cell.word != 0 { write!(out, " word=bv{}", cell.word)?; }
                        write!(out, "{}:bv{}", if cell.repeated { ")+" } else { "]" }, cell.bits)?;
                    }
                }
                None => rooted(out, place.root, place.base, place.register, place.loaded_bits)?,
            }
            write!(out, "{}", Displaced(place.offset))?;
            if place.stride != 0 { write!(out, " stride={}", place.stride)?; }
            if let Some((low, high)) = place.bounds { write!(out, " index={low}..{high}")?; }
            if place.word != 0 { write!(out, " word=bv{}", place.word)?; }
        }
        Ok(())
    }
}

/// Evidence that both snapshots' schemas can record.
struct Compared {
    values: bool,
    places: bool,
    out_writes: bool,
    unknown_causes: bool,
    access_places: bool,
    effects_mode: bool,
    link_mode_cause_split: bool,
    repeated_links: bool,
    scoped_remainders: bool,
    dispatch_slots: bool,
    flags: [bool; FLAGS],
    site_conditions: CodePtrConditions,
}

fn normalize_causes(mut causes: UnknownCauses, link_mode_cause_split: bool) -> UnknownCauses {
    if link_mode_cause_split {
        for set in [&mut causes.read, &mut causes.write] {
            if set.contains(UnknownCause::ModeFixedReturn) {
                set.remove(UnknownCause::ModeFixedReturn);
                set.insert(UnknownCause::LinkMode);
            }
        }
    }
    causes
}

fn function_change<'a>(a: &'a FunctionSummary, b: &'a FunctionSummary, matched_by: FunctionMatch,
    left: &Side<'a>, right: &Side<'a>, compared: &Compared) -> Option<FunctionChange<'a>>
{
    let known = a.failure.is_none() && b.failure.is_none();
    let (l, r) = if known {
        (touches(a, &left.objects, compared.access_places), touches(b, &right.objects, compared.access_places))
    } else { Default::default() };
    let valued = known && compared.values;
    let (l_arguments, r_arguments) = if valued { (arguments(a, &left.objects), arguments(b, &right.objects)) } else { Default::default() };
    let (l_returns, r_returns) = if valued { (a.returns.iter().collect(), b.returns.iter().collect()) } else { Default::default() };
    let placed = known && compared.places;
    let receipts = known && compared.site_conditions.proved_receipt;
    let (l_origins, r_origins) = if placed {
        let skip = if compared.repeated_links { BTreeSet::new() } else {
            a.return_origins.iter().chain(&b.return_origins).filter(|origin| {
                origin.places.iter().any(|place| place.cells().any(|cell| cell.repeated))
            }).map(|origin| origin.register).collect()
        };
        (returned(a, &left.objects, &skip), returned(b, &right.objects, &skip))
    } else { Default::default() };
    let remainders = |row: &FunctionSummary| {
        row.return_remainders.iter().filter_map(|claim| {
            if compared.scoped_remainders {
                Some(claim.clone())
            } else if claim.scoped.as_ref().is_none_or(|scoped| scoped.scope.link_mode.is_none()) {
                Some(ReturnRemainder { scoped: None, ..claim.clone() })
            } else {
                None
            }
        }).collect()
    };
    let (l_remainders, r_remainders) = if placed { (remainders(a), remainders(b)) } else { Default::default() };
    // The unmodeled caveat has a line of its own.
    let flag = |f: &FunctionSummary, n: usize| compared.flags[n] && f.flags()[n].1 && f.flags()[n].0 != "unmodeled-instruction";
    let names = a.flags().map(|(name, _)| name);
    let flags = |only: &FunctionSummary, other: &FunctionSummary| {
        (0..names.len()).filter(|&n| flag(only, n) && !flag(other, n)).map(|n| names[n]).collect()
    };
    let diff = FunctionChange {
        function: Change { before: a.into(), after: b.into() }, matched_by,
        blocks: known.then(|| changed(a.blocks, b.blocks)).flatten(),
        ops: known.then(|| changed(a.ops, b.ops)).flatten(),
        failure: changed(a.failure.as_deref(), b.failure.as_deref()),
        inputs: known.then(|| registers(&a.inputs, &b.inputs)).flatten(),
        outputs: known.then(|| registers(&a.outputs, &b.outputs)).flatten(),
        preserved: known.then(|| registers(&a.preserved, &b.preserved)).flatten(),
        unmodeled: valued.then(|| changed(a.unmodeled, b.unmodeled)).flatten(),
        flags: Delta { removed: flags(a, b), added: flags(b, a) },
        unknown_causes: (known && compared.unknown_causes).then(|| {
            let normalize = |f: &FunctionSummary| normalize_causes(f.unknown_causes, compared.link_mode_cause_split);
            changed(normalize(a), normalize(b))
        }).flatten(),
        effects_mode: (known && compared.effects_mode).then(|| changed(a.effects_mode, b.effects_mode)).flatten(),
        unlisted: (known && compared.access_places).then(|| changed(a.unlisted, b.unlisted)).flatten(),
        declared_callers: placed.then(|| changed(a.declared_callers, b.declared_callers)).flatten(),
        proved_receipt_here: receipts.then(|| changed(a.proved_receipt_here, b.proved_receipt_here)).flatten(),
        proved_receipt_callers: receipts.then(|| changed(a.proved_receipt_callers, b.proved_receipt_callers)).flatten(),
        return_origins: delta(l_origins, r_origins),
        return_remainders: delta(l_remainders, r_remainders),
        remainder_uses: if known && compared.scoped_remainders {
            delta(a.remainder_uses.iter().collect(), b.remainder_uses.iter().collect())
        } else { Delta { removed: Vec::new(), added: Vec::new() } },
        out_writes: if known && compared.out_writes {
            delta(a.out_writes.iter().collect(), b.out_writes.iter().collect())
        } else { Delta { removed: Vec::new(), added: Vec::new() } },
        returns: delta(l_returns, r_returns),
        returns_mode: valued.then(|| changed(a.returns_mode, b.returns_mode)).flatten(),
        caller_arguments: delta(l_arguments, r_arguments),
        caller_arguments_incomplete: valued.then(|| changed(a.caller_arguments_incomplete, b.caller_arguments_incomplete)).flatten(),
        touches: Delta { removed: l.difference(&r).copied().collect(), added: r.difference(&l).copied().collect() },
        indirect_sites: sites(a, b, left, right, compared.site_conditions, compared.dispatch_slots),
    };
    (diff.blocks.is_some() || diff.ops.is_some() || diff.failure.is_some() || diff.inputs.is_some()
        || diff.outputs.is_some() || diff.preserved.is_some() || diff.unmodeled.is_some()
        || !diff.flags.is_empty() || diff.unknown_causes.is_some() || diff.declared_callers.is_some()
        || diff.proved_receipt_here.is_some() || diff.proved_receipt_callers.is_some()
        || diff.effects_mode.is_some() || diff.unlisted.is_some()
        || !diff.return_origins.is_empty() || !diff.return_remainders.is_empty()
        || !diff.remainder_uses.is_empty()
        || !diff.out_writes.is_empty()
        || !diff.returns.is_empty() || diff.returns_mode.is_some()
        || !diff.caller_arguments.is_empty() || diff.caller_arguments_incomplete.is_some()
        || !diff.touches.is_empty()
        || !diff.indirect_sites.is_empty()).then_some(diff)
}

#[derive(Serialize)]
struct SiteSchemaChanges {
    #[serde(skip_serializing_if = "Option::is_none")]
    abi_site_conditions_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    declared_site_condition_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_receipts_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    dispatch_slots_available: Option<Change<bool>>,
}

impl SiteSchemaChanges {
    fn text(&self, out: &mut impl Write) -> io::Result<()> {
        for (what, available) in [("Indirect-site ABI conditions", &self.abi_site_conditions_available),
            ("Indirect-site declared bodies", &self.declared_site_condition_available),
            ("Proved-receipt provenance (rows and indirect sites)", &self.proved_receipts_available),
            ("Indirect-site dispatch slots", &self.dispatch_slots_available)]
        {
            if let Some(available) = available {
                writeln!(out, "{what}: not compared (in the snapshot's schema: {} -> {})", available.before, available.after)?;
            }
        }
        Ok(())
    }
}

/// Matched rows whose rendered structural type signatures (`input_types`,
/// `output_types`, `shapes`) differ; reported as summary totals rather than
/// counted in `changed_functions`.
#[derive(Clone, Copy, Default, Eq, PartialEq, Serialize)]
struct TypeSignatureChanges {
    functions: usize,
    input_types: usize,
    output_types: usize,
    shapes: usize,
}

impl TypeSignatureChanges {
    fn is_empty(&self) -> bool {
        self.functions == 0
    }

    fn text(&self, out: &mut impl Write) -> io::Result<()> {
        if !self.is_empty() {
            writeln!(
                out,
                "Structural type signatures (not counted in changed functions): {} matched rows ({} input_types, {} output_types, {} shapes)",
                self.functions, self.input_types, self.output_types, self.shapes,
            )?;
        }
        Ok(())
    }
}

#[derive(Serialize)]
struct MemorySchemaChanges {
    #[serde(skip_serializing_if = "Option::is_none")]
    access_places_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unlisted_available: Option<Change<bool>>,
    /// Local cause sites and per-access guarded marks (V14): positions and
    /// labels, never compared row by row.
    #[serde(skip_serializing_if = "Option::is_none")]
    cause_sites_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    effects_mode_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    out_writes_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    link_mode_cause_split: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    repeated_links_available: Option<Change<bool>>,
}

impl MemorySchemaChanges {
    fn text(&self, out: &mut impl Write) -> io::Result<()> {
        for (what, available) in [("Local access places", &self.access_places_available),
            ("Unlisted places", &self.unlisted_available), ("Link-mode effects", &self.effects_mode_available),
            ("Out-writes", &self.out_writes_available),
            ("Local cause sites and per-access guarded marks", &self.cause_sites_available)]
        {
            if let Some(available) = available {
                writeln!(out, "{what}: not compared (in the snapshot's schema: {} -> {})", available.before, available.after)?;
            }
        }
        if let Some(note) = self.link_mode_cause_split { writeln!(out, "{note}")?; }
        if let Some(available) = &self.repeated_links_available {
            writeln!(out, "Return origins with repeated links: not compared (in the snapshot's schema: {} -> {})", available.before, available.after)?;
        }
        Ok(())
    }
}

#[derive(Serialize)]
struct Diff<'a> {
    format: &'static str,
    before: &'a Header,
    after: &'a Header,
    /// Whether each snapshot's schema has return values and known-caller
    /// arguments, when only one does: those facts are then not compared.
    #[serde(skip_serializing_if = "Option::is_none")]
    register_values_available: Option<Change<bool>>,
    /// The same for return origins and remainders.
    #[serde(skip_serializing_if = "Option::is_none")]
    return_places_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    scoped_remainders_available: Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unknown_causes_available: Option<Change<bool>>,
    #[serde(flatten)]
    site_schema_changes: SiteSchemaChanges,
    #[serde(flatten)]
    memory_schema_changes: MemorySchemaChanges,
    /// Flags one snapshot's schema cannot record: not compared per row.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    flags_not_compared: Vec<&'static str>,
    matched_functions: usize,
    #[serde(skip_serializing_if = "TypeSignatureChanges::is_empty")]
    type_signatures: TypeSignatureChanges,
    removed_functions: Vec<FunctionId<'a>>,
    added_functions: Vec<FunctionId<'a>>,
    changed_functions: Vec<FunctionChange<'a>>,
}

fn compare<'a>(before: &'a Index, after: &'a Index) -> Result<Diff<'a>, String> {
    if before.header.isa != after.header.isa {
        return Err(format!("index ISA mismatch: {:?} vs {:?}", before.header.isa, after.header.isa));
    }
    let same_image = before.header.sha1.eq_ignore_ascii_case(&after.header.sha1);
    let mut left = Side { entries: before.functions.iter().map(|f| (f.entry, f)).collect(),
        objects: BTreeMap::new(), target_keys: BTreeMap::new() };
    let mut right = Side { entries: after.functions.iter().map(|f| (f.entry, f)).collect(),
        objects: BTreeMap::new(), target_keys: BTreeMap::new() };
    let mut pairs = BTreeMap::new();
    let mut paired_right = BTreeSet::new();
    if !same_image {
        let left_names = unique(before.functions.iter().filter_map(|f| Some((symbol(f)?, f.entry))));
        let right_names = unique(after.functions.iter().filter_map(|f| Some((symbol(f)?, f.entry))));
        for (name, a) in left_names {
            if let (Some(a), Some(Some(b))) = (a, right_names.get(name)) {
                pairs.insert(a, (*b, FunctionMatch::Name));
                paired_right.insert(*b);
            }
        }
        let l_names = unique(before.objects.iter().map(|o| (o.name.as_str(), o)));
        let r_names = unique(after.objects.iter().map(|o| (o.name.as_str(), o)));
        let shared = l_names.into_iter().filter_map(|(name, l)| Some((l?, (*r_names.get(name)?)?)));
        let (l, r): (Vec<_>, Vec<_>) = shared.map(|(l, r)| ((l.base, l), (r.base, r))).unzip();
        left.objects = unique(l);
        right.objects = unique(r);
    }
    for (&entry, a) in &left.entries {
        if let Some(b) = right.entries.get(&entry)
            && !pairs.contains_key(&entry) && !paired_right.contains(&entry)
            && (same_image || symbol(a).is_none() || symbol(b).is_none() || symbol(a) == symbol(b))
        {
            pairs.insert(entry, (entry, FunctionMatch::Entry));
            paired_right.insert(entry);
        }
    }
    left.target_keys.extend(pairs.iter().map(|(&a, &(b, _))| (a, b)));
    right.target_keys.extend(paired_right.iter().map(|&b| (b, b)));
    // A snapshot older than those facts reads as having none: no evidence of a change.
    // Both ABI conditions arrived with the V5 inventory; declared-body marks are V8.
    let carries_site_abi = |index: &Index| index.version == 0 || index.version >= 5;
    let carries_site_declared = |index: &Index| index.version == 0 || index.version >= 8;
    let site_abi = carries_site_abi(before) && carries_site_abi(after);
    let access_places = || changed(before.carries_access_places(), after.carries_access_places());
    let effects_mode_available = changed(before.carries_effects_mode(), after.carries_effects_mode());
    let compared = Compared {
        values: before.carries_register_values() && after.carries_register_values(),
        places: before.carries_return_places() && after.carries_return_places(),
        out_writes: before.carries_out_writes() && after.carries_out_writes(),
        unknown_causes: before.carries_unknown_causes() && after.carries_unknown_causes(),
        access_places: before.carries_access_places() && after.carries_access_places(),
        effects_mode: before.carries_effects_mode() && after.carries_effects_mode(),
        link_mode_cause_split: effects_mode_available.is_some(),
        repeated_links: before.carries_repeated_links() && after.carries_repeated_links(),
        scoped_remainders: before.carries_scoped_remainders() && after.carries_scoped_remainders(),
        dispatch_slots: before.carries_dispatch_slots() && after.carries_dispatch_slots(),
        flags: FunctionSummary::default().flags().map(|(name, _)| before.carries_flag(name) && after.carries_flag(name)),
        site_conditions: CodePtrConditions { stack_frame: site_abi, open_call_preservation: site_abi,
            declared_body: carries_site_declared(before) && carries_site_declared(after),
            proved_receipt: before.carries_proved_receipts() && after.carries_proved_receipts(),
            linked_library: before.carries_flag("linked-library") && after.carries_flag("linked-library") },
    };
    let mut type_signatures = TypeSignatureChanges::default();
    for (&a, &(b, _)) in &pairs {
        let (fa, fb) = (left.entries[&a], right.entries[&b]);
        if fa.failure.is_some() || fb.failure.is_some() {
            continue;
        }
        let (in_changed, out_changed, shapes_changed) = (
            fa.input_types != fb.input_types,
            fa.output_types != fb.output_types,
            fa.shapes != fb.shapes,
        );
        if in_changed || out_changed || shapes_changed {
            type_signatures.functions += 1;
            type_signatures.input_types += usize::from(in_changed);
            type_signatures.output_types += usize::from(out_changed);
            type_signatures.shapes += usize::from(shapes_changed);
        }
    }
    Ok(Diff {
        format: "custom-ir-index-diff-v3", before: &before.header, after: &after.header,
        register_values_available: changed(before.carries_register_values(), after.carries_register_values()),
        return_places_available: changed(before.carries_return_places(), after.carries_return_places()),
        scoped_remainders_available: changed(before.carries_scoped_remainders(), after.carries_scoped_remainders()),
        unknown_causes_available: changed(before.carries_unknown_causes(), after.carries_unknown_causes()),
        site_schema_changes: SiteSchemaChanges {
            abi_site_conditions_available: changed(carries_site_abi(before), carries_site_abi(after)),
            declared_site_condition_available: changed(carries_site_declared(before), carries_site_declared(after)),
            proved_receipts_available: changed(before.carries_proved_receipts(), after.carries_proved_receipts()),
            dispatch_slots_available: changed(before.carries_dispatch_slots(), after.carries_dispatch_slots()),
        },
        memory_schema_changes: MemorySchemaChanges {
            access_places_available: access_places(),
            unlisted_available: access_places(),
            cause_sites_available: changed(before.carries_cause_sites(), after.carries_cause_sites()),
            out_writes_available: changed(before.carries_out_writes(), after.carries_out_writes()),
            effects_mode_available,
            link_mode_cause_split: compared.link_mode_cause_split.then_some(
                "Unknown memory causes: V11 split link_mode into link_mode + mode_fixed_return; compared together across this schema change."),
            repeated_links_available: changed(before.carries_repeated_links(), after.carries_repeated_links()),
        },
        flags_not_compared: FunctionSummary::default().flags().iter().zip(compared.flags).filter(|(_, both)| !both).map(|((name, _), _)| *name).collect(),
        matched_functions: pairs.len(),
        type_signatures,
        removed_functions: left.entries.iter().filter(|(entry, _)| !pairs.contains_key(*entry)).map(|(_, &f)| f.into()).collect(),
        added_functions: right.entries.iter().filter(|(entry, _)| !paired_right.contains(*entry)).map(|(_, &f)| f.into()).collect(),
        changed_functions: pairs.into_iter().filter_map(|(a, (b, method))| {
            function_change(left.entries[&a], right.entries[&b], method, &left, &right, &compared)
        }).collect(),
    })
}

impl Diff<'_> {
    fn text(&self, out: &mut impl Write) -> io::Result<()> {
        writeln!(out, "Index diff {} ({}/{}/{}) -> {} ({}/{}/{})", self.before.sha1, self.before.isa,
            self.before.abi, self.before.view, self.after.sha1, self.after.isa, self.after.abi, self.after.view)?;
        text_contracts(out, self.before, self.after)?;
        if let Some(available) = &self.register_values_available {
            writeln!(out, "Return values and known-caller arguments: not compared (in the snapshot's schema: {} -> {})",
                available.before, available.after)?;
        }
        if let Some(available) = &self.return_places_available {
            writeln!(out, "Return origins and remainders: not compared (in the snapshot's schema: {} -> {})",
                available.before, available.after)?;
        }
        if let Some(available) = &self.scoped_remainders_available {
            writeln!(out, "Remainder scopes, basis and call-site discharge: not compared (in the snapshot's schema: {} -> {})",
                available.before, available.after)?;
        }
        if let Some(available) = &self.unknown_causes_available {
            writeln!(out, "Unknown memory causes: not compared (in the snapshot's schema: {} -> {})",
                available.before, available.after)?;
        }
        self.site_schema_changes.text(out)?;
        self.memory_schema_changes.text(out)?;
        if !self.flags_not_compared.is_empty() {
            writeln!(out, "Flags not compared (one snapshot's schema cannot record them): {}", self.flags_not_compared.join(", "))?;
        }
        writeln!(out, "Functions: {} matched, {} added, {} removed, {} changed", self.matched_functions,
            self.added_functions.len(), self.removed_functions.len(), self.changed_functions.len())?;
        self.type_signatures.text(out)?;
        for f in &self.removed_functions { writeln!(out, "- {f}")?; }
        for f in &self.added_functions { writeln!(out, "+ {f}")?; }
        for f in &self.changed_functions {
            writeln!(out, "~ {} -> {} (by {})", f.function.before, f.function.after, match f.matched_by {
                FunctionMatch::Name => "name", FunctionMatch::Entry => "entry",
            })?;
            text_change(out, "blocks", &f.blocks)?;
            text_change(out, "ops", &f.ops)?;
            text_change(out, "analysis failure", &f.failure)?;
            text_change(out, "inputs", &f.inputs)?;
            text_change(out, "outputs", &f.outputs)?;
            text_change(out, "preserved", &f.preserved)?;
            text_change(out, "holds an unmodeled instruction", &f.unmodeled)?;
            for flag in &f.flags.removed { writeln!(out, "  - flag {flag}")?; }
            for flag in &f.flags.added { writeln!(out, "  + flag {flag}")?; }
            if let Some(causes) = &f.unknown_causes { text_cause_change(out, causes)?; }
            text_change(out, "link-mode effects", &f.effects_mode)?;
            if let Some(unlisted) = &f.unlisted {
                let (a, b) = (unlisted.before, unlisted.after);
                writeln!(out, "  unlisted places (reads/writes): entry {}/{} -> {}/{}; frame {}/{} -> {}/{}; other {}/{} -> {}/{}",
                    a.entry[0], a.entry[1], b.entry[0], b.entry[1], a.frame[0], a.frame[1], b.frame[0], b.frame[1],
                    a.other[0], a.other[1], b.other[0], b.other[1])?;
            }
            text_change(out, "known-caller evidence observed in declared-contract rows", &f.declared_callers)?;
            text_change(out, "uses its own proved-receipt", &f.proved_receipt_here)?;
            text_change(out, "known-caller evidence observed in proved-receipt rows", &f.proved_receipt_callers)?;
            for origin in &f.return_origins.removed { writeln!(out, "  - return origin {origin}")?; }
            for origin in &f.return_origins.added { writeln!(out, "  + return origin {origin}")?; }
            for (sign, claims, uses) in [
                ('-', &f.return_remainders.removed, &f.remainder_uses.removed),
                ('+', &f.return_remainders.added, &f.remainder_uses.added),
            ] {
                for claim in claims {
                    write!(out, "  {sign} return remainder r{} by entry r{}", claim.register, claim.divisor)?;
                    if let Some(scoped) = &claim.scoped { write!(out, " ({scoped})")?; }
                    writeln!(out)?;
                }
                for site in uses {
                    writeln!(out, "  {sign} remainder discharge in block {} -> {}: exit(r{}) <u entry(r{}) ({})",
                        site.block, site.callee, site.claim.register, site.claim.divisor, site.claim.scoped)?;
                }
            }
            for (sign, fields) in [('-', &f.out_writes.removed), ('+', &f.out_writes.added)] {
                for field in fields {
                    write!(out, "  {sign} out-write [entry r{} {}]:bv{} {}", field.register, Displaced(field.offset),
                        field.bits, if field.big_endian { "be" } else { "le" })?;
                    if let Some(value) = &field.value { write!(out, " {}", Fact(value))?; }
                    if !field.places.is_empty() { write!(out, " ({} payload places)", field.places.len())?; }
                    writeln!(out)?;
                }
            }
            for fact in &f.returns.removed { writeln!(out, "  - return value {}", Fact(fact))?; }
            for fact in &f.returns.added { writeln!(out, "  + return value {}", Fact(fact))?; }
            text_change(out, "return values conditional on link mode", &f.returns_mode)?;
            for argument in &f.caller_arguments.removed { writeln!(out, "  - known-caller argument {argument}")?; }
            for argument in &f.caller_arguments.added { writeln!(out, "  + known-caller argument {argument}")?; }
            text_change(out, "known-caller arguments incomplete", &f.caller_arguments_incomplete)?;
            for touch in &f.touches.removed { writeln!(out, "  - touch {touch}")?; }
            for touch in &f.touches.added { writeln!(out, "  + touch {touch}")?; }
            text_change(out, "indirect sites available", &f.indirect_sites.available)?;
            for site in &f.indirect_sites.sites.removed { writeln!(out, "  - indirect {site}")?; }
            for site in &f.indirect_sites.sites.added { writeln!(out, "  + indirect {site}")?; }
            for change in &f.indirect_sites.changed {
                writeln!(out, "  ~ indirect {} -> {}", change.site.before, change.site.after)?;
                for target in &change.targets.removed { writeln!(out, "    - target {target}")?; }
                for target in &change.targets.added { writeln!(out, "    + target {target}")?; }
            }
        }
        Ok(())
    }
}

/// How many matched rows lost and gained something, and how many items.
#[derive(Clone, Copy, Default, Serialize)]
struct Moved {
    functions: usize,
    removed: usize,
    added: usize,
}

impl Moved {
    fn count(&mut self, removed: usize, added: usize) {
        self.functions += usize::from(removed + added != 0);
        self.removed += removed;
        self.added += added;
    }
}

#[derive(Serialize)]
struct FlagTotal {
    flag: &'static str,
    /// Rows of each whole snapshot with the flag.
    before: usize,
    after: usize,
    /// Both snapshots' schemas record the flag; otherwise matched rows are
    /// not compared on it.
    compared: bool,
    /// Matched rows that lost it, and that gained it.
    lost: usize,
    gained: usize,
}

#[derive(Serialize)]
struct FactTotal {
    fact: &'static str,
    #[serde(flatten)]
    moved: Moved,
}

#[derive(Serialize)]
struct TopChange<'a> {
    function: FunctionId<'a>,
    /// Flags, facts, touches and sites the row lost or gained.
    items: usize,
    flags: &'a Delta<&'static str>,
    touches_removed: usize,
    touches_added: usize,
}

/// The totals of a [`Diff`]: what changed, not where.
#[derive(Serialize)]
struct Summary<'a> {
    format: &'static str,
    before: &'a Header,
    after: &'a Header,
    matched_functions: usize,
    added_functions: usize,
    removed_functions: usize,
    changed_functions: usize,
    #[serde(skip_serializing_if = "TypeSignatureChanges::is_empty")]
    type_signatures: TypeSignatureChanges,
    #[serde(skip_serializing_if = "Option::is_none")]
    register_values_available: &'a Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    return_places_available: &'a Option<Change<bool>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unknown_causes_available: &'a Option<Change<bool>>,
    #[serde(flatten)]
    site_schema_changes: &'a SiteSchemaChanges,
    #[serde(flatten)]
    memory_schema_changes: &'a MemorySchemaChanges,
    flags: Vec<FlagTotal>,
    facts: Vec<FactTotal>,
    /// `via_call` witnesses in each whole snapshot.
    via_call: Change<usize>,
    top: Vec<TopChange<'a>>,
}

impl<'a> Summary<'a> {
    fn new(diff: &'a Diff<'a>, before: &Index, after: &Index, top: usize) -> Self {
        let total = |index: &Index, n: usize| index.functions.iter().filter(|f| f.flags()[n].1).count();
        let names = FunctionSummary::default().flags().map(|(name, _)| name);
        let flags = names.iter().enumerate().map(|(n, &flag)| {
            // The unmodeled caveat is a change of its own in the diff.
            let caveat = |f: &FunctionChange<'_>, gained: bool| flag == "unmodeled-instruction"
                && f.unmodeled.as_ref().is_some_and(|change| change.after == gained);
            FlagTotal {
                flag, before: total(before, n), after: total(after, n), compared: !diff.flags_not_compared.contains(&flag),
                lost: diff.changed_functions.iter().filter(|f| f.flags.removed.contains(&flag) || caveat(f, false)).count(),
                gained: diff.changed_functions.iter().filter(|f| f.flags.added.contains(&flag) || caveat(f, true)).count(),
            }
        }).collect();
        let mut facts = [
            "return values", "return origins", "return remainders", "known-caller arguments", "local touches",
            "via_call touches", "indirect sites", "analysis failures", "register interface (inputs, outputs, preserved)",
            "scope of facts (link mode, coverage, provenance)",
            "unknown memory causes", "link-mode effects", "unlisted places",
            "out-writes",
            "remainder call-site discharges",
        ].map(|fact| FactTotal { fact, moved: Moved::default() });
        let mut ranked = Vec::new();
        for f in &diff.changed_functions {
            let split = |touches: &[Touch<'_>]| {
                let via = touches.iter().filter(|touch| touch.via_call).count();
                (touches.len() - via, via)
            };
            let ((local_removed, via_removed), (local_added, via_added)) = (split(&f.touches.removed), split(&f.touches.added));
            let sites = &f.indirect_sites;
            let interface = [&f.inputs, &f.outputs, &f.preserved].iter().filter(|change| change.is_some()).count();
            let scope = usize::from(f.returns_mode.is_some()) + usize::from(f.caller_arguments_incomplete.is_some())
                + usize::from(f.declared_callers.is_some()) + usize::from(f.proved_receipt_here.is_some())
                + usize::from(f.proved_receipt_callers.is_some());
            let counts = [
                (f.returns.removed.len(), f.returns.added.len()),
                (f.return_origins.removed.len(), f.return_origins.added.len()),
                (f.return_remainders.removed.len(), f.return_remainders.added.len()),
                (f.caller_arguments.removed.len(), f.caller_arguments.added.len()),
                (local_removed, local_added),
                (via_removed, via_added),
                (sites.sites.removed.len() + sites.changed.len(), sites.sites.added.len() + sites.changed.len()),
                f.failure.as_ref().map_or((0, 0), |c| (usize::from(c.before.is_some()), usize::from(c.after.is_some()))),
                (interface, interface),
                (scope, scope),
                (usize::from(f.unknown_causes.as_ref().is_some_and(|c| !c.before.is_empty())),
                    usize::from(f.unknown_causes.as_ref().is_some_and(|c| !c.after.is_empty()))),
                f.effects_mode.as_ref().map_or((0, 0), |c| (usize::from(c.before.is_some()), usize::from(c.after.is_some()))),
                f.unlisted.as_ref().map_or((0, 0), |c| (usize::from(!c.before.is_empty()), usize::from(!c.after.is_empty()))),
                (f.out_writes.removed.len(), f.out_writes.added.len()),
                (f.remainder_uses.removed.len(), f.remainder_uses.added.len()),
            ];
            for (fact, (removed, added)) in facts.iter_mut().zip(counts) {
                fact.moved.count(removed, added);
            }
            let items = counts.iter().map(|(removed, added)| removed + added).sum::<usize>()
                + f.flags.removed.len() + f.flags.added.len() + usize::from(f.unmodeled.is_some());
            ranked.push(TopChange {
                function: f.function.after, items, flags: &f.flags,
                touches_removed: f.touches.removed.len(), touches_added: f.touches.added.len(),
            });
        }
        // Most changed first; among equals, the order of the diff.
        ranked.sort_by_key(|change| std::cmp::Reverse(change.items));
        ranked.truncate(top);
        let via_call = |index: &Index| index.functions.iter().map(|f| f.delegated_accesses.len()).sum();
        Self {
            format: "custom-ir-index-diff-summary-v1", before: diff.before, after: diff.after,
            matched_functions: diff.matched_functions, added_functions: diff.added_functions.len(),
            removed_functions: diff.removed_functions.len(), changed_functions: diff.changed_functions.len(),
            type_signatures: diff.type_signatures,
            register_values_available: &diff.register_values_available,
            return_places_available: &diff.return_places_available,
            unknown_causes_available: &diff.unknown_causes_available,
            site_schema_changes: &diff.site_schema_changes,
            memory_schema_changes: &diff.memory_schema_changes,
            flags, facts: facts.into(), via_call: Change { before: via_call(before), after: via_call(after) }, top: ranked,
        }
    }

    fn text(&self, out: &mut impl Write) -> io::Result<()> {
        writeln!(out, "Index diff summary {} ({}/{}/{}) -> {} ({}/{}/{})", self.before.sha1, self.before.isa,
            self.before.abi, self.before.view, self.after.sha1, self.after.isa, self.after.abi, self.after.view)?;
        text_contracts(out, self.before, self.after)?;
        for (what, available) in [("Return values and known-caller arguments", self.register_values_available),
            ("Return origins and remainders", self.return_places_available), ("Unknown memory causes", self.unknown_causes_available)]
        {
            if let Some(available) = available {
                writeln!(out, "{what}: not compared (in the snapshot's schema: {} -> {})", available.before, available.after)?;
            }
        }
        self.site_schema_changes.text(out)?;
        self.memory_schema_changes.text(out)?;
        writeln!(out, "Functions: {} matched, {} added, {} removed, {} changed", self.matched_functions,
            self.added_functions, self.removed_functions, self.changed_functions)?;
        self.type_signatures.text(out)?;
        writeln!(out, "Flags (rows of each snapshot with the flag; matched rows that gained / lost it):")?;
        for flag in self.flags.iter().filter(|flag| flag.before + flag.after + flag.gained + flag.lost != 0) {
            if flag.compared {
                writeln!(out, "  {:<22} {:>7} -> {:<7} +{} / -{}", flag.flag, flag.before, flag.after, flag.gained, flag.lost)?;
            } else {
                writeln!(out, "  {:<22} {:>7} -> {:<7} not compared (one snapshot's schema cannot record it)", flag.flag, flag.before, flag.after)?;
            }
        }
        writeln!(out, "Facts (matched rows with a change; items added / removed):")?;
        for fact in self.facts.iter().filter(|fact| fact.moved.functions != 0) {
            writeln!(out, "  {:<46} {:>6} rows   +{} / -{}", fact.fact, fact.moved.functions, fact.moved.added, fact.moved.removed)?;
        }
        writeln!(out, "via_call witnesses: {} -> {}", self.via_call.before, self.via_call.after)?;
        if !self.top.is_empty() {
            writeln!(out, "Most changed functions (flags, facts, touches and sites lost or gained):")?;
        }
        for change in &self.top {
            write!(out, "  {}: {} items; touches +{} / -{}", change.function, change.items, change.touches_added, change.touches_removed)?;
            for flag in &change.flags.added { write!(out, "; +{flag}")?; }
            for flag in &change.flags.removed { write!(out, "; -{flag}")?; }
            writeln!(out)?;
        }
        Ok(())
    }
}

/// Header contracts only one snapshot states: what the other's rows rest on.
fn text_contracts(out: &mut impl Write, before: &Header, after: &Header) -> io::Result<()> {
    for (sign, from, other) in [('-', before, after), ('+', after, before)] {
        for contract in from.contracts.iter().filter(|contract| !other.contracts.contains(contract)) {
            writeln!(out, "{sign} contract: {contract}")?;
        }
    }
    Ok(())
}

fn text_change<T: fmt::Debug>(out: &mut impl Write, label: &str, change: &Option<Change<T>>) -> io::Result<()> {
    if let Some(c) = change { writeln!(out, "  {label}: {:?} -> {:?}", c.before, c.after)?; }
    Ok(())
}

fn text_cause_change(out: &mut impl Write, change: &Change<UnknownCauses>) -> io::Result<()> {
    write!(out, "  unknown memory causes:")?;
    let mut separator = "";
    for (direction, before, after) in [("reads", change.before.read, change.after.read), ("writes", change.before.write, change.after.write)] {
        if before == after { continue; }
        write!(out, "{separator} {direction}")?;
        separator = ";";
        for (sign, from, other) in [('-', before, after), ('+', after, before)] {
            for cause in from.iter().filter(|&cause| !other.contains(cause)) {
                write!(out, " {sign}{}", cause.as_str())?;
            }
        }
    }
    writeln!(out)
}

#[cfg(test)]
mod tests;
