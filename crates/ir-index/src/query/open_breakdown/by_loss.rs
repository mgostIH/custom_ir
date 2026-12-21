//! Index-only frontier view. An absent derivation is not evidence of a particular blocker.
use super::*;
use crate::{FlowLoss, display::ReturnEncoding};
use ir_analysis::codeptr::flow::Blocker;

use std::collections::{HashMap, HashSet};

type Address = (u32, u64);
fn address(Pc(ctx, pc): Pc) -> Address { (ctx, pc) }

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum NoteKey { Return(Address), Block(u32) }

fn note(line: &str) -> Option<(NoteKey, &str)> {
    use crate::compact::diagnostics::{rejection, Rejection};
    match rejection(line)? {
        Rejection::Return(pc, rest) => Some((NoteKey::Return(address(pc)), rest.strip_prefix(' ').unwrap_or(rest))),
        Rejection::Stack(block, _) | Rejection::Factory(block, _) => Some((NoteKey::Block(block), line)),
        Rejection::Export(_) => None,
    }
}

fn note_keys(site: &IndirectRecord) -> impl Iterator<Item = NoteKey> {
    site.block.map(NoteKey::Block).into_iter().chain(site.source.filter(|_| site.kind == SiteKind::IndirectJump)
        .map(|pc| NoteKey::Return(address(pc))))
}

fn return_encoding(
    site: &IndirectRecord,
    proved: impl FnOnce(Address) -> bool,
    record: impl FnOnce(Address) -> Option<(Option<bool>, bool)>,
) -> Option<ReturnEncoding> {
    let pc = address(site.source.filter(|_| site.kind == SiteKind::IndirectJump)?);
    if proved(pc) { return Some(ReturnEncoding::Machine); }
    let (link_bit, _rejected) = record(pc)?;
    Some(ReturnEncoding::Native { link_bit })
}

impl PublishedSummary {
    /// A proved return takes precedence even if its native encoding was recorded too.
    pub fn site_return_encoding(&self, site: &IndirectRecord) -> Option<ReturnEncoding> {
        return_encoding(
            site,
            |pc| self.local().machine_return_sites.contains(&Pc(pc.0, pc.1)),
            |pc| {
                self.local()
                    .return_encodings
                    .iter()
                    .find(|rec| address(rec.pc) == pc)
                    .map(|rec| (rec.link_bit, rec.rejection.is_some()))
            },
        )
    }

    /// A marker belongs to its original site, not every transfer in this body.
    pub fn site_rejections(&self, site: &IndirectRecord) -> Vec<&str> {
        self.diagnostics().iter().filter_map(|line| {
            let (key, reason) = note(line)?;
            (!reason.is_empty() && note_keys(site).any(|k| k == key)).then_some(reason)
        }).collect()
    }
}

// Only point lookups: hash iteration order never affects grouping or witnesses.
#[derive(Default)]
struct Diagnostics<'a> {
    losses: HashMap<(Option<Address>, Option<u32>, SiteKind), &'a FlowLoss>,
    notes: HashMap<NoteKey, Vec<(usize, &'a str)>>,
    encodings: HashMap<Address, &'a crate::summary::ReturnSiteRecord>,
    proved: HashSet<Address>,
}

impl<'a> Diagnostics<'a> {
    fn index(f: &'a PublishedSummary, examples: bool) -> Self {
        let mut out = Self::default();
        out.proved.extend(f.local().machine_return_sites.iter().copied().map(address));
        for rec in &f.local().return_encodings {
            out.encodings.entry(address(rec.pc)).or_insert(rec);
        }
        for loss in &f.joined().flow_losses {
            out.losses.entry((loss.source.map(address), loss.block, loss.kind)).or_insert(loss);
        }
        if examples {
            for (i, line) in f.diagnostics().iter().enumerate() {
                if let Some((key, reason)) = note(line) && !reason.is_empty() {
                    out.notes.entry(key).or_default().push((i, reason));
                }
            }
        }
        out
    }

    fn rejections(&self, site: &IndirectRecord) -> Vec<&'a str> {
        let mut notes: Vec<_> = note_keys(site).filter_map(|k| self.notes.get(&k)).flatten().collect();
        notes.sort_unstable_by_key(|(i, _)| *i);
        notes.into_iter().map(|(_, reason)| *reason).collect()
    }
}

fn shape(diagnostics: &Diagnostics<'_>, s: &IndirectRecord, imports: &BTreeSet<u64>) -> &'static str {
    if let Some(encoding) = return_encoding(
        s,
        |pc| diagnostics.proved.contains(&pc),
        |pc| diagnostics.encodings.get(&pc).map(|rec| (rec.link_bit, rec.rejection.is_some())),
    ) {
        return encoding.label();
    }
    if s.evidence.slot.is_some() { return "vptr_slot"; }
    if s.location.is_some_and(|a| imports.contains(&a)) { return "import_coordinate"; }
    match s.kind {
        SiteKind::IndirectJump => "indirect_jump",
        SiteKind::ComputedCall => "computed_call",
        SiteKind::TrampolineCall => "trampoline_call",
    }
}

fn receiver_kind(receiver: Option<&str>) -> &'static str {
    match receiver {
        Some("static:0x0" | "null") => "null",
        Some(s) if s.starts_with("entry:") => "entry",
        Some(s) if s.starts_with("result:") => "result",
        Some(s) if s.starts_with("load:") => "load",
        Some(s) if s.starts_with("static:") => "static",
        _ => "absent",
    }
}

#[derive(Eq, PartialEq, Ord, PartialOrd, Serialize)]
struct Key<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    return_rejection: Option<&'a str>,
    transfer_shape: &'static str,
    #[serde(serialize_with = "blocker_name")]
    blocker: Option<Blocker>,
    receiver_kind: &'static str,
    owner_relation: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    budget: Option<crate::BudgetKind>,
}

fn blocker_name<S: serde::Serializer>(reason: &Option<Blocker>, s: S) -> Result<S::Ok, S::Error> {
    match reason { Some(b) => b.serialize(s), None => s.serialize_str("no_diagnostic") }
}

#[derive(Serialize)]
struct Witness<'a> {
    #[serde(skip)]
    ordinal: usize,
    function_entry: Pc,
    function_name: &'a str,
    site_pc: Option<Pc>,
    block: Option<u32>,
    frontier: Option<&'a FlowLoss>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    first_rejections: Vec<&'a str>,
}

impl Witness<'_> {
    fn order(&self) -> ExampleOrder {
        let address_order = |Pc(ctx, pc)| (pc, ctx);
        (address_order(self.function_entry), self.site_pc.map_or((u64::MAX, u32::MAX), address_order), self.block, self.ordinal)
    }
}

#[derive(Serialize)]
struct Group<'a> {
    #[serde(flatten)]
    key: Key<'a>,
    count: usize,
    examples: Vec<Witness<'a>>,
}

#[derive(Serialize)]
struct Breakdown<'a> { open_sites: usize, groups: Vec<Group<'a>> }

fn report(index: &Index, limit: usize) -> Breakdown<'_> {
    let imports = index.objects.iter().filter_map(|o| o.import_entry().map(|pc| pc.1)).collect();
    let mut groups = BTreeMap::<Key, (usize, Vec<Witness<'_>>)>::new();
    let mut open_sites = 0;
    for f in &index.functions {
        let mut open = f.joined().indirect_sites.iter().flatten().enumerate().filter(|(_, s)| s.completeness == Completeness::Open).peekable();
        if open.peek().is_none() { continue; }
        let diagnostics = Diagnostics::index(f, limit != 0);
        for (ordinal, s) in open {
            open_sites += 1;
            let frontier = diagnostics.losses.get(&(s.source.map(address), s.block, s.kind));
            let blocker = frontier.map(|l| l.blocker);
            let key = Key {
                return_rejection: s.source.filter(|_| s.kind == SiteKind::IndirectJump)
                    .and_then(|pc| diagnostics.encodings.get(&address(pc)))
                    .and_then(|rec| rec.rejection.as_deref()),
                transfer_shape: shape(&diagnostics, s, &imports), blocker,
                receiver_kind: receiver_kind(frontier.and_then(|l| l.receiver.as_deref())),
                owner_relation: frontier.map_or("absent", |l| if l.owner == f.entry { "consumer" } else { "frontier" }),
                budget: frontier.filter(|l| l.blocker == Blocker::BudgetExhausted).and_then(|l| l.budget),
            };
            let (count, examples) = groups.entry(key).or_default();
            *count += 1;
            if limit == 0 { continue; }
            let mut witness = Witness { ordinal, function_entry: f.entry, function_name: &f.name, site_pc: s.source,
                block: s.block, frontier: None, first_rejections: Vec::new() };
            let at = if limit == usize::MAX { examples.len() } else { examples.partition_point(|w| w.order() < witness.order()) };
            if at >= limit { continue; }
            witness.frontier = frontier.copied();
            witness.first_rejections = diagnostics.rejections(s);
            if examples.len() == limit { examples.pop(); }
            examples.insert(at, witness);
        }
    }
    let groups = groups.into_iter().map(|(key, (count, mut examples))| {
        if limit == usize::MAX { examples.sort_unstable_by_key(Witness::order); }
        Group { key, count, examples }
    }).collect();
    Breakdown { open_sites, groups }
}

pub(in crate::query) fn write_frontier(out: &mut impl Write, l: &FlowLoss,
    contract: Option<&crate::SemanticContract>) -> io::Result<()> {
    write!(out, "{}", crate::display::pc(contract, l.owner))?;
    if let Some(id) = l.at_block { write!(out, " bb{id}")?; }
    if let Some(i) = l.instruction { write!(out, ":{i}")?; }
    if let Some(r) = &l.receiver { write!(out, " receiver={}", crate::display::text_token(r))?; }
    if let Some(field) = l.field { write!(out, " field={field:+}")?; }
    // A numeric cell has no placement provenance, even inside a library window.
    if let Some(coordinate) = l.coordinate { write!(out, " coordinate={coordinate:#x}")?; }
    if l.publications != 0 { write!(out, " publications={}", l.publications)?; }
    if let Some((lo, hi)) = l.stack_interval { write!(out, " stack=[{lo},{hi})")?; }
    if let Some(pc) = l.store { write!(out, " store={}", crate::display::pc(contract, pc))?; }
    if let Some(pc) = l.callee { write!(out, " callee={}", crate::display::pc(contract, pc))?; }
    Ok(())
}

pub(in crate::query) fn write(index: &Index, limit: usize, json: bool, out: &mut impl Write) -> io::Result<()> {
    let report = report(index, limit);
    if json { serde_json::to_writer(&mut *out, &report)?; return writeln!(out); }
    writeln!(out, "Open indirect sites: {} (by loss)", report.open_sites)?;
    for Group { key, count, examples } in report.groups {
        let name = serde_json::to_value(key.blocker)?;
        write!(out, "{} blocker={} receiver={} owner={}", key.transfer_shape,
            name.as_str().unwrap_or("no_diagnostic"), key.receiver_kind, key.owner_relation)?;
        if let Some(tag) = key.budget { write!(out, " budget={tag}")?; }
        if let Some(reason) = key.return_rejection { write!(out, " return_rejection={reason}")?; }
        writeln!(out, ": {count}")?;
        for w in examples {
            write!(out, "  {} {}", w.function_entry, w.function_name)?;
            if let Some(pc) = w.site_pc { write!(out, " site={pc}")?; }
            if let Some(block) = w.block { write!(out, " block={block}")?; }
            if let Some(l) = w.frontier {
                write!(out, " frontier=")?;
                write_frontier(out, l, Some(&index.header.semantic_contract))?;
            }
            for reason in w.first_rejections { write!(out, " {reason}")?; }
            writeln!(out)?;
        }
    }
    Ok(())
}
