//! Compact lookup metadata shared by archival and seekable query sessions.
use std::{collections::BTreeSet, io::Write};

use ir_analysis::Pc;
use serde::{Deserialize, Serialize};

use super::{FunctionLabel, NameTier, Names, is_call, is_indirect, select_entry, unsourced_calls};
use crate::{PublishedSummary, Index, driver::HardwareNames, symbol};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Selectors {
    // The pair is sorted by literal name, then PC. Body slots index this
    // table in PC order; an alias and a body name can share the same pair.
    names: Vec<(String, Pc)>,
    bodies: Vec<usize>,
    addresses: Vec<Pc>,
    called: Vec<Pc>,
}

impl Selectors {
    pub(crate) fn build(index: &Index) -> (Self, Vec<usize>) {
        let mut names: Vec<_> = index.presentation_symbols().map(|(name, pc)| (name.to_owned(), pc)).collect();
        names.sort_unstable();
        names.dedup();
        let mut ordinals: Vec<_> = (0..index.functions.len()).collect();
        ordinals.sort_unstable_by_key(|&ordinal| index.functions[ordinal].entry);
        let bodies = ordinals.iter().map(|&ordinal| {
            let f = &index.functions[ordinal];
            names.binary_search_by_key(&(f.name.as_str(), f.entry), |(name, pc)| (name.as_str(), *pc))
                .expect("body name was added above")
        }).collect();
        let mut addresses: Vec<_> = names.iter().map(|(_, pc)| *pc).collect();
        let mut called = Vec::new();
        for f in &index.functions {
            for edge in &f.joined().calls {
                if is_call(edge) { called.push(edge.target); }
                if is_call(edge) || is_indirect(edge) { addresses.push(edge.target); }
            }
            addresses.extend(unsourced_calls(f).flat_map(|site| site.targets.iter().copied()));
        }
        addresses.sort_unstable_by_key(|&Pc(context, addr)| (addr, context));
        addresses.dedup();
        called.sort_unstable();
        called.dedup();
        (Self { names, bodies, addresses, called }, ordinals)
    }

    pub(crate) fn validate(&self) -> Result<(), String> {
        if !self.names.windows(2).all(|pair| pair[0] < pair[1])
            || self.bodies.iter().any(|&i| i >= self.names.len())
            || !self.bodies.windows(2).all(|pair| self.names[pair[0]].1 < self.names[pair[1]].1)
            || !self.addresses.windows(2).all(|p| (p[0].1, p[0].0) < (p[1].1, p[1].0))
            || !self.called.windows(2).all(|pair| pair[0] < pair[1])
        {
            return Err("invalid query directory ordering or body slot".into());
        }
        Ok(())
    }

    pub(crate) fn symbols(&self) -> impl Iterator<Item = (&str, Pc)> {
        self.names.iter().map(|(name, entry)| (name.as_str(), *entry))
    }

    pub(crate) fn validate_sources(&self, index: &Index, bodies: &mut [(Pc, String)]) -> Result<(), String> {
        bodies.sort_unstable_by_key(|&(pc, _)| pc);
        if bodies.len() != self.body_count() || bodies.iter().enumerate()
            .any(|(slot, (entry, name))| self.body(slot) != (name.as_str(), *entry)) {
            return Err("query body names disagree with source archive".into());
        }
        let mut names: Vec<_> = index.presentation_symbols()
            .chain(bodies.iter().map(|(pc, name)| (name.as_str(), *pc))).collect();
        names.sort_unstable();
        names.dedup();
        if self.symbols().ne(names) {
            return Err("query selector names disagree with source archive".into());
        }
        Ok(())
    }

    pub(crate) fn body_count(&self) -> usize { self.bodies.len() }

    pub(crate) fn body(&self, slot: usize) -> (&str, Pc) {
        let (name, entry) = &self.names[self.bodies[slot]];
        (name, *entry)
    }

    pub(crate) fn body_slot(&self, entry: Pc) -> Option<usize> {
        self.bodies.binary_search_by_key(&entry, |&i| self.names[i].1).ok()
    }

    fn name_at(&self, entry: Pc) -> Option<&str> {
        self.body_slot(entry).map(|slot| self.body(slot).0)
    }

    fn by_name(&self, value: &str, tier: NameTier) -> BTreeSet<Pc> {
        match tier {
            NameTier::Exact => {
                let from = self.names.partition_point(|(name, _)| name.as_str() < value);
                self.names[from..].iter().take_while(|(name, _)| name == value).map(|(_, pc)| *pc).collect()
            }
            NameTier::Scoped => symbol::query_path(value).map_or_else(BTreeSet::new, |path| {
                self.names.iter().filter(|(name, _)| symbol::matches(name, &path)).map(|(_, pc)| *pc).collect()
            }),
            NameTier::Substring => self.names.iter().filter(|(name, _)| name.contains(value)).map(|(_, pc)| *pc).collect(),
        }
    }

    /// The compact directory's `called` set includes unproved candidates.
    /// Only a literal with competing raw and extended targets needs edge kinds.
    pub(crate) fn needs_call_evidence(&self, index: &Index, value: &str) -> bool {
        if index.header.semantic_contract.isa != "mips" { return false; }
        let Some(raw) = crate::overlay::PcSelector::parse(value) else { return false };
        let Ok(at) = raw.mips() else { return false };
        let has = |addr| match raw.context {
            Some(ctx) => self.addresses.binary_search_by_key(&(addr, ctx), |pc| (pc.1, pc.0)).is_ok(),
            None => self.addresses.binary_search_by_key(&addr, |pc| pc.1).is_ok(),
        };
        raw.pc != at.pc && has(raw.pc) && has(at.pc)
            && !self.names.iter().any(|(_, pc)| pc.1 == raw.pc && raw.context.is_none_or(|ctx| pc.0 == ctx))
    }

    fn by_name_with_overlay(
        &self,
        overlay: Option<&crate::overlay::Overlay>,
        value: &str,
        tier: NameTier,
    ) -> BTreeSet<Pc> {
        let mut found = self.by_name(value, tier);
        if let Some(o) = overlay {
            let scoped = matches!(tier, NameTier::Scoped).then(|| symbol::query_path(value)).flatten();
            let hit = |s: &str| match tier {
                NameTier::Exact => s == value,
                NameTier::Scoped => scoped.as_ref().is_some_and(|path| symbol::matches(s, path)),
                NameTier::Substring => s.contains(value),
            };
            found.extend(o.functions.iter().filter_map(|(key, note)| {
                note.name.as_ref().map(|s| s.value.as_str()).is_some_and(hit)
                    .then(|| crate::overlay::parse_pc(key)).flatten()
            }));
        }
        found
    }

    pub(crate) fn select_exact_first(
        &self,
        index: &Index,
        overlay: Option<&crate::overlay::Overlay>,
        value: &str,
    ) -> Result<Pc, String> {
        if !super::has_explicit_at_qualifier(value) {
            let exact = if crate::overlay::PcSelector::explicit_coordinate(value) {
                self.by_name(value, NameTier::Exact)
            } else {
                self.by_name_with_overlay(overlay, value, NameTier::Exact)
            };
            if exact.len() == 1 { return Ok(*exact.first().expect("unique match")); }
            if !exact.is_empty() { return Err(format!("ambiguous function {value:?}: qualify with @PC/context")); }
        }
        let mut names = index.query_names(None, None);
        names.sidecar = overlay;
        select_entry(index, value, |value, tier| self.by_name_with_overlay(overlay, value, tier), |addr| {
            let from = self.addresses.partition_point(|pc| pc.1 < addr);
            self.addresses[from..].iter().take_while(|pc| pc.1 == addr).copied().collect()
        }, |pc| self.body_slot(pc).is_some() || self.names.iter().any(|(_, entry)| *entry == pc),
            |pc| FunctionLabel(&names, self.name_at(pc), pc).to_string())
    }

    pub(crate) fn select(&self, index: &Index, value: &str) -> Result<Pc, String> {
        let names = index.query_names(None, None);
        select_entry(index, value, |value, tier| self.by_name(value, tier), |addr| {
            let from = self.addresses.partition_point(|pc| pc.1 < addr);
            self.addresses[from..].iter().take_while(|pc| pc.1 == addr).copied().collect()
        }, |pc| self.body_slot(pc).is_some() || self.names.iter().any(|(_, entry)| *entry == pc),
            |pc| FunctionLabel(&names, self.name_at(pc), pc).to_string())
    }

    pub(crate) fn list_functions(&self, index: &Index, project: Option<&ir_analysis::project::Project>,
        options: super::QueryOptions<'_>, out: impl Write,
    ) -> Result<(), String> {
        let mut names = index.query_names(project, None);
        names.sidecar = options.overlay;
        super::lookup::list_functions(&names, (0..self.body_count()).map(|slot| self.body(slot)), options.json, out)
            .map_err(|error| error.to_string())
    }

}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FunctionFormat {
    CompactText,
    VerboseText,
    Json,
}

impl FunctionFormat {
    pub(crate) fn from_flags(json: bool, verbose: bool) -> Result<Self, String> {
        match (json, verbose) {
            (true, true) => Err("--verbose applies only to text output".into()),
            (true, false) => Ok(Self::Json),
            (false, true) => Ok(Self::VerboseText),
            (false, false) => Ok(Self::CompactText),
        }
    }
}

impl Selectors {
    pub(crate) fn render_function(
        &self, index: &Index, entry: Pc, body: Result<&PublishedSummary, bool>,
        hardware: Option<HardwareNames<'_>>, format: FunctionFormat, out: &mut impl Write,
    ) -> Result<(), String> {
        let names: Names<'_> = index.query_names(None, hardware);
        let result = match format {
            FunctionFormat::Json => index.render_function_json(entry, body.ok(), out),
            FunctionFormat::CompactText | FunctionFormat::VerboseText => match body {
                Ok(body) => index.render_function(&names, body, |pc| self.name_at(pc), format == FunctionFormat::VerboseText, out),
                Err(linked_missing) => {
                    let linked = linked_missing || names.linked_entry(entry);
                    Index::render_missing_function(&names, entry, self.called.binary_search(&entry).is_ok(), linked, out)
                }
            },
        };
        result.map_err(|e| e.to_string())
    }
}
