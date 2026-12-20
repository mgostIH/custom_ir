//! Caller argument facts are aggregated by callee, not joined to witness PCs.
use super::{FnName, Names, Observation};
use ir_analysis::Pc;
use ir_core::ast::RegId;
use serde::Serialize;
use std::{collections::BTreeMap, io::{self, Write}};

const SCOPE: &str = "Observed constant-selector evidence (known direct callers; unpaired by site; not exhaustive)";
const MAX_GROUPS: usize = 6;
/// From here up a constant is the size of an address, not a selector.
const ADDRESS_SIZED: u64 = 1 << 16;

#[derive(Clone, Copy, Default, Serialize)]
struct Association {
    local: bool,
    via_call: bool,
    guarded_effects: bool,
    declared_contract: bool,
    proved_receipt: bool,
}

#[derive(Serialize)]
struct Group<'a> {
    function: Pc,
    label: String,
    register: u16,
    register_name: String,
    constants: &'a [u64],
    constants_truncated: bool,
    observed_direct_sites: u32,
    nonconstant_sites: u32,
    known_callers_incomplete: bool,
    field_association: Association,
}

impl Group<'_> {
    /// Pointer-valued (an address-sized constant), then utility-wide (more
    /// constants than the index keeps): both rank after scalar selectors.
    fn rank(&self) -> (bool, bool) {
        (self.constants.iter().any(|&constant| constant >= ADDRESS_SIZED), self.constants_truncated)
    }
}

#[derive(Serialize)]
pub(super) struct Breakdown<'a> {
    groups: Vec<Group<'a>>,
    omitted_groups: usize,
}

impl<'a> Breakdown<'a> {
    pub(super) fn new<'s, 'row: 's>(names: &Names<'a>, sites: impl Iterator<Item = &'s Observation<'row>>) -> Self {
        let mut associated: BTreeMap<Pc, Association> = BTreeMap::new();
        for site in sites {
            // Pair field observations with the function that owns the local
            // access, or the immediate callee of a delegated one. Never pair
            // an aggregate entry value with a particular caller/source/leaf.
            let function = site.via_call.map_or(site.function.entry, |call| call.callee);
            let evidence = associated.entry(function).or_default();
            evidence.local |= site.via_call.is_none();
            evidence.via_call |= site.via_call.is_some();
            // Any access of a guarded row may rest on an out-write reload.
            evidence.guarded_effects |= site.function.machine().effects.guarded;
            evidence.declared_contract |= site.function.machine().declared;
            evidence.proved_receipt |= site.function.local().proved_receipt;
        }
        let mut groups = Vec::new();
        for (entry, mut evidence) in associated {
            let Some(row) = names.callee_view().get(entry) else { continue; };
            evidence.declared_contract |= row.joined().declared_callers;
            evidence.proved_receipt |= row.joined().proved_receipt_callers;
            for arg in &row.joined().caller_arguments {
                // Keep possible scalar selectors: ABI argument registers (where
                // the index names its ABI) not known to hold addresses.
                if arg.constants.is_empty() || row.local().input_types.get(&arg.register).is_some_and(|ty| ty.is_pointer() || ty.is_code())
                    || names.abi.is_some_and(|abi| !abi.args.contains(&RegId(arg.register)))
                {
                    continue;
                }
                groups.push(Group {
                    function: entry, label: FnName(names, Some(row), entry).to_string(),
                    register: arg.register, register_name: names.register(arg.register).to_string(),
                    constants: &arg.constants, constants_truncated: arg.constants_truncated,
                    observed_direct_sites: arg.sites, nonconstant_sites: arg.nonconstant_sites,
                    known_callers_incomplete: row.joined().caller_arguments_incomplete, field_association: evidence,
                });
            }
        }
        // Scalar selectors first: no address-sized constant, then not more
        // constants than the index keeps, then the smallest share of
        // nonconstant sites, then the most sites.
        groups.sort_by(|a, b| a.rank().cmp(&b.rank())
            .then_with(|| (u64::from(a.nonconstant_sites) * u64::from(b.observed_direct_sites.max(1)))
                .cmp(&(u64::from(b.nonconstant_sites) * u64::from(a.observed_direct_sites.max(1)))))
            .then_with(|| b.observed_direct_sites.cmp(&a.observed_direct_sites))
            .then_with(|| (a.function, a.register).cmp(&(b.function, b.register))));
        let omitted_groups = groups.len().saturating_sub(MAX_GROUPS);
        groups.truncate(MAX_GROUPS);
        Self { groups, omitted_groups }
    }

    pub(super) fn is_empty(&self) -> bool { self.groups.is_empty() }

    pub(super) fn render(&self, out: &mut impl Write) -> io::Result<()> {
        if self.is_empty() { return Ok(()); }
        writeln!(out, "    {SCOPE}:")?;
        for g in &self.groups {
            write!(out, "      {} {}={{", g.label, g.register_name)?;
            for (i, constant) in g.constants.iter().enumerate() {
                if i != 0 { write!(out, ", ")?; }
                write!(out, "{constant:#x}")?;
            }
            if g.constants_truncated { write!(out, ", …")?; }
            write!(out, "}} ({} known direct sites, {} nonconstant", g.observed_direct_sites, g.nonconstant_sites)?;
            if g.known_callers_incomplete { write!(out, "; incomplete even among known callers")?; }
            write!(out, "); {}", match (g.field_association.local, g.field_association.via_call) {
                (true, true) => "local field and via_call evidence", (true, false) => "local field evidence", _ => "via_call evidence",
            })?;
            for (flag, label) in [(g.field_association.guarded_effects, "guarded-effects"),
                (g.field_association.declared_contract, "declared-contract"), (g.field_association.proved_receipt, "proved-receipt")]
            {
                if flag { write!(out, " [{label}]")?; }
            }
            writeln!(out)?;
        }
        if self.omitted_groups != 0 { writeln!(out, "      … {} more selector groups", self.omitted_groups)?; }
        Ok(())
    }
}

#[derive(Serialize)]
pub(super) struct FieldBreakdown<'a> {
    pub(super) layout_base: u64,
    pub(super) pointer_cell: bool,
    #[serde(skip_serializing_if = "crate::is_false")]
    pub(super) unmapped_cell: bool,
    #[serde(skip_serializing_if = "crate::is_false")]
    pub(super) partially_mapped_cell: bool,
    pub(super) offset: i128,
    pub(super) width: u16,
    pub(super) stride: i64,
    pub(super) table: Option<u64>,
    #[serde(rename = "type_hints", skip_serializing_if = "std::collections::BTreeSet::is_empty")]
    pub(super) hints: std::collections::BTreeSet<crate::FieldType>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) evidence: Option<Breakdown<'a>>,
}

pub(super) fn render_json(layout: bool, selector: &str, fields: Vec<FieldBreakdown<'_>>,
    preview: Option<&crate::display::ImagePreview>, out: &mut impl Write) -> io::Result<()> {
    #[derive(Serialize)]
    struct Report<'a, 'b> {
        query: &'static str,
        selector: &'a str,
        scope: &'static str,
        fields: Vec<FieldBreakdown<'b>>,
        #[serde(rename = "initial-image-bytes", skip_serializing_if = "Option::is_none")]
        preview: Option<&'a crate::display::ImagePreview>,
    }
    crate::display::write_address_json(out, &Report {
        query: if layout { "global-struct" } else { "who-touches" }, selector, scope: SCOPE, fields, preview,
    })?;
    writeln!(out)
}
