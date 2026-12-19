//! Opt-in inter-image constraints. Node numbers are scheme-local; `append` freshens
//! every instantiation. Sites remain in the originating image's coordinates.
use super::{Scheme, summary::Summary};
use crate::{Signature, model::{Affine, Claim, Field, Graph, Node, Origin, SourceImage, Tag, Witnesses}};
use ir_core::ast::{RegId, Width};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

const NODES: usize = 512;
const ROWS: usize = 2048;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Structure {
    Withheld,
    OverBudget,
    V1(Box<Payload>),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Payload {
    count: usize,
    inputs: Vec<(RegId, Node)>,
    outputs: Vec<(RegId, Node)>,
    widths: Vec<(Node, Width)>,
    copies: Vec<(Node, Node)>,
    fields: Vec<(Node, Field, Node, Vec<Origin>)>,
    claims: Vec<(Node, Claim, Vec<Origin>)>,
    affine: Vec<Affine>,
    extensions: Vec<(Node, Node, Tag)>,
    transfers: Vec<(Origin, crate::model::TransferUse)>,
    reduced: bool,
    widened: bool,
}

impl Structure {
    pub(crate) fn qualified_sources(&self) -> impl Iterator<Item = SourceImage> + '_ {
        let payload = match self { Self::V1(s) => Some(s), Self::Withheld | Self::OverBudget => None };
        payload.into_iter().flat_map(|s| s.fields.iter().flat_map(|r| &r.3)
            .chain(s.claims.iter().flat_map(|r| &r.2))
            .chain(s.transfers.iter().map(|r| &r.0))).filter_map(|o| o.image)
    }

    pub(super) fn from_summary(s: &Summary) -> Self {
        let g = &s.graph;
        let rows = g.subtypes.len() + g.fields.len() + g.tag_origins.len() + g.affines.len() + g.extensions.len()
            + s.signature.inputs.len() + s.signature.outputs.len() + s.widths.len()
            + g.transfer_sites.values().map(|set| set.len()).sum::<usize>();
        if g.count > NODES || rows > ROWS { return Self::OverBudget; }
        Self::V1(Box::new(Payload {
            count: g.count,
            inputs: s.signature.inputs.iter().map(|(&r,&n)| (r,n)).collect(),
            outputs: s.signature.outputs.iter().map(|(&r,&n)| (r,n)).collect(),
            widths: s.widths.iter().map(|(&n,&w)| (n,w)).collect(),
            copies: g.subtypes.to_vec(),
            fields: g.fields.iter().map(|&(a, f, b)| (a, f, b,
                g.field_origins((a, f, b)).into_iter().flat_map(Witnesses::iter).copied().collect())).collect(),
            claims: g.tag_origins.iter().map(|&((n,c), ref w)| (n,c,w.iter().copied().collect())).collect(),
            affine: g.affines.to_vec(), extensions: g.extensions.to_vec(),
            transfers: g.transfer_sites.iter().flat_map(|(&o, set)| set.iter().map(move |u| (o, u.clone()))).collect(),
            reduced: s.reduced, widened: s.widened,
        }))
    }

    pub(crate) fn export(scheme: &Scheme) -> Self {
        if scheme.withheld { Self::Withheld } else { Self::from_summary(&scheme.constraints) }
    }

    pub(crate) fn install(&self, scheme: &mut Scheme, source: &str) -> Result<(), String> {
        let Self::V1(s) = self else { return Ok(()) };
        let image: SourceImage = source.parse()?;
        let rows = s.inputs.len() + s.outputs.len() + s.widths.len() + s.copies.len() + s.fields.len() + s.claims.len() + s.affine.len() + s.extensions.len();
        if s.count > NODES || rows + s.transfers.len() > ROWS { return Err("structural export exceeds wire budget".into()); }
        let node = |n: Node| if n.0 < s.count { Ok(()) } else { Err("invalid structural export node") };
        for &(reg,n) in &s.inputs { node(n)?; if !scheme.interface.inputs.contains(&reg) { return Err("unknown structural input".into()); } }
        for &(reg,n) in &s.outputs { node(n)?; if !scheme.interface.outputs.contains(&reg) { return Err("unknown structural output".into()); } }
        for &(n,_) in &s.widths { node(n)?; }
        let inputs: BTreeMap<_,_> = s.inputs.iter().copied().collect();
        let outputs: BTreeMap<_,_> = s.outputs.iter().copied().collect();
        let widths: BTreeMap<_,_> = s.widths.iter().copied().collect();
        if (inputs.len(), outputs.len(), widths.len()) != (s.inputs.len(), s.outputs.len(), s.widths.len()) {
            return Err("duplicate structural port or width".into());
        }
        let witnesses = |origins: &[Origin]| -> Result<Witnesses, String> {
            if origins.len() > Witnesses::LIMIT { return Err("structural export exceeds witness cap".into()); }
            let mut w = Witnesses::default();
            for mut o in origins.iter().copied() { o.image.get_or_insert(image); w.insert(o); }
            Ok(w)
        };
        let mut g = Graph { count: s.count, ..Graph::default() };
        for (origin, usage) in &s.transfers {
            if usage.abi.len() > 64 || usage.inputs.len() + usage.outputs.len() > 256 {
                return Err("invalid structural transfer use".into());
            }
            if usage.inputs.windows(2).chain(usage.outputs.windows(2)).any(|w| w[0].0 >= w[1].0) || usage.jump && !usage.outputs.is_empty() {
                return Err("invalid structural transfer ports".into());
            }
            let mut o = *origin;
            o.image.get_or_insert(image);
            g.transfer_sites.entry(o).or_default().insert(usage.clone());
        }
        for &(a,b) in &s.copies { node(a)?; node(b)?; g.flow(a,b); }
        for (a,f,b,origins) in &s.fields {
            node(*a)?; node(*b)?;
            let row = (*a,*f,*b);
            if !g.fields.insert(row) { return Err("duplicate structural field".into()); }
            if !origins.is_empty() { g.field_origins.insert(row,witnesses(origins)?); }
        }
        for (n,c,origins) in &s.claims { node(*n)?; g.observe(*n, *c, &witnesses(origins)?); }
        for &a in &s.affine {
            node(a.base)?; node(a.result)?;
            if a.width.bits() > 64 || (a.kind == crate::model::AffineKind::Alignment && a.delta != 0) { return Err("invalid structural affine".into()); }
            g.affine(a);
        }
        for &(a,b,t) in &s.extensions {
            node(a)?; node(b)?;
            if !matches!(t,Tag::Signed | Tag::Unsigned) { return Err("invalid structural extension".into()); }
            g.extensions.insert((a,b,t));
        }
        scheme.constraints = std::sync::Arc::new(Summary {
            graph: g.into(), signature: Signature { inputs, outputs, ..Default::default() },
            widths, reduced: s.reduced, widened: s.widened,
            proved_receipt: false,
        });
        scheme.withheld = false;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AccessKind, effects::{Effects, ExportSummary}, extract::Interface, solve};
    use ir_core::{ast::{BlockId, ContextId}, provenance::{Address, Site}};

    #[test]
    fn wire_rejects_duplicate_structural_fields_even_without_origins() -> Result<(), String> {
        let mut graph = Graph::default();
        let base = graph.fresh();
        let value = graph.fresh();
        graph.field(base, Field { access: AccessKind::Load, offset: 4, width: Width::B32, big_endian: false }, value);
        let Structure::V1(mut raw) = Structure::from_summary(&Summary { graph: graph.into(), ..Default::default() })
            else { return Err("missing structure".into()); };
        let mut scheme = Scheme::linked(Interface::default(), Default::default());
        let source = "ab".repeat(20);
        Structure::V1(raw.clone()).install(&mut scheme, &source)?;
        let mut duplicate = raw.fields[0].clone();
        duplicate.3.push(Origin { image: None, function: Address { context: ContextId(0), pc: 12 },
            address: None, site: Site::Term(BlockId(0)) });
        raw.fields.push(duplicate);
        assert_eq!(Structure::V1(raw).install(&mut scheme, &source), Err("duplicate structural field".into()));
        Ok(())
    }

    #[test]
    fn correlated_exports_are_fresh_and_keep_foreign_evidence() -> Result<(), String> {
        let mut g = Graph::default();
        let [a, b, common] = std::array::from_fn(|_| g.fresh());
        g.flow(common, a);
        g.flow(common, b);
        let site = Origin { image: None, function: Address { context: ContextId(0), pc: 12 }, address: None, site: Site::Term(BlockId(0)) };
        let claim = Claim { tag: Tag::Pointer, direction: crate::Direction::Requires, strength: crate::Strength::Strong };
        let mut witnesses = Witnesses::default();
        witnesses.insert(site);
        g.observe(a, claim, &witnesses);
        let interface = Interface { outputs: [RegId(0), RegId(1)].into(), ..Default::default() };
        let mut local = Scheme::linked(interface.clone(), Default::default());
        local.withheld = false;
        local.constraints = std::sync::Arc::new(Summary { graph: g.into(), signature: Signature { outputs: [(RegId(0),a),(RegId(1),b)].into(), ..Default::default() }, ..Default::default() });
        let export = ExportSummary::new(&Effects::default(), &local);
        let json = serde_json::to_string(&export).map_err(|e| e.to_string())?;
        let received: ExportSummary = serde_json::from_str(&json).map_err(|e| e.to_string())?;
        assert!(received.import(&[])?.1.withheld());
        assert!(received.import_with_source(&[], Some("not a digest")).is_err());
        let (_, imported) = received.import_with_source(&[], Some(&"ab".repeat(20)))?;
        let exported_again = ExportSummary::new(&Effects::default(), &imported);
        assert!(exported_again.validate_witness_sources(|image| image == SourceImage([0xcd;20])).is_err());
        exported_again.validate_witness_sources(|image| image == SourceImage([0xab;20]))?;
        let (_, linked) = exported_again.import_with_source(&[], Some(&"cd".repeat(20)))?;
        let mut region = Graph::default();
        let mut loads = Vec::new();
        let field = Field { access: AccessKind::Load, offset: 4, width: Width::B32, big_endian: false };
        for insert_store in [true, false] {
            let offset = linked.constraints.graph.append_to(&mut region, 100).map_err(|error| error.to_string())?;
            let a = Node(a.0 + offset);
            let b = Node(b.0 + offset);
            let load = region.fresh();
            region.field(b,field,load);
            if insert_store {
                region.observe(a, claim, &witnesses);
                let stored = region.fresh();
                region.field(a, Field { access: AccessKind::Store, ..field }, stored);
                region.produce(stored, Tag::Signed);
                let sites = &region.tag_origins[&(a,claim)];
                assert!(sites.iter().any(|o| o == &site));
                assert!(sites.iter().any(|o| o.image == Some(SourceImage([0xab;20])) && o.function == site.function));
            }
            loads.push(load);
        }
        let types = solve::solve(&region)?;
        assert!(types[loads[0].0].tags.contains(&Tag::Signed));
        assert!(!types[loads[1].0].tags.contains(&Tag::Signed));
        let Structure::V1(mut raw) = Structure::export(&local) else { panic!("missing structure"); };
        raw.copies.push((a,Node(raw.count)));
        let mut dest = Scheme::linked(interface, Default::default());
        assert!(Structure::V1(raw.clone()).install(&mut dest, &"ef".repeat(20)).is_err());
        raw.copies.pop();
        raw.outputs.push((RegId(3), b));
        assert!(Structure::V1(raw).install(&mut dest, &"ef".repeat(20)).is_err());
        assert!(dest.withheld());
        Ok(())
    }
}
