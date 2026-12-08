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
    inputs: BTreeMap<RegId, Node>,
    outputs: BTreeMap<RegId, Node>,
    widths: BTreeMap<Node, Width>,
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
    pub(super) fn from_summary(s: &Summary) -> Self {
        let g = &s.graph;
        let rows = g.subtypes.len() + g.fields.len() + g.tag_origins.len() + g.affines.len() + g.extensions.len()
            + s.signature.inputs.len() + s.signature.outputs.len() + s.widths.len()
            + g.transfer_sites.values().map(|set| set.len()).sum::<usize>();
        if g.count > NODES || rows > ROWS { return Self::OverBudget; }
        Self::V1(Box::new(Payload {
            count: g.count, inputs: s.signature.inputs.clone(), outputs: s.signature.outputs.clone(), widths: s.widths.clone(),
            copies: g.subtypes.iter().copied().collect(),
            fields: g.fields.iter().map(|row @ &(a, f, b)| (a, f, b,
                g.field_origins.get(row).into_iter().flat_map(Witnesses::iter).copied().collect())).collect(),
            claims: g.tag_origins.iter().map(|(&(n,c), w)| (n,c,w.iter().copied().collect())).collect(),
            affine: g.affines.iter().copied().collect(), extensions: g.extensions.iter().copied().collect(),
            transfers: g.transfer_sites.iter().flat_map(|(&o, set)| set.iter().map(move |u| (o, u.clone()))).collect(),
            reduced: s.reduced, widened: s.widened,
        }))
    }

    pub(crate) fn export(scheme: &Scheme) -> Self {
        if scheme.withheld { Self::Withheld } else { Self::from_summary(&scheme.constraints) }
    }

    pub(crate) fn install(&self, scheme: &mut Scheme, source: &str) -> Result<(), String> {
        let Self::V1(s) = self else { return Ok(()) };
        if source.len() != 40 || !source.bytes().all(|b| b.is_ascii_hexdigit()) { return Err("invalid structural export image SHA-1".into()); }
        let mut digest = [0; 20];
        for (i, byte) in digest.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&source[i*2..i*2+2],16).expect("two hex digits");
        }
        let image = SourceImage(digest);
        let rows = s.inputs.len() + s.outputs.len() + s.widths.len() + s.copies.len() + s.fields.len() + s.claims.len() + s.affine.len() + s.extensions.len();
        if s.count > NODES || rows + s.transfers.len() > ROWS { return Err("structural export exceeds wire budget".into()); }
        let node = |n: Node| if n.0 < s.count { Ok(()) } else { Err("invalid structural export node") };
        for (&reg,&n) in &s.inputs { node(n)?; if !scheme.interface.inputs.contains(&reg) { return Err("unknown structural input".into()); } }
        for (&reg,&n) in &s.outputs { node(n)?; if !scheme.interface.outputs.contains(&reg) { return Err("unknown structural output".into()); } }
        for &n in s.widths.keys() { node(n)?; }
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
            g.fields.insert(row);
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
        scheme.constraints = Summary {
            graph: g, signature: Signature { inputs: s.inputs.clone(), outputs: s.outputs.clone(), ..Default::default() },
            widths: s.widths.clone(), reduced: s.reduced, widened: s.widened,
        };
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
        local.constraints = Summary { graph: g, signature: Signature { outputs: [(RegId(0),a),(RegId(1),b)].into(), ..Default::default() }, ..Default::default() };
        let export = ExportSummary::new(&Effects::default(), &local);
        let json = serde_json::to_string(&export).map_err(|e| e.to_string())?;
        let received: ExportSummary = serde_json::from_str(&json).map_err(|e| e.to_string())?;
        assert!(received.import(&[])?.1.withheld());
        assert!(received.import_with_source(&[], Some("not a digest")).is_err());
        let (_, imported) = received.import_with_source(&[], Some(&"ab".repeat(20)))?;
        let exported_again = ExportSummary::new(&Effects::default(), &imported);
        let (_, linked) = exported_again.import_with_source(&[], Some(&"cd".repeat(20)))?;
        let mut region = Graph::default();
        let mut loads = Vec::new();
        let field = Field { access: AccessKind::Load, offset: 4, width: Width::B32, big_endian: false };
        for insert_store in [true, false] {
            let offset = super::super::append(&mut region, &linked.constraints.graph, 100)?;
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
        raw.outputs.insert(RegId(3), b);
        assert!(Structure::V1(raw).install(&mut dest, &"ef".repeat(20)).is_err());
        assert!(dest.withheld());
        Ok(())
    }
}
