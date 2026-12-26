//! Typed persistent presentation anchors for Overlay v2.
//! Never persist `%N`, `bbN`, or relative `local_N` indices.
//! Presentation remapping is display-only and must never attach proofs.
use serde::{Deserialize, Serialize};

use super::{OverlayProvenance, Stamped};

/// Typed function anchor combining address and execution context.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionAnchor {
    pub addr: u64,
    pub context: u32,
}

/// Frame-slot anchor anchored to `entry_sp`. Respects that `SlotLifetime` is
/// escape classification, not a unique variable live interval: overlapping
/// extents orphan rather than guessing which temporary owns a label.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FrameSlotAnchor {
    pub entry_sp_offset: i64,
    pub width_bits: u16,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_end_offset: Option<i64>,
}

/// Machine-origin anchor mirroring `ir_core::provenance` coordinates without
/// depending on transient L1 SSA IDs or table ordinals.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MachineOriginAnchor {
    pub window_pc: u64,
    pub window_ctx: u32,
    pub local_site: u32,
    pub phase: u32,
    pub op_ordinal: u32,
    pub width_bits: u16,
}

/// ABI parameter anchor keyed by canonical architectural register name.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AbiParamAnchor {
    pub reg: String,
}

/// Persistent anchor kind for local/stack/SSA/ABI display names.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum LocalAnchor {
    Frame(FrameSlotAnchor),
    MachineOrigin(MachineOriginAnchor),
    AbiParam(AbiParamAnchor),
}

/// A named local/stack/SSA/ABI presentation annotation with optional BodyId binding.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnchoredLocal {
    /// Optional exact `BodyId` hex digest. Exact match is tried first before
    /// any unique display-only machine-origin remapping.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub body_id: Option<String>,
    pub anchor: LocalAnchor,
    pub name: Stamped<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_hint: Option<Stamped<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub enum_ref: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<Stamped<String>>,
}

impl AnchoredLocal {
    pub fn validate(&self, named: impl Fn(&str) -> bool) -> Result<(), String> {
        if !named(&self.name.value) {
            return Err("invalid anchored local name".into());
        }
        if let Some(hint) = &self.type_hint
            && !named(&hint.value)
        {
            return Err("invalid anchored local type_hint".into());
        }
        if let Some(enum_ref) = &self.enum_ref
            && !named(enum_ref)
        {
            return Err("invalid anchored local enum_ref".into());
        }
        if let Some(body) = &self.body_id
            && (body.is_empty() || !body.bytes().all(|b| b.is_ascii_hexdigit()))
        {
            return Err("invalid anchored local body_id (expected hex digest)".into());
        }
        match &self.anchor {
            LocalAnchor::Frame(frame) => {
                if frame.width_bits == 0 || !frame.width_bits.is_multiple_of(8) {
                    return Err("frame anchor width_bits must be a positive multiple of 8".into());
                }
                let byte_width = i64::from(frame.width_bits / 8);
                let min_end = frame.entry_sp_offset.checked_add(byte_width)
                    .ok_or("frame anchor extent overflow")?;
                if let Some(end) = frame.scope_end_offset
                    && end < min_end
                {
                    return Err("frame anchor scope_end_offset is smaller than slot extent".into());
                }
            }
            LocalAnchor::MachineOrigin(origin) => {
                if origin.width_bits == 0 {
                    return Err("machine-origin anchor width_bits must be nonzero".into());
                }
            }
            LocalAnchor::AbiParam(param) => {
                if !named(&param.reg) {
                    return Err("invalid ABI parameter anchor register".into());
                }
            }
        }
        Ok(())
    }
}

/// Reason an anchor could not be uniquely resolved for display.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum OrphanReason {
    SyntheticOrigin,
    OverlappingLifetime,
    AmbiguousDerived,
    UnsupportedRealignment,
    MissingBody,
    NotFound,
    InvalidIdentifier,
    ReservedName,
    NameCollision,
}

/// Display-only outcome of resolving a persistent anchor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AnchorResolution {
    /// Resolved against the exact matching `BodyId`.
    ExactBody,
    /// Uniquely remapped via machine-origin coordinates for display only.
    UniqueDisplayRemap,
    /// Refused to guess; anchor stays visibly orphaned.
    Orphaned(OrphanReason),
}

/// Facts available for a single candidate site when resolving an anchor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SiteCandidate<'a> {
    pub body_id: &'a str,
    pub origin: Option<MachineOriginAnchor>,
    pub frame: Option<FrameSlotAnchor>,
    pub abi_reg: Option<&'a str>,
    pub synthetic: bool,
    pub overlapping_lifetime: bool,
    pub ambiguous_derived: bool,
    pub unsupported_realignment: bool,
}

/// Resolve a persistent [`AnchoredLocal`] deterministically for display only.
/// A bound anchor requires an identified active body, even for remapping.
/// Both outcomes require a unique non-synthetic, non-overlapping,
/// non-ambiguous, non-realigned match.
pub fn resolve_local_anchor<'a>(
    local: &AnchoredLocal,
    active_body_id: Option<&str>,
    candidates: &'a [SiteCandidate<'a>],
) -> (AnchorResolution, Option<usize>) {
    if local.body_id.is_some() && active_body_id.is_none() {
        return (AnchorResolution::Orphaned(OrphanReason::MissingBody), None);
    }
    let matches_geom = |c: &SiteCandidate<'_>| match &local.anchor {
        LocalAnchor::Frame(want) => c.frame == Some(*want),
        LocalAnchor::MachineOrigin(want) => c.origin == Some(*want),
        LocalAnchor::AbiParam(want) => c.abi_reg == Some(want.reg.as_str()),
    };

    let classify_single = |c: &SiteCandidate<'_>| -> Option<OrphanReason> {
        if c.synthetic {
            Some(OrphanReason::SyntheticOrigin)
        } else if c.unsupported_realignment {
            Some(OrphanReason::UnsupportedRealignment)
        } else if c.overlapping_lifetime {
            Some(OrphanReason::OverlappingLifetime)
        } else if c.ambiguous_derived {
            Some(OrphanReason::AmbiguousDerived)
        } else {
            None
        }
    };

    // Exact and remapped labels have the same candidate set: geometry
    // in the active body. A matching digest never breaks a geometric tie.
    let mut matches = candidates.iter().enumerate().filter(|(_, c)| {
        matches_geom(c) && active_body_id.is_none_or(|active| c.body_id.eq_ignore_ascii_case(active))
    });
    let Some((idx, candidate)) = matches.next() else {
        return (AnchorResolution::Orphaned(OrphanReason::NotFound), None);
    };
    if matches.next().is_some() {
        return (AnchorResolution::Orphaned(OrphanReason::AmbiguousDerived), None);
    }
    if let Some(reason) = classify_single(candidate) {
        return (AnchorResolution::Orphaned(reason), None);
    }
    let exact = local.body_id.as_deref().zip(active_body_id)
        .is_some_and(|(want, active)| want.eq_ignore_ascii_case(active));
    (if exact { AnchorResolution::ExactBody } else { AnchorResolution::UniqueDisplayRemap }, Some(idx))
}

/// Optional display-only return-lane hint on a function (e.g. type or enum label).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReturnLaneHint {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_hint: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub enum_ref: Option<String>,
}

impl ReturnLaneHint {
    pub fn validate(&self, named: impl Fn(&str) -> bool) -> Result<(), String> {
        if self.name.is_none() && self.type_hint.is_none() && self.enum_ref.is_none() {
            return Err("return_hint must specify name, type_hint, or enum_ref".into());
        }
        if self.name.as_deref().is_some_and(|v| !named(v))
            || self.type_hint.as_deref().is_some_and(|v| !named(v))
            || self.enum_ref.as_deref().is_some_and(|v| !named(v))
        {
            return Err("invalid return_hint value".into());
        }
        Ok(())
    }
}

/// Helper constructor for stamped presentation entries.
pub fn stamp_opt(value: Option<String>, provenance: OverlayProvenance) -> Option<Stamped<String>> {
    value.map(|value| Stamped::new(value, provenance))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matching_geometry_cannot_identify_a_missing_active_body() {
        let mut local = AnchoredLocal {
            body_id: Some("AA01".into()),
            anchor: LocalAnchor::AbiParam(AbiParamAnchor { reg: "rcx".into() }),
            name: Stamped::new("context".into(), OverlayProvenance::Analyst),
            type_hint: None, enum_ref: None, comment: None,
        };
        let candidates = [SiteCandidate {
            body_id: "aa01", origin: None, frame: None, abi_reg: Some("rcx"),
            synthetic: false, overlapping_lifetime: false, ambiguous_derived: false, unsupported_realignment: false,
        }];
        assert_eq!(resolve_local_anchor(&local, None, &candidates),
            (AnchorResolution::Orphaned(OrphanReason::MissingBody), None));
        assert_eq!(resolve_local_anchor(&local, Some("Aa01"), &candidates), (AnchorResolution::ExactBody, Some(0)));
        local.body_id = None;
        assert_eq!(resolve_local_anchor(&local, None, &candidates), (AnchorResolution::UniqueDisplayRemap, Some(0)));
    }
}
