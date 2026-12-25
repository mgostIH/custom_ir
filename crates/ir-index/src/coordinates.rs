//! Analyst-supplied guest coordinates, never architectural values or recorded state.
use arch_common::{Abi, CodeSelectorError, CoordError, DataAddressRule, DataSpanError, MachineTarget, TargetProfile};
use ir_core::{ast::ContextId, provenance::Address};
use crate::{Header, overlay::PcSelector};

fn profile_for_abi(abi: &Abi<'_>) -> Result<TargetProfile, String> {
    MachineTarget::coordinate_profile_for_abi(abi)
        .ok_or_else(|| format!("unsupported guest target ABI {:?}", abi.name))
}

fn format_data_error(profile: TargetProfile, raw: u64) -> String {
    match profile.pointer_layout().data_address_rule {
        DataAddressRule::SignExtended32In64 => format!("non-canonical sign-extended guest address {raw:#x}"),
        DataAddressRule::Flat32 | DataAddressRule::Canonical48 => {
            format!("address {raw:#x} outside the guest pointer domain")
        }
    }
}

fn format_code_error(abi_name: &str, selector: PcSelector, err: CodeSelectorError) -> String {
    match err {
        CodeSelectorError::ConflictingContext => format!("conflicting instruction context at {selector}"),
        CodeSelectorError::Coord(CoordError::InvalidContext { .. }) => {
            format!("invalid instruction context at {selector} for {abi_name}")
        }
        CodeSelectorError::Coord(_) => format!("invalid or misaligned guest code pointer {selector}"),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestDataAddr(u64);

impl GuestDataAddr {
    pub fn resolve(abi: &Abi<'_>, raw: u64) -> Result<Self, String> {
        Self::resolve_profile(profile_for_abi(abi)?, raw)
    }

    pub(crate) fn resolve_target(target: MachineTarget, raw: u64) -> Result<Self, String> {
        Self::resolve_profile(target.profile(), raw)
    }

    fn resolve_profile(profile: TargetProfile, raw: u64) -> Result<Self, String> {
        profile
            .canonicalize_data(raw)
            .map(Self)
            .map_err(|_| format_data_error(profile, raw))
    }

    pub fn get(self) -> u64 { self.0 }

    /// Check the *canonical* span; a short literal for the last byte must not
    /// turn a range crossing the sign-extension gap into two disjoint spans.
    pub fn span(abi: &Abi<'_>, raw: u64, bytes: u64) -> Result<Self, String> {
        let profile = profile_for_abi(abi)?;
        profile.canonicalize_data_span(raw, bytes).map(Self).map_err(|err| match err {
            DataSpanError::NonCanonical(CoordError::NonCanonicalAddress { pc, .. }) => format_data_error(profile, pc),
            DataSpanError::NonCanonical(_) => format_data_error(profile, raw),
            DataSpanError::Overflow => "guest address range overflows".into(),
            DataSpanError::CrossesGap => "guest address range crosses the sign-extension gap".into(),
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestCodePc(Address);

impl GuestCodePc {
    pub fn resolve(abi: &Abi<'_>, selector: PcSelector) -> Result<Self, String> {
        let profile = profile_for_abi(abi)?;
        let (context, pc) = profile
            .resolve_code_pointer(selector.pc, selector.context.map(ContextId))
            .map_err(|err| format_code_error(abi.name, selector, err))?;
        Ok(Self(Address { context, pc }))
    }

    pub fn address(self) -> Address { self.0 }
}

/// A provenance or symbol selector need not specify an ARM/Thumb mode.
/// Do not silently force ARM on an untagged address: the mapping or the
/// retained instruction can supply the mode (and can still be ambiguous).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestSite {
    code: GuestCodePc,
    qualified: bool,
}

impl GuestSite {
    pub fn resolve(abi: &Abi<'_>, selector: PcSelector) -> Result<Self, String> {
        Self::resolve_profile(profile_for_abi(abi)?, abi.name, selector)
    }

    pub(crate) fn resolve_target(target: MachineTarget, selector: PcSelector) -> Result<Self, String> {
        Self::resolve_profile(target.profile(), target.abi().name, selector)
    }

    fn resolve_profile(profile: TargetProfile, abi_name: &str, selector: PcSelector) -> Result<Self, String> {
        let (context, pc, qualified) = profile
            .resolve_site(selector.pc, selector.context.map(ContextId))
            .map_err(|err| format_code_error(abi_name, selector, err))?;
        Ok(Self { code: GuestCodePc(Address { context, pc }), qualified })
    }

    pub fn code(self) -> GuestCodePc { self.code }

    pub fn selector(self) -> PcSelector {
        let at = self.code.address();
        PcSelector { pc: at.pc, context: self.qualified.then_some(at.context.0) }
    }

    pub fn matches(self, at: Address) -> bool {
        let s = self.selector();
        s.pc == at.pc && s.context.is_none_or(|ctx| ctx == at.context.0)
    }
}

impl Header {
    pub fn target(&self) -> Option<MachineTarget> {
        let contract = &self.semantic_contract;
        MachineTarget::from_identity(&contract.isa, &contract.abi)
    }

    pub fn guest_abi(&self) -> Option<&'static Abi<'static>> {
        self.target().map(MachineTarget::abi)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Index, Pc, PublishedSummary, SemanticContract};

    #[test]
    fn a_span_cannot_jump_over_the_noncanonical_interval() {
        for (abi, high) in [(&arch_common::abi::O32, 0xffff_ffff_8000_0000), (&arch_common::abi::SYSV, 0xffff_8000_0000_0000)] {
            assert_eq!(GuestDataAddr::span(abi, high, 1).expect("first high byte").get(), high);
            assert!(GuestDataAddr::span(abi, 0, high + 1).is_err());
        }
    }

    #[test]
    fn unsupported_or_spoofed_targets_never_invent_authority() {
        let spoofed_gba = arch_common::Abi { code_pointer: arch_common::CodePointerKind::None, ..arch_common::abi::AAPCS };
        assert!(GuestCodePc::resolve(&spoofed_gba, PcSelector { pc: 0x0800_0003, context: None }).is_err());
        assert!(GuestSite::resolve(&spoofed_gba, PcSelector { pc: 0x0800_0002, context: None }).is_err());
        assert!(GuestDataAddr::resolve(&spoofed_gba, 0x0800_0000).is_err());

        let unknown_64 = arch_common::Abi { name: "custom", code_pointer: arch_common::CodePointerKind::None, ..arch_common::abi::SYSV };
        assert!(GuestDataAddr::resolve(&unknown_64, 0x1000).is_err());
        assert!(GuestDataAddr::resolve(&unknown_64, 0x0000_8000_0000_0000).is_err());

        for (isa, abi) in [("x86", ""), ("x86", "unknown"), ("arm", "aapcs"), ("mips", "sysv"), ("unknown", "sysv")] {
            let header = Header { semantic_contract: SemanticContract::new(&"a".repeat(40), isa, abi, Default::default()), ..Default::default() };
            assert_eq!(header.target(), None, "{isa}/{abi}");
            assert_eq!(header.guest_abi(), None, "{isa}/{abi}");
        }
    }

    #[test]
    fn word_format_and_selector_edges_follow_target_authority() {
        assert_eq!(crate::dispatch::word_format(&arch_common::abi::O32), (32, true));
        assert_eq!(crate::dispatch::word_format(&arch_common::abi::AAPCS), (32, false));
        assert_eq!(crate::dispatch::word_format(&arch_common::abi::SYSV), (64, false));
        assert_eq!(crate::dispatch::word_format(&arch_common::abi::WIN64), (64, false));
        let custom = arch_common::Abi { name: "custom", code_pointer: arch_common::CodePointerKind::None, ..arch_common::abi::O32 };
        assert_eq!(crate::dispatch::word_format(&custom), (32, false));

        assert_eq!(PcSelector { pc: 0x1_0000_0001, context: None }.arm(), PcSelector { pc: 0x1_0000_0000, context: Some(1) });
        assert!(PcSelector { pc: 0x1_0000_0001, context: None }.normalize("gba").is_err());
        // Unmapped abstract GBA snapshots preserve exact entry IDs; invalid contexts and odd tags fail.
        assert_eq!(
            PcSelector { pc: 0x0800_0002, context: Some(0) }.instruction("gba").expect("abstract GBA entry"),
            PcSelector { pc: 0x0800_0002, context: Some(0) },
        );
        assert!(PcSelector { pc: 0x0800_0003, context: Some(0) }.instruction("gba").is_err());
        assert!(PcSelector { pc: 0x0800_0000, context: Some(2) }.instruction("gba").is_err());
        assert!(GuestCodePc::resolve(&arch_common::abi::AAPCS, PcSelector { pc: 0x0800_0002, context: Some(0) }).is_err());
        assert_eq!(
            PcSelector { pc: 0x8000_4200, context: Some(99) }.instruction("mips").expect("abstract context"),
            PcSelector { pc: 0xffff_ffff_8000_4200, context: Some(99) },
        );
        assert_eq!(
            PcSelector { pc: 0x0000_8000_0000_0000, context: Some(7) }.instruction("unknown").expect("unsupported untouched"),
            PcSelector { pc: 0x0000_8000_0000_0000, context: Some(7) },
        );

        let mut gba_unmapped = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"a".repeat(40), "gba", arch_common::abi::AAPCS.name, crate::ImagePlacement::Unmapped),
                ..Default::default()
            },
            ..Default::default()
        };
        let mut row = PublishedSummary::fixture();
        row.edit_identity().entry = Pc(0, 0x0800_0002);
        row.edit_identity().name = "abstract_gba".into();
        gba_unmapped.functions.push(row);
        let mut out = Vec::new();
        gba_unmapped.query("--function", Some("0x8000002/ctx0"), &mut out).expect("unmapped round trip");
        assert!(String::from_utf8(out).expect("utf8").contains("abstract_gba"));

        let spoofed_o32 = arch_common::Abi {
            literal_pool_address: Some(arch_common::LiteralPoolKind::GbaPcRelativeWord),
            ..arch_common::abi::O32
        };
        let mut summary_json = serde_json::to_value(ir_analysis::effects::ExportSummary::dispatch_only(&arch_common::abi::AAPCS)).expect("summary json");
        summary_json["effects"]["flags"] = serde_json::json!([]);
        summary_json["effects"]["returning_writes"] = serde_json::json!([]);
        summary_json["effects"]["memory_writes"] = serde_json::json!([{
            "base": {"register": 0}, "offset": 0, "arithmetic": "native",
            "address_bits": 32, "bits": 32, "stride": null,
        }]);
        summary_json["effects"]["out_writes"] = serde_json::json!([{
            "register": 0, "offset": 0, "bits": 32, "big_endian": false, "align": 4,
            "value": null, "origins": [], "dispatch_table": 0x4000u64,
        }]);
        let summary: ir_analysis::effects::ExportSummary = serde_json::from_value(summary_json).expect("summary with candidate");
        assert_eq!(summary.dispatch_candidates().count(), 1);
        let mut summaries = std::collections::BTreeMap::from([(ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x1000 }, summary.clone())]);
        let mut linked = std::collections::BTreeMap::new();
        linked.insert(0x4000, crate::dispatch::DispatchTable { base: 0x4000, bits: 32, big_endian: false, targets: vec![Pc(0, 0x1000)] });
        assert!(crate::dispatch::export(&mut summaries, None, &[], &spoofed_o32, &|_| true, &linked, std::iter::empty()).is_empty());
        assert_eq!(summaries.values().next().expect("summary").dispatch_candidates().count(), 0);
        let spoofed_aapcs = arch_common::Abi { stack_alignment: 16, ..arch_common::abi::AAPCS };
        let mut bad_aapcs_summaries = std::collections::BTreeMap::from([(ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x1000 }, summary.clone())]);
        assert!(crate::dispatch::export(&mut bad_aapcs_summaries, None, &[], &spoofed_aapcs, &|_| true, &linked, std::iter::empty()).is_empty());
        assert_eq!(bad_aapcs_summaries.values().next().expect("summary").dispatch_candidates().count(), 0);
        let mut real_summaries = std::collections::BTreeMap::from([(ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x1000 }, summary)]);
        assert_eq!(crate::dispatch::export(&mut real_summaries, None, &[], &arch_common::abi::AAPCS, &|_| true, &linked, std::iter::empty()).len(), 1);
        let elf_entry_sysv = arch_common::Abi { entry_stack: None, ..arch_common::abi::SYSV };
        assert_eq!(
            GuestSite::resolve(&elf_entry_sysv, PcSelector { pc: 0x401000, context: None }).expect("ELF entry").code().address(),
            ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x401000 },
        );

        let owner = ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x1000 };
        let other = ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x2000 };
        let mut table_bytes = Vec::new();
        table_bytes.extend_from_slice(&owner.pc.to_le_bytes());
        table_bytes.extend_from_slice(&other.pc.to_le_bytes());
        let entries = std::collections::BTreeMap::from([(owner, "ctor".into()), (other, "m2".into())]);
        let exports = std::collections::BTreeSet::from([owner]);
        let run_build = |abi: &arch_common::Abi<'_>| {
            let options = crate::whole::BuildOptions {
                exports: Some(&exports),
                data_ranges: &[(0x4000, 0x4010)],
                ..Default::default()
            };
            crate::whole::build_exporting(&entries, abi, &[(0x4000, &table_bytes)], ir_analysis::discover::Limits::default(), options, |entry| {
                let mut found = ir_analysis::discover::Discovery::default();
                let ir = if entry == owner {
                    "fn @ctor() -> () { entry:\n %p: bv64 = read_reg[1, bv64]\n write_mem[bv64, le, align=8] %p, 0x4000:bv64\n write_reg[0, bv64] %p\n ret }"
                } else {
                    "fn @m2() -> () { entry: ret }"
                };
                let mut prov = ir_core::provenance::Provenance::new();
                if entry == owner {
                    prov.insert(ir_core::provenance::Site::Inst(ir_core::ast::BlockId(0), 1), vec![ir_core::provenance::SourceInst {
                        address: entry,
                        bytes: Box::new([0x90]),
                    }].into());
                }
                found.insert_standalone(entry, ir_core::text::parse(ir)?, prov)?;
                Ok(found)
            })
        };
        let (_, _, ok_products) = run_build(&arch_common::abi::WIN64).expect("real win64 build");
        assert_eq!(ok_products.dispatch_tables.len(), 1);
        let spoofed_win64_o32 = arch_common::Abi { name: "o32", ..arch_common::abi::WIN64 };
        let (_, _, bad_products) = run_build(&spoofed_win64_o32).expect("spoofed build");
        assert!(bad_products.dispatch_tables.is_empty());
        assert!(bad_products.exports.values().all(|s| s.dispatch_candidates().all(|(_, _, _, relocated)| !relocated)));
    }

    #[test]
    fn incomplete_mips_header_selects_raw_entry_without_invented_extension() -> Result<(), String> {
        let mut index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"a".repeat(40), "mips", "", Default::default()),
                ..Default::default()
            },
            ..Default::default()
        };
        let mut row = PublishedSummary::fixture();
        row.edit_identity().entry = Pc(0, 0x8000_4200);
        row.edit_identity().name = "raw_entry".into();
        index.functions.push(row);
        let mut out = Vec::new();
        index.query("--function", Some("0x80004200"), &mut out)?;
        assert!(String::from_utf8(out).map_err(|e| e.to_string())?.contains("raw_entry"));

        let mut canonical_only = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"a".repeat(40), "mips", "", Default::default()),
                ..Default::default()
            },
            ..Default::default()
        };
        let mut canon_row = PublishedSummary::fixture();
        canon_row.edit_identity().entry = Pc(0, 0xffff_ffff_8000_4200);
        canon_row.edit_identity().name = "canon_entry".into();
        canonical_only.functions.push(canon_row);
        assert!(canonical_only.query("--function", Some("0x80004200"), &mut Vec::new()).is_err());
        canonical_only.header.semantic_contract.abi = arch_common::abi::O32.name.into();
        let mut out = Vec::new();
        canonical_only.query("--function", Some("0x80004200"), &mut out)?;
        assert!(String::from_utf8(out).map_err(|e| e.to_string())?.contains("canon_entry"));
        Ok(())
    }

    #[test]
    fn validate_aliases_and_load_witness_enforce_target_authority() {
        let windows = crate::LinkedWindows(Default::default());
        for (isa, abi, entry, ranges) in [
            ("x86", "sysv", Pc(0, 0x0000_8000_0000_0000), vec![(0x0000_8000_0000_0000, 0x0000_8000_0000_1000)]),
            ("mips", "o32", Pc(0, 0x8000_4200), vec![(0x8000_4200, 0x8000_4300)]),
            ("mips", "o32", Pc(1, 0x1_8000_4200), vec![(0x1_8000_4200, 0x1_8000_4300)]),
            ("gba", "aapcs", Pc(0, 0x0800_0002), vec![(0x0800_0000, 0x0800_0100)]),
            ("arm", "aapcs", Pc(0, 0x0800_0000), vec![(0x0800_0000, 0x0800_0100)]),
        ] {
            let mut contract = SemanticContract::new(&"a".repeat(40), isa, abi, Default::default());
            contract.code_ranges = ranges;
            let index = Index {
                header: Header { semantic_contract: contract, ..Default::default() },
                function_aliases: vec![("bad".into(), entry)],
                ..Default::default()
            };
            assert!(index.validate_aliases(&windows, |_| false).is_err(), "{isa}/{abi} {entry}");
        }

        let mut row = PublishedSummary::fixture();
        row.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
        row.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
        row.edit_joined().indirect_sites = Some(vec![crate::IndirectRecord {
            source: Some(Pc(0, 0x1004)),
            block: Some(0),
            kind: crate::SiteKind::IndirectJump,
            origin: crate::SiteOrigin::Table,
            completeness: crate::Completeness::Open,
            location: Some(0x2000),
            reason: None,
            targets: vec![],
            evidence: crate::IndirectEvidence { load_source: Some(Pc(0, 0x1000)), ..Default::default() },
        }]);
        let unsupported = Header { semantic_contract: SemanticContract::new(&"a".repeat(40), "unknown", "", Default::default()), ..Default::default() };
        assert!(row.validate_row(&unsupported).is_err_and(|e| e.contains("supported target identity")));
    }
}
