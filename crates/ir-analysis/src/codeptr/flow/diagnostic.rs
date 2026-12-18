//! Typed diagnostics shared by local slices and the whole-image join.

// Derived unit-enum deserialization also accepts {"tag":null}. Persisted diagnostics
// are strings only; use the same exhaustive spelling table in both directions.
#[doc(hidden)]
#[macro_export]
macro_rules! diagnostic_strings {
    ($ty:ident { $($variant:ident => $wire:literal,)+ }) => {
        impl $ty {
            pub const fn as_str(&self) -> &'static str {
                match self { $(Self::$variant => $wire,)+ }
            }
        }

        impl std::fmt::Display for $ty {
            fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { out.write_str(self.as_str()) }
        }

        impl<'de> serde::Deserialize<'de> for $ty {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct Tag;
                impl serde::de::Visitor<'_> for Tag {
                    type Value = $ty;

                    fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        out.write_str(concat!(stringify!($ty), " string"))
                    }

                    fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<$ty, E> {
                        match value {
                            $($wire => Ok($ty::$variant),)+
                            _ => Err(E::unknown_variant(value, &[$($wire,)+])),
                        }
                    }
                }
                deserializer.deserialize_str(Tag)
            }
        }
    };
}

/// The exact exhausted flow budget. Declaration order preserves lexical query ordering.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BudgetKind {
    BlocksLimit, CallDepth, EdgeCap, FieldDepth, ForwardingDepth, ImageWork, IndexedStores, JoinWork, LeafCap,
    MemberTables, OperandDepth, ParameterQueue, Providers, RegisterQueue, SiteWritersCap, SliceFuel,
    StackSearch, TargetEdgeCap, Work, WriterCap,
}

diagnostic_strings! { BudgetKind {
    BlocksLimit => "blocks_limit",
    CallDepth => "call_depth",
    EdgeCap => "edge_cap",
    FieldDepth => "field_depth",
    ForwardingDepth => "forwarding_depth",
    ImageWork => "image_work",
    IndexedStores => "indexed_stores",
    JoinWork => "join_work",
    LeafCap => "leaf_cap",
    MemberTables => "member_tables",
    OperandDepth => "operand_depth",
    ParameterQueue => "parameter_queue",
    Providers => "providers",
    RegisterQueue => "register_queue",
    SiteWritersCap => "site_writers_cap",
    SliceFuel => "slice_fuel",
    StackSearch => "stack_search",
    TargetEdgeCap => "target_edge_cap",
    Work => "work",
    WriterCap => "writer_cap",
} }

#[test]
fn budget_kind_wire_names() {
    use BudgetKind::*;
    for tag in [
        BlocksLimit, CallDepth, EdgeCap, FieldDepth, ForwardingDepth, ImageWork, IndexedStores, JoinWork,
        LeafCap, MemberTables, OperandDepth, ParameterQueue, Providers, RegisterQueue, SiteWritersCap,
        SliceFuel, StackSearch, TargetEdgeCap, Work, WriterCap,
    ] {
        let wire = format!("\"{}\"", tag.as_str());
        assert_eq!(serde_json::to_string(&tag).expect("serialize tag"), wire);
        assert_eq!(serde_json::from_str::<BudgetKind>(&wire).expect("deserialize tag"), tag);
        assert!(serde_json::from_str::<BudgetKind>(&format!("{{{wire}:null}}")).is_err());
    }
    assert!(serde_json::from_str::<BudgetKind>(r#""unknown_tag""#).is_err());
}

/// Why an entry has no local pointer-flow body.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FlowRejection {
    BlocksLimit, NoBody, Reentered, UnsupportedWidth,
}

diagnostic_strings! { FlowRejection {
    BlocksLimit => "blocks_limit",
    NoBody => "no_body",
    Reentered => "reentered",
    UnsupportedWidth => "unsupported_width",
} }

#[test]
fn flow_rejection_wire_names() {
    use FlowRejection::*;
    for tag in [
        BlocksLimit, NoBody, Reentered, UnsupportedWidth,
    ] {
        let wire = format!("\"{}\"", tag.as_str());
        assert_eq!(serde_json::to_string(&tag).expect("serialize tag"), wire);
        assert_eq!(serde_json::from_str::<FlowRejection>(&wire).expect("deserialize tag"), tag);
        assert!(serde_json::from_str::<FlowRejection>(&format!("{{{wire}:null}}")).is_err());
    }
    assert!(serde_json::from_str::<FlowRejection>(r#""unknown_tag""#).is_err());
}

/// Why a stack, fresh-object or linked-factory proof stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FactoryRejection {
    Body(FlowRejection),
    Budget(BudgetKind),
    AnalysisFailed, CallUnverified, ConditionalFrame, ConstructorHostObserver, DeclaredBody, Escape, Exposed,
    FieldCap, ForwardFailed, FpUntracked, HelperLoadWork, HiddenHome, ImportedBinding, InputsIncomplete,
    JoinFailed, LoadFailed, LoadFailure, LoadHostObserver, LoadUnmodeled, LoopCarried, ModeDependent,
    MultipleSpills, NoDeclaredContract, NoExit, NoExportSummary, NoSeed, NoSpBase, NoStamp, NoStore,
    OutsideFrame, PositiveHomeSpill, PrefixUnvalidated, ProvedReceipt, Recursive, RepeatedBirth, ReturnAlias,
    SpillLiveAtExit, SpillOverlap, StackEscapeFuel, StackHomeFuel, StackRegisterFuel, StampCap, StaticOnlyReads,
    Unmodeled, UnsupportedUse, UntrackedContinuation, VisitLimit, WalkWork,
}

impl FactoryRejection {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Body(cause) => cause.as_str(),
            Self::Budget(limit) => limit.as_str(),
            Self::AnalysisFailed => "analysis_failed",
            Self::CallUnverified => "call_unverified",
            Self::ConditionalFrame => "conditional_frame",
            Self::ConstructorHostObserver => "constructor_host_observer",
            Self::DeclaredBody => "declared_body",
            Self::Escape => "escape",
            Self::Exposed => "exposed",
            Self::FieldCap => "field_cap",
            Self::ForwardFailed => "forward_failed",
            Self::FpUntracked => "fp_untracked",
            Self::HelperLoadWork => "helper_load_work",
            Self::HiddenHome => "hidden_home",
            Self::ImportedBinding => "imported_binding",
            Self::InputsIncomplete => "inputs_incomplete",
            Self::JoinFailed => "join_failed",
            Self::LoadFailed => "load_failed",
            Self::LoadFailure => "load_failure",
            Self::LoadHostObserver => "load_host_observer",
            Self::LoadUnmodeled => "load_unmodeled",
            Self::LoopCarried => "loop_carried",
            Self::ModeDependent => "mode_dependent",
            Self::MultipleSpills => "multiple_spills",
            Self::NoDeclaredContract => "no_declared_contract",
            Self::NoExit => "no_exit",
            Self::NoExportSummary => "no_export_summary",
            Self::NoSeed => "no_seed",
            Self::NoSpBase => "no_sp_base",
            Self::NoStamp => "no_stamp",
            Self::NoStore => "no_store",
            Self::OutsideFrame => "outside_frame",
            Self::PositiveHomeSpill => "positive_home_spill",
            Self::PrefixUnvalidated => "prefix_unvalidated",
            Self::ProvedReceipt => "proved_receipt",
            Self::Recursive => "recursive",
            Self::RepeatedBirth => "repeated_birth",
            Self::ReturnAlias => "return_alias",
            Self::SpillLiveAtExit => "spill_live_at_exit",
            Self::SpillOverlap => "spill_overlap",
            Self::StackEscapeFuel => "stack_escape_fuel",
            Self::StackHomeFuel => "stack_home_fuel",
            Self::StackRegisterFuel => "stack_register_fuel",
            Self::StampCap => "stamp_cap",
            Self::StaticOnlyReads => "static_only_reads",
            Self::Unmodeled => "unmodeled",
            Self::UnsupportedUse => "unsupported_use",
            Self::UntrackedContinuation => "untracked_continuation",
            Self::VisitLimit => "visit_limit",
            Self::WalkWork => "walk_work",
        }
    }
}

impl std::fmt::Display for FactoryRejection {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { out.write_str(self.as_str()) }
}
