use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Role {
    Direct, CallCandidate, EntryCandidate, Local, IndirectExhaustive, IndirectCorroborated,
}

// One row binds each persisted spelling to its accounting semantics. Keep lexical
// wire order: existing snapshots and query output sort ties by this key.
macro_rules! edges {
    ($($variant:ident => $wire:literal, $role:ident;)+) => {
        #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
        pub enum EdgeKind { $(#[serde(rename = $wire)] $variant,)+ }
        impl EdgeKind {
            pub fn as_str(self) -> &'static str { match self { $(Self::$variant => $wire,)+ } }
            fn role(self) -> Role { match self { $(Self::$variant => Role::$role,)+ } }
        }
    };
}

edges! {
    Direct => "direct", Direct;
    DirectExternal => "direct_external", Direct;
    HumanBranch => "human:branch", Local;
    HumanCall => "human:call", CallCandidate;
    HumanEntry => "human:entry", EntryCandidate;
    IndirectAbi => "indirect:abi_candidate", IndirectCorroborated;
    IndirectConstant => "indirect:constant", IndirectExhaustive;
    IndirectField => "indirect:field", IndirectCorroborated;
    IndirectInitialData => "indirect:initial_data", IndirectCorroborated;
    IndirectLinked => "indirect:linked_library", IndirectCorroborated;
    IndirectParam => "indirect:param", IndirectCorroborated;
    IndirectTable => "indirect:table", IndirectExhaustive;
    IndirectTableRun => "indirect:table_run", IndirectCorroborated;
    ResolverLocal => "resolver_local", Local;
    SatLocal => "sat_local", Local;
    StaticCall => "static_call", CallCandidate;
    StaticLocal => "static_local", Local;
    TraceBranch => "trace:branch", Local;
    TraceCall => "trace:call", CallCandidate;
    TraceEntry => "trace:entry", EntryCandidate;
    TraceProjectBranch => "trace:project_branch", Local;
    TraceProjectCall => "trace:project_call", CallCandidate;
    TraceProjectEntry => "trace:project_entry", EntryCandidate;
    TraceReturn => "trace:return", Local;
}

impl EdgeKind {
    pub(crate) fn is_direct(self) -> bool { self.role() == Role::Direct }
    pub(crate) fn is_call(self) -> bool { matches!(self.role(), Role::Direct | Role::CallCandidate) }
    pub(crate) fn independent_target(self) -> bool { matches!(self.role(), Role::CallCandidate | Role::EntryCandidate) }
    pub fn indirect_confidence(self) -> Option<&'static str> {
        match self.role() {
            Role::IndirectExhaustive => Some("exhaustive"),
            Role::IndirectCorroborated => Some("corroborated"),
            Role::Direct | Role::CallCandidate | Role::EntryCandidate | Role::Local => None,
        }
    }
    pub(crate) fn exhaustive(self) -> bool { self.role() == Role::IndirectExhaustive }
}

impl fmt::Display for EdgeKind {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result { out.write_str(self.as_str()) }
}
