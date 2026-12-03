//! Select rules by producer without installing unrelated ISA matchers in the e-graph.
use std::sync::OnceLock;

macro_rules! pack {
    ($name:literal) => { include_str!(concat!("rules/", $name, ".egg")) };
}
const CORE: &str = pack!("core");
const OPTIONAL: [&str; 4] = [pack!("idioms"), pack!("arch_arm"), pack!("arch_mips"), pack!("arch_x86")];

/// The exact executable registry, in stable pack order, for all three proof exporters.
pub const RULES: &str = concat!(pack!("core"), "\n", pack!("idioms"), "\n", pack!("arch_arm"), "\n", pack!("arch_mips"), "\n", pack!("arch_x86"));

/// Core rules are always present. Selecting an ISA never implies alignment, a calling
/// convention, guest endianness or any other restriction on an expression's inputs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RulePacks(u8);

impl RulePacks {
    pub const CORE: Self = Self(0);
    pub const IDIOMS: Self = Self(1);
    pub const ARCH_ARM: Self = Self(2);
    pub const ARCH_MIPS: Self = Self(4);
    pub const ARCH_X86: Self = Self(8);
    pub const ALL: Self = Self(15);

    pub const fn union(self, other: Self) -> Self { Self(self.0 | other.0) }
    pub const fn for_gba() -> Self { Self::IDIOMS.union(Self::ARCH_ARM) }
    pub const fn for_mips() -> Self { Self::IDIOMS.union(Self::ARCH_MIPS) }
    pub const fn for_x86() -> Self { Self::IDIOMS.union(Self::ARCH_X86) }
    pub(super) const fn includes_idioms(self) -> bool { self.0 & Self::IDIOMS.0 != 0 }
    pub(super) const fn includes_x86(self) -> bool { self.0 & Self::ARCH_X86.0 != 0 }

    pub fn names(self) -> impl Iterator<Item = &'static str> {
        std::iter::once("core").chain(
            ["idioms", "arch_arm", "arch_mips", "arch_x86"].into_iter().enumerate()
                .filter_map(move |(i, name)| (self.0 & (1 << i) != 0).then_some(name))
        )
    }

    /// Registry text for this selection. Cache only the source string; a run's facts,
    /// instantiated terms and matches must never leak to a subsequent run.
    pub fn source(self) -> &'static str {
        static SOURCES: [OnceLock<String>; 16] = [const { OnceLock::new() }; 16];
        match self {
            Self::CORE => CORE,
            Self::ALL => RULES,
            _ => SOURCES[usize::from(self.0)].get_or_init(|| {
                let selected = OPTIONAL.iter().enumerate().filter(|(i, _)| self.0 & (1 << i) != 0);
                let size = CORE.len() + selected.clone().map(|(_, text)| 1 + text.len()).sum::<usize>();
                let mut out = String::with_capacity(size);
                out.push_str(CORE);
                for (_, text) in selected { out.push('\n'); out.push_str(text); }
                out
            }),
        }
    }
}
