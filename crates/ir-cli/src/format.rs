//! Output formats shared by the GBA and N64 inspectors.

/// Human text, the compact LLM brief, or the deterministic NDJSON dossier.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    #[default]
    Text,
    Brief,
    Dossier,
}

impl Format {
    /// The `--format` value, or `None` for an unknown name.
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "text" => Some(Self::Text),
            "brief" => Some(Self::Brief),
            "dossier" => Some(Self::Dossier),
            _ => None,
        }
    }
}
