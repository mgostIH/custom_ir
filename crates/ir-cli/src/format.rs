//! Output formats shared by the GBA and N64 inspectors.

/// Human text, L1 brief, pseudo-code or deterministic NDJSON dossier.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    #[default]
    Text,
    Brief,
    Pseudo,
    Dossier,
}

impl Format {
    /// The `--format` value, or `None` for an unknown name.
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "text" => Some(Self::Text),
            "brief" => Some(Self::Brief),
            "pseudo" => Some(Self::Pseudo),
            "dossier" => Some(Self::Dossier),
            _ => None,
        }
    }
}
