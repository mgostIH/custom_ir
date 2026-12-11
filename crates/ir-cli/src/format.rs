//! Output formats shared by the GBA and N64 inspectors.

/// Human text, L1 brief, pseudo-code, deterministic NDJSON dossier or L1 JSON.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    #[default]
    Text,
    Brief,
    Pseudo,
    Dossier,
    IrJson,
    Json,
    Ir,
}

impl Format {
    /// The `--format` value, or `None` for an unknown name.
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "text" => Some(Self::Text),
            "brief" => Some(Self::Brief),
            "pseudo" => Some(Self::Pseudo),
            "dossier" => Some(Self::Dossier),
            "ir-json" => Some(Self::IrJson),
            "json" => Some(Self::Json),
            "ir" => Some(Self::Ir),
            _ => None,
        }
    }
}
