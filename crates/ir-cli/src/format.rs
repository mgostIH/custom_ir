//! Output formats shared by the GBA and N64 inspectors.

/// Human text, L1 brief, pseudo-code, deterministic NDJSON dossier or L1 JSON.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    #[default]
    Text,
    Brief,
    Pseudo,
    PseudoJson,
    Dossier,
    IrJson,
    Json,
    Ir,
}

impl Format {
    /// True for both human-readable pseudo output and structured `pseudo-json`.
    pub const fn is_pseudo_family(self) -> bool {
        matches!(self, Self::Pseudo | Self::PseudoJson)
    }

    /// The `--format` value, or `None` for an unknown name.
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "text" => Some(Self::Text),
            "brief" => Some(Self::Brief),
            "pseudo" => Some(Self::Pseudo),
            "pseudo-json" => Some(Self::PseudoJson),
            "dossier" => Some(Self::Dossier),
            "ir-json" => Some(Self::IrJson),
            "json" => Some(Self::Json),
            "ir" => Some(Self::Ir),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum TextFormat { #[default] Text, Json }

impl TextFormat {
    pub(crate) const fn name(self) -> &'static str {
        match self { Self::Text => "text", Self::Json => "json" }
    }
}

#[derive(Clone, Copy, Default, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(crate) enum IrFormat { #[default] Ir, Pseudo, IrJson }

impl From<IrFormat> for Format {
    fn from(format: IrFormat) -> Self {
        match format { IrFormat::Ir => Self::Ir, IrFormat::Pseudo => Self::Pseudo, IrFormat::IrJson => Self::IrJson }
    }
}
