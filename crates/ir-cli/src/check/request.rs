use std::path::Path;
use ir_sat::path::Limits;
use super::{BoundImage,CheckQuery,CheckKind};
use crate::format::TextFormat;

#[derive(Clone, Copy)]
pub(crate) struct BoundOptions {
    pub limits: Limits,
    pub replay_steps: usize,
    pub inline_depth: usize,
    pub private_stack: bool,
    pub ordinary_ram: bool,
    pub aligned: bool,
    pub mxcsr: bool,
    pub include_exceptions: bool,
    pub require_reachable: bool,
    pub synthesize: bool,
}

pub(crate) const DEFAULT_REPLAY_STEPS: usize = 8192;
pub(crate) const MAX_INLINE_DEPTH: usize = 2;

impl Default for BoundOptions {
    fn default() -> Self {
        Self {
            limits: Limits::default(),
            replay_steps: DEFAULT_REPLAY_STEPS,
            inline_depth: 0,
            private_stack: false,
            ordinary_ram: false,
            aligned: false,
            mxcsr: false,
            include_exceptions: false,
            require_reachable: false,
            synthesize: false,
        }
    }
}

/// Request admission does not require the image to have been loaded.
#[derive(Clone, Copy)]
pub(crate) enum CheckMode {
    Inline,
    Image { modified: bool },
}

#[derive(Clone, Copy)]
pub(super) enum ImageKind {
    Cartridge,
    N64,
    X86,
}

impl ImageKind {
    pub(super) fn validate_contract(self, settings: BoundOptions, modified: bool) -> Result<(), String> {
        if settings.mxcsr && !matches!(self, Self::X86) {
            return Err("assume_default_mxcsr requires an ELF or PE image".into());
        }
        if settings.aligned && !matches!(self, Self::N64) {
            return Err("assume_aligned_loads requires an N64 image".into());
        }
        if settings.inline_depth != 0 && (modified || !matches!(self, Self::Cartridge)) {
            return Err("inlining requires a matched GBA cartridge without a patch, project or summaries; set inline depth to 0 to keep calls".into());
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(crate) struct CheckConfig<'a> {
    pub settings: BoundOptions,
    pub format: TextFormat,
    pub use_caller_ranges: bool,
    pub emit_ir: bool,
    pub seed: Option<&'a Path>,
    pub telemetry: Option<&'a Path>,
}

impl CheckConfig<'_> {
    /// Check the option contract using query kinds, before parsing expressions.
    pub(crate) fn validate(
        self,
        mode: CheckMode,
        mut kinds: impl ExactSizeIterator<Item = CheckKind> + Clone,
    ) -> Result<(), String> {
        use CheckKind::{Assert, Bounds, Reach};

        let image = matches!(mode, CheckMode::Image { .. });
        let count = kinds.len();
        if count == 0 && !self.emit_ir {
            return Err("no query: choose --reach, --bounds, --assert, --depends-on or --sink, or use --emit-ir to inspect the function".into());
        }
        if self.settings.synthesize && kinds.clone().any(|kind| !matches!(kind, Reach | Bounds | Assert)) {
            return Err("synthesis supports only --assert, --bounds and --reach; run --sink and --depends-on separately".into());
        }
        if self.telemetry.is_some() && !self.settings.synthesize {
            return Err("--tactic-telemetry requires --synthesize".into());
        }
        if self.use_caller_ranges && (!image || count == 0 || kinds.clone().any(|kind| !matches!(kind, Reach | Bounds)))
        {
            return Err("caller ranges require image-backed --reach or --bounds".into());
        }
        if self.seed.is_some() {
            if !image || count != 1 || !matches!(kinds.next(), Some(Reach)) {
                return Err("seed export requires exactly one image-backed reachability query".into());
            }
            if matches!(mode, CheckMode::Image { modified: true }) {
                return Err("seed export requires an unmodified image without project or summary overrides".into());
            }
            if self.settings.inline_depth > MAX_INLINE_DEPTH {
                return Err(format!("seed export requires inline_depth at most {MAX_INLINE_DEPTH}"));
            }
        }
        if !image {
            self.validate_inline_contract()?;
        }
        validate_budgets(self.settings)
    }

    fn validate_inline_contract(self) -> Result<(), String> {
        let settings = self.settings;
        if settings.private_stack {
            return Err("private stack requires an image-backed check".into());
        }
        if settings.mxcsr {
            return Err("assume_default_mxcsr requires an ELF or PE image".into());
        }
        if settings.aligned {
            return Err("assume_aligned_loads requires an N64 image".into());
        }
        if settings.inline_depth != 0 {
            return Err("options like --inline-depth require --real, not inline IR".into());
        }
        Ok(())
    }
}

pub(crate) struct CheckRequest<'a> {
    pub queries: &'a [CheckQuery<'a>],
    pub config: CheckConfig<'a>,
}

pub(crate) struct ValidatedInlineCheck<'a>(CheckRequest<'a>);

impl<'a> ValidatedInlineCheck<'a> {
    pub(super) fn into_request(self) -> CheckRequest<'a> {
        self.0
    }
}

pub(crate) struct ValidatedImageCheck<'q, 'b, 'guest, 'elf> {
    image: &'b BoundImage<'guest, 'elf>,
    request: CheckRequest<'q>,
}

impl<'q, 'b, 'guest, 'elf> ValidatedImageCheck<'q, 'b, 'guest, 'elf> {
    pub(super) fn into_parts(self) -> (&'b BoundImage<'guest, 'elf>, CheckRequest<'q>) {
        (self.image, self.request)
    }
}

impl<'a> CheckRequest<'a> {
    pub(crate) fn new(queries: &'a [CheckQuery<'a>], settings: BoundOptions, format: TextFormat) -> Self {
        let config =
            CheckConfig { settings, format, use_caller_ranges: false, emit_ir: false, seed: None, telemetry: None };
        Self { queries, config }
    }

    pub(crate) fn validate_inline(self) -> Result<ValidatedInlineCheck<'a>, String> {
        self.config.validate(CheckMode::Inline, self.queries.iter().map(CheckQuery::kind))?;
        Ok(ValidatedInlineCheck(self))
    }

    pub(crate) fn validate_image<'b, 'guest, 'elf>(
        self,
        image: &'b BoundImage<'guest, 'elf>,
    ) -> Result<ValidatedImageCheck<'a, 'b, 'guest, 'elf>, String> {
        let modified = image.has_overrides();
        self.config.validate(CheckMode::Image { modified }, self.queries.iter().map(CheckQuery::kind))?;
        image.image_kind().validate_contract(self.config.settings, modified)?;
        Ok(ValidatedImageCheck { image, request: self })
    }
}

fn validate_budgets(settings: BoundOptions) -> Result<(), String> {
    let limits = settings.limits;
    for (name, value) in [
        ("max_steps", settings.replay_steps),
        ("max_blocks", limits.max_blocks),
        ("max_ops", limits.max_ops),
        ("max_gates", limits.max_gates),
        ("max_calls", limits.max_calls),
        ("max_table_bytes", limits.max_table_cells),
    ] {
        if value == 0 { return Err(format!("{name} must be positive")); }
    }
    if limits.max_ticks == 0 { return Err("max_ticks must be positive".into()); }
    Ok(())
}
