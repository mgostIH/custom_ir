//! Agent-reachable Lean 4 export (`custom-ir export-lean` and MCP `export_lean`).
//! Reuses `BoundImage::with_subject` + `ir_analysis::view::prepare` + `ir_lean`.
use std::{io::Write, path::Path};

use ir_analysis::{frame::FrameContract, view::IrView};
use ir_core::observation::CommitPoint;
use ir_lean::{PRELUDE, SEMANTICS, definition};
use serde::Deserialize;

use crate::{
    check::{BoundImage, BoundOptions, BoundRoot, ElfRoot},
    image_bytes::Options as ImageOptions,
    inspect::target::rule_packs,
};

pub(crate) const USAGE: &str = "\
Export one or two lifted functions as Lean 4 definitions in namespace CustomIR.
Usage: custom-ir export-lean IMAGE (--symbol NAME | --entry 0xPC[/ctxN]) [OPTIONS]
Example: custom-ir export-lean --elf app.elf --symbol main --with-semantics --out Main.lean

The IR verifier checks the functions. This command does not run Lean, prove the
lift correct or compare the definitions. To check the example file, run lean Main.lean.

Inputs:
  --elf FILE | --pe FILE | --n64 PATH | --real [DIR]
      Choose an x86-64 executable, N64 ROM or matched GBA ELF/ROM directory.
      Use --entry for N64. --real defaults to the configured checkout; --checkout DIR
      also selects the GBA directory. /ctxN specifies instruction mode.
  --base HEX           Set the ELF/PE load address.
  --patch FILE.json    Apply a patch in memory before lifting.
  --right-symbol NAME | --right-entry 0xPC[/ctxN]
      Add a second function from the same image, including any patch. To use
      another image, supply --right-elf FILE, --right-pe FILE, --right-n64 PATH
      or --right-real [DIR]. Set --right-base HEX or --right-patch FILE.json
      on that image independently.

Output and assumptions (both functions):
  --name IDENT         Definition name (default exportedFunction, or leftFunction
                       with a second function). --right-name IDENT defaults to
                       rightFunction. Use distinct ASCII identifiers, not keywords
                       or CustomIR names: letters, digits and _, no leading digit.
  --view canonical|clean  Keep canonical IR (default) or simplify it before export.
  --mem2reg            Force clean view and promote eligible stack slots under
                       the assumption that ABI stack locals are private.
  --assume-default-mxcsr  x86-64 only: assume masked SSE exceptions, DAZ/FTZ off
                       and reserved bits clear. Rounding and flags can vary.
  --with-semantics     Append the Lean interpreter, including runFunction and
                       runSegment. By default emit only syntax types and definitions.
  --out FILE.lean      Atomically replace or create this file instead of printing
                       source to stdout. Choose a path distinct from all inputs.";

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ExportLeanSide {
    #[serde(default)]
    pub symbol: Option<String>,
    #[serde(default)]
    pub entry: Option<String>,
    #[serde(default)]
    pub name: Option<String>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum LeanView {
    #[default]
    Canonical,
    Clean,
}

impl LeanView {
    fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "canonical" => Ok(Self::Canonical),
            "clean" => Ok(Self::Clean),
            other => Err(format!("unknown --view {other:?}; expected canonical or clean")),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ExportOptions {
    pub view: LeanView,
    pub mem2reg: bool,
    pub assume_default_mxcsr: bool,
    pub with_semantics: bool,
}

fn lift_one(
    bound: &BoundImage<'_, '_>,
    side: &ExportLeanSide,
    default_name: &str,
    opts: ExportOptions,
) -> Result<String, String> {
    let root = match (side.symbol.as_deref(), side.entry.as_deref()) {
        (Some(sym), None) => BoundRoot::Explicit(ElfRoot::Symbol(sym)),
        (None, Some(pc)) => {
            let sel = ir_index::overlay::PcSelector::parse(pc)
                .ok_or_else(|| format!("invalid entry selector {pc:?}; expected 0xPC[/ctxN]"))?;
            let site = ir_index::GuestSite::resolve(bound.abi(), sel)?;
            BoundRoot::Explicit(ElfRoot::Entry(site))
        }
        (None, None) => return Err("each exported function needs a symbol or entry; for a second function use --right-symbol NAME or --right-entry 0xPC".into()),
        (Some(_), Some(_)) => return Err("select each function by symbol or entry, not both".into()),
    };
    let effective_view = if opts.mem2reg {
        LeanView::Clean
    } else {
        opts.view
    };
    let ident = side.name.as_deref().unwrap_or(default_name);
    let settings = BoundOptions {
        mxcsr: opts.assume_default_mxcsr,
        include_exceptions: true,
        ..BoundOptions::default()
    };
    bound.with_subject(root, settings, CommitPoint::Exit, |subject, _, _| {
        let ir_view = match effective_view {
            LeanView::Canonical => IrView::Canonical,
            LeanView::Clean => IrView::Clean {
                packs: rule_packs(bound.image.target()),
                private_stack: opts.mem2reg,
            },
        };
        let frame = if opts.mem2reg {
            FrameContract::AbiPrivateLocals
        } else {
            FrameContract::StrictFlatMemory
        };
        let (func, _) = ir_analysis::view::prepare(
            subject.prepared.function(),
            &subject.provenance,
            bound.abi(),
            frame,
            ir_view,
        )?;
        definition(&func, ident)
    })
}

pub(crate) fn render_bound(
    left_bound: &BoundImage<'_, '_>,
    left: &ExportLeanSide,
    right: Option<(&BoundImage<'_, '_>, &ExportLeanSide)>,
    opts: ExportOptions,
) -> Result<String, String> {
    let default_left = if right.is_some() {
        "leftFunction"
    } else {
        "exportedFunction"
    };
    let left_ident = left.name.as_deref().unwrap_or(default_left);
    if let Some((_, right_side)) = right {
        let right_ident = right_side.name.as_deref().unwrap_or("rightFunction");
        if left_ident == right_ident {
            return Err(format!("duplicate Lean definition name {left_ident:?}; pass distinct --name and --right-name"));
        }
    }
    let left_def = lift_one(left_bound, left, default_left, opts)?;
    let mut source = String::with_capacity(PRELUDE.len() + left_def.len() + 128);
    let mut notes = Vec::new();
    let effective_view = if opts.mem2reg { LeanView::Clean } else { opts.view };
    if effective_view == LeanView::Clean {
        notes.push("view=clean");
    }
    if opts.mem2reg {
        notes.push("mem2reg=true (AbiPrivateLocals)");
    }
    if opts.assume_default_mxcsr {
        notes.push("assume_default_mxcsr=true");
    }
    if left_bound.image.is_patched() || right.is_some_and(|(b, _)| b.image.is_patched()) {
        notes.push("patched=true");
    }
    if !notes.is_empty() {
        source.push_str("-- custom-ir export-lean premises: ");
        source.push_str(&notes.join(", "));
        source.push('\n');
    }
    source.push_str(PRELUDE);
    source.push_str(&left_def);
    if let Some((right_bound, right_side)) = right {
        let right_def = lift_one(right_bound, right_side, "rightFunction", opts)?;
        source.push('\n');
        source.push_str(&right_def);
    }
    source.push_str("\nend CustomIR\n");
    if opts.with_semantics {
        source.push('\n');
        source.push_str(SEMANTICS);
    }
    Ok(source)
}

fn push_input_paths(out: &mut Vec<(&'static str, std::path::PathBuf)>, role: &'static str, path: &Path) {
    if path.is_dir() {
        for name in ["pokeemerald.elf", "pokeemerald.gba"] {
            let child = path.join(name);
            if let Ok(canon) = std::fs::canonicalize(&child) {
                out.push((role, canon));
            } else {
                out.push((role, child));
            }
        }
        return;
    }
    if let Ok(canon) = std::fs::canonicalize(path) {
        out.push((role, canon));
    }
    out.push((role, path.to_path_buf()));
}

fn render_out(
    out_path: Option<&str>,
    lean: &str,
    inputs: &[(&str, std::path::PathBuf)],
    out: &mut impl Write,
) -> Result<(), String> {
    if let Some(path) = out_path {
        let in_refs: Vec<(&str, &Path)> = inputs.iter().map(|(r, p)| (*r, p.as_path())).collect();
        let mut pins = ir_core::io::prepare_outputs(
            &[("lean output", Path::new(path), ir_core::io::WritePolicy::Replace)],
            &in_refs,
        )?;
        let pin = pins.pop().expect("one prepared output");
        pin.write_atomic_bytes(lean.as_bytes())?;
        writeln!(out, "wrote {} bytes to {path}", lean.len()).map_err(|e| e.to_string())
    } else {
        out.write_all(lean.as_bytes()).map_err(|e| e.to_string())
    }
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut it = args.into_iter().peekable();
    let mut left_opts = ImageOptions::default();
    let mut right_opts = ImageOptions::default();
    let mut left_side = ExportLeanSide::default();
    let mut right_side = ExportLeanSide::default();
    let mut left_patch: Option<String> = None;
    let mut right_patch: Option<String> = None;
    let mut view = LeanView::Canonical;
    let mut mem2reg = false;
    let mut assume_default_mxcsr = false;
    let mut with_semantics = false;
    let mut out_path: Option<String> = None;
    let mut has_right = false;

    while let Some(flag) = it.next() {
        if left_opts.take(&flag, &mut it)? {
            continue;
        }
        match flag.as_str() {
            "--help" | "-h" => return writeln!(out, "{USAGE}").map_err(|e| e.to_string()),
            "--symbol" => {
                let v = it.next().ok_or("--symbol requires a name")?;
                if left_side.symbol.replace(v).is_some() {
                    return Err("repeated --symbol".into());
                }
            }
            "--entry" => {
                let v = it.next().ok_or("--entry requires 0xPC[/ctxN]")?;
                if left_side.entry.replace(v).is_some() {
                    return Err("repeated --entry".into());
                }
            }
            "--name" => {
                let v = it.next().ok_or("--name requires a Lean identifier")?;
                if left_side.name.replace(v).is_some() {
                    return Err("repeated --name".into());
                }
            }
            "--patch" => {
                let v = it.next().ok_or("--patch requires a path")?;
                if left_patch.replace(v).is_some() {
                    return Err("repeated --patch".into());
                }
            }
            "--right-elf" | "--right-pe" | "--right-n64" | "--right-real" | "--right-base" => {
                has_right = true;
                let mapped = flag.replacen("--right-", "--", 1);
                if !right_opts.take(&mapped, &mut it)? {
                    return Err(format!("invalid option {flag}"));
                }
            }
            "--right-symbol" => {
                has_right = true;
                let v = it.next().ok_or("--right-symbol requires a name")?;
                if right_side.symbol.replace(v).is_some() {
                    return Err("repeated --right-symbol".into());
                }
            }
            "--right-entry" => {
                has_right = true;
                let v = it.next().ok_or("--right-entry requires 0xPC[/ctxN]")?;
                if right_side.entry.replace(v).is_some() {
                    return Err("repeated --right-entry".into());
                }
            }
            "--right-name" => {
                has_right = true;
                let v = it.next().ok_or("--right-name requires a Lean identifier")?;
                if right_side.name.replace(v).is_some() {
                    return Err("repeated --right-name".into());
                }
            }
            "--right-patch" => {
                has_right = true;
                let v = it.next().ok_or("--right-patch requires a path")?;
                if right_patch.replace(v).is_some() {
                    return Err("repeated --right-patch".into());
                }
            }
            "--view" => {
                let v = it.next().ok_or("--view requires canonical or clean")?;
                view = LeanView::parse(&v)?;
            }
            "--mem2reg" => mem2reg = true,
            "--assume-default-mxcsr" => assume_default_mxcsr = true,
            "--with-semantics" => with_semantics = true,
            "--out" => {
                let v = it.next().ok_or("--out requires a file path")?;
                if out_path.replace(v).is_some() {
                    return Err("repeated --out".into());
                }
            }
            other => return Err(format!("unknown option {other:?}\n\n{USAGE}")),
        }
    }
    let left_base = left_opts.load()?.ok_or("export-lean requires --elf, --pe, --n64, or --real")?;
    let right_base_opt = if has_right && right_opts.is_set() {
        Some(right_opts.load()?.ok_or("export-lean right side requires --right-elf, --right-pe, --right-n64, or --right-real")?)
    } else {
        None
    };
    let left_img = match left_patch.as_deref() {
        Some(path) => crate::patch::apply_to_image(left_base, Path::new(path))?.0,
        None => left_base,
    };
    let opts = ExportOptions {
        view,
        mem2reg,
        assume_default_mxcsr,
        with_semantics,
    };
    let mut input_paths: Vec<(&'static str, std::path::PathBuf)> = Vec::new();
    push_input_paths(&mut input_paths, "left input", &left_img.path);
    if let Some(p) = &left_patch {
        push_input_paths(&mut input_paths, "left patch", Path::new(p));
    }
    if let Some(p) = &right_patch {
        push_input_paths(&mut input_paths, "right patch", Path::new(p));
    }
    let lean = if has_right {
        if let Some(right_base) = right_base_opt {
            let right_img = match right_patch.as_deref() {
                Some(path) => crate::patch::apply_to_image(right_base, Path::new(path))?.0,
                None => right_base,
            };
            push_input_paths(&mut input_paths, "right input", &right_img.path);
            crate::guest::with_bound(&left_img, None, None, |left_bound| {
                crate::guest::with_bound(&right_img, None, None, |right_bound| {
                    render_bound(left_bound, &left_side, Some((right_bound, &right_side)), opts)
                })
            })?
        } else if right_patch.is_some() && right_patch != left_patch {
            return Err("to use a different --right-patch, specify its image with --right-elf, --right-pe, --right-n64 or --right-real".into());
        } else {
            crate::guest::with_bound(&left_img, None, None, |left_bound| {
                render_bound(left_bound, &left_side, Some((left_bound, &right_side)), opts)
            })?
        }
    } else {
        crate::guest::with_bound(&left_img, None, None, |left_bound| {
            render_bound(left_bound, &left_side, None, opts)
        })?
    };
    render_out(out_path.as_deref(), &lean, &input_paths, out)
}
