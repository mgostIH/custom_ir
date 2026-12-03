//! Inspect the big-endian boot payload under the explicitly printed boot mapping.
//! No execution, decompression, PIF boot simulation or implicit ROM search.
use arch_common::Lifted;
use arch_mips::{MIPS, O32};
use ir_analysis::{
    analyze_with_readonly,
    brief,
    dossier::{Image, ImageMapping, Input, IrView},
    discover::{Limits, discover},
    frame::FrameContract,
    view::prepare,
};
use ir_core::provenance::Address;
use ir_passes::saturate::RulePacks;
use std::{
    collections::BTreeMap, env, error::Error, ffi::OsString, fs,
    io::{self, Write},
    path::PathBuf,
};
#[path = "n64/dossier.rs"]
mod dossier;
#[path = "n64/fixture.rs"]
mod fixture;
#[path = "n64/image.rs"]
mod image;
#[path = "n64/report.rs"]
mod report;

const USAGE: &str = "inspect_n64 [--format text|brief|dossier | --dossier] [--emit-ir] \
                     [--view canonical|guided|clean] [--mem2reg] \
                     [--rom PATH | --fixture] [--entry HEX] [--max-functions N]\n\
                     --mem2reg implies clean; the default L1 view is canonical.";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Text,
    Brief,
    Dossier,
}

#[derive(Clone, Copy)]
struct Output {
    format: Format,
    view: IrView,
    emit_ir: bool,
}

fn address(s: &str) -> Result<Address, String> {
    let digits = s
        .strip_prefix("0x")
        .or_else(|| s.strip_prefix("0X"))
        .unwrap_or(s);
    let mut pc = u64::from_str_radix(digits, 16).map_err(|e| format!("invalid entry {s}: {e}"))?;
    if pc <= u64::from(u32::MAX) {
        pc = (pc as u32 as i32 as i64) as u64;
    }
    if pc & 3 != 0 {
        return Err("entry must be word-aligned".into());
    }
    Ok(Address { context: MIPS, pc })
}

fn inspect(
    out: &mut impl Write,
    entry: Address,
    max_functions: usize,
    output: Output,
    image: Image<'_>,
    rom: Option<&image::Image>,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
) -> Result<(), Box<dyn Error>> {
    let limits = Limits {
        max_functions,
        max_blocks_per_function: 512,
        max_indirect_targets: 32,
    };
    if output.format == Format::Text {
        writeln!(
            out,
            "Root {:#018x}; limits: {} functions, {} lifted blocks/function, {} indirect targets/site",
            entry.pc, max_functions, limits.max_blocks_per_function, limits.max_indirect_targets
        )?;
    } else if output.format == Format::Brief {
        writeln!(out, "Root {:#018x}", entry.pc)?;
    }
    let d = discover(&[entry], &O32, image.readonly, limits, decode, None)?;
    let frame = FrameContract::AbiPrivateLocals;
    let view = output.view;
    let prepared: Option<(BTreeMap<_, _>, BTreeMap<_, _>)> = (view != IrView::Canonical).then(|| {
        d.functions.iter().map(|(&entry, body)| {
            let (body, source) = prepare(body, &d.provenance[&entry], &O32, frame, view)
                .map_err(|error| format!("prepare {view:?} at {entry:?}: {error}"))?;
            Ok::<_, String>(((entry, body), (entry, source)))
        }).collect::<Result<_, _>>()
    }).transpose()?;
    let (functions, provenance) = prepared.as_ref()
        .map_or((&d.functions, &d.provenance), |(bodies, sources)| (bodies, sources));
    let analysis = analyze_with_readonly(functions, &O32, 100_000, provenance, frame, image.readonly)?;
    let mut input = Input {
        functions, provenance, view, frame, ..dossier::input(&d, &analysis, limits, image)
    };
    input.supplements.emit_ir = output.emit_ir;
    match output.format {
        Format::Text => {
            report::show(out, &input)?;
            if output.emit_ir {
                brief::write_all_ir(out, &input)?;
            }
        }
        Format::Brief => {
            let focus = dossier::root_focus(&input, entry);
            input.supplements.focus = focus.as_slice();
            brief::write(out, &input)?;
        }
        Format::Dossier => {
            let header = rom.map(|rom| {
                (rom.order.name(), serde_json::json!({
                    "entry": { "context": rom.entry.context.0, "pc": format!("{:#x}", rom.entry.pc) },
                    "title": rom.title,
                    "media": rom.media,
                    "cart_id": rom.code,
                    "region": rom.region,
                    "crc1": format!("{:08x}", rom.crc1),
                    "crc2": format!("{:08x}", rom.crc2),
                }))
            });
            dossier::write(out, input, entry, header)?;
        }
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    run(
        env::args_os().skip(1),
        &mut io::stdout().lock(),
        &mut io::stderr().lock(),
    )
}

fn run(
    args: impl IntoIterator<Item = OsString>,
    out: &mut impl Write,
    err: &mut impl Write,
) -> Result<(), Box<dyn Error>> {
    let mut args = args.into_iter().peekable();
    let mut rom = None;
    let mut fixture = false;
    let mut format = None;
    let mut emit_ir = false;
    let mut view = None;
    let mut mem2reg = false;
    let mut entry = None;
    let mut max_functions = None;
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("--rom") if !fixture && rom.is_none() => {
                rom = Some(PathBuf::from(args.next().ok_or("--rom needs a path")?))
            }
            Some("--fixture") if rom.is_none() && !fixture => fixture = true,
            Some("--dossier") if format.is_none() => format = Some(Format::Dossier),
            Some("--format") if format.is_none() => {
                format = Some(match args.next().as_deref().and_then(|value| value.to_str()) {
                    Some("text") => Format::Text,
                    Some("brief") => Format::Brief,
                    Some("dossier") => Format::Dossier,
                    _ => return Err("--format needs text, brief or dossier".into()),
                });
            }
            Some("--emit-ir") if !emit_ir => emit_ir = true,
            Some("--view") if view.is_none() => {
                view = Some(match args.next().as_deref().and_then(|value| value.to_str()) {
                    Some("canonical") => IrView::Canonical,
                    Some("guided") => IrView::FactGuided,
                    Some("clean") => IrView::Clean { private_stack: false, packs: RulePacks::for_mips() },
                    _ => return Err("--view needs canonical, guided or clean".into()),
                });
            }
            Some("--view") => return Err("specify --view only once".into()),
            Some("--mem2reg") => mem2reg = true,
            Some("--entry") if entry.is_none() => {
                entry = Some(address(
                    args.next()
                        .and_then(|a| a.into_string().ok())
                        .as_deref()
                        .ok_or("--entry needs a hex PC")?,
                )?)
            }
            Some("--max-functions") if max_functions.is_none() => {
                let n = args
                    .next()
                    .and_then(|a| a.into_string().ok())
                    .ok_or("--max-functions needs a positive integer")?
                    .parse::<usize>()
                    .map_err(|e| e.to_string())?;
                if n == 0 {
                    return Err("max-functions must be positive".into());
                }
                max_functions = Some(n);
            }
            Some("--help" | "-h") => {
                // Preserve --dossier's guarantee that stdout is not used for help.
                let mut machine = format == Some(Format::Dossier);
                while !machine && let Some(arg) = args.next() {
                    machine = arg == "--dossier"
                        || arg == "--format" && args.peek().is_some_and(|arg| arg == "dossier");
                }
                if machine {
                    writeln!(err, "{USAGE}")?;
                } else {
                    writeln!(out, "{USAGE}")?;
                }
                return Ok(());
            }
            _ => return Err(USAGE.into()),
        }
    }
    let limit = max_functions.unwrap_or(16);
    let output = Output {
        format: format.unwrap_or(Format::Text),
        view: match (view, mem2reg) {
            (Some(IrView::Canonical | IrView::FactGuided), true) => {
                return Err("--mem2reg requires --view clean (or omit --view)".into());
            }
            (_, true) => IrView::Clean { private_stack: true, packs: RulePacks::for_mips() },
            (selected, false) => selected.unwrap_or(IrView::Canonical),
        },
        emit_ir,
    };
    if fixture {
        let bytes = fixture::image();
        let ro = [(fixture::CODE, bytes.as_slice())];
        let mappings = [ImageMapping {
            guest: fixture::ENTRY,
            file_offset: 0,
            len: bytes.len() as u64,
        }];
        let digest = (output.format != Format::Text)
            .then(|| dossier::sha1_hex(arch_common::image_sha1(&bytes)));
        let metadata = dossier::fixture_image(&mappings, &ro, digest.as_deref());
        if output.format != Format::Dossier {
            writeln!(
                out,
                "Offline VR4300 O32 fixture; entry={:#018x}, helper={:#018x}, switch table={:#018x}",
                fixture::ENTRY.pc,
                fixture::HELPER.pc,
                fixture::TABLE
            )?;
            writeln!(
                out,
                "RAM={:#018x}; return sentinel={:#018x}; only the linked fixture image is immutable",
                fixture::RAM,
                fixture::STOP
            )?;
        }
        return inspect(
            out,
            entry.unwrap_or(fixture::ENTRY),
            limit,
            output,
            metadata,
            None,
            |addr| fixture::decode(&bytes, addr),
        );
    }
    let Some(path) = rom else {
        if entry.is_some() || max_functions.is_some() || format.is_some() || emit_ir || view.is_some() || mem2reg {
            return Err(USAGE.into());
        }
        writeln!(out, "SKIP: pass --rom PATH or --fixture")?;
        return Ok(());
    };
    let raw = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let image = image::Image::parse(raw)?;
    let digest = dossier::sha1_hex(image.sha1);
    if output.format != Format::Dossier {
        writeln!(out, "ROM order: {}; normalized .z64 SHA-1: {digest}", image.order)?;
        writeln!(
            out,
            "Title: {:?}; media: {:#04x}; cart ID: {:?}; region: {:#04x}; CRC1={:08x} CRC2={:08x}",
            image.title, image.media, image.code, image.region, image.crc1, image.crc2
        )?;
    }
    let span = image.kernel_range();
    let mappings = [ImageMapping {
        guest: image.entry,
        file_offset: image::BOOT_START as u64,
        len: span.end - span.start,
    }];
    if output.format != Format::Dossier {
        writeln!(
            out,
            "Header entry: {:#018x}; boot payload [0x1000..{:#x}) mapped at [{:#018x}..{:#018x})",
            image.entry.pc,
            mappings[0].file_offset + mappings[0].len,
            span.start,
            span.end
        )?;
    }
    let root = entry.unwrap_or(image.entry);
    if !span.contains(&root.pc) {
        return Err(format!(
            "entry {:#x} outside the mapped boot payload",
            root.pc
        ).into());
    }
    if output.format != Format::Dossier {
        if matches!(output.view, IrView::Clean { .. }) {
            writeln!(
                out,
                "Analyzing startup bytes; ABI entry SP alignment is an analysis precondition, not boot evidence. No immutable RDRAM, initial register values, DMA overlays or TLB aliases."
            )?;
        } else {
            writeln!(
                out,
                "Analyzing startup bytes, not assuming immutable RDRAM, initial registers, DMA overlays or TLB aliases."
            )?;
        }
    }
    let metadata = Image {
        origin: "n64_rom_normalized_z64_boot_decode_only",
        digest: Some(&digest),
        mappings: &mappings,
        readonly: &[],
    };
    inspect(out, root, limit, output, metadata, Some(&image), |addr| {
        image.decode(addr)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    fn cli(args: &[&str]) -> Result<(String, String), Box<dyn Error>> {
        let mut out = Vec::new();
        let mut err = Vec::new();
        run(args.iter().copied().map(OsString::from), &mut out, &mut err)?;
        Ok((String::from_utf8(out)?, String::from_utf8(err)?))
    }

    #[test]
    fn fixture_brief_has_deterministic_witnessed_o32_ir() -> Result<(), Box<dyn Error>> {
        let args = [
            "--fixture", "--entry", "80001000", "--max-functions", "2", "--format", "brief",
        ];
        let (brief, err) = cli(&args)?;
        assert!(err.is_empty());
        assert_eq!(brief, cli(&args)?.0);
        assert!(brief.starts_with("Offline VR4300 O32 fixture"));
        assert!(brief.contains("vr4300_o32"));
        assert!(brief.contains("read_reg[$sp"));
        assert!(brief.contains("$ra"));
        assert!(brief.contains("@0xffffffff80001014")); // Actual JAL.
        assert!(brief.lines().any(|line| {
            line.contains("read_mem[") && line.contains("@0xffffffff80001104")
        }));
        assert!(brief.contains("machine-return (proved under ABI)"));
        Ok(())
    }

    #[test]
    fn fixture_text_is_default_and_ir_is_opt_in() -> Result<(), Box<dyn Error>> {
        let (text, err) = cli(&["--fixture"])?;
        assert!(err.is_empty());
        assert_eq!(text, cli(&["--fixture", "--format", "text"])?.0);
        assert!(text.contains("Call graph: 2 discovered functions"));
        assert!(text.contains("Discovery diagnostics:"));
        assert!(text.contains("$ra") && !text.contains("$$ra"));
        assert!(!text.contains("read_reg[$sp"));
        let (with_ir, _) = cli(&["--fixture", "--emit-ir"])?;
        assert!(with_ir.starts_with(&text));
        assert!(with_ir.contains("read_reg[$sp"));
        assert!(with_ir.contains("@0xffffffff80001014"));
        Ok(())
    }

    #[test]
    fn dossier_alias_keeps_stdout_ndjson_with_optional_ir() -> Result<(), Box<dyn Error>> {
        let args = ["--fixture", "--entry", "0x80001100", "--max-functions", "1"];
        let (dossier, err) = cli(&[args.as_slice(), &["--format", "dossier"]].concat())?;
        assert!(err.is_empty());
        assert_eq!(dossier, cli(&[args.as_slice(), &["--dossier"]].concat())?.0);
        let (with_ir, err) = cli(&[args.as_slice(), &["--dossier", "--emit-ir"]].concat())?;
        assert!(err.is_empty());
        let parse = |text: &str| {
            text.lines().map(serde_json::from_str::<Value>).collect::<Result<Vec<_>, _>>()
        };
        let plain_rows = parse(&dossier)?;
        let mut rows = parse(&with_ir)?;
        assert_eq!(rows[0]["reg_names"]["29"], "$sp");
        assert_eq!(rows[0]["reg_names"]["31"], "$ra");
        assert_eq!(rows[0]["limits"]["functions"], 1);
        let at = rows
            .iter()
            .position(|row| row["kind"] == "annotated_l1")
            .expect("annotated IR row");
        let row = rows.remove(at);
        assert_eq!(row["function"]["pc"], "0xffffffff80001100");
        let ir = row["ir"].as_str().expect("L1 text");
        assert!(ir.contains("read_reg[$ra"));
        assert!(ir.contains("@0xffffffff80001104"));
        assert_eq!(rows, plain_rows);
        assert_eq!(
            cli(&["--help", "--format", "dossier"])?,
            (String::new(), format!("{USAGE}\n")),
        );
        Ok(())
    }

    #[test]
    fn fixture_analysis_views_keep_discovery_and_source_pcs() -> Result<(), Box<dyn Error>> {
        let args = ["--fixture", "--max-functions", "2", "--dossier", "--emit-ir"];
        let run = |selection: &[&str]| cli(&[args.as_slice(), selection].concat());
        let render = |selection: &[&str]| -> Result<Vec<Value>, Box<dyn Error>> {
            let (out, err) = run(selection)?;
            assert!(err.is_empty());
            Ok(out.lines().map(serde_json::from_str).collect::<Result<_, _>>()?)
        };
        assert_eq!(run(&[])?, run(&["--view", "canonical"])?);
        assert_eq!(run(&["--mem2reg"])?, run(&["--mem2reg", "--view", "clean"])?);
        let canonical = render(&[])?;
        let discovery = |items: &[Value]| {
            items.iter().filter(|row| row["kind"] == "edge" || row["kind"] == "diagnostic")
                .cloned().collect::<Vec<_>>()
        };
        assert!(discovery(&canonical).iter().any(|row| row["kind"] == "edge"));
        for (flags, name, seeded, promoted) in [
            (&["--view", "guided"][..], "fact_guided_l1", false, false),
            (&["--view", "clean"], "clean_l1", true, false),
            (&["--mem2reg"], "clean_private_stack_l1", true, true),
        ] {
            let rows = render(flags)?;
            assert_eq!(rows[0]["analyzed_ir"], name);
            assert_eq!(rows[0]["contracts"]["abi_entry_sp_alignment_seeded"], seeded);
            assert_eq!(rows[0]["contracts"]["private_stack_mem2reg"].is_string(), promoted);
            assert_eq!(discovery(&rows), discovery(&canonical));
            let function = rows.iter().find(|row| row["kind"] == "function").ok_or("missing function")?;
            let count = &function["l1_ops"];
            if seeded {
                assert!(count["analyzed"].is_u64() && count["guided"].is_null());
            } else {
                assert!(count["guided"].is_u64());
            }
            let helper = rows.iter().find(|row| {
                row["kind"] == "annotated_l1" && row["function"]["pc"] == "0xffffffff80001100"
            }).ok_or("missing helper IR")?;
            let ir = helper["ir"].as_str().ok_or("missing IR text")?;
            assert!(ir.lines().any(|line| line.contains("read_mem[") && line.contains("@0xffffffff80001104")));
        }
        let text = cli(&["--fixture", "--max-functions", "1", "--mem2reg"])?.0;
        assert!(text.contains("ABI entry SP alignment seeded: true"));
        assert!(text.contains("Private-stack mem2reg: private stack bytes are mapped, nonfaulting, plain RAM"));
        Ok(())
    }

    #[test]
    fn rejects_invalid_analysis_views() {
        for (flags, message) in [
            (&["--view", "fast"][..], "--view needs canonical, guided or clean"),
            (&["--view", "clean", "--view", "clean"], "specify --view only once"),
            (&["--mem2reg", "--view", "canonical"], "requires --view clean"),
            (&["--view", "guided", "--mem2reg"], "requires --view clean"),
        ] {
            let args = [&["--fixture"][..], flags].concat();
            assert!(cli(&args).unwrap_err().to_string().contains(message));
        }
        assert!(cli(&["--view", "clean"]).is_err());
        assert!(cli(&["--mem2reg"]).is_err());
    }
}
