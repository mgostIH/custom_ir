use ir_eval::sandbox::CalleeResolver;
use ir_index::CallArgValue;
use ir_sdk::eval::{BatchCallSite, EvidenceProvenance, site_inputs};
use super::render::preview;
use super::*;

#[test]
fn single_options_parse_memory_and_enforce_the_aggregate_cap() -> Result<(), String> {
    let opts = SingleOptions { memory: vec!["0x2000=00aBff".into()], ..Default::default() }.validate()?;
    assert_eq!(opts.memory[0].start, 0x2000);
    assert_eq!(opts.memory[0].bytes, [0, 0xab, 0xff]);
    for (pair, reason) in [
        ("2000", "ADDR=HEX"),
        ("not_an_address=00", "hexadecimal guest address"),
        ("2000=az", "--mem bytes"),
        ("2000=", "nonempty"),
    ] {
        let error =
            SingleOptions { memory: vec![pair.into()], ..Default::default() }.validate().err().expect("bad memory");
        assert!(error.contains(reason), "{error}");
    }

    let half = "aa".repeat(MAX_MEMORY_BYTES / 2);
    let at_cap =
        SingleOptions { memory: vec![format!("0x100000={half}"), format!("0x200000={half}")], ..Default::default() };
    let over_cap =
        SingleOptions { memory: vec![format!("0x100000={half}"), format!("0x200000={half}00")], ..Default::default() };
    at_cap.validate()?;
    let error = over_cap.validate().err().expect("aggregate cap");
    assert!(error.contains("1 MiB memory cap"), "{error}");
    Ok(())
}

#[test]
fn snapshot_validation_checks_identity_and_single_run_options() -> Result<(), String> {
    for (args, reason) in [
        (json!({"snapshot_id":" "}), "nonempty"),
        (json!({"snapshot_id":"entry","max_steps":0}), "max_steps"),
        (json!({"snapshot_id":"entry","stop_at":"not-a-pc"}), "hexadecimal PC"),
    ] {
        let opts: SnapshotOptions = serde_json::from_value(args).map_err(|error| error.to_string())?;
        let error = opts.validate().err().expect("invalid snapshot request");
        assert!(error.contains(reason), "{error}");
    }
    Ok(())
}

#[test]
fn batch_validation_checks_each_budget() {
    for (opts, field) in [
        (BatchOptions { max_steps: 0, ..Default::default() }, "max_steps"),
        (BatchOptions { max_total_steps: MAX_TOTAL_STEPS + 1, ..Default::default() }, "max_total_steps"),
        (BatchOptions { max_sites: MAX_SITES + 1, ..Default::default() }, "max_sites"),
    ] {
        let error = BatchOptions { target: "callee".into(), ..opts }.validate().err().expect("budget rejected");
        assert!(error.contains(field), "{error}");
    }
}

#[test]
fn evaluated_utf16_does_not_relabel_analyst_comments() {
    use ir_index::overlay::{Overlay, OverlayProvenance, SiteNote, Stamped};
    let mut overlay = Overlay::new(&"0".repeat(40)).expect("digest");
    overlay
        .site_notes
        .insert("0x10@0x10".into(), SiteNote {
            comment: Some(Stamped::new("reviewed site".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        });
    let result = |bytes: &[u8]| {
        json!({"entry":[0,16],"verdict":{"kind":"Returned"},
        "inspected_memory":[{"preview":preview(bytes, bytes.len())}]})
    };
    let first = result(&[0x41, 0, 0x2d, 0x4e, 0, 0]);
    assert!(record_overlay(&mut overlay, &first).expect("record evaluated bytes"));
    let note = &overlay.site_notes["0x10@0x10"];
    assert_eq!(note.comment.as_ref().map(|c| c.provenance), Some(OverlayProvenance::Analyst));
    assert_eq!(note.evaluated_provenance, Some(OverlayProvenance::EvaluatedConstant));
    assert_eq!(note.comment_str(), Some("reviewed site"));
    assert_eq!(note.decoded_string.as_deref(), Some("A中"));
    assert!(record_overlay(&mut overlay, &result(&[0x2d, 0x4e, 0, 0])).expect("record ambiguous bytes"));
    let note = &overlay.site_notes["0x10@0x10"];
    assert_eq!(note.decoded_string.as_deref(), Some("-N"));
    assert_eq!(note.decoded_utf16le.as_deref(), Some("中"));
    assert!(record_overlay(&mut overlay, &result(&[0x2d, 0x4e])).expect("record unterminated bytes"));
    assert_eq!(overlay.site_notes["0x10@0x10"].decoded_utf16le.as_deref(), Some("中"));
    let counted = result(&[0x41, 0x42, 0x43, 0]);
    assert_eq!(counted["inspected_memory"][0]["preview"]["utf16le"], "䉁C");
    assert!(record_overlay(&mut overlay, &counted).expect("record counted text"));
    assert_eq!(overlay.site_notes["0x10@0x10"].decoded_utf16le.as_deref(), Some("䉁C"));
    let padded = result(b"Alpha\0\0\0");
    assert_eq!(padded["inspected_memory"][0]["preview"]["utf16le"], "汁桰a");
    assert!(record_overlay(&mut overlay, &padded).expect("record padded text"));
    let note = &overlay.site_notes["0x10@0x10"];
    assert_eq!(note.decoded_string.as_deref(), Some("Alpha"));
    assert_eq!(note.decoded_utf16le.as_deref(), Some("汁桰a"));
}

#[test]
fn runtime_and_caller_analysis_share_the_lift_cap() -> Result<(), String> {
    let image = Image::admit(std::path::Path::new("rom"), ir_image::ImageSource::Gba { rom: &[0], symbols: None }, None)?;
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(guest.inner(), &[]);
    let at = |i| Address { context: arch_common::registers::gba::ARM, pc: gba_image::ROM + 4 * i };
    for i in 0..(MAX_FUNCTIONS / 2) as u64 {
        resolver.resolve(at(i))?;
        resolver.analysis_body(at(i));
    }
    let extra = at(MAX_FUNCTIONS as u64);
    resolver.resolve(extra)?;
    resolver.analysis_body(extra);
    assert_eq!(resolver.lift_count(), MAX_FUNCTIONS);
    assert!(!resolver.functions.contains_key(&extra) && !resolver.analysis.contains_key(&extra));
    Ok(())
}

#[test]
fn thumb_native_call_covers_both_instruction_halfwords() -> Result<(), String> {
    let mut bytes = vec![0; (gba_image::HEADER_END - gba_image::ROM) as usize];
    bytes.extend(
        [0xb510u16, 0x202a, 0xf000, 0xf803, 0xbc06, 0x4710, 0x46c0, 0x4770].into_iter().flat_map(u16::to_le_bytes),
    );
    let image = Image::admit(std::path::Path::new("rom"), ir_image::ImageSource::Gba { rom: &bytes, symbols: None }, None)?;
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(guest.inner(), &[]);
    let entry = Address { context: arch_common::registers::gba::THUMB, pc: gba_image::HEADER_END };
    let caller = CallerFacts::new(&mut resolver, entry)?;
    let second_halfword = Pc::from(Address { pc: entry.pc + 6, ..entry });
    let block = caller.sites[&second_halfword].expect("one native BL");
    assert_eq!(caller.constant(block, RegId(0)), Some(42));
    Ok(())
}

#[test]
fn gba_literal_pool_argument_is_verified_from_rom() -> Result<(), String> {
    let mut bytes = vec![0; (gba_image::FOLDABLE_START - gba_image::ROM) as usize];
    bytes.extend(
        [0xb510u16, 0x4803, 0xf000, 0xf803, 0xbc06, 0x4710, 0x46c0, 0x4770].into_iter().flat_map(u16::to_le_bytes),
    );
    bytes.extend(0x1234_5678u32.to_le_bytes());
    let image = Image::admit(std::path::Path::new("rom"), ir_image::ImageSource::Gba { rom: &bytes, symbols: None }, None)?;
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(guest.inner(), &[]);
    let entry = Address { context: arch_common::registers::gba::THUMB, pc: gba_image::FOLDABLE_START };
    let caller = CallerFacts::new(&mut resolver, entry)?;
    let site = BatchCallSite {
        caller: entry.into(),
        caller_name: String::new(),
        call_pc: Address { pc: entry.pc + 6, ..entry }.into(),
        args: vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: 0x1234_5678 } }],
        call_args_truncated: false,
        caller_provenance: EvidenceProvenance {
            declared: false,
            proved_receipt: false,
            linked_library: false,
        },
    };
    let mut cfg = guest.config(128, false, false)?;
    site_inputs(
        guest.inner(),
        &mut cfg,
        &[0],
        &site,
        Some((&caller, caller.sites[&site.call_pc].expect("one native BL"))),
    )?;
    assert_eq!(cfg.initial_regs[&RegId(0)].low_u64(), 0x1234_5678);
    Ok(())
}

#[test]
fn predecessor_lifts_stop_at_the_definition_and_preserve_execution_budget() -> Result<(), String> {
    let mut bytes = vec![0; (gba_image::FOLDABLE_START - gba_image::ROM) as usize];
    let mut code = vec![0xb510u16];
    let bl = |code: &mut Vec<u16>, target: usize| {
        let next = code.len() * 2 + 4;
        code.extend([0xf000, 0xf800 | ((target - next) / 2) as u16]);
    };
    bl(&mut code, 0x60); // Before the definition: must not spend any proof budget here.
    code.push(0x202a);
    for pc in (0x62..0x74).step_by(2) {
        bl(&mut code, pc);
    }
    bl(&mut code, 0x74);
    let call_offset = (code.len() * 2 - 2) as u64;
    code.extend([0xbc06, 0x4710]);
    code.resize(0x60 / 2, 0x46c0);
    code.resize(0x76 / 2, 0x4770);
    bytes.extend(code.into_iter().flat_map(u16::to_le_bytes));
    let image = Image::admit(std::path::Path::new("rom"), ir_image::ImageSource::Gba { rom: &bytes, symbols: None }, None)?;
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(guest.inner(), &[]);
    let at = |offset| Address { context: arch_common::registers::gba::THUMB, pc: gba_image::FOLDABLE_START + offset };
    let mut caller = CallerFacts::new(&mut resolver, at(0))?;
    let site = BatchCallSite {
        caller: at(0).into(),
        caller_name: String::new(),
        call_pc: at(call_offset).into(),
        args: vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: 42 } }],
        call_args_truncated: false,
        caller_provenance: EvidenceProvenance {
            declared: false,
            proved_receipt: false,
            linked_library: false,
        },
    };
    let mut budget = 8;
    let (facts, block) = caller.prove(&mut resolver, at(0x74), &site, &mut budget).expect("native call");
    assert_eq!(budget, 0);
    assert_eq!(facts.constant(block, RegId(0)), None); // The ninth predecessor is unproved.
    assert_eq!(resolver.analysis.len(), 9);
    assert!(!resolver.analysis.contains_key(&at(0x60)));
    assert!(resolver.resolve(at(0x74))?.is_some());
    Ok(())
}

#[test]
fn thumb_snapshot_honors_dollar_t_alias_in_cli_single_run() -> Result<(), String> {
    let mut rom = vec![0u8; 0x200];
    rom[0xc0..0xc2].copy_from_slice(&0x4770u16.to_le_bytes()); // Thumb: bx lr
    let image = Image::admit(
        std::path::Path::new("rom"),
        ir_image::ImageSource::Gba {
            rom: &rom,
            symbols: None,
        },
        None,
    )?;
    let snapshot = ir_index::trace::Snapshot {
        entry: 0x0800_00c0,
        regs: BTreeMap::from([
            ("$t".to_owned(), "0x1".to_owned()),
            ("sp".to_owned(), "0x03007f00".to_owned()),
            ("lr".to_owned(), "0x080000c5".to_owned()),
        ]),
        memory: Vec::new(),
        note: None,
    };
    let validated = SingleOptions {
        entry: Literal::Number(0x0800_00c1),
        ..Default::default()
    }
    .validate()?;
    let out = single::single_run(
        &image,
        None,
        validated,
        single::RunOptions {
            captured: Some((&snapshot, false)),
            inline: None,
        },
    )?;
    assert_eq!(out["verdict"]["kind"], "Returned", "{out}");
    assert_eq!(
        out["entry"],
        json!([arch_common::registers::gba::THUMB.0, 0x0800_00c0u64]),
        "{out}"
    );
    Ok(())
}
