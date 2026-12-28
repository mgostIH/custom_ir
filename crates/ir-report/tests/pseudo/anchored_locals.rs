use super::*;
use ir_index::overlay::{
    AbiParamAnchor, AnchoredLocal, FrameSlotAnchor, LocalAnchor, MachineOriginAnchor,
    Overlay, OverlayProvenance, Stamped, pc_key,
};
use ir_report::pseudo::render_pseudo_json_to_string;
use serde_json::Value;

fn fixture() -> Fixture {
    Fixture::new("fn @slots() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %arg: bv64 = read_reg[1, bv64]
    %a: bv64 = sub %sp, 16:bv64
    %b: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %a, %arg
    write_mem[bv64, le, align=1] %b, 42:bv64
    %x: bv64 = read_mem[bv64, le, align=1] %a
    %y: bv64 = read_mem[bv64, le, align=1] %b
    %sum: bv64 = xor %x, %y
    ret %sum
}").pc(Site::Inst(BlockId(0), 4), 0x1004)
}

pub(super) fn local(offset: i64, name: &str) -> AnchoredLocal {
    AnchoredLocal {
        body_id: None,
        anchor: LocalAnchor::Frame(FrameSlotAnchor { entry_sp_offset: offset, width_bits: 64, scope_end_offset: None }),
        name: Stamped::new(name.into(), OverlayProvenance::Analyst),
        type_hint: None, enum_ref: None, comment: None,
    }
}

fn param(name: &str) -> AnchoredLocal {
    AnchoredLocal { anchor: LocalAnchor::AbiParam(AbiParamAnchor { reg: "rcx".into() }), ..local(0, name) }
}

pub(super) fn overlay(locals: Vec<AnchoredLocal>) -> Overlay {
    let mut overlay = Overlay::new(DIGEST).unwrap();
    overlay.functions.entry(pc_key(ENTRY.into()).to_string()).or_default().locals = locals;
    overlay
}

fn render(input: &Input<'_>, overlay: Option<&dyn PresentationOverlay>, strict: bool) -> (String, String) {
    let opts = PseudoOptions { strict, ..Default::default() };
    (render_pseudo_to_string(input, &opts, overlay).unwrap(),
        render_pseudo_json_to_string(input, &opts, overlay).unwrap())
}

fn function(json: &str) -> Value {
    serde_json::from_str::<Value>(json).unwrap()["functions"][0].take()
}

#[test]
fn exact_and_remapped_names_reach_accesses_and_parameters_but_not_strict_output() {
    let f = fixture();
    f.with_prepared(MemoryContract::Normal, None, |input| {
        let id = input.functions.body_id(&ENTRY).unwrap();
        let mut hex = String::new();
        for byte in id.digest() { write!(hex, "{byte:02X}").unwrap(); }
        assert_ne!(hex, hex.to_ascii_lowercase());
        let mut exact = local(-16, "saved_input");
        exact.body_id = Some(hex);
        let mut remap = local(-8, "answer");
        remap.body_id = Some("00".repeat(32));
        let param = param("input_word");
        let mut machine = local(0, "never_attached");
        machine.anchor = LocalAnchor::MachineOrigin(MachineOriginAnchor {
            window_pc: 0x1004, window_ctx: 0, local_site: 0, phase: 0, op_ordinal: 0, width_bits: 64,
        });
        let overlay = overlay(vec![exact, remap, param, local(-24, "missing"), machine]);
        let (text, json) = render(input, Some(&overlay), false);
        let doc = function(&json);
        let notes = &doc["overlay"]["local_resolutions"];
        assert_eq!(notes[0]["status"], "exact", "{text}");
        assert_eq!(notes[1]["status"], "remapped");
        assert_eq!(notes[2]["status"], "remapped");
        for i in [3, 4] {
            assert_eq!(notes[i]["status"], "orphaned");
            assert_eq!(notes[i]["reason"], "not-found");
        }
        for expected in ["; exact", "; remapped", "; orphaned (NotFound)", "bv64 saved_input", "bv64 answer", "input_word: bv64"] {
            assert!(text.contains(expected), "{expected}: {text}");
        }
        assert!(!text.contains("local_0") && !text.contains("local_8"), "{text}");
        assert_eq!(text.matches("never_attached").count(), 1);
        let params = doc["params"].as_array().unwrap();
        assert!(params.iter().any(|p| p["reg"] == "rcx" && p["alias"] == "input_word"), "{params:?}");
        let insts: Vec<_> = doc["nodes"].as_array().unwrap().iter()
            .filter(|node| node["kind"] == "statement" && node["block"] == 0).collect();
        for (i, name) in [(4, "saved_input"), (5, "answer"), (6, "saved_input"), (7, "answer")] {
            assert_eq!(insts[i]["access"]["local_name"], name, "{}", insts[i]);
        }
        let default = render(input, None, false);
        assert!(default.0.contains("bv64 local_0") && default.0.contains("bv64 local_8"), "{}", default.0);
        let empty = Overlay::new(DIGEST).unwrap();
        let mut unrelated = Overlay::new(DIGEST).unwrap();
        unrelated.functions.entry(pc_key(CALLEE.into()).to_string()).or_default().locals.push(local(-16, "unused"));
        let blank = render(input, Some(&empty), false);
        assert_eq!(blank.0, default.0);
        assert_eq!(render(input, Some(&unrelated), false), blank);
        assert!(!blank.1.contains("local_resolutions") && !default.1.contains("local_name"));
        assert_eq!(render(input, Some(&overlay), true), render(input, None, true));
    });
}

#[test]
fn missing_body_orphans_only_bound_slots_and_keeps_the_original_displacement_base() {
    let mut bound = local(-8, "wrong_body");
    bound.body_id = Some("aa01".into());
    let overlay = overlay(vec![local(-16, "saved_input"), bound]);
    // The raw function table has the same two frame slots but no BodyId.
    let text = fixture().render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);
    assert!(text.contains("wrong_body body=aa01 [overlay:analyst]; orphaned (MissingBody)"), "{text}");
    assert!(text.contains("bv64 saved_input") && text.contains("bv64 local_8"), "{text}");
    assert!(!text.contains("bv64 wrong_body") && !text.contains("bv64 local_0"), "{text}");
    assert!(text.contains("// local_N: entry rsp-0x10 + hex byte offset N"), "{text}");
}

#[test]
fn implicit_spill_does_not_keep_a_dangling_local_legend() {
    let f = Fixture::new("fn @spill(%value: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %spill: bv64 = sub %sp, 8:bv64
    %slot: bv64 = sub %sp, 16:bv64
    write_mem[bv64, le, align=1] %spill, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    write_mem[bv64, le, align=1] %slot, %value
    %restored: bv64 = read_mem[bv64, le, align=1] %spill
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    write_reg[0, bv64] %value
    indirect_jump 0:bv32, %addr
}");
    let overlay = overlay(vec![local(-16, "payload")]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);
    assert!(text.contains("implicit for: rbx") && text.contains("bv64 payload"), "{text}");
    assert!(!text.contains("local_N:") && !text.contains("local_8"), "{text}");
}

#[test]
fn abi_and_frame_claims_cannot_share_a_name() {
    fixture().with_prepared(MemoryContract::Normal, None, |input| {
        let overlay = overlay(vec![param("shared"), local(-8, "shared")]);
        let (text, json) = render(input, Some(&overlay), false);
        let doc = function(&json);
        let notes = doc["overlay"]["local_resolutions"].as_array().unwrap();
        assert_eq!(notes.len(), 2);
        assert!(notes.iter().all(|n| n["reason"] == "name-collision"), "{notes:?}");
        assert!(text.contains("entry_rcx: bv64") && text.contains("bv64 local_8"), "{text}");
    });
}

#[test]
fn synthesized_loop_control_cannot_be_shadowed_by_an_anchor_or_parameter_alias() {
    let f = Fixture::new("fn @count() -> bv64 {
entry:
    %initial: bv64 = read_reg[1, bv64]
    jump head(%initial)
head(%i: bv64):
    %next: bv64 = sub %i, 1:bv64
    %more: bv1 = ne %next, 0:bv64
    br_if %more, head(%next), done(%i)
done(%last: bv64):
    ret %last
}");
    f.with_prepared(MemoryContract::Normal, None, |input| {
        let bound = overlay(vec![param("bb1")]);
        let (text, json) = render(input, Some(&bound), false);
        let doc = function(&json);
        let note = &doc["overlay"]["local_resolutions"][0];
        assert_eq!(note["status"], "orphaned", "{text}");
        assert_eq!(note["reason"], "reserved-name");
        assert!(text.contains("orphaned (ReservedName)") && text.contains("entry_rcx: bv64"), "{text}");
        assert!(text.contains("loop {") && text.contains("continue bb1("), "{text}");
        assert_eq!(render(input, Some(&bound), true), render(input, None, true));

        let mut alias = overlay(Vec::new());
        alias.functions.get_mut(&pc_key(ENTRY.into()).to_string()).unwrap()
            .param_names.insert("rcx".into(), Stamped::new("bb1".into(), OverlayProvenance::Analyst));
        let (text, json) = render(input, Some(&alias), false);
        assert!(text.contains("entry_rcx: bv64") && !text.contains("bb1: bv64"), "{text}");
        assert!(function(&json)["params"][0]["alias"].is_null());
        let distinct = overlay(vec![param("bb1x")]);
        assert!(render(input, Some(&distinct), false).0.contains("bb1x: bv64"));
    });
}

#[test]
fn ambiguous_names_and_storage_claims_never_bind_by_input_order() {
    fixture().with_prepared(MemoryContract::Normal, None, |input| {
        let mut competing = local(-16, "stale");
        competing.body_id = Some("ab".repeat(32));
        for (locals, reason) in [
            (vec![local(-16, "duplicate"), local(-8, "duplicate")], "name-collision"),
            (vec![competing, local(-16, "other")], "name-collision"),
            (vec![local(-8, "arg_label")], "name-collision"),
            (vec![param("alternate_rcx")], "name-collision"),
            (vec![local(-8, "_Atomic"), local(-16, "nullptr")], "reserved-name"),
            (vec![local(-8, "_Complex"), local(-16, "_Noreturn")], "reserved-name"),
            (vec![local(-8, "_BitInt"), local(-16, "typeof_unqual")], "reserved-name"),
            (vec![local(-8, "_Imaginary"), local(-16, "_Decimal32")], "reserved-name"),
            (vec![local(-8, "_Decimal64"), local(-16, "_Decimal128")], "reserved-name"),
            (vec![local(-8, "entry_rcx"), local(-16, "rbx")], "reserved-name"),
            (vec![local(-8, "if"), local(-16, "local_8")], "reserved-name"),
            (vec![local(-8, "not-valid"), local(-16, "xs::name")], "invalid-identifier"),
        ] {
            let mut overlay = overlay(locals);
            overlay.functions.get_mut(&pc_key(ENTRY.into()).to_string()).unwrap()
                .param_names.insert("rcx".into(), Stamped::new("arg_label".into(), OverlayProvenance::Analyst));
            let (text, json) = render(input, Some(&overlay), false);
            let doc = function(&json);
            let notes = doc["overlay"]["local_resolutions"].as_array().unwrap();
            assert!(!notes.is_empty() && notes.iter().all(|n| n["status"] == "orphaned" && n["reason"] == reason),
                "{reason}: {notes:?}\n{text}");
            assert!(text.contains("bv64 local_0") && text.contains("bv64 local_8") && text.contains("arg_label: bv64"), "{text}");
            assert!(!json.contains("\"local_name\""));
        }
    });
}

#[test]
fn overlapping_extents_and_distinct_webs_are_not_one_variable() {
    for offset in [8, 12] {
        let f = Fixture::new(&format!("fn @reuse() -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %a: bv64 = sub %sp, 8:bv64
    %b: bv64 = sub %sp, {offset}:bv64
    write_mem[bv64, le, align=1] %a, 11:bv64
    %x: bv64 = read_mem[bv64, le, align=1] %a
    write_mem[bv64, le, align=1] %b, 42:bv64
    %y: bv64 = read_mem[bv64, le, align=1] %b
    %sum: bv64 = add %x, %y
    ret %sum
}}"));
        let overlay = overlay(vec![local(-8, "single_var")]);
        f.with_prepared(MemoryContract::Normal, None, |input| {
            let (text, json) = render(input, Some(&overlay), false);
            assert_eq!(function(&json)["overlay"]["local_resolutions"][0]["reason"], "overlapping-lifetime", "{text}");
            assert_eq!(text.matches("single_var").count(), 1, "{text}");
            assert!(text.contains("orphaned (OverlappingLifetime)"), "{text}");
            assert!(text.contains(if offset == 8 { "bv64 local_0" } else { "*(bv64*)" }), "{text}");
        });
    }
}
