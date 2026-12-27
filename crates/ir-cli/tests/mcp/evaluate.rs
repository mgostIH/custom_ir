use std::fs;

use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, assert_tool_bytes, binary, cli_output, output, path_text};

#[test]
fn compare_inline_matches_cli_bytes_and_refuses_paths_and_retired_fields() {
    let dir = TempDir::new();
    let left = dir.join("a.ir");
    let right = dir.join("b.ir");
    let a = "fn @f(%x:bv8) -> bv8 { entry:\n %y:bv8 = and %x, 7:bv8\n ret %y\n}";
    let b = a.replace("7:bv8", "15:bv8");
    fs::write(&left, a).expect("left");
    let mut mcp = Client::start(&[]);
    for (rhs, flag, value, option, status, verdict) in [
        (a, "--observe", "events", "observe", 0, "Equivalent"),
        (&b, "--observe", "return", "observe", 1, "Divergent"),
        (&b, "--assert", "return:%y<=7", "assert", 1, "RightFailed"),
        (a, "--assert", "return:%y<=7", "assert", 0, "Agreement"),
        (a, "--bounds", "return:%y", "bounds", 0, "Agreement"),
        (&b, "--bounds", "return:%y", "bounds", 1, "DifferentBounds"),
        (a, "--assert", "return:%missing", "assert", 2, "Unknown"),
    ] {
        fs::write(&right, rhs).expect("right");
        for format in ["json", "text"] {
            let cli = binary().args(["compare", "--left-ir", path_text(&left), "--right-ir", path_text(&right),
                flag, value, "--format", format]).output().expect("CLI");
            assert_eq!(cli.status.code(), Some(status), "{cli:?}");
            let tool = mcp.tool("compare", json!({"left_ir": a, "right_ir": rhs, "options": {(option): value, "format": format}}), false);
            assert_tool_bytes(&tool, std::str::from_utf8(&cli.stdout).expect("CLI output"));
            if format == "json" {
                let report: Value = serde_json::from_slice(&cli.stdout).expect("comparison");
                assert_eq!(report["verdict"], verdict, "{report}");
            }
        }
    }
    let rolled = "fn @rolled() -> bv32 {
entry:
  %x:bv32 = read_reg[1, bv32]
  jump header(0:bv32, %x)
header(%i:bv32, %v:bv32):
  %more:bv1 = ult %i, 8:bv32
  br_if %more, next, done
next:
  %new:bv32 = add %v, 3:bv32
  %j:bv32 = add %i, 1:bv32
  jump header(%j, %new)
done:
  ret %v
}";
    let flat = "fn @flat() -> bv32 {
entry:
  %x:bv32 = read_reg[1, bv32]
  %byte:bv32 = and %x, 255:bv32
  %y:bv32 = add %byte, 24:bv32
  ret %y
}";
    let loop_res = mcp.tool("compare", json!({"left_ir": rolled, "right_ir": flat, "zero_extend": ["reg1:8"], "format": "json"}), false);
    assert_eq!(serde_json::from_str::<Value>(output(&loop_res)).expect("loop")["verdict"], "Equivalent");

    let vector = |width, lane| format!("fn @map(%x:bv{width}) -> bv{width} {{\nentry:\n  %v:bv{width} = lane_map[bv{lane}, xor] %x, 0:bv{width}\n  ret %v\n}}");
    let ok_vec = mcp.tool("compare", json!({"left_ir": vector(1024, 4), "right_ir": "fn @id(%x:bv1024) -> bv1024 {\nentry:\n  ret %x\n}", "format": "json"}), false);
    assert_eq!(serde_json::from_str::<Value>(output(&ok_vec)).expect("vec")["verdict"], "Equivalent");

    let scan = "fn @scan(%skip:bv1) -> bv8 {
entry:
  br_if %skip, exit(2:bv8), header(0:bv8)
header(%i:bv8):
  %more:bv1 = ult %i, 8:bv8
  br_if %more, next, exit(%i)
next:
  %new:bv8 = add %i, 1:bv8
  jump header(%new)
exit(%ret:bv8):
  ret %ret
}";
    let enc = mcp.tool("compare", json!({"left_ir": scan, "right_ir": scan.replace("8:bv8", "9:bv8"), "options": {"bounds": "exit:%ret", "format": "json"}}), false);
    assert!(output(&enc).contains("DifferentOuterBounds") && output(&enc).contains("inductive_projection"), "{}", output(&enc));

    for bad in [
        json!({"left_ir": a, "right_ir": a, "format": "json", "options": {"format": "text"}}),
        json!({"left_ir": a, "right_ir": a, "path": left}),
        json!({"left_ir": path_text(&left), "right_ir": a}),
        json!({"left_ir": a, "right_ir": a, "left": {"symbol": "f"}}),
        json!({"left_ir": a, "right_ir": a, "axioms": "x.json"}),
        json!({"left_ir": a, "right_ir": a, "options": {"max_blocks": 257}}),
        json!({"left_ir": a, "right_ir": "x".repeat(262145)}),
        json!({"left_ir": vector(1025, 5), "right_ir": vector(1024, 4)}),
        json!({}),
    ] {
        assert_eq!(mcp.request("tools/call", json!({"name": "compare", "arguments": bad}))["error"]["code"], -32602, "{bad}");
    }
    let no_img = mcp.tool("compare", json!({"left": {"symbol": "a"}, "right": {"symbol": "b"}}), true);
    assert!(output(&no_img).contains("no guest image was bound at MCP startup"), "{no_img}");
    mcp.finish();
}

#[test]
fn compare_bound_matches_cli_and_rejects_retired_options() {
    let dir = TempDir::new();
    let elf_path = dir.join("cmp.elf");
    fs::write(&elf_path, eval_elf::image()).expect("ELF fixture");
    let elf = path_text(&elf_path);
    let mut mcp = Client::start(&["--elf", elf]);
    let cli_cmp = cli_output(&["proof", "compare", "--left-elf", elf, "--left-symbol", "masked_result",
        "--right-elf", elf, "--right-symbol", "masked_result", "--format", "json"]);
    let mcp_cmp = mcp.tool("compare", json!({"left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}}), false);
    assert_tool_bytes(&mcp_cmp, &cli_cmp);
    for bad in [
        json!({"left": {"elf": elf, "symbol": "masked_result"}, "right": {"symbol": "masked_result"}}),
        json!({"left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}, "options": {"axioms": elf}}),
        json!({"left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}, "options": {"ram": ["0x100000:4"]}}),
        json!({"left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}, "options": {"init_reg": ["rdi:0"]}}),
    ] {
        assert_eq!(mcp.request("tools/call", json!({"name": "compare", "arguments": bad}))["error"]["code"], -32602, "{bad}");
    }
    for text_req in [
        json!({"left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}, "options": {"format": "text"}}),
        json!({"revision_id": "base", "left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}, "options": {"format": "text"}}),
    ] {
        let reply = mcp.request("tools/call", json!({"name": "compare", "arguments": text_req}));
        assert_eq!(reply["error"]["code"], -32602, "{reply}");
        assert!(reply["error"]["message"].as_str().is_some_and(|s| s.contains("bound compare emits JSON only")), "{reply}");
    }
    mcp.finish();
}

#[test]
fn eval_accepts_bounded_inline_memory_hex_and_uses_startup_image_and_index() {
    let dir = TempDir::new();
    let rom = dir.join("seed.gba");
    let rom_s = path_text(&rom);
    let mut gba = vec![0; 0x100];
    gba.extend([0x08, 0x68, 0x01, 0x30, 0x08, 0x60, 0x70, 0x47]);
    fs::write(rom_s, gba).expect("seeded cartridge");
    let mut client = Client::start(&["--real", rom_s]);
    let entry = "0x08000101";
    let cli = cli_output(&["eval", "--real", rom_s, "--entry", entry, "--format", "json",
        "--reg", "r1=0x02000000", "--inspect-mem", "r1:4", "--mem", "02000000=29000000"]);
    let req = |memory: Value| json!({"entry": entry, "regs": {"r1": "0x02000000"}, "inspect_mem": ["r1:4"], "memory": memory});
    let body = client.tool("eval", req(json!(["02000000=29000000"])), false);
    assert_tool_bytes(&body, &cli);
    let parsed: Value = serde_json::from_str(output(&body)).expect("seeded eval");
    assert_eq!(parsed["final_regs"]["r0"], "0x2a");
    assert_eq!(parsed["inspected_memory"][0]["preview"]["hex"], "2a000000");

    // MAX_EVAL_LINE accepts up to 1 MiB of valid memory hex for `eval`, rejecting invalid oversized lines.
    let oversized_bad = format!("02000000={}", "zz".repeat(1 << 19));
    client.send(&json!({"jsonrpc": "2.0", "id": 123, "method": "tools/call", "params": {
        "name": "eval", "arguments": req(json!([oversized_bad]))
    }}));
    let fail = client.receive();
    assert_eq!(fail["error"]["code"], -32700, "{fail}");
    let full = format!("02000000={}", "00".repeat(1 << 20));
    let max_body = client.tool("eval", req(json!([full])), false);
    let max_doc: Value = serde_json::from_str(output(&max_body)).expect("max mem eval");
    assert_eq!(max_doc["inputs"]["memory"][0]["size"], 1 << 20);
    assert_eq!(max_doc["final_regs"]["r0"], "0x1");

    for (regions, reason) in [
        (json!(["08000100=aa"]), "executable code"),
        (json!(["1000=aa", "1000=aa"]), "overlapping"),
        (json!(["1000=aabb", "0x1001=ff"]), "overlapping"),
    ] {
        let failure = client.tool("eval", req(regions), true);
        assert!(output(&failure).contains(reason), "{failure}");
    }
    let invalid_memory = |client: &mut Client, regions: Value, reason: &str| {
        let response = client.request("tools/call", json!({"name": "eval", "arguments": req(regions)}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
        assert!(response["error"]["message"].as_str().is_some_and(|m| m.contains(reason)), "{response}");
    };
    for (regions, reason) in [
        (json!(["file.bin"]), "ADDR=HEX"),
        (json!(["1000="]), "nonempty"),
        (json!(["0x+10=ff"]), "hexadecimal guest address"),
        (json!(["1000=aa1"]), "byte pairs"),
        (json!(["1000=zz"]), "byte pairs"),
    ] {
        invalid_memory(&mut client, regions, reason);
    }
    for regions in [json!(null), json!({"path": rom_s}), json!([{"path": rom_s}]), json!(vec!["1000=aa"; 257])] {
        let response = client.request("tools/call", json!({"name": "eval", "arguments": req(regions)}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    invalid_memory(&mut client, json!([full, "03000000=00"]), "1 MiB");
    client.finish();

    // Bound image + index metadata + byte cap truncation.
    let elf = dir.join("evaluate.elf");
    let index = dir.join("evaluate.index");
    let (elf_s, idx_s) = (path_text(&elf), path_text(&index));
    let mut image = eval_elf::image();
    fs::write(&elf, &image).expect("ELF fixture");
    eval_elf::build_index(elf_s, idx_s);
    let eval_req = json!({"entry": "decrypt", "regs": {"rdi": eval_elf::RODATA, "rsi": 6, "rdx": "0x5a"},
        "buffers": {"rcx": 6}, "inspect_mem": ["rcx:6"]});
    let mut limited = Client::start(&["--elf", elf_s, "--index", idx_s, "--max-output-bytes", "125"]);
    let prefix = limited.tool("eval", eval_req.clone(), false);
    assert_eq!(prefix["truncated"], true);
    assert_eq!(output(&prefix).len(), 125);
    limited.finish();

    let mut bound = Client::start(&["--elf", elf_s, "--index", idx_s]);
    bound.initialize("2025-11-25");
    let last = image.len() - 1;
    image[last] ^= 1;
    fs::write(&elf, image).expect("replace backing image");
    let resp = bound.tool("eval", eval_req, false);
    let doc: Value = serde_json::from_str(output(&resp)).expect("eval json");
    assert_eq!(doc["verdict"]["kind"], "Returned", "{doc}");
    assert_eq!(doc["image_sha1"], resp["metadata"]["sha1"]);
    assert_eq!(doc["buffers"]["rcx"]["preview"]["hex"], "416c70686100");
    bound.finish();
}
