use std::{
    fs::{self, File},
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};

use ir_analysis::Pc;
use ir_index::{PublishedSummary, Header, Index};
use serde_json::{Value, json};

use super::eval_elf;

pub(super) const MBA: &str = "fn @workbench(%a: bv32, %7: bv32) -> bv32 {
entry:
    %x: bv32 = xor %a, %7
    %y: bv32 = and %a, %7
    %twice: bv32 = mul 2:bv32, %y
    %sum: bv32 = add %x, %twice
    %succ: bv32 = add %a, 1:bv32
    %product: bv32 = mul %a, %succ
    %low: bv32 = and %product, 1:bv32
    %odd: bv1 = ne %low, 0:bv32
    br_if %odd, dead, good
dead:
    ret 99:bv32
good:
    ret %sum
}";

pub(super) fn binary() -> Command { Command::new(env!("CARGO_BIN_EXE_custom-ir")) }

pub(super) struct TempDir(pub(super) PathBuf);

impl TempDir {
    pub(super) fn new() -> Self {
        let parent = std::env::temp_dir();
        for n in 0.. {
            let path = parent.join(format!("custom-ir-mcp-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => panic!("temporary directory: {e}"),
            }
        }
        unreachable!()
    }

    pub(super) fn join(&self, name: &str) -> PathBuf { self.0.join(name) }
}

impl Drop for TempDir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

pub(super) struct Client {
    child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
}

impl Client {
    pub(super) fn start(args: &[&str]) -> Self {
        let mut child = binary().arg("mcp").args(args).stdin(Stdio::piped()).stdout(Stdio::piped())
            .spawn().expect("spawn custom-ir mcp");
        let input = child.stdin.take();
        let output = BufReader::new(child.stdout.take().expect("stdout"));
        Self { child, input, output }
    }

    pub(super) fn raw(&mut self, line: &[u8]) {
        let input = self.input.as_mut().expect("stdin");
        input.write_all(line).expect("send line");
        input.write_all(b"\n").expect("end line");
    }

    pub(super) fn send(&mut self, value: &Value) { self.raw(value.to_string().as_bytes()); }

    pub(super) fn receive(&mut self) -> Value {
        let mut line = String::new();
        assert_ne!(self.output.read_line(&mut line).expect("read response"), 0, "unexpected EOF");
        let response: Value = serde_json::from_str(&line).expect("JSON-RPC response");
        assert_eq!(response["jsonrpc"], "2.0");
        response
    }

    pub(super) fn request(&mut self, method: &str, params: Value) -> Value {
        self.send(&json!({"jsonrpc":"2.0", "id":"request", "method":method, "params":params}));
        let response = self.receive();
        assert_eq!(response["id"], "request");
        response
    }

    pub(super) fn tool(&mut self, name: &str, arguments: Value, is_error: bool) -> Value {
        let response = self.request("tools/call", json!({"name":name, "arguments":arguments}));
        let result = &response["result"];
        assert_eq!(result["isError"], is_error, "{response}");
        let block = &result["content"][0];
        assert_eq!(block["type"], "text");
        serde_json::from_str(block["text"].as_str().expect("tool text")).expect("JSON tool payload")
    }

    pub(super) fn initialize(&mut self, version: &str) -> Value {
        let mut initialized = self.request("initialize", json!({
            "protocolVersion":version, "capabilities":{}, "clientInfo":{"name":"test", "version":"1"}
        }));
        assert_eq!(initialized["result"]["protocolVersion"], version);
        assert_eq!(initialized["result"]["serverInfo"], json!({"name":"custom-ir", "version":env!("CARGO_PKG_VERSION")}));
        assert_eq!(initialized["result"]["capabilities"], json!({"tools":{}}));
        self.send(&json!({"jsonrpc":"2.0", "method":"notifications/initialized"}));
        initialized["result"]["_meta"]["custom-ir/index"].take()
    }

    pub(super) fn finish(mut self) {
        drop(self.input.take());
        let mut extra = String::new();
        assert_eq!(self.output.read_line(&mut extra).expect("EOF"), 0, "unexpected response: {extra}");
        assert!(self.child.wait().expect("wait for MCP server").success());
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

pub(super) fn path_text(path: &Path) -> &str { path.to_str().expect("UTF-8 path") }

pub(super) fn output(body: &Value) -> &str { body["output"].as_str().expect("query output") }

pub(super) fn symbol_index(path: &Path, image: char, names: &[&str]) -> Header {
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(&image.to_string().repeat(40), "x86", "sysv", Default::default()),
            contracts: vec!["test index contract".into()],
        },
        functions: names.iter().enumerate().map(|(i, name)| {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000 * (i as u64 + 1));
            fixture.edit_identity().name = (*name).into();
            fixture.edit_identity().blocks = 1;
            fixture
        }).collect(),
        ..Default::default()
    };
    index.write(File::create(path).expect("fixture file")).expect("write fixture index");
    index.header
}

pub(super) fn cli_output(args: &[&str]) -> String {
    let cli = eval_elf::invoke(args);
    assert!(cli.status.success(), "{args:?}: {}", String::from_utf8_lossy(&cli.stderr));
    String::from_utf8(cli.stdout).expect("CLI UTF-8")
}

pub(super) fn assert_tool_bytes(tool: &Value, cli: &str) {
    assert_eq!(tool["truncated"], false);
    assert_eq!(tool["original_bytes"], cli.len());
    assert_eq!(output(tool), cli);
}

pub(super) fn boot_payload(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}
