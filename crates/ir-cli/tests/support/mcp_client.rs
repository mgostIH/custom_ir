//! Unified bounded-timeout MCP stdio test client shared across integration tests.
//! Guarantees bounded line reads and child termination on drop.
use std::{
    io::{BufRead, BufReader, Write},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

use serde_json::{Value, json};

pub const DEFAULT_READ_TIMEOUT: Duration = Duration::from_secs(30);
pub const DEFAULT_WAIT_TIMEOUT: Duration = Duration::from_secs(3);

pub struct McpClient {
    pub child: Child,
    input: Option<ChildStdin>,
    lines: mpsc::Receiver<Result<String, String>>,
    next_id: u64,
    read_timeout: Duration,
    finished: bool,
}

impl McpClient {
    #[allow(dead_code)]
    pub fn start(args: &[&str]) -> Self {
        Self::start_with_bin(env!("CARGO_BIN_EXE_custom-ir"), args, false)
    }

    #[allow(dead_code)]
    pub fn start_initialized(bin: &str, args: &[&str]) -> Self {
        let mut client = Self::start_with_bin(bin, args, true);
        let _ = client.request(
            "initialize",
            json!({
                "protocolVersion": "2025-11-25",
                "capabilities": {},
                "clientInfo": {"name": "custom-ir-test", "version": "1.0"}
            }),
        );
        client
    }

    pub fn start_with_bin(bin: &str, args: &[&str], pipe_stderr: bool) -> Self {
        let mut cmd = Command::new(bin);
        cmd.arg("mcp")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(if pipe_stderr { Stdio::piped() } else { Stdio::null() });
        let mut child = cmd.spawn().expect("spawn custom-ir mcp");
        let input = child.stdin.take();
        let stdout: ChildStdout = child.stdout.take().expect("mcp stdout");
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            loop {
                let mut line = String::new();
                match reader.read_line(&mut line) {
                    Ok(0) => break,
                    Ok(_) => {
                        if tx.send(Ok(line)).is_err() {
                            break;
                        }
                    }
                    Err(err) => {
                        let _ = tx.send(Err(err.to_string()));
                        break;
                    }
                }
            }
        });
        Self {
            child,
            input,
            lines: rx,
            next_id: 1,
            read_timeout: DEFAULT_READ_TIMEOUT,
            finished: false,
        }
    }

    #[allow(dead_code)]
    pub fn with_timeout(mut self, timeout: Duration) -> Self {
        self.read_timeout = timeout;
        self
    }

    pub fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let msg = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params
        });
        let input = self.input.as_mut().expect("mcp stdin open");
        writeln!(input, "{msg}").expect("write mcp request");
        input.flush().expect("flush mcp request");
        let line = match self.lines.recv_timeout(self.read_timeout) {
            Ok(Ok(line)) => line,
            Ok(Err(err)) => panic!("mcp stdout read error during {method}: {err}"),
            Err(mpsc::RecvTimeoutError::Timeout) => {
                panic!("mcp timed out after {:?} waiting for {method}", self.read_timeout);
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                let mut stderr = String::new();
                if let Some(mut se) = self.child.stderr.take() {
                    let _ = std::io::Read::read_to_string(&mut se, &mut stderr);
                }
                panic!("mcp closed stdout unexpectedly during {method}; stderr={stderr}");
            }
        };
        let resp: Value = serde_json::from_str(&line).expect("parse mcp json-rpc response");
        assert_eq!(resp["id"], id, "mcp response id mismatch for {method}: {resp}");
        resp
    }

    #[allow(dead_code)]
    pub fn tool_raw(&mut self, name: &str, arguments: Value) -> Value {
        self.request("tools/call", json!({"name": name, "arguments": arguments}))
    }

    #[allow(dead_code)]
    pub fn tool(&mut self, name: &str, arguments: Value, expect_err: bool) -> Value {
        let resp = self.tool_raw(name, arguments);
        assert_eq!(resp["result"]["isError"], expect_err, "{name}: {resp}");
        serde_json::from_str(resp["result"]["content"][0]["text"].as_str().expect("text"))
            .expect("payload envelope")
    }

    #[allow(dead_code)]
    pub fn tool_json(&mut self, name: &str, arguments: Value) -> Value {
        let env = self.tool(name, arguments, false);
        serde_json::from_str(
            env["output"]
                .as_str()
                .unwrap_or_else(|| panic!("{name}: missing output string: {env}")),
        )
        .unwrap_or_else(|e| panic!("{name}: invalid JSON output ({e}): {env}"))
    }

    #[allow(dead_code)]
    pub fn finish(mut self) {
        self.finished = true;
        drop(self.input.take());
        let deadline = Instant::now() + DEFAULT_WAIT_TIMEOUT;
        while Instant::now() < deadline {
            if let Some(status) = self.child.try_wait().expect("try_wait mcp") {
                assert!(status.success(), "mcp exited with {status}");
                return;
            }
            thread::sleep(Duration::from_millis(20));
        }
        let _ = self.child.kill();
        let status = self.child.wait().expect("wait killed mcp");
        panic!("mcp did not exit within {:?} after stdin EOF (status={status})", DEFAULT_WAIT_TIMEOUT);
    }
}

impl Drop for McpClient {
    fn drop(&mut self) {
        if !self.finished {
            drop(self.input.take());
            let deadline = Instant::now() + DEFAULT_WAIT_TIMEOUT;
            while Instant::now() < deadline {
                if self.child.try_wait().ok().flatten().is_some() {
                    return;
                }
                thread::sleep(Duration::from_millis(20));
            }
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}
