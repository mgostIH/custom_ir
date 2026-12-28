//! Bounded, pure-Rust GDB Remote Serial Protocol (RSP) TCP client.
use std::{
    io::{self, BufRead, BufReader, Read, Write},
    net::{TcpStream, ToSocketAddrs},
    time::{Duration, Instant},
};

pub const MAX_PACKET_BYTES: usize = 1 << 20;
pub const DEFAULT_PACKET_SIZE: usize = 1024;
pub const MAX_MEMORY_CHUNK: usize = 16 * 1024;
pub const MAX_XFER_BYTES: usize = 256 * 1024;
pub const MAX_XFER_CHUNKS: usize = 1024;
const MAX_RETRIES: usize = 4;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StubFeatures {
    pub packet_size: usize,
    pub no_ack: bool,
    pub vcont_step: bool,
    pub vcont_cont: bool,
    pub vcont_step_tid: bool,
    pub vcont_cont_tid: bool,
    pub has_target_xml: bool,
    pub has_libraries: bool,
    pub has_libraries_svr4: bool,
    pub has_auxv: bool,
    pub has_memory_map: bool,
    pub swbreak: bool,
    pub hwbreak: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StopReply {
    Signal {
        signal: u8,
        thread: Option<String>,
        reason: Option<String>,
        watch_addr: Option<u64>,
    },
    Exited(i32),
    Terminated(u8),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BpError {
    /// Stub answered empty (`""`) or `E..` refusing this breakpoint/watchpoint.
    Refused(String),
    /// Transport/framing failure; stream may be desynchronized.
    Transport(String),
}

impl std::fmt::Display for BpError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Refused(s) | Self::Transport(s) => f.write_str(s),
        }
    }
}

enum RecvError {
    Timeout,
    Fatal(String),
}

pub struct RspClient {
    reader: BufReader<TcpStream>,
    writer: TcpStream,
    no_ack: bool,
    desynced: bool,
    io_deadline: Option<Instant>,
    pub current_thread: Option<String>,
    pub features: StubFeatures,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Offsets {
    Reloc { text: Option<u64>, data: Option<u64> },
    TextSeg { text_seg: u64, data: Option<u64> },
}

/// Validate a GDB RSP thread identifier against the hex or `p<pid>.<tid>` grammar,
/// rejecting framing delimiters (`$`, `#`, `;`, `:`, `,`, `*`, `}`, whitespace, etc.).
pub fn is_valid_rsp_thread_id(tid: &str) -> bool {
    if ir_protocol::validate_thread_id(tid).is_err() {
        return false;
    }
    if let Some(rest) = tid.strip_prefix('p') {
        let mut parts = rest.split('.');
        match (parts.next(), parts.next(), parts.next()) {
            (Some(pid), Some(sub), None) => {
                !pid.is_empty()
                    && pid.bytes().all(|b| b.is_ascii_hexdigit())
                    && !sub.is_empty()
                    && sub.bytes().all(|b| b.is_ascii_hexdigit())
            }
            (Some(pid), None, None) => !pid.is_empty() && pid.bytes().all(|b| b.is_ascii_hexdigit()),
            _ => false,
        }
    } else {
        !tid.is_empty() && tid.bytes().all(|b| b.is_ascii_hexdigit())
    }
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

/// Expand GDB RSP run-length encoding (`<byte>*<count>`, where count = next - 29).
/// Rejects invalid repeat prefixes/counts and enforces `MAX_PACKET_BYTES`.
pub fn expand_rle(data: &[u8]) -> Result<Vec<u8>, String> {
    if !data.contains(&b'*') {
        return Ok(data.to_vec());
    }
    let mut out = Vec::with_capacity(data.len());
    let mut i = 0;
    while i < data.len() {
        if data[i] == b'*' {
            let prev = *out.last().ok_or("RSP RLE '*' at start of packet")?;
            let count_byte = *data.get(i + 1).ok_or("truncated RSP RLE sequence")?;
            if !(32..=126).contains(&count_byte) || count_byte == b'#' || count_byte == b'$' {
                return Err(format!("invalid RSP RLE repeat byte {count_byte:#04x}"));
            }
            let repeat = usize::from(count_byte - 29);
            if out.len() + repeat > MAX_PACKET_BYTES {
                return Err("expanded RSP RLE packet exceeds maximum size".into());
            }
            out.resize(out.len() + repeat, prev);
            i += 2;
        } else {
            if out.len() >= MAX_PACKET_BYTES {
                return Err("expanded RSP RLE packet exceeds maximum size".into());
            }
            out.push(data[i]);
            i += 1;
        }
    }
    Ok(out)
}

/// Decode a `g` register-packet reply, preserving unavailable (`xx`) byte slots as `None`.
pub fn decode_reg_slots(text: &str) -> Result<Vec<Option<u8>>, String> {
    if !text.len().is_multiple_of(2) {
        return Err("odd-length RSP register hex payload".into());
    }
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        if matches!(pair, [b'x', b'x'] | [b'X', b'X']) {
            out.push(None);
        } else {
            let hi = hex_nibble(pair[0])?;
            let lo = hex_nibble(pair[1])?;
            out.push(Some((hi << 4) | lo));
        }
    }
    Ok(out)
}

pub fn hex_decode(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) {
        return Err("odd-length RSP hex payload".into());
    }
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex digit {:?}", b as char)),
    }
}

pub fn checksum(payload: &[u8]) -> u8 {
    payload.iter().fold(0u8, |acc, &b| acc.wrapping_add(b))
}

pub fn escape_binary(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    for &b in data {
        if matches!(b, b'#' | b'$' | b'}' | b'*') {
            out.push(b'}');
            out.push(b ^ 0x20);
        } else {
            out.push(b);
        }
    }
    out
}

pub fn unescape_binary(data: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(data.len());
    let mut i = 0;
    while i < data.len() {
        if data[i] == b'}' {
            let next = *data.get(i + 1).ok_or("truncated RSP escape sequence")?;
            out.push(next ^ 0x20);
            i += 2;
        } else {
            out.push(data[i]);
            i += 1;
        }
    }
    Ok(out)
}

pub fn frame_packet(payload: &[u8]) -> Vec<u8> {
    let sum = checksum(payload);
    let mut buf = Vec::with_capacity(payload.len() + 4);
    buf.push(b'$');
    buf.extend_from_slice(payload);
    buf.push(b'#');
    const HEX: &[u8; 16] = b"0123456789abcdef";
    buf.push(HEX[(sum >> 4) as usize]);
    buf.push(HEX[(sum & 0xf) as usize]);
    buf
}

fn parse_error_reply(text: &str) -> Option<String> {
    let rest = text.strip_prefix('E')?;
    if rest.is_empty() {
        return None;
    }
    if rest.starts_with('.') {
        return Some(format!("stub error: {rest}"));
    }
    if rest.bytes().all(|b| b.is_ascii_hexdigit()) && rest.len() <= 4 {
        return Some(format!("stub error code E{rest}"));
    }
    None
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReadMemError {
    /// The stub answered synchronously with an RSP error reply (`E..`).
    StubError(String),
    /// Transport timeout, EOF, or malformed framing; stream sync may be lost.
    Transport(String),
}

impl std::fmt::Display for ReadMemError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::StubError(s) | Self::Transport(s) => f.write_str(s),
        }
    }
}

impl RspClient {
    pub fn connect(addr: &str, timeout: Duration) -> Result<Self, String> {
        let addrs: Vec<_> = addr
            .to_socket_addrs()
            .map_err(|e| format!("invalid GDB endpoint {addr:?}: {e}"))?
            .collect();
        if addrs.is_empty() {
            return Err(format!("GDB endpoint {addr:?} resolved to no address"));
        }
        let mut last_err = String::new();
        let mut connected = None;
        for sock_addr in addrs {
            match TcpStream::connect_timeout(&sock_addr, timeout) {
                Ok(s) => {
                    connected = Some(s);
                    break;
                }
                Err(e) => last_err = e.to_string(),
            }
        }
        let stream = connected
            .ok_or_else(|| format!("connecting to GDB stub {addr}: {last_err}"))?;
        stream
            .set_nodelay(true)
            .map_err(|e| format!("set_nodelay failed: {e}"))?;
        stream
            .set_read_timeout(Some(timeout))
            .map_err(|e| format!("set_read_timeout failed: {e}"))?;
        stream
            .set_write_timeout(Some(timeout))
            .map_err(|e| format!("set_write_timeout failed: {e}"))?;
        let writer = stream
            .try_clone()
            .map_err(|e| format!("cloning TCP stream failed: {e}"))?;
        let mut client = Self {
            reader: BufReader::new(stream),
            writer,
            no_ack: false,
            desynced: false,
            io_deadline: None,
            current_thread: None,
            features: StubFeatures {
                packet_size: DEFAULT_PACKET_SIZE,
                ..StubFeatures::default()
            },
        };
        client.negotiate()?;
        Ok(client)
    }

    pub fn from_stream(stream: TcpStream, timeout: Duration) -> Result<Self, String> {
        let _ = stream.set_nodelay(true);
        stream
            .set_read_timeout(Some(timeout))
            .map_err(|e| format!("set_read_timeout failed: {e}"))?;
        stream
            .set_write_timeout(Some(timeout))
            .map_err(|e| format!("set_write_timeout failed: {e}"))?;
        let writer = stream
            .try_clone()
            .map_err(|e| format!("cloning TCP stream failed: {e}"))?;
        let mut client = Self {
            reader: BufReader::new(stream),
            writer,
            no_ack: false,
            desynced: false,
            io_deadline: None,
            current_thread: None,
            features: StubFeatures {
                packet_size: DEFAULT_PACKET_SIZE,
                ..StubFeatures::default()
            },
        };
        client.negotiate()?;
        Ok(client)
    }

    fn negotiate(&mut self) -> Result<(), String> {
        // Advertise stop-reply formats we can parse (including hwbreak+ so mGBA
        // emits structured T05 replies instead of S05k).
        let reply = self.query("qSupported:swbreak+;hwbreak+;xmlRegisters=i386,mips,arm")?;
        let mut feats = StubFeatures {
            packet_size: DEFAULT_PACKET_SIZE,
            ..StubFeatures::default()
        };
        for item in reply.split(';') {
            if let Some(sz) = item.strip_prefix("PacketSize=") {
                if let Ok(parsed) = usize::from_str_radix(sz, 16) {
                    feats.packet_size = parsed.clamp(64, MAX_PACKET_BYTES);
                }
            } else if item == "QStartNoAckMode+" {
                feats.no_ack = true;
            } else if item == "qXfer:features:read+" {
                feats.has_target_xml = true;
            } else if item == "qXfer:libraries:read+" {
                feats.has_libraries = true;
            } else if item == "qXfer:libraries-svr4:read+" {
                feats.has_libraries_svr4 = true;
            } else if item == "qXfer:auxv:read+" {
                feats.has_auxv = true;
            } else if item == "qXfer:memory-map:read+" {
                feats.has_memory_map = true;
            } else if item == "swbreak+" {
                feats.swbreak = true;
            } else if item == "hwbreak+" {
                feats.hwbreak = true;
            }
        }
        if feats.no_ack {
            match self.query("QStartNoAckMode") {
                Ok(ack_res) if ack_res == "OK" => self.no_ack = true,
                Ok(_) => {}
                Err(e) if self.desynced => return Err(e),
                Err(_) => {}
            }
        }
        match self.query("vCont?") {
            Ok(vcont) => {
                if let Some(rest) = vcont.strip_prefix("vCont") {
                    for tok in rest.split(';').filter(|t| !t.is_empty()) {
                        match tok {
                            "s" => feats.vcont_step = true,
                            "S" => feats.vcont_step_tid = true,
                            "c" => feats.vcont_cont = true,
                            "C" => feats.vcont_cont_tid = true,
                            _ => {}
                        }
                    }
                }
            }
            Err(e) if self.desynced => return Err(e),
            Err(_) => {}
        }
        self.features = feats;
        // Query initial stop reason before `qXfer:features:read:target.xml`:
        // GNU gdbserver initializes the active thread's target description on `?`
        // and aborts in `tdesc_get_features_xml` if `target.xml` is requested first.
        match self.query("?") {
            Ok(stop_text) => {
                if let Ok(StopReply::Signal { thread: Some(tid), .. }) = parse_stop_reply(&stop_text)
                    && is_valid_rsp_thread_id(&tid)
                {
                    self.current_thread = Some(tid);
                }
            }
            Err(e) if self.desynced => return Err(e),
            Err(_) => {}
        }
        match self.query("qC") {
            Ok(qc) => {
                if let Some(tid) = qc.strip_prefix("QC")
                    && is_valid_rsp_thread_id(tid)
                {
                    self.current_thread = Some(tid.to_string());
                }
            }
            Err(e) if self.desynced => return Err(e),
            Err(_) => {}
        }
        Ok(())
    }

    pub fn set_timeout(&mut self, timeout: Duration) -> Result<(), String> {
        self.reader
            .get_ref()
            .set_read_timeout(Some(timeout))
            .map_err(|e| format!("set_read_timeout: {e}"))?;
        self.writer
            .set_write_timeout(Some(timeout))
            .map_err(|e| format!("set_write_timeout: {e}"))
    }

    pub fn read_timeout(&self) -> Option<Duration> {
        self.reader.get_ref().read_timeout().ok().flatten()
    }

    pub fn write_timeout(&self) -> Option<Duration> {
        self.writer.write_timeout().ok().flatten()
    }

    pub fn restore_timeouts(&mut self, read: Option<Duration>, write: Option<Duration>) {
        let _ = self.reader.get_ref().set_read_timeout(read);
        let _ = self.writer.set_write_timeout(write);
    }

    pub fn deadline(&self) -> Option<Instant> {
        self.io_deadline
    }

    /// Set an absolute wall-clock deadline enforced before every RSP read/write
    /// step (including ACK waits, fragmented packet reads, and stop-reply loops).
    pub fn set_deadline(&mut self, deadline: Option<Instant>) {
        self.io_deadline = deadline;
    }

    fn apply_io_deadline(&mut self) -> Result<(), String> {
        if let Some(dl) = self.io_deadline {
            let rem = dl.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                return Err("RSP deadline exceeded".into());
            }
            let _ = self.set_timeout(rem);
        }
        Ok(())
    }

    fn read_byte(&mut self) -> io::Result<u8> {
        let mut b = [0u8; 1];
        self.reader.read_exact(&mut b)?;
        Ok(b[0])
    }

    fn read_checksum_bytes(&mut self, context: &str) -> Result<[u8; 2], String> {
        let mut sum_hex = [0u8; 2];
        for byte in &mut sum_hex {
            self.apply_io_deadline()?;
            *byte = self
                .read_byte()
                .map_err(|e| format!("{context}: {e}"))?;
        }
        Ok(sum_hex)
    }

    fn drain_notification(&mut self) -> Result<(), String> {
        // Async notification packet (%...#xx): drain payload and 2-byte checksum without ACK.
        let _ = self.read_until_checksum()?;
        let _ = self.read_checksum_bytes("RSP notification checksum read failed")?;
        Ok(())
    }

    pub fn is_desynced(&self) -> bool {
        self.desynced
    }

    fn send_raw(&mut self, payload: &[u8]) -> Result<(), String> {
        if self.desynced {
            return Err("RSP stream is desynchronized or closed".into());
        }
        let res = self.send_raw_inner(payload);
        if res.is_err() {
            self.desynced = true;
        }
        res
    }

    fn send_raw_inner(&mut self, payload: &[u8]) -> Result<(), String> {
        let frame = frame_packet(payload);
        for _ in 0..MAX_RETRIES {
            self.apply_io_deadline()?;
            self.writer
                .write_all(&frame)
                .map_err(|e| format!("RSP write failed: {e}"))?;
            self.writer
                .flush()
                .map_err(|e| format!("RSP flush failed: {e}"))?;
            if self.no_ack {
                return Ok(());
            }
            loop {
                self.apply_io_deadline()?;
                let b = self
                    .read_byte()
                    .map_err(|e| format!("RSP ack read failed: {e}"))?;
                match b {
                    b'+' => return Ok(()),
                    b'-' => break,
                    b'\x03' | b'\r' | b'\n' => continue,
                    b'%' => {
                        self.drain_notification()?;
                        continue;
                    }
                    other => {
                        return Err(format!("unexpected byte {other:#04x} waiting for RSP ack"));
                    }
                }
            }
        }
        Err("GDB stub rejected packet repeatedly (NAK limit)".into())
    }

    fn recv_raw(&mut self) -> Result<Vec<u8>, String> {
        if self.desynced {
            return Err("RSP stream is desynchronized or closed".into());
        }
        let res = self.recv_raw_inner(false);
        match res {
            Ok(data) => Ok(data),
            Err(RecvError::Fatal(e)) => {
                self.desynced = true;
                Err(e)
            }
            Err(RecvError::Timeout) => {
                self.desynced = true;
                Err("RSP read timed out".into())
            }
        }
    }

    fn recv_raw_allow_timeout(&mut self) -> Result<Vec<u8>, RecvError> {
        if self.desynced {
            return Err(RecvError::Fatal("RSP stream is desynchronized or closed".into()));
        }
        let res = self.recv_raw_inner(true);
        if matches!(res, Err(RecvError::Fatal(_))) {
            self.desynced = true;
        }
        res
    }

    fn recv_raw_inner(&mut self, allow_start_timeout: bool) -> Result<Vec<u8>, RecvError> {
        for _ in 0..MAX_RETRIES {
            // Skip stray acks/newlines/notifications before packet start '$'.
            loop {
                if let Err(e) = self.apply_io_deadline() {
                    return Err(if allow_start_timeout {
                        RecvError::Timeout
                    } else {
                        RecvError::Fatal(e)
                    });
                }
                let b = match self.read_byte() {
                    Ok(byte) => byte,
                    Err(e)
                        if allow_start_timeout
                            && matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) =>
                    {
                        return Err(RecvError::Timeout);
                    }
                    Err(e) => return Err(RecvError::Fatal(format!("RSP read failed: {e}"))),
                };
                if b == b'$' {
                    break;
                }
                if b == b'+' || b == b'-' || b == b'\r' || b == b'\n' {
                    continue;
                }
                if b == b'%' {
                    self.drain_notification().map_err(RecvError::Fatal)?;
                    continue;
                }
                return Err(RecvError::Fatal(format!("unexpected byte {b:#04x} before RSP packet start")));
            }
            let payload = self.read_until_checksum().map_err(RecvError::Fatal)?;
            let sum_hex = self
                .read_checksum_bytes("RSP checksum read failed")
                .map_err(RecvError::Fatal)?;
            let expected = hex_nibble(sum_hex[0])
                .and_then(|hi| Ok((hi << 4) | hex_nibble(sum_hex[1])?))
                .ok();
            let actual = checksum(&payload);
            if expected == Some(actual) {
                if !self.no_ack {
                    self.apply_io_deadline().map_err(RecvError::Fatal)?;
                    self.writer
                        .write_all(b"+")
                        .and_then(|()| self.writer.flush())
                        .map_err(|e| RecvError::Fatal(format!("RSP ack write failed: {e}")))?;
                }
                return Ok(payload);
            }
            if self.no_ack {
                return Err(RecvError::Fatal("RSP checksum mismatch in no-ack mode".into()));
            }
            self.apply_io_deadline().map_err(RecvError::Fatal)?;
            self.writer
                .write_all(b"-")
                .and_then(|()| self.writer.flush())
                .map_err(|e| RecvError::Fatal(format!("RSP nak write failed: {e}")))?;
        }
        Err(RecvError::Fatal("RSP checksum mismatch retry limit exceeded".into()))
    }

    fn read_until_checksum(&mut self) -> Result<Vec<u8>, String> {
        let mut payload = Vec::new();
        loop {
            self.apply_io_deadline()?;
            let chunk = self
                .reader
                .fill_buf()
                .map_err(|e| format!("RSP payload read failed: {e}"))?;
            if chunk.is_empty() {
                return Err("unexpected EOF inside RSP packet".into());
            }
            if let Some(pos) = chunk.iter().position(|&b| b == b'#') {
                if payload.len() + pos > MAX_PACKET_BYTES {
                    return Err("RSP packet exceeds maximum allowed size".into());
                }
                payload.extend_from_slice(&chunk[..pos]);
                self.reader.consume(pos + 1);
                return Ok(payload);
            }
            if payload.len() + chunk.len() > MAX_PACKET_BYTES {
                return Err("RSP packet exceeds maximum allowed size".into());
            }
            payload.extend_from_slice(chunk);
            let n = chunk.len();
            self.reader.consume(n);
        }
    }

    pub fn exchange(&mut self, payload: &[u8]) -> Result<Vec<u8>, String> {
        self.send_raw(payload)?;
        let raw = self.recv_raw()?;
        expand_rle(&raw)
    }

    /// Raw exchange without RLE expansion (for binary `qXfer` replies where `*` is escaped).
    pub fn exchange_raw(&mut self, payload: &[u8]) -> Result<Vec<u8>, String> {
        self.send_raw(payload)?;
        self.recv_raw()
    }

    pub fn query(&mut self, cmd: &str) -> Result<String, String> {
        let raw = self.exchange(cmd.as_bytes())?;
        String::from_utf8(raw).map_err(|e| format!("non-UTF8 RSP reply to {cmd:?}: {e}"))
    }

    pub fn query_checked(&mut self, cmd: &str) -> Result<String, String> {
        let reply = self.query(cmd)?;
        if let Some(err) = parse_error_reply(&reply) {
            return Err(format!("{cmd}: {err}"));
        }
        Ok(reply)
    }

    pub fn read_regs_slots(&mut self) -> Result<Vec<Option<u8>>, String> {
        let reply = self.query_checked("g")?;
        decode_reg_slots(&reply)
    }

    pub fn read_regs_raw(&mut self) -> Result<Vec<u8>, String> {
        let reply = self.query_checked("g")?;
        hex_decode(&reply)
    }

    pub fn write_regs_raw(&mut self, bytes: &[u8]) -> Result<(), String> {
        let cmd = format!("G{}", hex_encode(bytes));
        let reply = self.query_checked(&cmd)?;
        if reply == "OK" {
            Ok(())
        } else {
            Err(format!("G reply unexpected: {reply:?}"))
        }
    }

    pub fn read_reg_raw(&mut self, regnum: usize) -> Result<Vec<u8>, String> {
        let cmd = format!("p{regnum:x}");
        let reply = self.query_checked(&cmd)?;
        if reply.is_empty() {
            return Err(format!("stub does not support single-register read {cmd}"));
        }
        hex_decode(&reply)
    }

    pub fn write_reg_raw(&mut self, regnum: usize, bytes: &[u8]) -> Result<(), String> {
        let cmd = format!("P{regnum:x}={}", hex_encode(bytes));
        let reply = self.query_checked(&cmd)?;
        if reply == "OK" {
            Ok(())
        } else {
            Err(format!("P reply unexpected: {reply:?}"))
        }
    }

    pub fn read_memory(&mut self, addr: u64, len: usize) -> Result<Vec<u8>, String> {
        self.read_memory_classified(addr, len).map_err(|e| e.to_string())
    }

    pub fn read_memory_classified(&mut self, addr: u64, len: usize) -> Result<Vec<u8>, ReadMemError> {
        if len == 0 {
            return Ok(Vec::new());
        }
        // Account for 2 hex chars per byte plus framing overhead.
        let max_from_pkt = self.features.packet_size.saturating_sub(16) / 2;
        let chunk_size = max_from_pkt.clamp(1, MAX_MEMORY_CHUNK);
        let mut out = Vec::with_capacity(len);
        let mut cur = addr;
        let mut remaining = len;
        while remaining > 0 {
            let take = remaining.min(chunk_size);
            let cmd = format!("m{cur:x},{take:x}");
            let reply = self.query(&cmd).map_err(ReadMemError::Transport)?;
            if let Some(err) = parse_error_reply(&reply) {
                return Err(ReadMemError::StubError(format!("{cmd}: {err}")));
            }
            let bytes = hex_decode(&reply).map_err(ReadMemError::Transport)?;
            if bytes.len() != take {
                return Err(ReadMemError::Transport(format!(
                    "short memory read at {cur:#x}: expected {take} bytes, got {}",
                    bytes.len()
                )));
            }
            out.extend_from_slice(&bytes);
            cur = cur
                .checked_add(take as u64)
                .ok_or_else(|| ReadMemError::Transport("memory address overflow".into()))?;
            remaining -= take;
        }
        Ok(out)
    }

    pub fn write_memory(&mut self, addr: u64, data: &[u8]) -> Result<(), String> {
        self.write_memory_progress(addr, data).map_err(|(_, e)| e)
    }

    /// Write memory in RSP `M` chunks, returning `(bytes_written, error)` on failure
    /// so callers can honestly mark partial mutation progress.
    pub fn write_memory_progress(&mut self, addr: u64, data: &[u8]) -> Result<(), (usize, String)> {
        if data.is_empty() {
            return Ok(());
        }
        let max_from_pkt = self.features.packet_size.saturating_sub(64) / 2;
        let chunk_size = max_from_pkt.clamp(1, MAX_MEMORY_CHUNK);
        let mut cur = addr;
        let mut written = 0usize;
        for chunk in data.chunks(chunk_size) {
            let cmd = format!("M{cur:x},{:x}:{}", chunk.len(), hex_encode(chunk));
            let reply = self.query_checked(&cmd).map_err(|e| (written, e))?;
            if reply != "OK" {
                return Err((written, format!("memory write at {cur:#x} failed: {reply:?}")));
            }
            written += chunk.len();
            cur = cur
                .checked_add(chunk.len() as u64)
                .ok_or_else(|| (written, "memory address overflow".to_string()))?;
        }
        Ok(())
    }

    pub fn set_breakpoint(&mut self, bp_type: u8, addr: u64, kind: u32) -> Result<(), BpError> {
        let cmd = format!("Z{bp_type},{addr:x},{kind:x}");
        let reply = self.query(&cmd).map_err(BpError::Transport)?;
        if let Some(err) = parse_error_reply(&reply) {
            return Err(BpError::Refused(format!("{cmd}: {err}")));
        }
        if reply == "OK" {
            Ok(())
        } else if reply.is_empty() {
            Err(BpError::Refused(format!("stub does not support Z{bp_type} breakpoints")))
        } else {
            Err(BpError::Refused(format!("Z{bp_type} at {addr:#x} failed: {reply:?}")))
        }
    }

    /// Install a software breakpoint (`Z0`), falling back to a hardware breakpoint
    /// (`Z1`) when the stub refuses `Z0` (e.g., read-only ROM space such as GUI mGBA).
    /// Returns the installed breakpoint type (`0` or `1`).
    pub fn set_breakpoint_with_fallback(&mut self, addr: u64, kind: u32) -> Result<u8, BpError> {
        match self.set_breakpoint(0, addr, kind) {
            Ok(()) => Ok(0),
            Err(BpError::Transport(e)) => Err(BpError::Transport(e)),
            Err(BpError::Refused(_)) => self.set_breakpoint(1, addr, kind).map(|()| 1),
        }
    }

    pub fn remove_breakpoint(&mut self, bp_type: u8, addr: u64, kind: u32) -> Result<(), String> {
        let cmd = format!("z{bp_type},{addr:x},{kind:x}");
        let reply = self.query_checked(&cmd)?;
        if reply == "OK" {
            Ok(())
        } else {
            Err(format!("z{bp_type} at {addr:#x} not confirmed removed: {reply:?}"))
        }
    }

    pub fn set_sw_breakpoint(&mut self, addr: u64, kind: u32) -> Result<(), String> {
        self.set_breakpoint(0, addr, kind).map_err(|e| e.to_string())
    }

    pub fn remove_sw_breakpoint(&mut self, addr: u64, kind: u32) -> Result<(), String> {
        self.remove_breakpoint(0, addr, kind)
    }

    /// Install a hardware watchpoint (`wp_type`: `2` write, `3` read, `4` access).
    /// Returns `Ok(false)` when the stub answers empty (`""`) indicating unsupported.
    pub fn set_watchpoint(&mut self, wp_type: u8, addr: u64, len: u32) -> Result<bool, BpError> {
        let cmd = format!("Z{wp_type},{addr:x},{len:x}");
        let reply = self.query(&cmd).map_err(BpError::Transport)?;
        if let Some(err) = parse_error_reply(&reply) {
            return Err(BpError::Refused(format!("{cmd}: {err}")));
        }
        if reply == "OK" {
            Ok(true)
        } else if reply.is_empty() {
            Ok(false)
        } else {
            Err(BpError::Refused(format!("Z{wp_type} at {addr:#x} failed: {reply:?}")))
        }
    }

    pub fn remove_watchpoint(&mut self, wp_type: u8, addr: u64, len: u32) -> Result<(), String> {
        self.remove_breakpoint(wp_type, addr, len)
    }

    /// Enumerate threads via bounded `qfThreadInfo`/`qsThreadInfo`.
    /// Returns `Ok(None)` when the stub does not support thread enumeration.
    pub fn list_threads(&mut self) -> Result<Option<Vec<String>>, String> {
        Ok(self.list_threads_checked()?.map(|(threads, _)| threads))
    }

    /// Like [`Self::list_threads`], also returning whether enumeration was truncated at
    /// `ir_protocol::MAX_THREADS`.
    pub fn list_threads_checked(&mut self) -> Result<Option<(Vec<String>, bool)>, String> {
        let mut threads = Vec::new();
        let mut truncated = false;
        let mut first = true;
        // Allow one extra round so MAX_THREADS IDs sent one per page can read the terminating `l`.
        for _ in 0..=ir_protocol::MAX_THREADS {
            let cmd = if first { "qfThreadInfo" } else { "qsThreadInfo" };
            let reply = self.query(cmd)?;
            if reply.is_empty() || parse_error_reply(&reply).is_some() {
                return if first {
                    Ok(None)
                } else {
                    Err(format!("{cmd} failed mid-enumeration: {reply:?}"))
                };
            }
            if reply == "l" {
                return Ok(Some((threads, truncated)));
            }
            let Some(rest) = reply.strip_prefix('m') else {
                return if first {
                    Ok(None)
                } else {
                    Err(format!("unexpected {cmd} reply: {reply:?}"))
                };
            };
            for tok in rest.split(',').filter(|t| !t.is_empty()) {
                if is_valid_rsp_thread_id(tok)
                    && !threads.iter().any(|existing: &String| existing == tok)
                {
                    if threads.len() < ir_protocol::MAX_THREADS {
                        threads.push(tok.to_string());
                    } else {
                        truncated = true;
                    }
                }
            }
            first = false;
        }
        Ok(Some((threads, true)))
    }

    pub fn select_thread(&mut self, tid: &str) -> Result<(), String> {
        if !is_valid_rsp_thread_id(tid) {
            return Err(format!("invalid RSP thread id {tid:?}"));
        }
        let cmd = format!("Hg{tid}");
        let reply = self.query_checked(&cmd)?;
        if reply == "OK" {
            self.current_thread = Some(tid.to_string());
            Ok(())
        } else {
            Err(format!("Hg{tid} failed: {reply:?}"))
        }
    }

    pub fn send_interrupt(&mut self) -> Result<(), String> {
        if self.desynced {
            return Err("RSP stream is desynchronized or closed".into());
        }
        if let Err(e) = self.writer.write_all(b"\x03").and_then(|()| self.writer.flush()) {
            self.desynced = true;
            return Err(format!("RSP interrupt write failed: {e}"));
        }
        Ok(())
    }

    fn is_console_output_packet(expanded: &[u8]) -> bool {
        expanded.first() == Some(&b'O')
            && expanded.len() >= 3
            && !expanded.len().is_multiple_of(2)
            && expanded[1..].iter().all(u8::is_ascii_hexdigit)
    }

    fn recv_stop_reply(&mut self) -> Result<StopReply, String> {
        let prev_read = self.reader.get_ref().read_timeout().ok().flatten();
        let prev_write = self.writer.write_timeout().ok().flatten();
        let prev_dl = self.io_deadline;
        let deadline = match (prev_dl, prev_read.map(|d| Instant::now() + d)) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        self.io_deadline = deadline;
        let result = (|| -> Result<StopReply, String> {
            for _ in 0..MAX_XFER_CHUNKS {
                if let Some(dl) = deadline
                    && dl.saturating_duration_since(Instant::now()).is_zero()
                {
                    self.desynced = true;
                    return Err("timed out waiting for RSP stop reply across console output packets".into());
                }
                let raw = self.recv_raw()?;
                let expanded = expand_rle(&raw)?;
                // Skip standard O<hex> console output packets (after RLE expansion) so stdout stays strictly IRPB.
                if Self::is_console_output_packet(&expanded) {
                    continue;
                }
                let reply = String::from_utf8(expanded)
                    .map_err(|e| format!("non-UTF8 RSP stop reply: {e}"))?;
                let parsed = parse_stop_reply(&reply)?;
                return Ok(parsed);
            }
            self.desynced = true;
            Err("exceeded maximum console output packets waiting for RSP stop reply".into())
        })();
        self.io_deadline = prev_dl;
        let _ = self.reader.get_ref().set_read_timeout(prev_read);
        let _ = self.writer.set_write_timeout(prev_write);
        result
    }

    pub fn single_step(&mut self) -> Result<StopReply, String> {
        // In GDB RSP `vCont?`, lowercase `s` covers thread-qualified `vCont;s:<tid>`
        // (uppercase `S` means step with signal, not thread selection).
        if let Some(tid) = self.current_thread.clone().filter(|t| is_valid_rsp_thread_id(t)) {
            if self.features.vcont_step {
                self.send_raw(format!("vCont;s:{tid}").as_bytes())?;
                return self.recv_stop_reply();
            }
            let hc_reply = self.query_checked(&format!("Hc{tid}"))?;
            if hc_reply != "OK" {
                return Err(format!("Hc{tid} not confirmed: {hc_reply:?}"));
            }
            self.send_raw(b"s")?;
            return self.recv_stop_reply();
        }
        let cmd = if self.features.vcont_step {
            "vCont;s"
        } else {
            "s"
        };
        self.send_raw(cmd.as_bytes())?;
        self.recv_stop_reply()
    }

    pub fn continue_run(&mut self) -> Result<StopReply, String> {
        let cmd = if self.features.vcont_cont {
            "vCont;c"
        } else {
            "c"
        };
        self.send_raw(cmd.as_bytes())?;
        self.recv_stop_reply()
    }

    /// Continue execution, sending raw `\x03` Ctrl-C if waiting for the stop reply
    /// hits the configured read timeout. Returns `(reply, true)` when interrupted.
    /// Note: if a real target stop races with timeout-triggered `\x03`, the caller
    /// observes `Interrupted` for this wait.
    pub fn continue_run_interruptible(&mut self) -> Result<(StopReply, bool), String> {
        let cmd = if self.features.vcont_cont {
            "vCont;c"
        } else {
            "c"
        };
        self.send_raw(cmd.as_bytes())?;
        let prev_read = self.reader.get_ref().read_timeout().ok().flatten();
        let prev_write = self.writer.write_timeout().ok().flatten();
        let prev_dl = self.io_deadline;
        let mut deadline = match (prev_dl, prev_read.map(|d| Instant::now() + d)) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        self.io_deadline = deadline;
        let mut interrupted = false;
        let result = (|| -> Result<(StopReply, bool), String> {
            for _ in 0..MAX_XFER_CHUNKS {
                if let Some(dl) = deadline {
                    let rem = dl.saturating_duration_since(Instant::now());
                    if rem.is_zero() {
                        if !interrupted {
                            interrupted = true;
                            self.io_deadline = None;
                            self.send_interrupt()?;
                            let int_dl = Instant::now() + Duration::from_secs(2);
                            deadline = Some(int_dl);
                            self.io_deadline = Some(int_dl);
                            continue;
                        }
                        self.desynced = true;
                        return Err("timed out waiting for stop reply after Ctrl-C interrupt".into());
                    }
                    let _ = self.set_timeout(rem);
                }
                let raw = match self.recv_raw_allow_timeout() {
                    Ok(bytes) => bytes,
                    Err(RecvError::Timeout) if !interrupted => {
                        interrupted = true;
                        self.io_deadline = None;
                        self.send_interrupt()?;
                        let int_dl = Instant::now() + Duration::from_secs(2);
                        deadline = Some(int_dl);
                        self.io_deadline = Some(int_dl);
                        continue;
                    }
                    Err(RecvError::Timeout) => {
                        self.desynced = true;
                        return Err("timed out waiting for stop reply after Ctrl-C interrupt".into());
                    }
                    Err(RecvError::Fatal(e)) => return Err(e),
                };
                let expanded = expand_rle(&raw)?;
                if Self::is_console_output_packet(&expanded) {
                    continue;
                }
                let reply = String::from_utf8(expanded)
                    .map_err(|e| format!("non-UTF8 RSP stop reply: {e}"))?;
                let parsed = parse_stop_reply(&reply)?;
                return Ok((parsed, interrupted));
            }
            self.desynced = true;
            Err("exceeded maximum console output packets waiting for RSP stop reply".into())
        })();
        self.io_deadline = prev_dl;
        let _ = self.reader.get_ref().set_read_timeout(prev_read);
        let _ = self.writer.set_write_timeout(prev_write);
        result
    }

    pub fn qoffsets(&mut self) -> Result<Option<Offsets>, String> {
        let reply = self.query("qOffsets")?;
        if reply.is_empty() || parse_error_reply(&reply).is_some() {
            return Ok(None);
        }
        let mut text = None;
        let mut data = None;
        let mut text_seg = None;
        for part in reply.split(';') {
            if let Some(v) = part.strip_prefix("Text=") {
                text = u64::from_str_radix(v, 16).ok();
            } else if let Some(v) = part.strip_prefix("Data=") {
                data = u64::from_str_radix(v, 16).ok();
            } else if let Some(v) = part.strip_prefix("TextSeg=") {
                text_seg = u64::from_str_radix(v, 16).ok();
            }
        }
        if let Some(seg) = text_seg {
            return Ok(Some(Offsets::TextSeg { text_seg: seg, data }));
        }
        if text.is_some() || data.is_some() {
            Ok(Some(Offsets::Reloc { text, data }))
        } else {
            Ok(None)
        }
    }

    pub fn qxfer_read(&mut self, object: &str, annex: &str) -> Result<Option<Vec<u8>>, String> {
        let mut out = Vec::new();
        let mut offset = 0usize;
        let chunk_len = self.features.packet_size.saturating_sub(32).clamp(16, MAX_MEMORY_CHUNK);
        for _ in 0..MAX_XFER_CHUNKS {
            let cmd = format!("qXfer:{object}:read:{annex}:{offset:x},{chunk_len:x}");
            // Expand packet-layer RSP RLE before binary `}` unescaping (matches GDB `remote.c`:
            // literal `*` bytes in binary replies are escaped as `}\x0a`, while unescaped `*`
            // is RLE as used by GNU gdbserver in `target.xml`).
            let raw = self.exchange(cmd.as_bytes())?;
            if raw.is_empty() {
                return if offset == 0 {
                    Ok(None)
                } else {
                    Err(format!("empty continuation reply for {object}:{annex}"))
                };
            }
            if raw[0] == b'E' {
                return if offset == 0 {
                    Ok(None)
                } else {
                    Err(format!("qXfer:{object}:{annex} error mid-transfer at offset {offset:#x}"))
                };
            }
            let prefix = raw[0];
            if prefix != b'm' && prefix != b'l' {
                return Err(format!("invalid qXfer prefix {:?}", prefix as char));
            }
            let chunk = unescape_binary(&raw[1..])?;
            if out.len() + chunk.len() > MAX_XFER_BYTES {
                return Err(format!("qXfer:{object}:{annex} exceeds {MAX_XFER_BYTES} bytes"));
            }
            offset += chunk.len();
            out.extend_from_slice(&chunk);
            if prefix == b'l' {
                return Ok(Some(out));
            }
            if chunk.is_empty() {
                return Err(format!("stalled qXfer:{object}:{annex} transfer"));
            }
        }
        Err(format!("qXfer:{object}:{annex} exceeded {MAX_XFER_CHUNKS} chunks"))
    }

    pub fn read_auxv_raw(&mut self) -> Result<Option<Vec<u8>>, String> {
        if !self.features.has_auxv {
            return Ok(None);
        }
        self.qxfer_read("auxv", "")
    }

    pub fn read_libraries_svr4(&mut self) -> Result<Option<Vec<u8>>, String> {
        if !self.features.has_libraries_svr4 {
            return Ok(None);
        }
        self.qxfer_read("libraries-svr4", "")
    }

    pub fn detach(&mut self) -> Result<(), String> {
        self.detach_within(Duration::from_millis(500))
    }

    pub fn detach_within(&mut self, timeout: Duration) -> Result<(), String> {
        let prev_dl = self.io_deadline;
        let dl = Instant::now() + timeout;
        self.io_deadline = Some(prev_dl.map_or(dl, |d| d.min(dl)));
        let res = (|| -> Result<(), String> {
            let reply = self.query_checked("D")?;
            if reply == "OK" {
                Ok(())
            } else {
                Err(format!("detach not confirmed (expected OK, got {reply:?})"))
            }
        })();
        self.io_deadline = prev_dl;
        res
    }

    pub fn kill_within(&mut self, timeout: Duration) -> Result<(), String> {
        let prev_dl = self.io_deadline;
        let dl = Instant::now() + timeout;
        self.io_deadline = Some(prev_dl.map_or(dl, |d| d.min(dl)));
        let res = self.send_raw(b"k");
        self.io_deadline = prev_dl;
        res
    }

    pub fn kill(&mut self) -> Result<(), String> {
        let _ = self.set_timeout(Duration::from_millis(500));
        let _ = self.send_raw(b"k");
        Ok(())
    }

    /// Close the RSP socket immediately without transmitting another packet
    /// (used after transport timeout/desynchronization).
    pub fn abort_close(&mut self) {
        self.desynced = true;
        let _ = self.writer.shutdown(std::net::Shutdown::Both);
    }
}

pub fn parse_stop_reply(reply: &str) -> Result<StopReply, String> {
    if let Some(err) = parse_error_reply(reply) {
        return Err(err);
    }
    if let Some(rest) = reply.strip_prefix('S') {
        let sig = u8::from_str_radix(rest.trim(), 16)
            .map_err(|_| format!("invalid stop signal {reply:?}"))?;
        return Ok(StopReply::Signal {
            signal: sig,
            thread: None,
            reason: None,
            watch_addr: None,
        });
    }
    if let Some(rest) = reply.strip_prefix('T') {
        if rest.len() < 2 {
            return Err(format!("truncated T stop reply {reply:?}"));
        }
        let sig = u8::from_str_radix(&rest[..2], 16)
            .map_err(|_| format!("invalid T stop signal {reply:?}"))?;
        let mut thread = None;
        let mut reason = None;
        let mut watch_addr = None;
        for field in rest[2..].split(';').filter(|f| !f.is_empty()) {
            if let Some((k, v)) = field.split_once(':') {
                match k {
                    "thread" => thread = Some(v.to_string()),
                    "swbreak" | "hwbreak" => {
                        reason = Some(k.to_string());
                    }
                    "watch" | "rwatch" | "awatch" => {
                        reason = Some(k.to_string());
                        let trimmed = v.trim_start_matches("0x").trim_start_matches("0X");
                        if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
                            return Err(format!("invalid {k} address {v:?} in stop reply {reply:?}"));
                        }
                        let addr = u64::from_str_radix(trimmed, 16)
                            .map_err(|_| format!("invalid {k} address {v:?} in stop reply {reply:?}"))?;
                        watch_addr = Some(addr);
                    }
                    _ => {}
                }
            } else if matches!(field, "swbreak" | "hwbreak") {
                reason = Some(field.to_string());
            }
        }
        return Ok(StopReply::Signal {
            signal: sig,
            thread,
            reason,
            watch_addr,
        });
    }
    if let Some(rest) = reply.strip_prefix('W') {
        let code_str = rest.split(';').next().unwrap_or(rest).trim();
        let code = i32::from_str_radix(code_str, 16)
            .map_err(|_| format!("invalid W exit code {reply:?}"))?;
        return Ok(StopReply::Exited(code));
    }
    if let Some(rest) = reply.strip_prefix('X') {
        let sig_str = rest.split(';').next().unwrap_or(rest).trim();
        let sig = u8::from_str_radix(sig_str, 16)
            .map_err(|_| format!("invalid X signal {reply:?}"))?;
        return Ok(StopReply::Terminated(sig));
    }
    Err(format!("unsupported stop reply {reply:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_and_escape_roundtrip() {
        let data = b"abc$def#ghi}jkl*mno";
        let esc = escape_binary(data);
        let back = unescape_binary(&esc).expect("unescape");
        assert_eq!(back, data);
        let pkt = frame_packet(b"OK");
        assert_eq!(pkt, b"$OK#9a");
    }

    #[test]
    fn stop_reply_parses_multithread_and_exit() {
        let s = parse_stop_reply("T05thread:p12.34;swbreak:;06:0000;").expect("stop");
        assert_eq!(
            s,
            StopReply::Signal {
                signal: 5,
                thread: Some("p12.34".into()),
                reason: Some("swbreak".into()),
                watch_addr: None,
            }
        );
        assert_eq!(
            parse_stop_reply("T05thread:1;awatch:00402000;").expect("awatch"),
            StopReply::Signal {
                signal: 5,
                thread: Some("1".into()),
                reason: Some("awatch".into()),
                watch_addr: Some(0x0040_2000),
            }
        );
        assert_eq!(parse_stop_reply("W00").expect("exit"), StopReply::Exited(0));
        assert_eq!(parse_stop_reply("W07;process:1234").expect("mp exit"), StopReply::Exited(7));
        assert_eq!(parse_stop_reply("X09").expect("term"), StopReply::Terminated(9));
        assert_eq!(parse_stop_reply("X0b;process:42").expect("mp term"), StopReply::Terminated(11));
        assert!(parse_stop_reply("T0").is_err());
        assert!(parse_stop_reply("E01").is_err());
        assert!(parse_stop_reply("T05watch:nothex;").is_err());
        assert!(parse_stop_reply("T05rwatch:;").is_err());
        assert!(is_valid_rsp_thread_id("1"));
        assert!(is_valid_rsp_thread_id("p12.34"));
        assert!(!is_valid_rsp_thread_id(""));
        assert!(!is_valid_rsp_thread_id("1;foo"));
        assert!(!is_valid_rsp_thread_id("1#aa"));
        assert!(!is_valid_rsp_thread_id("$1"));
    }

    #[test]
    fn rle_and_unavailable_reg_slots() {
        assert_eq!(expand_rle(b"0* 5").expect("rle"), b"00005");
        assert!(expand_rle(b"* ").is_err());
        let slots = decode_reg_slots("0102xx04").expect("slots");
        assert_eq!(slots, vec![Some(0x01), Some(0x02), None, Some(0x04)]);
        assert!(decode_reg_slots("x0").is_err());
        assert!(decode_reg_slots("01x").is_err());
    }

    #[test]
    fn rle_and_stop_reply_adversarial_edge_cases() {
        assert!(expand_rle(b"*!").is_err(), "leading RLE '*' with valid repeat count");
        assert!(expand_rle(b"0*").is_err(), "truncated RLE");
        assert!(expand_rle(&[b'0', b'*', 31]).is_err(), "count byte below 32");
        assert!(expand_rle(&[b'0', b'*', 127]).is_err(), "count byte above 126");
        assert!(expand_rle(b"0*#").is_err(), "forbidden '#' repeat byte");
        assert!(expand_rle(b"0*$").is_err(), "forbidden '$' repeat byte");
        // Expanding past MAX_PACKET_BYTES must fail without OOM.
        let mut oversized = vec![b'0'];
        let chunks = (MAX_PACKET_BYTES / 97) + 2;
        for _ in 0..chunks {
            oversized.extend_from_slice(&[b'*', 126]);
        }
        assert!(expand_rle(&oversized).is_err(), "oversized RLE expansion must fail");

        assert!(parse_stop_reply("Tzz").is_err());
        assert!(parse_stop_reply("T05watch:zz;").is_err());
        assert!(parse_stop_reply("Wzz").is_err());
        assert!(parse_stop_reply("W").is_err());
        assert!(parse_stop_reply("Xzz").is_err());
        assert!(parse_stop_reply("Q").is_err());
        assert!(parse_stop_reply("").is_err());
    }

    #[test]
    fn fragmented_reads_nak_retry_limit_and_console_packet_cap() {
        use std::net::TcpListener;
        use std::thread;

        fn read_cmd(s: &mut TcpStream, acc: &mut Vec<u8>) -> Option<String> {
            let mut buf = [0u8; 256];
            loop {
                if let Some(start) = acc.iter().position(|&b| b == b'$')
                    && let Some(rel_end) = acc[start + 1..].iter().position(|&b| b == b'#')
                {
                    let end = start + 1 + rel_end;
                    if acc.len() >= end + 3 {
                        let cmd = String::from_utf8_lossy(&acc[start + 1..end]).into_owned();
                        acc.drain(..end + 3);
                        return Some(cmd);
                    }
                }
                let n = s.read(&mut buf).ok()?;
                if n == 0 { return None; }
                acc.extend_from_slice(&buf[..n]);
            }
        }

        fn serve_handshake(s: &mut TcpStream, acc: &mut Vec<u8>, byte_by_byte: bool) {
            let send = |s: &mut TcpStream, bytes: &[u8]| {
                if byte_by_byte {
                    for &b in bytes {
                        let _ = s.write_all(&[b]);
                        let _ = s.flush();
                        thread::sleep(Duration::from_millis(1));
                    }
                } else {
                    let _ = s.write_all(bytes);
                    let _ = s.flush();
                }
            };
            while let Some(cmd) = read_cmd(s, acc) {
                let _ = s.write_all(b"+");
                let _ = s.flush();
                if cmd.starts_with("qSupported") {
                    send(s, &frame_packet(b"PacketSize=400"));
                } else if cmd == "vCont?" || cmd == "?" {
                    send(s, &frame_packet(b""));
                } else if cmd == "qC" {
                    send(s, &frame_packet(b""));
                    return;
                }
            }
        }

        // 1. One-byte-at-a-time fragmented RSP packet reads.
        let l1 = TcpListener::bind("127.0.0.1:0").expect("bind");
        let a1 = format!("127.0.0.1:{}", l1.local_addr().expect("addr").port());
        let h1 = thread::spawn(move || {
            let (mut s, _) = l1.accept().expect("accept");
            let mut acc = Vec::new();
            serve_handshake(&mut s, &mut acc, true);
            for &b in &frame_packet(b"OK") {
                if s.write_all(&[b]).is_err() || s.flush().is_err() { return; }
                thread::sleep(Duration::from_millis(1));
            }
            let mut ack = [0u8; 1];
            let _ = s.read(&mut ack);
        });
        let mut c1 = RspClient::connect(&a1, Duration::from_secs(3)).expect("fragmented connect");
        assert_eq!(c1.features.packet_size, 0x400);
        assert_eq!(c1.recv_raw().expect("fragmented OK"), b"OK");
        drop(c1);
        let _ = h1.join();

        // 2. NAK retry limit on repeated bad checksums marks client desynced and errors out.
        let l2 = TcpListener::bind("127.0.0.1:0").expect("bind");
        let a2 = format!("127.0.0.1:{}", l2.local_addr().expect("addr").port());
        let h2 = thread::spawn(move || {
            let (mut s, _) = l2.accept().expect("accept");
            let mut acc = Vec::new();
            serve_handshake(&mut s, &mut acc, false);
            let mut buf = [0u8; 64];
            for _ in 0..MAX_RETRIES {
                if s.write_all(b"$OK#00").is_err() || s.flush().is_err() { return; }
                let _ = s.read(&mut buf);
            }
        });
        let mut c2 = RspClient::connect(&a2, Duration::from_secs(3)).expect("nak connect");
        let err = c2.recv_raw().expect_err("bad checksum retry limit");
        assert!(err.contains("retry limit exceeded"), "{err}");
        assert!(c2.is_desynced());
        drop(c2);
        let _ = h2.join();

        // 3. Consecutive O<hex> console packets exceeding MAX_XFER_CHUNKS fail cleanly.
        let l3 = TcpListener::bind("127.0.0.1:0").expect("bind");
        let a3 = format!("127.0.0.1:{}", l3.local_addr().expect("addr").port());
        let h3 = thread::spawn(move || {
            let (mut s, _) = l3.accept().expect("accept");
            let mut acc = Vec::new();
            serve_handshake(&mut s, &mut acc, false);
            let o_pkt = frame_packet(b"O4142");
            let mut buf = [0u8; 64];
            for _ in 0..=MAX_XFER_CHUNKS {
                if s.write_all(&o_pkt).is_err() || s.flush().is_err() { return; }
                let _ = s.read(&mut buf);
            }
        });
        let mut c3 = RspClient::connect(&a3, Duration::from_secs(3)).expect("console connect");
        let err = c3.recv_stop_reply().expect_err("exceeding O console packet cap must error");
        assert!(err.contains("exceeded maximum console output packets"), "{err}");
        drop(c3);
        let _ = h3.join();
    }

    #[test]
    fn negotiate_queries_stop_reason_and_qxfer_expands_rle_before_unescape() {
        use std::net::TcpListener;
        use std::thread;

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = format!("127.0.0.1:{}", listener.local_addr().expect("addr").port());
        let handle = thread::spawn(move || {
            let (mut s, _) = listener.accept().expect("accept");
            let mut acc = Vec::new();
            let mut saw_question = false;
            let mut read_cmd = |sock: &mut TcpStream| -> Option<String> {
                let mut buf = [0u8; 256];
                loop {
                    if let Some(st) = acc.iter().position(|&b| b == b'$')
                        && let Some(rel) = acc[st + 1..].iter().position(|&b| b == b'#')
                    {
                        let end = st + 1 + rel;
                        if acc.len() >= end + 3 {
                            let cmd = String::from_utf8_lossy(&acc[st + 1..end]).into_owned();
                            acc.drain(..end + 3);
                            return Some(cmd);
                        }
                    }
                    let n = sock.read(&mut buf).ok()?;
                    if n == 0 {
                        return None;
                    }
                    acc.extend_from_slice(&buf[..n]);
                }
            };
            while let Some(cmd) = read_cmd(&mut s) {
                let _ = s.write_all(b"+");
                let _ = s.flush();
                let reply: Vec<u8> = if cmd.starts_with("qSupported") {
                    b"PacketSize=400;qXfer:features:read+".to_vec()
                } else if cmd == "vCont?" || cmd == "qC" {
                    Vec::new()
                } else if cmd == "?" {
                    saw_question = true;
                    b"T05thread:2a;".to_vec()
                } else if cmd == "qXfer:features:read:target.xml:0,3e0" {
                    assert!(saw_question, "stub requires `?` before qXfer:features:read");
                    // Wire payload after `m` is 7 bytes: ` *"` (6 spaces via RLE, 3 wire bytes)
                    // + `}\x0a` (escaped literal `*`, 2 wire bytes) + `AB` (2 wire bytes) = 9 expanded bytes.
                    b"m *\"}\x0aAB".to_vec()
                } else if cmd == "qXfer:features:read:target.xml:9,3e0" {
                    // Offset must advance by expanded+unescaped length (9), not raw wire length (7).
                    b"l</t>".to_vec()
                } else {
                    panic!("unexpected RSP command: {cmd:?}");
                };
                let frame = frame_packet(&reply);
                let _ = s.write_all(&frame);
                let _ = s.flush();
                if cmd == "qXfer:features:read:target.xml:9,3e0" {
                    break;
                }
            }
        });
        let mut client = RspClient::connect(&addr, Duration::from_secs(3)).expect("connect");
        assert_eq!(client.current_thread.as_deref(), Some("2a"));
        let xml = client
            .qxfer_read("features", "target.xml")
            .expect("qxfer ok")
            .expect("qxfer data");
        assert_eq!(xml, b"      *AB</t>");
        drop(client);
        handle.join().expect("server thread");
    }
}
