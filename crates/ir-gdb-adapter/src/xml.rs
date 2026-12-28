//! Bounded, pure-Rust subset parser for GDB `target.xml` and `libraries.xml`.
//! Rejects oversized inputs and caps `<xi:include>` fan-out.

use crate::rsp::RspClient;

pub const MAX_XML_BYTES: usize = 256 * 1024;
pub const MAX_XML_INCLUDES: usize = 16;
pub const MAX_XML_REGS: usize = 512;
pub const MAX_LIBRARIES: usize = 1024;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct XmlReg {
    pub name: String,
    pub bitsize: u16,
    pub regnum: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct XmlLibrary {
    pub name: String,
    pub segment_base: u64,
}

fn find_attr<'a>(tag: &'a str, key: &str) -> Option<&'a str> {
    let mut rest = tag;
    while let Some(pos) = rest.find(key) {
        let before_ok = pos == 0
            || rest.as_bytes()[pos - 1].is_ascii_whitespace();
        let after = &rest[pos + key.len()..];
        if before_ok
            && let Some(after_eq) = after.trim_start().strip_prefix('=')
        {
            let after_eq = after_eq.trim_start();
            let quote = *after_eq.as_bytes().first()?;
            if quote == b'"' || quote == b'\'' {
                let inner = &after_eq[1..];
                let end = inner.find(quote as char)?;
                return Some(&inner[..end]);
            }
        }
        rest = &rest[pos + key.len()..];
    }
    None
}

fn iter_tags(xml: &str) -> Vec<&str> {
    let mut tags = Vec::new();
    let mut rest = xml;
    while let Some(start) = rest.find('<') {
        let after = &rest[start + 1..];
        if after.starts_with("!--") {
            let Some(end) = after.find("-->") else { break };
            rest = &after[end + 3..];
            continue;
        }
        let Some(end) = after.find('>') else { break };
        tags.push(after[..end].trim());
        rest = &after[end + 1..];
    }
    tags
}

/// GDB memory maps give a storage type, not necessarily execution rights.
/// Honor explicit permissions when supplied; otherwise the caller must
/// intersect the declared code spans with the stub's storage boundaries.
pub(crate) fn memory_map(xml: &str) -> Option<Vec<(ir_protocol::AddrSpan, ir_protocol::MappingPermissions, bool)>> {
    use ir_protocol::{AddrSpan, MappingPermissions as P};
    fn number(s: &str) -> Option<u64> {
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) { u64::from_str_radix(hex, 16).ok() }
        else { s.parse().ok() }
    }
    if xml.len() > MAX_XML_BYTES { return None; }
    let mut regions = Vec::new();
    for tag in iter_tags(xml) {
        if tag.split_ascii_whitespace().next() != Some("memory") { continue; }
        let start = number(find_attr(tag, "start")?)?;
        let span = AddrSpan::new(start, number(find_attr(tag, "length")?)?).ok()?;
        let explicit = find_attr(tag, "permissions");
        let permissions = match explicit {
            Some("r" | "r--") => P::R,
            Some("rx" | "r-x") => P::RX,
            Some("rw" | "rw-") => P::RW,
            Some("rwx") => P::RWX,
            Some("x" | "--x") => P::X,
            Some("---") => P::NONE,
            Some(_) => return None,
            None => match find_attr(tag, "type")? {
                "rom" | "flash" => P::R,
                "ram" => P::RW,
                _ => return None,
            },
        };
        regions.push((span, permissions, explicit.is_some()));
        if regions.len() > ir_protocol::MAX_CODE_SPANS { return None; }
    }
    regions.sort_unstable_by_key(|r| r.0.start);
    if regions.is_empty() || regions.windows(2).any(|p| p[0].0.overlaps(p[1].0)) { return None; }
    Some(regions)
}

enum RawNode {
    Include(String),
    Reg {
        name: String,
        bitsize: u16,
        regnum: Option<usize>,
    },
}

fn valid_include_href(href: &str) -> bool {
    !href.is_empty()
        && !href.contains("..")
        && href
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn parse_raw_nodes(xml: &str) -> Result<Vec<RawNode>, String> {
    if xml.len() > MAX_XML_BYTES {
        return Err("target.xml exceeds size limit".into());
    }
    let mut nodes = Vec::new();
    let mut includes = 0usize;
    let mut regs = 0usize;
    for tag in iter_tags(xml) {
        if let Some(rest) = tag.strip_prefix("xi:include")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
            && let Some(href) = find_attr(rest, "href")
        {
            if !valid_include_href(href) {
                return Err(format!("invalid xi:include href {href:?}"));
            }
            includes += 1;
            if includes > MAX_XML_INCLUDES {
                return Err("target.xml exceeds maximum xi:include count".into());
            }
            nodes.push(RawNode::Include(href.to_string()));
        } else if let Some(rest) = tag.strip_prefix("reg")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
        {
            regs += 1;
            if regs > MAX_XML_REGS {
                return Err("target.xml exceeds maximum register count".into());
            }
            let name = find_attr(rest, "name").ok_or("target.xml <reg> missing name")?;
            let bitsize_str = find_attr(rest, "bitsize").ok_or("target.xml <reg> missing bitsize")?;
            let bitsize: u16 = bitsize_str
                .parse()
                .map_err(|_| format!("invalid bitsize {bitsize_str:?} for reg {name:?}"))?;
            if bitsize == 0 || bitsize > 1024 {
                return Err(format!("out-of-range bitsize {bitsize} for reg {name:?}"));
            }
            let regnum = if let Some(rn) = find_attr(rest, "regnum") {
                let parsed = if let Some(hex) = rn.strip_prefix("0x").or_else(|| rn.strip_prefix("0X")) {
                    usize::from_str_radix(hex, 16)
                } else {
                    rn.parse()
                }
                .map_err(|_| format!("invalid regnum {rn:?} for reg {name:?}"))?;
                Some(parsed)
            } else {
                None
            };
            nodes.push(RawNode::Reg {
                name: name.to_string(),
                bitsize,
                regnum,
            });
        }
    }
    Ok(nodes)
}

pub fn parse_target_xml_bytes(xml: &str, next_regnum: &mut usize) -> Result<(Vec<XmlReg>, Vec<String>), String> {
    let mut regs = Vec::new();
    let mut includes = Vec::new();
    for node in parse_raw_nodes(xml)? {
        match node {
            RawNode::Include(h) => includes.push(h),
            RawNode::Reg { name, bitsize, regnum } => {
                let rn = match regnum {
                    Some(parsed) => {
                        *next_regnum = parsed.saturating_add(1);
                        parsed
                    }
                    None => {
                        let n = *next_regnum;
                        *next_regnum = n.saturating_add(1);
                        n
                    }
                };
                regs.push(XmlReg { name, bitsize, regnum: rn });
            }
        }
    }
    Ok((regs, includes))
}

fn fetch_xml_dfs(
    client: &mut RspClient,
    annex: &str,
    next_regnum: &mut usize,
    seen: &mut std::collections::BTreeSet<String>,
    fetched: &mut usize,
    out: &mut Vec<XmlReg>,
) -> Result<(), String> {
    if !seen.insert(annex.to_string()) {
        return Ok(());
    }
    *fetched += 1;
    if *fetched > MAX_XML_INCLUDES + 1 {
        return Err("target.xml xi:include limit exceeded".into());
    }
    let Some(bytes) = client.qxfer_read("features", annex)? else {
        return Err(format!("missing referenced target XML include {annex:?}"));
    };
    let xml = std::str::from_utf8(&bytes)
        .map_err(|e| format!("target XML {annex:?} is not valid UTF-8: {e}"))?;
    for node in parse_raw_nodes(xml)? {
        match node {
            RawNode::Include(href) => fetch_xml_dfs(client, &href, next_regnum, seen, fetched, out)?,
            RawNode::Reg { name, bitsize, regnum } => {
                if out.len() >= MAX_XML_REGS {
                    return Err("target.xml total register count exceeded".into());
                }
                let rn = match regnum {
                    Some(parsed) => {
                        *next_regnum = parsed.saturating_add(1);
                        parsed
                    }
                    None => {
                        let n = *next_regnum;
                        *next_regnum = n.saturating_add(1);
                        n
                    }
                };
                out.push(XmlReg { name, bitsize, regnum: rn });
            }
        }
    }
    Ok(())
}

pub fn fetch_target_xml(client: &mut RspClient) -> Result<Option<Vec<XmlReg>>, String> {
    if !client.features.has_target_xml {
        return Ok(None);
    }
    let mut next_regnum = 0usize;
    let mut seen = std::collections::BTreeSet::new();
    let mut fetched = 0usize;
    let mut regs = Vec::new();
    match fetch_xml_dfs(client, "target.xml", &mut next_regnum, &mut seen, &mut fetched, &mut regs) {
        Ok(()) => Ok(Some(regs)),
        Err(e) if fetched == 1 && e.contains("missing referenced target XML include \"target.xml\"") => Ok(None),
        Err(e) => Err(e),
    }
}

pub fn parse_libraries_xml(xml: &str) -> Result<Vec<XmlLibrary>, String> {
    if xml.len() > MAX_XML_BYTES {
        return Err("libraries.xml exceeds size limit".into());
    }
    let mut libs = Vec::new();
    let mut current_name: Option<String> = None;
    for tag in iter_tags(xml) {
        if let Some(rest) = tag.strip_prefix("library")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
        {
            current_name = find_attr(rest, "name").map(str::to_string);
        } else if tag.starts_with("/library") {
            current_name = None;
        } else if let Some(rest) = tag
            .strip_prefix("segment")
            .or_else(|| tag.strip_prefix("section"))
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
            && let Some(addr_str) = find_attr(rest, "address")
            && let Some(name) = current_name.clone()
        {
            let digits = addr_str
                .strip_prefix("0x")
                .or_else(|| addr_str.strip_prefix("0X"))
                .unwrap_or(addr_str);
            if let Ok(segment_base) = u64::from_str_radix(digits, 16) {
                if libs.len() >= MAX_LIBRARIES {
                    return Err("libraries.xml exceeds maximum library count".into());
                }
                libs.push(XmlLibrary { name, segment_base });
            }
        }
    }
    Ok(libs)
}

pub fn parse_libraries_svr4_xml(xml: &str) -> Result<Vec<XmlLibrary>, String> {
    if xml.len() > MAX_XML_BYTES {
        return Err("libraries-svr4.xml exceeds size limit".into());
    }
    let mut libs = Vec::new();
    for tag in iter_tags(xml) {
        if let Some(rest) = tag.strip_prefix("library")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
            && let Some(name) = find_attr(rest, "name")
            && let Some(addr_str) = find_attr(rest, "l_addr")
        {
            let digits = addr_str
                .strip_prefix("0x")
                .or_else(|| addr_str.strip_prefix("0X"))
                .unwrap_or(addr_str);
            if let Ok(segment_base) = u64::from_str_radix(digits, 16) {
                if libs.len() >= MAX_LIBRARIES {
                    return Err("libraries-svr4.xml exceeds maximum library count".into());
                }
                libs.push(XmlLibrary {
                    name: name.to_string(),
                    segment_base,
                });
            }
        }
    }
    Ok(libs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn memory_map_distinguishes_storage_from_explicit_permissions() {
        use ir_protocol::MappingPermissions as P;
        let regions = memory_map(r#"<memory-map>
            <memory type="ram" start="0x8000" length="4096" permissions="r-x"/>
            <memory type="flash" start="0x4000" length="0x2000">
                <property name="blocksize">0x400</property>
            </memory>
        </memory-map>"#).expect("memory-map");
        assert_eq!((regions[0].0.start, regions[0].1, regions[0].2), (0x4000, P::R, false));
        assert_eq!((regions[1].0.len, regions[1].1, regions[1].2), (4096, P::RX, true));
        assert!(memory_map(r#"<memory-map>
            <memory type="rom" start="0x1000" length="8"/>
            <memory type="ram" start="0x1004" length="8"/>
        </memory-map>"#).is_none());
        assert!(memory_map(r#"<memory type="rom" start="0xffffffffffffffff" length="8"/>"#).is_none());
    }

    #[test]
    fn parses_target_and_libraries_xml() {
        let mut next = 0;
        let (regs, incs) = parse_target_xml_bytes(
            r#"<target><xi:include href="64bit-core.xml"/><reg name="rax" bitsize="64" regnum="0"/><reg name="rbx" bitsize="64"/></target>"#,
            &mut next,
        )
        .expect("parse");
        assert_eq!(incs, vec!["64bit-core.xml"]);
        assert_eq!(regs.len(), 2);
        assert_eq!(regs[1].regnum, 1);
        assert!(parse_target_xml_bytes(r#"<xi:include href="../escape.xml"/>"#, &mut next).is_err());
        assert!(parse_target_xml_bytes(r#"<xi:include href="foo:0,100"/>"#, &mut next).is_err());
        assert!(parse_target_xml_bytes(r#"<xi:include href="a#00$k"/>"#, &mut next).is_err());

        let libs = parse_libraries_xml(
            r#"<library-list><library name="/lib/foo.so"><segment address="0x400000"/></library></library-list>"#,
        )
        .expect("libs");
        assert_eq!(
            libs,
            vec![XmlLibrary {
                name: "/lib/foo.so".into(),
                segment_base: 0x400000
            }]
        );
        let multi = parse_libraries_xml(
            r#"<library-list><library name="/lib/bar.so"><segment address="0x1000"/><section address="0x2000"/></library></library-list>"#,
        )
        .expect("multi libs");
        assert_eq!(multi.len(), 2);
        assert_eq!(multi[0].segment_base, 0x1000);
        assert_eq!(multi[1].segment_base, 0x2000);
    }

    #[test]
    fn rejects_malformed_oversized_and_excess_xml() {
        let mut next = 0;
        // Unclosed tags and comments do not panic or loop.
        assert!(parse_target_xml_bytes("<target><!-- unclosed comment", &mut next).expect("unclosed comment").0.is_empty());
        assert!(parse_target_xml_bytes("<target><reg name=\"rax\"", &mut next).expect("unclosed reg").0.is_empty());
        // Missing/invalid attributes fail cleanly.
        assert!(parse_target_xml_bytes(r#"<reg bitsize="64"/>"#, &mut next).is_err());
        assert!(parse_target_xml_bytes(r#"<reg name="rax"/>"#, &mut next).is_err());
        assert!(parse_target_xml_bytes(r#"<reg name="rax" bitsize="0"/>"#, &mut next).is_err());
        assert!(parse_target_xml_bytes(r#"<reg name="rax" bitsize="1025"/>"#, &mut next).is_err());
        assert!(parse_target_xml_bytes(r#"<reg name="rax" bitsize="64" regnum="zz"/>"#, &mut next).is_err());

        // Oversized target.xml and libraries.xml hit MAX_XML_BYTES.
        let huge = " ".repeat(MAX_XML_BYTES + 1);
        assert!(parse_target_xml_bytes(&huge, &mut next).is_err());
        assert!(parse_libraries_xml(&huge).is_err());

        // Exceeding MAX_XML_INCLUDES and MAX_XML_REGS fails cleanly.
        let many_inc = (0..=MAX_XML_INCLUDES)
            .map(|i| format!(r#"<xi:include href="f{i}.xml"/>"#))
            .collect::<String>();
        assert!(parse_target_xml_bytes(&many_inc, &mut next).is_err());

        let many_regs = (0..=MAX_XML_REGS)
            .map(|i| format!(r#"<reg name="r{i}" bitsize="32"/>"#))
            .collect::<String>();
        assert!(parse_target_xml_bytes(&many_regs, &mut next).is_err());
    }

    #[test]
    fn xi_include_cycles_terminate_cleanly_over_rsp() {
        use std::io::{Read, Write};
        use std::net::TcpListener;
        use std::thread;
        use std::time::Duration;
        use crate::rsp::frame_packet;

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = format!("127.0.0.1:{}", listener.local_addr().expect("addr").port());
        let handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().expect("accept");
            let mut buf = [0u8; 4096];
            let mut acc = Vec::new();
            while let Ok(n) = stream.read(&mut buf) {
                if n == 0 { break; }
                acc.extend_from_slice(&buf[..n]);
                while let Some(start) = acc.iter().position(|&b| b == b'$') {
                    let Some(rel_end) = acc[start + 1..].iter().position(|&b| b == b'#') else { break };
                    let end = start + 1 + rel_end;
                    if acc.len() < end + 3 { break; }
                    let cmd = String::from_utf8_lossy(&acc[start + 1..end]).into_owned();
                    acc.drain(..end + 3);
                    let _ = stream.write_all(b"+");
                    let reply = if cmd.starts_with("qSupported") {
                        "PacketSize=400;qXfer:features:read+".to_owned()
                    } else if cmd.contains("target.xml") {
                        r#"l<target><xi:include href="a.xml"/><reg name="rax" bitsize="64" regnum="0"/></target>"#.to_owned()
                    } else if cmd.contains("a.xml") {
                        r#"l<feature><xi:include href="b.xml"/></feature>"#.to_owned()
                    } else if cmd.contains("b.xml") {
                        r#"l<feature><xi:include href="a.xml"/><xi:include href="target.xml"/><reg name="rbx" bitsize="64" regnum="1"/></feature>"#.to_owned()
                    } else {
                        String::new()
                    };
                    if stream.write_all(&frame_packet(reply.as_bytes())).is_err() {
                        return;
                    }
                    let _ = stream.flush();
                }
            }
        });
        let mut client = RspClient::connect(&addr, Duration::from_secs(3)).expect("connect");
        let regs = fetch_target_xml(&mut client).expect("cycle terminates").expect("some regs");
        assert_eq!(regs.len(), 2);
        drop(client);
        let _ = handle.join();
    }
}
