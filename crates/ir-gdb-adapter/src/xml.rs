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

#[derive(Clone, Debug, Eq, PartialEq)]
enum XmlNode {
    Include(String),
    Reg(XmlReg),
}

fn valid_include_href(href: &str) -> bool {
    !href.is_empty()
        && !href.contains("..")
        && href
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn parse_target_nodes(xml: &str, next_regnum: &mut usize) -> Result<Vec<XmlNode>, String> {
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
            nodes.push(XmlNode::Include(href.to_string()));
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
                *next_regnum = parsed.saturating_add(1);
                parsed
            } else {
                let n = *next_regnum;
                *next_regnum = n.saturating_add(1);
                n
            };
            nodes.push(XmlNode::Reg(XmlReg {
                name: name.to_string(),
                bitsize,
                regnum,
            }));
        }
    }
    Ok(nodes)
}

pub fn parse_target_xml_bytes(xml: &str, next_regnum: &mut usize) -> Result<(Vec<XmlReg>, Vec<String>), String> {
    let mut regs = Vec::new();
    let mut includes = Vec::new();
    for node in parse_target_nodes(xml, next_regnum)? {
        match node {
            XmlNode::Include(h) => includes.push(h),
            XmlNode::Reg(r) => regs.push(r),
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
    let mut local_next = *next_regnum;
    // Parse raw nodes in document order so `<xi:include/>` registers precede later `<reg/>` entries.
    if xml.len() > MAX_XML_BYTES {
        return Err("target.xml exceeds size limit".into());
    }
    let mut include_count = 0usize;
    for tag in iter_tags(xml) {
        if let Some(rest) = tag.strip_prefix("xi:include")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
            && let Some(href) = find_attr(rest, "href")
        {
            if !valid_include_href(href) {
                return Err(format!("invalid xi:include href {href:?}"));
            }
            include_count += 1;
            if include_count > MAX_XML_INCLUDES {
                return Err("target.xml exceeds maximum xi:include count".into());
            }
            fetch_xml_dfs(client, href, &mut local_next, seen, fetched, out)?;
        } else if let Some(rest) = tag.strip_prefix("reg")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
        {
            if out.len() >= MAX_XML_REGS {
                return Err("target.xml total register count exceeded".into());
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
                local_next = parsed.saturating_add(1);
                parsed
            } else {
                let n = local_next;
                local_next = n.saturating_add(1);
                n
            };
            out.push(XmlReg {
                name: name.to_string(),
                bitsize,
                regnum,
            });
        }
    }
    *next_regnum = local_next;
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
        } else if let Some(rest) = tag.strip_prefix("segment")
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
                current_name = None;
            }
        }
    }
    Ok(libs)
}

#[cfg(test)]
mod tests {
    use super::*;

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
    }
}
