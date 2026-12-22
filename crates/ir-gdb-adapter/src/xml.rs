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

pub fn parse_target_xml_bytes(xml: &str, next_regnum: &mut usize) -> Result<(Vec<XmlReg>, Vec<String>), String> {
    if xml.len() > MAX_XML_BYTES {
        return Err("target.xml exceeds size limit".into());
    }
    let mut regs = Vec::new();
    let mut includes = Vec::new();
    for tag in iter_tags(xml) {
        if let Some(rest) = tag.strip_prefix("xi:include")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
            && let Some(href) = find_attr(rest, "href")
        {
            if href.is_empty() || href.contains("..") || href.contains('/') || href.contains('\\') {
                return Err(format!("invalid xi:include href {href:?}"));
            }
            if includes.len() >= MAX_XML_INCLUDES {
                return Err("target.xml exceeds maximum xi:include count".into());
            }
            includes.push(href.to_string());
        } else if let Some(rest) = tag.strip_prefix("reg")
            && rest.as_bytes().first().is_none_or(u8::is_ascii_whitespace)
        {
            if regs.len() >= MAX_XML_REGS {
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
            regs.push(XmlReg {
                name: name.to_string(),
                bitsize,
                regnum,
            });
        }
    }
    Ok((regs, includes))
}

pub fn fetch_target_xml(client: &mut RspClient) -> Result<Option<Vec<XmlReg>>, String> {
    if !client.features.has_target_xml {
        return Ok(None);
    }
    let Some(root_bytes) = client.qxfer_read("features", "target.xml")? else {
        return Ok(None);
    };
    let root_xml = std::str::from_utf8(&root_bytes)
        .map_err(|e| format!("target.xml is not valid UTF-8: {e}"))?;
    let mut next_regnum = 0usize;
    let mut regs = Vec::new();
    let mut seen_includes = std::collections::BTreeSet::new();
    let (root_regs, includes) = parse_target_xml_bytes(root_xml, &mut next_regnum)?;
    regs.extend(root_regs);
    let mut queue = std::collections::VecDeque::from(includes);
    let mut fetched = 0usize;
    while let Some(href) = queue.pop_front() {
        if !seen_includes.insert(href.clone()) {
            continue;
        }
        fetched += 1;
        if fetched > MAX_XML_INCLUDES {
            return Err("target.xml xi:include limit exceeded".into());
        }
        let Some(inc_bytes) = client.qxfer_read("features", &href)? else {
            continue;
        };
        let inc_xml = std::str::from_utf8(&inc_bytes)
            .map_err(|e| format!("target XML include {href:?} is not valid UTF-8: {e}"))?;
        let (inc_regs, more) = parse_target_xml_bytes(inc_xml, &mut next_regnum)?;
        if regs.len() + inc_regs.len() > MAX_XML_REGS {
            return Err("target.xml total register count exceeded".into());
        }
        regs.extend(inc_regs);
        for m in more {
            queue.push_back(m);
        }
    }
    Ok(Some(regs))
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
