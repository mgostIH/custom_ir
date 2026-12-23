//! Pure byte decoding and hex encoding shared by image readers, pseudocode,
//! literal search, and evaluation previews. No loader or sandbox policy lives here.
use std::fmt::Write as _;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextEncoding {
    Utf8,
    Utf16Le,
    Utf16Be,
}

impl TextEncoding {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Utf8 => "utf8",
            Self::Utf16Le => "utf16le",
            Self::Utf16Be => "utf16be",
        }
    }

    pub const fn unit_bytes(self) -> usize {
        match self {
            Self::Utf8 => 1,
            Self::Utf16Le | Self::Utf16Be => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TerminatorPolicy {
    RequiredNul,
    BoundedPrefix,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecodePolicy {
    pub min_chars: usize,
    pub max_bytes: usize,
    pub terminator: TerminatorPolicy,
    pub allow_whitespace_controls: bool,
    pub reject_format_chars: bool,
}

impl DecodePolicy {
    pub const fn c_string(min_chars: usize, max_bytes: usize) -> Self {
        Self {
            min_chars,
            max_bytes,
            terminator: TerminatorPolicy::RequiredNul,
            allow_whitespace_controls: false,
            reject_format_chars: true,
        }
    }

    pub const fn preview_prefix(max_bytes: usize) -> Self {
        Self {
            min_chars: 0,
            max_bytes,
            terminator: TerminatorPolicy::BoundedPrefix,
            allow_whitespace_controls: true,
            reject_format_chars: true,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedText {
    pub text: String,
    /// Number of content bytes decoded (excluding any trailing NUL terminator).
    pub byte_len: usize,
    pub terminated: bool,
    pub truncated: bool,
    pub invalid_encoding: bool,
    pub control_char: bool,
}

/// Safe printable characters for terminal/MCP presentation (rejects controls and bidi/format code points).
pub fn is_safe_printable(ch: char) -> bool {
    !ch.is_control()
        && !matches!(
            ch,
            '\u{ad}'
                | '\u{61c}'
                | '\u{200b}'..='\u{200f}'
                | '\u{2028}'..='\u{202e}'
                | '\u{2060}'..='\u{206f}'
                | '\u{feff}'
                | '\u{fff9}'..='\u{fffb}'
                | '\u{e0000}'..='\u{e007f}'
        )
}

/// Printable characters allowing tab, newline, and carriage return (used by `BytePreview`).
pub fn is_eval_printable(ch: char) -> bool {
    !ch.is_control() || matches!(ch, '\t' | '\n' | '\r')
}

pub fn allows_char(ch: char, policy: DecodePolicy) -> bool {
    if policy.reject_format_chars && !is_safe_printable(ch) {
        return policy.allow_whitespace_controls && matches!(ch, '\t' | '\n' | '\r');
    }
    if policy.allow_whitespace_controls {
        is_eval_printable(ch)
    } else {
        !ch.is_control()
    }
}

pub fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        write!(out, "{byte:02x}").expect("writing to String");
    }
    out
}

/// Escape control, bidi, and format code points as `\u{...}` for terminal/MCP text output.
pub fn escape_safe_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if is_safe_printable(ch) {
            out.push(ch);
        } else {
            write!(out, "\\u{{{:x}}}", ch as u32).expect("writing to String");
        }
    }
    out
}

/// Decode a hex byte pattern (optional `0x` prefix and ASCII whitespace/underscores).
pub fn decode_hex_bytes(text: &str) -> Result<Vec<u8>, String> {
    let body = text
        .trim()
        .strip_prefix("0x")
        .or_else(|| text.trim().strip_prefix("0X"))
        .unwrap_or_else(|| text.trim());
    let compact: Vec<u8> = body
        .bytes()
        .filter(|b| !b.is_ascii_whitespace() && *b != b'_')
        .collect();
    if compact.is_empty() {
        return Err("hex byte pattern is empty".into());
    }
    if !compact.len().is_multiple_of(2) {
        return Err("hex byte pattern must contain an even number of hex digits".into());
    }
    let mut out = Vec::with_capacity(compact.len() / 2);
    for pair in compact.as_chunks::<2>().0 {
        let s = std::str::from_utf8(pair).map_err(|_| "invalid hex byte pattern".to_owned())?;
        let byte = u8::from_str_radix(s, 16)
            .map_err(|_| format!("invalid hex byte {s:?} in pattern"))?;
        out.push(byte);
    }
    Ok(out)
}

/// Zero-allocation NUL-terminated UTF-8 check for pseudocode readonly annotations.
pub fn decode_utf8_cstr_borrowed(bytes: &[u8], min_len: usize, max_len: usize) -> Option<&str> {
    let end = bytes.iter().take(max_len.saturating_add(1)).position(|&b| b == 0)?;
    if end < min_len {
        return None;
    }
    let text = std::str::from_utf8(&bytes[..end]).ok()?;
    text.chars().all(|c| !c.is_control()).then_some(text)
}

pub fn decode_text(bytes: &[u8], encoding: TextEncoding, policy: DecodePolicy) -> Option<DecodedText> {
    let unit = encoding.unit_bytes();
    let max_bytes = policy.max_bytes.saturating_sub(policy.max_bytes % unit);
    match policy.terminator {
        TerminatorPolicy::RequiredNul => {
            let scan_limit = bytes.len().min(max_bytes.saturating_add(unit));
            let slice = &bytes[..scan_limit];
            match encoding {
                TextEncoding::Utf8 => {
                    let end = slice.iter().position(|&b| b == 0)?;
                    if end > max_bytes {
                        return None;
                    }
                    let text = std::str::from_utf8(&slice[..end]).ok()?;
                    if text.chars().count() < policy.min_chars || !text.chars().all(|ch| allows_char(ch, policy)) {
                        return None;
                    }
                    Some(DecodedText {
                        text: text.to_owned(),
                        byte_len: end,
                        terminated: true,
                        truncated: false,
                        invalid_encoding: false,
                        control_char: false,
                    })
                }
                TextEncoding::Utf16Le | TextEncoding::Utf16Be => {
                    let chunks = slice.as_chunks::<2>().0;
                    let end_units = chunks.iter().position(|w| *w == [0, 0])?;
                    let byte_len = end_units * 2;
                    if byte_len > max_bytes {
                        return None;
                    }
                    let iter = chunks[..end_units].iter().copied().map(|w| match encoding {
                        TextEncoding::Utf16Le => u16::from_le_bytes(w),
                        TextEncoding::Utf16Be => u16::from_be_bytes(w),
                        TextEncoding::Utf8 => unreachable!(),
                    });
                    let text: String = char::decode_utf16(iter).collect::<Result<String, _>>().ok()?;
                    if text.chars().count() < policy.min_chars || !text.chars().all(|ch| allows_char(ch, policy)) {
                        return None;
                    }
                    Some(DecodedText {
                        text,
                        byte_len,
                        terminated: true,
                        truncated: false,
                        invalid_encoding: false,
                        control_char: false,
                    })
                }
            }
        }
        TerminatorPolicy::BoundedPrefix => {
            let clamped = &bytes[..bytes.len().min(max_bytes)];
            let mut text = String::new();
            let mut byte_len = 0usize;
            let mut terminated = false;
            let mut invalid_encoding = false;
            let mut control_char = false;
            match encoding {
                TextEncoding::Utf8 => {
                    let valid = match std::str::from_utf8(clamped) {
                        Ok(s) => s,
                        Err(err) => {
                            invalid_encoding = true;
                            std::str::from_utf8(&clamped[..err.valid_up_to()]).expect("valid UTF-8 prefix")
                        }
                    };
                    for ch in valid.chars() {
                        if ch == '\0' {
                            terminated = true;
                            invalid_encoding = false;
                            break;
                        }
                        if !allows_char(ch, policy) {
                            control_char = true;
                            invalid_encoding = false;
                            break;
                        }
                        text.push(ch);
                        byte_len += ch.len_utf8();
                    }
                }
                TextEncoding::Utf16Le | TextEncoding::Utf16Be => {
                    let (chunks, remainder) = clamped.as_chunks::<2>();
                    let iter = chunks.iter().copied().map(|w| match encoding {
                        TextEncoding::Utf16Le => u16::from_le_bytes(w),
                        TextEncoding::Utf16Be => u16::from_be_bytes(w),
                        TextEncoding::Utf8 => unreachable!(),
                    });
                    for decoded in char::decode_utf16(iter) {
                        match decoded {
                            Ok('\0') => {
                                terminated = true;
                                break;
                            }
                            Ok(ch) if !allows_char(ch, policy) => {
                                control_char = true;
                                break;
                            }
                            Ok(ch) => {
                                byte_len += ch.len_utf16() * 2;
                                text.push(ch);
                            }
                            Err(_) => {
                                invalid_encoding = true;
                                break;
                            }
                        }
                    }
                    if !terminated && !control_char && !invalid_encoding && !remainder.is_empty() {
                        invalid_encoding = true;
                    }
                }
            }
            if text.chars().count() < policy.min_chars {
                return None;
            }
            let truncated = bytes.len() > max_bytes && !terminated && !control_char && !invalid_encoding;
            Some(DecodedText {
                text,
                byte_len,
                terminated,
                truncated,
                invalid_encoding,
                control_char,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_utf8_utf16_hex_and_tracks_status() {
        assert_eq!(encode_hex(&[0x00, 0xab, 0xcd]), "00abcd");
        assert_eq!(decode_hex_bytes("0x00 ab_CD").expect("hex"), vec![0x00, 0xab, 0xcd]);
        assert!(decode_hex_bytes("abc").is_err());

        let c = decode_text(b"hello\0world", TextEncoding::Utf8, DecodePolicy::c_string(3, 32)).expect("cstr");
        assert_eq!((c.text.as_str(), c.byte_len, c.terminated, c.truncated), ("hello", 5, true, false));
        assert!(decode_text(b"no_nul", TextEncoding::Utf8, DecodePolicy::c_string(1, 32)).is_none());
        assert_eq!(decode_utf8_cstr_borrowed(b"abc\0", 3, 80), Some("abc"));
        assert_eq!(decode_utf8_cstr_borrowed(b"ab\0", 3, 80), None);

        let le = [b'H', 0, b'i', 0, 0, 0];
        let d_le = decode_text(&le, TextEncoding::Utf16Le, DecodePolicy::c_string(2, 16)).expect("utf16le");
        assert_eq!(d_le.text, "Hi");
        let be = [0, b'H', 0, b'i', 0, 0];
        let d_be = decode_text(&be, TextEncoding::Utf16Be, DecodePolicy::c_string(2, 16)).expect("utf16be");
        assert_eq!(d_be.text, "Hi");

        let bad = [b'a', b'b', 0xff, 0xfe];
        let p = decode_text(&bad, TextEncoding::Utf8, DecodePolicy::preview_prefix(8)).expect("invalid prefix");
        assert_eq!((p.text.as_str(), p.invalid_encoding, p.terminated), ("ab", true, false));

        let trunc = decode_text(b"abcdefgh", TextEncoding::Utf8, DecodePolicy::preview_prefix(4)).expect("truncated");
        assert_eq!((trunc.text.as_str(), trunc.truncated, trunc.terminated), ("abcd", true, false));

        let ctrl = decode_text(b"ok\x07x", TextEncoding::Utf8, DecodePolicy::preview_prefix(8)).expect("control");
        assert_eq!((ctrl.text.as_str(), ctrl.control_char), ("ok", true));
    }
}
