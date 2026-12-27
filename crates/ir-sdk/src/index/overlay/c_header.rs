//! Bounded parser for ordinary named C structs with explicit scalar, array,
//! pointer and earlier named struct types. No C preprocessing or guessing.
use std::collections::BTreeMap;

use ir_index::overlay::{EnumDef, OverlayProvenance, Stamped, StructDef, StructField};

pub(super) const MAX_BYTES: usize = 1 << 20;
const MAX_TOKENS: usize = 100_000;

fn tokens_with_warnings(input: &str) -> Result<(Vec<&str>, Vec<String>), String> {
    if input.len() > MAX_BYTES {
        return Err("C header exceeds 1 MiB".into());
    }
    if input
        .as_bytes()
        .windows(3)
        .any(|w| w.starts_with(b"??") && b"=/'()!<>-".contains(&w[2]))
    {
        return Err("unsupported C trigraph".into());
    }
    if input.contains("\\\n") || input.contains("\\\r") {
        return Err("unsupported C line splice".into());
    }
    let mut result = Vec::new();
    let mut warnings = Vec::new();
    let mut at_line_start = true;
    let mut ifndef_guards: Vec<String> = Vec::new();
    let mut rest = input;
    while !rest.is_empty() {
        let ws = rest.bytes().take_while(|b| b.is_ascii_whitespace()).count();
        if ws > 0 {
            if rest.as_bytes()[..ws]
                .iter()
                .any(|&b| b == b'\n' || b == b'\r')
            {
                at_line_start = true;
            }
            rest = &rest[ws..];
            continue;
        }
        let Some(&first) = rest.as_bytes().first() else {
            break;
        };
        let take = if let Some(comment) = rest.strip_prefix("/*") {
            let end = comment.find("*/").ok_or("unterminated block comment")?;
            if comment.as_bytes()[..end]
                .iter()
                .any(|&b| b == b'\n' || b == b'\r')
            {
                at_line_start = true;
            }
            rest = &comment[end + 2..];
            continue;
        } else if first == b'#' && at_line_start {
            let line = rest.lines().next().unwrap_or("");
            let trimmed = line[1..].trim_start();
            let kw = trimmed
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()
                .unwrap_or("");
            let arg_text = trimmed[kw.len()..]
                .split_once("/*")
                .map_or(&trimmed[kw.len()..], |(b, _)| b)
                .trim();
            let is_guard_define = kw == "define"
                && identifier(arg_text)
                && ifndef_guards.iter().any(|g| g == arg_text);
            if kw == "ifndef" || kw == "endif" || is_guard_define {
                if kw == "ifndef" {
                    if ifndef_guards.len() >= 64 {
                        return Err("C #ifndef nesting overflow".into());
                    }
                    let guard = arg_text.split_whitespace().next().unwrap_or("");
                    ifndef_guards.push(guard.to_string());
                } else if kw == "endif" && ifndef_guards.pop().is_none() {
                    return Err("unmatched #endif without preceding #ifndef".into());
                }
                let warn_line = line
                    .split_once("/*")
                    .map_or(line, |(before, _)| before.trim_end());
                warnings.push(format!(
                    "skipped preprocessor directive: {}",
                    warn_line.chars().take(80).collect::<String>()
                ));
                // If a block comment opens on this directive line, let the main loop tokenize
                // it so multiline comment state is never discarded across directives.
                if let Some(pos) = line.find("/*") {
                    rest = &rest[pos..];
                    at_line_start = false;
                } else {
                    rest = rest.split_once(['\r', '\n']).map_or("", |(_, next)| next);
                    at_line_start = true;
                }
                continue;
            }
            return Err(format!(
                "unsupported C preprocessor directive: {}",
                line.chars().take(80).collect::<String>()
            ));
        } else if first == b'#' || rest.starts_with("%:") {
            return Err(format!(
                "unsupported C preprocessor directive: {}",
                rest.lines()
                    .next()
                    .unwrap_or("")
                    .chars()
                    .take(80)
                    .collect::<String>()
            ));
        } else if rest.starts_with("//") {
            rest = rest.split_once(['\r', '\n']).map_or("", |(_, next)| next);
            at_line_start = true;
            continue;
        } else if first.is_ascii_alphanumeric() || first == b'_' {
            rest.bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count()
        } else if first == b'"' || first == b'\'' {
            let mut escaped = false;
            rest.bytes()
                .enumerate()
                .skip(1)
                .find_map(|(i, b)| {
                    let hit = b == first && !escaped;
                    escaped = b == b'\\' && !escaped;
                    hit.then_some(i + 1)
                })
                .ok_or("unterminated C literal")?
        } else {
            rest.chars().next().expect("nonempty").len_utf8()
        };
        at_line_start = false;
        if matches!(&rest[..take], "_Pragma" | "__pragma") {
            return Err(format!("unsupported C pragma operator {}", &rest[..take]));
        }
        if matches!(
            &rest[..take],
            "__attribute__" | "__attribute" | "_Alignas" | "alignas" | "__declspec"
        ) {
            return Err(format!("unsupported C layout attribute {}", &rest[..take]));
        }
        result.push(&rest[..take]);
        if result.len() > MAX_TOKENS {
            return Err(format!(
                "C header exceeds {MAX_TOKENS} tokens; import a smaller set of declarations"
            ));
        }
        rest = &rest[take..];
    }
    if !ifndef_guards.is_empty() {
        return Err("unterminated #ifndef without matching #endif".into());
    }
    Ok((result, warnings))
}

fn identifier(token: &str) -> bool {
    token
        .as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && token
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn count(raw: &str) -> Option<u64> {
    let raw = raw.trim_end_matches(['u', 'U', 'l', 'L']);
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else if raw.len() > 1 && raw.starts_with('0') {
        u64::from_str_radix(raw, 8).ok()
    } else {
        raw.parse().ok()
    }
}

fn align(offset: u64, align: u64) -> Result<u64, String> {
    offset
        .checked_add((align - offset % align) % align)
        .ok_or_else(|| "C struct size overflow".into())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Abi {
    Win64,
    Sysv,
    Aapcs,
    O32,
}

impl Abi {
    pub(super) fn ptr(self) -> u64 {
        match self {
            Self::Win64 | Self::Sysv => 8,
            Self::Aapcs | Self::O32 => 4,
        }
    }
}

fn scalar(
    ty: &[&str],
    ptr_bytes: u64,
    abi: Option<Abi>,
    known: &BTreeMap<String, (u64, u64)>,
) -> Option<(u64, u64)> {
    let bytes = match ty {
        ["struct", name] => return known.get(*name).copied(),
        ["uint8_t" | "int8_t" | "char" | "_Bool" | "bool"] | ["signed" | "unsigned", "char"] => 1,
        ["uint16_t" | "int16_t" | "short"]
        | ["short", "int"]
        | ["signed" | "unsigned", "short"]
        | ["signed" | "unsigned", "short", "int"] => 2,
        ["uint32_t" | "int32_t" | "int" | "signed" | "unsigned" | "float"]
        | ["signed" | "unsigned", "int"] => 4,
        ["uint64_t" | "int64_t" | "double"]
        | ["long", "long"]
        | ["long", "long", "int"]
        | ["signed" | "unsigned", "long", "long"]
        | ["signed" | "unsigned", "long", "long", "int"] => 8,
        ["size_t" | "ssize_t" | "uintptr_t" | "intptr_t" | "ptrdiff_t"] => ptr_bytes,
        ["long"]
        | ["long", "int"]
        | ["signed" | "unsigned", "long"]
        | ["signed" | "unsigned", "long", "int"] => {
            if abi == Some(Abi::Sysv) {
                8
            } else {
                4
            }
        }
        _ => return None,
    };
    Some((
        bytes,
        if abi.is_some() {
            bytes
        } else {
            bytes.min(ptr_bytes)
        },
    ))
}

struct Field<'a> {
    name: &'a str,
    size: u64,
    align: u64,
    type_hint: String,
}

fn field<'a>(
    mut decl: &[&'a str],
    ptr_bytes: u64,
    abi: Option<Abi>,
    known: &BTreeMap<String, (u64, u64)>,
) -> Result<Field<'a>, String> {
    let mut arrays = 1u64;
    let original = decl;
    while let [before @ .., "[", length, "]"] = decl {
        let len = count(length).filter(|n| *n > 0).ok_or_else(|| {
            format!("unsupported array length {length:?}; use a positive integer literal")
        })?;
        arrays = arrays.checked_mul(len).ok_or("C array size overflow")?;
        decl = before;
    }
    let [base @ .., name] = decl else {
        return Err("empty member declaration".into());
    };
    if !identifier(name) {
        return Err(format!("unsupported member declaration {decl:?}"));
    }
    let ty: Vec<_> = base
        .iter()
        .copied()
        .filter(|s| !matches!(*s, "const" | "volatile" | "restrict"))
        .collect();
    let result = if let Some(star) = ty.iter().position(|&s| s == "*") {
        if star == 0
            || !ty[..star].iter().all(|s| identifier(s))
            || !ty[star..].iter().all(|&s| s == "*")
        {
            return Err(format!("unsupported pointer member declaration {decl:?}"));
        }
        Some((ptr_bytes, ptr_bytes))
    } else {
        if ty.contains(&"long") && abi.is_none() {
            return Err("C long and long long fields require --abi or a guest image".into());
        }
        scalar(&ty, ptr_bytes, abi, known)
    };
    let (size, align) = result.ok_or_else(|| format!("unsupported member type {ty:?}"))?;
    let size = size.checked_mul(arrays).ok_or("C field size overflow")?;
    let mut type_hint = base.join(" ");
    for token in &original[decl.len()..] {
        type_hint.push_str(token);
    }
    Ok(Field {
        name,
        size,
        align,
        type_hint,
    })
}

fn skip_balanced_braces<'a>(body: &'a [&'a str], label: &str) -> Result<&'a [&'a str], String> {
    let mut depth = 1usize;
    for (idx, &token) in body.iter().enumerate() {
        match token {
            "{" => {
                depth = depth
                    .checked_add(1)
                    .ok_or_else(|| format!("enum nesting overflow in {label}"))?
            }
            "}" => {
                depth -= 1;
                if depth == 0 {
                    return Ok(&body[idx + 1..]);
                }
            }
            _ => {}
        }
    }
    Err(format!("unterminated {label}"))
}

fn parse_enum_int(expr: &[&str]) -> Option<(i128, u64, bool)> {
    match expr {
        [tok] => {
            let v = count(tok)?;
            Some((i128::from(v), v, false))
        }
        ["-", tok] => {
            let v = count(tok)?;
            let neg = -i128::from(v);
            let min_i64 = i128::from(i64::MIN);
            if neg < min_i64 {
                return None;
            }
            Some((neg, (neg as i64) as u64, true))
        }
        _ => None,
    }
}

fn parse_simple_enum(name: &str, body: &[&str]) -> Result<Option<EnumDef>, String> {
    let close = body
        .iter()
        .position(|&t| t == "}")
        .ok_or_else(|| format!("unterminated enum {name}"))?;
    let members_tok = &body[..close];
    if members_tok.is_empty() {
        return Ok(None);
    }
    let mut raw_members: Vec<(&str, i128, bool)> = Vec::new();
    let mut next_val: i128 = 0;
    let mut any_neg = false;
    let mut max_u64 = 0u64;
    let mut min_i128 = 0i128;
    let items: Vec<_> = members_tok.split(|&t| t == ",").collect();
    for (idx, item) in items.iter().enumerate() {
        if item.is_empty() {
            // Only a single trailing comma is valid C syntax.
            if idx + 1 == items.len() {
                continue;
            }
            return Err(format!("enum {name}: empty enumerator item"));
        }
        let (m_name, val, neg) = if let [m_name, "=", expr @ ..] = *item {
            if !identifier(m_name) {
                return Ok(None);
            }
            let Some((signed, raw_u64, is_neg)) = parse_enum_int(expr) else {
                return Ok(None);
            };
            if !is_neg {
                max_u64 = max_u64.max(raw_u64);
            }
            (m_name, signed, is_neg)
        } else if let [m_name] = *item {
            if !identifier(m_name) {
                return Ok(None);
            }
            if next_val < i128::from(i64::MIN) || next_val > i128::from(u64::MAX) {
                return Err(format!(
                    "enum {name}: implicit enumerator `{m_name}` overflows 64-bit integer range"
                ));
            }
            if next_val >= 0 {
                max_u64 = max_u64.max(next_val as u64);
            }
            (m_name, next_val, next_val < 0)
        } else {
            return Ok(None);
        };
        any_neg |= neg;
        min_i128 = min_i128.min(val);
        next_val = val
            .checked_add(1)
            .ok_or_else(|| format!("enum {name} enumerator overflow"))?;
        raw_members.push((*m_name, val, neg));
    }
    if raw_members.is_empty() {
        return Ok(None);
    }
    let width = if any_neg {
        if min_i128 >= i128::from(i8::MIN)
            && raw_members
                .iter()
                .all(|(_, v, _)| *v <= i128::from(i8::MAX))
        {
            8
        } else if min_i128 >= i128::from(i16::MIN)
            && raw_members
                .iter()
                .all(|(_, v, _)| *v <= i128::from(i16::MAX))
        {
            16
        } else if min_i128 >= i128::from(i32::MIN)
            && raw_members
                .iter()
                .all(|(_, v, _)| *v <= i128::from(i32::MAX))
        {
            32
        } else {
            64
        }
    } else if max_u64 <= u64::from(u8::MAX) {
        8
    } else if max_u64 <= u64::from(u16::MAX) {
        16
    } else if max_u64 <= u64::from(u32::MAX) {
        32
    } else {
        64
    };
    let mask = if width == 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    };
    let mut members = BTreeMap::new();
    for (m_name, val, _) in raw_members {
        let bits = (val as i64 as u64) & mask;
        if let Some(prev) = members.insert(
            bits,
            Stamped::new(m_name.to_owned(), OverlayProvenance::Imported),
        ) {
            return Err(format!(
                "enum {name}: duplicate value {bits:#x} for `{}` and `{m_name}`",
                prev.value
            ));
        }
    }
    Ok(Some(EnumDef {
        width,
        bitflags: false,
        members,
    }))
}

pub(super) type ParsedHeader = (
    BTreeMap<String, StructDef>,
    BTreeMap<String, EnumDef>,
    Vec<String>,
);

pub(super) fn parse_all_with_warnings(
    text: &str,
    ptr_bytes: u64,
    abi: Option<Abi>,
) -> Result<ParsedHeader, String> {
    let (tokens, mut warnings) = tokens_with_warnings(text)?;
    let mut structs = BTreeMap::new();
    let mut enums = BTreeMap::new();
    let mut known = BTreeMap::new();
    let mut rest = tokens.as_slice();
    while !rest.is_empty() {
        if let ["typedef", "enum", "{", body @ ..] = rest {
            let after = skip_balanced_braces(body, "typedef enum")?;
            if let [alias, ";", tail @ ..] = after
                && identifier(alias)
            {
                if let Some(def) = parse_simple_enum(alias, body)? {
                    if enums.insert((*alias).into(), def).is_some() {
                        return Err(format!("duplicate C enum {alias}"));
                    }
                } else {
                    warnings.push(format!("skipped C enum declaration `{alias}` (unsupported complex enumerator expression)"));
                }
                rest = tail;
                continue;
            }
            rest = after;
            warnings.push(
                "skipped typedef anonymous C enum declaration (unsupported trailing syntax)".into(),
            );
            continue;
        }
        if let ["enum", name, "{", body @ ..] = rest
            && identifier(name)
        {
            let after = skip_balanced_braces(body, &format!("enum {name}"))?;
            if let Some(def) = parse_simple_enum(name, body)? {
                if enums.insert((*name).into(), def).is_some() {
                    return Err(format!("duplicate C enum {name}"));
                }
            } else {
                warnings.push(format!("skipped C enum declaration `{name}` (unsupported complex enumerator expression)"));
            }
            rest = after;
            continue;
        }
        if let ["enum", "{", body @ ..] = rest {
            rest = skip_balanced_braces(body, "anonymous C enum")?;
            warnings.push(
                "skipped anonymous C enum declaration (unnamed enums cannot be imported)".into(),
            );
            continue;
        }
        if let ["struct", name, "{", body @ ..] = rest {
            if !identifier(name) {
                return Err("invalid C structure name".into());
            }
            let close = body
                .iter()
                .position(|&token| token == "}")
                .ok_or_else(|| format!("unterminated struct {name}"))?;
            let members = &body[..close];
            rest = &body[close + 1..];
            if !matches!(rest, [";", ..] | [_, ";", ..]) {
                return Err(format!(
                    "unsupported layout or declaration after struct {name}"
                ));
            }
            if members.last() != Some(&";") {
                return Err(format!("missing member semicolon in struct {name}"));
            }
            let mut fields = Vec::new();
            let (mut offset, mut max_align) = (0, 1);
            for decl in members[..members.len() - 1].split(|&token| token == ";") {
                let Field {
                    name: field_name,
                    size,
                    align: field_align,
                    type_hint,
                } = field(decl, ptr_bytes, abi, &known)
                    .map_err(|e| format!("struct {name}: {e}"))?;
                offset = align(offset, field_align)?;
                let width = size
                    .checked_mul(8)
                    .and_then(|bits| u16::try_from(bits).ok())
                    .ok_or_else(|| {
                        format!(
                            "struct {name}: field {field_name} exceeds the 8191-byte overlay limit"
                        )
                    })?;
                fields.push(StructField {
                    offset: i64::try_from(offset)
                        .map_err(|_| "C field offset exceeds overlay limit")?,
                    width,
                    name: field_name.into(),
                    type_hint: Some(type_hint),
                    enum_ref: None,
                    comment: None,
                    provenance: OverlayProvenance::Imported,
                });
                offset = offset.checked_add(size).ok_or("C struct size overflow")?;
                max_align = max_align.max(field_align);
            }
            let size = align(offset, max_align)?;
            if known.insert((*name).into(), (size, max_align)).is_some() {
                return Err(format!("duplicate C struct {name}"));
            }
            structs.insert(
                (*name).into(),
                StructDef {
                    size: Some(ir_index::overlay::Stamped::new(
                        size,
                        OverlayProvenance::Imported,
                    )),
                    fields: fields
                        .into_iter()
                        .map(|mut f| {
                            f.provenance = OverlayProvenance::Imported;
                            f
                        })
                        .collect(),
                },
            );
            continue;
        }
        // Warn when skipping a top-level function prototype declaration ending in `;`.
        if let Some(semi) = rest.iter().position(|&t| t == ";")
            && let Some(lparen) = rest[..semi].iter().position(|&t| t == "(")
            && lparen >= 2
            && identifier(rest[lparen - 1])
            && rest[..semi].contains(&")")
            && !rest[..semi].contains(&"{")
        {
            let fn_name = rest[lparen - 1];
            warnings.push(format!("skipped C function prototype `{fn_name}`"));
            rest = &rest[semi + 1..];
            continue;
        }
        rest = &rest[1..];
    }
    if structs.is_empty() && enums.is_empty() {
        if !warnings.is_empty() {
            return Err(format!(
                "no supported named C struct or enum definitions ({})",
                warnings.join("; ")
            ));
        }
        return Err("no supported named C struct or enum definitions".into());
    }
    Ok((structs, enums, warnings))
}

#[cfg(test)]
pub(super) fn parse_with_warnings(
    text: &str,
    ptr_bytes: u64,
    abi: Option<Abi>,
) -> Result<(BTreeMap<String, StructDef>, Vec<String>), String> {
    parse_all_with_warnings(text, ptr_bytes, abi).map(|(structs, _, warnings)| (structs, warnings))
}

#[cfg(test)]
pub(super) fn parse(
    text: &str,
    ptr_bytes: u64,
    abi: Option<Abi>,
) -> Result<BTreeMap<String, StructDef>, String> {
    parse_with_warnings(text, ptr_bytes, abi).map(|(structs, _)| structs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn natural_struct_layouts_and_comments() {
        let header =
            "struct Foo { uint32_t x; /* gap */ int64_t y;\nvoid *ptr; uint8_t bytes[16]; };";
        for (ptr, size, offsets) in [(8, 40, [0, 8, 16, 24]), (4, 32, [0, 4, 12, 16])] {
            let layouts = parse(header, ptr, None).expect("parse supported C struct");
            let def = &layouts["Foo"];
            assert_eq!(def.size.as_ref().map(|s| s.value), Some(size));
            assert_eq!(
                def.size.as_ref().map(|s| s.provenance),
                Some(OverlayProvenance::Imported)
            );
            assert_eq!(
                def.fields.iter().map(|f| f.offset).collect::<Vec<_>>(),
                offsets
            );
            assert_eq!(def.fields[3].width, 128);
        }
    }

    #[test]
    fn rejects_line_splices_inside_line_comments() {
        for newline in ["\r", "\n", "\r\n"] {
            let header = format!("struct X {{{newline}// comment \\{newline}int x;{newline}}};");
            assert_eq!(
                parse(&header, 8, None).expect_err("line splice"),
                "unsupported C line splice"
            );
        }
    }

    #[test]
    fn rejects_layouts_it_cannot_establish() {
        for header in [
            "struct X { char field[SIZE]; };",
            "struct X { unsigned x:2; };",
            "struct X { mystery field; };",
            "struct X { int x;",
            "/* unterminated",
            "struct X { char data[8192]; };",
        ] {
            assert!(parse(header, 8, None).is_err(), "{header}");
        }
    }
}

#[cfg(test)]
#[test]
fn directives_fail_closed_and_abi_controls_long_layout() {
    let header = "struct Test { char pad; long word; char next; long long wide; };";
    for (abi, offsets) in [
        (Abi::Win64, [0, 4, 8, 16]),
        (Abi::Sysv, [0, 8, 16, 24]),
        (Abi::Aapcs, [0, 4, 8, 16]),
        (Abi::O32, [0, 4, 8, 16]),
    ] {
        let parsed = parse(header, abi.ptr(), Some(abi)).expect("ABI layout");
        assert_eq!(
            parsed["Test"]
                .fields
                .iter()
                .map(|f| f.offset)
                .collect::<Vec<_>>(),
            offsets
        );
    }
    assert!(parse(header, 8, None).is_err());
    for prelude in [
        "#pragma pack(1)",
        "#include <stdint.h>",
        "#if 0",
        "#define X 1",
        "_Alignas(16)",
        "%:pragma pack(1)",
        "_Pragma(\"pack(1)\")",
        "__pragma(pack(1))",
        "// comment \\\n%:pragma pack(1)",
    ] {
        assert!(parse(&format!("{prelude}\n{header}"), 8, Some(Abi::Sysv)).is_err());
    }
    let (parsed_inc, inc_warnings) = parse_with_warnings(
        &format!("#ifndef TEST_H\nint helper(int a);\n{header}\n#endif\n"),
        8,
        Some(Abi::Sysv),
    )
    .expect("non-fatal warnings for balanced #ifndef/#endif/prototype");
    assert!(parsed_inc.contains_key("Test"));
    assert!(
        inc_warnings.iter().any(|w| w.contains("#ifndef")),
        "{inc_warnings:?}"
    );
    assert!(
        inc_warnings.iter().any(|w| w.contains("#endif")),
        "{inc_warnings:?}"
    );
    assert!(
        inc_warnings.iter().any(|w| w.contains("helper")),
        "{inc_warnings:?}"
    );
    assert!(
        parse_with_warnings(&format!("#ifndef UNCLOSED\n{header}"), 8, Some(Abi::Sysv)).is_err()
    );
    assert!(parse_with_warnings(&format!("#endif\n{header}"), 8, Some(Abi::Sysv)).is_err());
    assert!(
        parse_all_with_warnings("enum Wrap { Z = 0, A = 0xffffffffffffffff, B };", 8, None)
            .is_err()
    );
    assert!(parse_all_with_warnings("enum Empty { A = 1, , B = 2 };", 8, None).is_err());
    assert!(parse_all_with_warnings("enum Dup { A = 1, B = 1 };", 8, None).is_err());
    let error = parse(
        &format!("// comment\r#pragma pack(1)\r{header}"),
        8,
        Some(Abi::Sysv),
    )
    .expect_err("bare CR ends the line comment");
    assert!(
        error.starts_with("unsupported C preprocessor directive: #pragma pack(1)"),
        "{error}"
    );
    for symbol in "=/'()!<>-".chars() {
        assert!(
            parse(&format!("/* ??{symbol} */\n{header}"), 8, None)
                .expect_err("trigraph")
                .contains("trigraph")
        );
    }
    let (structs, warnings) = parse_with_warnings(
        "enum Mode { MODE_A = sizeof(struct { int x; }), MODE_B = sizeof((int[1]){0}) };\nenum { ANON = 2 };\nstruct Pair { uint32_t a; uint32_t b; };",
        8,
        None,
    ).expect("struct imported with balanced enum warnings");
    assert!(structs.contains_key("Pair"));
    assert_eq!(warnings.len(), 2, "{warnings:?}");
    assert!(warnings[0].contains("Mode") && warnings[1].contains("anonymous"));
    let (structs, enums, enum_warnings) = parse_all_with_warnings(
        "enum Color { RED, GREEN = 5, BLUE = 0x10 };\ntypedef enum { ERR_NONE = 0, ERR_FAIL = -1 } ErrCode;\n",
        8,
        None,
    ).expect("simple enums imported");
    assert!(
        structs.is_empty() && enum_warnings.is_empty(),
        "{enum_warnings:?}"
    );
    assert_eq!(enums["Color"].width, 8);
    assert_eq!(enums["Color"].members[&0].value, "RED");
    assert_eq!(enums["Color"].members[&5].value, "GREEN");
    assert_eq!(enums["Color"].members[&16].value, "BLUE");
    assert_eq!(enums["ErrCode"].width, 8);
    assert_eq!(enums["ErrCode"].members[&0xff].value, "ERR_FAIL");
    let (_, only_enums, only_w) =
        parse_all_with_warnings("enum Only { ONE = 1 };", 8, None).expect("enum-only");
    assert_eq!(only_enums["Only"].members[&1].value, "ONE");
    assert!(only_w.is_empty());
}
