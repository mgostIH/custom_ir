//! Check the actual spelling, independently of the plan's def-use accounting.
//! Zoom headers need the same inventory: raw L1 boundary operands are not
//! necessarily mentioned by the displayed program.
use super::*;

#[derive(Default)]
struct Names<'a> {
    values: HashSet<u32>,
    definitions: HashSet<u32>,
    edited: HashSet<&'a str>,
}

fn scan(mut s: &str, edited: bool) -> Names<'_> {
    let mut names = Names::default();
    let mut pending = None;
    while let Some(&c) = s.as_bytes().first() {
        if s.starts_with("//") {
            s = s.split_once('\n').map_or("", |(_, rest)| rest);
        } else if let Some(comment) = s.strip_prefix("/*") {
            s = comment.split_once("*/").map_or("", |(_, rest)| rest);
        } else if c == b'"' {
            let mut quoted = s[1..].char_indices();
            s = loop {
                match quoted.next() {
                    Some((i, '"')) => break &s[i + 2..],
                    Some((_, '\\')) => { quoted.next(); }
                    Some(_) => {}
                    None => break "",
                }
            };
        } else if c.is_ascii_whitespace() {
            s = s.trim_ascii_start();
        } else {
            if let Some(id) = pending.take() && c == b':' {
                names.definitions.insert(id);
            }
            if c == b'%' {
                s = &s[1..];
                let digits = s.bytes().take_while(u8::is_ascii_digit).count();
                if let Ok(id) = s[..digits].parse() {
                    names.values.insert(id);
                    pending = Some(id);
                }
                s = &s[digits..];
            } else if c.is_ascii_alphanumeric() || c == b'_' {
                let len = s.bytes().take_while(|b| b.is_ascii_alphanumeric() || *b == b'_').count();
                if edited { names.edited.insert(&s[..len]); }
                s = &s[len..];
            } else {
                s = &s[s.chars().next().expect("nonempty").len_utf8()..];
            }
        }
    }
    names
}

pub(super) fn check<S, W>(text: &Text<'_, S, W>, body: &[u8]) -> io::Result<Vec<ExprId>> {
    let f = text.f;
    let mut names = scan(std::str::from_utf8(body).map_err(io::Error::other)?, !f.presentation.names.is_empty());
    let NodeKind::Function { parameters, .. } = &f.nodes[f.root.0].kind else { unreachable!() };
    for &p in parameters {
        if let Some(id) = f.expressions[p.0].value() { names.definitions.insert(id.0); }
    }
    let mut imports = Vec::new();
    if let Some(zoom) = text.view.zoom {
        for &id in &zoom.external_defs {
            let ExprKind::Value { id: value, definition, .. } = f.expressions[id.0].kind else { continue };
            if definition == DefSite::FunctionParam { continue; }
            let referenced = f.expression_name(id).map_or_else(
                || names.values.contains(&value.0), |name| names.edited.contains(name),
            );
            if referenced {
                imports.push(id);
                names.definitions.insert(value.0);
            }
        }
    }
    if let Some(id) = names.values.difference(&names.definitions).min() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("{}: unbound displayed SSA value %{id}", f.name())));
    }
    Ok(imports)
}

#[cfg(test)]
#[test]
fn ignores_comments_strings_and_hint_payloads_but_not_dangling_uses() {
    let names = scan(r#"%12 /* hint: %1 */: bv8 = *%9; // %9: bv64
        "%10 \" %11"(%12); /* %13 */"#, false);
    assert_eq!(names.values, HashSet::from([9, 12]));
    assert_eq!(names.definitions, HashSet::from([12]));
}
