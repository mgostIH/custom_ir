//! Qualified names of mangled C++ (and legacy Rust) symbols, for lookups such as
//! `Class::method`. Only the scope and function name are decoded, never the
//! signature: a name this does not fully understand (templates, operators other
//! than constructors and destructors, back-references, local entities,
//! substitutions) has no qualified form, and lookups fall back to substrings.

/// Scope components, outermost first, ending with the function's own name.
pub fn qualified(symbol: &str) -> Option<Vec<String>> {
    if let Some(rest) = symbol.strip_prefix('?') {
        msvc(rest)
    } else {
        itanium(symbol.strip_prefix("_Z").or_else(|| symbol.strip_prefix("__Z"))?)
    }
}

/// The `::`-separated components of a lookup, if it names a scope.
pub fn query_path(value: &str) -> Option<Vec<&str>> {
    let parts: Vec<_> = value.split("::").collect();
    (parts.len() > 1 && parts.iter().all(|part| !part.is_empty())).then_some(parts)
}

/// Whether `symbol`'s qualified name ends with the components of `path`.
pub fn matches(symbol: &str, path: &[&str]) -> bool {
    qualified(symbol).is_some_and(|name| {
        name.len() >= path.len() && name[name.len() - path.len()..].iter().zip(path).all(|(a, b)| a == b)
    })
}

/// `?name@Scope@Outer@@<type>`: innermost component first, `@@` ends the
/// name. `??0`/`??1` name a constructor/destructor of the first scope.
fn msvc(rest: &str) -> Option<Vec<String>> {
    let (special, mut rest) = match rest.strip_prefix('?') {
        Some(op) => (Some(*op.as_bytes().first()?), op.get(1..)?),
        None => (None, rest),
    };
    let mut parts: Vec<String> = Vec::new();
    loop {
        let (part, next) = rest.split_once('@')?;
        rest = next;
        if part.is_empty() {
            break;
        }
        let identifier = part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$');
        if !identifier || part.as_bytes()[0].is_ascii_digit() {
            return None;
        }
        parts.push(part.to_owned());
    }
    match special {
        None if !parts.is_empty() => {}
        Some(b'0') => parts.insert(0, parts.first()?.clone()),
        Some(b'1') => parts.insert(0, format!("~{}", parts.first()?)),
        None | Some(_) => return None,
    }
    parts.reverse();
    Some(parts)
}

/// `_Z[St]<len><id>` or `_ZN[qualifiers][St]<len><id>...E`, with `C1`-`C3` and
/// `D0`-`D2` for constructors and destructors. A legacy Rust symbol (a nested
/// name with nothing after its `E`) drops its trailing hash component (`h` and
/// 16 hex digits); a C++ name always continues with its parameter types.
fn itanium(rest: &str) -> Option<Vec<String>> {
    let bytes = rest.as_bytes();
    let mut parts: Vec<String> = Vec::new();
    let source_name = |at: &mut usize, parts: &mut Vec<String>| {
        let digits = bytes[*at..].iter().take_while(|b| b.is_ascii_digit()).count();
        let len: usize = rest.get(*at..*at + digits)?.parse().ok()?;
        let start = *at + digits;
        parts.push(rest.get(start..start.checked_add(len)?)?.to_owned());
        *at = start + len;
        Some(())
    };
    let std = |at: &mut usize, parts: &mut Vec<String>| {
        if rest[*at..].starts_with("St") {
            parts.push("std".to_owned());
            *at += 2;
        }
    };
    let mut at = 0;
    if bytes.first() != Some(&b'N') {
        std(&mut at, &mut parts);
        source_name(&mut at, &mut parts)?;
        // A template argument list follows an unscoped template name.
        return (bytes.get(at) != Some(&b'I')).then_some(parts);
    }
    at = 1;
    while matches!(bytes.get(at), Some(b'r' | b'V' | b'K' | b'R' | b'O')) {
        at += 1;
    }
    std(&mut at, &mut parts);
    loop {
        match bytes.get(at) {
            Some(b'0'..=b'9') => source_name(&mut at, &mut parts)?,
            Some(b'C') if matches!(bytes.get(at + 1), Some(b'1'..=b'3')) => {
                parts.push(parts.last()?.clone());
                at += 2;
            }
            Some(b'D') if matches!(bytes.get(at + 1), Some(b'0'..=b'2')) => {
                parts.push(format!("~{}", parts.last()?));
                at += 2;
            }
            Some(b'E') => break,
            _ => return None,
        }
    }
    if parts.len() > 1 && at + 1 == bytes.len()
        && let Some(hash) = parts.last().and_then(|last| last.strip_prefix('h'))
        && hash.len() == 16
        && hash.bytes().all(|b| b.is_ascii_hexdigit())
    {
        parts.pop();
    }
    (!parts.is_empty()).then_some(parts)
}

#[cfg(test)]
mod tests {
    use super::{matches, qualified, query_path};

    fn path(parts: &[&str]) -> Option<Vec<String>> {
        Some(parts.iter().map(|&s| s.to_owned()).collect())
    }

    #[test]
    fn msvc_members_constructors_and_destructors() {
        assert_eq!(qualified("?setPosition@CCNode@cocos2d@@UEAAXAEBVCCPoint@2@@Z"), path(&["cocos2d", "CCNode", "setPosition"]));
        assert_eq!(qualified("??0CCNode@cocos2d@@QEAA@XZ"), path(&["cocos2d", "CCNode", "CCNode"]));
        assert_eq!(qualified("??1CCNode@cocos2d@@UEAA@XZ"), path(&["cocos2d", "CCNode", "~CCNode"]));
        assert_eq!(qualified("?create@CCSprite@cocos2d@@SAPEAV12@XZ"), path(&["cocos2d", "CCSprite", "create"]));
        assert_eq!(qualified("?free_function@@YAXXZ"), path(&["free_function"]));
        // Operators, templates, back-references and malformed names have no qualified form.
        assert_eq!(qualified("??2@YAPEAX_K@Z"), None);
        assert_eq!(qualified("??_7CCNode@cocos2d@@6B@"), None);
        assert_eq!(qualified("?push@?$vector@H@std@@QEAAXH@Z"), None);
        assert_eq!(qualified("?f@1@@YAXXZ"), None);
        assert_eq!(qualified("?f@"), None);
        assert_eq!(qualified("?@@YAXXZ"), None);
    }

    #[test]
    fn itanium_and_legacy_rust_names() {
        assert_eq!(qualified("_ZN7cocos2d6CCNode11setPositionERKNS_7CCPointE"), path(&["cocos2d", "CCNode", "setPosition"]));
        assert_eq!(qualified("_ZNK6Widget4sizeEv"), path(&["Widget", "size"]));
        assert_eq!(qualified("_ZN6WidgetC2Ei"), path(&["Widget", "Widget"]));
        assert_eq!(qualified("_ZN6WidgetD0Ev"), path(&["Widget", "~Widget"]));
        assert_eq!(qualified("_ZNSt6vector4sizeEv"), path(&["std", "vector", "size"]));
        assert_eq!(qualified("_ZSt4swapRiS_"), path(&["std", "swap"]));
        assert_eq!(qualified("_Z3fooi"), path(&["foo"]));
        assert_eq!(qualified("_ZN4core3ptr13drop_in_place17h0123456789abcdefE"), path(&["core", "ptr", "drop_in_place"]));
        // A C++ member that looks like a Rust hash keeps it; unscoped templates are refused.
        assert_eq!(qualified("_ZN2ns6Widget17h0123456789abcdefEv"), path(&["ns", "Widget", "h0123456789abcdef"]));
        assert_eq!(qualified("_ZSt3fooIiEvv"), None);
        assert_eq!(qualified("_ZN6WidgetIiE4sizeEv"), None);
        assert_eq!(qualified("_ZN3foo99barE"), None);
        assert_eq!(qualified("_ZTV6Widget"), None);
        assert_eq!(qualified("setPosition"), None);
    }

    #[test]
    fn a_path_matches_whole_trailing_components_only() {
        let lookup = query_path("CCNode::setPosition").expect("a scoped lookup");
        assert!(matches("?setPosition@CCNode@cocos2d@@UEAAXAEBVCCPoint@2@@Z", &lookup));
        assert!(matches("_ZN7cocos2d6CCNode11setPositionERKNS_7CCPointE", &lookup));
        assert!(!matches("?offsetPosition@CCNode@cocos2d@@QEAAXXZ", &lookup));
        assert!(!matches("?setPosition@CCNodeRGBA@cocos2d@@UEAAXAEBVCCPoint@2@@Z", &lookup));
        assert!(!matches("?setPosition@CCNode@@UEAAXXZ", &query_path("cocos2d::CCNode::setPosition").expect("scoped")));
        assert_eq!(query_path("setPosition"), None);
        assert_eq!(query_path("::setPosition"), None);
    }
}
