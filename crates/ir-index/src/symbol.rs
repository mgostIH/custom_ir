//! Qualified scopes of mangled C++ and Rust symbols, for lookups such as
//! `Class::method`. This matches whole name components, not signatures or
//! Rust generic arguments. Unsupported encodings fall back to substrings.

mod v0;

/// Scope components, outermost first, ending with the function's own name.
pub fn qualified(symbol: &str) -> Option<Vec<String>> {
    let symbol = symbol.split_once('!').map_or(symbol, |(_, symbol)| symbol);
    if let Some(rest) = symbol.strip_prefix('?') {
        msvc(rest)
    } else if let Some(rest) = symbol.strip_prefix("_R").or_else(|| symbol.strip_prefix("__R")) {
        v0::qualified(rest)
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

/// A bounded MSVC x64 TypeDescriptor name. Decode the class/struct scope and
/// common template type arguments; unsupported encodings are not guessed.
pub(crate) fn msvc_rtti(text: &str) -> Option<String> {
    let mut input = text.strip_prefix(".?AV").or_else(|| text.strip_prefix(".?AU"))?;
    let name = msvc_type_scope(&mut input, 0)?;
    input.is_empty().then_some(name)
}

fn msvc_type_scope(input: &mut &str, depth: usize) -> Option<String> {
    if depth >= 8 { return None; }
    let mut parts = Vec::new();
    loop {
        if let Some(rest) = input.strip_prefix('@') {
            *input = rest;
            break;
        }
        let template = input.strip_prefix("?$");
        let (name, rest) = template.unwrap_or(input).split_once('@')?;
        if name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit())
            || !name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
        {
            return None;
        }
        *input = rest;
        let mut name = name.to_owned();
        if template.is_some() {
            name.push('<');
            name.push_str(&msvc_type_argument(input, depth + 1)?);
            while !input.starts_with('@') {
                name.push_str(", ");
                name.push_str(&msvc_type_argument(input, depth + 1)?);
            }
            *input = input.strip_prefix('@')?;
            name.push('>');
        }
        parts.push(name);
    }
    parts.reverse();
    (!parts.is_empty()).then(|| parts.join("::"))
}

fn msvc_type_argument(input: &mut &str, depth: usize) -> Option<String> {
    if depth >= 8 { return None; }
    let code = input.as_bytes().first().copied()?;
    *input = input.get(1..)?;
    let name = match code {
        b'U' | b'V' | b'T' => return msvc_type_scope(input, depth),
        b'W' => {
            *input = input.strip_prefix('4')?;
            return msvc_type_scope(input, depth);
        }
        b'P' | b'Q' | b'R' | b'S' | b'A' => {
            *input = input.strip_prefix('E').unwrap_or(input);
            let qualifier = input.as_bytes().first().copied()?;
            if !matches!(qualifier, b'A'..=b'D') { return None; }
            *input = input.get(1..)?;
            let mut ty = msvc_type_argument(input, depth + 1)?;
            if matches!(qualifier, b'B' | b'D') { ty.push_str(" const"); }
            if matches!(qualifier, b'C' | b'D') { ty.push_str(" volatile"); }
            ty.push(if code == b'A' { '&' } else { '*' });
            if matches!(code, b'Q' | b'S') { ty.push_str(" const"); }
            if matches!(code, b'R' | b'S') { ty.push_str(" volatile"); }
            return Some(ty);
        }
        b'X' => "void", b'D' => "char", b'C' => "signed char", b'E' => "unsigned char",
        b'F' => "short", b'G' => "unsigned short", b'H' => "int", b'I' => "unsigned int",
        b'J' => "long", b'K' => "unsigned long", b'M' => "float", b'N' => "double", b'O' => "long double",
        b'_' => {
            let c = input.as_bytes().first().copied()?;
            *input = input.get(1..)?;
            match c { b'N' => "bool", b'J' => "long long", b'K' => "unsigned long long", b'W' => "wchar_t", _ => return None }
        }
        _ => return None,
    };
    Some(name.into())
}

pub(crate) fn itanium_rtti(text: &str) -> Option<String> {
    let text = text.strip_prefix("_ZTS").unwrap_or(text);
    let (nested, mut text) = text.strip_prefix('N').map_or((false, text), |rest| (true, rest.strip_suffix('E').unwrap_or("")));
    let mut parts = Vec::new();
    if let Some(rest) = text.strip_prefix("St") { parts.push("std"); text = rest; }
    loop {
        if !matches!(text.as_bytes().first(), Some(b'1'..=b'9')) { return None; }
        let n = text.bytes().take_while(u8::is_ascii_digit).count();
        let len: usize = text[..n].parse().ok()?;
        let part = text.get(n..n.checked_add(len)?)?;
        if !part.bytes().enumerate().all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || i != 0 && b.is_ascii_digit()) {
            return None;
        }
        parts.push(part);
        text = &text[n + len..];
        if text.is_empty() { break; }
        if !nested { return None; }
    }
    Some(parts.join("::"))
}

/// `_Z[St]<len><id>` or `_ZN[qualifiers][St]<len><id>...E`, with `C1`-`C3` and
/// `D0`-`D2` for constructors and destructors. A legacy Rust symbol (a nested
/// name with nothing after its `E`) drops its trailing hash component (`h` and
/// 16 hex digits); a C++ name always continues with its parameter types.
fn itanium(rest: &str) -> Option<Vec<String>> {
    itanium_parts(rest).map(|(parts, _)| parts)
}

fn itanium_parts(rest: &str) -> Option<(Vec<String>, usize)> {
    let bytes = rest.as_bytes();
    let mut parts: Vec<String> = Vec::new();
    let source_name = |at: &mut usize, parts: &mut Vec<String>| {
        let digits = bytes[*at..].iter().take_while(|b| b.is_ascii_digit()).count();
        let len: usize = rest.get(*at..*at + digits)?.parse().ok()?;
        if len == 0 { return None; }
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
        return (bytes.get(at) != Some(&b'I')).then_some((parts, at));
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
    (!parts.is_empty()).then_some((parts, at + 1))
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

    #[test]
    fn rust_v0_roots_nested_names_and_vendor_suffixes() {
        for (symbol, scope) in [
            ("_RCs_4demo", &["demo"][..]),
            ("_RNvNtC4demo5Scope6method", &["demo", "Scope", "method"]),
            ("__RNsC4demo3run$tlv$init", &["demo", "run"]),
            ("_RNvC4demo5__name.llvm.9", &["demo", "_name"]),
            ("_RNCNvC4demo3runs_0", &["demo", "run", "{closure}"]),
            ("_RNSNvC4demo3run0", &["demo", "run", "{shim}"]),
        ] {
            assert_eq!(qualified(symbol), path(scope), "{symbol}");
        }
        assert!(!matches("_RNCNvC4demo3run0", &["demo", "run"]));
        assert!(matches("_RNCNvC4demo3run0", &["run", "{closure}"]));
    }

    #[test]
    fn rust_v0_projected_self_types_include_real_rustc_impl_symbols() {
        for (symbol, scope) in [
            ("_RNvMs_Cs4Cv8Wi1oAIB_7mycrateNtB4_7Example3foo", &["mycrate", "Example", "foo"][..]),
            ("_RNvMsa_NtCs8uuN1nrGffB_4core3fmtNtB5_9Formatter25debug_tuple_field1_finish",
                &["core", "fmt", "Formatter", "debug_tuple_field1_finish"]),
            ("_RNvXCslLo6bhQmdae_9rust_hardNtB2_11PushConstOpNtB2_9OpHandler4exec",
                &["rust_hard", "PushConstOp", "exec"]),
            ("_RNvYNtCs15kBYyAo9fc_7mycrate7ExampleNtB4_5Trait7exampleB4_",
                &["mycrate", "Example", "example"]),
            ("_RNvXC4demoRhNtC4demo5Trait3run", &["demo", "Trait", "run"]),
            ("_RNvMC4demoDNtC4demo5Traitp4ItemmEL_4call", &["demo", "Trait", "call"]),
            ("_RNvMC4demoINtC4demo5ThingL_mE3run", &["demo", "Thing", "run"]),
        ] {
            assert_eq!(qualified(symbol), path(scope), "{symbol}");
            assert!(matches(symbol, &scope[scope.len() - 2..]), "{symbol}");
        }
    }

    #[test]
    fn rust_v0_impl_headers_accept_non_null_patterns_and_constant_aliases() {
        for tag in ['N', 'u'] {
            let symbol = format!("_RNvXC4demoWPh{tag}NtC4demo5Trait3run");
            assert_eq!(qualified(&symbol), path(&["demo", "Trait", "run"]), "{symbol}");
        }
        // The alias path and the back-reference to the impl's crate do not
        // become components of the projected self type.
        let symbol = "_RNvMC4demoINtC4demo5ThingKNvC5other5VALUEKB2_E3run";
        assert_eq!(qualified(symbol), path(&["demo", "Thing", "run"]), "{symbol}");
    }

    #[test]
    fn rust_v0_generic_types_consts_backrefs_and_instantiating_crates() {
        for symbol in [
            "_RINvCs7qp2U7fqm6G_7mycrate7exampleNtB2_7ExampleBw_EB2_",
            "_RINvCsgStHSCytQ6I_7mycrate7examplelKj1_EB2_",
            "_RINvC7mycrate7exampleFG0_UKCRL0_hEuAtj8_E",
            "_RINvC7mycrate7exampleKAh0_h1_EEC4demo",
        ] {
            assert_eq!(qualified(symbol), path(&["mycrate", "example"]), "{symbol}");
        }
    }

    #[test]
    fn rust_v0_projects_punycode_and_raw_utf8_names() {
        for (symbol, scope) in [
            ("_RNvNtNtCsgOH4LzxkuMq_7mycrateu8gdel_5qa6escher4bach", &["mycrate", "gödel", "escher", "bach"][..]),
            ("_RNvC6gödelu6_2xaedc", &["gödel", "ρυστ"]),
            ("_RNvC4demou7___ylb7e", &["demo", "α_ω"]),
            ("_RNvCu6n84amf3run", &["铁锈", "run"]),
        ] {
            assert_eq!(qualified(symbol), path(scope), "{symbol}");
        }
    }

    #[test]
    fn rust_v0_malformed_names_have_no_qualified_path() {
        let valid = "_RNvNtC4demo5Scope6method";
        for end in 0..valid.len() {
            assert_eq!(qualified(&valid[..end]), None, "{:?}", &valid[..end]);
        }
        for symbol in [
            "_R0C4demo", "_RC0", "_RN1C4demo1f", "_RNvC4demo8bad:name", "_RNvC5gödel4bach",
            "_RCu5gdel_", "_RCu4zzzz", "_RC999999999999999999999999x", "_RCsZZZZZZZZZZZZZZZZZZZZ_1x",
            "_RNvC4demo3run!", "_RNvC4demo3runC", "_RNvC4demo3runC4testC4more",
            "_RB_","_RNvB_1f", "_RNvC4demo3runBZZ_", "_RINvC4demo3runZ", "_RINvC4demo3runKb2_E",
        ] {
            assert_eq!(qualified(symbol), None, "{symbol}");
        }
    }

    #[test]
    fn rust_v0_bounds_depth_and_compressed_expansion() {
        let deep = format!("_R{}C4demo{}", "Nv".repeat(512), "1x".repeat(512));
        assert_eq!(qualified(&deep), None);

        // Each tuple repeats its predecessor twice via backrefs. The encoded
        // path is short and shallow but the expanded work is not.
        use std::fmt::Write as _;
        let digits = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
        let mut encoded = "INvC4demo1f".to_owned();
        let mut previous = encoded.len();
        encoded.push_str("TlE");
        for _ in 0..16 {
            let here = encoded.len();
            let value = previous - 1;
            encoded.push('T');
            for _ in 0..2 {
                encoded.push('B');
                if value >= 62 { encoded.push(char::from(digits[value / 62])); }
                write!(encoded, "{}_", char::from(digits[value % 62])).expect("write to string");
            }
            encoded.push('E');
            previous = here;
        }
        assert_eq!(qualified(&format!("_R{encoded}E")), None);
    }
}
