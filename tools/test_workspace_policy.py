import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools.check_workspace_policy import (
    check_dependency_allowlist,
    check_determinism_policy,
    check_workspace,
)


ROOT_LINTS = """
[workspace.lints.rust]
unsafe_code = "forbid"

[workspace.lints.clippy]
unwrap_used = "warn"
wildcard_enum_match_arm = "deny"
"""
CHECKER_LINTS = ROOT_LINTS.replace("workspace.lints", "lints")
EXPLICIT_LINTS = CHECKER_LINTS.replace('"forbid"', '"deny"')
CHECKER = "crates/ir-cert-check/src/lib.rs"
CHECKER_FORBID = "#![forbid(unsafe_code)]\n"
INHERITED_LINTS = "[lints]\nworkspace = true\n"
MAIN = "crates/ir-linux-adapter/src/main.rs"
CRANELIFT = "crates/ir-cranelift/src/lib.rs"
ADAPTER_DENY = "#![deny(unsafe_code)]\n"
ADAPTER_ALLOW = "#[allow(unsafe_code)]\nmod sys;\n"


class WorkspacePolicy(unittest.TestCase):
    root: Path

    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        # These synthetic workspaces have no Cargo.lock. The resolved graph is
        # exercised separately by the dependency policy tests.
        resolve = patch("tools.check_workspace_policy.cargo_metadata_resolve",
                        return_value={"packages": [], "workspace_members": [], "resolve": {"nodes": []}})
        self.resolve = resolve.start()
        self.addCleanup(resolve.stop)
        self.workspace(ROOT_LINTS)
        self.member("ordinary", INHERITED_LINTS)
        for name in ("ir-cranelift", "ir-linux-adapter"):
            self.member(name, EXPLICIT_LINTS)
        self.write(MAIN, ADAPTER_DENY + ADAPTER_ALLOW)
        self.write("crates/ir-linux-adapter/src/sys.rs", "unsafe fn audited() {}\n")
        self.write(CRANELIFT, "#[allow(unsafe_code)]\nfn invoke() { unsafe {} }\n")

    def write(self, path: str, text: str) -> None:
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")

    def workspace(self, lints: str, members: str = '["crates/*"]', exclude: str = "[]") -> None:
        self.write("Cargo.toml", f"[workspace]\nmembers = {members}\nexclude = {exclude}\n" + lints)

    def member(self, name: str, lints: str) -> None:
        self.write(
            f"crates/{name}/Cargo.toml",
            f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n' + lints,
        )
        src = "src/main.rs" if name == "ir-linux-adapter" else "src/lib.rs"
        target = self.root / f"crates/{name}/{src}"
        if not target.exists():
            self.write(f"crates/{name}/{src}", "")

    def reject(self, path: str, message: str) -> None:
        with self.assertRaisesRegex(ValueError, rf"(?s)^{re.escape(path)}(?::\d+)?: .*{re.escape(message)}"):
            check_workspace(self.root)

    def test_checker_requires_unconditional_crate_level_forbid(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        path = CHECKER
        for source in ("", "#![deny(unsafe_code)]", "// #![forbid(unsafe_code)]",
                       "#![cfg_attr(test, forbid(unsafe_code))]", "mod inner { #![forbid(unsafe_code)] }"):
            with self.subTest(source=source):
                self.write(path, source)
                self.reject(path, "expected #![forbid(unsafe_code)]")
        self.write(path, "//! Independent checker\n#![forbid(unsafe_code)]\n")
        check_workspace(self.root)

    def test_checker_manifest_is_standalone_with_matching_lints(self):
        self.write(CHECKER, CHECKER_FORBID)
        manifest = "crates/ir-cert-check/Cargo.toml"
        for lints in (INHERITED_LINTS, EXPLICIT_LINTS, CHECKER_LINTS.replace('"warn"', '"allow"')):
            with self.subTest(lints=lints):
                self.member("ir-cert-check", lints)
                self.reject(manifest, "must declare workspace lint levels explicitly")
        self.workspace('[workspace.package]\nlicense = "Apache-2.0"\n' + ROOT_LINTS)
        self.member("ir-cert-check", "license.workspace = true\n" + CHECKER_LINTS)
        self.reject(manifest, "cannot inherit package fields")

    def test_checker_fences_rust_sources_and_data_inside_the_member(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        self.write("crates/ordinary/src/foo.rs", "fn safe() {}")
        for directive in (
            '#[path = "../../ordinary/src/foo.rs"] mod foo;',
            '#[cfg_attr(unix, path = "../../ordinary/src/foo.rs")] mod foo;',
            '#[path = "../../ordinary/src"] mod outer { mod foo; }',
            'include!("../../ordinary/src/foo.rs");',
            'include_str!("../../ordinary/src/foo.rs");',
            'r#include_bytes!(r"../../ordinary/src/foo.rs",);',
        ):
            with self.subTest(directive=directive):
                self.write(CHECKER, CHECKER_FORBID + directive)
                self.reject(CHECKER, "source reference escapes ir-cert-check")

        nested = "crates/ir-cert-check/src/inner.inc"
        self.write(CHECKER, CHECKER_FORBID + 'include!("inner.inc");')
        self.write(nested, 'include_bytes!("../../ordinary/src/foo.rs");')
        self.reject(nested, "source reference escapes ir-cert-check")
        self.write(nested, 'const DATA: &[u8] = include_bytes!("local.bin");')
        (self.root / nested).with_name("local.bin").write_bytes(b"unsafe\xff")
        self.write(CHECKER, CHECKER_FORBID + '#[path = "inner.inc"] mod inner;\n'
                   'const TEXT: &str = include_str!("../Cargo.toml");')
        check_workspace(self.root)

    def test_checker_rejects_opaque_includes_and_symlinked_modules(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        for macro in ("include", "include_str", "include_bytes"):
            with self.subTest(macro=macro):
                self.write(CHECKER, CHECKER_FORBID + f"use std::{macro} as load;")
                self.reject(CHECKER, f"requires literal {macro}! calls")
                self.write(CHECKER, CHECKER_FORBID + f'{macro}!(concat!("a", "b"));')
                self.reject(CHECKER, "expected a literal Rust source path")
        self.write(CHECKER, CHECKER_FORBID + "macro_rules! load { ($m:meta) => { #[$m] mod linked; } }")
        self.reject(CHECKER, "requires literal module attributes")
        self.write(CHECKER, CHECKER_FORBID + "mod linked;")
        link = "crates/ir-cert-check/src/linked.rs"
        (self.root / link).symlink_to(self.root / "crates/ordinary/src/lib.rs")
        self.reject(link, "symlink is not allowed")

    def test_checker_rejects_includes_in_macro_definitions_and_inputs(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        wrapper = """macro_rules! read {
            ($load:ident ! ($unused:literal), $actual:literal) => { $load!($actual) };
        }
"""
        for macro in ("include", "include_str", "include_bytes"):
            for source in (
                wrapper + f'read!({macro}!("lib.rs"), "../../ordinary/src/lib.rs");',
                f'macro_rules! embedded {{ () => {{ {macro}!("lib.rs") }} }}',
                f'outer!{{ nested![r#{macro}!("lib.rs")] }}',
            ):
                with self.subTest(source=source):
                    self.write(CHECKER, CHECKER_FORBID + source)
                    self.reject(CHECKER, f"cannot audit {macro}! inside a macro")

        self.write(CHECKER, CHECKER_FORBID + wrapper + 'const TEXT: &str = include_str!("lib.rs");')
        check_workspace(self.root)

    def test_checker_rejects_unicode_raw_and_qualified_macro_inputs(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        unicode_name = "\u2118\u0301"
        wrapper = """macro_rules! NAME {
            ($load:ident ! ($unused:literal), $actual:literal) => { $load!($actual) };
        }
"""
        for name in (unicode_name, unicode_name + "return", unicode_name + "_", "r#return", "r#read"):
            with self.subTest(name=name):
                self.write(CHECKER, CHECKER_FORBID + wrapper.replace("NAME", name)
                           + f'const S: &str = {name}!(include_str!("lib.rs"), "../../ordinary/src/lib.rs");')
                self.reject(CHECKER, "cannot audit include_str! inside a macro")
        for head in ("reader::load", "r#mod::r#macro", "mod::macro", f"reader::{unicode_name}"):
            with self.subTest(head=head):
                self.write(CHECKER, CHECKER_FORBID + f'{head}![#[path = "lib.rs"] mod inner];')
                self.reject(CHECKER, "cannot audit #[path] inside a macro")
        self.write(CHECKER, CHECKER_FORBID + f'macro_rules! {unicode_name} {{ () => {{ include_bytes!("lib.rs") }} }}')
        self.reject(CHECKER, "cannot audit include_bytes! inside a macro")

    def test_checker_allows_local_literal_includes_under_prefix_negation(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        self.write(CHECKER, CHECKER_FORBID + """
fn has_text() -> bool {
    if !(include_bytes!("lib.rs").is_empty()) {
        return !(include_str!("lib.rs").is_empty());
    }
    false
}
""")
        check_workspace(self.root)
        self.write(CHECKER, CHECKER_FORBID + """
fn has_text() -> bool {
    return !(include_str!("../../ordinary/src/lib.rs").is_empty());
}
""")
        self.reject(CHECKER, "source reference escapes ir-cert-check")

    def test_checker_allows_negated_local_include_after_break_label(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        self.write(CHECKER, CHECKER_FORBID + """
fn has_text() -> bool {
    'done: loop {
        break 'done !(include_str!("lib.rs").is_empty());
    }
}
""")
        check_workspace(self.root)

    def test_checker_rejects_macro_supplied_module_paths(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        for source, reason in (
            ('#[cfg_attr(unix, path = concat!("x", ".rs"))] mod x;', "expected a literal Rust source path"),
            ('macro_rules! m { ($p:literal) => { #[path = $p] mod x; } }', "cannot audit #[path] inside a macro"),
            ('m!(#[cfg_attr(unix, path = "lib.rs")] mod x;);', "cannot audit #[path] inside a macro"),
            ('''macro_rules! redirect {
                ($hash:tt) => { $hash [path = "../../ordinary/src/lib.rs"] mod linked; };
            }
            redirect!(#);''', "cannot audit module attribute tokens inside a macro"),
            ('redirect!(#);', "cannot audit module attribute tokens inside a macro"),
        ):
            with self.subTest(source=source):
                self.write(CHECKER, CHECKER_FORBID + source)
                self.reject(CHECKER, reason)

    def test_checker_included_inline_module_uses_the_included_file_directory(self):
        self.member("ir-cert-check", CHECKER_LINTS)
        base = "crates/ir-cert-check/src"
        body = f"{base}/body.inc"
        self.write(CHECKER, CHECKER_FORBID + 'include!("body.inc");')
        self.write(body, 'mod outer { #[path = "inner.inc"] mod inner; }')
        inner = f"{base}/outer/inner.inc"
        self.write(inner, "fn local() {}")
        check_workspace(self.root)

        # A harmless decoy at the stem-relative location must not mask rustc's target.
        self.write(f"{base}/body/outer/inner.inc", "")
        self.write("crates/ir-cert-check/ordinary/src/foo.rs", "")
        self.write("crates/ordinary/src/foo.rs", "")
        self.write(body, 'mod outer { #[path = "../../../ordinary/src/foo.rs"] mod inner; }')
        self.reject(body, "source reference escapes ir-cert-check")

        self.write(body, 'mod outer { #[path = "inner.inc"] mod inner; }')
        link = self.root / inner
        link.unlink()
        link.symlink_to(self.root / "crates/ordinary/src/foo.rs")
        self.reject(body, "symlink is not allowed")

    def test_workspace_rejects_protocol_index_dev_dependency(self):
        self.resolve.return_value = DependencyAllowlistTests._metadata({
            "ir-protocol": [("ir-index", "dev", None)],
        })
        self.reject("crates/ir-protocol/Cargo.toml", "forbidden dev-dependency on ir-index")

    def test_missing_workspace_manifest_is_a_policy_error(self):
        (self.root / "Cargo.toml").unlink()
        self.reject("Cargo.toml", "workspace manifest is missing")

    def test_workspace_levels_cannot_be_weakened(self):
        for original, replacement in (('"forbid"', '"deny"'), ('"deny"', '"warn"')):
            with self.subTest(original=original):
                self.workspace(ROOT_LINTS.replace(original, replacement))
                self.reject("Cargo.toml", "expected [workspace.lints.")

    def test_ordinary_members_must_inherit_without_overrides(self):
        allow = '[lints.rust]\nunsafe_code = "allow"\n'
        for lints, msg_path, msg in (
            ("", "crates/ordinary/Cargo.toml", "workspace = true with no overrides"),
            (allow, "crates/ordinary/Cargo.toml", "workspace = true with no overrides"),
            (INHERITED_LINTS + allow, "Cargo.toml", "cannot override `workspace.lints`"),
            (INHERITED_LINTS + '[lints.clippy]\nunwrap_used = "allow"\n', "Cargo.toml", "cannot override `workspace.lints`"),
        ):
            with self.subTest(lints=lints):
                self.member("ordinary", lints)
                self.reject(msg_path, msg)

    def test_audited_members_must_deny_unsafe_and_match_clippy(self):
        for name in ("ir-cranelift", "ir-linux-adapter"):
            for removed, message in (
                ('[lints.rust]\nunsafe_code = "deny"\n', 'unsafe_code = "deny"'),
                ('wildcard_enum_match_arm = "deny"\n', "[lints.clippy] must match"),
            ):
                with self.subTest(name=name, removed=removed):
                    self.member(name, EXPLICIT_LINTS.replace(removed, ""))
                    self.reject(f"crates/{name}/Cargo.toml", message)
            self.member(name, EXPLICIT_LINTS)

    def test_explicit_member_takes_precedence_over_exclude(self):
        excluded = '["crates/ordinary"]'
        self.member("ordinary", "")
        self.workspace(ROOT_LINTS, exclude=excluded)
        check_workspace(self.root)
        self.workspace(ROOT_LINTS, '["crates/*", "crates/ordinary"]', excluded)
        self.reject("crates/ordinary/Cargo.toml", "workspace = true with no overrides")

    def test_exclude_is_a_literal_directory_prefix(self):
        path = "crates/ordinary/vendor/pkg/Cargo.toml"
        self.write(path, '[package]\nname = "pkg"\nversion = "0.1.0"\nedition = "2021"\n')
        self.write("crates/ordinary/vendor/pkg/src/lib.rs", "")
        members = '["crates/*", "crates/ordinary/vendor/*"]'
        self.workspace(ROOT_LINTS, members, '["crates/ordinary/vendor"]')
        check_workspace(self.root)
        self.workspace(ROOT_LINTS, members, '["crates/ordinary/vendor/*"]')
        self.reject(path, "workspace = true with no overrides")

    def test_workspace_member_globs_match_only_directories(self):
        self.write("crates/README.md", "Not a package.")
        check_workspace(self.root)
        self.workspace(ROOT_LINTS, '["crates/READ*"]')
        check_workspace(self.root)

    def test_explicit_member_must_have_a_manifest_even_when_excluded(self):
        path = self.root / "missing"
        self.workspace(ROOT_LINTS, '["missing"]', '["missing"]')
        for exists in (False, True):
            with self.subTest(exists=exists):
                if exists:
                    path.mkdir()
                self.reject("Cargo.toml", "cargo metadata failed")

    def test_rust_lint_tables_reject_aliases_and_priorities(self):
        alias = 'unsafe-code = { level = "allow", priority = 1 }'
        for root, lints, level in ((True, ROOT_LINTS, "forbid"), (False, EXPLICIT_LINTS, "deny")):
            exact = f'unsafe_code = "{level}"'
            for replacement in (f"{exact}\n{alias}", f'unsafe_code = {{ level = "{level}", priority = 1 }}'):
                with self.subTest(root=root, replacement=replacement):
                    altered = lints.replace(exact, replacement)
                    if root:
                        self.workspace(altered)
                        self.reject("Cargo.toml", f'{exact} only')
                    else:
                        self.member("ir-linux-adapter", altered)
                        self.reject("crates/ir-linux-adapter/Cargo.toml", f'{exact} only')
            self.workspace(ROOT_LINTS)

    def test_non_table_toml_values_produce_policy_errors(self):
        for manifest, key in (
            ("workspace = false\n", "workspace"),
            ("[workspace]\nlints = false\n", "lints"),
            ("[workspace.lints]\nrust = false\n", "rust"),
            (ROOT_LINTS.split("[workspace.lints.clippy]")[0].replace(
                "[workspace.lints.rust]", "[workspace.lints]\nclippy = false\n[workspace.lints.rust]"
            ), "clippy"),
        ):
            with self.subTest(key=key):
                self.write("Cargo.toml", manifest)
                self.reject("Cargo.toml", f"{key} must be a TOML table")
        self.workspace(ROOT_LINTS)
        path = "crates/ordinary/Cargo.toml"
        self.write(path, 'lints = false\n[package]\nname = "ordinary"\nversion = "0.1.0"\nedition = "2021"\n')
        self.reject("Cargo.toml", "cargo metadata failed")
        self.write(path, "package = false\n" + INHERITED_LINTS)
        self.reject("Cargo.toml", "cargo metadata failed")
        self.member("ordinary", INHERITED_LINTS)
        for key in ("rust", "clippy"):
            with self.subTest(member_table=key):
                lints = '[lints]\nrust = { unsafe_code = "deny" }\nclippy = { unwrap_used = "warn", wildcard_enum_match_arm = "deny" }\n'
                self.member("ir-linux-adapter", re.sub(rf"{key} = \{{[^}}]*\}}", f"{key} = false", lints))
                self.reject("Cargo.toml", "cargo metadata failed")

    def test_in_tree_path_dependencies_are_checked_even_without_a_member_entry(self):
        self.write("implicit/Cargo.toml", '[package]\nname = "implicit"\nversion = "0.1.0"\nedition = "2021"\n')
        self.write("implicit/src/lib.rs", "")
        for table in ("dependencies", "dev_dependencies", "build_dependencies"):
            with self.subTest(table=table):
                self.member("ordinary", INHERITED_LINTS + f'[{table}]\nimplicit = {{ path = "../../implicit" }}\n')
                self.reject("implicit/Cargo.toml", "workspace = true with no overrides")
        self.workspace(ROOT_LINTS, exclude='["implicit"]')
        check_workspace(self.root)

    def test_weakening_attributes_in_ordinary_or_adapter_module(self):
        for member, file in (("ordinary", "lib.rs"), ("ir-linux-adapter", "machine.rs")):
            path = f"crates/{member}/src/{file}"
            for lint in ("allow", "expect", "warn"):
                with self.subTest(path=path, lint=lint):
                    self.write(path, f'#[{lint}(unused, unsafe_code, reason = "test")]\nfn stray() {{}}\n')
                    self.reject(path, f"unapproved {lint}(unsafe_code)")
            self.write(path, "")

    def test_conditional_and_inner_weakening_attributes(self):
        path = "crates/ordinary/src/lib.rs"
        for attr, lint in (
            ("#![allow(unsafe_code)]", "allow"),
            ("#[cfg_attr(unix, allow(unsafe_code))]", "allow"),
            ('#[cfg_attr(any(unix, target_os = "test"), inline, '
             'cfg_attr(unix, r#expect(/* reason */ r#unsafe_code)))]', "expect"),
            ("#[cfg_attr(unix, warn(unsafe_code))]", "warn"),
            ("#[cfg_attr(unix, warn(rust::unsafe_code))]", "warn"),
            ("#[allow(r#rust::r#unsafe_code)]", "allow"),
            ("#[expect(rust::unsafe-code)]", "expect"),
        ):
            with self.subTest(attr=attr):
                self.write(path, attr + "\nfn stray() {}\n")
                self.reject(path, f"unapproved {lint}(unsafe_code)")

    def test_unsafe_in_rust_sources_outside_the_audited_files(self):
        for file in ("src/lib.rs", "src/target/nested.rs", "tests/example.rs", "benches/example.rs",
                     "examples/example.rs", "build.rs"):
            path = f"crates/ordinary/{file}"
            with self.subTest(path=path):
                self.write(path, "mod nested { fn stray() { unsafe {} } }\n")
                self.reject(path, "unsafe token outside an audited file")
                self.write(path, "")

    def test_unsafe_items_and_tokens_in_macro_inputs(self):
        path = "crates/ir-linux-adapter/src/machine.rs"
        for source in (
            "unsafe fn stray() {}", "unsafe impl Send for T {}", "unsafe trait T {}",
            'unsafe extern "C" {}',
            'consume!(r##"/* not a comment \"# */"##, /* /* nested */ */ unsafe {});',
            "macro_rules! stray { () => {{ unsafe {} }}; }",
        ):
            with self.subTest(source=source):
                self.write(path, source)
                self.reject(path, "unsafe token outside an audited file")

    def test_only_the_top_level_sys_declaration_may_be_allowed(self):
        for source in (
            "#[allow(unsafe_code)]\nfn main() {}\n",
            ADAPTER_ALLOW + "#[allow(unsafe_code)]\nfn main() {}\n",
            ADAPTER_ALLOW + ADAPTER_ALLOW,
            "mod nested { " + ADAPTER_ALLOW + "}\n",
            "#[cfg_attr(unix, allow(unsafe_code))]\nmod sys;\n",
        ):
            with self.subTest(source=source):
                self.write(MAIN, ADAPTER_DENY + source)
                self.reject(MAIN, "unapproved allow(unsafe_code)")

    def test_adapter_main_must_keep_crate_level_deny(self):
        for prefix in ("", "fn other() {}\n" + ADAPTER_DENY, "mod other {" + ADAPTER_DENY + "}\n"):
            with self.subTest(prefix=prefix):
                self.write(MAIN, prefix + ADAPTER_ALLOW)
                self.reject(MAIN, "expected #![deny(unsafe_code)] among leading inner attributes")

    def test_adapter_main_accepts_other_leading_inner_attributes(self):
        prefix = '//! Adapter docs\n#![doc = "More docs"]\n'
        self.write(MAIN, prefix + ADAPTER_DENY + ADAPTER_ALLOW)
        check_workspace(self.root)
        for lint in ("allow", "expect", "warn"):
            with self.subTest(lint=lint):
                self.write(MAIN, prefix + ADAPTER_DENY + f"#![{lint}(unsafe_code)]\n" + ADAPTER_ALLOW)
                self.reject(MAIN, f"unapproved {lint}(unsafe_code)")

    def test_audited_items_cannot_have_a_direct_or_conditional_path(self):
        for path, prefix, item in ((MAIN, ADAPTER_DENY, "mod sys;"), (CRANELIFT, "", "fn invoke() {}")):
            for attr in ('#[path = "shadow.inc"]', '#[cfg_attr(unix, path = "shadow.inc")]'):
                for before_allow in (False, True):
                    with self.subTest(path=path, attr=attr, before_allow=before_allow):
                        allow = "#[allow(unsafe_code)]"
                        attrs = (attr, allow) if before_allow else (allow, attr)
                        self.write(str(Path(path).with_name("shadow.inc")), "fn harmless() {}\n")
                        self.write(path, prefix + "\n".join((*attrs, "#[doc = \"gap\"]", item)))
                        self.reject(path, "#[path] cannot redirect an audited item")
            self.write(path, prefix + "#[allow(unsafe_code)]\n" + item)

    def test_audited_items_accept_only_the_exact_unsafe_lint(self):
        for path, prefix, item in ((MAIN, ADAPTER_DENY, "mod sys;"), (CRANELIFT, "", "fn invoke() {}")):
            allow = "#[allow(unsafe_code)]\n"
            self.write(path, prefix + "#[deny(unused)]\n" + allow + item)
            check_workspace(self.root)
            for lint in ("deny", "forbid", "warn", "allow", "expect"):
                with self.subTest(path=path, lint=lint):
                    meta = f"{lint}(rust::unsafe_code)"
                    attr = f"#[{meta}]\n" if lint == "deny" else f"#[cfg_attr(unix, {meta})]\n"
                    self.write(path, prefix + (attr + allow if lint == "deny" else allow + attr) + item)
                    self.reject(path, f"unapproved {lint}(unsafe_code)")
            self.write(path, prefix + allow + item)

    def test_macro_attribute_metavariables_fail_closed_only_when_risky(self):
        for path, binder, attr in (
            (CRANELIFT, "$level:ident", "$level(unsafe_code)"),
            (CRANELIFT, "$meta:meta", "$meta"),
            ("crates/ordinary/src/lib.rs", "$level:ident", "$level(rust::unsafe_code)"),
        ):
            with self.subTest(path=path, attr=attr):
                self.write(path, f"macro_rules! attrs {{ ({binder}) => {{ #[{attr}] fn f() {{}} }}; }}")
                self.reject(path, "unapproved macro-generated(unsafe_code)")
            self.write(path, "")
        self.write("crates/ordinary/src/lib.rs", "macro_rules! attrs { ($m:meta) => { #[$m] fn f() {} }; }")
        check_workspace(self.root)

    def test_deep_cfg_attr_is_checked_without_recursion(self):
        path = "crates/ordinary/src/lib.rs"
        start, end = "#[" + "cfg_attr(unix, " * 1100, ")" * 1100 + "]\nfn f() {}\n"
        self.write(path, start + "inline" + end)
        check_workspace(self.root)
        self.write(path, start + "warn(rust::unsafe_code)" + end)
        self.reject(path, "unapproved warn(unsafe_code)")

    def test_cranelift_allow_must_be_on_private_invoke(self):
        self.write(CRANELIFT, "#[allow(unsafe_code)]\nfn other() { unsafe {} }\n")
        self.reject(CRANELIFT, "unapproved allow(unsafe_code)")

    def test_comments_and_literals_do_not_read_as_code(self):
        self.write("crates/ordinary/src/lib.rs", r'''
// unsafe {} #[allow(unsafe_code)]
/* outer /* nested */ #[expect(unsafe_code)] unsafe {} */
fn ordinary<'a>(_: &'a str) {
    let _ = "escaped \" unsafe {} #[allow(unsafe_code)]";
    let _ = r###"unsafe {} "## #[allow(unsafe_code)]"###;
    let _ = br#"unsafe { /*"#;
    let _ = cr#"#[allow(unsafe_code)]"#;
    let _ = b"unsafe {}";
    let _ = c"unsafe {}";
    let _ = '\u{27}';
    let _ = b'\'';
    let r#unsafe = ();
    let caféunsafe = ();
}
''')
        self.write("crates/ordinary/target/generated.rs", "unsafe {}\n")
        check_workspace(self.root)

    def test_rust_shebang_and_bare_cr_in_line_comments(self):
        path = "crates/ordinary/src/lib.rs"
        prefix = "#!/bin/unsafe --arg\n// still a comment\r unsafe {}\r\n"
        self.write(path, prefix + "fn safe() {}\n")
        check_workspace(self.root)
        self.write(path, prefix + "fn stray() { unsafe {} }\n")
        with self.assertRaisesRegex(ValueError, rf"^{re.escape(path)}:3: unsafe token"):
            check_workspace(self.root)
        # Whitespace and a normal comment don't turn an inner attribute into a shebang.
        self.write(path, "#! /* gap */ [warn(unsafe_code)]\n")
        self.reject(path, "unapproved warn(unsafe_code)")
        self.write(path, "#!/*\nfn main() {}\n")
        check_workspace(self.root)
        self.write(path, "#!/*\nfn main() { unsafe {} }\n")
        with self.assertRaisesRegex(ValueError, rf"^{re.escape(path)}:2: unsafe token"):
            check_workspace(self.root)

    def test_literal_suffix_is_not_an_unsafe_token(self):
        path = "crates/ordinary/src/lib.rs"
        suffixes = '''sink!("a"unsafe, b"a"unsafe, c"a"unsafe, r#"a"#unsafe,
                         br#"a"#unsafe, cr#"a"#unsafe, 'a'unsafe, b'a'unsafe,
                         0unsafe, 0x1unsafe, 1.2unsafe);\n'''
        self.write(path, suffixes)
        check_workspace(self.root)
        self.write(path, suffixes + 'sink!("a" unsafe {});\n')
        self.reject(path, "unsafe token outside an audited file")

    def test_includes_and_relative_paths_scan_non_rs_targets_transitively(self):
        path = "crates/ordinary/src/lib.rs"
        target = "crates/ordinary/src/support/source.inc"
        linked = "shared.inc"
        for directive in (
            'include!(r#"support/source.inc"#,);',
            r'#[path = "support/\u{73}ource.inc"] mod support;',
            '#[cfg_attr(unix, path = "support/source.inc")] mod support;',
        ):
            with self.subTest(directive=directive):
                self.write(path, directive)
                self.write(target, 'include!{"../../../../shared.inc"}')
                self.write(linked, "fn harmless() {}\n")
                check_workspace(self.root)
                self.write(linked, "unsafe fn stray() {}\n")
                self.reject(linked, "unsafe token outside an audited file")

    def test_renamed_include_is_rejected_only_in_audited_crates(self):
        alias = "use std::include as load;\n"
        self.write("crates/ordinary/src/lib.rs", alias)
        check_workspace(self.root)
        for path in (CRANELIFT, "crates/ir-linux-adapter/src/machine.rs"):
            with self.subTest(path=path):
                self.write(path, alias.replace("include", "r#include") if path == CRANELIFT else alias)
                self.reject(path, "audited crates require literal include! calls")
            self.write(path, 'r#include!("safe.inc");\n')
            self.write(str(Path(path).with_name("safe.inc")), "fn included() {}\n")
            check_workspace(self.root)

    def test_nested_path_uses_module_directories_and_restores_the_parent(self):
        base = "crates/ordinary/src"
        for filename, stem in (("lib.rs", ""), ("main.rs", ""), ("mod.rs", ""), ("foo.rs", "/foo")):
            with self.subTest(filename=filename):
                self.write(f"{base}/{filename}", """
mod outer {
    mod r#middle { #[path = "inner.inc"] mod inner; }
    #[path = "sibling.inc"] mod sibling;
}
#[path = "flat.inc"] mod flat;
""")
                target = f"{base}{stem}/outer/middle/inner.inc"
                self.write(f"{base}{stem}/outer/sibling.inc", "")
                self.write(f"{base}/flat.inc", "")
                self.write(target, "fn harmless() {}\n")
                check_workspace(self.root)
                self.write(target, "unsafe fn stray() {}\n")
                self.reject(target, "unsafe token outside an audited file")
                self.write(f"{base}/{filename}", "")

    def test_inline_path_override_is_relative_to_the_enclosing_directory(self):
        base = "crates/ordinary/src"
        target = f"{base}/alternate/override/inner.inc"
        self.write(f"{base}/foo.rs", """
#[path = "alternate"]
#[doc = "Inline module"]
pub(crate) mod outer {
    #[path = "override"]
    mod nested { #[path = "inner.inc"] mod inner; }
}
""")
        self.write(target, "fn harmless() {}\n")
        check_workspace(self.root)
        self.write(target, "unsafe fn stray() {}\n")
        self.reject(target, "unsafe token outside an audited file")

    def test_conditional_inline_path_checks_both_module_directories(self):
        base = "crates/ordinary/src"
        self.write(f"{base}/lib.rs", """
#[cfg_attr(unix, path = "alternate")]
mod outer { #[path = "inner.inc"] mod inner; }
""")
        for folder in ("outer", "alternate"):
            self.write(f"{base}/{folder}/inner.inc", "")
        check_workspace(self.root)
        for folder in ("outer", "alternate"):
            target = f"{base}/{folder}/inner.inc"
            self.write(target, "unsafe fn stray() {}\n")
            self.reject(target, "unsafe token outside an audited file")
            self.write(target, "")

    def test_source_reference_rejects_target_escape_missing_and_dynamic_paths(self):
        path = CRANELIFT
        self.write("crates/ir-cranelift/target/generated.inc", "fn harmless() {}\n")
        for directive, message in (
            ('#[path = "../target/generated.inc"] mod shadow;', "source path enters target/"),
            ('include!("../target/generated.inc");', "source path enters target/"),
            ('include!("../../../../outside.inc");', "source path escapes the workspace"),
            ('#[path = "missing.inc"] mod shadow;', "source path is not a file"),
            ('include!("missing.inc");', "source path is not a file"),
            ('include!(concat!("a", ".inc"));', "expected a literal Rust source path"),
            ('#[path = env!("GENERATED")] mod shadow;', "expected a literal Rust source path"),
        ):
            with self.subTest(directive=directive):
                self.write(path, directive)
                self.reject(path, message)

    def test_custom_build_source_must_be_inside_member_and_scanned(self):
        path = "crates/ordinary/Cargo.toml"

        def build(value: str) -> None:
            self.write(path, f'[package]\nname = "ordinary"\nversion = "0.1.0"\nedition = "2021"\nbuild = {value}\n' + INHERITED_LINTS)

        build('"build.inc"')
        self.write("crates/ordinary/build.inc", "fn main() {}\n")
        check_workspace(self.root)
        self.write("crates/ordinary/build.inc", "fn main() { unsafe {} }\n")
        self.reject("crates/ordinary/build.inc", "unsafe token outside an audited file")
        self.write("crates/ordinary/target/build.inc", "fn main() {}\n")
        self.write("build.inc", "fn main() {}\n")
        for value, msg_path, message in (
            ('"target/build.inc"', path, "source path enters target/"),
            ('"../../build.inc"', path, "custom-build.src_path must stay inside the member"),
            ('"missing.inc"', path, "source path is not a file"),
            ("17", "Cargo.toml", "cargo metadata failed"),
        ):
            with self.subTest(value=value):
                build(value)
                self.reject(msg_path, message)
        build("false")
        check_workspace(self.root)
        build("true")
        self.reject(path, "source path is not a file")  # No default build.rs yet.
        default = "crates/ordinary/build.rs"
        self.write(default, "include!(\"default.inc\");\n")
        self.write("crates/ordinary/default.inc", "fn main() {}\n")
        check_workspace(self.root)
        self.write("crates/ordinary/default.inc", "unsafe fn stray() {}\n")
        self.reject("crates/ordinary/default.inc", "unsafe token outside an audited file")

    def test_raw_target_path_rejects_sibling_symlink_before_normalization(self):
        alias = self.root / "alias"
        alias.symlink_to("crates/ordinary")
        self.write("crates/ordinary/build.inc", "fn main() {}\n")
        self.write(
            "crates/ordinary/Cargo.toml",
            '[package]\nname = "ordinary"\nversion = "0.1.0"\nedition = "2021"\n'
            'build = "../../alias/../crates/ordinary/build.inc"\n' + INHERITED_LINTS,
        )
        self.reject("crates/ordinary/../../alias", "symlink")

    def test_explicit_cargo_targets_scan_non_rs_entry_points(self):
        base = "crates/ordinary"
        source = f"{base}/entry.inc"
        for header in ("[lib]", "[[bin]]", "[[test]]", "[[example]]", "[[bench]]"):
            with self.subTest(header=header):
                self.member("ordinary", INHERITED_LINTS + f'{header}\nname = "entry"\npath = "entry.inc"\n')
                self.write(source, 'mod nested { #[path = "inner.inc"] mod inner; }\n')
                self.write(f"{base}/nested/inner.inc", "fn harmless() {}\n")
                check_workspace(self.root)
                self.write(f"{base}/nested/inner.inc", "unsafe fn stray() {}\n")
                self.reject(f"{base}/nested/inner.inc", "unsafe token outside an audited file")

    def test_explicit_target_paths_cannot_leave_the_member_or_point_to_unscanned_sources(self):
        base = "crates/ordinary"
        self.write("outside.inc", "fn harmless() {}\n")
        self.write(f"{base}/target/entry.inc", "fn harmless() {}\n")
        self.write(f"{base}/entry.inc", "fn harmless() {}\n")
        (self.root / base / "symlink.inc").symlink_to("entry.inc")
        for target, msg_path, message in (
            ("../../outside.inc", f"{base}/Cargo.toml", "lib.src_path must stay inside the member"),
            ("../../../outside.inc", f"{base}/Cargo.toml", "source path escapes the workspace"),
            ("target/entry.inc", f"{base}/Cargo.toml", "source path enters target/"),
            ("missing.inc", f"{base}/Cargo.toml", "source path is not a file"),
            ("symlink.inc", f"{base}/symlink.inc", "symlink is not allowed"),
        ):
            with self.subTest(target=target):
                self.member("ordinary", INHERITED_LINTS + f'[lib]\npath = "{target}"\n')
                self.reject(msg_path, message)

    def test_symlinked_source_files_and_directories_are_rejected(self):
        self.write("elsewhere/hidden.rs", "unsafe fn hidden() {}\n")
        for suffix, target in (("shadow.rs", "elsewhere/hidden.rs"), ("shadow", "elsewhere")):
            with self.subTest(suffix=suffix):
                path = "crates/ordinary/" + suffix
                link = self.root / path
                link.symlink_to(self.root / target)
                self.reject(path, "symlink is not allowed")
                link.unlink()
        check_workspace(self.root)

    def test_inaccessible_source_directory_fails_closed(self):
        error = PermissionError("cannot walk member sources")

        def inaccessible(_member, *, onerror):
            onerror(error)

        with patch("tools.check_workspace_policy.os.walk", inaccessible):
            with self.assertRaisesRegex(PermissionError, str(error)):
                check_workspace(self.root)


class FastGatePolicy(unittest.TestCase):
    commands = (
        "set -eu",
        "python3 -B tools/check_workspace_policy.py",
        "python3 -B -m unittest discover -s tools -p 'test_workspace_policy.py'",
    )

    def assert_policy_prelude(self, script: str) -> None:
        lines = [line.strip() for line in script.splitlines() if not line.lstrip().startswith("#")]
        first_cargo = next(i for i, line in enumerate(lines) if line.startswith("cargo "))
        prelude = lines[:first_cargo]
        for command in self.commands:
            self.assertIn(command, prelude)
        indexes = [prelude.index(command) for command in self.commands]
        self.assertEqual(indexes, sorted(indexes))
        through_policy = indexes[-1] + 1
        self.assertNotRegex(
            "\n".join(prelude),
            r"(?m)(?:^|[;&|])\s*set\b[^\n]*(?:\+[A-Za-z]*[eu][A-Za-z]*\b|\+o\s+(?:errexit|nounset)\b)",
        )
        self.assertNotRegex("\n".join(prelude[:through_policy]), r"\|\||(?<!&)&(?!&)")
        # Cleanup commands after the policy may use ||; a surrounding group may not.
        self.assertNotRegex("\n".join(prelude[through_policy:]), r"(?m)^[})]\s*(?:\|\||&(?!&))")

    def test_gate_runs_both_policy_checks_with_errexit_before_cargo(self):
        gate = Path(__file__).resolve().with_name("fast_gate.sh")
        self.assert_policy_prelude(gate.read_text(encoding="utf-8"))

    def test_policy_prelude_rejects_errexit_bypasses(self):
        strict, check, unit = self.commands
        for bypass in (f"set +e\n{check}\n{unit}", f"set +u\n{check}\n{unit}",
                       f"{check} || true\n{unit}", f"{check}\n{unit} &", f"{{\n{check}\n{unit}\n}} &"):
            with self.subTest(bypass=bypass):
                with self.assertRaises(AssertionError):
                    self.assert_policy_prelude(f"{strict}\n{bypass}\ncargo test\n")


class DeterminismPolicyTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def write(self, rel: str, content: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")

    def test_pure_whole_module_rejects_hashmap_and_atomics(self):
        self.write("crates/ir-index/src/whole/pure.rs", "use std::collections::BTreeMap;\nfn ok() -> BTreeMap<u32, u32> { BTreeMap::new() }\n")
        check_determinism_policy(self.root)

        self.write("crates/ir-index/src/whole/pure.rs", "use std::collections::HashMap;\nfn bad() -> HashMap<u32, u32> { HashMap::new() }\n")
        with self.assertRaisesRegex(ValueError, "HashMap"):
            check_determinism_policy(self.root)

        self.write("crates/ir-index/src/whole/pure.rs", "use std::sync::atomic::AtomicUsize;\nfn bad() { let _ = AtomicUsize::new(0); }\n")
        with self.assertRaisesRegex(ValueError, "AtomicUsize"):
            check_determinism_policy(self.root)

    def test_cfg_test_and_allowlisted_coordinators_pass(self):
        self.write(
            "crates/ir-index/src/whole/pure.rs",
            "pub struct AtomicInstruction;\n#[cfg(test)]\nmod tests { use std::collections::HashSet; fn t() { let _ = HashSet::<u32>::new(); } }\n#[cfg(all(test, unix))]\nfn unix_test() { let _ = std::time::Instant::now(); }\n",
        )
        self.write("crates/ir-index/src/whole/worklist.rs", "use std::sync::atomic::AtomicUsize;\nfn ok() { let _ = AtomicUsize::new(0); }\n")
        self.write("crates/ir-index/src/whole/catalog.rs", "use std::collections::HashMap;\nfn ok() { let _ = HashMap::<u32, u32>::new(); }\n")
        check_determinism_policy(self.root)

    def test_doc_cfg_test_and_raw_ident_and_inc_are_still_checked(self):
        self.write(
            "crates/ir-index/src/whole/pure.rs",
            '#[doc = "cfg(test)"]\nfn prod() { let _ = std::collections::r#HashMap::<u32, u32>::new(); }\n',
        )
        with self.assertRaisesRegex(ValueError, "HashMap"):
            check_determinism_policy(self.root)

        self.write("crates/ir-index/src/whole/pure.rs", "fn ok() {}\n")
        inc = self.root / "crates/ir-index/src/whole/helper.inc"
        inc.write_text("use std::collections::HashSet;\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "HashSet"):
            check_determinism_policy(self.root, extra_paths={inc})


class DependencyAllowlistTests(unittest.TestCase):
    @staticmethod
    def _metadata(edges: dict[str, list[tuple[str, str | None, str | None]]]) -> dict:
        names = set(edges)
        for deps in edges.values():
            for dep, _, _ in deps:
                names.add(dep)
        ids = {name: f"path+file:///ws/{name}#{name}@0.1.0" for name in sorted(names)}
        packages = [{"id": ids[n], "name": n} for n in sorted(names)]
        nodes = []
        for n in sorted(names):
            grouped: dict[str, list[dict]] = {}
            for dep, kind, target in edges.get(n, ()):
                grouped.setdefault(dep, []).append({"kind": kind, "target": target})
            nodes.append({
                "id": ids[n],
                "deps": [{"pkg": ids[d], "dep_kinds": kinds} for d, kinds in grouped.items()],
            })
        return {
            "packages": packages,
            "workspace_members": [ids[n] for n in sorted(names)],
            "resolve": {"nodes": nodes},
        }

    def test_checker_rejects_all_dependency_kinds_and_sources(self):
        checker = "ir-cert-check"
        check_dependency_allowlist(self._metadata({checker: []}))
        for kind in (None, "build", "dev"):
            with self.subTest(kind=kind, source="workspace"):
                md = self._metadata({checker: [("ir-core", kind, "cfg(unix)")]})
                with self.assertRaisesRegex(ValueError, "ir-cert-check.*forbidden dependency on ir-core"):
                    check_dependency_allowlist(md)
            with self.subTest(kind=kind, source="registry"):
                md = self._metadata({checker: []})
                md["packages"][0]["dependencies"] = [
                    {"name": "external", "kind": kind, "optional": kind != "dev", "target": "cfg(windows)"}
                ]
                with self.assertRaisesRegex(ValueError, "ir-cert-check.*forbidden dependency on external"):
                    check_dependency_allowlist(md)

    def test_clean_round54_adapter_and_boundary_closures_pass(self):
        md = self._metadata({
            "ir-core": [],
            "arch-common": [("ir-core", None, None)],
            "ir-protocol": [("arch-common", None, None), ("ir-core", None, None)],
            "ir-linux-adapter": [("ir-protocol", None, "cfg(target_os = \"linux\")")],
            "ir-mgba-adapter": [("ir-protocol", None, None)],
            "ir-image": [("arch-common", None, None), ("ir-core", None, None)],
            "ir-workbench": [("ir-image", None, None), ("ir-protocol", None, None)],
        })
        check_dependency_allowlist(md)

    def test_adapter_rejects_transitive_target_specific_and_dev_edges(self):
        md_trans = self._metadata({
            "ir-core": [],
            "arch-common": [("ir-core", None, None)],
            "ir-index": [("ir-core", None, None)],
            "ir-runtime": [("ir-index", None, None)],
            "ir-protocol": [("arch-common", None, None)],
            "ir-linux-adapter": [
                ("ir-protocol", None, None),
                ("ir-runtime", None, "cfg(all(target_os = \"linux\", target_arch = \"x86_64\"))"),
            ],
        })
        with self.assertRaisesRegex(ValueError, r"ir-linux-adapter.*forbidden transitive.*ir-runtime -> ir-index"):
            check_dependency_allowlist(md_trans)

        md_build = self._metadata({
            "ir-core": [],
            "arch-common": [("ir-core", None, None)],
            "ir-protocol": [("arch-common", "build", None)],
            "arch-gba": [("ir-core", None, None)],
            "ir-mgba-adapter": [("ir-protocol", None, None), ("arch-gba", "build", None)],
        })
        with self.assertRaisesRegex(ValueError, r"ir-mgba-adapter.*arch-gba"):
            check_dependency_allowlist(md_build)

        md_dev = self._metadata({
            "ir-core": [],
            "arch-common": [("ir-core", None, None)],
            "ir-protocol": [("arch-common", None, None)],
            "ir-runtime": [("ir-core", None, None)],
            "ir-mgba-adapter": [("ir-protocol", None, None), ("ir-runtime", "dev", None)],
        })
        with self.assertRaisesRegex(ValueError, r"ir-mgba-adapter.*forbidden dev-dependency on ir-runtime"):
            check_dependency_allowlist(md_dev)

    def test_protocol_image_and_workbench_forbid_upward_edges(self):
        for crate, bad_dep in (
            ("ir-analysis", "arch-x86"),
            ("ir-protocol", "arch-x86"),
            ("ir-image", "ir-sat"),
            ("ir-image", "ir-index"),
            ("ir-sat", "ir-workbench"),
            ("ir-workbench", "ir-cli"),
            ("ir-workbench", "ir-report"),
        ):
            with self.subTest(crate=crate, bad_dep=bad_dep):
                md = self._metadata({
                    "ir-core": [],
                    bad_dep: [("ir-core", None, None)],
                    crate: [(bad_dep, None, None)],
                })
                with self.assertRaisesRegex(ValueError, rf"{crate}.*{bad_dep}"):
                    check_dependency_allowlist(md)

    def test_direct_declared_and_transitive_dev_edges_are_rejected(self):
        # Adapter declaring arch-common directly is rejected even though transitive via ir-protocol is allowed.
        md_direct = self._metadata({
            "ir-core": [],
            "arch-common": [("ir-core", None, None)],
            "ir-protocol": [("arch-common", None, None)],
            "ir-mgba-adapter": [("ir-protocol", None, None)],
        })
        for pkg in md_direct["packages"]:
            if pkg["name"] == "ir-mgba-adapter":
                pkg["dependencies"] = [
                    {"name": "ir-protocol", "kind": None, "path": "/ws/ir-protocol"},
                    {"name": "arch-common", "kind": None, "path": "/ws/arch-common"},
                ]
        with self.assertRaisesRegex(ValueError, r"ir-mgba-adapter.*forbidden direct dependency on arch-common"):
            check_dependency_allowlist(md_direct)

        # Inactive optional declared edge in packages[].dependencies is rejected even if absent from resolve.
        md_opt = self._metadata({
            "ir-core": [],
            "arch-common": [("ir-core", None, None)],
            "ir-protocol": [("arch-common", None, None)],
            "ir-linux-adapter": [("ir-protocol", None, None)],
        })
        for pkg in md_opt["packages"]:
            if pkg["name"] == "ir-linux-adapter":
                pkg["dependencies"] = [
                    {"name": "ir-protocol", "kind": None, "path": "/ws/ir-protocol"},
                    {"name": "ir-runtime", "kind": None, "optional": True, "path": "/ws/ir-runtime"},
                ]
        with self.assertRaisesRegex(ValueError, r"ir-linux-adapter.*forbidden direct dependency on ir-runtime"):
            check_dependency_allowlist(md_opt)

        # Transitive dev-dependency closure pulling in forbidden crate is rejected.
        md_tdev = self._metadata({
            "ir-core": [],
            "arch-common": [("ir-core", None, None)],
            "arch-x86": [("arch-common", None, None)],
            "test-helper": [("arch-x86", None, None)],
            "ir-protocol": [("arch-common", None, None)],
            "ir-mgba-adapter": [("ir-protocol", None, None), ("test-helper", "dev", None)],
        })
        with self.assertRaisesRegex(ValueError, r"ir-mgba-adapter.*forbidden.*dev-dependency"):
            check_dependency_allowlist(md_tdev)

    def test_check_query_only_graphs_checks_ir_sat_all_features(self):
        from unittest import mock
        from pathlib import Path
        from tools.check_workspace_policy import check_query_only_graphs

        calls = []

        def fake_run(cmd, **_kwargs):
            calls.append(cmd)
            if "ir-sat" in cmd:
                return mock.Mock(returncode=0, stdout="ir-sat v0.1.0\nir-workbench v0.1.0\n", stderr="")
            return mock.Mock(returncode=0, stdout="ir-core v0.1.0\n", stderr="")

        with mock.patch("tools.check_workspace_policy.check_versions_manifest"), \
             mock.patch("tools.check_workspace_policy.subprocess.run", side_effect=fake_run):
            with self.assertRaisesRegex(ValueError, r"ir-sat.*ir-workbench"):
                check_query_only_graphs(Path("."), {"ir-sat"})
        self.assertTrue(any("-p" in c and "ir-sat" in c and "--all-features" in c for c in calls))
