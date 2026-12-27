import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from make_project import INDEX_VERSION, bind


class LocalElfSymbols(unittest.TestCase):
    def fixture(self, hidden_alias=False, conflicting_contract=False, bias=0, row_delta=0, ifunc=False, result=None):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        folder = Path(scratch.name)
        elf, index, pack = [folder / name for name in ("runtime.elf", "image.index", "pack.jsonl")]
        # Two local definitions of the same symbol can survive in the ELF.
        # The second address still has a different primary function-row name.
        kind = "gnu_indirect_function" if ifunc else "function"
        first = f".type runtime,@{kind}\nruntime: ret\n"
        if conflicting_contract:
            first = ".type alias,@function\nalias:\n" + first
        second = ".globl other\n.type other,@function\nother:\n"
        second += ".type runtime,@function\nruntime:\n" if hidden_alias else ""
        second += "ret\n"
        objects = []
        for n, source in enumerate((first, second)):
            obj = folder / f"{n}.o"
            subprocess.run(["cc", "-x", "assembler", "-c", "-o", obj, "-"], input=source, text=True, check=True)
            objects.append(obj)
        entry = 0x401000
        subprocess.run(["cc", "-nostdlib", "-pie" if bias else "-no-pie", f"-Wl,-Ttext={entry:#x},-e,{entry:#x}", "-o", elf, *objects], check=True)
        entry += bias
        sha1 = hashlib.sha1(elf.read_bytes()).hexdigest()
        identity = {"isa": "x86", "abi": "sysv"}
        complete = {"kind": "complete", "body": {"machine": {}, "local": {}}, "sites": {}, "transfers": {}}

        def function(name, address, product):
            return {"kind": "function", "data": {"name": name, "entry": [0, address],
                    "component": {"read_authority": "numeric", "result": product,
                                  "diagnostics": [], "delegation_truncated": False}}}

        with gzip.open(index, "wt", encoding="utf-8") as out:
            for row in [
                {"kind": "header", "version": INDEX_VERSION, "header": {"semantic_contract": {
                    "sha1": sha1, **identity, "placement": {"kind": "elf64", "load_base": bias,
                        "mode": "position_independent" if bias else "fixed"}}}},
                function("runtime", entry + row_delta, result or complete),
                function("other", entry + 1, complete),
                {"kind": "end"},
            ]:
                out.write(json.dumps(row) + "\n")
        pack.write_text(json.dumps({"version": 1, **identity}) + '\n{"symbol":"runtime","noreturn":true}\n', encoding="utf-8")
        if conflicting_contract:
            with pack.open("a", encoding="utf-8") as out:
                out.write('{"symbol":"alias","noreturn":true}\n')
        return index, pack, elf, entry

    def test_current_writer_and_previous_schema(self):
        index, pack, elf, placed = self.fixture()
        launcher = ([os.environ['CUSTOM_IR']] if 'CUSTOM_IR' in os.environ else
                    ['cargo', 'run', '--locked', '--offline', '--quiet', '-p', 'ir-cli', '--bin', 'custom-ir', '--'])
        subprocess.run([*launcher, 'index', 'elf', elf, '--index-out', index],
                       cwd=Path(__file__).resolve().parents[2], check=True)
        self.assertIn(placed, bind(index, pack, True, elf=elf)[1])
        for version in (INDEX_VERSION - 1, 1, INDEX_VERSION + 1):
            with self.subTest(version=version):
                with gzip.open(index, "wt", encoding="utf-8") as out:
                    out.write(json.dumps({"kind": "header", "version": version}) + "\n")
                with self.assertRaisesRegex(ValueError, rf"unsupported index version {version} \(expected {INDEX_VERSION}\)"):
                    bind(index, pack)

    def test_skip_declared_local_bodies_including_failed_rows(self):
        for result in ({"kind": "complete", "body": {"machine": {"declared": True}}},
                       {"kind": "failed", "failure": "limit", "retained": {"declared": True}}):
            with self.subTest(kind=result["kind"]):
                index, pack, elf, _ = self.fixture(result=result)
                self.assertEqual(bind(index, pack, True, elf=elf)[1], {})

    def test_rejects_duplicate_index_keys(self):
        index, pack, _, _ = self.fixture()
        duplicate = f'"version":{INDEX_VERSION - 1},"version":{INDEX_VERSION}'
        for body in (duplicate, f'"header":{{{duplicate}}}'):
            with self.subTest(body=body):
                with gzip.open(index, "wt", encoding="utf-8") as out:
                    out.write('{"kind":"header",' + body + '}\n')
                with self.assertRaisesRegex(ValueError, "duplicate JSON key: version"):
                    bind(index, pack)

    def test_rejects_float_schema_even_when_numerically_equal(self):
        index, pack, _, _ = self.fixture()
        with gzip.open(index, "wt", encoding="utf-8") as out:
            out.write(json.dumps({"kind": "header", "version": float(INDEX_VERSION)}) + "\n")
        with self.assertRaisesRegex(ValueError, "unsupported index version"):
            bind(index, pack)

    def test_requires_the_placed_definition_not_an_overridden_entry_label(self):
        bias = 0x70000000
        index, pack, elf, placed = self.fixture(bias=bias)
        self.assertEqual(list(bind(index, pack, True, elf=elf)[1]), [placed])
        for delta in (1, -bias):
            index, pack, elf, _ = self.fixture(bias=bias, row_delta=delta)
            with self.assertRaisesRegex(ValueError, "does not match the placed ELF symbol"):
                bind(index, pack, True, elf=elf)

    def test_ifunc_resolver_is_not_a_callable_definition(self):
        index, pack, elf, _ = self.fixture(ifunc=True)
        self.assertEqual(bind(index, pack, True, elf=elf)[1], {})

    def test_ifunc_still_conflicts_with_a_second_definition(self):
        index, pack, elf, _ = self.fixture(ifunc=True, hidden_alias=True)
        with self.assertRaisesRegex(ValueError, "ambiguous local runtime contract"):
            bind(index, pack, True, elf=elf)

    def test_pie_bias_and_placed_segments_must_be_canonical(self):
        for bias in (1 << 47, 0x1001, (1 << 47) - 0x401000, (1 << 64) - 0x1000):
            with self.subTest(bias=bias):
                index, pack, elf, _ = self.fixture(bias=bias)
                with self.assertRaisesRegex(ValueError, "canonical"):
                    bind(index, pack, True, elf=elf)

    def test_rejects_an_elf_alias_hidden_by_another_function_row_name(self):
        index, pack, elf, _ = self.fixture(hidden_alias=True)
        with self.assertRaisesRegex(ValueError, "ambiguous local runtime contract for 'runtime'"):
            bind(index, pack, True, elf=elf)

    def test_rejects_different_contract_names_at_one_elf_address(self):
        index, pack, elf, _ = self.fixture(conflicting_contract=True)
        with self.assertRaisesRegex(ValueError, "ambiguous local runtime contracts 'alias' and 'runtime' at 0x401000"):
            bind(index, pack, True, elf=elf)

    def test_binds_an_unambiguous_name_only_with_its_original_elf(self):
        index, pack, elf, entry = self.fixture(hidden_alias=False)
        self.assertEqual(bind(index, pack)[1], {})
        self.assertEqual(bind(index, pack)[0]["load_base"], 0)
        with self.assertRaisesRegex(ValueError, "requires --elf"):
            bind(index, pack, True)
        self.assertEqual(bind(index, pack, True, elf=elf)[1], {entry: {"address": [0, entry], "noreturn": True}})
        with elf.open("ab") as out:
            out.write(b"different file")
        with self.assertRaisesRegex(ValueError, "SHA-1 does not match"):
            bind(index, pack, True, elf=elf)


if __name__ == "__main__":
    unittest.main()
