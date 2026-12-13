import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from make_project import bind


class LocalElfSymbols(unittest.TestCase):
    def fixture(self, hidden_alias=False, conflicting_contract=False):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        folder = Path(scratch.name)
        elf, index, pack = [folder / name for name in ("runtime.elf", "image.index", "pack.jsonl")]
        # Two local definitions of the same symbol can survive in the ELF.
        # The second address still has a different primary function-row name.
        first = ".type runtime,@function\nruntime: ret\n"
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
        subprocess.run(["cc", "-nostdlib", "-no-pie", f"-Wl,-Ttext={entry:#x},-e,{entry:#x}", "-o", elf, *objects], check=True)
        sha1 = hashlib.sha1(elf.read_bytes()).hexdigest()
        identity = {"isa": "x86", "abi": "sysv"}
        with gzip.open(index, "wt", encoding="utf-8") as out:
            for row in [
                {"kind": "header", "version": 22, "header": {"semantic_contract": {
                    "sha1": sha1, **identity, "placement": {"kind": "elf64", "load_base": 0}}}},
                {"kind": "function", "data": {"name": "runtime", "entry": [0, entry]}},
                {"kind": "function", "data": {"name": "other", "entry": [0, entry + 1]}},
                {"kind": "end"},
            ]:
                out.write(json.dumps(row) + "\n")
        pack.write_text(json.dumps({"version": 1, **identity}) + '\n{"symbol":"runtime","noreturn":true}\n', encoding="utf-8")
        if conflicting_contract:
            with pack.open("a", encoding="utf-8") as out:
                out.write('{"symbol":"alias","noreturn":true}\n')
        return index, pack, elf, entry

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
