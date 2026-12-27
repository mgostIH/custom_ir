import json
from pathlib import Path
import tarfile
import tempfile
import unittest

from release_package import (
    classify_mgba_adapter, find_forbidden_paths, parse_dynamic_tags,
    validate_archive_name, verify_elf_x86_64, verify_source_layout, write_deterministic_tar_gz,
)
from release_smoke import (
    BARE_MCP_TOOLS, FULL_MCP_TOOLS, MCP_TOOLS_LIST_MAX_BYTES,
    check_mcp_stdio, check_proof_workflows, extract_archive, verify_checksums,
)


class ReleasePackageTests(unittest.TestCase):
    def test_parse_dynamic_tags_and_forbidden_paths(self):
        sample = (
            ' 0x000000000000001d (RUNPATH)            Library runpath: [/home/dev/mgba/build]\n'
            ' 0x0000000000000001 (NEEDED)             Shared library: [libmgba.so.0.11]\n'
            ' 0x0000000000000001 (NEEDED)             Shared library: [libc.so.6]\n'
        )
        tags = parse_dynamic_tags(sample)
        self.assertEqual(tags['RUNPATH'], ['/home/dev/mgba/build'])
        self.assertEqual(tags['NEEDED'], ['libmgba.so.0.11', 'libc.so.6'])
        bad = find_forbidden_paths(tags)
        self.assertEqual(bad, ['RUNPATH:/home/dev/mgba/build'])
        self.assertEqual(classify_mgba_adapter({'needed': tags['NEEDED'], 'forbidden_paths': bad}), 'live_nonportable')
        self.assertEqual(classify_mgba_adapter({'needed': ['libc.so.6'], 'forbidden_paths': []}), 'stub')
        self.assertEqual(classify_mgba_adapter({'needed': ['libmgba.so.0.11', 'libc.so.6'], 'forbidden_paths': []}), 'live')

    def test_deterministic_tar_gz_and_checksum_verification(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            a = root / 'a.tar.gz'
            b = root / 'b.tar.gz'
            payload = {'b.txt': b'hello\n', 'a.txt': b'world\n'}
            write_deterministic_tar_gz(a, 'pkg-1', payload)
            write_deterministic_tar_gz(b, 'pkg-1', dict(reversed(list(payload.items()))))
            self.assertEqual(a.read_bytes(), b.read_bytes())

            ext = root / 'ext'
            ext.mkdir()
            top = extract_archive(a, ext)
            with self.assertRaisesRegex(ValueError, 'SHA256SUMS missing'):
                verify_checksums(top)

    def test_verify_source_layout_distinguishes_archive_from_git(self):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            repo = base / 'custom_ir'
            solver = base / 'sat_solver'
            repo.mkdir()
            solver.mkdir()
            (repo / 'sat_solver.rev').write_text('a' * 40 + '\n', encoding='utf-8')
            (solver / 'Cargo.toml').write_text('[package]\nname = "sat"\n', encoding='utf-8')

            info = verify_source_layout(repo, solver, require_git=False)
            self.assertEqual(info['source_mode'], 'source_archive')
            self.assertFalse(info['sat_solver_verified'])
            self.assertEqual(info['sat_solver_rev'], 'a' * 40)

            with self.assertRaisesRegex(ValueError, 'requires Git checkouts'):
                verify_source_layout(repo, solver, require_git=True)

    def test_extract_archive_rejects_traversal(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            bad = root / 'bad.tar.gz'
            with tarfile.open(bad, 'w:gz') as tf:
                import io
                info = tarfile.TarInfo(name='../escape')
                data = b'nope'
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            ext = root / 'ext'
            ext.mkdir()
            with self.assertRaisesRegex(ValueError, 'unsafe tar entry'):
                extract_archive(bad, ext)

    def test_archive_name_rpath_elf_and_link_guards(self):
        self.assertEqual(validate_archive_name('custom-ir-v0.1.0-linux-x86_64.tar.gz'), 'custom-ir-v0.1.0-linux-x86_64')
        for bad_name in ('SHA256SUMS', 'MANIFEST.json', '.tar.gz', '../x.tar.gz', 'foo<bar>.tar.gz', 'a/b.tar.gz', 'x.zip'):
            with self.subTest(bad_name=bad_name), self.assertRaises(ValueError):
                validate_archive_name(bad_name)

        self.assertEqual(
            find_forbidden_paths({'NEEDED': ['libc.so.6'], 'RPATH': [], 'RUNPATH': ['/opt/mgba/build']}),
            ['RUNPATH:/opt/mgba/build'],
        )
        self.assertEqual(
            find_forbidden_paths({'NEEDED': ['/usr/lib/libc.so.6'], 'RPATH': [], 'RUNPATH': []}),
            ['NEEDED:/usr/lib/libc.so.6'],
        )
        self.assertEqual(
            find_forbidden_paths({'NEEDED': [], 'RPATH': [], 'RUNPATH': ['$ORIGIN/../../outside']}),
            ['RUNPATH:$ORIGIN/../../outside'],
        )
        self.assertEqual(
            find_forbidden_paths({'NEEDED': [], 'RPATH': [], 'RUNPATH': ['/usr/lib/x86_64-linux-gnu']}),
            [],
        )
        self.assertEqual(
            find_forbidden_paths({'NEEDED': [], 'RPATH': [], 'RUNPATH': ['/usr/lib:']}),
            ['RUNPATH:<empty>'],
        )
        self.assertEqual(
            find_forbidden_paths({'NEEDED': [], 'RPATH': [], 'RUNPATH': ['/usr/lib/../../opt/mgba/build']}),
            ['RUNPATH:/usr/lib/../../opt/mgba/build'],
        )
        self.assertEqual(
            find_forbidden_paths({'NEEDED': [], 'RPATH': [], 'RUNPATH': ['relative/lib']}),
            ['RUNPATH:relative/lib'],
        )
        # Bracket ']' inside a legal path must not truncate parsing before later RUNPATH entries.
        bracket_sample = ' 0x000000000000001d (RUNPATH) Library runpath: [/opt/a]b:/home/dev/lib]\n'
        self.assertEqual(parse_dynamic_tags(bracket_sample)['RUNPATH'], ['/opt/a]b:/home/dev/lib'])
        self.assertEqual(
            find_forbidden_paths(parse_dynamic_tags(bracket_sample)),
            ['RUNPATH:/opt/a]b', 'RUNPATH:/home/dev/lib'],
        )
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            pkg = root / 'pkg'
            bin_dir = pkg / 'bin'
            lib_dir = pkg / 'lib'
            bin_dir.mkdir(parents=True)
            lib_dir.mkdir(parents=True)
            fake_bin = bin_dir / 'custom-ir'
            fake_bin.write_bytes(b'\x7fELF\x02\x01' + b'\x00' * 10 + b'\x02\x00\xb7\x00')
            with self.assertRaisesRegex(ValueError, 'not x86-64 ELF'):
                verify_elf_x86_64(fake_bin)
            self.assertEqual(
                find_forbidden_paths({'NEEDED': [], 'RPATH': [], 'RUNPATH': ['$ORIGIN/../lib']}, bin_path=fake_bin, pkg_root=pkg),
                [],
            )
            self.assertEqual(
                find_forbidden_paths({'NEEDED': [], 'RPATH': [], 'RUNPATH': ['$ORIGIN/../../lib']}, bin_path=fake_bin, pkg_root=pkg),
                ['RUNPATH:$ORIGIN/../../lib'],
            )
            # Symlink member and extra top-level regular file must both be rejected.
            sym_tar = root / 'sym.tar.gz'
            with tarfile.open(sym_tar, 'w:gz') as tf:
                link = tarfile.TarInfo(name='pkg/evil')
                link.type = tarfile.SYMTYPE
                link.linkname = 'other'
                tf.addfile(link)
            ext1 = root / 'ext1'
            ext1.mkdir()
            with self.assertRaisesRegex(ValueError, 'link entry disallowed'):
                extract_archive(sym_tar, ext1)

            extra_tar = root / 'extra.tar.gz'
            with tarfile.open(extra_tar, 'w:gz') as tf:
                import io
                d = tarfile.TarInfo(name='pkg/a.txt')
                d.size = 1
                tf.addfile(d, io.BytesIO(b'x'))
                e = tarfile.TarInfo(name='stray.txt')
                e.size = 1
                tf.addfile(e, io.BytesIO(b'y'))
            ext2 = root / 'ext2'
            ext2.mkdir()
            with self.assertRaisesRegex(ValueError, 'single top-level directory'):
                extract_archive(extra_tar, ext2)

    def test_verify_source_layout_rejects_noncanonical_solver_when_required(self):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            repo = base / 'custom_ir'
            alt = base / 'alt_solver'
            repo.mkdir()
            alt.mkdir()
            (repo / 'sat_solver.rev').write_text('a' * 40 + '\n', encoding='utf-8')
            (alt / 'Cargo.toml').write_text('[package]\nname = "sat"\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'canonical sibling'):
                verify_source_layout(repo, alt, require_canonical_solver=True)

    def test_check_proof_workflows_distinguishes_export_only_and_lean_verified(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            fake_cli = root / 'fake-cli'
            fake_cli.write_text(
                '#!/usr/bin/env python3\n'
                'import json, sys\n'
                'from pathlib import Path\n'
                'args = sys.argv[1:]\n'
                'lean_src = "def intMix : Function := {}\\ndef runFunction := ()\\n"\n'
                'if args[0] == "compare":\n'
                '    if "avx2_add8_buggy" in args:\n'
                '        print(json.dumps({"verdict": "Divergent", "failure_kind": "ReplayedCounterexample"}))\n'
                '        sys.exit(1)\n'
                '    print(json.dumps({"verdict": "Equivalent", "contract": {"premises": ["ram:0x100000:32"]}}))\n'
                '    sys.exit(0)\n'
                'if args[0] == "export-lean":\n'
                '    Path(args[args.index("--out") + 1]).write_text(lean_src, encoding="utf-8")\n'
                '    sys.exit(0)\n',
                encoding='utf-8',
            )
            fake_cli.chmod(0o755)
            fake_lean = root / 'fake-lean'
            fake_lean.write_text(
                '#!/usr/bin/env python3\n'
                'import sys\n'
                'from pathlib import Path\n'
                'txt = Path(sys.argv[1]).read_text(encoding="utf-8")\n'
                'sys.exit(0 if "Word.ofNat 64 63" in txt else 1)\n',
                encoding='utf-8',
            )
            fake_lean.chmod(0o755)
            dummy_elf = root / 'dummy.elf'
            dummy_elf.write_bytes(b'')
            env = {'PATH': '/usr/bin:/bin'}

            export_only = check_proof_workflows(fake_cli, dummy_elf, root, root, env, lean_bin=None)
            self.assertEqual(export_only['export_lean'], 'export_only')
            self.assertNotIn('mcp_export_lean_parity', export_only)

            verified = check_proof_workflows(fake_cli, dummy_elf, root, root, env, lean_bin=str(fake_lean))
            self.assertEqual(verified['export_lean'], 'kernel_verified')
            self.assertEqual(verified['compare_ram_negative'], 'Divergent_exit_1_replayed')

    def test_check_mcp_stdio_slim_contract_and_rejects_live_flag(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            fake_cli = root / 'fake-cli'
            bare_names = sorted(BARE_MCP_TOOLS)
            full_names = sorted(FULL_MCP_TOOLS)
            fake_cli.write_text(
                '#!/usr/bin/env python3\n'
                'import json, sys\n'
                'from pathlib import Path\n'
                'args = sys.argv[1:]\n'
                'if args[0] == "elf":\n'
                '    Path(args[args.index("--index-out") + 1]).write_bytes(b"idx")\n'
                '    sys.exit(0)\n'
                'if args[0] == "overlay":\n'
                '    Path(args[args.index("--output") + 1]).write_text("{}", encoding="utf-8")\n'
                '    sys.exit(0)\n'
                'if args[0] == "mcp":\n'
                '    if "--allow-live-runtime" in args:\n'
                '        print("custom-ir mcp: unknown option --allow-live-runtime", file=sys.stderr)\n'
                '        sys.exit(1)\n'
                '    if "--rom" in args:\n'
                '        print("custom-ir mcp: use --n64 PATH to select an N64 ROM", file=sys.stderr)\n'
                '        sys.exit(1)\n'
                f'    bare = {bare_names!r}\n'
                f'    full = {full_names!r}\n'
                '    names = full if "--writable-overlay" in args else bare\n'
                '    for line in sys.stdin:\n'
                '        req = json.loads(line)\n'
                '        if "id" not in req:\n'
                '            continue\n'
                '        if req["method"] == "initialize":\n'
                '            res = {"protocolVersion": "2025-11-25", "capabilities": {"tools": {}},\n'
                '                   "serverInfo": {"name": "fake", "version": "0.1"}}\n'
                '        elif req["method"] == "tools/list":\n'
                '            res = {"tools": [{"name": n, "inputSchema": {"type": "object"}} for n in names]}\n'
                '        elif req["method"] == "tools/call":\n'
                '            if req["params"]["name"] == "compare":\n'
                '                a = req["params"]["arguments"]\n'
                '                assert "left_ir" in a and "right_ir" in a and a["format"] == "json"\n'
                '                inner = json.dumps({"verdict": "Equivalent"})\n'
                '                res = {"isError": False, "content": [{"text": json.dumps({"output": inner, "truncated": False})}]}\n'
                '            else:\n'
                '                assert req["params"]["name"] == "find_symbols"\n'
                '                a = req["params"]["arguments"]\n'
                '                assert a["json"] is True\n'
                '                inner = json.dumps({\n'
                '                    "pattern": a["pattern"],\n'
                '                    "functions": [{\n'
                '                        "id": "0x401140/ctx0",\n'
                '                        "display": "smoke_fn@0x401140/ctx0",\n'
                '                        "entry": [0, 4198720],\n'
                '                        "name": "smoke_fn",\n'
                '                        "demangled": None,\n'
                '                        "indexed": True,\n'
                '                    }],\n'
                '                    "objects": [],\n'
                '                    "rtti_truncated": False,\n'
                '                })\n'
                '                res = {"isError": False, "content": [{"text": json.dumps({"output": inner, "truncated": False})}]}\n'
                '        print(json.dumps({"jsonrpc": "2.0", "id": req["id"], "result": res}))\n',
                encoding='utf-8',
            )
            fake_cli.chmod(0o755)
            dummy_elf = root / 'smoke.elf'
            dummy_elf.write_bytes(b'')
            env = {'PATH': '/usr/bin:/bin'}

            summary = check_mcp_stdio(fake_cli, root, env, elf=dummy_elf, work_dir=root)
            self.assertEqual(summary['bare_tools_count'], 10)
            self.assertEqual(summary['full_tools_count'], 12)
            self.assertLessEqual(summary['bare_tools_bytes'], MCP_TOOLS_LIST_MAX_BYTES)
            self.assertLessEqual(summary['full_tools_bytes'], MCP_TOOLS_LIST_MAX_BYTES)
            self.assertEqual(summary['compare_inline'], 'Equivalent')
            self.assertTrue(summary['allow_live_runtime_rejected'])
            self.assertTrue(summary['rom_flag_rejected'])
            self.assertTrue(summary['bound_find_symbols_ok'])

            # Bare MCP leaking `annotate` must fail.
            leak_cli = root / 'leak-cli'
            leak_cli.write_text(
                fake_cli.read_text(encoding='utf-8').replace(
                    'names = full if "--writable-overlay" in args else bare',
                    'names = full',
                ),
                encoding='utf-8',
            )
            leak_cli.chmod(0o755)
            with self.assertRaisesRegex(ValueError, 'unexpected bare MCP tools/list'):
                check_mcp_stdio(leak_cli, root, env)

            # Oversized compact tools/list (> 16,000 B) must fail.
            big_cli = root / 'big-cli'
            big_cli.write_text(
                fake_cli.read_text(encoding='utf-8').replace(
                    '"inputSchema": {"type": "object"}',
                    '"description": "x" * 2000, "inputSchema": {"type": "object"}',
                ),
                encoding='utf-8',
            )
            big_cli.chmod(0o755)
            with self.assertRaisesRegex(ValueError, 'compact JSON is'):
                check_mcp_stdio(big_cli, root, env)

            # Zero-match find_symbols echoing pattern must fail.
            zero_cli = root / 'zero-find-cli'
            zero_cli.write_text(
                fake_cli.read_text(encoding='utf-8').replace(
                    '"functions": [{\n                        "id": "0x401140/ctx0",\n                        "display": "smoke_fn@0x401140/ctx0",\n                        "entry": [0, 4198720],\n                        "name": "smoke_fn",\n                        "demangled": None,\n                        "indexed": True,\n                    }],',
                    '"functions": [],',
                ),
                encoding='utf-8',
            )
            zero_cli.chmod(0o755)
            with self.assertRaisesRegex(ValueError, 'no smoke_fn match row'):
                check_mcp_stdio(zero_cli, root, env, elf=dummy_elf, work_dir=root)

            # Scalar integer entry (instead of serialized Pc tuple [ctx, pc]) must fail.
            int_entry_cli = root / 'int-entry-cli'
            int_entry_cli.write_text(
                fake_cli.read_text(encoding='utf-8').replace('"entry": [0, 4198720]', '"entry": 4198720'),
                encoding='utf-8',
            )
            int_entry_cli.chmod(0o755)
            with self.assertRaisesRegex(ValueError, 'no smoke_fn match row'):
                check_mcp_stdio(int_entry_cli, root, env, elf=dummy_elf, work_dir=root)

            # Non-zero context (with matching /ctx1 id) or mismatched id must fail.
            for label, edits in [
                ('bad-ctx', [('"entry": [0, 4198720]', '"entry": [1, 4198720]'), ('"id": "0x401140/ctx0"', '"id": "0x401140/ctx1"')]),
                ('bad-id', [('"id": "0x401140/ctx0"', '"id": "4198720"')]),
            ]:
                bad_cli = root / f'{label}-cli'
                text = fake_cli.read_text(encoding='utf-8')
                for old, new in edits:
                    text = text.replace(old, new)
                bad_cli.write_text(text, encoding='utf-8')
                bad_cli.chmod(0o755)
                with self.assertRaisesRegex(ValueError, 'no smoke_fn match row'):
                    check_mcp_stdio(bad_cli, root, env, elf=dummy_elf, work_dir=root)

            # Unindexed smoke_fn row must fail structured JSON check.
            unindexed_cli = root / 'unindexed-find-cli'
            unindexed_cli.write_text(
                fake_cli.read_text(encoding='utf-8').replace('"indexed": True', '"indexed": False'),
                encoding='utf-8',
            )
            unindexed_cli.chmod(0o755)
            with self.assertRaisesRegex(ValueError, 'no smoke_fn match row'):
                check_mcp_stdio(unindexed_cli, root, env, elf=dummy_elf, work_dir=root)

            # Wrong diagnostic on --rom failure must fail.
            wrong_rom_cli = root / 'wrong-rom-cli'
            wrong_rom_cli.write_text(
                fake_cli.read_text(encoding='utf-8').replace(
                    'print("custom-ir mcp: use --n64 PATH to select an N64 ROM", file=sys.stderr)',
                    'print("error: unrelated failure", file=sys.stderr)',
                ),
                encoding='utf-8',
            )
            wrong_rom_cli.chmod(0o755)
            with self.assertRaisesRegex(ValueError, 'mcp --rom did not fail with expected diagnostic'):
                check_mcp_stdio(wrong_rom_cli, root, env)

            # Loose substring match with extra prefix on --allow-live-runtime must fail.
            wrong_live_cli = root / 'wrong-live-cli'
            wrong_live_cli.write_text(
                fake_cli.read_text(encoding='utf-8').replace(
                    'print("custom-ir mcp: unknown option --allow-live-runtime", file=sys.stderr)',
                    'print("prefix: custom-ir mcp: unknown option --allow-live-runtime", file=sys.stderr)',
                ),
                encoding='utf-8',
            )
            wrong_live_cli.chmod(0o755)
            with self.assertRaisesRegex(ValueError, 'mcp --allow-live-runtime did not fail with expected diagnostic'):
                check_mcp_stdio(wrong_live_cli, root, env)
