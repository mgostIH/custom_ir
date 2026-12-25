import json
from pathlib import Path
import tarfile
import tempfile
import unittest

from release_package import (
    classify_mgba_adapter, find_forbidden_paths, parse_dynamic_tags,
    validate_archive_name, verify_elf_x86_64, verify_source_layout, write_deterministic_tar_gz,
)
from release_smoke import check_proof_workflows, extract_archive, verify_checksums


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
                '    sys.exit(0)\n'
                'if args[0] == "mcp":\n'
                '    for line in sys.stdin:\n'
                '        req = json.loads(line)\n'
                '        if "id" not in req: continue\n'
                '        if req["method"] == "initialize":\n'
                '            print(json.dumps({"jsonrpc": "2.0", "id": req["id"], "result": {}}))\n'
                '        else:\n'
                '            print(json.dumps({"jsonrpc": "2.0", "id": req["id"], "result": {"isError": False, "content": [{"text": json.dumps({"output": lean_src})}]}}))\n',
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
            self.assertTrue(export_only['mcp_export_lean_parity'])

            verified = check_proof_workflows(fake_cli, dummy_elf, root, root, env, lean_bin=str(fake_lean))
            self.assertEqual(verified['export_lean'], 'kernel_verified')
            self.assertEqual(verified['compare_ram_negative'], 'Divergent_exit_1_replayed')
