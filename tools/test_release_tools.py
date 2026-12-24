import json
from pathlib import Path
import tarfile
import tempfile
import unittest

from release_package import (
    classify_mgba_adapter, find_forbidden_paths, parse_dynamic_tags,
    verify_source_layout, write_deterministic_tar_gz,
)
from release_smoke import extract_archive, verify_checksums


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
