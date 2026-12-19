import gzip
import json
from pathlib import Path
import tempfile
import unittest

from cert_round import b1_waves, left_jobs_for, soundness


class SiteSoundness(unittest.TestCase):
    @staticmethod
    def archive(path, sites):
        rows = [
            {'kind': 'header', 'version': 28, 'header': {'semantic_contract': {'sha1': 'ab' * 20}}},
            {'kind': 'function', 'data': {'entry': [0, 100], 'indirect_sites': [
                {'kind': 'computed_call', 'source': [0, 104], 'block': block,
                 'completeness': 'exhaustive' if targets else 'open', 'targets': targets}
                for block, targets in sites]}},
            {'kind': 'end', 'functions': 1},
        ]
        with gzip.open(path, 'wt') as stream:
            for row in rows:
                print(json.dumps(row), file=stream)
        return path

    def compare(self, before, after):
        with tempfile.TemporaryDirectory() as folder:
            return soundness(self.archive(Path(folder) / 'before', before), self.archive(Path(folder) / 'after', after))

    def test_same_pc_siblings_cannot_exchange_closed_and_open(self):
        with self.assertRaisesRegex(ValueError, 'lost Exhaustive.*open_to_exhaustive.*1'):
            self.compare([(1, [[0, 200]]), (2, [])], [(1, []), (2, [[0, 200]])])

    def test_closed_target_replacement_including_context_is_reported(self):
        with self.assertRaisesRegex(ValueError, r'changed Exhaustive targets.*lost=.*0, 200.*added=.*1, 200'):
            self.compare([(1, [[0, 200]])], [(1, [[1, 200]])])

    def test_duplicate_identity_is_not_counted_as_another_transfer(self):
        with self.assertRaisesRegex(ValueError, 'ambiguous transfer identity'):
            self.compare([(1, [])], [(1, []), (1, [[0, 200]])])

    def test_reordering_preserves_target_sets_and_siblings(self):
        result = self.compare([(1, []), (2, [[1, 200], [0, 300]])], [(2, [[0, 300], [1, 200]]), (1, [])])
        self.assertEqual((result['lost_exhaustive'], result['open_to_exhaustive']), (0, 0))


class FastModeScheduling(unittest.TestCase):
    def test_left_jobs_uses_j4_for_giants_unless_full_serial(self):
        self.assertEqual(left_jobs_for('GeometryDash.linked', False), 4)
        self.assertEqual(left_jobs_for('emerald', False), 4)
        self.assertEqual(left_jobs_for('fmod.alone', False), 4)
        self.assertEqual(left_jobs_for('sqlite3.alone', False), 4)
        self.assertEqual(left_jobs_for('rust_hard', False), 1)
        self.assertEqual(left_jobs_for('GeometryDash.linked', True), 1)
        self.assertEqual(left_jobs_for('emerald', True), 1)

    def test_b1_waves_respect_dependencies_and_parallelize_independent_targets(self):
        targets = [
            ('rust_hard', [], ()),
            ('zlib1.alone', [], ()),
            ('sqlite3.alone', [], ()),
            ('libcocos2d.linked', [], ('zlib1.alone',)),
            ('libExtensions.linked', [], ('libcocos2d.linked', 'sqlite3.alone')),
        ]
        waves = [[t[0] for t in w] for w in b1_waves(targets)]
        self.assertEqual(waves, [
            ['rust_hard', 'zlib1.alone', 'sqlite3.alone'],
            ['libcocos2d.linked'],
            ['libExtensions.linked'],
        ])

    def test_b1_waves_rejects_cycles(self):
        with self.assertRaisesRegex(ValueError, 'cyclic B.1 dependencies'):
            b1_waves([('a', [], ('b',)), ('b', [], ('a',))])
