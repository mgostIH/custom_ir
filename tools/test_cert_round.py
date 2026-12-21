import gzip
import json
from pathlib import Path
import tempfile
import unittest

from cert_round import b1_waves, inventory, left_jobs_for, soundness


class SiteSoundness(unittest.TestCase):
    @staticmethod
    def archive(path, sites, version=29, *, entry=100, count=0, returns=(), kind='complete',
                truncated=False, trailer_truncated=()):
        data = {'entry': [0, entry]}
        local = {'machine_returns': count, 'machine_return_sites': returns}
        joined = {'indirect_sites': [
            {'kind': 'computed_call', 'source': [0, 104], 'block': block,
             'completeness': 'exhaustive' if targets else 'open', 'targets': targets}
            for block, targets in sites]}
        end = {'kind': 'end', 'functions': 1}
        if version == 29:
            data.update({'failure': 'limit'} if kind == 'failed' else {**local, **joined})
            if truncated:
                data['delegation_truncated'] = True
            if trailer_truncated:
                end['delegation_truncated'] = list(trailer_truncated)
        else:
            result = {'kind': kind}
            if kind == 'failed':
                result.update(failure='limit', retained={})
                joined = {}
            else:
                result.update(body={'local': local, 'machine': {}})
            data.update(component={'result': result, 'delegation_truncated': truncated}, joined=joined)
        rows = [
            {'kind': 'header', 'version': version, 'header': {'semantic_contract': {'sha1': 'ab' * 20}}},
            {'kind': 'function', 'data': data},
            end,
        ]
        with gzip.open(path, 'wt') as stream:
            for row in rows:
                print(json.dumps(row), file=stream)
        return path

    def compare(self, before, after):
        with tempfile.TemporaryDirectory() as folder:
            return soundness(self.archive(Path(folder) / 'before', before), self.archive(Path(folder) / 'after', after, 30))

    def test_v29_and_v30_have_identical_canonical_inventories(self):
        with tempfile.TemporaryDirectory() as folder:
            for kind in ('complete', 'opaque', 'bound_dispatch', 'unbound_static', 'failed'):
                with self.subTest(kind=kind):
                    kwargs = dict(count=3, returns=[[1, 120], [1, 120]], kind=kind)
                    sites = [(4, [[1, 200]]), (7, [])]
                    old = self.archive(Path(folder) / 'old', sites, 29, **kwargs)
                    new = self.archive(Path(folder) / 'new', sites, 30, **kwargs)
                    self.assertEqual(inventory(old)[1:], inventory(new)[1:])
                    current = self.archive(Path(folder) / 'current', sites, 31, **kwargs)
                    self.assertEqual(inventory(new)[1:], inventory(current)[1:])
                    self.assertEqual(soundness(new, current)['candidate']['version'], 31)
                    result = soundness(old, new)
                    self.assertEqual(result['candidate']['machine_returns'], 0 if kind == 'failed' else 3)

    def test_inventory_additions_are_not_silent(self):
        with tempfile.TemporaryDirectory() as folder:
            old = self.archive(Path(folder) / 'old', [], 29)
            for label, kwargs in [('function entries', dict(entry=101)), ('machine_returns', dict(count=1)),
                                  ('machine_return_sites', dict(returns=[[1, 120]])), ('indirect_sites', dict(sites=[(3, [])]))]:
                with self.subTest(label=label), self.assertRaisesRegex(ValueError, label):
                    soundness(old, self.archive(Path(folder) / 'new', kwargs.pop('sites', []), 30, **kwargs))

    def test_v29_trailer_truncation_matches_v30_component_flag(self):
        with tempfile.TemporaryDirectory() as folder:
            old = self.archive(Path(folder) / 'old', [], 29, trailer_truncated=[[0, 100]])
            new = self.archive(Path(folder) / 'new', [], 30, truncated=True)
            self.assertEqual(inventory(old)[1:], inventory(new)[1:])
            soundness(old, new)
            with self.assertRaisesRegex(ValueError, 'changed delegation_truncated'):
                soundness(old, self.archive(Path(folder) / 'untrunc', [], 30, truncated=False))

    def test_failure_flip_on_empty_function_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            old = self.archive(Path(folder) / 'old', [], 29, kind='complete')
            new = self.archive(Path(folder) / 'new', [], 30, kind='failed')
            with self.assertRaisesRegex(ValueError, 'changed failed entries'):
                soundness(old, new)

    def test_rejects_unknown_schemas(self):
        with tempfile.TemporaryDirectory() as folder:
            for version in (28, 32):
                with self.assertRaisesRegex(ValueError, 'invalid header'):
                    inventory(self.archive(Path(folder) / 'bad', [], version))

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
