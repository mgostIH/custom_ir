import gzip
import json
from pathlib import Path
import tempfile
import unittest

from cert_round import (
    INDEX_VERSION, _guard_existing_cache, _prepare_cache_dirs, b1_waves, expansion_diff, index_command, inventory,
    left_jobs_for, load_baseline_cache, sha256, soundness, write_baseline_cache,
)


class LauncherCommands(unittest.TestCase):
    def test_candidate_and_frozen_baseline(self):
        for original, candidate in [
            (['elf', 'test.elf'], ['elf', 'test.elf']),
            (['pe', 'app.dll', '--index-exports'], ['pe', 'app.dll', '--index-exports']),
            (['inspect', '--real', '--checkout', 'input', '--index-private-stack-values'],
             ['gba', '--checkout', 'input', '--index-private-stack-values']),
            (['n64', '--n64', 'test.z64', '--project', 'p', '--max-functions', '4096'],
             ['n64', 'test.z64', '--project', 'p', '--max-functions', '4096']),
        ]:
            with self.subTest(target=original):
                target = ('test', original, ())
                paths = ['--index-out', Path('out/image.index'), '--profile-out', Path('out/profile.json')]
                self.assertEqual(index_command('new', target, Path('out'), 2, {}),
                                 ['new', 'index', *candidate, '--jobs', '2', *paths])
                self.assertEqual(index_command('old', target, Path('out'), 2, {}, baseline=True),
                                 ['old', *original, '--jobs', '2', '--index-all', *paths])

    def test_link_names_and_replay_stay_in_the_right_tree(self):
        target = ('app', ['pe', 'app.exe'], ('ext.linked+optin', 'db.alone'))
        links = dict(zip(target[2], [Path('new/lib index'), Path('new/db')]))
        argv = index_command('new', target, Path('warm'), 12, links, reusable=True, reuse=Path('cold'))
        self.assertEqual(argv[-7:], ['--link', 'ext.dll=new/lib index', '--link', 'db.dll=new/db',
                                    '--replay', '--source', Path('cold')])
        self.assertNotIn('--index-all', argv)
        self.assertEqual(index_command('new', target, Path('cold'), 1, links, reusable=True)[-1], '--replay')


class SiteSoundness(unittest.TestCase):
    @staticmethod
    def archive(path, sites, version=INDEX_VERSION, *, entry=100, count=0, returns=(), kind='complete',
                truncated=False):
        data = {'entry': [0, entry]}
        local = {'machine_returns': count, 'machine_return_sites': returns}
        joined = {'indirect_sites': [
            {'kind': 'computed_call', 'source': [0, 104], 'block': block,
             'completeness': 'exhaustive' if targets else 'open', 'targets': targets}
            for block, targets in sites]}
        end = {'kind': 'end', 'functions': 1}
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
            return soundness(
                self.archive(Path(folder) / 'before', before),
                self.archive(Path(folder) / 'after', after),
            )

    def test_current_schema_has_identical_canonical_inventories(self):
        with tempfile.TemporaryDirectory() as folder:
            for kind in ('complete', 'opaque', 'bound_dispatch', 'unbound_static', 'failed'):
                with self.subTest(kind=kind):
                    kwargs = dict(count=3, returns=[[1, 120], [1, 120]], kind=kind)
                    sites = [(4, [[1, 200]]), (7, [])]
                    old = self.archive(Path(folder) / 'old', sites, INDEX_VERSION, **kwargs)
                    current = self.archive(Path(folder) / 'current', sites, INDEX_VERSION, **kwargs)
                    self.assertEqual(inventory(old)[1:], inventory(current)[1:])
                    result = soundness(old, current)
                    self.assertEqual(result['candidate']['version'], INDEX_VERSION)
                    self.assertEqual(result['candidate']['machine_returns'], 0 if kind == 'failed' else 3)

    def test_inventory_additions_are_not_silent(self):
        with tempfile.TemporaryDirectory() as folder:
            old = self.archive(Path(folder) / 'old', [])
            for label, kwargs in [('function entries', dict(entry=101)), ('machine_returns', dict(count=1)),
                                  ('machine_return_sites', dict(returns=[[1, 120]])), ('indirect_sites', dict(sites=[(3, [])]))]:
                with self.subTest(label=label), self.assertRaisesRegex(ValueError, label):
                    soundness(old, self.archive(Path(folder) / 'new', kwargs.pop('sites', []), **kwargs))

    def test_delegation_truncation_change_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            old = self.archive(Path(folder) / 'old', [], truncated=True)
            new = self.archive(Path(folder) / 'new', [], truncated=True)
            self.assertEqual(inventory(old)[1:], inventory(new)[1:])
            soundness(old, new)
            with self.assertRaisesRegex(ValueError, 'changed delegation_truncated'):
                soundness(old, self.archive(Path(folder) / 'untrunc', [], truncated=False))

    def test_failure_flip_on_empty_function_is_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            old = self.archive(Path(folder) / 'old', [], kind='complete')
            new = self.archive(Path(folder) / 'new', [], kind='failed')
            with self.assertRaisesRegex(ValueError, 'changed failed entries'):
                soundness(old, new)

    def test_rejects_unknown_and_historical_schemas(self):
        with tempfile.TemporaryDirectory() as folder:
            for version in (28, 29, 30, INDEX_VERSION - 1, INDEX_VERSION + 1):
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

    def test_v32_to_v33_normalizes_live_epoch_tag_only(self):
        with tempfile.TemporaryDirectory() as folder:
            def write_site(name, version, installed):
                path = Path(folder) / name
                rows = [
                    {'kind': 'header', 'version': version, 'header': {'semantic_contract': {'sha1': 'ab' * 20}}},
                    {'kind': 'function', 'data': {
                        'entry': [0, 100],
                        'component': {'result': {'kind': 'complete', 'body': {'local': {'machine_returns': 0, 'machine_return_sites': []}, 'machine': {}}}, 'delegation_truncated': False},
                        'joined': {'indirect_sites': [{
                            'kind': 'computed_call', 'source': [0, 104], 'block': 2,
                            'completeness': 'corroborated', 'targets': [[0, 200]],
                            'evidence': {'installed': installed},
                        }]},
                    }},
                    {'kind': 'end', 'functions': 1},
                ]
                with gzip.open(path, 'wt') as stream:
                    for row in rows:
                        print(json.dumps(row), file=stream)
                return path
            old = write_site('old.index', 32, {'binding': [0, 300], 'call': 0, 'load': [2, 1], 'displacement': 0, 'crossings': []})
            same = write_site('same.index', 33, {'binding': [0, 300], 'call': 0, 'load': [2, 1], 'displacement': 0, 'evidence': {'mode': 'live_epoch', 'crossings': []}})
            diff = write_site('diff.index', 33, {'binding': [0, 300], 'call': 0, 'load': [2, 1], 'displacement': 0, 'evidence': {'mode': 'live_epoch', 'crossings': [{'import': {'block': 1, 'target': [0, 400]}}]}})
            soundness(old, same, baseline_version=32, candidate_version=33)
            with self.assertRaisesRegex(ValueError, 'changed indirect_sites'):
                soundness(old, diff, baseline_version=32, candidate_version=33)

    def test_v33_to_v34_allows_additive_corroboration_only(self):
        with tempfile.TemporaryDirectory() as folder:
            def write_site(name, version, site):
                path = Path(folder) / name
                rows = [
                    {'kind': 'header', 'version': version, 'header': {'semantic_contract': {'sha1': 'ab' * 20}}},
                    {'kind': 'function', 'data': {
                        'entry': [0, 100],
                        'component': {'result': {'kind': 'complete', 'body': {'local': {'machine_returns': 0, 'machine_return_sites': []}, 'machine': {}}}, 'delegation_truncated': False},
                        'joined': {'indirect_sites': [site]},
                    }},
                    {'kind': 'end', 'functions': 1},
                ]
                with gzip.open(path, 'wt') as stream:
                    for row in rows:
                        print(json.dumps(row), file=stream)
                return path

            base_rtti = {
                'kind': 'indirect_jump', 'source': [0, 104], 'block': 2,
                'origin': 'table_run', 'completeness': 'open',
                'reason': 'residual_indirect_jump', 'targets': [],
                'evidence': {'slot': {'offset': 1600, 'vptr': -320}},
            }
            good_rtti = {
                'kind': 'indirect_jump', 'source': [0, 104], 'block': 2,
                'origin': 'table_run', 'completeness': 'corroborated',
                'reason': 'slot_of_readonly_tables_stored_at_the_vptr_offset', 'targets': [[0, 200]],
                'evidence': {
                    'slot': {'offset': 1600, 'vptr': -320}, 'derivation': 'all',
                    'conditions': {'stack_frame': True},
                    'writers': [{'target': [0, 200]}],
                    'secondary_rtti': [{'displacement': 320, 'target': [0, 200]}],
                },
            }
            res = soundness(
                write_site('old_rtti.index', 33, base_rtti),
                write_site('good_rtti.index', 34, good_rtti),
                baseline_version=33, candidate_version=34,
            )
            self.assertEqual((res['v34_secondary_rtti_sites'], res['v34_captured_linked_import_sites']), (1, 0))

            bad_rtti_ex = {**good_rtti, 'completeness': 'exhaustive'}
            with self.assertRaisesRegex(ValueError, 'Open -> Exhaustive'):
                soundness(write_site('old_rtti2.index', 33, base_rtti), write_site('bad_rtti_ex.index', 34, bad_rtti_ex),
                          baseline_version=33, candidate_version=34)

            bad_rtti_pos = json.loads(json.dumps(good_rtti))
            bad_rtti_pos['evidence']['slot']['vptr'] = 320
            base_pos = json.loads(json.dumps(base_rtti))
            base_pos['evidence']['slot']['vptr'] = 320
            with self.assertRaisesRegex(ValueError, 'invalid V34 secondary_rtti'):
                soundness(write_site('old_pos.index', 33, base_pos), write_site('bad_pos.index', 34, bad_rtti_pos),
                          baseline_version=33, candidate_version=34)

            base_cap = {
                'kind': 'computed_call', 'source': [0, 108], 'block': 2,
                'origin': 'table_run', 'completeness': 'open',
                'reason': 'no_table_stored_at_the_vptr_offset_reaches_the_slot', 'targets': [],
                'evidence': {'slot': {'offset': 288, 'vptr': 0}},
            }
            good_cap = {
                'kind': 'computed_call', 'source': [0, 108], 'block': 2,
                'origin': 'table_run', 'completeness': 'corroborated',
                'reason': 'installed_target_captured', 'targets': [[0, 500]],
                'evidence': {
                    'slot': {'offset': 288, 'vptr': 0}, 'derivation': 'all',
                    'conditions': {'linked_library': True, 'open_call_preservation': True},
                    'installed': {
                        'binding': [0, 300], 'call': 0, 'load': [2, 1], 'displacement': 0,
                        'evidence': {'mode': 'captured_target', 'slot_load': [2, 2], 'transfer': 2, 'path': [2, 0],
                                     'crossings': [{'linked_import': {'block': 1, 'target': [0, 400], 'entry': [0, 900]}}]},
                    },
                },
            }
            res_cap = soundness(
                write_site('old_cap.index', 33, base_cap),
                write_site('good_cap.index', 34, good_cap),
                baseline_version=33, candidate_version=34,
            )
            self.assertEqual((res_cap['v34_secondary_rtti_sites'], res_cap['v34_captured_linked_import_sites']), (0, 1))

            bad_cap_stab = json.loads(json.dumps(good_cap))
            bad_cap_stab['evidence']['conditions']['observed_vptr_stability'] = True
            with self.assertRaisesRegex(ValueError, 'invalid V34 captured_target'):
                soundness(write_site('old_cap2.index', 33, base_cap), write_site('bad_cap_stab.index', 34, bad_cap_stab),
                          baseline_version=33, candidate_version=34)

            bad_cap_direct = json.loads(json.dumps(good_cap))
            bad_cap_direct['evidence']['installed']['evidence']['crossings'] = [{'direct': {'block': 1, 'target': [0, 400]}}]
            with self.assertRaisesRegex(ValueError, 'invalid V34 captured_target'):
                soundness(write_site('old_cap3.index', 33, base_cap), write_site('bad_cap_dir.index', 34, bad_cap_direct),
                          baseline_version=33, candidate_version=34)

            # Mixed None and tuple block/source keys must not raise TypeError during V33->V34 diffing.
            def write_sites(name, version, sites):
                path = Path(folder) / name
                rows = [
                    {'kind': 'header', 'version': version, 'header': {'semantic_contract': {'sha1': 'ab' * 20}}},
                    {'kind': 'function', 'data': {
                        'entry': [0, 100],
                        'component': {'result': {'kind': 'complete', 'body': {'local': {'machine_returns': 0, 'machine_return_sites': []}, 'machine': {}}}, 'delegation_truncated': False},
                        'joined': {'indirect_sites': sites},
                    }},
                    {'kind': 'end', 'functions': 1},
                ]
                with gzip.open(path, 'wt') as stream:
                    for row in rows:
                        print(json.dumps(row), file=stream)
                return path

            none_site = {'kind': 'indirect_jump', 'source': None, 'block': None, 'origin': 'unclassified', 'completeness': 'open', 'targets': []}
            res_none = soundness(
                write_sites('old_mixed.index', 33, [none_site, base_cap]),
                write_sites('new_mixed.index', 34, [none_site, good_cap]),
                baseline_version=33, candidate_version=34,
            )
            self.assertEqual(res_none['v34_captured_linked_import_sites'], 1)

    def test_soundness_sha256_short_circuit_and_baseline_cache(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            arch = self.archive(root / 'a.index', [(1, [[0, 200]])], count=2, returns=[[0, 110]])
            digest = sha256(arch)
            states = inventory(arch)[0]
            res = soundness(arch, arch, baseline_sha=digest, candidate_sha=digest, cached_states=states)
            self.assertTrue(res.get('byte_identical'))
            self.assertEqual(res['candidate']['exhaustive'], 1)
            cache = root / 'cache'
            write_baseline_cache(cache, 'bin1', INDEX_VERSION, 'inp1', {'t': (arch, {'sha256': digest, 'seconds': 0.1}, states)})
            hit = load_baseline_cache(cache, 'bin1', INDEX_VERSION, 'inp1', ['t'])
            self.assertIsNotNone(hit)
            self.assertEqual(hit['t'][1]['sha256'], digest)
            # Mismatched binary, inputs, or schema version must miss cleanly.
            self.assertIsNone(load_baseline_cache(cache, 'bin2', INDEX_VERSION, 'inp1', ['t']))
            self.assertIsNone(load_baseline_cache(cache, 'bin1', INDEX_VERSION, 'inp2', ['t']))
            self.assertIsNone(load_baseline_cache(cache, 'bin1', INDEX_VERSION + 1, 'inp1', ['t']))
            # Inconsistent meta sha256 must miss (never short-circuit on unvalidated digest).
            manifest_path = cache / 'manifest.json'
            bad = json.loads(manifest_path.read_text(encoding='utf-8'))
            bad['targets']['t']['meta']['sha256'] = '00' * 32
            manifest_path.write_text(json.dumps(bad), encoding='utf-8')
            self.assertIsNone(load_baseline_cache(cache, 'bin1', INDEX_VERSION, 'inp1', ['t']))
            # Unowned nonempty directory must be refused without deleting its contents.
            unrelated = root / 'unrelated'
            unrelated.mkdir()
            sentinel = unrelated / 'keep.txt'
            sentinel.write_text('keep', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'refusing to modify nonempty directory'):
                write_baseline_cache(unrelated, 'bin1', INDEX_VERSION, 'inp1', {'t': (arch, {'sha256': digest}, states)})
            self.assertEqual(sentinel.read_text(encoding='utf-8'), 'keep')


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


class LifterExpansionAudit(unittest.TestCase):
    @staticmethod
    def write_index(path, sites, *, isa='x86', returns=(), count=0, kind='complete',
                    truncated=False, unmodeled_here=False, unmodeled=False, mxcsr=0):
        local = {'machine_returns': count, 'machine_return_sites': returns}
        if unmodeled_here:
            local['unmodeled_here'] = True
        if unmodeled:
            local['unmodeled'] = True
        if mxcsr:
            local['mxcsr_guard_sites'] = mxcsr
        result = {'kind': kind}
        if kind == 'failed':
            result.update(failure='limit', retained={})
            joined = {}
        else:
            result.update(body={'local': local, 'machine': {}})
            joined = {'indirect_sites': [
                {'kind': skind, 'source': [0, src], 'block': block,
                 'completeness': comp, 'targets': targets}
                for block, skind, src, comp, targets in sites
            ]}
        rows = [
            {'kind': 'header', 'version': INDEX_VERSION,
             'header': {'semantic_contract': {'sha1': 'ab' * 20, 'isa': isa}}},
            {'kind': 'function', 'data': {
                'entry': [0, 100],
                'component': {'result': result, 'delegation_truncated': truncated},
                'joined': joined,
            }},
            {'kind': 'end', 'functions': 1},
        ]
        with gzip.open(path, 'wt') as stream:
            for row in rows:
                print(json.dumps(row), file=stream)
        return path

    def test_block_id_shift_matches_semantically_while_real_loss_fails(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            old = self.write_index(
                root / 'old.index',
                [(2, 'computed_call', 104, 'exhaustive', [[0, 200], [0, 300]])],
                unmodeled_here=True, unmodeled=True, mxcsr=1,
            )
            shifted = self.write_index(
                root / 'shifted.index',
                [(9, 'computed_call', 104, 'exhaustive', [[0, 300], [0, 200]])],
                mxcsr=3,
            )
            res = expansion_diff(old, shifted)
            self.assertTrue(res['hard_soundness_ok'])
            self.assertEqual(res['block_id_shifted_exhaustive'], 1)
            self.assertEqual(res['lost_exhaustive'], 0)
            self.assertEqual(res['unmodeled_here_delta'], -1)
            self.assertEqual(res['unmodeled_transitive_delta'], -1)
            self.assertEqual(res['mxcsr_guard_sites_delta'], 2)

            lost = self.write_index(
                root / 'lost.index',
                [(9, 'computed_call', 104, 'open', [])],
            )
            res_lost = expansion_diff(old, lost)
            self.assertFalse(res_lost['hard_soundness_ok'])
            self.assertEqual(res_lost['lost_exhaustive'], 1)

            target_chg = self.write_index(
                root / 'chg.index',
                [(9, 'computed_call', 104, 'exhaustive', [[0, 200], [0, 400]])],
            )
            res_chg = expansion_diff(old, target_chg)
            self.assertFalse(res_chg['hard_soundness_ok'])
            self.assertEqual(res_chg['exhaustive_target_changes'], 1)

    def test_open_to_exhaustive_and_ambiguous_siblings_fail_hard(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            old = self.write_index(root / 'old.index', [(1, 'computed_call', 104, 'open', [])])
            new = self.write_index(root / 'new.index', [(4, 'computed_call', 104, 'exhaustive', [[0, 200]])])
            res = expansion_diff(old, new)
            self.assertFalse(res['hard_soundness_ok'])
            self.assertEqual(res['open_to_exhaustive'], 1)

            sib_old = self.write_index(root / 'so.index', [
                (1, 'computed_call', 104, 'exhaustive', [[0, 200]]),
                (2, 'computed_call', 104, 'open', []),
            ])
            sib_new = self.write_index(root / 'sn.index', [
                (5, 'computed_call', 104, 'exhaustive', [[0, 300]]),
                (6, 'computed_call', 104, 'open', []),
            ])
            res_sib = expansion_diff(sib_old, sib_new)
            self.assertFalse(res_sib['hard_soundness_ok'])
            self.assertEqual(res_sib['ambiguous_siblings'], 1)

            sib_perm = self.write_index(root / 'sp.index', [
                (5, 'computed_call', 104, 'open', []),
                (6, 'computed_call', 104, 'exhaustive', [[0, 200]]),
            ])
            res_perm = expansion_diff(sib_old, sib_perm)
            self.assertTrue(res_perm['hard_soundness_ok'])
            self.assertEqual(res_perm['block_id_shifted_exhaustive'], 1)

    def test_non_x86_requires_exact_byte_parity(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            old = self.write_index(root / 'gba1.index', [], isa='arm', count=1, returns=[[0, 108]])
            new = self.write_index(root / 'gba2.index', [], isa='arm', count=1, returns=[[0, 108]])
            res = expansion_diff(old, new, target_name='emerald', require_byte_parity=True)
            self.assertFalse(res['non_x86_parity_ok'])
            self.assertFalse(res['hard_soundness_ok'])
            self.assertEqual(res['byte_identical'], False)

    def test_same_block_sibling_swap_and_incomplete_cache_shortcut(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            sib_old = self.write_index(root / 'so.index', [
                (1, 'computed_call', 104, 'exhaustive', [[0, 200]]),
                (2, 'computed_call', 104, 'open', []),
            ])
            sib_swap = self.write_index(root / 'ss.index', [
                (1, 'computed_call', 104, 'open', []),
                (2, 'computed_call', 104, 'exhaustive', [[0, 200]]),
            ])
            res = expansion_diff(sib_old, sib_swap)
            self.assertFalse(res['hard_soundness_ok'])
            self.assertEqual(res['lost_exhaustive'], 1)
            self.assertEqual(res['open_to_exhaustive'], 1)

            # Disjoint-block contraction {Exhaustive(T), Open} -> {Exhaustive(T)} must fail hard.
            shrunk = self.write_index(root / 'shrunk.index', [
                (9, 'computed_call', 104, 'exhaustive', [[0, 200]]),
            ])
            res_shrunk = expansion_diff(sib_old, shrunk)
            self.assertFalse(res_shrunk['hard_soundness_ok'])
            self.assertEqual(res_shrunk['ambiguous_siblings'], 1)

            # Open(source=None) -> Exhaustive(source=[0, 104]) at the same block must fail hard.
            def write_custom_src(path, site):
                rows = [
                    {'kind': 'header', 'version': INDEX_VERSION,
                     'header': {'semantic_contract': {'sha1': 'ab' * 20, 'isa': 'x86'}}},
                    {'kind': 'function', 'data': {
                        'entry': [0, 100],
                        'component': {'result': {'kind': 'complete', 'body': {'local': {'machine_returns': 0, 'machine_return_sites': []}, 'machine': {}}}, 'delegation_truncated': False},
                        'joined': {'indirect_sites': [site]},
                    }},
                    {'kind': 'end', 'functions': 1},
                ]
                with gzip.open(path, 'wt') as stream:
                    for row in rows:
                        print(json.dumps(row), file=stream)
                return path

            unsourced = write_custom_src(root / 'unsourced.index', {
                'kind': 'computed_call', 'source': None, 'block': 7, 'completeness': 'open', 'targets': [],
            })
            sourced = write_custom_src(root / 'sourced.index', {
                'kind': 'computed_call', 'source': [0, 104], 'block': 7, 'completeness': 'exhaustive', 'targets': [[0, 200]],
            })
            res_src = expansion_diff(unsourced, sourced)
            self.assertFalse(res_src['hard_soundness_ok'])
            self.assertGreaterEqual(res_src['ambiguous_siblings'], 1)

            # Combined source recovery + block renumbering must also fail closed.
            sourced_renum = write_custom_src(root / 'sourced_renum.index', {
                'kind': 'computed_call', 'source': [0, 104], 'block': 9, 'completeness': 'exhaustive', 'targets': [[0, 200]],
            })
            res_renum = expansion_diff(unsourced, sourced_renum)
            self.assertFalse(res_renum['hard_soundness_ok'])
            self.assertGreaterEqual(res_renum['ambiguous_siblings'], 1)

            # Pure block renumbering of both an unsourced and a sourced unchanged site must pass.
            def write_pair(path, b_none, b_src):
                rows = [
                    {'kind': 'header', 'version': INDEX_VERSION,
                     'header': {'semantic_contract': {'sha1': 'ab' * 20, 'isa': 'x86'}}},
                    {'kind': 'function', 'data': {
                        'entry': [0, 100],
                        'component': {'result': {'kind': 'complete', 'body': {'local': {'machine_returns': 0, 'machine_return_sites': []}, 'machine': {}}}, 'delegation_truncated': False},
                        'joined': {'indirect_sites': [
                            {'kind': 'computed_call', 'source': None, 'block': b_none, 'completeness': 'open', 'targets': []},
                            {'kind': 'computed_call', 'source': [0, 104], 'block': b_src, 'completeness': 'exhaustive', 'targets': [[0, 200]]},
                        ]},
                    }},
                    {'kind': 'end', 'functions': 1},
                ]
                with gzip.open(path, 'wt') as stream:
                    for row in rows:
                        print(json.dumps(row), file=stream)
                return path

            pair_old = write_pair(root / 'pair_old.index', 1, 2)
            pair_new = write_pair(root / 'pair_new.index', 10, 20)
            res_pair = expansion_diff(pair_old, pair_new)
            self.assertTrue(res_pair['hard_soundness_ok'], res_pair)
            self.assertEqual(res_pair['ambiguous_siblings'], 0)
            self.assertEqual(res_pair['block_id_shifted_exhaustive'], 1)

            # Same-block promotion masked by another renumbered unsourced Open record must fail closed.
            def write_sites_list(path, sites):
                rows = [
                    {'kind': 'header', 'version': INDEX_VERSION,
                     'header': {'semantic_contract': {'sha1': 'ab' * 20, 'isa': 'x86'}}},
                    {'kind': 'function', 'data': {
                        'entry': [0, 100],
                        'component': {'result': {'kind': 'complete', 'body': {'local': {'machine_returns': 0, 'machine_return_sites': []}, 'machine': {}}}, 'delegation_truncated': False},
                        'joined': {'indirect_sites': sites},
                    }},
                    {'kind': 'end', 'functions': 1},
                ]
                with gzip.open(path, 'wt') as stream:
                    for row in rows:
                        print(json.dumps(row), file=stream)
                return path

            masked_old = write_sites_list(root / 'm_old.index', [
                {'kind': 'computed_call', 'source': None, 'block': 7, 'completeness': 'open', 'targets': []},
            ])
            masked_new = write_sites_list(root / 'm_new.index', [
                {'kind': 'computed_call', 'source': None, 'block': 9, 'completeness': 'open', 'targets': []},
                {'kind': 'computed_call', 'source': [0, 104], 'block': 7, 'completeness': 'exhaustive', 'targets': [[0, 200]]},
            ])
            res_masked = expansion_diff(masked_old, masked_new)
            self.assertFalse(res_masked['hard_soundness_ok'])
            self.assertGreaterEqual(res_masked['ambiguous_siblings'], 1)

            # Pre-R74 cache entries lacking audit fields must re-inventory rather than returning 0.
            rich = self.write_index(root / 'rich.index', [], unmodeled_here=True, unmodeled=True, mxcsr=2)
            digest = sha256(rich)
            res_cached = expansion_diff(
                rich, rich, baseline_sha=digest, candidate_sha=digest,
                cached_states={'version': INDEX_VERSION},
            )
            self.assertEqual(res_cached['candidate']['unmodeled_here'], 1)
            self.assertEqual(res_cached['candidate']['unmodeled_transitive'], 1)
            self.assertEqual(res_cached['candidate']['mxcsr_guard_sites'], 2)

    def test_guard_existing_cache_refuses_mismatch_unless_allowed(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            idx = self.write_index(root / 'a.index', [])
            cache_dir = root / 'cache'
            sha_a = 'a' * 64
            sha_b = 'b' * 64
            inputs_a = '1' * 64
            inputs_b = '2' * 64
            entries = {'t': (idx, {'sha256': sha256(idx)}, {'version': INDEX_VERSION})}
            write_baseline_cache(cache_dir, sha_a, INDEX_VERSION, inputs_a, entries)
            before = (cache_dir / 'manifest.json').read_text(encoding='utf-8')

            # Exact identity passes cleanly.
            _guard_existing_cache(cache_dir, '--baseline-cache', sha_a, INDEX_VERSION, inputs_a, False)

            # Each differing identity field is refused unless allow_replace=True.
            for bin_sha, ver, inp, needle in (
                (sha_b, INDEX_VERSION, inputs_a, 'binary_sha256'),
                (sha_a, INDEX_VERSION - 1, inputs_a, 'index_version'),
                (sha_a, INDEX_VERSION, inputs_b, 'inputs_sha256'),
            ):
                with self.assertRaisesRegex(ValueError, needle):
                    _guard_existing_cache(cache_dir, '--baseline-cache', bin_sha, ver, inp, False)
                self.assertEqual((cache_dir / 'manifest.json').read_text(encoding='utf-8'), before)

            _guard_existing_cache(cache_dir, '--baseline-cache', sha_b, INDEX_VERSION, inputs_a, True)

            # Same-identity manifest must still be refused when create_only=True (failed-audit publication).
            with self.assertRaisesRegex(ValueError, 'create-only'):
                write_baseline_cache(cache_dir, sha_a, INDEX_VERSION, inputs_a, entries,
                                     allow_replace=True, create_only=True)
            self.assertEqual((cache_dir / 'manifest.json').read_text(encoding='utf-8'), before)

            # create_only=True must publish via atomic no-clobber link (never os.replace).
            import unittest.mock
            fresh_cache = root / 'fresh_create_only'
            with unittest.mock.patch('cert_round.os.replace', side_effect=AssertionError('unexpected os.replace')):
                write_baseline_cache(fresh_cache, sha_a, INDEX_VERSION, inputs_a, entries, create_only=True)
            self.assertEqual(json.loads((fresh_cache / 'manifest.json').read_text(encoding='utf-8'))['binary_sha256'], sha_a)

            # Non-regular .cache.lock (FIFO) must fail immediately without blocking.
            import os
            fifo_cache = root / 'fifo_cache'
            fifo_cache.mkdir()
            os.mkfifo(fifo_cache / '.cache.lock')
            with self.assertRaisesRegex(ValueError, 'regular file'):
                write_baseline_cache(fifo_cache, sha_a, INDEX_VERSION, inputs_a, entries)
            with self.assertRaisesRegex(ValueError, 'regular file'):
                _prepare_cache_dirs(None, fifo_cache, sha_a, INDEX_VERSION, sha_b, inputs_a, False)

            # FIFO at manifest.json must not block while holding the cache lock.
            fifo_manifest = root / 'fifo_manifest'
            fifo_manifest.mkdir()
            os.mkfifo(fifo_manifest / 'manifest.json')
            with self.assertRaisesRegex(ValueError, 'without a'):
                write_baseline_cache(fifo_manifest, sha_a, INDEX_VERSION, inputs_a, entries)

            # Interrupt immediately after real os.link succeeds (and even when manifest readback fails)
            # must preserve the published generation and its index files.
            int_cache = root / 'interrupt_cache'
            real_link = os.link
            def link_then_interrupt(src, dst, *args, **kwargs):
                real_link(src, dst, *args, **kwargs)
                raise KeyboardInterrupt('simulated interrupt right after link')
            with unittest.mock.patch('cert_round.os.link', side_effect=link_then_interrupt):
                with self.assertRaises(KeyboardInterrupt):
                    write_baseline_cache(int_cache, sha_a, INDEX_VERSION, inputs_a, entries, create_only=True)
            self.assertIsNotNone(load_baseline_cache(int_cache, sha_a, INDEX_VERSION, inputs_a, ('t',)))

            unk_cache = root / 'unknown_readback_cache'
            with (
                unittest.mock.patch('cert_round.os.link', side_effect=link_then_interrupt),
                unittest.mock.patch('cert_round._manifest_publish_state_fd', return_value=('unknown', None)),
            ):
                with self.assertRaises(KeyboardInterrupt):
                    write_baseline_cache(unk_cache, sha_a, INDEX_VERSION, inputs_a, entries, create_only=True)
            self.assertIsNotNone(load_baseline_cache(unk_cache, sha_a, INDEX_VERSION, inputs_a, ('t',)))

            # write_baseline_cache and preflight refuse symlinked cache directories instead of following them.
            link = root / 'cache_link'
            link.symlink_to(cache_dir)
            with self.assertRaisesRegex(ValueError, 'symlink'):
                write_baseline_cache(link, sha_a, INDEX_VERSION, inputs_a, entries)
            with self.assertRaisesRegex(ValueError, 'symlink'):
                _prepare_cache_dirs(None, link, sha_a, INDEX_VERSION, sha_b, inputs_a, False)

            # write_baseline_cache itself enforces replacement policy under lock.
            with self.assertRaisesRegex(ValueError, 'binary_sha256'):
                write_baseline_cache(cache_dir, sha_b, INDEX_VERSION, inputs_a, entries, allow_replace=False)
            self.assertEqual((cache_dir / 'manifest.json').read_text(encoding='utf-8'), before)
            write_baseline_cache(cache_dir, sha_b, INDEX_VERSION, inputs_a, entries, allow_replace=True)
            self.assertEqual(json.loads((cache_dir / 'manifest.json').read_text(encoding='utf-8'))['binary_sha256'], sha_b)

            # Same directory for baseline and candidate cache must be rejected even via symlink or allow_replace.
            for allow in (False, True):
                with self.assertRaisesRegex(ValueError, 'must be distinct directories'):
                    _prepare_cache_dirs(cache_dir, link, sha_a, INDEX_VERSION, sha_b, inputs_a, allow)
