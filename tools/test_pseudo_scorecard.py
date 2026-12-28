import contextlib
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import pseudo_scorecard as card


class ScorecardTests(unittest.TestCase):
    def test_metrics_distinguish_declarations_comments_and_loop_tails(self):
        code = '''// goto bb2; while (foo) { sbb<bv32>(x)
            bb3(%1: bv32, %2: bv64):
              do {
                %3 = sbb<bv32>(%1, %1, extract<31, bv1>(%1)); /* adc<bv8>(x)
                %2->field_m10; */
                %4 = adc<bv64>(%2, %2, extract<63,bv1>(%2));
                %5 = ((%3 << 0x18:bv32) >> 0x18:bv32);
                %6 = ((%3 << 0x10:bv32) >>s 0x10:bv32);
                %7 = ((%3 << 0x18:bv32) >> 0x10:bv32);
                if (extract<30, bv1>(%1)) goto bb3(%3, %4); else goto bb4;
                bind bb3(%1, %2);
              } while (%4);
              while (%3) { %8 = %2->field_m29d0; }
        '''
        counts = card.metrics(code)
        del counts['tokens']
        self.assertEqual(counts, dict(lines=11, sbb=1, adc=1, sign_tests=2, shift_masks=2,
                                      block_params=2, gotos=2, do_loops=1, while_loops=1, field_m=1))
        self.assertEqual(card.metrics('  %1 = %0 >> 0x18:bv32; // extra')['tokens'], 8)

    def test_sign_tests_require_the_actual_high_bit(self):
        code = '''bb1(%1: bv8, %2: bv16, %3: bv64):
            extract<7,bv1>(%1); extract<15,bv1>(%2);
            extract<31,bv1>(extract<0,bv32>(%3));
            extract<63,bv1>(sext64(%2)); extract<7,bv1>(entry_al:bv8);
            extract<63,bv1>(entry_$a0:bv64);
        '''
        self.assertEqual(card.metrics(code)['sign_tests'], 6)
        code = '''bb1(%1: bv64):
            extract<31,bv1>(%1); extract<15,bv1>(%1);
            extract<31,bv1>(sext64(%1)); extract<63,bv1>(trunc32(%1));
            extract<31,bv1>(%unknown); extract<7,bv2>(entry_al:bv8);
        '''
        self.assertEqual(card.metrics(code)['sign_tests'], 0)

    def test_masks_check_grouping_counts_and_operand_widths(self):
        code = '''bb2(%1: bv64, %2: bv32):
            ((%1 << 0x20:bv64) >>s 0x20:bv64);
            ((%1 << 0x30:bv64) >> 0x30:bv64);
            ((%1 << 0x38:bv64) >>s 56:bv64);
            ((trunc16(%2) << 0x8:bv16) >> 0x8:bv16);
        '''
        self.assertEqual(card.metrics(code)['shift_masks'], 4)
        code = '''bb2(%1: bv64, %2: bv32):
            ((%2 | (%2 << 0x18:bv32)) >> 0x18:bv32);
            ((%1 << 0x18:bv64) >> 0x18:bv64);
            ((%1 << 0x18:bv32) >> 0x18:bv32);
            ((%2 << 0x10:bv32) >> 0x10:bv64);
            ((%1 << 0x20:bv64) >>s 0x18:bv64);
            (zext64(%2 << 0x10:bv32) >> 0x10:bv32);
            (trunc32((%1 << 0x20:bv64)) >> 0x20:bv64);
        '''
        self.assertEqual(card.metrics(code)['shift_masks'], 0)

    def test_corpus_overrides_preserve_target_selectors(self):
        with patch.object(card, 'render_cmd', return_value=b'return;') as render, contextlib.redirect_stdout(io.StringIO()):
            status = card.main(['--binary', 'one', '--bench-dir', 'bench', '--pe-dir', 'pe',
                                '--emerald-dir', 'roms/gba', '--sm64-rom', 'roms/test.n64'])
        self.assertEqual(status, 0)
        suite = {call.args[1][1:-2] for call in render.call_args_list}
        self.assertTrue(all(call.args[1][0] == 'pseudo' for call in render.call_args_list))
        self.assertEqual(len(suite), 9)
        self.assertIn(('--elf', Path('bench/obf_hard.elf'), '--symbol', 'op_add_mba'), suite)
        self.assertIn(('--pe', Path('pe/sqlite3.dll'), '--symbol', 'sqlite3_strnicmp'), suite)
        self.assertIn(('--gba', Path('roms/gba'), '--symbol', 'SetGpuReg_ForcedBlank'), suite)
        self.assertIn(('--n64', Path('roms/test.n64'), '--entry', '0x80249494'), suite)

    def compare(self, mismatch):
        def render(binary, target, strict=False):
            if strict:
                return b'strict\n' if not mismatch or binary == 'old' or target[1] == '--elf' else b'strict'
            return b'goto bb1;\n' if binary == 'old' else b'return;\n'

        targets = {'one': ('--elf',), 'two': ('--gba',)}
        with tempfile.TemporaryDirectory() as temp, patch.object(card, 'render_cmd', render), patch.object(card, 'targets', return_value=targets):
            md, data = Path(temp, 'result.md'), Path(temp, 'result.json')
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                status = card.main([
                    '--baseline', 'old', '--candidate', 'new',
                    '--bench-dir', 'bench', '--pe-dir', 'pe', '--emerald-dir', 'gba', '--sm64-rom', 'sm64.n64',
                    '--json-out', str(data), '--md-out', str(md),
                ])
            report = json.loads(data.read_text(encoding='utf-8'))
            table = md.read_text(encoding='utf-8')
        self.assertEqual(report['functions']['one']['candidate']['strict_sha256'], hashlib.sha256(b'strict\n').hexdigest())
        self.assertEqual(report['totals']['baseline']['gotos'], 2)
        self.assertEqual(report['totals']['candidate']['tokens'], 4)
        self.assertIn('| **Total** | 2→2 | 6→4 |', table)
        return status, report['strict_mismatches'], table, err.getvalue()

    def test_json_and_markdown_include_totals_and_exact_hashes(self):
        status, failures, table, err = self.compare(False)
        self.assertEqual((status, failures, err), (0, [], ''))
        self.assertIn('2/2', table)

    def test_even_a_strict_newline_change_fails(self):
        status, failures, table, err = self.compare(True)
        self.assertEqual((status, failures), (1, ['two']))
        self.assertIn('FAIL', table)
        self.assertIn('1/2', table)
        self.assertIn('mismatch: two', err)

    def test_single_binary_excludes_pe(self):
        out = io.StringIO()
        with patch.object(card, 'render_cmd', return_value=b'return;'), contextlib.redirect_stdout(out):
            self.assertEqual(card.main([
                '--binary', 'one', '--non-pe-only',
                '--bench-dir', 'bench', '--emerald-dir', 'gba', '--sm64-rom', 'sm64.n64',
            ]), 0)
        self.assertIn('SM64::', out.getvalue())
        self.assertNotIn('sqlite3::', out.getvalue())
        self.assertNotIn('libcocos2d::', out.getvalue())

    def test_extended_metrics_track_comments_lines_and_compression_proxies(self):
        sample = '\n'.join([
            '// comment one',
            '  (rax, rcx) = "0x100"(rdx); // @0x100',
            '  rsp = (entry_rsp - 0x20); (rax, rcx) = "0x200"(r8); /* inline */',
            '  rax = zext64(%1);',
            '  rax = zext64(%2);',
            '  rdx = udiv(rcx, rdx);',
            '  rdx = udiv(rcx, rdx);',
            '  rsi = udiv<bv64>(rcx, rdx);',
            '  rsi = udiv<bv64>(rcx, rdx);',
            '  rbx = fp_helper(rcx);',
            '  rbx = fp_helper(rcx);',
            '  %1 = fmul[f32, daz=off, ftz=off] %a, %b, %rm;',
            '  %2 = concat<bv6>(%x, %y);',
            '  *(bv64*)(%271) = 0x140512477:bv64;\n  rip:bv64 = 0x140519f80:bv64;\n  (rax) = "0x140519f80"(rcx);',
            '  *(bv64*)(%272) = 0x140512500:bv64;\n  rip:bv64 = 0x140519f90:bv64;\n  trap_exit[5];',
            '  *(bv64*)(%273) = 0x140512600:bv64;\n  rip:bv64 = 0x140519fa0:bv64;\n  rax = zext64(%1);',
            '  *(bv64*)(%274) = 0x140512700:bv64;\n  rip:bv64 = 0x140519fb0:bv64;\n  trap[5]();',
            '  %3 = sse_status(%590, de=%de);',
            '  commit { rcx=r13 };',
            '  r10 = push_return64(rcx);',
            '  push_return64.le(rsp, 0x140512800:bv64);',
        ])
        ext = card.extended_metrics(sample)
        self.assertEqual(ext['bytes'], len(sample.encode('utf-8')))
        self.assertEqual(ext['physical_lines'], 29)
        self.assertEqual(ext['comment_bytes'], len('// comment one') + len('// @0x100') + len('/* inline */'))
        self.assertEqual(ext['repeated_call_lhs'], 3)
        self.assertEqual(ext['fp_policy_brackets'], 1)
        self.assertEqual(ext['sticky_concat6'], 1)
        self.assertEqual(ext['retained_call_pushes'], 2)
        self.assertEqual(ext['display_summaries'], 2)
        self.assertGreaterEqual(ext['max_line_len'], ext['p95_line_len'])

    def test_frozen_argv_is_confined_to_baseline_including_gd_and_fp(self):
        calls = []

        def run(argv):
            calls.append(tuple(map(str, argv)))
            return b'fn root() { return; }\n'

        suite = card.targets(Path('bench'), Path('pe'), Path('gba'), Path('test.n64'))
        with patch.object(card.subprocess, 'check_output', run):
            report = card.score({'baseline': 'old', 'candidate': 'new'}, suite,
                                card.fp_targets(Path('pe')), card.gd_stress_targets(Path('gd'), Path('idx')))
        self.assertEqual(report['strict_mismatches'], [])
        for binary, action, *args in calls:
            if binary == 'old':
                if action == 'query':
                    self.assertEqual(args, ['idx', '--function', '0x140470d30'])
                    continue
                self.assertEqual(action, 'inspect')
                self.assertIn('--root-only', args)
                self.assertEqual(args[args.index('--format') + 1], 'pseudo')
                self.assertNotIn('--strict', args)
            elif action == 'index':
                self.assertEqual(args, ['--query', 'idx', '--function', '0x140470d30'])
            else:
                self.assertEqual(action, 'pseudo')
                self.assertIn(args[0], ('--elf', '--pe', '--gba', '--n64'))
                self.assertFalse(set(args) & {'--real', '--root-only', '--pseudo-strict', '--format'})
        self.assertTrue(any(c[:4] == ('old', 'inspect', '--real', 'gba') and c[-1] == '--pseudo-strict' for c in calls))
        self.assertTrue(any(c[:4] == ('new', 'pseudo', '--gba', 'gba') and c[-1] == '--strict' for c in calls))
        self.assertTrue(any(c[:4] == ('new', 'pseudo', '--pe', 'gd') and '--index' in c and c[-1] == '--strict' for c in calls))

    def test_projections_are_extra_candidate_only_and_preserve_full_strict_bytes(self):
        strict = b'fn root() { return; }\r\n'
        calls = []

        def run(argv):
            calls.append(argv)
            if argv[-2:] == ['--format', 'json']:
                return b'{}\n' if '--zoom' in argv else b'{"a":1}\n'
            if '--zoom' in argv:
                return b'bb0: return;\n'
            return strict

        with patch.object(card.subprocess, 'check_output', run):
            report = card.score({'baseline': 'old', 'candidate': 'new'},
                                {'one': ('--elf', 'test.elf', '--entry', '1')}, zoom='bb0', json_size=True)
        self.assertEqual(len([c for c in calls if c[0] == 'old']), 2)
        self.assertTrue(all('--zoom' not in c and 'json' not in c for c in calls if c[0] == 'old'))
        entry = report['functions']['one']['candidate']
        self.assertEqual(entry['strict_sha256'], hashlib.sha256(strict).hexdigest())
        self.assertEqual(entry['json_bytes'], 8)
        self.assertEqual(entry['zoom']['json_bytes'], 3)
        self.assertEqual(entry['zoom']['extended']['bytes'], len(b'bb0: return;\n'))
        self.assertIn('| one | 8 | bb0 | 13 | 3 |', card.markdown(report))
        with patch.object(card.subprocess, 'check_output', return_value=b'fn a() {}\nfn b() {}\n'):
            with self.assertRaisesRegex(ValueError, 'expected one root'):
                card.render_cmd('bin', ('pseudo', '--pe', 'test.dll', 'root'))

    def test_qualified_zoom_only_runs_for_the_named_candidate(self):
        target = 'GD::0x140512390(standalone)'
        calls = []

        def run(argv):
            if '--zoom' in argv:
                calls.append(argv)
                if argv[0] != 'new' or '--index' in argv or '0x140512390' not in argv:
                    self.fail(f'PC selector escaped its target: {argv}')
                return b'bb2: return;\n'
            return b'fn root() { return; }\n'

        with patch.object(card.subprocess, 'check_output', run):
            report = card.score({'baseline': 'old', 'candidate': 'new'},
                                {'elf': ('--elf', 'test.elf', '--symbol', 'main')},
                                card.fp_targets(Path('pe')), card.gd_stress_targets('gd.exe', 'gd.idx'),
                                zoom=f'{target}=pc:0x140512390', json_size=True)
        self.assertEqual(len(calls), 2)
        self.assertTrue(all(c[c.index('--zoom') + 1] == 'pc:0x140512390' for c in calls))
        self.assertIn('zoom', report['gd_stress'][target]['candidate'])
        self.assertNotIn('zoom', report['gd_stress'][target]['baseline'])
        other = report['functions']['elf']['candidate']
        self.assertNotIn('zoom', other)
        self.assertIn('json_bytes', other)
        self.assertIn('strict_sha256', other)

    def test_cli_target_zoom_overrides_suite_default(self):
        target = 'SM64::0x80249494'
        with tempfile.TemporaryDirectory() as temp, \
                patch.object(card.subprocess, 'check_output', return_value=b'fn root() { return; }\n'), \
                contextlib.redirect_stdout(io.StringIO()):
            data = Path(temp, 'report.json')
            status = card.main([
                '--binary', 'one', '--non-pe-only', '--bench-dir', 'bench', '--emerald-dir', 'gba',
                '--sm64-rom', 'test.n64', '--zoom', '--zoom', f'{target}=pc:0x80249494',
                '--json-out', str(data),
            ])
            report = json.loads(data.read_text(encoding='utf-8'))
        self.assertEqual(status, 0)
        self.assertEqual(report['functions'][target]['binary']['zoom']['spec'], 'pc:0x80249494')
        self.assertEqual(report['functions']['SM64::0x80254f44']['binary']['zoom']['spec'], 'bb0')

    def test_invalid_zoom_targets_fail_before_rendering(self):
        for zoom in ('missing=bb0', 'GD::function:0x140470d30=bb0', 'elf=', ['elf=bb0', 'elf=bb1']):
            with self.subTest(zoom=zoom), patch.object(card.subprocess, 'check_output') as run:
                with self.assertRaisesRegex(ValueError, '--zoom'):
                    card.score({'binary': 'bin'}, {'elf': ('--elf', 'test.elf')},
                               gd_suite=card.gd_stress_targets('gd.exe', 'gd.idx'), zoom=zoom)
                run.assert_not_called()

    def test_redundant_zext_counts_positions_not_overlapping_patterns(self):
        prefix = 'bb1(%1: bv32, %2: bv16):\n'
        for expr, count in [
            ('zext32(zext32(%1))', 2),
            ('zext32(zext32(%2))', 1),
            ('zext64(zext32(%1))', 1),
            ('zext64(zext32(%2))', 1),
            ('zext64(zext32(zext16(%2)))', 2),
            ('zext32(%1); zext32(%1)', 2),
            ('zext64(entry_$rax:bv64)', 1),
            ('zext64(entry_$al:bv8)', 0),
            ('zext64(entry_$rax:bv64 + 1)', 0),
        ]:
            with self.subTest(expr=expr):
                self.assertEqual(card.extended_metrics(prefix + expr)['redundant_zext'], count)

    def test_readability_counts_match_operands_and_skip_trivia(self):
        text = '''bb1(%1: bv32, %2: bv64):
          zext64(%1); zext64(%2); zext64(zext32(%x)); zext64(%unknown);
          %r = rm(extract<1,bv3>(%2)); rm( extract<1, bv3>(%2) ); rm(%1);
          concat<bv64>(%1, %1); device_read[1, bv8](); device_write[2,bv8](%x);
          trap[3]; barrier[5]; read_input[2,bv8](); observe[guard]();
          // rm(%1); extract<0,bv1>(%1); trap[3];
          "concat<bv2>() zext64(%2) rm(%1) barrier[1]";
        '''
        ext = card.extended_metrics(text)
        self.assertEqual((ext['concat'], ext['extract'], ext['redundant_zext'],
                          ext['repeated_rm'], ext['observable_ops']), (1, 2, 2, 1, 6))

    def test_fp_and_gd_stress_lanes_include_strict_hashes_for_pseudo_only(self):

        calls = []

        def fake_cmd(binary, cmd_args, strict=False):
            calls.append((binary, cmd_args))
            if cmd_args[0] == 'query' or cmd_args[:2] == ('index', '--query'):
                return b'0x140470d30/ctx0\n'
            return b'fn root() {\n  return;\n}\n'

        with tempfile.TemporaryDirectory() as temp, \
                patch.object(card, 'render_cmd', fake_cmd):
            data = Path(temp, 'out.json')
            md = Path(temp, 'out.md')
            status = card.main([
                '--binary', 'bin', '--non-pe-only', '--include-fp',
                '--gd-exe', 'GD.exe', '--gd-index', 'gd.index',
                '--bench-dir', 'bench', '--pe-dir', 'pe',
                '--emerald-dir', 'gba', '--sm64-rom', 'sm64.n64',
                '--json-out', str(data), '--md-out', str(md),
            ])
            report = json.loads(data.read_text(encoding='utf-8'))
            table = md.read_text(encoding='utf-8')
        self.assertEqual(status, 0)
        self.assertIn(('bin', ('index', '--query', Path('gd.index'), '--function', '0x140470d30')), calls)
        self.assertEqual(card._side_cmd('baseline', ('index', '--query', Path('gd.index'), '--function', '0x140470d30')),
                         ('query', Path('gd.index'), '--function', '0x140470d30'))
        self.assertIn('libcocos2d::CCAffineTransformInvert', report['fp_targets'])
        self.assertIn('strict_sha256', report['gd_stress']['GD::0x140512390(indexed)']['binary'])
        self.assertNotIn('strict_sha256', report['gd_stress']['GD::function:0x140470d30']['binary'])
        self.assertIn('FP Targets', table)
        self.assertIn('Large-PE Stress Lane', table)
