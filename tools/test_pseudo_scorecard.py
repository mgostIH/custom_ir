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
        with patch.object(card, 'render', return_value=b'return;') as render, contextlib.redirect_stdout(io.StringIO()):
            status = card.main(['--binary', 'one', '--bench-dir', 'bench', '--pe-dir', 'pe',
                                '--emerald-dir', 'roms/gba', '--sm64-rom', 'roms/test.n64'])
        self.assertEqual(status, 0)
        suite = {call.args[1] for call in render.call_args_list}
        self.assertEqual(len(suite), 9)
        self.assertIn(('--elf', Path('bench/obf_hard.elf'), '--symbol', 'op_add_mba'), suite)
        self.assertIn(('--pe', Path('pe/sqlite3.dll'), '--symbol', 'sqlite3_strnicmp'), suite)
        self.assertIn(('--real', Path('roms/gba'), '--symbol', 'SetGpuReg_ForcedBlank'), suite)
        self.assertIn(('--n64', Path('roms/test.n64'), '--entry', '0x80249494'), suite)

    def compare(self, mismatch):
        def render(binary, target, strict):
            if strict:
                return b'strict\n' if not mismatch or binary == 'old' or target[0] == '--elf' else b'strict'
            return b'goto bb1;\n' if binary == 'old' else b'return;\n'

        targets = {'one': ('--elf',), 'two': ('--real',)}
        with tempfile.TemporaryDirectory() as temp, patch.object(card, 'render', render), patch.object(card, 'targets', return_value=targets):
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
        with patch.object(card, 'render', return_value=b'return;'), contextlib.redirect_stdout(out):
            self.assertEqual(card.main([
                '--binary', 'one', '--non-pe-only',
                '--bench-dir', 'bench', '--emerald-dir', 'gba', '--sm64-rom', 'sm64.n64',
            ]), 0)
        self.assertIn('SM64::', out.getvalue())
        self.assertNotIn('sqlite3::', out.getvalue())
        self.assertNotIn('libcocos2d::', out.getvalue())
