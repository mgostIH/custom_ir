import json
from pathlib import Path
import tempfile
import unittest

from tools.trace import linux_trace, mgba_to_ir_trace


FIXTURE = Path(__file__).resolve().parents[2] / 'crates/lifters/arch-gba/tests/fixtures/mgba-trace-v1.txt'


class LinuxTraceTests(unittest.TestCase):
    def test_pie_perf_import_uses_objdump_not_perf_prediction_flags(self):
        sites = linux_trace.instructions('  10:\tnotrack call *%rax\n  14:\tcall 2a <target>\n'
                                         '  20:\tjmp *0x10(%rcx)\n  2a:\tjmp 10 <loop>\n')
        with tempfile.TemporaryDirectory() as work:
            perf = Path(work) / 'perf.txt'
            perf.write_text('0x9010/0x902a/P/-/-/0 0x9014/0x9020/M/-/-/1\n'
                            '0x9010/0x902a/P/-/-/0 0x9020/0x1042/-/-/-/100 0x902a/0x9010/P/-/-/0\n', encoding='utf8')
            hits, edges = linux_trace.import_perf(perf, 0x9000, sites, [(0x10, 0x40)])
            out = Path(work) / 'trace.ndjson'
            linux_trace.write_trace(out, 'f' * 40, 0x9000, linux_trace.trace_rows(hits, edges))
            head, *rows = (json.loads(row) for row in out.read_text().splitlines())
            self.assertEqual(head['module_base'], '0x9000')
            self.assertEqual(rows, [
                {'kind': 'hit', 'rva': '0x10', 'count': 2}, {'kind': 'hit', 'rva': '0x14', 'count': 1},
                {'kind': 'edge', 'src_rva': '0x10', 'dst_rva': '0x2a', 'edge_kind': 'indirect_call', 'count': 2},
                {'kind': 'edge', 'src_rva': '0x14', 'dst_rva': '0x20', 'edge_kind': 'direct_call', 'count': 1},
            ])
            with self.assertRaises(FileExistsError):
                linux_trace.write_trace(out, '0' * 40, 0x1000, [])


class MgbaTraceTests(unittest.TestCase):
    def test_fixture_has_interworking_edges_and_pre_event_ram(self):
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / 'trace.ndjson'
            self.assertEqual(mgba_to_ir_trace.convert(FIXTURE, out), (5, 3, True))
            head, snapshot, *rows = [json.loads(row) for row in out.read_text().splitlines()]
            self.assertEqual(head, {'trace_version': 1, 'image_sha1': '3484e9f6f3355023fb7bfc51c454e01291d6277c',
                                    'module_base': '0x8000000'})
            self.assertEqual((snapshot['entry_rva'], snapshot['regs']['sp'], snapshot['regs']['t']), ('0x0', '0x3000020', '0x1'))
            self.assertEqual(snapshot['memory'][0], {'addr': '0x2000000', 'bytes_hex': '0000000000000000', 'writable': True})
            edges = [(row['src_rva'], row['dst_rva'], row['edge_kind']) for row in rows if row['kind'] == 'edge']
            self.assertEqual(edges, [('0x4', '0x8', 'indirect_jump'), ('0x8', '0xc', 'indirect_jump'),
                                     ('0xc', '0xc', 'indirect_jump')])

    def test_inconsistent_edge_is_not_published(self):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work) / 'bad.txt'
            dst = Path(work) / 'trace.ndjson'
            src.write_bytes(FIXTURE.read_bytes().replace(b'edge 08000004 t 08000008 a', b'edge 08000004 t 0800000c a'))
            with self.assertRaisesRegex(ValueError, 'does not match'):
                mgba_to_ir_trace.convert(src, dst)
            self.assertFalse(dst.exists())


if __name__ == '__main__':
    unittest.main()
