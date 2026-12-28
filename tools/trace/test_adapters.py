from io import StringIO
import json
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tools.trace import linux_trace, mgba_to_ir_trace


FIXTURE = Path(__file__).resolve().parents[2] / 'crates/lifters/arch-gba/tests/fixtures/mgba-trace-v1.txt'


class Win64TraceTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which('node') or shutil.which('bun'), 'requires Node or Bun')
    def test_frida_contexts_and_relative_coordinates(self):
        runtime = shutil.which('node') or shutil.which('bun')
        script = Path(__file__).with_name('test_win64_frida.js')
        text = subprocess.check_output([runtime, script, '--emit'], text=True, timeout=5)
        header, snapshot, first, second, edge = map(json.loads, text.splitlines())
        self.assertEqual((header['trace_version'], header['arch']), (2, 'x86'))
        self.assertEqual((edge['src_rva'], edge['src_context']), (first['rva'], first['context']))
        self.assertEqual((edge['dst_rva'], edge['dst_context']), (second['rva'], second['context']))
        self.assertEqual(int(header['module_base'], 16) + int(snapshot['entry_rva'], 16), 0x140000010)
        self.assertEqual(snapshot['memory'][0]['addr'], '0x1000')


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
            self.assertNotIn('truncated', head)
            self.assertEqual(rows, [
                {'kind': 'hit', 'rva': '0x10', 'count': 2}, {'kind': 'hit', 'rva': '0x14', 'count': 1},
                {'kind': 'edge', 'src_rva': '0x10', 'dst_rva': '0x2a', 'edge_kind': 'indirect_call', 'count': 2},
                {'kind': 'edge', 'src_rva': '0x14', 'dst_rva': '0x20', 'edge_kind': 'direct_call', 'count': 1},
            ])
            with self.assertRaises(FileExistsError):
                linux_trace.write_trace(out, '0' * 40, 0x1000, [])

    def test_perf_import_rejects_keep_aslr(self):
        run = subprocess.run([sys.executable, linux_trace.__file__, '--image', __file__, '--output', __file__,
                              '--perf-script', __file__, '--module-base', '0', '--keep-aslr'],
                             text=True, capture_output=True, timeout=5)
        self.assertEqual(run.returncode, 1)
        self.assertIn('--keep-aslr cannot be combined with --perf-script', run.stderr)

    def test_snapshot_pointer_chase_depth_filtering_and_order(self):
        page = linux_trace.PAGE_SIZE
        maps = [(x, x + page, mode, 0, name) for x, mode, name in [
            (0x1000, 'r--p', __file__), (0x2000, '---p', ''),
            (0x3000, 'rw-p', '[heap]'), (0x4000, 'rw-p', '[heap]'),
            (0x5000, 'rw-p', '[stack]'), (0x6000, 'rw-p', ''),
            (0x7000, 'r-xp', '/mapped/text'), (0x9000, 'rw-p', ''),
            (0xa000, 'rw-p', ''),
        ]]
        pages = {lo: bytearray(page) for lo, _, _, _, _ in maps if lo != 0xa000}
        struct.pack_into('<7Q', pages[0x5000], 0x100, 0x3010, 0x3020, 0x2000, 0x7000, 0x8000, 0x9001, 0xa000)
        struct.pack_into('<2Q', pages[0x3000], 0x10, 0x1008, 0x5100)
        struct.pack_into('<Q', pages[0x1000], 8, 0x4000)
        registers = {'rsp': 0x5100, 'rdi': 0x6010}
        config = dict(stack_bytes=0, heap_bytes=0, memory=[], pointer_chase_pages=16)
        for depth, addresses, reads in [
            (0, [0x5100], [(0x5100, 256)]),
            (1, [0x3000, 0x5000, 0x6000], [(0x5000, page), (0x6000, page), (0x3000, page), (0xa000, page)]),
            (2, [0x1000, 0x3000, 0x5000, 0x6000],
             [(0x5000, page), (0x6000, page), (0x3000, page), (0xa000, page), (0x1000, page)]),
        ]:
            with self.subTest(depth=depth):
                actual_reads = []

                def read_memory(addr, size):
                    actual_reads.append((addr, size))
                    start = addr & -page
                    if start in pages:
                        return bytes(pages[start][addr - start:addr - start + size])
                    return None

                rows, note = linux_trace.snapshot_memory(
                    read_memory, maps, registers, dict(config, pointer_chase_depth=depth),
                    image=__file__, vm_flags={(0x1000, 0x2000): {'rd'}})
                self.assertEqual([int(row['addr'], 16) for row in rows], addresses)
                self.assertEqual(actual_reads, reads)
                self.assertEqual([row['writable'] for row in rows], [addr != 0x1000 for addr in addresses])
                if depth:
                    self.assertIn(f'depth={depth} pages={len(addresses) - 1}', note)
                else:
                    self.assertIsNone(note)

    def test_snapshot_pointer_chase_page_and_total_byte_caps(self):
        page = linux_trace.PAGE_SIZE
        limit = linux_trace.MAX_SNAPSHOT_BYTES
        top = limit + 0x8000
        registers = {'rsp': top - 256, 'rdi': top + page, 'rsi': top + 2 * page}
        maps = [(top - limit + page, top, 'rw-p', 0, '[stack]'),
                (top + page, top + 3 * page, 'rw-p', 0, '[heap]')]
        for stack_bytes, page_budget, expected_size in [(0, 1, 2 * page), (limit - page - 256, 2, limit)]:
            with self.subTest(stack_bytes=stack_bytes, page_budget=page_budget):
                reads = []

                def read_memory(addr, size):
                    reads.append((addr, size))
                    return bytes(size)

                config = dict(stack_bytes=stack_bytes, heap_bytes=0, memory=[],
                              pointer_chase_depth=2, pointer_chase_pages=page_budget)
                rows, _ = linux_trace.snapshot_memory(read_memory, maps, registers, config)
                self.assertEqual(reads, [(top - expected_size + page, expected_size - page), (top + page, page)])
                self.assertEqual(sum(len(row['bytes_hex']) // 2 for row in rows), expected_size)

    def test_snapshot_pointer_chase_skips_device_and_special_maps_before_budget(self):
        sysfs = '/sys/devices/pci0000:00/0000:00:02.0/resource0'
        labels = [('/dev/dri/renderD128', 'rw-p'), (sysfs, 'rw-p'), ('/dev/mem', 'rw-s'),
                  ('/mapped/shared', 'rw-s'), ('[vvar]', 'r--p'), ('[vdso]', 'r--p'), ('[vsyscall]', 'r--p'),
                  ('[vvar_vclock]', 'r--p'), ('/mapped/readonly', 'r--p'), (str(Path(__file__).parent), 'rw-p'),
                  (__file__, 'rw-p')]
        maps = [(0x1000, 0x2000, 'rw-p', 0, '[stack]')]
        registers = {'rsp': 0x1100}
        for n, (label, mode) in enumerate(labels, 2):
            maps.append((n * 0x1000, (n + 1) * 0x1000, mode, 0, label))
            registers[f'r{n}'] = n * 0x1000
        reads = []

        def read_memory(addr, size):
            reads.append((addr, size))
            return bytes(size)

        config = dict(stack_bytes=0, heap_bytes=0, memory=[('r6', 8)], pointer_chase_depth=1, pointer_chase_pages=1)
        real_stat = linux_trace.os.stat
        # Sysfs BARs can report a regular-file mode; a type check alone must not admit them.
        with patch.object(linux_trace.os, 'stat', side_effect=lambda path: real_stat(__file__ if path == sysfs else path)):
            rows, _ = linux_trace.snapshot_memory(
                read_memory, maps, registers, config, vm_flags={(lo, hi): {'rd', 'wr'} for lo, hi, *_ in maps})
        self.assertEqual(reads, [(0x1000, 0x1000), (0xc000, 0x1000)])
        self.assertEqual([row['addr'] for row in rows], ['0x1000', '0xc000'])

    def test_snapshot_pointer_chase_skips_bind_mounted_io_and_missing_smaps(self):
        header = f'2000-3000 rw-p 00000000 00:01 1 {__file__}\n'
        maps = [(0x1000, 0x2000, 'rw-p', 0, '[stack]'), (0x2000, 0x3000, 'rw-p', 0, __file__),
                (0x3000, 0x4000, 'rw-p', 0, '[heap]')]
        registers = {'rsp': 0x1100, 'rdi': 0x2000, 'rsi': 0x3000}
        config = dict(stack_bytes=0, heap_bytes=0, memory=[], pointer_chase_depth=1, pointer_chase_pages=1)
        for vmflags, expected in [('rd wr mr mw me io pf', 0x3000), (None, 0x3000), ('rd wr mr mw me', 0x2000)]:
            with self.subTest(vmflags=vmflags):
                reads = []

                def read_memory(addr, size):
                    reads.append(addr)
                    return bytes(size)

                smaps = StringIO(f'{header}VmFlags: {vmflags}\n')
                with patch.object(linux_trace, 'open', create=True, return_value=smaps,
                                  side_effect=PermissionError if vmflags is None else None):
                    flags = linux_trace.proc_vm_flags(123)
                rows, _ = linux_trace.snapshot_memory(read_memory, maps, registers, config, vm_flags=flags)
                self.assertEqual(reads, [0x1000, expected])
                self.assertEqual([row['addr'] for row in rows], ['0x1000', hex(expected)])

    def test_snapshot_pointer_chase_skips_pages_overlapping_immutable_elf(self):
        phdrs = [
            (1, 4, 0, 0x1000, 0, 0x300, 0x1100, 0x1000),  # read-only PT_LOAD with a zero-filled tail
            (1, 6, 0x300, 0x3300, 0, 0x100, 0xd00, 0x1000),
            (0x6474e552, 4, 0x300, 0x3300, 0, 0x100, 0xd00, 1),
            (2, 6, 0x300, 0x3300, 0, 32, 32, 8),
            (3, 4, 0x340, 0x3340, 0, 2, 2, 1),
        ]
        elf = bytearray(0x400)
        elf[:7] = b'\x7fELF\x02\x01\x01'
        struct.pack_into('<HH', elf, 16, 3, 62)
        struct.pack_into('<Q', elf, 32, 64)
        struct.pack_into('<HH', elf, 54, 56, len(phdrs))
        for n, phdr in enumerate(phdrs):
            struct.pack_into('<IIQQQQQQ', elf, 64 + n * 56, *phdr)
        base = 0x800000
        registers = {'rsp': 0x1100, 'rdi': base + 0x2200, 'rsi': base + 0x3010, 'rcx': base + 0x4000}
        with tempfile.TemporaryDirectory() as work:
            image = Path(work) / 'fixture.elf'
            for eager, short in [(False, False), (True, False), (False, True), (True, True)]:
                with self.subTest(eager=eager, short_dynamic_filesz=short):
                    # PT_DYNAMIC's file coordinates can disagree with the PT_LOAD backing p_vaddr.
                    struct.pack_into('<Q', elf, 64 + 3 * 56 + 8, 0x380 if short else 0x300)
                    struct.pack_into('<Q', elf, 64 + 3 * 56 + 32, 1 if short else 32)
                    struct.pack_into('<QQ', elf, 0x300, 0x6ffffffb if eager else 0, 1 if eager else 0)
                    image.write_bytes(elf)
                    _, _, _, protected = linux_trace.elf_layout(image)
                    maps = [(0x1000, 0x2000, 'rw-p', 0, '[stack]'),
                            (base + 0x1000, base + 0x5000, 'rw-p', 0, str(image))]
                    reads = []

                    def read_memory(addr, size):
                        reads.append((addr, size))
                        return bytes(size)

                    config = dict(stack_bytes=0, heap_bytes=0, memory=[], pointer_chase_depth=1, pointer_chase_pages=1)
                    rows, _ = linux_trace.snapshot_memory(read_memory, maps, registers, config, image=str(image),
                                                         immutable=[(base + lo, base + hi) for lo, hi in protected],
                                                         vm_flags={(base + 0x1000, base + 0x5000): {'rd', 'wr'}})
                    allowed = base + (0x4000 if eager else 0x3000)
                    self.assertEqual(reads, [(0x1000, 0x1000), (allowed, 0x1000)])
                    self.assertEqual([row['addr'] for row in rows], ['0x1000', hex(allowed)])

    def test_seed_binding_and_sample_coordinates(self):
        sha = 'a' * 40
        seed = dict(seed_version=1, image_sha1=sha, isa='x86', abi='sysv', entry='0x5010', image_base='0x5000',
                    private_stack=False, aligned=False, mxcsr=False, ram=False, inline_depth=0, target='bb0',
                    registers={'rdi': '0x42'}, memory={}, inputs=[], replayed=True, provenance='smt-replayed-witness')
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / 'seed'
            path.write_text(json.dumps(seed))
            self.assertEqual(linux_trace.seed_arguments(path, sha, None), (16, {'rdi': 66}))
            with self.assertRaises(ValueError):
                linux_trace.seed_arguments(path, sha, 0x5010)
            for change in [dict(replayed=False), dict(image_sha1='f'*40), dict(seed_version=2), dict(abi='win64'),
                           dict(seed_version=True), dict(seed_version=1.0), dict(unknown=0), dict(ram=1),
                           dict(memory={'1': False}), dict(inputs=[{}]), dict(target=None),
                           dict(registers={'rdi': '0x10000000000000000'}), dict(registers={'rsp': '0x1'})]:
                path.write_text(json.dumps({**seed, **change}))
                with self.assertRaises(ValueError):
                    linux_trace.seed_arguments(path, sha, None)
            path.write_text(json.dumps(seed).replace('"rdi":', '"rdi":"0x1","rdi":'))
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                linux_trace.seed_arguments(path, sha, None)
        config = dict(call_samples=True, mem_ranges=True, vptr_samples=True)
        regs = {'rdi': '0xa000'}
        for rva, key, expected in [(None, 'vptr_value', '0x9020'), (32, 'vptr_rva', '0x20')]:
            call, mem, vptr = linux_trace.samples(config, 16, 24, regs, 0xa000, 0x9020, rva, 0xa008)
            self.assertEqual(call, dict(kind='call_sample', site_rva='0x10', callee_rva='0x18', regs=regs))
            self.assertEqual(mem, dict(kind='mem_range', pc_rva='0x10', min_addr='0xa008', max_addr='0xa00f', write=True))
            self.assertEqual(vptr, dict(kind='vptr_sample', site_rva='0x10', receiver_addr='0xa000', **{key: expected}))
        tagged = list(linux_trace.samples(dict(config, vptr_offset=8), 16, 24, regs, 0xa000, 0x9020, 32, None))
        self.assertEqual(tagged[-1]['vptr_offset'], 8)

    def test_fault_and_thread_switch_do_not_complete_the_transfer(self):
        from types import SimpleNamespace
        for signal, thread in [('SIGSEGV', 1), ('SIGBUS', 1), ('SIGTRAP', 2)]:
            stops = []
            handler = SimpleNamespace(connect=stops.append, disconnect=stops.remove)
            current = SimpleNamespace(global_num=1)
            def execute(cmd, to_string):
                current.global_num = thread
                stops[0](SimpleNamespace(stop_signal=signal))
            gdb = SimpleNamespace(events=SimpleNamespace(stop=handler), selected_thread=lambda: current, execute=execute)
            with self.assertRaises(ValueError):
                linux_trace.step_transfer(gdb)
            self.assertFalse(stops)

    @unittest.skipUnless(sys.platform == 'linux' and platform.machine() == 'x86_64'
                         and all(shutil.which(tool) for tool in ('cc', 'gdb', 'nm', 'objdump')),
                         'requires Linux x86-64 GDB and compiler tools')
    def test_gdb_stop_budget_publishes_partial_snapshot_and_branches(self):
        assembly = '''
.globl main, capture, indirect, target
main:
    sub $8, %rsp
    call capture
    add $8, %rsp
    xor %eax, %eax
    ret
capture:
    lea target(%rip), %rax
indirect:
    call *%rax
    jmp indirect
target:
    ret
.section .note.GNU-stack,"",@progbits
'''
        with tempfile.TemporaryDirectory() as work:
            image = Path(work) / 'fixture.elf'
            subprocess.run(['cc', '-pie', '-x', 'assembler', '-o', str(image), '-'],
                           input=assembly, text=True, capture_output=True, check=True, timeout=15)
            symbols = subprocess.check_output(['nm', str(image)], text=True, timeout=5)
            rvas = {row[2]: hex(int(row[0], 16)) for line in symbols.splitlines() if len(row := line.split()) == 3}

            def capture(name, budget, *extra):
                out = Path(work) / name
                run = subprocess.run([sys.executable, linux_trace.__file__, '--image', str(image), '--output', str(out),
                                      '--entry', rvas['capture'], '--site', rvas['indirect'],
                                      '--observe', 'rax', '--max-stops', str(budget), *extra],
                                     text=True, capture_output=True, timeout=30)
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertIn('stop budget', run.stderr)
                self.assertNotIn('ValueError', run.stderr)
                self.assertIn('snapshot=entry native_rax=none truncated=true', run.stdout)
                head, *rows = [json.loads(line) for line in out.read_text().splitlines()]
                self.assertEqual(head['trace_version'], 2)
                self.assertEqual(head['arch'], 'x86')
                self.assertEqual(head['image_sha1'], linux_trace.digest_file(image))
                self.assertIs(head['truncated'], True)
                self.assertEqual(rows[0]['entry_rva'], rvas['capture'])
                self.assertEqual(rows[1]['kind'], 'observation')
                return head, rows[2:], run.stderr

            default, branches, stderr = capture('default.jsonl', 3)
            self.assertEqual(branches, [
                {'kind': 'hit', 'rva': rvas['indirect'], 'count': 2},
                {'kind': 'edge', 'src_rva': rvas['indirect'], 'dst_rva': rvas['target'],
                 'edge_kind': 'indirect_call', 'count': 2},
            ])
            seed = Path(work) / 'seed.json'
            seed.write_text(json.dumps(dict(seed_version=1, image_sha1=linux_trace.digest_file(image),
                isa='x86', abi='sysv', entry=rvas['capture'], image_base='0x0', registers={'rdi': '0x42'},
                private_stack=False, aligned=False, mxcsr=False, ram=False, inline_depth=0, target='bb0',
                memory={}, inputs=[], replayed=True, provenance='smt-replayed-witness')))
            _, samples, _ = capture('sampled.jsonl', 2, '--call-samples', '--mem-ranges', '--seed', str(seed))
            self.assertEqual(samples[-2]['regs']['rdi'], '0x42')
            self.assertEqual(samples[-2]['callee_rva'], rvas['target'])
            self.assertEqual(samples[-1]['kind'], 'mem_range')
            self.assertEqual(int(samples[-1]['max_addr'], 16) - int(samples[-1]['min_addr'], 16), 7)
            seed.write_text(seed.read_text().replace('0x42"', '0xffffffffffffffff"'))
            _, samples, _ = capture('negative.jsonl', 2, '--call-samples', '--vptr-samples', '--seed', str(seed))
            self.assertEqual(samples[-1]['regs']['rdi'], '0xffffffffffffffff')
            randomized, branches, _ = capture('aslr.jsonl', 1, '--keep-aslr')
            self.assertEqual(branches, [])
            if 'Error disabling address space randomization' not in stderr and Path('/proc/sys/kernel/randomize_va_space').read_text().strip() != '0':
                self.assertEqual(default['module_base'], '0x555555554000')
                self.assertNotEqual(randomized['module_base'], default['module_base'])


class MgbaTraceTests(unittest.TestCase):
    def test_fixture_has_interworking_edges_and_pre_event_ram(self):
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / 'trace.ndjson'
            self.assertEqual(mgba_to_ir_trace.convert(FIXTURE, out), (5, 3, True))
            head, snapshot, *rows = [json.loads(row) for row in out.read_text().splitlines()]
            self.assertEqual(head, {'trace_version': 2, 'image_sha1': '3484e9f6f3355023fb7bfc51c454e01291d6277c',
                                    'module_base': '0x8000000', 'arch': 'gba'})
            self.assertEqual((snapshot['entry_rva'], snapshot['regs']['sp'], snapshot['regs']['t']), ('0x0', '0x3000020', '0x1'))
            self.assertEqual(snapshot['memory'][0], {'addr': '0x2000000', 'bytes_hex': '0000000000000000', 'writable': True})
            edges = [(row['src_rva'], row['dst_rva'], row['edge_kind']) for row in rows if row['kind'] == 'edge']
            self.assertEqual(edges, [('0x4', '0x8', 'indirect_jump'), ('0x8', '0xc', 'indirect_jump'),
                                     ('0xc', '0xc', 'indirect_jump')])
            self.assertEqual([(r['src_context'], r['dst_context']) for r in rows if r['kind'] == 'edge'][0], (1, 0))
            self.assertEqual([r for r in rows if r['kind'] == 'mem_range'], [
                dict(kind='mem_range', pc_rva='0x0', context=1, min_addr='0x2000000', max_addr='0x2000003', write=False),
                dict(kind='mem_range', pc_rva='0x2', context=1, min_addr='0x3000004', max_addr='0x3000007', write=True)])

    def test_same_pc_different_modes_keep_distinct_hits_and_bus_witnesses(self):
        with tempfile.TemporaryDirectory() as work:
            src, dst = Path(work) / 'input', Path(work) / 'output'
            # ARM LDR, BX r1 to Thumb at the original PC; repeat the Thumb loop.
            regs = '0 08000001 ' + '0 ' * 13
            arm = '1f ' + regs
            thumb = '3f ' + regs
            lines = ['mgba-trace 1 gba-le', f'meta rom {"a" * 40} 0 0', f'initial {arm}08000000', 'ram 02000000 00',
                     'step 08000000 a e5d20000', 'read 1 02000000 0', f'state {arm}08000004',
                     'step 08000004 a e12fff11', f'state {thumb}08000000', 'edge 08000004 a 08000000 t']
            for _ in range(2):
                lines.extend(['step 08000000 t 7810', 'read 1 02000000 0', f'state {thumb}08000002',
                              'step 08000002 t 4708', f'state {thumb}08000000', 'edge 08000002 t 08000000 t'])
            src.write_text('\n'.join([*lines, f'final {thumb}08000000', 'end']))
            mgba_to_ir_trace.convert(src, dst)
            rows = [json.loads(row) for row in dst.read_text().splitlines()[1:]]
            self.assertEqual([(r['context'], r['count']) for r in rows if r['kind'] == 'hit' and r['rva'] == '0x0'],
                             [(0, 1), (1, 2)])
            self.assertEqual([r['context'] for r in rows if r['kind'] == 'mem_range'], [0, 1])

    def test_bad_step_or_irq_boundary_never_publishes(self):
        with tempfile.TemporaryDirectory() as work:
            src, dst = Path(work) / 'input', Path(work) / 'output'
            initial = '1f ' + '0 ' * 15 + '08000000'
            irq = '92 ' + '0 ' * 15 + '18'
            for start, event, step in [
                    (initial, [], '08000000 t'), (initial, [], '08000004 a'),
                    (initial.replace('08000000', '08000002'), [], '08000002 a'),
                    (initial, [f'irq enter {irq}'], '08000000 a'), (initial, [f'irq enter {irq}'], '18 t')]:
                src.write_text('\n'.join(['mgba-trace 1 gba-le', f'meta rom {"a" * 40} 0 0',
                                          f'initial {start}', 'ram 02000000 00', *event, f'step {step} 0',
                                          f'state {initial}', f'final {initial}', 'end']))
                with self.assertRaisesRegex(ValueError, 'misaligned|preceding CPU boundary'):
                    mgba_to_ir_trace.convert(src, dst)
                self.assertFalse(dst.exists())

    def test_lua_adapter_schema(self):
        # Exercise its actual NDJSON templates even on hosts without Lua/mGBA.
        import re
        script = Path(__file__).with_name('mgba_trace.lua').read_text()
        templates = re.findall(r"'(\{[^'\n]+\})'", script)
        rows = [json.loads(t.replace('%s', '1').replace(',1}', ',"vptr_rva":1}')) for t in templates]
        self.assertIn(2, [row.get('trace_version') for row in rows])
        kinds = {row['kind']: set(row) - {'kind'} for row in rows if 'kind' in row}
        self.assertEqual(kinds['call_sample'], {'site_rva', 'callee_rva', 'regs', 'site_context', 'callee_context'})
        self.assertEqual(kinds['hit'], {'rva', 'context', 'count'})
        self.assertEqual(kinds['mem_range'], {'pc_rva', 'context', 'min_addr', 'max_addr', 'write'})
        self.assertEqual(kinds['vptr_sample'], {'site_rva', 'receiver_addr', 'vptr_rva', 'site_context'})

    @unittest.skipUnless(shutil.which('lua') or shutil.which('rpm'), 'requires Lua or RPM embedded Lua')
    def test_lua_save_bus_and_exclusive_output(self):
        script = Path(__file__).with_name('mgba_trace.lua').resolve()
        with tempfile.TemporaryDirectory() as work:
            dest = Path(work) / 'capture'
            dest.write_text('existing')
            source = Path(work) / 'run.lua'
            source.write_text(r"""
                dofile('ADAPTER')
                C = {PLATFORM = {GBA = 1}}
                local pc = 0x08000002
                emu = { platform=function() return 1 end, romSize=function() return 64 end,
                    readRegister=function(_,k) return ({pc=pc,cpsr=32,r0=0x0f000003})[k] end,
                    read16=function() return 0x6000 end, step=function() pc=pc+2 end }
                local cfg = {image_sha1=string.rep('a',40),steps=1,mem_ranges=true}
                print(irTrace(cfg))
                cfg.output = 'capture'
                assert(not pcall(irTrace,cfg))
            """.replace('ADAPTER', str(script)))
            cmd = ['lua', str(source)] if shutil.which('lua') else ['rpm', '--eval', "%{lua:dofile('run.lua')}"]
            text = subprocess.check_output(cmd, cwd=work, text=True, timeout=5)
            rows = [json.loads(line) for line in text.splitlines() if line.strip()]
            self.assertEqual((rows[-1]['min_addr'],rows[-1]['max_addr']), ('0xf000003','0xf000003'))
            self.assertEqual([row['context'] for row in rows if 'kind' in row], [1, 1])
            self.assertEqual(dest.read_text(), 'existing')

    def test_bus_access_overflow_is_not_published(self):
        with tempfile.TemporaryDirectory() as work:
            src, dst = Path(work) / 'bad.txt', Path(work) / 'run.ndjson'
            src.write_bytes(FIXTURE.read_bytes().replace(b'read 4 02000000', b'read 4 fffffffe'))
            with self.assertRaisesRegex(ValueError, 'bus access'):
                mgba_to_ir_trace.convert(src, dst)
            self.assertFalse(dst.exists())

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
