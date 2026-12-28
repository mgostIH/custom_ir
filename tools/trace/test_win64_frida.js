'use strict';
const assert = require('node:assert/strict');
const { readFileSync } = require('node:fs');
const { join } = require('node:path');

const source = readFileSync(join(__dirname, 'win64_frida.js'), 'utf8');
const { mergeSpans, traceText } = new Function('rpc', `${source}\nreturn { mergeSpans, traceText };`)({});
const pointer = address => ({ address, compare: other => address - other.address });
const span = (lo, hi, writable) => ({ lo: pointer(lo), hi: pointer(hi), writable });

const result = mergeSpans([span(0, 4, true), span(8, 12, false), span(2, 8, true)]);
assert.deepEqual(result.map(s => [s.lo.address, s.hi.address, s.writable]), [[0, 8, true], [8, 12, false]]);
assert.throws(() => mergeSpans([span(0, 4, true), span(2, 8, false)]), /conflicting snapshot memory permissions/);

const snapshot = {kind: 'snapshot', id: 'entry', entry_rva: '0x10', regs: {rsp: '0x1000'},
    memory: [{addr: '0x1000', bytes_hex: 'ff00', writable: true}]};
const hits = new Map([['0x30', 1], ['0x10', 2]]);
const edge = {kind: 'edge', src_rva: '0x10', dst_rva: '0x30', edge_kind: 'indirect_call',
    count: 2, vptr_rva: '0x80'};
const text = traceText('A'.repeat(40), '0x140000000', snapshot, hits, new Map([['site', edge]]));
assert.deepEqual(text.trimEnd().split('\n').map(line => JSON.parse(line)), [
    {trace_version: 2, arch: 'x86', image_sha1: 'a'.repeat(40), module_base: '0x140000000'},
    snapshot,
    {kind: 'hit', rva: '0x10', context: 0, count: 2},
    {kind: 'hit', rva: '0x30', context: 0, count: 1},
    {...edge, src_context: 0, dst_context: 0},
]);
assert.equal(traceText('0'.repeat(40), '0x0', null, new Map(), new Map()).split('\n').length, 2);
if (process.argv.includes('--emit')) process.stdout.write(text);
