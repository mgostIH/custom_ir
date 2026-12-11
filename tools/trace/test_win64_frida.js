import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const source = readFileSync(new URL('./win64_frida.js', import.meta.url), 'utf8');
const mergeSpans = new Function('rpc', `${source}\nreturn mergeSpans;`)({});
const pointer = address => ({ address, compare: other => address - other.address });
const span = (lo, hi, writable) => ({ lo: pointer(lo), hi: pointer(hi), writable });

const result = mergeSpans([span(0, 4, true), span(8, 12, false), span(2, 8, true)]);
assert.deepEqual(result.map(s => [s.lo.address, s.hi.address, s.writable]), [[0, 8, true], [8, 12, false]]);
assert.throws(() => mergeSpans([span(0, 4, true), span(2, 8, false)]), /conflicting snapshot memory permissions/);
