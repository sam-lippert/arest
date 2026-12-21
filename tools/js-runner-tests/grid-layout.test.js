// node --test tools/js-runner-tests/grid-layout.test.js
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

for (const file of ['arest', 'kernel', 'kernel.layout']) load(resolve(__dirname, '../..', file));

const fixed = size => ['Absolute', size];
const auto = demand => ['Auto', demand];
const star = weight => ['Star', weight];
const tracks = (available, ...axis) => Ev('k:grid_tracks', [available, axis]);
const span = (sizes, first, stop) => Ev('k:grid_span', [sizes, first, stop]);
const max = (1n << 63n) - 1n;

test('fixed reservations precede ordered Auto requests even when Stars come first', () => {
  assert.deepEqual(tracks(63n, star(2n), auto(31n), fixed(20n), auto(40n)), [0n, 31n, 20n, 12n]);
  assert.deepEqual(tracks(63n, star(2n), auto(40n), fixed(20n), auto(31n)), [0n, 40n, 20n, 3n]);
  assert.deepEqual(tracks(63n, auto(20n), fixed(21n)), [20n, 21n]);
  assert.deepEqual(tracks(63n), []);
  assert.deepEqual(tracks(0n, fixed(0n), auto(15n), star(1n)), [0n, 0n, 0n]);
});

test('weighted shares use cumulative edges even across intervening fixed and Auto tracks', () => {
  assert.deepEqual(tracks(100n, star(1n), fixed(20n), star(2n), auto(10n), star(1n)),
    [17n, 20n, 35n, 10n, 18n]);
  assert.deepEqual(tracks(2n, star(1n), star(1n), star(1n)), [0n, 1n, 1n]);
});

test('every small three-track layout respects the budget and exact prefix rounding', () => {
  const kinds = [fixed(0n), fixed(3n), auto(1n), auto(4n), star(1n), star(3n)];
  for (const a of kinds) for (const b of kinds) for (const c of kinds) {
    const axis = [a, b, c];
    const total = kind => axis.reduce((sum, [k, n]) => k === kind ? sum + n : sum, 0n);
    const weight = total('Star');
    for (let budget = 0n; budget <= 10n; budget++) {
      const sizes = tracks(budget, ...axis);
      const room = budget - total('Absolute');
      if (room < 0n) {
        assert.equal(sizes, '#');
        continue;
      }
      assert.equal(sizes.length, axis.length);
      const spare = room > total('Auto') ? room - total('Auto') : 0n;
      let used = 0n, demand = 0n, stars = 0n, prefix = 0n;
      axis.forEach(([kind, n], i) => {
        const size = sizes[i];
        assert.ok(size >= 0n);
        if (kind === 'Absolute') assert.equal(size, n);
        if (kind === 'Auto') {
          demand += n;
          used += size;
          assert.equal(used, demand < room ? demand : room);
        }
        if (kind === 'Star') {
          prefix += n;
          stars += size;
          assert.ok(stars * weight <= prefix * spare && prefix * spare < (stars + 1n) * weight);
        }
      });
      const end = sizes.reduce((sum, n) => sum + n, 0n);
      assert.equal(end, weight ? budget : budget - spare);
    }
  }
});

test('a span is a half-open interval of tracks with an offset relative to the inner area', () => {
  const axis = tracks(100n, fixed(12n), auto(0n), star(2n), auto(8n), star(1n));
  assert.deepEqual(span(axis, 0n, 5n), [0n, 100n]);
  assert.deepEqual(span(axis, 1n, 2n), [12n, 0n]);
  assert.deepEqual(span(axis, 1n, 4n), [12n, 61n]);
  assert.deepEqual(span(axis, 4n, 5n), [73n, 27n]);
});

test('malformed shapes, negative sizes, zero weights and out-of-range spans fail before selection', () => {
  for (const input of [
    'axis', [], [2n], [2n, [], 1n], ['2', []], [[], []], [-1n, []], [2n, 'axis'],
    ...['Auto', [], ['Auto'], ['Auto', 2n, 2n], ['Unknown', 1n], [[], 0n], fixed(-1n),
      star(0n), star(-1n), auto(-1n), auto('1'), auto([])].map(t => [2n, [t]]),
  ]) assert.equal(Ev('k:grid_tracks', input), '#');
  for (const input of [
    'span', [], [[9n], 0n], [[9n], 0n, 1n, 2n], [0n, 0n, 1n], [[], 0n, 1n],
    [[9n], -1n, 1n], [[9n], 0n, 0n], [[9n], 1n, 0n], [[9n], 0n, 2n],
    [[-1n], 0n, 1n], [['1'], 0n, 1n], [[9n], '0', 1n], [[9n], 0n, []],
  ]) assert.equal(Ev('k:grid_span', input), '#');
});

test('checked arithmetic rejects overflowing sums and products, Auto demand saturates', () => {
  assert.deepEqual(tracks(max, star(1n)), [max]);
  assert.deepEqual(tracks(max, auto(max), auto(max), star(3n)), [max, 0n, 0n]);
  assert.deepEqual(tracks(1n, star(max - 1n), star(1n)), [0n, 1n]);
  assert.equal(tracks(max, fixed(max), fixed(1n)), '#');
  assert.equal(tracks(1n, star(max), star(1n)), '#');
  assert.equal(tracks(max, star(2n)), '#');
  assert.deepEqual(span([max, 0n], 1n, 2n), [max, 0n]);
  assert.equal(span([1n, max, 0n], 2n, 3n), '#');
});
