// node --test tools/js-runner-tests/grid-placement.test.js
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

for (const file of ['arest', 'kernel', 'kernel.layout', 'kernel.placement']) {
  load(resolve(__dirname, '../..', file));
}

const cell = (id, r = -1, c = -1, h = 1, w = 1) => [id, ...[r, c, h, w].map(BigInt)];
const grid = (rows, columns, ...children) => [BigInt(rows), BigInt(columns), children];
const place = (...args) => Ev('k:grid_indices', grid(...args));

test('empty axes gain one track, explicit overlaps remain, manual-only spans clip', () => {
  assert.deepEqual(place(0, 0), grid(1, 1));
  assert.deepEqual(place(0, 0, cell('a'), cell('b')), grid(2, 1, cell('a', 0, 0), cell('b', 1, 0)));
  assert.deepEqual(place(2, 3, cell('decoration', 0, 0, 8, 7), cell('editor', 9, 9)),
    grid(2, 3, cell('decoration', 0, 0, 2, 3), cell('editor', 1, 2)));
});

test('child order determines auto placement, with no occupancy from unresolved spans', () => {
  assert.deepEqual(place(1, 2, cell('z'), cell('b'), cell('a')),
    grid(2, 2, cell('z', 0, 0), cell('b', 0, 1), cell('a', 1, 0)));
  // A pending (-1,-1) with large spans must not reserve positive coordinates.
  assert.deepEqual(place(1, 2, cell('a', 0, 0), cell('b', -1, 0), cell('wide', -1, -1, 3, 2)),
    grid(3, 2, cell('a', 0, 0), cell('b', 1, 0), cell('wide', 0, 1, 3)));
});

test('future explicit rectangles reserve their full interiors, including overflow rows', () => {
  // The requested row is strictly enclosed by a later sibling's vertical interval.
  assert.deepEqual(place(3, 2, cell('first', 1), cell('manual', 0, 0, 3)),
    grid(3, 2, cell('first', 1, 1), cell('manual', 0, 0, 3)));
  // With no taller column mark, the nominal last row can itself be occupied.
  assert.deepEqual(place(1, 1, cell('first', 0), cell('manual', 0, 0, 4)),
    grid(5, 1, cell('first', 4, 0), cell('manual', 0, 0, 4)));
  assert.deepEqual(place(2, 2, cell('first', -1, 0, 2, 4), cell('manual', 1, 0, 4, 2)),
    grid(7, 2, cell('first', 5, 0, 2, 2), cell('manual', 1, 0, 4, 2)));
});

test('fixed columns start at the maximum covered height and floating manual controls leave gaps', () => {
  assert.deepEqual(place(3, 3, cell('floating', 2), cell('wide', -1, 0, 1, 2), cell('c'), cell('d')),
    grid(4, 3, cell('floating', 2, 0), cell('wide', 3, 0, 1, 2), cell('c', 0, 0), cell('d', 0, 1)));
  assert.deepEqual(place(4, 1, cell('bottom', 3, 0), cell('middle', 1, 0, 2), cell('a'), cell('b')),
    grid(5, 1, cell('bottom', 3, 0), cell('middle', 1, 0, 2), cell('a', 0, 0), cell('b', 4, 0)));
});

test('boundary-sized spans and coordinates require no per-track allocation or iteration', () => {
  const max = (1n << 63n) - 1n;
  assert.deepEqual(place(max, max, cell('edge', max, max, max, max)),
    grid(max, max, cell('edge', max - 1n, max - 1n)));
  assert.deepEqual(place(1, max, cell('row', -1, -1, 1, max), cell('next')),
    grid(2, max, cell('row', 0, 0, 1, max), cell('next', 1, 0)));
  assert.deepEqual(place(1, 1, cell('tall', 0, 0, max - 1n), cell('next')),
    grid(max, 1, cell('tall', 0, 0, max - 1n), cell('next', max - 1n, 0)));
  assert.equal(place(1, 1, cell('tall', 0, 0, max), cell('next')), '#');
  assert.equal(place(2, 1, cell('tall', 1, 0, max), cell('next')), '#');
});

test('invalid shape, position, dimension, span and duplicate identity are refused', () => {
  for (const input of [
    'grid', [], [1n], [1n, 2n, 3n], [1n, [], []], ['1', 1n, []], [1n, 1n, [], []],
    grid(-1, 2), grid(2, -1), grid(1, 1, cell('same'), cell('same', 0, 0)),
    ...['a', [], ['a', 0n, 0n], ['a', 0n, 0n, '1', 1n], [[], 0n, 0n, 1n, 1n],
      cell('a', -2), cell('a', 0, -2), cell('a', 0, 0, 0), cell('a', 0, 0, 1, -1)]
      .map(child => grid(2, 3, child)),
  ]) assert.equal(Ev('k:grid_indices', input), '#');
});

// Independent dense oracle for small inputs. Scan each occupied cell instead of
// jumping across rectangles, with one explicit height per column.
function dense(rows, cols, controls) {
  const requests = controls.map(([id, r, c, h, w]) =>
    [id, Math.min(r, rows - 1), Math.min(c, cols - 1), h, w]);
  const grow = requests.some(([, r, c]) => r < 0 || c < 0);
  const taken = new Set();
  const heights = Array(cols).fill(0);
  function area(r, c, h, w) {
    const indexes = [];
    for (let row = r; row < r + h; row++) {
      for (let col = c; col < Math.min(cols, c + w); col++) indexes.push(row * cols + col);
    }
    return indexes;
  }
  for (const [, r, c, h, w] of requests) {
    if (r >= 0 && c >= 0) for (const i of area(r, c, h, w)) taken.add(i);
  }
  const results = requests.map(([id, r, c, h, w]) => {
    const auto = r < 0 || c < 0;
    const fits = col => !area(r, col, h, w).some(i => taken.has(i));
    if (r < 0 && c >= 0) {
      r = Math.max(...heights.slice(c, c + w));
      while (!fits(c)) r++;
    } else if (c < 0) {
      if (r < 0) r = Math.min(...heights);
      while ((c = heights.findIndex((_, j) => fits(j))) < 0) {
        const next = heights.filter(y => y > r);
        r = next.length ? Math.min(...next) : Math.max(rows, r + 1);
      }
    }
    if (grow) rows = Math.max(rows, r + h);
    for (const i of area(r, c, h, w)) taken.add(i);
    for (let j = c; j < Math.min(cols, c + w); j++) {
      if (auto || heights[j] === r) {
        let bottom = r + h;
        while (taken.has(bottom * cols + j)) bottom++;
        heights[j] = bottom;
      }
    }
    return cell(id, r, c, Math.min(h, rows - r), Math.min(w, cols - c));
  });
  return grid(rows, cols, ...results);
}

test('sparse placement agrees with dense occupancy across ordered manual and auto mixtures', () => {
  const patterns = [
    [-1, -1, 1, 1], [-1, -1, 2, 2], [-1, 0, 1, 2], [1, -1, 2, 1],
    [0, 1, 1, 1], [1, 0, 2, 3], [2, 4, 1, 2], [0, 0, 3, 1],
  ];
  for (const cols of [1, 2, 4]) for (const a of patterns) for (const b of patterns) for (const c of patterns) {
    const raw = [['a', ...a], ['b', ...b], ['c', ...c]];
    assert.deepEqual(place(3, cols, ...raw.map(row => cell(...row))), dense(3, cols, raw));
  }
});
