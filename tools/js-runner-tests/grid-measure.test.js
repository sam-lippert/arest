const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');
for (const f of ['arest', 'kernel', 'kernel.layout', 'kernel.placement', 'kernel.measure']) {
  load(resolve(__dirname, '../..', f));
}

const zero = [0n, 0n, 0n, 0n];
const auto = ['Auto', 0n];
const star = ['Star', 1n];
const fixed = n => ['Absolute', BigInt(n)];
const child = (name, { row = 0, col = 0, rows = 1, cols = 1, mode = 'Visible', margin = zero,
  x = 'Left', y = 'Top', kind = 'Element' } = {}) =>
  [name, ...[row, col, rows, cols].map(BigInt), mode, margin, x, y, kind];
const begin = (columns, rows, children, width = 100n, height = 60n, pad = zero, capacity = 8n) =>
  Ev('k:grid_measure', [capacity, [width, height, pad, columns, rows, children]]);
const reply = (state, answers) => Ev('k:grid_reply', [state, answers]);
const answer = (state, sizes) => reply(state, state[1].map(q => [q, sizes[q[0]]]).reverse());

test('the same wrapped label and collapsed hint as Core.GridArrangement.sample', () => {
  const first = begin([star, fixed(12)], [auto, star], [
    child('heading', { margin: [4n, 1n, 3n, 2n], x: 'Center', y: 'Stretch', kind: 'Label' }),
    child('hint', { row: 1, col: 1, margin: [2n, 1n, 1n, 1n], mode: 'Collapsed', x: 'Right', y: 'Center' }),
  ], 104n, 66n, [4n, 6n, 0n, 0n]);
  assert.deepEqual(first[1], [['heading', 81n, 57n]]);
  const last = answer(first, { heading: [80n, 13n] });
  assert.deepEqual(last[1], [['heading', 81n, 'unbounded']]);
  assert.deepEqual(answer(last, { heading: [60n, 28n] }), ['placed', [[88n, 12n], [31n, 29n]], [
    ['heading', 18n, 7n, 60n, 28n, 'Visible'], ['hint', 92n, 37n, 0n, 0n, 'Collapsed'],
  ]]);
});

test('the flexible budget is charged once and a spanning item cannot inflate a single Auto track', () => {
  const first = begin([fixed(20), auto, star, fixed(10)], [fixed(12), auto], [
    child('header', { cols: 3, margin: [3n, 0n, 2n, 0n] }),
    child('editor', { row: 1, col: 1, mode: 'Hidden' }),
    child('fixed', { col: 3, x: 'Right', y: 'Bottom' }),
  ]);
  assert.deepEqual(first[1], [['header', 85n, 12n], ['editor', 70n, 48n]]);
  const final = answer(first, { header: [85n, 12n], editor: [30n, 40n] });
  assert.deepEqual(final[1], [['header', 85n, 12n], ['editor', 30n, 40n], ['fixed', 10n, 12n]]);
  const placed = answer(final, { header: [85n, 12n], editor: [15n, 18n], fixed: [4n, 9n] });
  assert.deepEqual(placed[1], [[20n, 15n, 55n, 10n], [12n, 18n]]);
  assert.deepEqual(placed[2][1], ['editor', 20n, 12n, 15n, 18n, 'Hidden']);
  assert.deepEqual(placed[2][2], ['fixed', 96n, 3n, 4n, 9n, 'Visible']);
});

test('the largest final contributor wins with its own margins, independently of reply order', () => {
  const start = begin([auto, star], [auto], [
    child('a', { margin: [1n, 0n, 2n, 0n] }), child('b', { margin: [2n, 3n, 9n, 4n] }),
  ]);
  const finish = answer(start, { a: [70n, 21n], b: [12n, 14n] });
  const sizes = { a: [10n, 21n], b: [12n, 14n] };
  const res = answer(finish, sizes);
  assert.deepEqual(res[1], [[23n, 77n], [21n]]);
  assert.deepEqual(reply(finish, finish[1].map(q => [q, sizes[q[0]]])), res);
});

test('fixed-only, empty and fully collapsed grids need no initial measurement', () => {
  const start = begin([fixed(10)], [fixed(12)], [
    child('x', { margin: [12n, 4n, 3n, 1n], x: 'Right', y: 'Center' }),
  ]);
  assert.deepEqual(start[1], []);
  const final = reply(start, []);
  assert.deepEqual(final[1], [['x', 0n, 7n]]);
  assert.deepEqual(answer(final, { x: [22n, 2n] })[2], [['x', 10n, 6n, 0n, 2n, 'Visible']]);
  for (const cs of [[], [child('x', { mode: 'Collapsed' })]]) {
    const last = reply(begin([], [], cs), []);
    assert.deepEqual(last[1], []);
    assert.deepEqual(reply(last, [])[1], [[0n], [0n]]);
  }
});

test('one response per request, with exactly the requested identity and constraints', () => {
  const start = begin([auto], [auto], [child('a'), child('b')]);
  const a = [start[1][0], [1n, 2n]], b = [start[1][1], [1n, 2n]];
  const before = structuredClone(start);
  for (const bad of [[], [a], [a, a], [b, a, a], [a, [['c', 100n, 60n], b[1]]],
    [b, [['a', 99n, 60n], a[1]]], [a, [b[0], [-1n, 1n]]], [a, [b[0], [0n]]], ['#']]) {
    assert.equal(reply(start, bad), '#');
  }
  const next = reply(start, [b, a]);
  assert.equal(reply(next, [b, a]), '#');
  assert.deepEqual(start, before);
});

test('reject invalid dimensions, overflowing arithmetic and excess implicit rows before expansion', () => {
  const max = (1n << 63n) - 1n;
  assert.equal(begin([fixed(101)], [], []), '#');
  assert.equal(begin([], [], [], 100n, 60n, [max, 0n, 1n, 0n]), '#');
  assert.equal(begin([], [], [child('a', { row: -1, rows: max })]), '#');
  assert.equal(begin([], [], [child('a', { x: 'Top' })]), '#');
  assert.equal(begin([], [], [child('a'), child('a')]), '#');
  assert.equal(begin([['Auto', 8n]], [], []), '#');
  const start = begin([auto], [star], [child('a', { margin: [1n, 0n, 0n, 0n] })]);
  assert.equal(answer(start, { a: [max, 3n] }), '#');
});
