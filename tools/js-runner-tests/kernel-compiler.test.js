const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

for (const file of ['kernel', 'kernel.forms']) load(resolve(__dirname, '../..', file));

const legs = [
  ['Seen', [4n, 1n], 'F'],
  ['Score', [1n, 7n], 'F'],
  ['Blocked', [1n, 9n], 'T'],
];
const compile = (out, fold = []) =>
  Ev('k:compile_recipe', [legs, out, [['ge', 7n, ['2']]], [], fold]);

function rows(recipe) {
  assert.notEqual(recipe, '#');
  const d = Ev('k:boot', [
    ['CELL', 'state:fts', [
      ['Seen', [], [], [], [['x', 'a'], ['x', 'a'], ['x', 'b'], ['x', 'c'], ['x', 'd'], ['x', 'e']]],
      ['Score', [], [], [], [['a', '10'], ['b', '2'], ['c', '1'], ['d', '3']]],
      ['Blocked', [], [], [], [['d', 'reason']]],
    ]],
    ['CELL', 'state:rpaths', [['Answer', [recipe]]]],
  ]);
  return Ev('k:rho', [['Answer'], ['rows', d]]).sort();
}

test('compiled joins restrict scores numerically, exclude blocked rows and reorder roles', () => {
  assert.deepEqual(rows(compile([1n, 4n])), [['a', 'x'], ['b', 'x']]);
});

test('compiled count groups distinct surviving bindings and inserts its text result first', () => {
  assert.deepEqual(rows(compile([4n, 1n], ['count', 1n, 0n])), [['2', 'x']]);
});

test('a denied leg cannot bind an output and an unsupported fold fails explicitly', () => {
  assert.equal(compile([9n]), '#');
  assert.equal(compile([4n, 1n], ['sum', 1n, 1n]), '#');
});
