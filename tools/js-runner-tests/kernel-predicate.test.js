// Run with node --test tools/js-runner-tests/kernel-predicate.test.js (Node 22.13+).
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { DatabaseSync } = require('node:sqlite');
const { load, Ev } = require('../js-runner/arest.js');

for (const file of ['kernel', 'kernel.forms']) load(resolve(__dirname, '../..', file));

// Real storage mapping for a binary relation. The SELECT that k:rq
// generates is executed unchanged against the same input as k:rho.
const roles = [1n, 2n].map(i => ['Seen.' + i, 'Seen', i, 'Text']);
const columns = roles.map(([role, ft, i]) => [role, 'c' + i, ft, i, ft, 'text']);
const keys = columns.map(([, col, ft, i]) => [ft, col, i, 'text']);
const mapping = [['CELL', 'ROLES', roles], ['CELL', 'MAP', [columns, keys]], ['CELL', 'RULES', []]];

function check(recipe, input, expected) {
  const d = Ev('k:boot', [
    ['CELL', 'state:fts', [['Seen', [], [], [], input]]],
    ['CELL', 'state:rpaths', [['Answer', [recipe]]]],
  ]);
  const actual = Ev('k:rho', [['Answer'], ['rows', d]]);
  assert.deepEqual(actual.sort(), [...expected].sort());
  const db = new DatabaseSync(':memory:');
  try {
    db.exec('CREATE TABLE Seen(c1 TEXT, c2 TEXT)');
    const insert = db.prepare('INSERT INTO Seen VALUES(?,?)');
    for (const row of input) insert.run(...row);
    const statement = db.prepare(Ev('k:rq', [recipe, mapping]));
    statement.setReadBigInts(true);
    assert.deepEqual(statement.all().map(Object.values).sort(), [...expected].sort());
  } finally {
    db.close();
  }
}

test('value comparison orders exact decimals, then uses scalar text order if either operand is not a numeral', () => {
  const strict = [
    ['2', '10'], ['-10.0', '-9.5'], ['-0.001', '0'],
    ['999999999999999998', '999999999999999999'],
    ['0.12345678901234567', '0.12345678901234568'],
    ['0.00000000000000001', '999999999999999999'],
    ['1234567890123456789', '2'], ['10', '3.'], ['.99', '0.0'], ['+20', '2'],
    ['', '9'], ['2018-01-01', '2019-01-01'], ['a\uE000', 'a\u{10000}'],
    ['\uFFFF', '\u{10FFFF}'], ['\u{1F401}', '\u{1F419}'],
  ];
  const equal = [['-0', '0.00'], ['01', '1'], ['2.0', '2.00'], ['a', 'a']];
  const input = [...strict, ...equal, ...strict.map(([a, b]) => [b, a])];
  check(['cmp', 'Seen', 1n, 2n, 'value'], input, strict);
  check(['cmp', 'Seen', 1n, 2n, 'value-le'], input, [...strict, ...equal]);
});

test('comparison constants preserve their spelling and quoted apostrophes', () => {
  const input = [['2', "a'a"], ['10', "a'b"], ['02', "a'c"]];
  check(['cmp', 'Seen', ['CONST', '2'], 1n, 'value'], input, [input[1]]);
  check(['cmp', 'Seen', 2n, ['CONST', "a'b"], 'value-le'], input, input.slice(0, 2));
});

test('the four-item recipe retains its primitive text order', () => {
  check(['cmp', 'Seen', 1n, 2n], [['2', '10'], ['10', '2']], [['10', '2']]);
});

test('counts distinguish the original numeric carrier from a text carrier', () => {
  const input = [['01', 'a'], ['01', 'a'], ['01', 'b'], ['1', 'a']];
  check(['count', 'Seen', 1n], input, [['01', 2n], ['1', 1n]]);
  check(['count', 'Seen', 1n, 'text'], input, [['01', '2'], ['1', '1']]);
  check(['flat', ['count', 'Seen', ['CONS', 1n, 2n], 'text']], input,
    [['01', 'a', '1'], ['01', 'b', '1'], ['1', 'a', '1']]);
  const global = ['proj', ['count', ['pairwith', 'Seen', ''], 3n, 'text'], [2n]];
  check(global, input, [['3']]);
  check(global, [], []);
});
