const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

for (const file of ['arest', 'kernel']) load(resolve(__dirname, '../..', file));

// Minimal typed reading index for rpath:rule0, with no stored rule or recipe.
const index = [
  ['Derivation Rule Is Circular', 'DerivationRuleIsCircular', ['Derivation Rule']],
  ['Derivation Rule Reaches Derivation Rule', 'DerivationRuleReachesDerivationRule',
    ['Derivation Rule', 'Derivation Rule']],
  ['Status Is Reached Again In State Machine Definition', 'StatusIsReachedAgainInStateMachineDefinition',
    ['Status', 'State Machine Definition']],
  ['Status Leads To Status In State Machine Definition', 'StatusLeadsToStatusInStateMachineDefinition',
    ['Status', 'Status', 'State Machine Definition']],
  ['Message Responds To Message', 'MessageRespondsToMessage', ['Message', 'Message']],
  ['Message Relates Message To Message', 'MessageRelatesMessageToMessage', ['Message', 'Message', 'Message']],
];
const context = [index, ...Array.from({ length: 9 }, () => [])];
const clause = text => Ev('rpath:clause', [context, Ev('rpath:words', text)]);

function answers(text, name, source, rows) {
  const rule = Ev('rpath:rule0', [context, ['r1', text, name]]);
  const recipe = Ev('rpath:recipe', rule);
  const db = Ev('k:boot', [
    ['CELL', 'state:fts', [[source, [], [], [], rows]]],
    ['CELL', 'state:rpaths', [[name, [recipe]]]],
  ]);
  return Ev('k:rho', [[name], ['rows', db]]);
}

test('a rule is circular exactly when it reaches itself', () => {
  const text = 'Derivation Rule is circular iff that Derivation Rule reaches that Derivation Rule.';
  const rows = [['a', 'b'], ['b', 'b'], ['b', 'c']];
  for (const input of [rows, [...rows].reverse()]) {
    assert.deepEqual(answers(text, index[0][1], index[1][1], input), [['b']]);
  }
});

test('a repeated Status remains scoped to its own State Machine Definition', () => {
  const text = 'Status is reached again in State Machine Definition iff ' +
    'that Status leads to that Status in that State Machine Definition.';
  const rows = [['ready', 'ready', 'one'], ['ready', 'idle', 'two'], ['idle', 'ready', 'two']];
  assert.deepEqual(answers(text, index[2][1], index[3][1], rows), [['ready', 'one']]);
});

test('each occurrence keeps its own quantifier or subscript', () => {
  assert.deepEqual(clause('that Message responds to some Message')[1], ['Message', 'Message~2']);
  assert.deepEqual(clause('that Message responds to that Message')[1], ['Message', 'Message']);
  assert.deepEqual(clause('that Message1 responds to that Message2')[1], ['Message1', 'Message2']);
  assert.deepEqual(clause('that Message relates that Message to some Message')[1],
    ['Message', 'Message', 'Message~3']);
  assert.deepEqual(clause('that Message relates some Message to that Message')[1],
    ['Message', 'Message~2', 'Message']);
  assert.deepEqual(clause("Message 'a' responds to Message 'b'"),
    [['sel', ['sel', 'MessageRespondsToMessage', 1n, 'a'], 2n, 'b'], ['a', 'b']]);
});
