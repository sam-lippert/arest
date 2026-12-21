const { test } = require('node:test');
const assert = require('node:assert/strict');
const { reader } = require('../js-runner/cold.js');

const run = reader();
function paths(text) {
  const parsed = run('k:cold_parse', [['sample.md', text, 'sample.md']]);
  const declarations = run('k:cold_decls', parsed);
  const facts = run('k:tail_facts', [parsed[0], declarations, 41n]);
  assert.notEqual(facts, '#');
  const rows = name => facts.filter(([k]) => k === name).map(([, row]) => row);
  const variables = path => rows('PathStepBindsVariableNumberAtPosition')
    .filter(([id]) => id === path).map(([, variable]) => Number(variable));
  return { rows, variables };
}

test('an external key keeps all components and resolves an inverse reading to primary roles', () => {
  const { rows, variables } = paths(`Line is an entity type.
Order is an entity type.
Number is a value type.
Warehouse is an entity type.
Order includes Line / Line belongs to Order.
Line has Number.
Line ships from Warehouse.
For each Order, Number and Warehouse, at most one Line belongs to that Order and has that Number and ships from that Warehouse.`);
  assert.deepEqual(rows('RolePathHasPathKind'), [['path.41', 'external uniqueness']]);
  assert.deepEqual(rows('RolePathHasName'),
    [['path.41', 'Line belongs to Order and has Number and ships from Warehouse']]);
  assert.deepEqual(rows('PathStepReadsFactType'), [
    ['path.41.step.1', 'OrderIncludesLine'],
    ['path.41.step.2', 'LineHasNumber'],
    ['path.41.step.3', 'LineShipsFromWarehouse'],
  ]);
  assert.deepEqual(variables('path.41'), [1, 2, 3, 4]);
  assert.deepEqual(variables('path.41.step.1'), [2, 1]);
  assert.deepEqual(variables('path.41.step.3'), [1, 4]);
});

test('a join equality checks both directions with each antecedent’s projection', () => {
  const { rows, variables } = paths(`Person is an entity type.
Company is an entity type.
City is an entity type.
Person lives in City.
Person works for Company.
Company is located in City.
Person works for some Company and that Company is located in that City iff that Person lives in some City.`);
  assert.deepEqual(rows('RolePathHasPathKind'), [
    ['path.41', 'subset'], ['path.42', 'superset'],
    ['path.43', 'subset'], ['path.44', 'superset'],
  ]);
  assert.deepEqual(variables('path.41'), [1, 3]);
  assert.deepEqual(variables('path.42'), [1, 3]);
  assert.deepEqual(variables('path.43'), [1, 2, 3]);
  assert.deepEqual(variables('path.44'), [1, 2, 3]);
});

test('sum retains the employee variable so equal amounts on different rows remain distinct', () => {
  const { rows, variables } = paths(`Company is an entity type.
Employee is an entity type.
Amount is a value type.
Total is a value type.
Company employs Employee.
Employee earns Amount.
Company has Total. *
* Company1 has Total iff Total is the sum of Amount1 where Company1 employs Employee1 and Employee1 earns Amount1.`);
  assert.deepEqual(rows('RolePathAppliesAggregateOperator'), [['path.41', 'sum']]);
  assert.deepEqual(rows('RolePathGroupsByArgumentLength'), [['path.41', '1']]);
  assert.deepEqual(rows('RolePathFoldsIntoPosition'), [['path.41', '2']]);
  assert.deepEqual(variables('path.41'), [1, 4, 3]);
});
