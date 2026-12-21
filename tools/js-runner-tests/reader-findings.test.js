// Run with bun test tools/js-runner-tests/reader-findings.test.js.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const A = require('../js-runner/arest.js');

const core = `Domain 'core' has Description 'Core'.
Function(.id) is an entity type.
Domain is a subtype of Function.
Description is a value type.
Domain has Description.
Reference Mode is a value type.
Code is a value type.
Reference Mode carries Code.
Reference Mode 'id' carries Code 'popular'.
Function is superseded by Function.
If Function1 is superseded by Function2 then it is impossible that Function2 is superseded by Function1.
Object Type is a subtype of Function.
Object Type is subtype of Object Type.
If Object Type1 is subtype of Object Type2 then it is impossible that Object Type2 is subtype of Object Type1.
Function has Code.
Function 'same' has Code 'value'.
If Function1 is superseded by Function2 then Function1 evicts Function2.
`;
const resolution = `Domain 'resolution' has Description 'Resolution'.
Function 'id' has Code 'registered'.
Transition is a subtype of Function.
Transition has Code.
Transition 'same' has Code 'different'.
`;

test('rings, lexical values and entity names retain their separate meanings', {
  skip: process.versions.bun ? false : 'Requires the Bun SQLite registration',
}, () => {
  const entry = resolve(__dirname, '../../arest');
  A.load(entry);
  A.load(resolve(__dirname, '../../kernel'));
  require('../js-runner/registrations.js').register(entry);
  const files = [['core.md', core, '/toy/core.md'], ['resolution.md', resolution, '/toy/resolution.md']];
  for (const input of [files, [...files].reverse()]) {
    const [pairs, findings] = A.Ev('reader:check', input);
    const cells = new Map(pairs);
    // An unknown consequent and two entities named 'same' still produce findings.
    assert.deepEqual(findings.map(([kind, name]) => [kind, name]).sort(), [
      ['collision', 'same'], ['unresolved', 'Function1 evicts Function2'],
    ]);
    assert.deepEqual(cells.get('state:rings').sort(), [
      ['FunctionIsSupersededByFunction', 'Asymmetric'], ['ObjectTypeIsSubtypeOfObjectType', 'Asymmetric'],
    ]);
    assert.deepEqual(cells.get('state:localnames').filter(([name]) => name === 'id'),
      [['id', 'resolution', 'Function', '/toy/']]);
    assert.deepEqual(cells.get('state:resolutions').find(([name]) => name === 'Reference Mode'),
      ['Reference Mode', 'core', 'core']);
    const rows = key => cells.get('state:fts').find(([name]) => name === key)[4].flat();
    assert.deepEqual(rows('ReferenceModeCarriesCode'), [['id', 'popular']]);
    assert.deepEqual(rows('FunctionHasCode').find(([name]) => name === 'id'), ['id', 'registered']);
  }
});
