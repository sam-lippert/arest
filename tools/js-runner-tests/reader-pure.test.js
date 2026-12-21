const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

load(resolve(__dirname, '../../arest'));

// This disjunction in core.md refers to a subject declared in another file.
const constraint = 'For each Status, some Transition is from that Status or some Transition is to that Status.';
const declarations = [
  'Status (.id) is an entity type.',
  'Transition (.id) is an entity type.',
  'Transition is from Status.',
  'Transition is to Status.',
].join('\n\n');

function read(...texts) {
  const files = texts.map((text, i) => Ev('reader:pair', [i + '.md', text, 'model/' + i + '.md']));
  const [x] = Ev('compile:x', files);
  return [new Map(Ev('read:schema', x)), Ev('read:unread_rows', x)];
}

test('a missing disjunction subject is reported without inventing a role', () => {
  const [cells, findings] = read(constraint);
  assert.deepEqual(cells.get('state:djmands'), []);
  assert.deepEqual(findings.map(f => f[0]), ['unattached']);
});

test('a declared disjunction subject binds the second role in each reading', () => {
  const [cells, findings] = read(declarations, constraint);
  assert.deepEqual(findings, []);
  const explicit = cells.get('state:djmands').filter(([, implicit]) => implicit === 'F');
  assert.deepEqual(explicit.map(row => row[2]), [[
    ['TransitionIsFromStatus', 2n], ['TransitionIsToStatus', 2n],
  ]]);
});

test('the pure dependency check catches negation on a cycle despite duplicate edges', () => {
  const project = x => ['proj', x, [1n]];
  const heads = [
    ['X', [['minus', 'O', 'Y']]],
    ['Y', [project('Z'), project('Z'), project('Z')]],
    ['Z', [project('W')]],
  ];
  assert.deepEqual(Ev('rpath:vbad_pure', heads), []);
  const closed = [...heads, ['W', [project('X')]]];
  assert.deepEqual(Ev('rpath:vbad_pure', closed), ['X']);
  assert.deepEqual(Ev('rpath:vbad_pure', closed.reverse()), ['X']);
});

// Inspect the keys before read:schema supplies any implicit full-span key.
function facts(lines) {
  const file = Ev('reader:pair', ['test.md', lines.join('\n\n'), 'model/test.md']);
  const [x] = Ev('compile:x', [file]);
  assert.deepEqual(Ev('read:unread_rows', x), []);
  return new Map(x[0][3].filter(r => Ev('read:is_fact', r) === 'T')
    .map(([name, , keys, mandatory]) => [name, { keys, mandatory }]));
}

test('explicit population-first keys survive objectification and ternary readings', () => {
  const records = facts([
    ...['Fact Type', 'Predicate', 'Function', 'Event', 'Transition', 'State Machine']
      .map(n => n + ' (.id) is an entity type.'),
    'Fact Type is activated by Predicate.',
    'In each population of Fact Type is activated by Predicate, each Fact Type, Predicate combination occurs at most once.',
    'API objectifies "Fact Type is activated by Predicate".',
    'API is a subtype of Function.',
    'Event caused Transition in State Machine.',
    'In each population of Event caused Transition in State Machine, each Event, Transition, State Machine combination occurs at most once.',
  ]);
  assert.deepEqual(records.get('API'), { keys: [[1n, 2n]], mandatory: [] });
  assert.deepEqual(records.get('EventCausedTransitionInStateMachine'), { keys: [[1n, 2n, 3n]], mandatory: [] });
});

test('a reverse reference selects one occurrence of the same object type', () => {
  for (const [quantifier, keys, mandatory] of [
    ['at most one', [[1n], [2n]], []],
    ['exactly one', [[1n], [2n]], [2n]],
    ['some', [[1n]], [2n]],
  ]) {
    const records = facts([
      'Schema Design (.id) is an entity type.',
      'Schema Design revises Schema Design.',
      'Each Schema Design revises at most one Schema Design.',
      'For each Schema Design, ' + quantifier + ' Schema Design revises that Schema Design.',
    ]);
    assert.deepEqual(records.get('SchemaDesignRevisesSchemaDesign'), { keys, mandatory });
  }
});

test('authored participation survives the placement keys and the instance relation', () => {
  // metamodel/core.md and metamodel/instances.md each require role one.
  const records = facts([
    ...['Role', 'Reading', 'Object Type', 'Object Type Instance'].map(n => n + ' (.id) is an entity type.'),
    'Position is a value type.',
    'Role has Position in Reading / Reading has Role at Position.',
    'Each Reading, Position combination occurs at most once in the population of Role has Position in Reading.',
    'Each Role, Reading combination occurs at most once in the population of Role has Position in Reading.',
    'Each Role has some Position in some Reading.',
    'Object Type Instance is instance of Object Type.',
    'Each Object Type Instance, Object Type combination occurs at most once in the population of Object Type Instance is instance of Object Type.',
    'Each Object Type Instance is instance of some Object Type.',
  ]);
  assert.deepEqual(records.get('RoleHasPositionInReading'), {
    keys: [[2n, 3n], [1n, 3n]], mandatory: [1n],
  });
  assert.deepEqual(records.get('ObjectTypeInstanceIsInstanceOfObjectType'), {
    keys: [[1n, 2n]], mandatory: [1n],
  });
});
