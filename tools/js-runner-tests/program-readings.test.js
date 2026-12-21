const { test } = require('node:test');
const assert = require('node:assert/strict');
const { reader } = require('../js-runner/cold.js');

const run = reader();
function input(text) {
  return run('k:cp_input', run('k:cold_parse', [['program.md', text, 'program.md']]));
}

test('a deferred ternary mandate stays ahead of compound identifier expansion', () => {
  const context = input(`Role is an entity type.
Position is a value type.
Reading is an entity type.
Role has Position in Reading.
  Each Role has some Position in some Reading.
Student is a value type.
Subject is a value type.
Enrollment(.Student, .Subject) is an entity type.
Enrollment is current.`);
  const cells = run('k:cd_map', run('k:cp_pack', context));
  const names = cells.find(([key]) => key === 'ConstraintOccursAtDeclarationOrder')[1]
    .filter(([k]) => k.endsWith('.mc')).sort((a, b) => Number(a[1]) - Number(b[1]));
  assert.deepEqual(names, [
    ['RoleHasPositionInReading.1.mc', '3'],
    ['EnrollmentHasStudent.1.mc', '4'],
    ['EnrollmentHasSubject.1.mc', '5']
  ]);
});

test('compound declarations follow both occurrences of a semi-derived predicate', () => {
  const [, declarations] = input(`Ticket is an entity type.
Ticket is sold.
Ticket is taken. +
+ Ticket is taken if that Ticket is sold.
Student is a value type.
Subject is a value type.
Enrollment(.Student, .Subject) is an entity type.
Enrollment is current.`);
  assert.deepEqual(declarations[7], [
    ['TicketIsSold', '1'], ['TicketIsTaken', '2'], ['EnrollmentIsCurrent', '3'],
    ['TicketIsTaken', '5'], ['EnrollmentHasStudent', '7'], ['EnrollmentHasSubject', '8']
  ]);
});

const choices = `Status is an entity type.
Transition is an entity type.
Status is special.
Status is ordinary.
Transition is from Status.
Transition is to Status.
For each Status, some Transition is from that Status or some Transition is to that Status.
For each Status, at most one of the following holds: that Status is ordinary; that Status is special.
It is impossible that some Transition is from some Status.`;

test('an exclusion, a choice and a prohibition retain separate scopes', () => {
  const tests = run('k:ch_tests', input(choices));
  const from = 'TransitionIsFromStatus', to = 'TransitionIsToStatus';
  const ordinary = 'StatusIsOrdinary', special = 'StatusIsSpecial';
  assert.deepEqual(tests, [
    [ordinary, [[[ordinary, [1n], 'F'], [special, [1n], 'F']], [1n], []]],
    ...[from, to].map(name => [name, [
      [[name, [2n, 1n], 'F'], [from, [3n, 1n], 'T'], [to, [3n, 1n], 'T']], [1n], []
    ]]),
    [from, [[[from, [1n, 2n], 'F']], [1n, 2n], []]]
  ]);
  assert.equal(run('k:ch_tests', input(choices.replace('to that Status', 'to that Transition'))), '#');
});

test('a template spells each player once and quotes values without turning them into words', () => {
  const players = ['Role', 'Position', 'Reading'];
  const stamp = words => run('k:doc_stamp', ['p', players, [], [], [], [], words])[1];
  const reading = stamp(['{0}', 'has', '{1}', 'in', '{2}']);
  const row = ["gate's role", '12', 'some reading'];
  assert.deepEqual(run('k:doc_check', [[row], reading]), [
    "Role 'gate''s role' has Position '12' in Reading 'some reading'."
  ]);
  assert.equal(run('k:doc_check', [[row], stamp(['{0}', 'has', '{0}', 'in', '{2}'])]), '#');
  assert.equal(run('k:doc_line', [row.slice(0, 2), reading]), '#');
  assert.equal(run('k:doc_line', [[...row, 'lost'], reading]), '#');
  assert.equal(run('k:doc_line', [['r', '1', 'two\nlines'], reading]), '#');
});

