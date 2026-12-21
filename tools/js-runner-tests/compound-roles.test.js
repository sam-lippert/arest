const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

load(resolve(__dirname, '../../arest'));

function enrollment(...readings) {
  const text = [
    'Student is a value type.',
    'Subject is a value type.',
    'Final Enrollment(.Student, .Subject) is an entity type.',
    ...readings,
  ].join('\n');
  const [x] = Ev('compile:x', [Ev('reader:pair', ['enrollment.md', text, 'enrollment.md'])]);
  const rows = x[0][5];
  const [, components, entities] = Ev('read:cmp_ctx', rows);
  const facts = Ev('read:fact_recs', x[0][3]);
  const constraints = key => facts.find(row => row[0] === key).slice(2, 4);
  return { components, entities, constraints, ambiguous: Ev('read:cmp_ambigs', rows) };
}

test('an alternate Subject remains separate from the compound identifier', () => {
  const { entities, constraints } = enrollment('Final Enrollment has alternate- Subject.');
  assert.deepEqual(entities, [['FinalEnrollmentHasStudent', 1n], ['FinalEnrollmentHasSubject', 1n]]);
  assert.deepEqual(constraints('FinalEnrollmentHasSubject'), [[[1n]], [1n]]);
  assert.deepEqual(constraints('FinalEnrollmentHasAlternateSubject'), [[], []]);
});

test('the plain inverse reading identifies the entity on its second role', () => {
  const { components, entities, ambiguous, constraints } = enrollment(
    'Final Enrollment has first- listed Subject.',
    'Subject identifies Final Enrollment.',
  );
  assert.deepEqual(ambiguous, []);
  assert.deepEqual(components[1], ['SubjectIdentifiesFinalEnrollment', 1n]);
  assert.deepEqual(entities[1], ['SubjectIdentifiesFinalEnrollment', 2n]);
  assert.deepEqual(constraints('SubjectIdentifiesFinalEnrollment'), [[[2n]], [2n]]);
  assert.deepEqual(constraints('FinalEnrollmentHasFirstListedSubject'), [[], []]);
});

test('two plain readings still leave the identifier ambiguous', () => {
  const { entities, ambiguous } = enrollment(
    'Final Enrollment belongs to Subject.',
    'Subject identifies Final Enrollment.',
  );
  assert.deepEqual(entities, []);
  assert.deepEqual(ambiguous, [['Final Enrollment',
    ['FinalEnrollmentBelongsToSubject', 'SubjectIdentifiesFinalEnrollment']]]);
});
