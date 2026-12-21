const { test } = require('node:test');
const assert = require('node:assert/strict');
const { reader } = require('../js-runner/cold.js');
const run = reader();

function schedule(text) {
  const parsed = run('k:cold_parse', [['joins.md', text, 'joins.md']]);
  const records = run('k:cp_records', parsed);
  const decls = run('k:cold_decls', parsed);
  const facts = run('k:imp_facts', [records, decls, 8n]);
  assert.ok(Array.isArray(facts));
  return relation => facts.filter(([name]) => name === relation).map(([, tuple]) => tuple);
}

test('a denied rule witnesses each asserted role, including roles of subtypes', () => {
  const rows = schedule(`
Ticket is an entity type.
Parcel is a subtype of Ticket.
Ticket introduces Ticket.
Ticket is filed.
Parcel is open.
Ticket is delivered. *
* Ticket is delivered if it is not true that that Ticket is filed.
`);
  const witnesses = rows('PathStepReadsFactType').filter(([step]) => step.endsWith('.step.1'));
  assert.deepEqual(witnesses, [
    ['path.8.step.1', 'TicketIntroducesTicket'],
    ['path.9.step.1', 'TicketIntroducesTicket'],
    ['path.10.step.1', 'TicketIsFiled'],
    ['path.11.step.1', 'ParcelIsOpen'],
  ]);
  assert.deepEqual(rows('PathStepIsNegated'), [8, 9, 10, 11].map(n => ['path.' + n + '.step.2']));
  assert.deepEqual(rows('PathStepBindsVariableNumberAtPosition')
    .filter(([step]) => ['path.8.step.1', 'path.9.step.1'].includes(step)), [
    ['path.8.step.1', '1', '1'], ['path.8.step.1', '3', '2'],
    ['path.9.step.1', '2', '1'], ['path.9.step.1', '1', '2'],
  ]);
});

test('an unmarked transitive ring and a marked recursive join have separate meanings', () => {
  const rows = schedule(`
Ticket is an entity type.
Ticket precedes Ticket.
Ticket reaches Ticket. *
* Ticket1 reaches Ticket2 if Ticket1 precedes Ticket2.
If Ticket1 reaches Ticket2 and Ticket2 reaches Ticket3 then Ticket1 reaches Ticket3.
* Ticket1 reaches Ticket3 if Ticket1 reaches Ticket2 and Ticket2 reaches Ticket3.
`);
  assert.deepEqual(rows('ConstraintOccursAtDeclarationOrder'), [['TicketReachesTicket.comparison.1', '8']]);
  assert.deepEqual(rows('RolePathHasName'), [['path.9', 'TicketReachesTicket']]);
  assert.deepEqual(rows('PathStepBindsVariableNumberAtPosition'), [
    ['path.9', '1', '1'], ['path.9', '2', '2'],
    ['path.9.step.1', '1', '1'], ['path.9.step.1', '3', '2'],
    ['path.9.step.2', '3', '1'], ['path.9.step.2', '2', '2'],
  ]);
});

test('a filling comparison precedes a non-filling one without changing their declaration names', () => {
  const rows = schedule(`
Ticket is an entity type.
Ticket is counted.
Ticket is filed.
Ticket is open. *
If some Ticket is counted then that Ticket is filed.
* Ticket is open if that Ticket is counted.
`);
  assert.deepEqual(rows('ConstraintOccursAtDeclarationOrder'), [
    ['TicketIsOpen.comparison.2', '8'], ['TicketIsFiled.comparison.1', '9'],
  ]);
});

