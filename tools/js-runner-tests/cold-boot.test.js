// Deliberately use only the Markdown files, lambda and the unregistered mu.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { sources, reader } = require('../js-runner/cold.js');

const run = reader();
const root = resolve(__dirname, '../..');
const rows = (db, name) => run('k:rho', [[name], ['rows', db]]);
const count = descs => descs.reduce((n, row) => n + row[4].length, 0);

function linksFor(text) {
  const parsed = run('k:cold_parse', [['declarations.md', text, 'declarations.md']]);
  const declarations = run('k:cold_decls', parsed);
  const records = run('k:cd_records', declarations);
  return Object.fromEntries(run('k:cd_links', records));
}

test('a bound adjective stays separate from punctuation inside a word', () => {
  const x = run('k:cold_parse', [['names.md', `
Person is an entity type.
Email is a value type.
Person has first- given Email.
Person is open-world.
Person is of schema:Thing.
Person is machine-decidable. *
`, 'names.md']]);
  const records = run('k:cold_decls', x)[0];
  assert.deepEqual(records.map(r => r[5].join(' ')), [
    'Person has first - given Email', 'Person is open-world',
    'Person is of schema:Thing', 'Person is machine-decidable',
  ]);
});

test('constraint declaration order and repeated occurrences survive alternate placements', () => {
  const x = run('k:cold_parse', [['order.md', `
Parcel is an entity type.
Dispatch is an entity type.
Dispatch concerns Parcel / Parcel receives Dispatch.
Person is an entity type.
Person packs Parcel.
Each Person packs at most one Parcel.
Each Dispatch concerns exactly one Parcel.
Each Dispatch concerns exactly one Parcel.
Each Parcel receives at most one Dispatch.
`, 'order.md']]);
  const records = run('k:cold_decls', x)[0];
  const attachments = run('k:cp_attached', run('k:cp_records', x));
  const facts = Object.fromEntries(run('k:cp_keys', [records, attachments]));
  const pack = 'PersonPacksParcel.uc.1';
  const subject = 'DispatchConcernsParcel.uc.1';
  const other = 'DispatchConcernsParcel.uc.2';
  const required = 'DispatchConcernsParcel.1.mc';
  assert.deepEqual(facts.ConstraintHasDeclarationOrder, [
    [pack, '1'], [subject, '2'], [other, '3'], [required, '4'],
  ]);
  assert.deepEqual(facts.ConstraintOccursAtDeclarationOrder, [
    [pack, '1'], [subject, '2'], [subject, '3'], [other, '4'],
    [required, '5'], [required, '6'],
  ]);
});

test('authored primaries and subtypes retain their order across resolution passes', () => {
  const links = linksFor(`
Object Type(.id) is an entity type.
Fact Type is a subtype of Object Type.
Document is a subtype of Object Type.
Object Type objectifies Fact Type.
Document is filed.
* Each Draft is a Document that is filed.
Report is a subtype of Document.
Report has Author / Author writes Report.
Author(.id) is an entity type.
Fact Type is a subtype of Object Type.
`);
  assert.deepEqual(links.FactTypeHasDeclarationOrder, [
    ['ObjectTypeObjectifiesFactType', '1'], ['DocumentIsFiled', '2'], ['ReportHasAuthor', '3'],
    ['FactTypeIsASubtypeOfObjectType', '4'], ['DocumentIsASubtypeOfObjectType', '5'],
    ['DraftIsASubtypeOfDocument', '6'], ['ReportIsASubtypeOfDocument', '7'],
  ]);
  assert.deepEqual(links.FactTypeIsAssertedAtDeclarationOrder, links.FactTypeHasDeclarationOrder.slice(0, 3));
  assert.deepEqual(links.ObjectTypeIsOfObjectKind.map(([name]) => name).sort(),
    ['Author', 'Document', 'Draft', 'Fact Type', 'Object Type', 'Report']);
});

test('assertion ordinals include derived gaps and each semi-derived rule occurrence', () => {
  for (const [full, semi] of [['*', '+'], ['**', '++']]) {
    const links = linksFor(`
Ticket(.id) is an entity type.
Ticket is filed.
Ticket is open. ${full}
Ticket is accepted. ${semi}
Ticket is archived.
${full} Ticket is open iff that Ticket is filed.
${semi} Ticket is accepted if that Ticket is filed.
${semi} Ticket is accepted if that Ticket is archived.
`);
    assert.deepEqual(links.FactTypeIsAssertedAtDeclarationOrder, [
      ['TicketIsFiled', '1'], ['TicketIsAccepted', '3'], ['TicketIsArchived', '4'],
      ['TicketIsAccepted', '6'], ['TicketIsAccepted', '8'],
    ]);
  }
});

test('a primary can have several declarations with different derivation marks', () => {
  const links = linksFor(`
Ticket(.id) is an entity type.
Ticket is active. *
Ticket is active.
Ticket is queued. +
Ticket is queued. *
Ticket is queued. +
Ticket is selected.
* Ticket is selected iff that Ticket is active.
+ Ticket is queued if that Ticket is active.
`);
  assert.deepEqual(links.FactTypeHasDeclarationOrder, [
    ['TicketIsActive', '1'], ['TicketIsQueued', '2'], ['TicketIsSelected', '3'],
  ]);
  assert.deepEqual(links.FactTypeIsAssertedAtDeclarationOrder, [
    ['TicketIsActive', '2'], ['TicketIsQueued', '3'], ['TicketIsQueued', '5'], ['TicketIsQueued', '9'],
  ]);
});

test('the metamodel admits itself and supplies queries without a carrier', () => {
  const files = sources([resolve(root, 'metamodel')]);
  const parsed = run('k:cold_parse', files);
  const declarations = run('k:cold_decls', parsed);
  const seed = run('k:cold_seed', declarations);
  assert.equal(seed.length, 8);
  assert.equal(count(seed), 98);
  const reversed = structuredClone(seed).reverse();
  for (const desc of reversed) desc[4].reverse();
  assert.equal(run('k:cd_seed_ok', reversed), 'T');
  assert.equal(run('k:cd_seed_ok', seed.slice(1)), 'F');
  assert.equal(run('k:cd_seed_ok', [...seed, seed[0]]), 'F');
  const duplicate = structuredClone(seed);
  const primaries = duplicate.find(([k]) => k === 'ReadingIsPrimary')[4];
  primaries.push(primaries[0]);
  assert.equal(run('k:cd_seed_ok', duplicate), 'F');
  const collision = structuredClone(seed);
  const placement = collision.find(([k]) => k === 'RoleHasPositionInReading');
  const [a, b] = placement[4].filter(r => r[2] === 'RoleHasPositionInReading.primary');
  b[1] = a[1];
  assert.equal(run('k:cd_seed_ok', collision), 'F');
  assert.equal(run('k:cd_alts_ok', declarations), 'T');
  const malformed = structuredClone(declarations);
  const order = malformed[1][0][4][2];
  order[0] = order[1];
  assert.equal(run('k:cd_alts_ok', malformed), 'F');
  malformed[1][0][4][1] = 'UndeclaredFactType';
  assert.equal(run('k:cd_alts_ok', malformed), 'F');

  const model = run('k:cold_admit', parsed);
  assert.notEqual(model, '#');
  assert.equal(model[1].length, 54);
  assert.equal(model[2].length, 52);
  assert.equal(model[3][5].length, 1);
  const db = run('k:boot_model', model);
  assert.notEqual(db, '#');
  assert.equal(rows(db, 'FactTypeHasRole').length, 918);
  assert.equal(rows(db, 'FactTypeHasArity').length, 470);
  assert.equal(rows(db, 'RoleHasPositionInReading').length, 923);
  assert.equal(rows(db, 'RoleIsFunctional').length, 251);
  const mandatory = rows(db, 'RoleIsMandatory').flat();
  assert.equal(mandatory.length, 89);
  assert.ok(mandatory.includes('RoleHasPositionInReading.1'));
  assert.ok(mandatory.includes('ObjectTypeInstanceIsInstanceOfObjectType.1'));
  assert.deepEqual(rows(db, 'RoleHasPositionInReading')
    .filter(r => r[2] === 'RoleHasPositionInReading.alt.1')
    .sort((a,b) => Number(a[1]) - Number(b[1])).map(r => r[0]),
    ['RoleHasPositionInReading.3', 'RoleHasPositionInReading.1', 'RoleHasPositionInReading.2']);
  assert.equal(run('k:rho', [['FactTypeHasArity','RoleHasPositionInReading','3'],['member',db]]), 'T');
  assert.equal(run('k:rho', [['FactTypeHasArity','RoleHasPositionInReading','2'],['member',db]]), 'F');
});

test('a source application files members and checks evidence at the second role', () => {
  const files = sources([resolve(root, 'metamodel'), resolve(__dirname, 'fixtures/cold-turnstile.md')]);
  const db = run('k:cold_boot', files);
  assert.notEqual(db, '#');
  assert.deepEqual(rows(db, 'ObjectTypeInstanceIsCurrentlyInStatus').sort(), [
    ['gate-0', 'latched'], ['gate-1', 'halted'], ['gate-2', 'unlatched'], ['gate-3', 'latched'],
  ]);
  assert.deepEqual(rows(db, 'ObjectTypeInstanceHasPassedTransition').sort(),
    [['gate-1', 'stop turnstile'], ['gate-2', 'admit badge']]);
});
