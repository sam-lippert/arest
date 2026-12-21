// Run with node --test tools/js-runner-tests/kernel-walk.test.js.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

for (const file of ['kernel', 'kernel.forms']) load(resolve(__dirname, '../..', file));

const machines = [['Gate', 'closed', [
  ['open', 'closed', 'open', 'swipe', 2n],
  ['close', 'open', 'closed', 'shut', 1n],
]]];

test('guarded walk checks every guard before moving the second player and retains a return passage', () => {
  for (let mask = 0; mask < 64; ++mask) {
    const [needsBadge, valid, needsSwipe, extraGuard, extraRef, shut] =
      [1, 2, 4, 8, 16, 32].map(bit => Boolean(mask & bit));
    const facts = [['member', 'a', 'Gate'], ['swipe', 'badge', 'a'], ['GuardGuardsTransition', 'g', 'open']];
    if (needsBadge) facts.push(['GuardReferencesFactType', 'g', 'valid']);
    if (valid) facts.push(['valid', 'badge']);
    if (needsSwipe) facts.push(['GuardReferencesFactType', 'g', 'swipe']);
    if (extraGuard) facts.push(['GuardGuardsTransition', 'h', 'open']);
    if (extraRef) facts.push(['GuardReferencesFactType', 'h', 'valid']);
    if (shut) facts.push(['shut', 'a']);

    // g must have a reference. The swipe witnesses itself. An attached h
    // needs its own reference even when g already has a valid witness.
    const allowed = (needsBadge || needsSwipe) && (!needsBadge || valid) && (!extraGuard || (extraRef && valid));
    const expected = [];
    if (allowed) {
      expected.push(['current', 'a', shut ? 'closed' : 'open']);
      if (shut) expected.push(['passed', 'a', 'close']);
      expected.push(['passed', 'a', 'open']);
    }
    for (const rows of [facts, [...facts].reverse()]) {
      assert.deepEqual(Ev('k:walk', ['member', 'current', 'passed', machines, rows]), expected, JSON.stringify(rows));
    }
  }
});

test('one snapshot seeds, evaluates live guards, records passages and feeds the next query', () => {
  const path = (legs, out) => [legs, out, [], [], []];
  const explicit = 'StateMachineIsCurrentlyInStatus';
  const seed = path([['fresh', [1n], 'F']], [1n, ['closed']]);
  const roles = [['a', 'Gate']];
  const plan = ['member', 'current', 'passed', machines, roles, [[explicit, [seed]]], [],
    [['current', 'F'], ['forecast', 'F']], []];
  const rule = (name, legs, out) => [name, [path(legs, out)]];
  const paths = [
    rule('valid', [['credential', [1n], 'F']], [1n]),
    rule('current', [['member', [1n, ['Gate']], 'F'], ['passed', [1n, 2n], 'T']], [1n, ['closed']]),
    rule('forecast', [['current', [1n, ['open']], 'F']], [1n]),
  ];
  const design = (evidence, motion = plan) => {
    const facts = {
      member: roles, fresh: [['new']], [explicit]: [['stored', 'open']], passed: [],
      GuardGuardsTransition: [['check', 'open']], GuardReferencesFactType: [['check', 'valid']],
      swipe: [['badge', 'a']], credential: evidence, valid: [['badge']],
    };
    return [Object.entries(facts).map(([name, rows]) => [name, [], [], [], rows]),
      paths.map(([name]) => [name, 'full']), paths, motion];
  };
  const read = (d, key) => Ev('k:rho', [[key], ['rows', d]]);
  const first = design([['badge']]);
  const moved = Ev('k:boot_model', first);
  assert.deepEqual(read(moved, explicit).sort(), [['new', 'closed'], ['stored', 'open']]);
  assert.deepEqual(read(moved, 'passed'), [['a', 'open']]);
  assert.deepEqual(read(moved, 'current'), [['a', 'open']]);
  assert.deepEqual(read(moved, 'forecast'), [['a']]);
  assert.deepEqual(first, design([['badge']]));
  const withdrawn = Ev('k:boot_model', design([]));
  assert.deepEqual(read(withdrawn, 'passed'), []);
  assert.deepEqual(read(withdrawn, 'current'), [['a', 'closed']]);
  assert.deepEqual(read(withdrawn, 'forecast'), []);
  assert.equal(Ev('k:boot_model', design([['badge']], [...plan.slice(0, -1), ['valid']])), '#');
  assert.equal(Ev('k:boot_model', [first[0], first[1], [...paths, paths[0]], plan]), '#');
  const invalid = path([['swipe', [1n, 2n], 'F']], [3n]);
  assert.equal(Ev('k:boot_model', [first[0], first[1], [['valid', [invalid]]], plan]), '#');
});
