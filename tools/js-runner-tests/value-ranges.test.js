const { test } = require('node:test');
const assert = require('node:assert/strict');
const { reader } = require('../js-runner/cold.js');

const run = reader();
function parse(...sentences) {
  const text = ['Paint Shade is a value type.', ...sentences].join('\n');
  const [x] = run('k:cold_parse', [['palette.md', text, 'palette.md']]);
  return x;
}

test('each literal gives one inclusive range at the supplied order', () => {
  for (const count of [1, 2, 7, 23]) {
    const values = Array.from({ length: count }, (_, i) => 'tone ' + i);
    const x = parse("The possible values of Paint Shade are '" + values.join("', '") + "'.");
    const first = BigInt(count + 3);
    assert.deepEqual(run('k:vr_values', x), values.map(value => ['Paint Shade', value]));
    assert.deepEqual(run('k:vr_facts', [x, first]), values.flatMap((value, i) => {
      const order = String(first + BigInt(i));
      const range = 'value.range.' + order;
      const bound = range + '.bound';
      return [
        ['ObjectTypeHasValueRange', ['Paint Shade', range]],
        ['ValueRangeHasDeclarationOrder', [range, order]],
        ['ValueRangeHasLowerBound', [range, bound]],
        ['ValueRangeHasUpperBound', [range, bound]],
        ['BoundHasLexicalValue', [bound, value]],
        ['BoundHasClusivity', [bound, 'inclusive']],
      ];
    }));
  }
});

test('agreeing lists preserve the first occurrence per noun and decode quoted literals once', () => {
  const x = parse(
    'Finish is a value type.',
    "The possible values of Paint Shade are 'λ, blue', 'O''Brien', 'λ, blue', 'a. b'.",
    "The possible values of Finish are 'λ, blue', '#', ''.",
    "The possible values of Paint Shade are 'a. b', 'O''Brien', 'λ, blue'.",
  );
  assert.deepEqual(run('k:vr_values', x), [
    ['Paint Shade', 'λ, blue'], ['Paint Shade', "O'Brien"], ['Paint Shade', 'a. b'],
    ['Finish', 'λ, blue'], ['Finish', '#'], ['Finish', ''],
  ]);
});

test('empty declarations, intervals and contradictory lists cannot yield a partial population', () => {
  for (const bad of ["'red' to 'violet'", "'red'..'violet'", "'red',", '1, 2', '', "'red', 'green'"]) {
    const x = parse("The possible values of Paint Shade are 'red', 'violet'.",
                    'The possible values of Paint Shade are ' + bad + '.');
    assert.equal(run('k:vr_values', x), '#', bad);
    assert.equal(run('k:vr_facts', [x, 1n]), '#', bad);
  }
  assert.equal(run('k:vr_values', parse("The possible values of Unknown are 'red'.")), '#');
  assert.deepEqual(run('k:vr_facts', [parse(), 1n]), []);
});

test('every asserted role of a subtype inherits the check in primary role order', () => {
  const text = [
    'Pigment is a value type.',
    'Hue is a subtype of Pigment.',
    'Scarlet is a subtype of Hue.',
    "The possible values of Pigment are 'red', 'blue'.",
    'Paint is an entity type.',
    'Pigment is visible.',
    'Paint has Hue.',
    'Paint mixes Pigment with Scarlet.',
    'Paint changes Scarlet to Hue at Pigment.',
    'Paint has color- Pigment. *',
  ].join('\n');
  const parsed = run('k:cold_parse', [['pigment.md', text, 'pigment.md']]);
  const declarations = run('k:cold_decls', parsed);
  const roles = run('k:vr_roles', [parsed[0], declarations]);
  const expected = [
    ['PigmentIsVisible', [1n], 1n],
    ['PaintHasHue', [2n], 2n],
    ['PaintMixesPigmentWithScarlet', [2n, 3n], 3n],
    ['PaintChangesScarletToHueAtPigment', [2n, 3n, 4n], 4n],
  ];
  assert.deepEqual(roles, expected.flatMap(([name, positions, width]) =>
    positions.map(position => ['Pigment', [name, position, width]])));
  const checks = run('k:vr_checks', [parsed[0], declarations, 11n]);
  const rows = name => checks.filter(([k]) => k === name).map(([, row]) => row);
  const variables = rows('PathStepBindsVariableNumberAtPosition');
  roles.forEach(([noun, [key, position, width]], i) => {
    const path = 'path.' + (11 + i);
    assert.deepEqual(rows('RolePathHasName')[i], [path, key]);
    assert.deepEqual(rows('PathStepTestsValuesOfObjectType')[i], [path + '.step.2', noun]);
    assert.deepEqual(rows('PathStepIsNegated')[i], [path + '.step.2']);
    assert.deepEqual(variables.filter(([id]) => id === path + '.step.2'),
      [[path + '.step.2', String(position), '1']]);
    assert.equal(variables.filter(([id]) => id === path).length, Number(width));
  });
});
