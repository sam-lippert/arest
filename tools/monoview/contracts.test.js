// Run with node --test tools/monoview/contracts.test.js from the repository root, after lake build readings-census in
// tools/lean-host and the Java host is compiled (tools/java-runner/README.md). The readings are compiled as an app, and
// the JavaScript host answers what the tests ask of it.
const { test, before } = require('node:test');
const assert = require('node:assert/strict');
const { execFileSync } = require('node:child_process');
const { delimiter, join, resolve } = require('node:path');
const { cpSync, readFileSync, rmSync, writeFileSync } = require('node:fs');
const { Ev: run } = require('../js-runner/arest.js');
const host = require('../js-runner/host.js');
const { facts, prepare } = require('../js-runner/layout.js');

const ROOT = resolve(__dirname, '../..');
const built = resolve(ROOT, 'tools/lean-host/.lake/build');
let db;
before(() => {
  // made anew by each run: the host holds its store open until the process ends
  const place = join(built, 'contracts');
  rmSync(place, { recursive: true, force: true });
  const app = join(place, 'app'), store = join(place, 'store');
  cpSync(resolve(__dirname, 'readings'), app, { recursive: true });
  cpSync(resolve(__dirname, 'field.md'), join(app, 'field.md'));
  writeFileSync(join(app, 'package.json'), '{ "name": "contracts" }');
  const env = Object.fromEntries(Object.entries(process.env).filter(([name]) => !/^(AREST|CENSUS)_/.test(name)));
  const jars = ['java-runner', 'lib/sqlite-jdbc.jar', 'lib/slf4j-api.jar'].map(p => resolve(ROOT, 'tools', p));
  execFileSync('java', ['-Xss512m', '-cp', jars.join(delimiter), 'Compile', app, store], { maxBuffer: 2 ** 28, stdio: 'pipe',
    env: { ...env, AREST_BASE: resolve(ROOT, 'lambda/base'), CENSUS_METAMODEL: resolve(ROOT, 'metamodel'),
      AREST_CENSUS: resolve(built, 'bin', process.platform === 'win32' ? 'readings-census.exe' : 'readings-census') } });
  host.boot(store);
  db = facts(rows);
});
function rows(name) {
  const result = host.invoke('verb:query', '', [name]);
  assert.ok(Array.isArray(result) && result[0] !== 'refused', name);
  return result;
}

test('every exported declaration survives ingestion, including overloads, argument order and flags', () => {
  // Independently render the typed rows back to the audited reference sentences.
  const templates = {
    SurfaceContractHasContractOrigin: "Surface Contract @ has Contract Origin @",
    SurfaceContractHasContractForm: "Surface Contract @ has Contract Form @",
    SurfaceContractExtendsSurfaceContract: "Surface Contract @ extends Surface Contract @",
    SurfaceContractReferencesExternalSignatureType: "Surface Contract @ references external Signature Type @",
    SurfaceContractDeclaresContractMember: "Surface Contract @ declares Contract Member @",
    ContractMemberHasMemberName: "Contract Member @ has Member Name @",
    ContractMemberHasMemberForm: "Contract Member @ has Member Form @",
    ContractMemberHasSignatureType: "Contract Member @ has Signature Type @",
    ContractMemberIsReadable: "Contract Member @ is readable",
    ContractMemberIsWritable: "Contract Member @ is writable",
    ContractMemberIsObsolete: "Contract Member @ is obsolete",
    ContractMemberRequiresNativeSupport: "Contract Member @ requires native support",
    ContractMemberTakesMemberArgumentAtPosition: "Contract Member @ takes Member Argument @ at Position @",
    MemberArgumentHasArgumentName: "Member Argument @ has Argument Name @",
    MemberArgumentHasArgumentMode: "Member Argument @ has Argument Mode @",
    MemberArgumentHasSignatureType: "Member Argument @ has Signature Type @",
    SurfaceContractPermitsContractOption: "Surface Contract @ permits Contract Option @",
    ContractOptionHasOptionCode: "Contract Option @ has Option Code @",
    SurfaceContractPermitsCombinedOptions: "Surface Contract @ permits combined options",
  };
  const expected = readFileSync(resolve(__dirname, 'readings/interfaces.md'), 'utf8')
    .split(/\r?\n/).filter(line => line && !/^(#|<!--)/.test(line));
  const actual = Object.entries(templates).flatMap(([relation, pattern]) =>
    rows(relation).map(row => {
      let i = 0;
      const text = pattern.replaceAll('@', () => "'" + row[i++] + "'");
      assert.equal(i, row.length, relation);
      return text + '.';
    }));
  assert.deepEqual(actual.sort(), expected.sort());
  const origin = new Map(rows('SurfaceContractHasContractOrigin'));
  const interfaces = rows('SurfaceContractHasContractForm').filter(([, form]) => form === 'interface');
  const mv = new Set(interfaces.filter(([id]) => origin.get(id) === 'MonoView').map(([id]) => id));
  assert.equal(mv.size, 51);
  assert.equal(interfaces.length, 70);
  const form = new Map(rows('ContractMemberHasMemberForm'));
  const declared = rows('SurfaceContractDeclaresContractMember').filter(([owner]) => mv.has(owner));
  const count = kind => declared.filter(([, m]) => form.get(m) === kind).length;
  assert.deepEqual(['property', 'event', 'method'].map(count), [213, 37, 52]);
  const writes = new Set(rows('ContractMemberIsWritable').flat());
  assert.ok(writes.has('iFactr.UI.Thickness.Left'));
  assert.ok(writes.has('iFactr.UI.SubmissionEventArgs.Cancel'));
  for (const field of ['Column.ActualWidth', 'Row.ActualHeight', 'ValidationEventArgs.SubmitKey']) {
    assert.ok(form.has('iFactr.UI.' + field));
    assert.ok(!writes.has('iFactr.UI.' + field));
  }
});

test('the derivation recovers all inherited members, including the two different grids', () => {
  const seen = new Map(rows('SurfaceContractHasContractForm').map(([owner]) => [owner, new Set()]));
  const edges = rows('SurfaceContractExtendsSurfaceContract');
  for (const [owner, member] of rows('SurfaceContractDeclaresContractMember')) seen.get(owner).add(member);
  for (let changed = true; changed;) {
    changed = false;
    for (const [owner, parent] of edges) for (const m of seen.get(parent)) {
      if (!seen.get(owner).has(m)) { seen.get(owner).add(m); changed = true; }
    }
  }
  const expected = [...seen].flatMap(([owner, members]) => [...members].map(m => [owner, m]));
  const actual = rows('SurfaceContractExposesContractMember');
  assert.deepEqual(actual.map(r => JSON.stringify(r)).sort(), expected.map(r => JSON.stringify(r)).sort());
  assert.equal(actual.length, 1081);
  assert.ok(seen.get('iFactr.UI.IListView<T>').has('MonoCross.Navigation.IMXView<T>.Model'));
  assert.ok(seen.get('iFactr.UI.Controls.IGrid').has('iFactr.UI.Controls.IElement.Measure(Size)'));
  assert.ok(!seen.get('iFactr.UI.IGrid').has('iFactr.UI.Controls.IElement.Measure(Size)'));
  assert.ok(seen.get('iFactr.UI.IGridCell').has('iFactr.UI.IGridBase.Padding'));
});

test('each declared widget has an interface, a row type and a registered definition', () => {
  const forms = new Map(rows('SurfaceContractHasContractForm'));
  const paired = rows('SurfaceContractIsPairedThroughFunction');
  const origins = new Map(rows('FunctionHasDefinitionOrigin'));
  const widgets = rows('FunctionAcceptsTypeExpression').filter(([key, type]) =>
    key.startsWith('render:') && ['placed-row', 'property-row'].includes(type));
  assert.equal(paired.length, 21);
  assert.deepEqual(paired.map(([, key]) => key).sort(), widgets.map(([key]) => key).sort());
  for (const [owner, key] of paired) {
    assert.equal(forms.get(owner), 'interface');
    assert.equal(origins.get(key), 'registered');
    assert.equal('render:' + owner.split('.').at(-1).slice(1).toLowerCase(), key);
  }
});

test('independent selection affordances and handler precedence', () => {
  const flags = name => rows(name).map(([option]) => option.split('.').at(-1)).sort();
  assert.deepEqual(flags('ContractOptionRequestsAnIndicator'), ['Default', 'IndicatorOnly']);
  assert.deepEqual(flags('ContractOptionRequestsAHighlight'), ['Default', 'HighlightOnly']);
  assert.deepEqual(rows('SelectionRequestConsultsContractMember').sort(), [
    ['accessory', 'iFactr.UI.IGridCell.AccessoryLink'], ['tap', 'iFactr.UI.IGridCell.NavigationLink'],
  ]);
});

test('an instructor can move a field without changing its identity, visibility or declared widget', () => {
  const project = (name, measures = [['editor', 36n]]) => run('layout:axis', [name, 160n, measures, db]);
  const children = new Map(rows('LayoutChildImplementsSurfaceContract'));
  assert.equal(children.get('enabled'), 'iFactr.UI.Controls.ISwitch');
  for (const [axis, sizes, start, title] of [
    ['leading', [36n, 124n], 0n, 36n], ['trailing', [124n, 36n], 124n, 0n],
  ]) {
    const answer = project(axis);
    assert.deepEqual(answer, [sizes, [
      ['enabled', start, 36n, 'T'], ['hint', 0n, 0n, 'F'],
      ['title', title, 124n, 'T'], ['validation', 0n, 160n, 'F'],
    ]]);
    assert.deepEqual(project(axis, [['editor', 60n]])[1][0].slice(2), [60n, 'T']);
    assert.deepEqual(project(axis), answer);
  }
  assert.equal(project('missing'), '#');
  assert.equal(project('leading', []), '#');
  assert.equal(project('leading', [['editor', 2n], ['editor', 3n]]), '#');
});

test('ambiguous positions, invalid spans and overflowing source quantities are refused', () => {
  const plan = run('layout:ax_load', ['leading', 160n, [['editor', 36n]], db]);
  const check = change => {
    const altered = structuredClone(plan);
    change(altered);
    assert.equal(run('layout:ax_place', run('layout:ax_size', altered)), '#');
  };
  check(([, tracks]) => { tracks[1][0] = 1n; });
  check(([, tracks]) => { tracks[1][1] = tracks[0][1]; });
  check(([, , , placements]) => { placements[0][2] = 3n; });
  check(([, , , placements]) => { placements[0][1] = 0n; });
  check(([, , , , options]) => { options[0][0][1] = ['iFactr.UI.SelectionStyle.Default']; });
  for (const text of ['9223372036854775808', '-1', '2px', '']) {
    assert.equal(run('layout:ax_amount', text), '#');
  }
  for (const held of [-1n, ['decimal', 125n, 1n]]) assert.equal(run('layout:ax_amount', held), '#');
  assert.deepEqual(['36', 36n, '0', 0n].map(v => run('layout:ax_amount', v)), [36n, 36n, 0n, 0n]);
});

test('the authored grids drive both passes, including an auto row that grows after wrapping', async () => {
  assert.deepEqual(rows('LayoutChildCanBeMeasured').flat().sort(), ['enabled', 'hint', 'title', 'validation']);
  const options = { width: 176n, height: 100n, rowCapacity: 3n };
  const leading = prepare(db, 'before');
  const trailing = prepare(db, 'after');
  assert.deepEqual(leading.bindings, trailing.bindings);
  assert.deepEqual(leading.missing(['render:label', 'render:switch']), []);
  assert.deepEqual(leading.missing(['render:label']), [
    ['enabled', 'iFactr.UI.Controls.ISwitch', ['render:switch']],
  ]);
  const layout = async instruction => {
    const requests = [];
    const result = await instruction.arrange(options, (id, w, h) => {
      requests.push([id, w, h]);
      if (id === 'enabled') return [36n, 28n];
      if (id === 'validation') return [100n, 16n];
      assert.equal(id, 'title');
      return w < 124n ? [w, 40n] : [124n, 18n];
    });
    assert.deepEqual(requests, [
      ['enabled', 152n, 100n], ['title', 160n, 100n], ['validation', 160n, 100n],
      ['enabled', 36n, 28n], ['title', 116n, 'unbounded'], ['validation', 160n, 'unbounded'],
    ]);
    return result;
  };
  const first = await layout(leading);
  assert.deepEqual(first, {
    columns: [44n, 116n], rows: [40n, 16n, 0n],
    frames: [
      ['enabled', 12n, 6n, 36n, 28n, 'Visible'], ['title', 52n, 0n, 116n, 40n, 'Visible'],
      ['validation', 8n, 40n, 160n, 16n, 'Hidden'], ['hint', 8n, 56n, 0n, 0n, 'Collapsed'],
    ],
  });
  const second = await layout(trailing);
  assert.deepEqual(second.columns, [116n, 44n]);
  assert.deepEqual(second.frames.map(([id, x]) => [id, x]), [
    ['enabled', 128n], ['title', 8n], ['validation', 8n], ['hint', 8n],
  ]);
  const narrow = await leading.arrange({ ...options, width: 86n }, (id, w) =>
    id === 'enabled' ? [20n, 10n] : [w, 25n]);
  assert.deepEqual(narrow.columns, [28n, 42n]);
  assert.deepEqual(await layout(leading), first);
  await assert.rejects(leading.arrange({ ...options, rowCapacity: 2n }, assert.fail), /limits/);
  assert.throws(() => prepare(db, 'unknown'), /design/);
});
