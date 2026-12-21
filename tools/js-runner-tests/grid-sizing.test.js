// Optional cross-check after lake build LambdaHost.Core.GridSizing.
// Lean is used only by this development test. The JS target still loads
// the deployed lambda files directly, with no compiler or proof runtime.
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { existsSync } = require('node:fs');
const { execFileSync } = require('node:child_process');
const { resolve } = require('node:path');
const { load, Ev } = require('../js-runner/arest.js');

const lean = resolve(__dirname, '../lean-host');
const moduleBuilt = existsSync(resolve(lean, '.lake/build/lib/lean/LambdaHost/Core/GridSizing.olean'));
const zero = [0, 0, 0, 0];
const auto = ['Auto', 0], star = ['Star', 1], fixed = n => ['Absolute', n];
const child = (key, opts = {}) => ({
  key, row: -1, col: -1, rows: 1, cols: 1, margin: zero, label: false, visibility: 'Visible',
  x: 'Left', y: 'Top', first: [12, 8], last: [12, 8], ...opts
});
const plan = (columns, rows, children, opts = {}) => ({
  columns, rows, children, width: 100, height: 60, padding: zero, capacity: 16, ...opts
});
const cases = [
  plan([], [], []),
  plan([], [], [child('a'), child('b')]),
  plan([star, fixed(12)], [auto, star], [
    child('heading', { row: 0, col: 0, label: true, x: 'Center', y: 'Stretch', margin: [4, 1, 3, 2], first: [80, 13], last: [60, 28] }),
    child('hint', { row: 1, col: 1, visibility: 'Collapsed', x: 'Right', y: 'Center', margin: [2, 1, 1, 1] })
  ], { width: 104, height: 66, padding: [4, 6, 0, 0] }),
  plan([fixed(20), auto, star, fixed(10)], [fixed(12), auto], [
    child('header', { row: 0, col: 0, cols: 3, margin: [3, 0, 2, 0], first: [85, 12], last: [85, 12] }),
    child('editor', { row: 1, col: 1, visibility: 'Hidden', first: [30, 40], last: [15, 18] }),
    child('fixed', { row: 0, col: 3, x: 'Right', y: 'Bottom', last: [4, 9] })
  ]),
  plan([auto, star], [auto], [
    child('a', { row: 0, col: 0, margin: [1, 0, 2, 0], first: [70, 21], last: [10, 21] }),
    child('b', { row: 0, col: 0, margin: [2, 3, 9, 4], first: [12, 14], last: [12, 14] })
  ]),
  plan([fixed(10)], [fixed(12)], [child('x', { margin: [12, 4, 3, 1], last: [22, 2] })]),
  plan([auto], [auto], [child('first', { row: 0 }), child('late', { row: 0, col: 0, rows: 4 })]),
  plan([auto], [auto], [child('x'), child('y')], { capacity: 1 }),
  plan([auto], [auto], [child('duplicate'), child('duplicate')]),
  plan([fixed(101)], [auto], []),
  plan([auto], [auto], [child('overflow', { margin: [1, 0, 0, 0], first: [(1n << 63n) - 1n, 1] })])
];
for (const width of [1, 7, 42, 279]) {
  for (const visibility of ['Visible', 'Hidden', 'Collapsed']) {
    cases.push(plan([['Star', 2], auto, star], [auto, star], [
      child('auto', { visibility, cols: 2, label: true, x: 'Stretch', y: 'Center' }),
      child('fixed', { col: 1, x: 'Right', margin: [2, 4, 0, 6], first: [21, 10], last: [8, 23] }),
      child('float', { row: 1, col: 1, rows: 3, cols: 2, x: 'Center', y: 'Bottom' })
    ], { width }));
  }
}

function executable(p) {
  const tracks = ts => ts.map(([k, n]) => [k, BigInt(n)]);
  const children = p.children.map(c => [c.key, ...[c.row, c.col, c.rows, c.cols].map(BigInt),
    c.visibility, c.margin.map(BigInt), c.x, c.y, c.label ? 'Label' : 'Element']);
  const first = Ev('k:grid_measure', [BigInt(p.capacity), [BigInt(p.width), BigInt(p.height),
    p.padding.map(BigInt), tracks(p.columns), tracks(p.rows), children]]);
  if (first === '#') return null;
  const reply = (state, pass) => Ev('k:grid_reply', [state, state[1].map(q => [
    q, p.children.find(c => c.key === q[0])[pass].map(BigInt)
  ]).reverse()]);
  const last = reply(first, 'first');
  if (last === '#') return null;
  const placed = reply(last, 'last');
  if (placed === '#') return null;
  assert.equal(placed[0], 'placed');
  const requests = qs => qs.map(([k, w, h]) => [k, Number(w), h === 'unbounded' ? null : Number(h)]);
  return [requests(first[1]), requests(last[1]), ...placed[1].map(sizes => sizes.map(Number)),
    placed[2].map(([k, x, y, w, h, v]) => [k, ...[x, y, w, h].map(Number), v === 'Visible'])];
}

// Marshal the same inputs, never the executable answers, into Lean.
const alignment = { Left: 'leading', Top: 'leading', Bottom: 'trailing', Right: 'trailing', Center: 'center', Stretch: 'stretch' };
const tracks = ts => '[' + ts.map(([k, n]) => '.' + k.toLowerCase() + ' ' + n).join(',') + ']';
const option = n => n < 0 ? 'none' : 'some ' + n;
const key = c => JSON.stringify(c.key);
function term(p) {
  const [l, t, r, b] = p.padding;
  const inputs = p.children.map(c => '⟨' + [key(c), option(c.row), option(c.col), c.rows, c.cols].join(',') + '⟩');
  const templates = p.children.map(c => {
    const [l, t, r, b] = c.margin;
    return '(' + key(c) + ',⟨' + key(c) + ',⟨⟨0,1⟩,' + l + ',' + r + ',.' + alignment[c.x] +
      '⟩,⟨⟨0,1⟩,' + t + ',' + b + ',.' + alignment[c.y] + '⟩,.' + c.visibility.toLowerCase() + ',' + c.label + '⟩)';
  });
  const sizes = pass => p.children.map(c => '(' + key(c) + ',⟨' + c[pass].join(',') + '⟩)');
  return 'probe ⟨' + [p.width, l, r, tracks(p.columns)].join(',') + '⟩ ⟨' +
    [p.height, t, b, tracks(p.rows)].join(',') + '⟩ ' + p.capacity +
    ' [' + inputs + '] [' + templates + '] [' + sizes('first') + '] [' + sizes('last') + ']';
}

const program = `
import LambdaHost.Core.GridSizing
open Lean Core.GridSizing Core.GridArrangement Core.GridProtocol
def asks (qs : List Query) := toJson (qs.map fun (k,q) =>
  Json.arr #[toJson k, toJson q.width, toJson q.height])
def rect (f : Frame) := Json.arr #[toJson f.key, toJson f.box.x, toJson f.box.y,
  toJson f.box.width, toJson f.box.height, toJson f.paint]
def probe (x y : AxisPlan) (n : Nat) (xs : List Core.AutoPlacement.Input)
    (cs : List (String × Child)) (first last : List (String × Size)) : Option Json := do
  let base : Child := ⟨"",⟨⟨0,1⟩,0,0,.leading⟩,⟨⟨0,1⟩,0,0,.leading⟩,.visible,false⟩
  let p ← prepare x y n xs (fun i => (cs.lookup i.key).getD base)
  if ¬p.ready then none else
    let aq := batch p.children (desired p)
    let a := answer aq (fun k _ => (first.lookup k).getD ⟨0,0⟩)
    let g ← allocatePass p (desired p) a
    let bq := questions g p.children
    let b := answer bq (fun k _ => (last.lookup k).getD ⟨0,0⟩)
    let h ← allocatePass p (finalPass g) b
    let fs ← layout p a b
    return Json.arr #[asks aq, asks bq, toJson h.columns.sizes, toJson h.rows.sizes, toJson (fs.map rect)]
`;

test('Lean and executable lambda agree on requests, both axes, frame order, painting and refusals', {
  skip: !moduleBuilt && 'Build LambdaHost.Core.GridSizing first to enable the Lean comparison'
}, () => {
  for (const file of ['arest', 'kernel', 'kernel.layout', 'kernel.placement', 'kernel.measure']) {
    load(resolve(__dirname, '../..', file));
  }
  const input = program + cases.map(p => '#eval IO.println (toJson (' + term(p) + ')).compress').join('\n');
  const text = execFileSync('lake', ['env', 'lean', '--stdin'], { cwd: lean, input, encoding: 'utf8' });
  const observations = text.trim().split(/\r?\n/).map(line => JSON.parse(line));
  assert.equal(observations.length, cases.length);
  for (const [i, p] of cases.entries()) assert.deepEqual(executable(p), observations[i], 'case ' + i);
});
