// AREST's evaluator in JavaScript (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N,
// K, S, PHI and DEF below, so it runs here as it stands. An atom is a string, or a number where it is a numeral; truth is
// the atoms "T" and "F"; a sequence is an array, or a Seq where it grows or is taken apart; a store of cells is a Cells.
'use strict';
(() => {

/* ---- sequences ---- */

class Seq { // n members of b from o on, or h before t
  constructor(b, o, n, h, t) { this.b = b; this.o = o; this.n = n; this.h = h; this.t = t; }
}
const flat = s => {
  if (s instanceof Cells) { const b = Array.from(root(s), ([k, x]) => ['CELL', k, x]); return new Seq(b, 0, b.length, null, null); }
  if (s.b === null) {
    const b = new Array(s.n);
    let i = 0, x = s;
    while (x instanceof Seq && x.b === null) { b[i++] = x.h; x = x.t; }
    for (const y of items(x)) b[i++] = y;
    s.b = b; s.o = 0; s.h = s.t = null;
  }
  return s;
};
const items = x => {
  if (Array.isArray(x)) return x;
  const { b, o, n } = flat(x);
  return o === 0 && n === b.length ? b : b.slice(o, o + n);
};
const isSeq = x => typeof x === 'object';
const len = x => Array.isArray(x) ? x.length : x instanceof Seq ? x.n : root(x).size;
const at = (none, x, i) => {
  if (Array.isArray(x)) return i < x.length ? x[i] : none;
  if (i === 0 && x.b === null) return x.h;
  x = flat(x);
  return i < x.n ? x.b[x.o + num(i)] : none;
};
const tl = x => {
  if (Array.isArray(x)) return x.length <= 8 ? x.slice(1) : new Seq(x, 1, x.length - 1, null, null);
  if (x.b === null) return x.t;
  x = flat(x);
  return new Seq(x.b, x.o + 1, x.n - 1, null, null);
};
const apndl = (y, x) => {
  const n = len(x);
  return n > 8 ? new Seq(null, 0, n + 1, y, x) : [y, ...items(x)];
};
// x as the last members of an array that is made to grow, and is no sequence by itself
const growing = x => {
  x = Array.isArray(x) ? new Seq(x, 0, x.length, null, null) : flat(x);
  if (x.b.grows && x.o + x.n === x.b.length) return x;
  const b = x.b.slice(x.o, x.o + x.n);
  b.grows = true;
  return new Seq(b, 0, x.n, null, null);
};
const apndr = (x, y) => {
  if (Array.isArray(x) && x.length < 8) return [...x, y];
  x = growing(x);
  x.b.push(y);
  return new Seq(x.b, x.o, x.n + 1, null, null);
};
const cat = (x, y) => {
  const n = len(x), m = len(y);
  if (m === 0) return x;
  if (n === 0) return y;
  const more = items(y);
  if (n + m <= 8) return [...items(x), ...more];
  x = growing(x);
  for (let i = 0; i < m; i++) x.b.push(more[i]);
  return new Seq(x.b, x.o, n + m, null, null);
};
const extract = (x, i, j) => {
  const n = len(x), k = Math.min(j, n);
  if (i >= k) return [];
  if (Array.isArray(x)) return x.slice(i, k);
  x = flat(x);
  return new Seq(x.b, x.o + num(i), k - i, null, null);
};
const set = (x, i, y) => { if (i >= len(x)) return x; const b = items(x).slice(); b[i] = y; return b; };
const eq = (x, y) => {
  if (x === y) return true;
  if (!isSeq(x) || !isSeq(y)) return typeof x !== typeof y && !isSeq(x) && !isSeq(y) && String(x) === String(y);
  if (len(x) !== len(y)) return false;
  const a = items(x), b = items(y);
  return a.every((z, i) => eq(z, b[i]));
};

/* ---- stores of cells: the newest has the map, and each before it says how it differs, so a change costs the same
   however many cells there are ---- */

class Cells { constructor(m) { this.m = m; this.k = undefined; this.x = undefined; this.next = null; } }
const key = k => typeof k === 'string' && /^(?:0|[1-9][0-9]{0,14})$/.test(k) ? Number(k) : k;
/* A store of rows has an index for each set of columns that it was asked by: from the values there to the names of the rows,
   which are numbers and stand in their order. A change of a row changes it along. */
const joined = (cs, x) => { let k = ''; for (const c of cs) k += '\0' + word(isSeq(x) ? at([], x, num(c) - 1) : []); return k; };
const word = x => !isSeq(x) ? String(x) : len(x) ? '(' + items(x).map(word).join('\0') + ')' : '\x01';
const reindex = (m, k, was, now) => {
  for (const i of m.index.values()) {
    if (was !== undefined) i.of.get(joined(i.cs, was))?.delete(k);
    if (now !== undefined) { const v = joined(i.cs, now), s = i.of.get(v); if (s) s.add(k); else i.of.set(v, new Set([k])); }
  }
};
const restrict = (cs, vs, s) => {
  cs = items(cs).slice(0, len(vs));
  const m = root(s);
  if (!cs.length) return [...m].map(([k, x]) => ['CELL', k, x]);
  const want = items(vs).slice(0, cs.length).reduce((k, v) => k + '\0' + word(v), '');
  let named = true, last = 0;
  const i = m.index?.get(cs.join()) ?? (() => {
    const of = new Map();
    for (const [k, x] of m) { named &&= k > last; last = k; const v = joined(cs, x), s = of.get(v); if (s) s.add(k); else of.set(v, new Set([k])); }
    const i = { cs, of };
    if (named && s instanceof Cells) (m.index ??= new Map()).set(cs.join(), i);
    return i;
  })();
  const ks = [...i.of.get(want) ?? []];
  return (named ? ks.sort((a, b) => a - b) : ks).map(k => ['CELL', k, m.get(k)]);
};
const distinct = xs => { const was = new Set(); return items(xs).filter(x => { const w = word(x); return !was.has(w) && was.add(w); }); };
const root = s => {
  if (!(s instanceof Cells)) { const m = new Map(); for (const c of items(s)) { const k = key(at([], c, 1)); if (!m.has(k)) m.set(k, at([], c, 2)); } return m; }
  if (s.m) return s.m;
  const chain = [];
  while (!s.m) { chain.push(s); s = s.next; }
  const m = s.m;
  while (chain.length) {
    const p = chain.pop(), now = m.get(p.k);
    if (p.x === undefined) m.delete(p.k); else m.set(p.k, p.x);
    if (m.index) reindex(m, p.k, now, p.x);
    s.k = p.k; s.x = now; s.next = p; s.m = null;
    p.m = m; p.next = null; s = p;
  }
  return m;
};
const store = (s, k, x) => {
  const m = root(s), r = new Cells(m);
  k = key(k);
  if (m.index) if (m.has(k) || k === m.size + 1) reindex(m, k, m.get(k), x); else m.index = undefined;
  if (s instanceof Cells) { s.k = k; s.x = m.get(k); s.next = r; s.m = null; }
  m.set(k, x);
  return r;
};
const fetch = (none, s, k) => { const x = root(s).get(key(k)); return x === undefined ? none : x; };

/* ---- atoms: the characters of a text are those of Unicode ---- */

const num = x => typeof x === 'number' ? x : Number(x), str = x => typeof x === 'string' ? x : String(x);
const wide = /[\ud800-\udfff]/;
const chars = x => { const s = str(x); return wide.test(s) ? Array.from(s) : s.split(''); };
const code = c => str(c).codePointAt(0);
const sub = (x, i, j) => { const s = str(x); return wide.test(s) ? Array.from(s).slice(i, j).join('') : i < j ? s.slice(i, j) : ''; };
const less = (x, y) => {
  const a = str(x), b = str(y);
  if (!wide.test(a) && !wide.test(b)) return a < b;
  const c = chars(a).map(code), d = chars(b).map(code), i = c.findIndex((n, i) => n !== d[i]);
  return i < 0 ? c.length < d.length : i < d.length && c[i] < d[i];
};

/* ---- the primitives: what is given, and the functions of its own that this host has for definitions of the file ---- */

const bool = b => b ? 'T' : 'F';
const ONE = {
  id: x => x, tl, null: x => bool(isSeq(x) && len(x) === 0), atom: x => bool(!isSeq(x) || len(x) === 0), chars, text: x => items(x).join(''),
  code, char: n => String.fromCodePoint(num(n)),
  length: len, not: x => x === 'T' ? 'F' : 'T', reverse: x => items(x).slice().reverse(), size: x => { const s = str(x); return wide.test(s) ? chars(s).length : s.length; },
  codes: x => chars(x).map(code), ofcodes: x => String.fromCodePoint(...items(x).map(num)), distinct, values: x => Array.from(root(x).values()), names: x => Array.from(root(x).keys()), atomic: x => bool(!isSeq(x)),
};
const MANY = {
  apndl, eq: (x, y) => bool(eq(x, y)), apply: (f, x) => apply(f, x),
  '+': (x, y) => num(x) + num(y), '*': (x, y) => x * y, monus: (x, y) => Math.max(x - y, 0), '/': (x, y) => num(y) === 0 ? 0 : Math.floor(x / y),
  mod: (x, y) => num(y) === 0 ? x : x % y, lt: (x, y) => bool(num(x) < num(y)), less: (x, y) => bool(less(x, y)),
  apndr, cat, at, extract, set, implode: (sep, x) => items(x).join(str(sep)), sub, split: (x, sep) => str(x).split(str(sep)),
  fetch, has: (s, k) => bool(root(s).has(key(k))), store, restrict, distl: (y, x) => items(x).map(z => [y, z]),
};
const registered = {}; // what a host registers: a function of its operand, or of the parts of it

/* ---- the shared file ---- */

const defs = new Map();
const A = s => s, N = n => n, PHI = () => [], K = x => ['CONST', x], S = (...v) => v, DEF = (n, x) => { defs.set(n, x); };

/* ---- the forms, as functions of functions ---- */

// What a definition ends in is applied after it and not within it, so a loop of definitions needs no stack.
const LAST = {};
let next, operand;
const whole = body => x => { let r = body(x); while (r === LAST) r = next(operand); return r; };
const FORM = {
  CONST: ([, k]) => () => k,
  COMP: ([, ...fs], last) => {
    const f = fs.length ? rho(fs[0], last) : ONE.id, gs = fs.slice(1).map(g => rho(g)).reverse(), [g] = gs;
    return gs.length === 1 ? x => f(g(x)) : x => { for (const g of gs) x = g(x); return f(x); };
  },
  CONS: ([, ...fs]) => {
    const [f, g, h, i] = fs = fs.map(f => rho(f));
    return [() => [], x => [f(x)], x => [f(x), g(x)], x => [f(x), g(x), h(x)], x => [f(x), g(x), h(x), i(x)]][fs.length] ?? (x => fs.map(f => f(x)));
  },
  COND: ([, p, f, g], last) => { p = rho(p); f = rho(f, last); g = rho(g, last); return x => p(x) === 'T' ? f(x) : g(x); },
  ALPHA: ([, f]) => { f = rho(f); return x => items(x).map(z => f(z)); },
  INSERT: ([, f]) => { f = rho(f); return x => { const b = items(x); let y = b[b.length - 1]; for (let i = b.length - 2; i >= 0; i--) y = f([b[i], y]); return y; }; },
  // these two are defined in the file, as `= let` and `= pap`
  let: ([, e, f], last) => { e = rho(e); f = rho(f, last); return x => f(new Seq(null, 0, len(x) + 1, e(x), x)); },
  pap: ([, f, ...v]) => { f = rho(f); return x => f([...v, ...items(x)]); },
};
const select = i => x => {
  let j = i;
  while (x instanceof Seq && x.b === null) { if (j === 0) return x.h; j--; x = x.t; }
  return at([], x, j);
};
const spread = f => [f, x => f(at([], x, 0)), x => f(at([], x, 0), at([], x, 1)), x => f(at([], x, 0), at([], x, 1), at([], x, 2)), x => f(...items(x))][f.length];
// a definition by its name, made when it is first applied: as it is applied, and as what another ends in
const functions = new Map();
const named = n => {
  let f = functions.get(n);
  if (!f) {
    let body = x => (body = rho(defs.get(n), true))(x);
    const start = x => body(x);
    functions.set(n, f = [whole(start), x => { next = start; operand = x; return LAST; }]);
  }
  return f;
};
const own = (table, n) => Object.hasOwn(table, n) ? table[n] : undefined;
// the function that an object stands for (13.3.2), and with `last` one that may leave what it ends in to be applied
const rho = (o, last) => {
  if (typeof o === 'number') return select(o - 1);
  if (typeof o === 'string') {
    const f = own(ONE, o), g = own(MANY, o), h = own(registered, o);
    if (f) return f;
    if (g || h) return h?.length === 1 ? h : spread(g ?? h);
    const n = defs.has(o) ? o : '= ' + o;
    if (defs.has(n)) return named(n)[last ? 1 : 0];
    throw new Error('nothing is defined as ' + o);
  }
  const v = items(o), form = isSeq(v[0]) ? undefined : own(FORM, v[0]);
  return form ? form(v, last) : (f => x => f([o, x]))(rho(v[0]));
};
const apply = (f, x) => rho(f)(x);

const FP = { A, N, K, S, PHI, DEF, defs, apply, items, registered };
if (typeof module === 'object') module.exports = FP; else globalThis.FP = FP;
})();
