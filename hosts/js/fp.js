// AREST's evaluator in JavaScript (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N,
// K, S, PHI and DEF below, so it runs here as it stands. An atom is a string or a number, truth is the atoms "T" and "F",
// a sequence is an array, or a Seq where it grows or is taken apart, and a store of cells is a Cells.
//
// A definition is made a function of this language the first time it is applied. Its forms are applied to the names of its
// arguments in place of their values, and what comes of that is the function's text: `COMP` puts one after the other,
// `CONS` keeps the parts apart, a selector takes its part, and only what a primitive has to do is left to be done.
'use strict';
(() => {

/* ---- objects ---- */

class Seq { // n members of b from o on, or h before t
  constructor(b, o, n, h, t) { this.b = b; this.o = o; this.n = n; this.h = h; this.t = t; }
}
const flat = s => {
  if (s.b === null) {
    const b = new Array(s.n);
    let i = 0, x = s;
    while (x instanceof Seq && x.b === null) { b[i++] = x.h; x = x.t; }
    if (x instanceof Seq) for (let j = 0; j < x.n; j++) b[i++] = x.b[x.o + j]; else for (let j = 0; j < x.length; j++) b[i++] = x[j];
    s.b = b; s.o = 0; s.h = s.t = null;
  }
  return s;
};
const items = x => Array.isArray(x) ? x : (flat(x), x.o === 0 && x.n === x.b.length ? x.b : x.b.slice(x.o, x.o + x.n));
const isSeq = x => Array.isArray(x) || x instanceof Seq;
const atom = x => !isSeq(x) || len(x) === 0;
const sel = (x, i) => Array.isArray(x) ? x[i] : i === 0 && x.b === null ? x.h : flat(x).b[x.o + i];
const len = x => Array.isArray(x) ? x.length : x.n;
const at = (none, x, i) => i < len(x) ? sel(x, i) : none;
const tl = x => {
  if (Array.isArray(x)) return x.length <= 8 ? x.slice(1) : new Seq(x, 1, x.length - 1, null, null);
  return x.b === null ? x.t : new Seq(x.b, x.o + 1, x.n - 1, null, null);
};
const apndl = (y, x) => {
  const n = len(x);
  if (n > 8) return new Seq(null, 0, n + 1, y, x);
  const r = [y];
  for (let i = 0; i < n; i++) r.push(sel(x, i));
  return r;
};
const apndr = (x, y) => {
  if (Array.isArray(x)) {
    const b = x.slice();
    b.push(y);
    return b.length <= 8 ? b : new Seq(b, 0, b.length, null, null);
  }
  flat(x);
  const b = x.o + x.n === x.b.length ? x.b : x.b.slice(x.o, x.o + x.n), o = b === x.b ? x.o : 0;
  b.push(y);
  return new Seq(b, o, x.n + 1, null, null);
};
const cat = (x, y) => {
  const n = len(x), m = len(y);
  if (m === 0) return x;
  if (n === 0) return y;
  if (x instanceof Seq && flat(x).o + n === x.b.length) {
    const b = x.b;
    for (let i = 0; i < m; i++) b.push(sel(y, i));
    return new Seq(b, x.o, n + m, null, null);
  }
  const b = items(x).concat(items(y));
  return b.length <= 8 ? b : new Seq(b, 0, b.length, null, null);
};
const extract = (x, i, j) => {
  const n = len(x), k = j < n ? j : n;
  return i >= k ? [] : i === 0 && k === n ? x : Array.isArray(x) ? x.slice(i, k) : new Seq(flat(x).b, x.o + i, k - i, null, null);
};
const set = (x, i, y) => { if (i >= len(x)) return x; const b = items(x).slice(); b[i] = y; return b; };
const eq = (x, y) => {
  if (x === y) return true;
  if (!isSeq(x) || !isSeq(y) || len(x) !== len(y)) return false;
  for (let i = 0; i < len(x); i++) if (!eq(sel(x, i), sel(y, i))) return false;
  return true;
};

// A store of cells. The newest one has the map, and each before it says how it differs, so a change costs the same
// however many cells there are.
class Cells { constructor(m) { this.m = m; this.k = undefined; this.x = undefined; this.next = null; } }
const root = s => {
  if (s.m) return s.m;
  const chain = [];
  while (!s.m) { chain.push(s); s = s.next; }
  let m = s.m;
  while (chain.length) {
    const p = chain.pop(), now = m.get(p.k);
    if (p.x === undefined) m.delete(p.k); else m.set(p.k, p.x);
    s.k = p.k; s.x = now; s.next = p; s.m = null;
    p.m = m; p.next = null; s = p;
  }
  return m;
};
const store = (s, k, x) => {
  const m = root(s);
  if (m.size === 0) return new Cells(new Map().set(k, x)); // the empty store stands at many beginnings
  const r = new Cells(m);
  s.k = k; s.x = m.get(k); s.next = r; s.m = null;
  m.set(k, x);
  return r;
};
const fetch = (none, s, k) => { const x = root(s).get(k); return x === undefined ? none : x; };
const has = (s, k) => root(s).has(k);
const remove = (s, k) => { const m = new Map(root(s)); m.delete(k); return new Cells(m); };
const values = s => Array.from(root(s).values());

/* ---- texts: their characters are those of Unicode ---- */

const wide = /[\ud800-\udfff]/;
const size = s => { if (!wide.test(s)) return s.length; let n = 0; for (const _ of s) n++; return n; };
const codes = s => {
  if (wide.test(s)) return Array.from(s, c => c.codePointAt(0));
  const r = new Array(s.length);
  for (let i = 0; i < s.length; i++) r[i] = s.charCodeAt(i);
  return r;
};
const ofcodes = cs => {
  const b = items(cs);
  let s = '';
  for (let i = 0; i < b.length; i++) s += String.fromCodePoint(b[i]);
  return s;
};
const sub = (s, i, j) => wide.test(s) ? Array.from(s).slice(i, j).join('') : i < j ? s.substring(i, j) : '';
const split = (s, sep) => s.split(sep);
const implode = (sep, xs) => items(xs).join(sep);
const utf8 = new TextEncoder(), of8 = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });
const bytes = s => Array.from(utf8.encode(s));
const ofbytes = bs => { try { return of8.decode(Uint8Array.from(items(bs))); } catch { return ''; } };
const less = (x, y) => {
  if (typeof x === 'number' || !(wide.test(x) || wide.test(y))) return x < y;
  const a = codes(x), b = codes(y);
  for (let i = 0; i < a.length && i < b.length; i++) if (a[i] !== b[i]) return a[i] < b[i];
  return a.length < b.length;
};

/* ---- the shared file ---- */

const defs = new Map();
const A = s => s, N = n => n, PHI = () => [], K = x => ['CONST', x], S = (...v) => v, DEF = (n, x) => { defs.set(n, x); };

/* ---- functions made of definitions ---- */

// What stands for a value: { c } is a text of this language that gives it, { b } one that gives true or false, { k } a
// constant, { s } a sequence of such.
const seqOf = s => ({ s }), truth = k => k === 'T' || k === 'F';
const known = k => Array.isArray(k) ? seqOf(k.map(known)) : { k };
const text = v => v.c !== undefined ? v.c : v.b !== undefined ? `(${v.b}?"T":"F")` : v.k !== undefined ? JSON.stringify(v.k) : `[${v.s.map(text).join(',')}]`;
const test = v => v.b !== undefined ? v.b : v.k !== undefined ? String(v.k === 'T') : `${text(v)}==="T"`;
const isNumber = v => v.n || typeof v.k === 'number';

class Writer { // the statements of one function
  constructor(home) { this.home = home; this.out = []; }
  name() { return 'v' + ++this.home.count; }
  hold(code, more) { const c = this.name(); this.out.push(`const ${c}=${code};`); return { c, ...more }; }
  truth(code) { const b = this.name(); this.out.push(`const ${b}=${code};`); return { b }; }
  inner() { return new Writer(this.home); }
}

const part = (v, i, w) => {
  if (v.s) return i < v.s.length ? v.s[i] : known([]);
  if (v.k !== undefined) return known([]);
  return w.hold(`sel(${v.c},${i})`);
};
const call1 = (f, more) => (w, a) => w.hold(`${f}(${text(a)})`, more);
const call = (f, more) => (w, ...a) => w.hold(`${f}(${a.map(text).join(',')})`, more);
const number = { n: true };
const compared = op => (w, a, b) => isNumber(a) || isNumber(b) ? w.truth(`${text(a)}${op}${text(b)}`)
  : op === '<' ? w.truth(`less(${text(a)},${text(b)})`) : w.truth(`!less(${text(b)},${text(a)})`);
// The primitives: how each is written, of its operand or of the parts of it.
const ONE = {
  id: (w, a) => a,
  length: (w, a) => a.s ? { k: a.s.length } : w.hold(`len(${text(a)})`, number),
  null: (w, a) => a.s ? { k: a.s.length ? 'F' : 'T' } : w.truth(`len(${text(a)})===0`),
  atom: (w, a) => w.truth(`atom(${text(a)})`),
  not: (w, a) => ({ b: `!(${test(a)})` }),
  tl: (w, a) => a.s ? seqOf(a.s.slice(1)) : call1('tl')(w, a),
  reverse: (w, a) => a.s ? seqOf(a.s.slice().reverse()) : w.hold(`items(${text(a)}).slice().reverse()`),
  size: call1('size', number), codes: call1('codes'), ofcodes: call1('ofcodes'), bytes: call1('bytes'), ofbytes: call1('ofbytes'),
  cells: w => w.hold('new Cells(new Map())'), values: call1('values'),
};
const MANY = {
  '+': (w, a, b) => w.hold(`${text(a)}+${text(b)}`, number), '*': (w, a, b) => w.hold(`${text(a)}*${text(b)}`, number),
  monus: (w, a, b) => w.hold(`${text(a)}>${text(b)}?${text(a)}-${text(b)}:0`, number),
  '/': (w, a, b) => w.hold(`${text(b)}===0?0:Math.floor(${text(a)}/${text(b)})`, number),
  mod: (w, a, b) => w.hold(`${text(b)}===0?${text(a)}:${text(a)}%${text(b)}`, number),
  eq: (w, a, b) => w.truth(a.k !== undefined || b.k !== undefined || a.n || b.n ? `${text(a)}===${text(b)}` : `eq(${text(a)},${text(b)})`),
  lt: compared('<'), le: compared('<='),
  apndl: (w, a, b) => b.s ? seqOf([a, ...b.s]) : call('apndl')(w, a, b),
  apndr: (w, a, b) => a.s ? seqOf([...a.s, b]) : call('apndr')(w, a, b),
  cat: (w, a, b) => a.s && b.s ? seqOf([...a.s, ...b.s]) : call('cat')(w, a, b),
  at: call('at'), extract: call('extract'), set: call('set'),
  implode: (w, a, b) => a.k === '' && b.s ? w.hold(b.s.length ? '""+' + b.s.map(text).join('+') : '""') : call('implode')(w, a, b),
  sub: call('sub'), split: call('split'), fetch: call('fetch'), has: (w, a, b) => w.truth(`has(${text(a)},${text(b)})`),
  store: call('store'), remove: call('remove'),
  apply: (w, f, x) => w.hold(`apply(${text(f)},${text(x)})`),
};
const registered = {};

// one variable for what two ways of an expression give, or one for each part where both give as many
const joined = (w, a, b, x, y) => {
  if (x.s && y.s && x.s.length === y.s.length) return seqOf(x.s.map((p, i) => joined(w, a, b, p, y.s[i])));
  const bool = v => v.b !== undefined || truth(v.k), c = w.name();
  w.out.push(`let ${c};`);
  if (bool(x) && bool(y)) { a.out.push(`${c}=${test(x)};`); b.out.push(`${c}=${test(y)};`); return { b: c }; }
  a.out.push(`${c}=${text(x)};`); b.out.push(`${c}=${text(y)};`);
  return { c, n: isNumber(x) && isNumber(y) };
};

const gen = (o, x, w) => {
  if (typeof o === 'number') return part(x, o - 1, w);
  if (typeof o === 'string') {
    if (ONE[o]) return ONE[o](w, x);
    const parts = n => x.s ?? Array.from({ length: n }, (_, i) => part(x, i, w));
    if (MANY[o]) return MANY[o](w, ...parts(MANY[o].length - 1));
    if (registered[o]) return w.hold(`registered[${JSON.stringify(o)}](${registered[o].length === 1 ? text(x) : parts(registered[o].length).map(text).join(",")})`);
    if (defs.has(o)) {
      if (!x.s) throw new Error(`${o} is applied to what is not known to be a sequence, in ${w.home.name}`);
      const f = ref(o, x.s.length, w.home.batch);
      return w.hold(x.s.length ? `${f}(${x.s.map(text).join(',')})` : f);
    }
    throw new Error(`nothing is defined as ${o}, in ${w.home.name}`);
  }
  switch (o[0]) {
    case 'CONST': return Array.isArray(o[1]) && o[1].length ? w.home.batch.constant(o[1]) : known(o[1]);
    case 'COMP': for (let i = o.length - 1; i > 0; i--) x = gen(o[i], x, w); return x;
    case 'CONS': return seqOf(o.slice(1).map(f => gen(f, x, w)));
    case 'let': { const v = gen(o[1], x, w); return gen(o[2], seqOf([v, ...x.s]), w); }
    case 'COND': {
      const c = gen(o[1], x, w);
      if (c.k !== undefined) return gen(c.k === 'T' ? o[2] : o[3], x, w);
      const a = w.inner(), b = w.inner(), r = joined(w, a, b, gen(o[2], x, a), gen(o[3], x, b));
      w.out.push(`if(${test(c)}){`, ...a.out, '}else{', ...b.out, '}');
      return r;
    }
  }
  throw new Error(`no form ${JSON.stringify(o).slice(0, 80)}`);
};

// what comes last in a function: a definition there is gone on with in place, where it is the function itself or a part
// of it, so a loop of definitions needs no stack
const last = (o, x, w) => {
  if (typeof o === 'string' && defs.has(o) && x.s) {
    const h = w.home, k = o === h.name ? 0 : o.startsWith(h.name + '/') ? h.state(o, x.s.length) : -1;
    if (k === 0 && x.s.length === h.arity || k > 0) {
      const ps = k ? h.states.get(o).params : h.params, vs = x.s.map(text);
      const moved = ps.map((p, i) => [p, vs[i]]).filter(([p, v]) => p !== v);
      if (moved.length === 1) w.out.push(`${moved[0][0]}=${moved[0][1]};`);
      else if (moved.length) w.out.push(`{const ${moved.map(([p, v], i) => `t${i}=${v}`).join(',')};${moved.map(([p], i) => `${p}=t${i};`).join('')}}`);
      h.loops = true;
      w.out.push(`pc=${k};continue L;`);
      return;
    }
  }
  if (Array.isArray(o)) switch (o[0]) {
    case 'COMP': for (let i = o.length - 1; i > 1; i--) x = gen(o[i], x, w); return last(o[1], x, w);
    case 'let': { const v = gen(o[1], x, w); return last(o[2], seqOf([v, ...x.s]), w); }
    case 'COND': {
      const c = gen(o[1], x, w);
      if (c.k !== undefined) return last(c.k === 'T' ? o[2] : o[3], x, w);
      const a = w.inner(), b = w.inner();
      last(o[2], x, a); last(o[3], x, b);
      w.out.push(`if(${test(c)}){`, ...a.out, '}else{', ...b.out, '}');
      return;
    }
  }
  w.out.push(`return ${text(gen(o, x, w))};`);
};

class Home { // one function that is being written
  constructor(name, arity, batch) {
    this.name = name; this.arity = arity; this.batch = batch; this.count = 0; this.states = new Map(); this.loops = false;
    this.params = Array.from({ length: arity }, (_, i) => 'p' + i);
  }
  state(o, n) {
    let s = this.states.get(o);
    if (!s) this.states.set(o, s = { k: this.states.size + 1, params: Array.from({ length: n }, (_, i) => `q${this.states.size + 1}_${i}`) });
    return s.k;
  }
  code(id) {
    const main = new Writer(this);
    const args = ps => seqOf(ps.map(c => ({ c })));
    // a primitive's function is one that applies it
    last(defs.get(this.name) ?? this.name, this.arity === 1 && ONE[this.name] ? { c: 'p0' } : args(this.params), main);
    const cases = [main.out.join('')];
    for (const [o, s] of this.states) { const w = new Writer(this); last(defs.get(o), args(s.params), w); cases[s.k] = w.out.join(''); }
    const extra = [...this.states.values()].flatMap(s => s.params);
    const body = !this.loops ? cases[0] : cases.length === 1 ? `L:for(;;){${cases[0].replaceAll('pc=0;', '')}}`
      : `let pc=0${extra.map(p => ',' + p).join('')};L:for(;;)switch(pc){${cases.map((c, i) => `case ${i}:{${c}}`).join('')}}`;
    return `const ${id}=(${this.params.join(',')})=>{${body}};`;
  }
}

const made = new Map(); // each function that is made, by its name and how many arguments it takes
const ids = new Map();
const constants = [];
const ref = (name, arity, batch) => {
  const key = name + ' ' + arity;
  let id = ids.get(key);
  if (!id) { ids.set(key, id = name.replace(/[^A-Za-z0-9_]/g, '_') + '$' + ids.size); batch.todo.push([name, arity, key, id]); }
  else if (made.has(key)) batch.old.add(key);
  // what takes no arguments is a value, found once
  return arity ? id : `once(${id})`;
};
const kept = new Map();
const once = f => { let v = kept.get(f); if (v === undefined) kept.set(f, v = f()); return v; };
const HERE = { atom, sel, len, at, tl, apndl, apndr, cat, extract, set, eq, items, Cells, store, fetch, has, remove, values, size, codes, ofcodes, sub, split,
  implode, bytes, ofbytes, less, registered, once, apply: (f, x) => apply(f, x), constants };

const functionOf = (name, arity) => {
  const key = name + ' ' + arity;
  if (!made.has(key)) {
    if (!defs.has(name) && !ONE[name] && !MANY[name]) throw new Error('nothing is defined as ' + name);
    const batch = { todo: [], old: new Set(), constant: k => { constants.push(k); return { c: `constants[${constants.length - 1}]` }; } };
    ref(name, arity, batch);
    const code = [], here = [];
    for (let i = 0; i < batch.todo.length; i++) {
      const [n, a, k, id] = batch.todo[i];
      code.push(new Home(n, a, batch).code(id));
      here.push(`made.set(${JSON.stringify(k)},${id});`);
    }
    const old = [...batch.old];
    if (globalThis.process?.env.FP_CODE) require('fs').appendFileSync(process.env.FP_CODE, code.join('\n'));
    const f = new Function('H', 'made', `"use strict";const {${Object.keys(HERE).join(',')}}=H;${old.map(k => `const ${ids.get(k)}=made.get(${JSON.stringify(k)});`).join('')}\n${code.join('\n')}\n${here.join('')}`);
    f(HERE, made);
  }
  return made.get(key);
};

// f:x, for a function that is an object: a definition or a primitive by its name, a selector, or one that waits for the
// rest of its arguments
const apply = (f, x) => {
  if (typeof f === 'string') { const v = items(x); return functionOf(f, v.length)(...v); }
  if (typeof f === 'number') return sel(x, f - 1);
  const o = items(f);
  if (o[0] === 'pap') { const v = items(x), n = o.length - 2 + v.length; return functionOf(o[1], n)(...o.slice(2), ...v); }
  throw new Error('no function: ' + JSON.stringify(o).slice(0, 80));
};

const FP = { A, N, K, S, PHI, DEF, defs, apply, items, registered, isSeq, made };
if (typeof module === 'object') module.exports = FP; else globalThis.FP = FP;
})();
