// The lift: every definition of the shared file as a closed term of the pure λ-calculus. The functions A, N, K, S, PHI and
// DEF of the file give objects here as in any host, and this makes a λ-term of what each object stands for. It checks that
// no term has a free variable but the functions a host registers, and that the terms, reduced, give what the evaluator
// gives on every sample of the laws and on some of the program's own functions:   node hosts/js/lift.js
//
// A term is a name, [name, body] for λname.body, or {f, x} for an application. An object is a function of four cases:
// bottom, φ, an atom with the list of its characters, and a sequence with its first member and the rest. A character is the
// list of the decimal digits of its number, and a digit is a function of ten cases. What a case has to work out waits for
// one operand more, so that the terms reduce in the order JavaScript has as well as in the normal one. A member that a sequence
// doesn't have is φ, as in every host and in the Lean definitions (`Ob.part`), where Backus's selector gives bottom.
'use strict';
const fs = require('fs'), path = require('path');
const { Worker, isMainThread } = require('worker_threads');
const FP = require('./fp.js'), { items } = FP;

const terms = new Map();
const parse = src => { // \x y. f x (g y), where a capital name stands for a term that is given here
  const t = src.match(/[\\.()]|"[^"]*"|[^\s\\.()]+/g);
  let i = 0;
  const all = () => {
    if (t[i] === '\\') {
      const names = [];
      for (i++; t[i] !== '.'; i++) names.push(t[i]);
      i++;
      return names.reduceRight((b, n) => [n, b], all());
    }
    let f = one();
    while (i < t.length && t[i] !== ')') f = { f, x: t[i] === '\\' ? all() : one() };
    return f;
  };
  const one = () => {
    const w = t[i++];
    if (w === '(') { const e = all(); i++; return e; }
    if (w[0] === '"') return charList(w.slice(1, -1));
    return terms.get(w) ?? w;
  };
  return all();
};
const apply = (f, ...xs) => xs.reduce((f, x) => ({ f, x }), f);
const given = src => {
  for (const line of src.trim().split(/\n(?=\S)/)) {
    const i = line.indexOf('=');
    terms.set(line.slice(0, i).trim(), parse(line.slice(i + 1)));
  }
};

const ten = f => Array.from({ length: 10 }, (_, i) => f(i));
const digit = d => ten(i => 'd' + i).reduceRight((b, n) => [n, b], 'd' + d);
given(String.raw`
YES = \x y. x
NO = \x y. y
I = \x. x
FIX = \f. (\x. f (\v. x x v)) (\x. f (\v. x x v))
END = \e k. e
ITEM = \x r. \e k. k x r
`);
ten(d => terms.set('D' + d, digit(d)));
const char = n => [...String(n)].reduceRight((r, d) => apply(terms.get('ITEM'), terms.get('D' + d), r), terms.get('END'));
const chars = new Map();
const charOf = c => { if (!chars.has(c)) chars.set(c, char(c.codePointAt(0))); return chars.get(c); };
const charList = s => Array.from(s).reduceRight((r, c) => apply(terms.get('ITEM'), charOf(c), r), terms.get('END'));
const cases = f => ten(f).join(' ');
given(String.raw`
BOT = \b n a c. b
NIL = \b n a c. n
ATOM = \s. \b n a c. a s
SEQ = \h r. \b n a c. c h r
BOT1 = \x. BOT
BOT2 = \x y. BOT
STRICT = \g x. x BOT1 g (\s. g) (\h r. g) x
CONS = \h r. (\p. (\q. h BOT q (\s. q) (\h r. q)) (r BOT p (\s. p) (\h r. p))) (SEQ h r)
PAIR = \x y. CONS x (CONS y NIL)
TWO = \g x. x BOT BOT BOT1 (\a r. r BOT BOT BOT1 (\b q. q BOT2 g (\s. BOT2) (\h r. BOT2) a b))
SAME-DIGIT = \c d. c ${cases(i => `(\\u. d ${cases(j => i === j ? 'YES' : 'NO')})`)} I
SAME-CHAR = FIX (\g c d. c (d YES (\b r. NO)) (\b r. d NO (\a s. SAME-DIGIT b a (\u. g r s) (\u. NO) I)))
SAME-TEXT = FIX (\g s t. s (t YES (\c r. NO)) (\c r. t NO (\d q. SAME-CHAR c d (\u. g r q) (\u. NO) I)))
SAID = \b. b (ATOM "T") (ATOM "F")
TRUE = \x yes no. x BOT1 no (\s. SAME-TEXT s "T" yes no) (\h r. no) x
COMP = \f g x. f (g x)
CONST = \c x. x BOT c (\s. c) (\h r. c)
COND = \p f g x. TRUE (p x) (\u. f x) (\u. g x)
FIRST = \x. x BOT NIL BOT1 (\h r. h)
REST = \x. x BOT NIL BOT1 (\h r. r)
NULL = \x. x BOT (ATOM "T") (\s. ATOM "F") (\h r. ATOM "F")
IS-ATOM = \x. x BOT (ATOM "T") (\s. ATOM "T") (\h r. ATOM "F")
APNDL = TWO (\h r. r BOT (SEQ h r) BOT1 (\i s. SEQ h r))
SAME = FIX (\g x y. x NO (y NO YES (\s. NO) (\h r. NO)) (\s. y NO NO (SAME-TEXT s) (\h r. NO))
  (\h r. y NO NO (\s. NO) (\i s. g h i (\u. g r s) (\u. NO) I)))
EQ = TWO (\x y. SAID (SAME x y))
JOINED = FIX (\g s t. s t (\c r. ITEM c (g r t)))
FLAT = FIX (\g x. x END END I (\h r. JOINED (g h) (g r)))
TEXT = STRICT (\x. ATOM (FLAT x))
CHARS = STRICT (\x. FIX (\g s. s NIL (\c r. SEQ (ATOM (ITEM c END)) (g r))) (FLAT x))
CODE = STRICT (\x. FLAT x BOT (\c r. ATOM (FIX (\g c. c END (\d r. ITEM (d ${cases(i => `(ITEM D${Math.floor((48 + i) / 10)} (ITEM D${(48 + i) % 10} END))`)}) (g r))) c)))
DIGIT = \c. c D0 (\a r. r D0 (\b q. a D0 D0 D0 D0 (b D0 D0 D0 D0 D0 D0 D0 D0 D0 D1) (b D2 D3 D4 D5 D6 D7 D8 D9 D0 D0) D0 D0 D0 D0))
CHAR = STRICT (\x. ATOM (ITEM (FIX (\g s. s END (\c r. ITEM (DIGIT c) (g r))) (FLAT x)) END))
`);
const native = { id: 'I', tl: 'REST', null: 'NULL', atom: 'IS-ATOM', apndl: 'APNDL', eq: 'EQ', chars: 'CHARS', text: 'TEXT', code: 'CODE', char: 'CHAR' };
const forms = ['COMP', 'CONS', 'CONST', 'COND'];
// what a host registers: these stay parameters of the program's term
const declared = ['sql', 'close', 'fail', 'clock', 'file', 'folder', 'object', 'setting', 'call'];

// objects as terms, and the function that an object stands for, where refer gives the term of a name
const atoms = new Map();
const isAtom = o => typeof o !== 'object';
const datum = o => {
  if (!isAtom(o)) return items(o).reduceRight((r, x) => apply(terms.get('SEQ'), datum(x), r), terms.get('NIL'));
  const s = String(o);
  if (!atoms.has(s)) atoms.set(s, apply(terms.get('ATOM'), charList(s)));
  return atoms.get(s);
};
const T = (name, ...xs) => apply(terms.get(name), ...xs);
const compose = fs => fs.length ? fs.reduceRight((r, f) => T('COMP', f, r)) : terms.get('I');
const lift = (o, refer) => {
  const f = x => lift(x, refer);
  if (typeof o === 'number') return compose([terms.get('FIRST'), ...Array(o - 1).fill(terms.get('REST'))]);
  if (typeof o === 'string') return refer(o);
  const [h, ...v] = items(o);
  if (h === 'COMP') return compose(v.map(f));
  if (h === 'CONS') return !v.length ? T('CONST', terms.get('NIL')) : ['x', v.reduceRight((r, g) => apply(terms.get('CONS'), apply(f(g), 'x'), r), terms.get('NIL'))];
  if (h === 'CONST') return T('CONST', datum(v[0]));
  if (h === 'COND') return T('COND', ...v.map(f));
  // metacomposition (13.3.2): the form's definition of its object and the operand, reduced as far as the object says
  const known = o => ({ o }), part = (s, i) => s.l ? s.l[i] : s.o && items(s.o)[i] !== undefined ? known(items(s.o)[i]) : { t: apply(f(i + 1), term(s)) };
  const term = s => s.t ?? (s.l ? s.l.reduceRight((r, x) => T('CONS', term(x), r), terms.get('NIL')) : datum(s.o));
  const step = (g, s) => {
    if (typeof g === 'number') return part(s, g - 1);
    if (g === 'tl' && s.o) return known(items(s.o).slice(1));
    if (g === 'apply' && s.l?.[0].o) return { t: apply(f(s.l[0].o), term(s.l[1])) };
    const [k, ...gs] = isAtom(g) ? [] : items(g);
    if (k === 'COMP') return gs.reduceRight((s, g) => step(g, s), s);
    if (k === 'CONS') return { l: gs.map(g => step(g, s)) };
    return { t: apply(f(g), term(s)) };
  };
  return ['x', term(step(FP.defs.get('= ' + h) ?? h, { l: [known(o), { t: 'x' }] }))];
};

// The whole program as one term: a tree of its functions, tied by FIX, in which each is reached by yes and no. What a host
// registers are its parameters.
const program = defs => {
  const names = [...defs.keys(), ...Object.keys(native), 'apply', ...declared];
  const depth = Math.ceil(Math.log2(names.length));
  // the way to a function in the tree, the definition in the file before the one a host has
  const place = new Map(names.map((n, i) => [n, i]));
  const way = n => { const i = place.get(n) ?? place.get('= ' + n); return i === undefined ? undefined : Array.from({ length: depth }, (_, k) => !(i >> depth - 1 - k & 1)); };
  const signs = way => way.map(b => terms.get(b ? 'YES' : 'NO'));
  const unknown = new Set();
  const refer = n => {
    const at = way(n);
    if (!at) { unknown.add(n); return terms.get('BOT1'); }
    return ['x', apply('self', ...signs(at), 'x')];
  };
  // the function an object stands for when it comes as an operand: a name by the list of all names, a numeral, or a form
  const called = [...names, ...names.filter(n => n.startsWith('= ')).map(n => n.slice(2))];
  terms.set('NAMES', called.reduceRight((r, n) => T('ITEM', T('ITEM', charList(n), T('ITEM', refer(n), terms.get('END'))), r), terms.get('END')));
  terms.set('AT', refer('at')).set('MONUS', refer('monus'));
  const rho = parse(String.raw`FIX (\rho o. o BOT1 BOT1
    (\s. FIX (\g l. l (\x. AT (CONS NIL (PAIR x (MONUS (PAIR o (ATOM "1")))))) (\p r. p BOT1 (\n q. q BOT1 (\f e. SAME-TEXT n s (\u. f) (\u. g r) I)))) NAMES)
    (\h r. (\meta. h meta meta (\s.
        SAME-TEXT s "COMP" (\u. FIX (\g r. r I I (\s. I) (\f q. COMP (\x. rho f x) (g q))) r)
        (\u. SAME-TEXT s "CONS" (\u. FIX (\g r. r (CONST NIL) (CONST NIL) (\s. CONST NIL) (\f q x. CONS (rho f x) (g q x))) r)
        (\u. SAME-TEXT s "CONST" (\u. CONST (FIRST r))
        (\u. SAME-TEXT s "COND" (\u. COND (\x. rho (FIRST r) x) (\x. rho (FIRST (REST r)) x) (\x. rho (FIRST (REST (REST r))) x))
        (\u. meta) I) I) I) I)
      (\i s. meta)) (\x. rho h (PAIR o x))))`);
  const leaf = n => ['x', apply(defs.has(n) ? lift(defs.get(n), refer) : n === 'apply' ? T('TWO', rho) : declared.includes(n) ? n : terms.get(native[n]), 'x')];
  const tree = (from, to) => to - from === 1 ? (from < names.length ? leaf(names[from]) : terms.get('BOT1')) : ['s', apply('s', tree(from, (from + to) / 2), tree((from + to) / 2, to))];
  const whole = declared.reduceRight((b, n) => [n, b], apply(terms.get('FIX'), ['self', tree(0, 2 ** depth)]));
  return { whole, unknown, way, term: n => declared.reduceRight((b, d) => [d, b], apply(apply(whole, ...declared), ...signs(way(n)))) };
};

// The variables that are free in a term, and its size. A term that stands in many places is looked at once.
const known = new Map(), NONE = new Set();
const free = t => {
  if (typeof t === 'string') return new Set([t]);
  if (known.has(t)) return known.get(t);
  let r;
  if (Array.isArray(t)) { r = free(t[1]); if (r.has(t[0])) { r = new Set(r); r.delete(t[0]); } }
  else { const a = free(t.f), b = free(t.x); r = !b.size ? a : !a.size ? b : new Set([...a, ...b]); }
  known.set(t, r = r.size ? r : NONE);
  return r;
};
const sizes = new Map();
const size = t => typeof t === 'string' ? 1 : sizes.get(t) ?? (sizes.set(t, Array.isArray(t) ? 1 + size(t[1]) : 1 + size(t.f) + size(t.x)), sizes.get(t));

// A term as JavaScript, whose functions reduce it. The closed terms that stand in many places are written once.
const compiled = t => {
  const uses = new Map(), order = [], ids = new Map(), out = [];
  const name = n => 'v' + n.replace(/[^a-z0-9]/g, '_');
  const count = t => {
    if (typeof t === 'string') return;
    const n = uses.get(t) ?? 0;
    uses.set(t, n + 1);
    if (n) return;
    if (Array.isArray(t)) count(t[1]); else { count(t.f); count(t.x); }
    order.push(t);
  };
  count(t);
  const write = (t, top) => {
    if (typeof t === 'string') return name(t);
    if (!top && ids.has(t)) return ids.get(t);
    return Array.isArray(t) ? `(${name(t[0])}=>${write(t[1])})` : `${write(t.f)}(${write(t.x)})`;
  };
  for (const t of order) if (uses.get(t) > 1 && !free(t).size) { const s = write(t, true); ids.set(t, 'k' + ids.size); out.push(`const ${ids.get(t)}=${s};`); }
  return new Function(`${out.join('\n')}\nreturn ${write(t)};`)();
};

// objects as such functions, and back
const END = e => k => e, ITEM = (x, r) => e => k => k(x)(r), DIGITS = ten(d => compiled(digit(d)));
const letters = new Map();
const letter = c => {
  if (!letters.has(c)) letters.set(c, [...String(c.codePointAt(0))].reduceRight((r, d) => ITEM(DIGITS[d], r), END));
  return letters.get(c);
};
const into = o => {
  if (!isAtom(o)) return items(o).reduceRight((r, x) => { const h = into(x); return b => n => a => c => c(h)(r); }, b => n => a => c => n);
  const s = Array.from(String(o)).reduceRight((r, c) => ITEM(letter(c), r), END);
  return b => n => a => c => a(s);
};
const list = l => { const v = []; for (let go = l; ;) { const p = go(null)(x => r => [x, r]); if (!p) return v; v.push(p[0]); go = p[1]; } };
const digitOf = d => { let f = d; for (let i = 0; i < 10; i++) f = f(i); return f; };
const outOf = x => {
  for (const v = []; ;) {
    const r = x('bottom')([])(s => ({ s }))(h => t => ({ h, t }));
    if (r === 'bottom' || r.s) return r.s ? list(r.s).map(c => String.fromCodePoint(Number(list(c).map(digitOf).join('')))).join('') : r;
    if (!r.h) return v;
    v.push(outOf(r.h));
    x = r.t;
  }
};
const shown = o => isAtom(o) ? JSON.stringify(String(o)) : `<${items(o).map(shown).join(',')}>`;

const run = () => {
  const { A, N, K, S, PHI, DEF, defs } = FP;
  new Function('A', 'N', 'K', 'S', 'PHI', 'DEF', fs.readFileSync(process.env.AREST_LAMBDA ?? path.join(__dirname, '../../lambda/arest'), 'utf8'))(A, N, K, S, PHI, DEF);
  const { whole, unknown, way, term } = program(defs), wrong = [];
  const open = [...defs.keys()].filter(n => free(term(n)).size);
  if (unknown.size) wrong.push('no function has the name ' + [...unknown].join(', '));
  if (open.length) wrong.push('not closed: ' + open.join(', '));
  console.log(`${defs.size - open.length} of ${defs.size} definitions are closed λ-terms, the program one of ${size(whole)} signs`);
  const none = () => b => n => a => c => b;
  const all = declared.reduce(f => f(none), compiled(whole)), yes = x => y => x, no = x => y => y;
  const samples = items(FP.apply('Laws.samples', [])).flatMap(s => items(items(s)[1]).map(x => [items(s)[0], x]));
  const readings = "Person(.Name) is an entity type.\nCity(.Name) is an entity type.\nPerson lives in City.\nEach Person lives in at most one City.";
  samples.push(...[['String.lower', ['Zürich, ABC']], ['joinId', [['a.b', 'c']]], ['Scan.sentences', ['x', readings + "\nPerson 'Ann' lives in City 'York'."]],
    ['camel', ['a Person lives-in City']], ['sentences', [readings]], ['compile', ['', readings]]].filter(([g]) => defs.has(g)));
  let n = 0;
  for (const [g, x] of samples) {
    const want = shown(FP.apply(g, x)), got = shown(outOf(way(g).reduce((f, b) => f(b ? yes : no), all)(into(x))));
    if (want === got) n++; else wrong.push(`${shown([g, x]).slice(0, 200)}\n  the evaluator ${want.slice(0, 300)}\n  the λ-term    ${got.slice(0, 300)}`);
  }
  console.log(`${n} of ${samples.length} samples reduce to what the evaluator gives`);
  if (wrong.length) { console.log(wrong.join('\n').slice(0, 5000)); process.exitCode = 1; }
};
if (isMainThread) new Worker(__filename, { resourceLimits: { stackSizeMb: 900, maxOldGenerationSizeMb: 2000 } }).on('exit', c => process.exitCode = c);
else run();
