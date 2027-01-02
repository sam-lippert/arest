// js-runner -- the vocabulary and the STRICT mu, a peer of tools/java-runner/Arest.java.
//
// A selector on an atom throws, a duplicate DEF throws, a comparison across atom kinds throws, an
// out-of-range selection throws. Booleans are the atoms "T" and "F", a number is a 64-bit integer
// (a BigInt held to 64 bits, as Java's Long is), a text is a string and a sequence an array. No
// meaning lives here and no speed: no memo and no twin, since a strategy a host keeps is one every
// other host must keep too. The laws are lambda's.
//
// Lambda is read as what it is in this language: a file of statements (DEF(name, body); DOC(text); PART(path);) is
// JS as written, and a file that is one parenthesized literal is a call once `LAMBDA` stands before it; the host's own
// functions bind the vocabulary, A, N, K, PHI and S, a sequence S of any length. K is of one element: K with two is
// refused, as the Java reader refuses it, where a JS call would drop the second silently.
"use strict";
const fs = require("fs");

const DEFS = new Map();
// the text of each file read, as it was read, by the path it was read from (module:text answers lambda's)
const LOADED = new Map();
const CELLS = [];
const PRIMS = new Map();

// Registration is INTO DEFS' surface (the paper's platform binding): a registered function
// resolves through the one mu by name, after any compiled cell of the same name, and a duplicate
// registration dies loud.
function register(name, impl) {
  if (PRIMS.has(name)) throw new Error("duplicate registration: " + name);
  PRIMS.set(name, impl);
}

const MIN = -(2n ** 63n), MAX = 2n ** 63n - 1n;
function num(n) {
  if (n < MIN || n > MAX) throw new Error("a number past 64 bits: " + n);
  return n;
}

function show(x) {
  if (Array.isArray(x)) return "<" + x.map(show).join(", ") + ">";
  return typeof x === "string" ? x : String(x);
}

function seq(x) {
  if (!Array.isArray(x)) throw new Error("expected sequence, got atom: " + show(x));
  return x;
}

function at(x, i) {
  const a = seq(x);
  if (i < 0 || i >= a.length) throw new Error("index " + i + " out of " + a.length);
  return a[i];
}

function deepEq(a, b) {
  if (a === b) return true;
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (!deepEq(a[i], b[i])) return false;
    return true;
  }
  return false;
}

const bool = (b) => (b ? "T" : "F");

// the first two members of a sequence, which a function of two values reads
function pair(x) {
  const p = seq(x);
  if (p.length < 2) throw new Error("a pair expected: " + show(x));
  return p;
}

// two texts in the order of their characters, as the mu orders them and SQLite its rows. A UTF-16 unit of a character
// past 16 bits (0xD800 to 0xDFFF) is no character, and is below some that are
const past = (u) => u >= 0xd800 && u < 0xe000;
function order(a, b) {
  if (a === b) return 0;
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) {
    const c = a.charCodeAt(i), d = b.charCodeAt(i);
    if (c !== d) return past(c) === past(d) ? c - d : past(c) ? 1 : -1;
  }
  return a.length - b.length;
}

// both numbers -> numeric; both texts -> in the order of their characters; anything else THROWS, so that le
// stays an order (eq<1,"1"> is F, and no coercion makes le<1,"1"> and le<"1",1> both T)
function cmpAtoms(a, b) {
  if (typeof a === "bigint" && typeof b === "bigint") return a < b ? -1 : a > b ? 1 : 0;
  if (typeof a === "string" && typeof b === "string") return order(a, b);
  throw new Error("compare across atom kinds: " + show(a) + " vs " + show(b));
}

function int(x) {
  if (typeof x !== "bigint") throw new Error("a number expected: " + show(x));
  return x;
}

// Python str.strip(chars) / str.rstrip(chars), which lex needs verbatim
function pyStrip(s, cs) {
  let a = 0, b = s.length;
  while (a < b && cs.indexOf(s[a]) >= 0) a++;
  while (b > a && cs.indexOf(s[b - 1]) >= 0) b--;
  return s.substring(a, b);
}
function pyRstrip(s, cs) {
  let b = s.length;
  while (b > 0 && cs.indexOf(s[b - 1]) >= 0) b--;
  return s.substring(0, b);
}

// Backus's primitives (11.2.3), each as Arest.java defines it
PRIMS.set("id", (x) => x);
PRIMS.set("tl", (x) => { const a = seq(x); if (a.length === 0) throw new Error("tl of <>"); return a.slice(1); });
PRIMS.set("atom", (x) => bool(!Array.isArray(x)));
PRIMS.set("apndl", (x) => { const p = pair(x); return [p[0], ...seq(p[1])]; });
PRIMS.set("apndr", (x) => { const p = pair(x); const h = seq(p[0]); const r = h.slice(); r.push(p[1]); return r; });
PRIMS.set("distl", (x) => { const p = pair(x); return seq(p[1]).map((e) => [p[0], e]); });
PRIMS.set("distr", (x) => { const p = pair(x); return seq(p[0]).map((e) => [e, p[1]]); });
PRIMS.set("cat", (x) => { const p = pair(x); return seq(p[0]).concat(seq(p[1])); });
PRIMS.set("null", (x) => bool(Array.isArray(x) && x.length === 0));
PRIMS.set("eq", (x) => { const p = pair(x); return bool(deepEq(p[0], p[1])); });
PRIMS.set("not", (x) => bool(x !== "T"));
PRIMS.set("and", (x) => { const p = pair(x); return bool(p[0] === "T" && p[1] === "T"); });
PRIMS.set("length", (x) => BigInt(seq(x).length));
PRIMS.set("lt", (x) => { const p = pair(x); return bool(cmpAtoms(p[0], p[1]) < 0); });
PRIMS.set("le", (x) => { const p = pair(x); return bool(cmpAtoms(p[0], p[1]) <= 0); });
PRIMS.set("ge", (x) => { const p = pair(x); return bool(cmpAtoms(p[0], p[1]) >= 0); });
PRIMS.set("gt", (x) => { const p = pair(x); return bool(cmpAtoms(p[0], p[1]) > 0); });
PRIMS.set("reverse", (x) => seq(x).slice().reverse());
// trans: transpose a sequence of equal-length sequences
PRIMS.set("trans", (x) => {
  const rows = seq(x);
  if (rows.length === 0) return [];
  const w = seq(rows[0]).length, out = [];
  for (let c = 0; c < w; c++) out.push(rows.map((r) => at(r, c)));
  return out;
});
// defined when both are numbers and the result is one, so a result past 64 bits is bottom
PRIMS.set("+", (x) => { const p = pair(x); return num(int(p[0]) + int(p[1])); });
PRIMS.set("-", (x) => { const p = pair(x); return num(int(p[0]) - int(p[1])); });
PRIMS.set("*", (x) => { const p = pair(x); return num(int(p[0]) * int(p[1])); });
PRIMS.set("/", (x) => { const p = pair(x); return num(int(p[0]) / int(p[1])); });
PRIMS.set("apply", (x) => { const p = pair(x); return Ev(p[0], p[1]); });
// lex yields TOKEN-RECORDS, ten fields per token, as metamodel/resolution.md types it: tok,
// nopunct, base, ordinal-suffix, lower, quoted-text, initial-cap, hyphen-template, is-quoted,
// quote-index. White space is the ASCII set the Java station splits on, not JS's Unicode \s.
PRIMS.set("lex", (x) => {
  const text = x;
  if (typeof text !== "string") throw new Error("lex of a non-text");
  const spans = [];
  for (const m of text.matchAll(/'[^']*'/g)) spans.push([m.index, m.index + m[0].length]);
  const rows = [];
  for (const m of text.matchAll(/[^ \t\n\x0B\f\r]+/g)) {
    const tok = m[0], s = m.index, e = s + tok.length;
    let k = 0;
    for (let i = 0; i < spans.length; i++) if (s < spans[i][1] && spans[i][0] < e) { k = i + 1; break; }
    let qtext = "";
    if (k > 0) qtext = text.substring(Math.max(s, spans[k - 1][0] + 1), Math.min(e, spans[k - 1][1] - 1));
    const nopunct = pyStrip(tok, ".;:,");
    const base = pyRstrip(nopunct, "0123456789");
    // field 8 is the NORMA hyphen template: a one-sided touching hyphen is the bind marker and is
    // consumed, a doubled one escapes to a single literal hyphen
    let tpl = tok;
    if (tpl.length > 2 && tpl.endsWith("--")) tpl = tpl.substring(0, tpl.length - 1);
    else if (tpl.length > 2 && tpl.startsWith("--")) tpl = tpl.substring(1);
    else if (tpl.length > 1 && tpl.endsWith("-")) tpl = tpl.substring(0, tpl.length - 1);
    else if (tpl.length > 1 && tpl.startsWith("-")) tpl = tpl.substring(1);
    const up = base.length > 0 && base[0] >= "A" && base[0] <= "Z" ? "T" : "F";
    rows.push([tok, nopunct, base, nopunct.substring(base.length), tok.replace(/[A-Z]+/g, (s) => s.toLowerCase()), qtext, up, tpl, k > 0 ? "T" : "F", BigInt(k)]);
  }
  return rows;
});
// atoms stringify, numbers included
// implode joins atoms; a sequence among them is bottom (F3), as every host answers it
PRIMS.set("implode", (x) => {
  const p = pair(x), word = (e) => { if (Array.isArray(e)) throw new Error("implode on sequence"); return String(e); };
  return seq(p[1]).map(word).join(word(p[0]));
});
// a text's characters, each an atom, one past 16 bits as the one character it is
PRIMS.set("chars", (x) => { if (typeof x !== "string") throw new Error("chars of a non-text"); return Array.from(x); });
// the last of <> is bottom
PRIMS.set("1r", (x) => { const a = seq(x); if (a.length === 0) throw new Error("1r of <>"); return a[a.length - 1]; });
PRIMS.set("tlr", (x) => { const a = seq(x); if (a.length === 0) throw new Error("tlr of <>"); return a.slice(0, -1); });

// an error names the definitions it arose in, innermost first, as it unwinds out of them, the first 24
function traced(e, name) {
  if (!(e instanceof Error)) e = new Error(String(e));
  if (e.arestNames === undefined) { e.arestNames = []; e.arestFirst = e.message; }
  if (e.arestNames.length < 24) { e.arestNames.push(name); e.message = e.arestFirst + " -- in " + e.arestNames.join(" < "); }
  return e;
}

// a DEF whose body is read when it is first applied, for a host that keeps a program where it cannot hold it whole
class Later { constructor(read) { this.read = read; } }
const later = (name, text) => { DEFS.set(name, new Later(() => readValue(text()))); };

// An object of a kind, <MADE, m, o>, does what the function that m makes of o does (lambda/base; Core.Made: Den_made).
// Neither changes, so the function is made when the object is first applied, and kept in its place.
const ofKind = (body) => Array.isArray(body) && body.length === 3 && body[0] === "MADE" ? Ev(body[1], body[2]) : body;

function Ev(f, x) {
  if (typeof f === "bigint") {
    if (!Array.isArray(x)) throw new Error("selector " + f + " on atom: " + show(x));
    const n = Number(f);
    if (n < 1 || n > x.length) throw new Error("selector " + f + " out of range " + x.length);
    return x[n - 1];
  }
  if (typeof f === "string") {
    let body = DEFS.get(f);
    if (body instanceof Later) { body = ofKind(body.read()); DEFS.set(f, body); }
    if (body !== undefined) { try { return Ev(body, x); } catch (e) { throw traced(e, f); } }
    const prim = PRIMS.get(f);
    if (prim !== undefined) return prim(x);
    throw new Error("unresolved atom: " + f);
  }
  const form = seq(f);
  const head = typeof form[0] === "string" ? form[0] : null;
  // tau clause (c), METACOMPOSITION (Backus 13.3.2): the head is FETCHED, so a form lambda defines
  // is lambda's; the forms below are the primitive arm, reached only when lambda defines none. Construction and the
  // constant are lambda's too, and are applied here as what they are proved to be (Algebra: Den_cons, Den_const)
  if (head === "CONS") { const out = []; for (let i = 1; i < form.length; i++) out.push(Ev(form[i], x)); return out; }
  if (head === "CONST") return at(form, 1);
  if (head === null || DEFS.has(head)) return Ev(form[0], [f, x]);
  if (head === "COMP") {
    let v = x;
    for (let i = form.length - 1; i >= 1; i--) v = Ev(form[i], v);
    return v;
  }
  if (head === "COND") return Ev(form[1], x) === "T" ? Ev(form[2], x) : Ev(form[3], x);
  if (head === "ALPHA") return seq(x).map((e) => Ev(form[1], e));
  if (head === "INSERT") {
    const xs = seq(x);
    // /f:<> is bottom (Backus 11.2.4: /f is defined on a sequence of one or more), as Java, C# and Rust answer it
    if (xs.length === 0) throw new Error("INSERT on empty");
    // cat is associative, so n sequences are joined in one pass (Core.Bridge: insL_cat), where the fold copies at each
    // step what is joined already
    if (form[1] === "cat" && xs.length > 2 && !DEFS.has("cat")) return xs.map(seq).flat();
    let acc = xs[xs.length - 1];
    for (let i = xs.length - 2; i >= 0; i--) acc = Ev(form[1], [xs[i], acc]);
    return acc;
  }
  if (head === "WHILE") {
    let v = x;
    while (Ev(form[1], v) === "T") v = Ev(form[2], v);
    return v;
  }
  throw new Error("unknown form: " + head);
}

// ---- the reader: the vocabulary bound over the file's literal ----------------------------------

const NAMES = ["DEF", "DOC", "PART", "A", "N", "K", "PHI", "S", "LAMBDA"];

// a DEF's body is built before DEF runs, so a misshapen constructor is named when its DEF arrives
function vocabulary(def, what, part) {
  const arity = [];
  let pending = [];
  const v = {
    DEF: (name, body) => {
      for (const p of pending) arity.push(p + " in " + name);
      pending = [];
      def(name, body);
      return name;
    },
    A: (s) => s,
    N: (n) => num(BigInt(n)),
    K: (...a) => { if (a.length !== 1) pending.push("K with " + a.length + " elements"); return ["CONST", a[0]]; },
    PHI: () => [],
    S: (...a) => a,
    LAMBDA: (...xs) => xs,
    // a statement of text, defining nothing
    DOC: (t) => { if (typeof t !== "string") pending.push("DOC of a non-text"); return t; },
    // a part of the entry file, read at this point; a part names no parts
    PART: (p) => {
      if (!part) throw new Error("lambda reader: " + what + ': PART("' + p + '") in a part: a part names no parts');
      part(p);
    },
  };
  return { v, done: () => { if (arity.length) throw new Error("lambda reader: " + what + ": " + arity.length + " K constructors not of one element:\n  " + arity.join("\n  ")); } };
}

function each(text, what, def, part) {
  const { v, done } = vocabulary(def, what, part);
  // TWO FORMS: one parenthesized literal of elements (called as LAMBDA(...)), or one statement each, DEF("name",
  // body); and DOC("text"); which are JS as written. A file is the second where it does not open with a paren.
  // A number of sixteen digits and more is handed on as text, as JavaScript reads one past 2^53 as another.
  const t = text.trim().replace(/"(?:[^"\\]|\\[^])*"|\/\/[^\n]*|\bN\((-?\d{16,})\)/g, (m, n) => (n ? 'N("' + n + '")' : m));
  let fn;
  try { fn = new Function(...NAMES, t.startsWith("(") ? "return LAMBDA" + t + ";" : t); }
  catch (e) { throw new Error("lambda reader: " + what + " is not the DEF grammar: " + e.message); }
  fn(...NAMES.map((n) => v[n]));
  done();
}

// Read one file and register it, in file order. A file that is missing or does not parse is FATAL. A host with no
// file system passes how a file is read and where a part of it is found (read(name) and part(entry, name)).
const readFile = (p) => fs.readFileSync(p, "utf8");
const partOf = (path, part) => { const np = require("path"); return np.join(np.dirname(np.resolve(path)), part); };
function load(path, read = readFile, partPath = partOf) {
  let text;
  try { text = read(path); }
  catch (e) { throw new Error("lambda reader: cannot read " + path + ": " + e.message); }
  // An entry file may name its PARTS: PART("base"); loads that file, relative to the entry's directory, at
  // that point. What was read as the entry (module:text) is its text and then each part's text in the order named.
  const define = (name, body) => {
    if (DEFS.has(name)) throw new Error("duplicate DEF: " + name);
    DEFS.set(name, body);
    CELLS.push(["CELL", name, body]);
  };
  let whole = text;
  each(text, path, define, (part) => {
    const pp = partPath(path, part);
    let t;
    try { t = read(pp); }
    catch (e) { throw new Error("lambda reader: cannot read " + pp + ": " + e.message); }
    whole += t;
    each(t, pp, define, null);
  });
  LOADED.set(path, whole);
}

// THE CORE'S DEFS, READ AND NOT RUN. The census writes an app's DEFs in the statement form, each constructor over
// literals alone, and a large app has hundreds of megabytes of them, which a JS engine is not given to compile. The
// same statements are read here in one pass, a text that stands in many places held once.
const ESCAPED = { n: "\n", r: "\r", t: "\t", b: "\b", f: "\f", 0: "\0" };
const unescaped = (s) => s.replace(/\\(?:x([0-9a-fA-F]{2})|u([0-9a-fA-F]{4})|([^]))/g, (_, x, u, c) =>
  (x || u ? String.fromCharCode(parseInt(x || u, 16)) : c in ESCAPED ? ESCAPED[c] : c));
function reader(t, path, texts = new Map()) {
  let i = 0;
  const bad = (what) => { throw new Error("lambda reader: " + path + " at " + i + ": " + what + " expected: " + t.slice(i, i + 40)); };
  const space = () => {
    for (;;) {
      const c = t.charCodeAt(i);
      if (c === 32 || c === 10 || c === 13 || c === 9) i++;
      else if (c === 47 && t.charCodeAt(i + 1) === 47) { i = t.indexOf("\n", i); if (i < 0) i = t.length; }
      else return;
    }
  };
  const take = (c) => { space(); if (t[i] !== c) bad(c); i++; };
  const text = () => {
    space();
    if (t[i] !== '"') bad("a text");
    const from = i++;
    let plain = true;
    for (;; i++) {
      const c = t.charCodeAt(i);
      if (c === 92) { plain = false; i++; }
      else if (c === 34) break;
      else if (c !== c) bad("the end of a text");
    }
    i++;
    const raw = plain ? t.slice(from + 1, i - 1) : unescaped(t.slice(from + 1, i - 1));
    const held = texts.get(raw);
    if (held !== undefined) return held;
    // a slice keeps the whole file's text alive
    const own = Buffer.from(raw, "utf16le").toString("utf16le");
    texts.set(own, own);
    return own;
  };
  // a constructor's name, and the parenthesis that stands at its end
  const word = () => {
    space();
    const from = i;
    for (let c = t.charCodeAt(i); (c >= 65 && c <= 90) || (c >= 48 && c <= 57); c = t.charCodeAt(++i));
    if (t[i++] !== "(") bad("a constructor");
    return t.slice(from, i - 1);
  };
  const object = () => {
    const w = word();
    let out;
    if (w === "S" || w === "PHI") {
      out = [];
      space();
      if (t[i] !== ")") for (;;) { out.push(object()); space(); if (t[i] !== ",") break; i++; }
      if (w === "PHI" && out.length > 0) bad("PHI of nothing");
    } else if (w === "A") out = text();
    else if (w === "N") {
      space();
      const from = i;
      if (t[i] === "-") i++;
      while (t.charCodeAt(i) >= 48 && t.charCodeAt(i) <= 57) i++;
      out = num(BigInt(t.slice(from, i)));
    } else if (w === "K") out = ["CONST", object()];
    else bad("A, N, K, S or PHI");
    take(")");
    return out;
  };
  return { word, take, text, object, bad, more: () => { space(); return i < t.length; } };
}

// one value written in the vocabulary
const readValue = (t) => reader(t, "a value").object();

// the statements of a text, each DEF's name and body given to def
function statements(t, path, def, texts) {
  const { word, take, text, object, bad, more } = reader(t, path, texts);
  while (more()) {
    const w = word();
    const name = text();
    if (w === "DEF") {
      take(",");
      def(name, object());
    } else if (w !== "DOC") bad("DEF or DOC");
    take(")"); take(";");
  }
}

// A program holds more than its calls apply, so a start reads where each DEF stands and a body is read when it is first
// applied (Later). A DEF starts its line, and a text holds no line's end, so one is found without reading what is before
// it. The bytes are held, since the file may be written anew while its program runs.
const DEF_AT = "DEF(\"";
function loadDefs(path, read = fs.readFileSync) {
  let bytes;
  try { bytes = read(path); }
  catch (e) { throw new Error("lambda reader: cannot read " + path + ": " + e.message); }
  const texts = new Map();
  let from = 0;
  if (bytes.toString("latin1", 0, DEF_AT.length) !== DEF_AT) {
    const first = bytes.indexOf("\n" + DEF_AT);
    from = first < 0 ? bytes.length : first + 1;
    statements(bytes.toString("utf8", 0, from), path, () => {});
  }
  while (from < bytes.length) {
    const start = from, quote = bytes.indexOf(34, start + DEF_AT.length);
    const next = bytes.indexOf("\n" + DEF_AT, quote), end = next < 0 ? bytes.length : next + 1;
    const name = bytes.toString("utf8", start + DEF_AT.length, quote);
    if (DEFS.has(name)) throw new Error("duplicate DEF: " + name);
    const body = () => {
      let held, called;
      statements(bytes.toString("utf8", start, end), path + ", DEF " + name, (n, b) => { called = n; held = b; }, texts);
      if (called !== name) throw new Error("lambda reader: " + path + ": the name of DEF " + name + " is not plain text");
      return held;
    };
    // a file cut short ends inside its last DEF, so that one is read now
    DEFS.set(name, next < 0 ? body() : new Later(body));
    from = end;
  }
}

// A carrier's text to the <CELL, name, body> list DEF would have made of it, registering nothing.
function cells(text) {
  const out = [];
  (text.trimStart().startsWith("(") ? each : statements)(text, "carrier text", (name, body) => out.push(["CELL", name, body]));
  return out;
}

function path(name, dflt) {
  const v = process.env[name];
  return v === undefined || v === "" ? dflt : v;
}

module.exports = { loadDefs, readValue, later, has: (name) => DEFS.has(name), DEFS, CELLS, PRIMS, LOADED, register, Ev, seq, at, show, deepEq, load, cells, path, num };
