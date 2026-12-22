// JSON as the core's objects, and back: an array, or an object's members in order, is a sequence, an object's member
// being <key, value>; a string is an atom; a number is its numeral as text, as the store holds every value; true and
// false are T and F; null is the empty sequence. It is read here and not by JSON.parse, which rounds a number to a
// double and puts an object's number-like keys first. An answer is written as JSON, a sequence as an array, a text as
// a string and the core's own number as a number.
"use strict";

const NUMBER = /-?(?:0|[1-9][0-9]*)(\.[0-9]+)?(?:[eE]([+-]?[0-9]+))?/y;
const SPACE = /[ \t\r\n]*/y;

// a numeral without exponent or trailing zeros after the point: 1.50 is 1.5 and 1e3 is 1000
function plain(t) {
  const [, sign, whole, part = "", exp = "0"] = /^(-?)([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?$/.exec(t);
  const e = Number(exp);
  if (Math.abs(e) > 10000) throw new Error("a number out of range: " + t.slice(0, 40));
  let digits = whole + part, point = whole.length + e;
  if (point <= 0) { digits = "0".repeat(1 - point) + digits; point = 1; }
  if (point > digits.length) digits = digits.padEnd(point, "0");
  const front = digits.slice(0, point).replace(/^0+(?=.)/, ""), back = digits.slice(point).replace(/0+$/, "");
  const n = back === "" ? front : front + "." + back;
  return n === "0" ? "0" : sign + n;
}

function parse(text) {
  let i = 0;
  const bad = () => { throw new Error("JSON at " + i + ": " + text.slice(i, i + 40)); };
  const space = () => { SPACE.lastIndex = i; SPACE.test(text); i = SPACE.lastIndex; };
  const string = () => {
    const from = i++;
    for (;; i++) {
      if (i >= text.length) bad();
      if (text[i] === "\\") i++;
      else if (text[i] === '"') break;
    }
    return JSON.parse(text.slice(from, ++i));
  };
  const list = (close, item) => {
    const out = [];
    i++; space();
    if (text[i] === close) { i++; return out; }
    for (;;) {
      out.push(item()); space();
      if (text[i] === close) { i++; return out; }
      if (text[i] !== ",") bad();
      i++; space();
    }
  };
  const value = () => {
    space();
    const c = text[i];
    if (c === "[") return list("]", value);
    if (c === "{") return list("}", () => {
      if (text[i] !== '"') bad();
      const k = string(); space();
      if (text[i] !== ":") bad();
      i++;
      return [k, value()];
    });
    if (c === '"') return string();
    for (const [w, v] of [["true", "T"], ["false", "F"], ["null", []]]) if (text.startsWith(w, i)) { i += w.length; return v; }
    NUMBER.lastIndex = i;
    const m = NUMBER.exec(text);
    if (!m) bad();
    i = NUMBER.lastIndex;
    return plain(m[0]);
  };
  const out = value();
  space();
  if (i !== text.length) bad();
  return out;
}

function write(x) {
  if (Array.isArray(x)) return "[" + x.map(write).join(",") + "]";
  return typeof x === "bigint" ? x.toString() : JSON.stringify(x);
}

// an object's member of that name, where the object is read as its members in order
function member(o, name) {
  if (!Array.isArray(o)) return undefined;
  for (const m of o) if (Array.isArray(m) && m.length === 2 && m[0] === name) return m[1];
  return undefined;
}

// the JSON a message gives a top-level member, as it is written there: a request's id is answered as it was sent
function source(line, name) {
  const v = JSON.parse(line)[name];
  return v === undefined ? "null" : JSON.stringify(v);
}

module.exports = { parse, write, member, source, plain };
