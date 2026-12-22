// A Durable Object's database, as its ctx.storage.sql and ctx.storage.transactionSync answer, over a local file: for
// holding storage.js's durableStorage to the file backend on this machine, with no Worker. It keeps the platform's
// rules where they differ from bun:sqlite's (developers.cloudflare.com/durable-objects/api/sqlite-storage-api):
// every number comes back a number, never a bigint, so an integer and a whole real look alike and an integer past 2^53
// loses its digits; a blob comes back an ArrayBuffer; exec refuses a transaction statement (a transaction is
// transactionSync, rolled back by a throw) and ATTACH, which the platform does not have; a binding is a number,
// a text, an ArrayBuffer or null.
//
// THE PLATFORM'S SQL LIMITS are kept too (developers.cloudflare.com/durable-objects/platform/limits): at most 100
// columns in a table, 100 KB in a statement, 100 bound values in a statement, 32 arguments to a SQL function, and 50
// bytes in a LIKE or GLOB pattern; and one they do not say, measured on workerd: 5 terms in a compound select.
// A statement past one is refused, as the platform refuses it; with
// AREST_DURABLE_LIMITS=report it is run and each limit passed is counted instead, by limit and by the statement's first
// words, and the tally is written to stderr at exit, so one run says everything a suite would meet.
"use strict";
const { Database } = require("bun:sqlite");

const REFUSED = /^\s*(begin|commit|end|rollback|savepoint|release|attach|detach|vacuum)\b/i;
const LIMITS = { columns: 100, statement: 100 * 1024, bound: 100, functionArgs: 32, pattern: 50, compound: 5 };
const REPORT = process.env.AREST_DURABLE_LIMITS === "report";
const PASSED = new Map();
if (REPORT) process.on("exit", () => {
  const lines = [...PASSED.entries()].sort((a, b) => b[1].n - a[1].n).map(([k, v]) => "  " + String(v.n).padStart(7) + "  " + k + (v.most ? "  (most " + v.most + ")" : ""));
  process.stderr.write("durable limits: " + (lines.length ? lines.length + " kinds passed\n" + lines.join("\n") : "none passed") + "\n");
});
function passed(limit, statement, size) {
  const head = statement.trim().replace(/\s+/g, " ").slice(0, 70);
  const msg = limit + " (limit " + LIMITS[limit] + ", here " + size + "): " + head;
  if (!REPORT) throw new Error("Durable Object SQL refuses: " + msg);
  const key = limit + ": " + head.slice(0, 48);
  const t = PASSED.get(key) || { n: 0, most: 0 };
  t.n++;
  if (size > t.most) t.most = size;
  PASSED.set(key, t);
}

// the most arguments any one function call in a statement takes, counted outside quotes and nested calls
function mostArgs(s) {
  let most = 0, quote = null;
  const stack = [];
  for (let i = 0; i < s.length; i++) {
    const c = s[i];
    if (quote) { if (c === quote) quote = null; continue; }
    if (c === "'" || c === '"') { quote = c; continue; }
    if (c === "(") {
      const before = s.slice(Math.max(0, i - 40), i);
      stack.push({ call: /[A-Za-z_][A-Za-z0-9_]*\s*$/.test(before) && !/\b(in|values|as|on|using|exists|from|join|select|where|table|view|index|into)\s*$/i.test(before), args: 1, empty: true });
    } else if (c === ")") {
      const f = stack.pop();
      if (f && f.call && !f.empty && f.args > most) most = f.args;
    } else if (stack.length) {
      const top = stack[stack.length - 1];
      if (c === ",") top.args++;
      else if (!/\s/.test(c)) top.empty = false;
    }
  }
  return most;
}

// the most selects joined at one level of a statement, counted outside quotes
function mostTerms(s) {
  const level = [1];
  let most = 1;
  for (const [t] of s.matchAll(/'[^']*'|"[^"]*"|[();]|\b(?:union|intersect|except)\b/gi)) {
    if (t === "(") level.push(1);
    else if (t === ")") { if (level.length > 1) level.pop(); }
    else if (t === ";") level.splice(0, level.length, 1);
    else if (/^[a-z]/i.test(t)) most = Math.max(most, ++level[level.length - 1]);
  }
  return most;
}

function checkLimits(db, statement, bindings) {
  const terms = mostTerms(statement);
  if (terms > LIMITS.compound) passed("compound", statement, terms);
  if (statement.length > LIMITS.statement) passed("statement", statement, statement.length);
  if (bindings.length > LIMITS.bound) passed("bound", statement, bindings.length);
  const args = mostArgs(statement);
  if (args > LIMITS.functionArgs) passed("functionArgs", statement, args);
  if (/\b(like|glob)\b/i.test(statement)) {
    for (const m of statement.matchAll(/\b(?:like|glob)\s+'((?:[^']|'')*)'/gi)) if (Buffer.byteLength(m[1]) > LIMITS.pattern) passed("pattern", statement, Buffer.byteLength(m[1]));
    for (const b of bindings) if (typeof b === "string" && /\b(like|glob)\s+\?/i.test(statement) && Buffer.byteLength(b) > LIMITS.pattern) passed("pattern", statement, Buffer.byteLength(b));
  }
}

function open(p) {
  const db = new Database(p, { readwrite: true, create: true, safeIntegers: false });
  // a database the platform could not hold is said at once: its tables past the column limit
  for (const [name] of db.query("select name from sqlite_master where type = 'table'").values()) {
    const n = db.query("select count(*) from pragma_table_info(?)").values(name)[0][0];
    if (n > LIMITS.columns) passed("columns", "table " + name, n);
  }
  const out = (v) => (v instanceof Uint8Array ? v.buffer.slice(v.byteOffset, v.byteOffset + v.byteLength) : v);
  function exec(statement, ...bindings) {
    if (REFUSED.test(statement)) throw new Error("Durable Object SQL refuses: " + statement.trim().split(/\s+/)[0].toUpperCase() + " (a transaction is transactionSync)");
    checkLimits(db, statement, bindings);
    for (const b of bindings) {
      const ok = b === null || typeof b === "number" || typeof b === "string" || b instanceof ArrayBuffer;
      if (!ok) throw new Error("Durable Object SQL cannot bind a " + (typeof b === "bigint" ? "bigint" : typeof b));
    }
    let rows = [];
    const st = db.prepare(statement);
    const columnNames = st.columnNames.slice();
    try {
      if (columnNames.length > 0) rows = st.values(...bindings).map((r) => r.map(out));
      else if (bindings.length === 0) db.exec(statement);  // a statement without columns may be several, as the platform runs them
      else st.run(...bindings);
    } finally { st.finalize(); }
    // a table made past the column limit is one the platform would not have made
    for (const m of statement.matchAll(/create\s+(?:temp\s+|temporary\s+)?table\s+(?:if\s+not\s+exists\s+)?("(?:[^"]|"")+"|\w+)/gi)) {
      const name = m[1].replace(/^"|"$/g, "").replace(/""/g, '"');
      const n = db.query("select count(*) from pragma_table_info(?)").values(name)[0][0];
      if (n > LIMITS.columns) passed("columns", "create table " + name, n);
    }
    return {
      raw: () => rows[Symbol.iterator](),
      toArray: () => rows.slice(),
      columnNames,
    };
  }
  let depth = 0;
  function transactionSync(fn) {
    if (depth > 0) return fn();
    db.exec("begin");
    depth++;
    try { const r = fn(); db.exec("commit"); return r; }
    catch (e) { try { db.exec("rollback"); } catch (_) { } throw e; }
    finally { depth--; }
  }
  return { sql: { exec }, transactionSync, close: () => db.close() };
}

module.exports = { open };
