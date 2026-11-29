// A Durable Object's database, as its ctx.storage.sql and ctx.storage.transactionSync answer, over a local file: for
// holding storage.js's durableStorage to the file backend on this machine, with no Worker. It keeps the platform's
// rules where they differ from bun:sqlite's (developers.cloudflare.com/durable-objects/api/sqlite-storage-api):
// every number comes back a number, never a bigint, so an integer and a whole real look alike and an integer past 2^53
// loses its digits; a blob comes back an ArrayBuffer; exec refuses a transaction statement (a transaction is
// transactionSync, rolled back by a throw) and ATTACH, which the platform does not have; a binding is a number,
// a text, an ArrayBuffer or null.
"use strict";
const { Database } = require("bun:sqlite");

const REFUSED = /^\s*(begin|commit|end|rollback|savepoint|release|attach|detach|vacuum)\b/i;

function open(p) {
  const db = new Database(p, { readwrite: true, create: true, safeIntegers: false });
  const out = (v) => (v instanceof Uint8Array ? v.buffer.slice(v.byteOffset, v.byteOffset + v.byteLength) : v);
  function exec(statement, ...bindings) {
    if (REFUSED.test(statement)) throw new Error("Durable Object SQL refuses: " + statement.trim().split(/\s+/)[0].toUpperCase() + " (a transaction is transactionSync)");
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
