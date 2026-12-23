// SQLite as the hosts' JavaScript asks it: Bun's own, or Node's (from 22.16) in the same shape. A statement's rows are
// arrays and its integers bigints.
"use strict";

function nodeDatabase() {
  const { DatabaseSync } = require("node:sqlite");
  // Node takes a parameter written ?1 for a named one
  const given = (statement, ps) => {
    if (!/\?\d/.test(statement)) return ps;
    const used = new Set(statement.match(/\?\d+/g));
    return [Object.fromEntries(ps.map((v, i) => ["?" + (i + 1), v]).filter(([n]) => used.has(n)))];
  };
  return class Database {
    constructor(path, options) {
      this.db = new DatabaseSync(path, { readOnly: options.readonly === true });
      this.kept = new Map();
    }
    prepare(statement) {
      const st = this.db.prepare(statement);
      st.setReadBigInts(true);
      st.setReturnArrays(true);
      return { values: (...ps) => st.all(...given(statement, ps)), run: (...ps) => st.run(...given(statement, ps)), finalize() { } };
    }
    query(statement) {
      let st = this.kept.get(statement);
      if (!st) this.kept.set(statement, st = this.prepare(statement));
      return st;
    }
    exec(statement) { this.db.exec(statement); }
    close() { this.db.close(); }
  };
}

module.exports = { Database: process.versions.bun ? require("bun:sqlite").Database : nodeDatabase() };
