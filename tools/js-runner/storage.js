// The storage interface the sqlite:* registrations are answered through (registrations.js), and its two backends:
// files, through sqlite.js, and a Durable Object's own database, through ctx.storage.sql. The registrations decide
// nothing about where a database is; the host that registers them passes the backend it has.
//
// A backend answers:
//   read(p)               a connection a read asks on, each statement its own read transaction
//   write(p, work)        work(connection) between one begin and one commit; a throw rolls it back
//   dataVersion(p)        a number that moves when another connection commits to p
//   version(p)            the same as the store's writer sees it, so this backend's own commits do not move it
//   reserve(p, ask)       ask() with p's writer held from before it reads until its write commits, so no other
//                         process changes in between what it judges; released where it writes nothing
//   scratch(schema, statement, ps)   rows of statement over an empty database schema was run on
//   commits(p)            the store's identity, which every commit moves: its header's file change counter as text,
//                         -1 where there is no file, a value that never repeats in WAL mode, where no commit moves it
//   scratchIf(schema, p, identity, rest, statement, ps)   scratch, where schema ends by taking the lock (begin
//                         immediate) and rest and statement run only while p's identity is the one given; else #moved
//   waits                 whether a reply cannot be waited for inside a call (settled in registrations.js)
//   fresh(p), install(build, p), copy(from, to), replace(build, p), unwatch(p)   whole databases, as files
// A connection answers rows(statement, ps, hashIsNull), exec(statement, ps, hashIsNull), prepare(statement) -> { run(ps),
// close() }
// and changes(). Every value a connection answers is the text SQLite gives it: an integer in decimal, a real as SQLite
// prints one (%!.15g), a blob as UTF-8 and NULL as #, as every host hands lambda.
"use strict";

// ---- values -------------------------------------------------------------------------------------------------

function realText(v) {
  if (!Number.isFinite(v)) return v > 0 ? "Inf" : v < 0 ? "-Inf" : "NaN";
  // SQLite takes an exponent below -4, where toPrecision goes on to -6
  const e = v.toExponential(14);
  let s = Number(e.slice(e.indexOf("e") + 1)) < -4 ? e : v.toPrecision(15);
  if (s.indexOf("e") >= 0) {
    let [m, e] = s.split("e");
    if (m.indexOf(".") >= 0) m = m.replace(/0+$/, "").replace(/\.$/, ".0"); else m += ".0";
    return m + "e" + (e[0] === "-" ? "-" : "+") + e.replace(/^[+-]/, "").padStart(2, "0");
  }
  if (s.indexOf(".") >= 0) s = s.replace(/0+$/, "").replace(/\.$/, ".0"); else s += ".0";
  return s;
}

const utf8 = new TextDecoder("utf-8");

// a value as sqlite.js gives it: an integer is a bigint, so a real is always a number
function fileText(v) {
  if (v === null || v === undefined) return "#";
  if (typeof v === "bigint") return v.toString();
  if (typeof v === "number") return realText(v);
  if (v instanceof Uint8Array) return utf8.decode(v);
  return String(v);
}

// a value as a Durable Object gives it: every number is a number, so an integer and a whole real look alike. A whole
// number is spelled as an integer: a REAL column holding a whole value is read as "5" where SQLite prints "5.0".
// A number past 2^53 has already lost its digits on the way out (the platform's own limit, its documentation says).
function durableText(v) {
  if (v === null || v === undefined) return "#";
  if (typeof v === "number") return Number.isInteger(v) ? BigInt(v).toString() : realText(v);
  if (v instanceof ArrayBuffer) return utf8.decode(new Uint8Array(v));
  if (ArrayBuffer.isView(v)) return utf8.decode(v);
  return String(v);
}

function bind(ps, hashIsNull) {
  return ps.map((v) => {
    if (Array.isArray(v)) throw new Error("a sequence where a value belongs");
    if (hashIsNull && v === "#") return null;
    return v;
  });
}

// a Durable Object binds a number, not a bigint
function durableBind(ps, hashIsNull) {
  return bind(ps, hashIsNull).map((v) => {
    if (typeof v !== "bigint") return v;
    if (v > BigInt(Number.MAX_SAFE_INTEGER) || v < BigInt(Number.MIN_SAFE_INTEGER)) throw new Error("a number past 2^53, which a Durable Object cannot bind: " + v);
    return Number(v);
  });
}

// ---- files --------------------------------------------------------------------------------------------------

// kept names the store whose writer stays open between its writes, the one a host serves: opened for each write, it
// would read the store's schema again every time. Any other database is opened for a write and closed after it.
function fileStorage(kept) {
  const fs = require("fs");
  const { Database } = require("./sqlite.js");
  // Another process can be writing to the same store: a statement waits that long for it, on every host alike.
  const open = (p, readOnly) => {
    const db = readOnly
      ? new Database(p, { readonly: true, safeIntegers: true })
      : new Database(p, { readwrite: true, create: true, safeIntegers: true });
    db.exec("pragma busy_timeout = 30000");
    return db;
  };
  const connection = (db) => ({
    rows: (statement, ps, hashIsNull) => db.query(statement).values(...bind(ps, hashIsNull)).map((r) => r.map(fileText)),
    exec: (statement, ps, hashIsNull = true) => { if (ps && ps.length > 0) db.query(statement).run(...bind(ps, hashIsNull)); else db.exec(statement); },
    // a connection with a statement still prepared stays open past its close, and holds its file
    prepare: (statement) => { const st = db.prepare(statement); return { run: (ps) => st.run(...bind(ps, true)), close: () => st.finalize() }; },
    changes: () => db.query("select total_changes()").values()[0][0],
  });
  // PRAGMA data_version moves when ANOTHER connection commits, so it is asked on a connection kept read-only, one per
  // path, closed before its file is removed or renamed; a read asks on it too, each statement its own read
  // transaction, so it sees every commit before it (opened for each statement, a store of hundreds of tables read its
  // schema again every time, and orient over a large app's store took 47 s where it takes 12)
  const WATCHED = new Map();
  const watched = (p) => {
    let db = WATCHED.get(p);
    if (!db) { db = open(p, true); WATCHED.set(p, db); }
    return db;
  };
  // The reads of one call share a read transaction: outside one, SQLite locks and unlocks the file and reads its header
  // for every statement, which is most of what a read by key costs. A transaction ends with its call, before any write,
  // since a commit waits for its readers, and after SHARED ms, so a long call keeps no writer waiting for long.
  const SHARED = 100;
  let calls = 0;
  const begun = new Map();
  const release = () => { for (const db of begun.keys()) db.exec("commit"); begun.clear(); };
  const shared = (db) => {
    if (calls === 0) return db;
    const since = begun.get(db), now = Date.now();
    if (since !== undefined && now - since > SHARED) { begun.delete(db); db.exec("commit"); }
    if (!begun.has(db)) { db.exec("begin"); begun.set(db, now); }
    return db;
  };
  const unwatch = (p) => {
    const db = WATCHED.get(p);
    if (db) { release(); WATCHED.delete(p); try { db.close(); } catch (_) { } }
  };
  let writer = null, held = false;
  const writing = () => (writer = writer || open(kept, false));
  const within = (db, begin, work) => {
    if (begin) db.exec("begin");
    try { const out = work(connection(db)); db.exec("commit"); return out; }
    catch (e) { try { db.exec("rollback"); } catch (_) { } throw e; }
  };
  const gone = (p) => { for (const f of [p, p + "-wal", p + "-shm", p + "-journal"]) fs.rmSync(f, { force: true }); };
  let unique = 0;
  const headerOpen = (p) => {
    try { return fs.statSync(p).isFile() ? fs.openSync(p, "r") : null; } catch (e) { if (e.code === "ENOENT") return null; throw e; }
  };
  const identity = (fd) => {
    if (fd === null) return "-1";
    const h = Buffer.alloc(100);
    let n = 0;
    for (let k; n < 100 && (k = fs.readSync(fd, h, n, 100 - n, n)) > 0; ) n += k;
    if (n < 100) return "-1";
    if (h[18] === 2 || h[19] === 2) return "wal:" + process.hrtime.bigint() + ":" + (++unique);
    return String(h.readUInt32BE(24));
  };
  const commits = (p) => { const fd = headerOpen(p); try { return identity(fd); } finally { if (fd !== null) fs.closeSync(fd); } };
  return {
    read: (p) => connection(shared(watched(p))),
    during: (work) => { calls++; try { return work(); } finally { if (--calls === 0) release(); } },
    write: (p, work) => {
      release();
      if (p === kept) { const begin = !held; held = false; return within(writing(), begin, work); }
      const db = open(p, false);
      try { return within(db, true, work); } finally { db.close(); }
    },
    version: (p) => BigInt((p === kept ? writing() : watched(p)).query("pragma data_version").values()[0][0]),
    reserve: (p, ask) => {
      if (p !== kept) return ask();
      release();
      const db = writing();
      db.exec("begin immediate");
      held = true;
      try { return ask(); } finally { if (held) { held = false; db.exec("rollback"); } }
    },
    dataVersion: (p) => BigInt(watched(p).query("pragma data_version").values()[0][0]),
    scratch: (schema, statement, ps) => {
      const db = open(":memory:", false);
      try { db.exec(schema); return connection(db).rows(statement, ps, false); } finally { db.close(); }
    },
    commits,
    // the header is read through a handle opened before the lock and closed after the connection: closing a file on a
    // POSIX system releases every lock the process holds on it, SQLite's among them
    scratchIf: (schema, p, want, rest, statement, ps) => {
      const fd = headerOpen(p);
      try {
        const db = open(":memory:", false);
        try {
          db.exec(schema);
          if (identity(fd) !== want) { db.exec("rollback"); return "#moved"; }
          db.exec(rest);
          return connection(db).rows(statement, ps, false);
        } finally { db.close(); }
      } finally { if (fd !== null) fs.closeSync(fd); }
    },
    fresh: (p) => { unwatch(p); gone(p); fs.rmSync(p + ".commits", { force: true }); return p; },
    install: (build, p) => {
      if (fs.existsSync(p)) throw new Error("sqlite:install refuses: " + p + " exists; a store that exists is changed in place, never overwritten by a fresh build");
      unwatch(build); unwatch(p);
      fs.renameSync(build, p);
      return p;
    },
    copy: (from, to) => {
      if (from === to || !fs.existsSync(from)) throw new Error("sqlite:copy refuses: nothing to copy from " + from + " to " + to);
      unwatch(to);
      gone(to);
      const db = open(from, true);
      try { db.query("vacuum into ?").run(to); } finally { db.close(); }
      return to;
    },
    replace: (build, p) => {
      unwatch(build); unwatch(p); unwatch(p + ".prior");
      if (fs.existsSync(p)) {
        fs.rmSync(p + ".prior", { force: true });
        fs.renameSync(p, p + ".prior");
      }
      fs.renameSync(build, p);
      return p;
    },
    unwatch,
  };
}

// ---- a Durable Object's database --------------------------------------------------------------------------

// sql and transactionSync are the Durable Object's ctx.storage.sql and ctx.storage.transactionSync; storePath is the
// name the store's cells give its database (state:store_db), the one path this backend answers itself. Any other path
// goes to `others`, a backend for the databases the host has besides (none in a Worker, so null there).
function durableStorage(sql, transactionSync, storePath, others) {
  const same = (p) => norm(p) === norm(storePath);
  const elsewhere = (what, p) => {
    if (others) return others;
    throw new Error(what + ": " + p + " is not this Durable Object's database, and this host has no other");
  };
  const refuse = (what, p) => { throw new Error(what + " refuses: " + p + " is a Durable Object's database, changed in place and never as a file"); };
  const all = (statement, ps) => Array.from(sql.exec(statement, ...ps).raw());
  const connection = {
    rows: (statement, ps, hashIsNull) => all(statement, durableBind(ps, hashIsNull)).map((r) => r.map(durableText)),
    exec: (statement, ps, hashIsNull = true) => { all(statement, durableBind(ps || [], hashIsNull)); },
    prepare: (statement) => ({ run: (ps) => { all(statement, durableBind(ps, true)); }, close: () => { } }),
    changes: () => BigInt(all("select total_changes()", [])[0][0]),
  };
  return {
    // a call here is one synchronous turn of the object, and a reply comes in a later one
    waits: true,
    read: (p) => (same(p) ? connection : elsewhere("sqlite:query", p).read(p)),
    write: (p, work) => (same(p) ? transactionSync(() => work(connection)) : elsewhere("sqlite:exec", p).write(p, work)),
    // only this object writes its database, so no other connection ever commits to it
    dataVersion: (p) => (same(p) ? 0n : elsewhere("sqlite:data_version", p).dataVersion(p)),
    version: (p) => (same(p) ? 0n : elsewhere("sqlite:data_version", p).version(p)),
    reserve: (p, ask) => ask(),
    during: (work) => work(),
    // a scratch database attaching this store would read it as a file, and a Durable Object's database is not one;
    // with no other database to make one in, the scratch is made in this one, in a transaction always rolled back, so
    // nothing it creates outlives the statement (a schema naming a table the store has is refused, not run over it)
    scratch: (schema, statement, ps) => {
      if (attaches(schema, storePath)) throw new Error("sqlite:scratch: the schema attaches " + storePath + ", a Durable Object's database, which no other database can attach");
      if (/\battach\b/i.test(schema)) return elsewhere("sqlite:scratch", ":memory:").scratch(schema, statement, ps);
      if (others) return others.scratch(schema, statement, ps);
      for (const t of String(schema).match(/create\s+(?:temp\s+|temporary\s+)?table\s+(?:if\s+not\s+exists\s+)?("[^"]+"|\w+)/gi) || []) {
        const name = t.replace(/.*\s/, "").replace(/^"|"$/g, "");
        if (all("select 1 from sqlite_master where name = ?", [name]).length > 0) throw new Error("sqlite:scratch: the schema creates " + name + ", which this Durable Object's store already has");
      }
      try {
        transactionSync(() => { connection.exec(schema, []); throw new Unwritten(connection.rows(statement, ps, false)); });
      } catch (e) {
        if (e instanceof Unwritten) return e.answer;
        throw e;
      }
      throw new Error("sqlite:scratch: the scratch transaction answered nothing");
    },
    // only this object writes its database, so no other commit can come between a check's read and its put
    commits: (p) => (same(p) ? "0" : elsewhere("sqlite:commits", p).commits(p)),
    scratchIf: (schema, p, identity, rest, statement, ps) => {
      if (attaches(schema, storePath)) throw new Error("sqlite:scratch_if: the schema attaches " + storePath + ", a Durable Object's database, which no other database can attach");
      return elsewhere("sqlite:scratch_if", ":memory:").scratchIf(schema, p, identity, rest, statement, ps);
    },
    fresh: (p) => (same(p) ? refuse("sqlite:fresh", p) : elsewhere("sqlite:fresh", p).fresh(p)),
    install: (build, p) => (same(p) || same(build) ? refuse("sqlite:install", p) : elsewhere("sqlite:install", p).install(build, p)),
    copy: (from, to) => (same(from) || same(to) ? refuse("sqlite:copy", same(from) ? from : to) : elsewhere("sqlite:copy", from).copy(from, to)),
    replace: (build, p) => (same(p) || same(build) ? refuse("sqlite:replace", p) : elsewhere("sqlite:replace", p).replace(build, p)),
    unwatch: (p) => { if (!same(p) && others) others.unwatch(p); },
  };
}

const norm = (p) => String(p).replace(/\\/g, "/").replace(/\/+$/, "").toLowerCase();
const attaches = (schema, p) => {
  const want = norm(p);
  return (String(schema).match(/attach\s+'((?:[^']|'')*)'/gi) || []).some((a) => norm(a.replace(/attach\s+'((?:[^']|'')*)'/i, "$1").replace(/''/g, "'")) === want);
};

// ---- the steps of a program ----------------------------------------------------------------------------------

// rows-and-answer: a program's steps in order on one connection, as Registrations.java's program: exec, put, rows, fix,
// refuse and deny, each optionally guarded by a select. A put is an exec whose values are stored as they are, # among them
function runSteps(c, steps, A, text) {
  const answers = [], denied = [];
  let n = 0;
  for (const step of steps) {
    n++;
    const s = A.seq(step);
    const kind = text(s[0]), statement = text(s[1]);
    const ps = s.length > 2 ? A.seq(s[2]) : [];
    const guard = s.length > 3 && kind !== "fix" ? text(s[3]) : "";
    try {
      if (guard !== "" && c.rows(guard, [], true).length === 0) { answers.push([]); continue; }
      if (kind === "exec" || kind === "put") {
        const was = c.changes();
        c.exec(statement, ps, kind === "exec");
        answers.push(c.changes() - was);
      } else if (kind === "rows") {
        answers.push(c.rows(statement, ps, true));
      } else if (kind === "fix") {
        const was = c.changes();
        const st = c.prepare(statement);
        try { for (let before = -1n; before !== c.changes(); ) { before = c.changes(); st.run(ps); } } finally { st.close(); }
        answers.push(c.changes() - was);
      } else if (kind === "refuse") {
        const rows = c.rows(statement, ps, true);
        if (rows.length > 0) return ["refused", BigInt(n), rows];
        answers.push(rows);
      } else if (kind === "deny") {
        const rows = c.rows(statement, ps, true);
        answers.push(rows);
        if (rows.length > 0) denied.push([BigInt(n), rows]);
      } else {
        throw new Error("no step of kind " + kind);
      }
    } catch (e) {
      throw new Error("sqlite:program, step " + n + " (" + kind + "): " + e.message + " -- " + statement.substring(0, 300));
    }
  }
  if (denied.length > 0) return ["denied", denied];
  return ["committed", answers];
}

// a program that does not commit answers what it found and leaves the database as it was
class Unwritten { constructor(answer) { this.answer = answer; } }
function program(store, p, steps, A, text) {
  try {
    return store.write(p, (c) => {
      const out = runSteps(c, steps, A, text);
      if (out[0] !== "committed") throw new Unwritten(out);
      return out;
    });
  } catch (e) {
    if (e instanceof Unwritten) return e.answer;
    throw e;
  }
}

module.exports = { fileStorage, durableStorage, program, realText, fileText, durableText };
