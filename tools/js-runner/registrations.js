// The platform's registrations, a peer of tools/java-runner/Registrations.java: one body for each Function that
// metamodel/resolution.md declares with Definition Origin 'registered' and lambda applies, written from its row
// there. Each is outside D (a clock, a file, entropy, a database engine), which is why it is registered and not
// defined (AREST.tex Def. 9); a body that decides more than its row says is meaning in the host.
//
// A write call is one transaction: it commits whole or leaves the database as it was (Backus 14.3.1).
"use strict";
const fs = require("fs");
const nodePath = require("path");
const crypto = require("crypto");
const storage = require("./storage.js");
const A = require("./arest.js");

const KEY = "AREST_MASTER_KEY";

function text(x) {
  if (Array.isArray(x)) throw new Error("a sequence where a text belongs");
  return typeof x === "string" ? x : String(x);
}
const present = (s) => s !== undefined && s !== null && s !== "";
const sha256 = (b) => crypto.createHash("sha256").update(b).digest();

// The master key: the environment's, else the AREST_MASTER_KEY line of the .env beside the lambda, a dev key kept on
// disk in plaintext. Never printed. An agent that holds the key (as git asks a credential helper, or
// a key in pageant) goes before the file.
function masterKey(root) {
  if (present(process.env[KEY])) return process.env[KEY];
  const p = nodePath.join(root, ".env");
  if (!fs.existsSync(p)) return undefined;
  for (const line of fs.readFileSync(p, "utf8").split(/\r?\n/)) {
    const m = /^\s*AREST_MASTER_KEY\s*=(.*)$/.exec(line);
    if (!m) continue;
    let v = m[1].trim();
    if (v.length > 1 && ((v.startsWith('"') && v.endsWith('"')) || (v.startsWith("'") && v.endsWith("'")))) v = v.slice(1, -1);
    return present(v) ? v : undefined;
  }
  return undefined;
}

function register(lambdaPath, lambdaText, store) {
  STORE = store || defaultStorage();
  const root = nodePath.dirname(nodePath.resolve(lambdaPath)).replace(/\\/g, "/");
  ROOT = root;
  const reg = A.register;

  // sequence -> text: now, ISO 8601 in UTC
  reg("clock", () => new Date().toISOString());
  // number-pair -> number: <x, s> to x at scale s, half away from zero
  reg("round", round);

  // path -> name-list; path -> text; path-and-text -> path, written beside itself and moved in, so a reader
  // never meets half of it
  reg("fs:dir", (x) => {
    const p = text(x);
    let names;
    try { names = fs.readdirSync(p); } catch (e) { throw new Error("fs:dir: not a directory: " + p); }
    return names;
  });
  reg("fs:read", (x) => fs.readFileSync(text(x), "utf8"));
  // path -> path: the directory and its parents, made where they are not (the copy compile:csdp_check1 checks a draft over)
  reg("fs:mkdir", (x) => { const p = text(x); fs.mkdirSync(p, { recursive: true }); return p; });
  reg("fs:write", (x) => {
    const p = text(A.at(x, 0));
    fs.writeFileSync(p + ".build", text(A.at(x, 1)), "utf8");
    fs.renameSync(p + ".build", p);
    return p;
  });
  // text -> cell-list: a carrier read as cells, registering nothing
  reg("carrier:cells", (x) => A.cells(text(x)));
  // object -> path: the directory the composition's lambda was read from
  reg("module:root", () => root);
  // object -> text: the lambda file's text as this host read it when it loaded its definitions (a loader that hands
  // lambda to another evaluator, as wasm.js does, gives the text it handed)
  reg("module:text", () => {
    const t = lambdaText !== undefined ? lambdaText : A.LOADED.get(lambdaPath);
    if (t === undefined) throw new Error("module:text: no lambda was loaded from " + lambdaPath);
    return t;
  });
  // object -> identifier: the storage engine this host provides
  reg("storage:engine", () => "sqlite");

  // text -> digest: SHA-256, hex
  reg("crypt:digest", (x) => sha256(Buffer.from(text(x), "utf8")).toString("hex"));
  // text -> text: the base64 of its UTF-8 bytes
  reg("text:base64", (x) => Buffer.from(text(x), "utf8").toString("base64"));
  // AES-256-GCM under the SHA-256 of the key's text, as one text atom: base64 of iv (12) || tag (16) || ciphertext
  reg("crypt:encrypt", encrypt);
  reg("crypt:decrypt", decrypt);
  // env-path -> key-fingerprint: a new key appended to the file, never answered; refused where a key is set or
  // already in the file
  reg("crypt:genkey", genkey);
  // object -> boolean: whether the platform holds a key
  reg("crypt:keyed", () => (present(masterKey(root)) ? "T" : "F"));
  // type-and-value-and-store -> text: lambda's hook:write under the key
  reg("hook:seal", (x) => {
    const key = masterKey(root);
    if (!present(key)) throw new Error("hook:seal: there is no " + KEY + " to store a value through a Function with");
    return A.Ev("hook:write", [key, A.at(x, 0), A.at(x, 1), A.at(x, 2)]);
  });

  // the database engine, through the storage the host passed (storage.js): files here, a Durable Object's own
  // database in a Worker
  reg("sqlite:exec", (x) => {
    const p = text(A.at(x, 0));
    STORE.write(p, (c) => { c.exec(text(A.at(x, 1)), []); return null; });
    return p;
  });
  reg("sqlite:run", run);
  reg("sqlite:query", (x) => {
    // a failed read names its statement, as sqlite:program's error names its step's
    const q = text(A.at(x, 1));
    try { return STORE.read(text(A.at(x, 0))).rows(q, A.seq(A.at(x, 2)), false); }
    catch (e) { throw new Error("sqlite:query: " + e.message + " -- " + q.slice(0, 300).replace(/\n/g, " ")); }
  });
  reg("sqlite:scratch", (x) => STORE.scratch(text(A.at(x, 0)), text(A.at(x, 1)), A.seq(A.at(x, 2))));
  reg("sqlite:program", (x) => storage.program(STORE, text(A.at(x, 0)), A.seq(A.at(x, 1)), A, text));
  reg("sqlite:data_version", (x) => STORE.dataVersion(text(x)));
  reg("sqlite:commits", (x) => STORE.commits(text(x)));
  reg("sqlite:scratch_if", (x) => STORE.scratchIf(text(A.at(x, 0)), text(A.at(x, 1)), text(A.at(x, 2)), text(A.at(x, 3)), text(A.at(x, 4)), A.seq(A.at(x, 5))));
  reg("sqlite:fresh", (x) => STORE.fresh(text(x)));
  reg("sqlite:install", (x) => STORE.install(text(A.at(x, 0)), text(A.at(x, 1))));
  reg("sqlite:copy", (x) => STORE.copy(text(A.at(x, 0)), text(A.at(x, 1))));
  reg("sqlite:replace", (x) => STORE.replace(text(A.at(x, 0)), text(A.at(x, 1))));
}

// ---- the number --------------------------------------------------------------------------------------------

function round(x) {
  const v = A.at(x, 0), s = A.at(x, 1);
  if (typeof v !== "bigint") throw new Error("round on non-number");
  if (typeof s !== "bigint") throw new Error("round to a non-integer scale");
  if (s >= 0n) return v;
  // a 64-bit number is under half of 10^20, so it rounds to 0 there and beyond
  if (s <= -20n) return 0n;
  const pow = 10n ** -s;
  let q = v / pow;
  const r = v % pow;
  if ((r < 0n ? -r : r) * 2n >= pow) q += v < 0n ? -1n : 1n;
  return A.num(q * pow);
}

// ---- crypt --------------------------------------------------------------------------------------------------

function encrypt(x) {
  const iv = crypto.randomBytes(12);
  const c = crypto.createCipheriv("aes-256-gcm", sha256(Buffer.from(text(A.at(x, 0)), "utf8")), iv);
  const body = Buffer.concat([c.update(Buffer.from(text(A.at(x, 1)), "utf8")), c.final()]);
  return Buffer.concat([iv, c.getAuthTag(), body]).toString("base64");
}

function decrypt(x) {
  const all = Buffer.from(text(A.at(x, 1)), "base64");
  if (all.length < 28) throw new Error("crypt:decrypt on a ciphertext shorter than its iv and tag");
  const d = crypto.createDecipheriv("aes-256-gcm", sha256(Buffer.from(text(A.at(x, 0)), "utf8")), all.subarray(0, 12));
  d.setAuthTag(all.subarray(12, 28));
  try { return Buffer.concat([d.update(all.subarray(28)), d.final()]).toString("utf8"); }
  catch (e) { throw new Error("crypt:decrypt: " + e.message); }
}

function genkey(x) {
  const p = text(x);
  if (present(process.env[KEY])) throw new Error("crypt:genkey refuses: " + KEY + " is already set in the environment");
  const had = fs.existsSync(p) ? fs.readFileSync(p, "utf8") : "";
  if (new RegExp("^\\s*" + KEY + "\\s*=", "m").test(had)) throw new Error("crypt:genkey refuses: " + KEY + " is already in " + p);
  const key = crypto.randomBytes(32).toString("base64");
  fs.appendFileSync(p, (had === "" || had.endsWith("\n") ? "" : "\n") + KEY + "=" + key + "\n", "utf8");
  return sha256(Buffer.from(key, "utf8")).toString("hex").substring(0, 12);
}

// ---- sqlite -------------------------------------------------------------------------------------------------

// the storage a host passes nothing for: files; or, with AREST_DURABLE_DB naming a database, that one answered as a
// Durable Object answers its own (durable-emulator.js), so the suites can hold the Worker's storage to the files'
let STORE = null;
// the lambda root register was given, where the dev key file is looked for
let ROOT = ".";
function defaultStorage() {
  const files = storage.fileStorage();
  // 1 names the database AREST_STORE_DB names, so a suite run over a store's database can be run over it as a Durable
  // Object's
  const durable = process.env.AREST_DURABLE_DB === "1" ? process.env.AREST_STORE_DB : process.env.AREST_DURABLE_DB;
  if (durable === undefined || durable === "") return files;
  const p = nodePath.resolve(durable).replace(/\\/g, "/");
  const object = require("./durable-emulator.js").open(p);
  return storage.durableStorage(object.sql, object.transactionSync, p, files);
}

// path-and-sql-and-rows -> number: one prepared statement per row, # bound as NULL, the count of rows run
function run(x) {
  const p = text(A.at(x, 0)), statement = text(A.at(x, 1)), rows = A.seq(A.at(x, 2));
  return STORE.write(p, (c) => {
    const st = c.prepare(statement);
    try {
      let n = 0;
      for (const r of rows) {
        try { st.run(A.seq(r)); }
        catch (e) { throw new Error(e.message + " -- row " + (n + 1) + " of " + rows.length); }
        n++;
      }
      return BigInt(n);
    } finally { st.close(); }
  });
}

const unwatch = (p) => { if (STORE) STORE.unwatch(p); };

// masterKey: the key a host holds, for the host's own call that passes it to lambda (serve.js, perform:auth_headers)
module.exports = { register, unwatch, masterKey: () => masterKey(ROOT) };
