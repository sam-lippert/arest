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

// The master key: the AREST_MASTER_KEY line of the .env in the app's own package (app:package), else the environment's,
// else that line of the .env beside the lambda, a dev key kept on disk in plaintext. Never printed. An agent that holds
// the key (as git asks a credential helper, or a key in pageant) goes before the files.
function masterKey(root) {
  const own = CORE.has("app:package") ? keyIn(text(CORE.Ev("app:package", ""))) : undefined;
  return present(own) ? own : present(process.env[KEY]) ? process.env[KEY] : keyIn(root);
}

function keyIn(dir) {
  const p = nodePath.join(dir, ".env");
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

function register(lambdaPath, lambdaText, store, kept, evaluator = A) {
  STORE = store || defaultStorage(kept);
  CORE = evaluator;
  const root = nodePath.dirname(nodePath.resolve(lambdaPath)).replace(/\\/g, "/");
  ROOT = root;
  const reg = A.register;
  // one that reads or changes what is outside a call: a call applied again is given the answer it had (settled)
  const world = (name, f) => reg(name, (x) => (CALL ? answered(CALL, name, x, f) : f(x)));

  // sequence -> text: now, ISO 8601 in UTC
  world("clock", () => new Date().toISOString());
  // number-pair -> number: <x, s> to x at scale s, half away from zero
  reg("round", round);

  // path -> name-list; path -> text; path-and-text -> path, written beside itself and moved in, so a reader
  // never meets half of it
  world("fs:dir", (x) => {
    const p = text(x);
    let names;
    try { names = fs.readdirSync(p); } catch (e) { throw new Error("fs:dir: not a directory: " + p); }
    return names;
  });
  world("fs:read", (x) => fs.readFileSync(text(x), "utf8"));
  // path -> path: the directory and its parents, made where they are not (the copy compile:csdp_check1 checks a draft over)
  world("fs:mkdir", (x) => { const p = text(x); fs.mkdirSync(p, { recursive: true }); return p; });
  world("fs:write", (x) => {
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
  // lambda to another evaluator, as host.js in tools/rust-host does, gives the text it handed)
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
  // AES-256-GCM under the SHA-256 of the key's text, as one text atom: base64 of iv (12) || tag (16) || ciphertext, the
  // iv drawn from the key and the text, so one text is one ciphertext
  reg("crypt:encrypt", encrypt);
  reg("crypt:decrypt", decrypt);
  // <path, offset, length> -> ciphertext: the value a package's .env holds at that place, sealed under this host's key.
  world("env:seal", envSeal);
  // env-path -> key-fingerprint: a new key appended to the file, never answered; refused where a key is set or
  // already in the file
  world("crypt:genkey", genkey);
  // <algorithm, key, text, signature> -> boolean: whether the signature is the text's under the public key, by RS256 or
  // ES256. The key is a JSON Web Key's text and the signature is in base64url, as a signed token and its issuer write
  // them (RFC 7515, 7517, 7518). A malformed signature is none, and so is any under a key the algorithm does not take.
  reg("crypt:verify", verify);
  // object -> boolean: whether the platform holds a key
  reg("crypt:keyed", () => (present(masterKey(root)) ? "T" : "F"));
  // <request, credential, wait> -> <status, text, address>: a request the core wrote, a JSON object, sent once with no
  // redirect followed, after so many milliseconds where a wait is given; the credential <header, encoding, the
  // connection's Secret Reference as the store holds it>, or none. The reference is opened here and nowhere else. Where
  // no answer came the status is 0 and the text says why: "not sent: " where this host cannot send the request, "not
  // reached: " where no connection was made, else it may have arrived. Nothing answered quotes the credential.
  world("fetch", fetch);
  // type-and-value-and-store -> text: lambda's hook:write under the key
  reg("hook:seal", (x) => {
    const key = masterKey(root);
    if (!present(key)) throw new Error("hook:seal: there is no " + KEY + " to store a value through a Function with");
    return A.Ev("hook:write", [key, A.at(x, 0), A.at(x, 1), A.at(x, 2)]);
  });

  // the database engine, through the storage the host passed (storage.js): files here, a Durable Object's own
  // database in a Worker
  world("sqlite:exec", (x) => {
    const p = text(A.at(x, 0));
    STORE.write(p, (c) => { c.exec(text(A.at(x, 1)), []); return null; });
    if (OBSERVER) OBSERVER([[]], []);
    return p;
  });
  world("sqlite:run", (x) => { const n = run(x); if (OBSERVER) OBSERVER([[]], []); return n; });
  world("sqlite:query", (x) => {
    // a failed read names its statement, as sqlite:program's error names its step's
    const q = text(A.at(x, 1));
    try { return STORE.read(text(A.at(x, 0))).rows(q, A.seq(A.at(x, 2)), false); }
    catch (e) { throw new Error("sqlite:query: " + e.message + " -- " + q.slice(0, 300).replace(/\n/g, " ")); }
  });
  world("sqlite:scratch", (x) => STORE.scratch(text(A.at(x, 0)), text(A.at(x, 1)), A.seq(A.at(x, 2))));
  world("sqlite:program", (x) => {
    const steps = A.seq(A.at(x, 1)), out = storage.program(STORE, text(A.at(x, 0)), steps, A, text);
    if (OBSERVER && out[0] === "committed") OBSERVER(steps, out[1]);
    return out;
  });
  world("sqlite:data_version", (x) => STORE.dataVersion(text(x)));
  world("sqlite:commits", (x) => STORE.commits(text(x)));
  world("sqlite:scratch_if", (x) => STORE.scratchIf(text(A.at(x, 0)), text(A.at(x, 1)), text(A.at(x, 2)), text(A.at(x, 3)), text(A.at(x, 4)), A.seq(A.at(x, 5))));
  world("sqlite:fresh", (x) => STORE.fresh(text(x)));
  world("sqlite:install", (x) => STORE.install(text(A.at(x, 0)), text(A.at(x, 1))));
  world("sqlite:copy", (x) => STORE.copy(text(A.at(x, 0)), text(A.at(x, 1))));
  world("sqlite:replace", (x) => STORE.replace(text(A.at(x, 0)), text(A.at(x, 1))));
}

// ---- a call that waits for a reply -------------------------------------------------------------------------------
//
// Where a reply cannot be waited for inside a call (a Durable Object, whose every call is one synchronous turn), the
// call stops at the request, and is applied again once the reply is there. Everything outside it that it read or
// changed is in its log, and answers what it answered: no statement runs twice and nothing is written twice. The rest
// of a call is lambda, which gives the same again. Each reply costs one more application of the call's lambda.

let CALL = null;
class Waiting extends Error { constructor() { super("a call waits for a reply"); } }
const waiting = (e) => e instanceof Waiting;
const equal = (a, b) => a === b || (Array.isArray(a) && Array.isArray(b) && a.length === b.length && a.every((v, i) => equal(v, b[i])));

function answered(call, name, x, f) {
  if (call.asks) throw new Waiting();
  if (call.at === call.log.length) { const out = f(x); call.log.push([name, x, out]); }
  const [was, given, out] = call.log[call.at++];
  if (was !== name || !equal(given, x)) throw new Error("a call applied again asked " + name + " where it had asked " + was);
  return out;
}

// what work answers, each request it sends waited for
async function settled(work) {
  if (!STORE.waits) return work();
  for (const log = []; ;) {
    const call = CALL = { log, at: 0, asks: null };
    let out;
    try { out = work(); } catch (e) { if (!call.asks) throw e; } finally { CALL = null; }
    if (!call.asks) return out;
    const { x, request } = call.asks;
    log.push(["fetch", x, [...await require("./reply.js").reply(request), request.url]]);
  }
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

function encrypt(x) { return sealed(text(A.at(x, 0)), Buffer.from(text(A.at(x, 1)), "utf8")); }

function sealed(key, plain) {
  const iv = crypto.createHmac("sha256", sha256(Buffer.from("iv " + key, "utf8"))).update(plain).digest().subarray(0, 12);
  const c = crypto.createCipheriv("aes-256-gcm", sha256(Buffer.from(key, "utf8")), iv);
  const body = Buffer.concat([c.update(plain), c.final()]);
  return Buffer.concat([iv, c.getAuthTag(), body]).toString("base64");
}

function envSeal(x) {
  const p = text(A.at(x, 0)), off = Number(text(A.at(x, 1))), len = Number(text(A.at(x, 2)));
  if (nodePath.basename(p) !== ".env") throw new Error("env:seal reads a file named .env and no other: " + p);
  const all = fs.readFileSync(p);
  if (off < 1 || len < 0 || off + len >= all.length || all[off - 1] !== 39 || all[off + len] !== 39)
    throw new Error("env:seal: " + p + " is not as it was compiled from; compile the app again");
  const key = masterKey(ROOT), plain = Buffer.from(all.subarray(off, off + len).toString("utf8").replaceAll("''", "'"), "utf8");
  if (!present(key)) throw new Error("env:seal: there is no " + KEY + " to store a value of " + p + " through crypt:encrypt");
  return sealed(key, plain);
}

function decrypt(x) {
  const all = Buffer.from(text(A.at(x, 1)), "base64");
  if (all.length < 28) throw new Error("crypt:decrypt on a ciphertext shorter than its iv and tag");
  const d = crypto.createDecipheriv("aes-256-gcm", sha256(Buffer.from(text(A.at(x, 0)), "utf8")), all.subarray(0, 12));
  d.setAuthTag(all.subarray(12, 28));
  try { return Buffer.concat([d.update(all.subarray(28)), d.final()]).toString("utf8"); }
  catch (e) { throw new Error("crypt:decrypt: " + e.message); }
}

// what base64url says without padding, and no other writing of it
function octets(s) {
  const b = Buffer.from(s, "base64url");
  if (b.toString("base64url") !== s) throw new Error("not base64url");
  return b;
}
// a number's bits, where its octets are as few as it takes
const bits = (b) => (b[0] ? 8 * b.length - (Math.clz32(b[0]) - 24) : 0);

function verify(operand) {
  const [algorithm, key, signed, signature] = [0, 1, 2, 3].map((i) => text(A.at(operand, i)));
  const rsa = algorithm === "RS256";
  if (!rsa && algorithm !== "ES256") throw new Error("crypt:verify: this host knows no algorithm " + algorithm);
  try {
    const { kty, crv, n, e, x, y } = JSON.parse(key);
    const size = rsa ? bits(octets(n)) : 0;
    if (rsa ? kty !== "RSA" || size < 2048 || size > 8192 || bits(octets(e)) === 0
      : kty !== "EC" || crv !== "P-256" || octets(x).length !== 32 || octets(y).length !== 32) return "F";
    const given = { key: rsa ? { kty, n, e } : { kty, crv, x, y }, format: "jwk", dsaEncoding: "ieee-p1363" };
    return crypto.verify("sha256", Buffer.from(signed, "utf8"), given, octets(signature)) ? "T" : "F";
  } catch (e) { return "F"; }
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

// ---- fetch --------------------------------------------------------------------------------------------------

// a value as a form writes it, as java.net.URLEncoder does
const formed = (v) => encodeURIComponent(String(v)).replace(/[!'()~]/g, (c) => "%" + c.charCodeAt(0).toString(16).toUpperCase()).replace(/%20/g, "+");
const rows = (v) => (Array.isArray(v) ? v.filter(Array.isArray) : []);

function fetch(x) {
  let url = "";
  const not = (why) => ["0", why, url];
  let req;
  try { req = JSON.parse(text(A.at(x, 0))); } catch (e) { return not("not sent: the request is not JSON"); }
  if (req === null || typeof req !== "object" || Array.isArray(req)) return not("not sent: the request is not a JSON object");
  const address = String(req.address);
  const query = rows(req.params).filter((p) => p.length > 1 && p[1] !== null).map(([n, v]) => formed(n) + "=" + formed(v)).join("&");
  url = address + (query === "" ? "" : (address.includes("?") ? "&" : "?") + query);
  const headers = rows(req.headers).map(([n, v]) => [String(n), v === undefined || v === null ? "" : String(v)]);
  const [name, encoding, sealed] = A.seq(A.at(x, 1)).map(text);
  let opened = [];
  if (present(sealed) && sealed !== "#") {
    const key = masterKey(ROOT);
    if (!present(key)) return not("not sent: this host holds no " + KEY + " to open the connection's Secret Reference");
    let plain;
    try { plain = decrypt([key, sealed]); }
    catch (e) { return not("not sent: the connection's Secret Reference does not open under this host's " + KEY); }
    opened = [plain];
    if (encoding === "base64") plain = Buffer.from(plain, "utf8").toString("base64");
    else if (present(encoding) && encoding !== "#") return not("not sent: the credential encoding the connection declares, " + encoding + ", is not one written");
    const named = headers.filter((h) => h[0].toLowerCase() === name.toLowerCase());
    for (const h of named) h[1] = h[1] === "" ? plain : h[1] + " " + plain;
    if (named.length === 0) headers.push([name, plain]);
    opened = [plain, ...opened].filter(present);
  }
  const body = req.body === undefined || req.body === null || String(req.body) === "" ? undefined : String(req.body);
  if (body !== undefined && !headers.some((h) => h[0].toLowerCase() === "content-type")) headers.push(["Content-Type", "text/plain;charset=UTF-8"]);
  // what refuses a header may quote its value, which may be the credential
  const sent = new Headers();
  try { new URL(url); for (const [n, v] of headers) sent.set(n, v); } catch (e) { return not("not sent: invalid HTTP request"); }
  const request = { method: req.method === undefined || req.method === null ? "GET" : String(req.method), url, headers: [...sent], body,
    wait: Number(A.seq(x)[2] ?? 0), opened, sealed };
  if (!STORE.waits) return [...require("./send.js").send(request), url];
  if (!CALL) return not("not sent: this host cannot wait for a reply here");
  CALL.asks = { x, request };
  throw new Waiting();
}

// ---- sqlite -------------------------------------------------------------------------------------------------

// the storage a host passes nothing for: files; or, with AREST_DURABLE_DB naming a database, that one answered as a
// Durable Object answers its own (durable-emulator.js), so the suites can hold the Worker's storage to the files'
let STORE = null;
// the lambda root register was given, where the dev key file is looked for
let ROOT = ".";
// what holds the app's DEFs and applies them
let CORE = A;
function defaultStorage(kept) {
  const files = storage.fileStorage(kept);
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

// what a host is told of each commit, where it listens (http.js): the program's steps and each step's answer; a write
// that is no program is told as one step of no kind, which could have changed anything
let OBSERVER = null;
const observe = (f) => { OBSERVER = f; };

module.exports = { register, settled, waiting, observe, store: () => STORE, masterKey: () => masterKey(ROOT) || "" };
