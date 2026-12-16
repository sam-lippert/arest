// EVERY APP OVER ONE MCP CONNECTION, a peer of tools/java-runner/Router.java. The app is a per-call argument; each app
// is its own process over its own store (serve.js), started at its first call and stopped after ten minutes without
// one, so two apps answer at once and one app answers in its order.
//
// The router's own store is the registry (tools/js-runner/registry): its App table says which apps there are and where
// each package is, and lambda reads it, as it reads any served store. The verbs are lambda's, read off the registry's
// store, and every one takes `app`; `apps` lists the apps. Every sentence it answers is lambda's too (router:*); this
// file starts, stops and speaks to the app servers.
//
//   bun router.js
//
// AREST_LAMBDA names the lambda file, AREST_REGISTRY the registry package, AREST_LOGIN the caller of every
// call, whatever a call names (the Java router also takes a credential there, Router.loginOf). AREST_HTTP_PORT, when set, serves HTTP on 127.0.0.1 too: /<app>/<resource> is passed to that app's server
// as it came (serve.js's HTTP), and the caller is the request's own.
"use strict";
const fs = require("fs");
const nodePath = require("path");
const { spawn } = require("child_process");
const A = require("./arest.js");
const serve = require("./serve.js");

const IDLE_MS = 600000;
const MAX_ANSWER = 2000000;
const slash = (s) => s.replace(/\\/g, "/");
const lambda = slash(nodePath.resolve(A.path("AREST_LAMBDA", __dirname + "/../../arest")));
const registry = slash(A.path("AREST_REGISTRY", nodePath.dirname(lambda) + "/tools/js-runner/registry"));
const login = A.path("AREST_LOGIN", "");
// a credential login is the Java host's (Router.loginOf); this host does not ask a provider, so it does not start
// with one rather than pass the credential as a caller
if (A.path("AREST_LOGIN_URL", "") !== "") { process.stderr.write("router: AREST_LOGIN_URL names a credential login, which the Java router resolves; this one does not start with it\n"); process.exit(1); }
const isObj = (x) => x !== null && typeof x === "object" && !Array.isArray(x);

// a sentence lambda says over the parts this host knows; one part is passed as itself
const say = (def, ...parts) => String(A.Ev(def, parts.length === 1 ? parts[0] : parts));
const names = () => [...APPS.keys()];
const text = (id, s, err) => serve.reply(id, { content: [{ type: "text", text: s }], isError: err });

// ONE APP'S SERVER: a serve.js process over the app's store directory, spoken to in JSON-RPC lines
class App {
  constructor(name, pkg, dir) {
    this.name = name;
    this.pkg = pkg;
    this.dir = dir;
    this.proc = null;
    this.instructions = null;
    this.error = null;
    this.busy = null;
    this.note = "";
    this.last = Date.now();
    this.seq = 0;
    this.pending = new Map();
    this.starting = null;
  }

  alive() { return this.proc !== null && this.proc.running; }

  // apps_check: the command line runs lambda's `apps_check <package directory> <store directory>` in the package, which
  // reads the readings and writes nothing, so the app's server goes on serving. What it says is lambda's; this starts the
  // process and answers <how it ended, whether it failed>. The call is held open until then, so the client shows it
  // running, and what it has come to is sent for the token the call carries.
  check(token) { return this.run(token, "apps_check", false); }

  // apps_compile: lambda's `apps_install`, which writes the store, so the app's server is stopped while it runs and
  // started over the store it leaves; a refused install leaves the store as it was and the server stopped.
  async compile(token) {
    const said = await this.run(token, "apps_install", true);
    if (said[1]) return said;
    await this.start();
    return [said[0] + " | " + say("router:compiled", this.name, this.dir), false];
  }

  async run(token, verb, writes) {
    if (this.busy !== null) return [say("router:busy", this.name, this.busy), true];
    if (writes) await this.stop();
    this.busy = writes ? "installing" : "checking";
    this.note = "";
    const pkg = this.pkg;
    fs.mkdirSync(this.dir, { recursive: true });
    const root = slash(nodePath.dirname(lambda));
    const logPath = this.dir + (writes ? "/install.log" : "/check.log");
    const log = fs.openSync(logPath, "w");
    const env = Object.assign({}, process.env, { AREST_LAMBDA: lambda, AREST_TESTS: root + "/arest.tests",
      AREST_SCENARIOS: root + "/engine/shared/scenarios.canon", AREST_CARRIERS: root + "/tools/base" });
    const p = spawn(process.execPath, [__dirname + "/program.js", verb, pkg, this.dir], { cwd: pkg, env, stdio: ["ignore", log, log] });
    const from = Date.now();
    let built = 0;  // the build is renamed to the store at the end
    const tick = token === undefined ? null : setInterval(() => {
      const s = Math.floor((Date.now() - from) / 1000);
      if (writes) try { built = Math.max(built, fs.statSync(this.dir + "/store.db.build").size >> 20); } catch (e) { }
      process.stdout.write(JSON.stringify({ jsonrpc: "2.0", method: "notifications/progress", params: { progressToken: token, progress: s,
        message: say("router:progress", this.name, BigInt(s), BigInt(built)) } }) + "\n");
    }, 5000);
    return new Promise((resolve) => p.on("close", (code) => {
      if (tick !== null) clearInterval(tick);
      fs.closeSync(log);
      let tail = "";
      try {
        let lines = fs.readFileSync(logPath, "utf8").split(/\r?\n/);
        if (lines.length && lines[lines.length - 1] === "") lines.pop();
        // the note is what the verb said, less stack frames, so an exception's own line, which a trace puts above its
        // frames, is in it: every line of a check, whose answer is its lines, and of an install that ends; the last six
        // of an install that fails; each cut to 600 characters
        lines = lines.filter((l) => !/^\s+at /.test(l) && !/^\s*\.\.\. \d+ more$/.test(l)).map((l) => l.slice(0, 600));
        tail = lines.slice(Math.max(0, lines.length - (code === 0 || !writes ? 40 : 6))).join(" | ");
      } catch (e) { }
      this.busy = null;
      this.note = say("router:check_note", BigInt(code === null ? -1 : code), tail, verb);
      resolve([this.note, code !== 0]);
    }));
  }

  status() {
    if (this.busy !== null) return this.busy;
    return say("router:with_note", this.statusOf(), this.note);
  }

  statusOf() {
    if (this.error !== null) return say("router:failed", this.error);
    if (this.alive()) return "serving";
    return fs.existsSync(this.dir + "/store.db") ? "idle" : say("router:no_store_at", this.dir);
  }

  async start() {
    if (this.alive()) return;
    if (this.starting) return this.starting;
    // only an install holds the store; a check reads the readings and the app goes on being served beside it
    if (this.busy === "installing") throw new Error(say("router:start_busy", this.name, this.busy));
    this.error = null;
    if (!fs.existsSync(this.dir + "/store.db")) throw new Error(say("router:no_store", this.name, this.dir));
    const log = fs.openSync(this.dir + "/serve.log", "w");
    const me = spawn(process.execPath, [__dirname + "/serve.js", this.dir],
      { env: Object.assign({}, process.env, { AREST_LAMBDA: lambda }), stdio: ["pipe", "pipe", log] });
    me.running = true;
    this.proc = me;
    require("readline").createInterface({ input: me.stdout }).on("line", (line) => {
      let m;
      try { m = JSON.parse(line); } catch (e) { return; }
      const f = typeof m.id === "number" ? this.pending.get(m.id) : undefined;
      if (f) { this.pending.delete(m.id); f(m); }
    });
    me.on("close", (code) => {
      me.running = false;
      fs.closeSync(log);
      if (this.proc === me) this.error = say("router:exited", code === null ? "running" : BigInt(code), this.dir);
      for (const f of this.pending.values()) f(serve.fail(null, say("router:exited_call", this.name, this.dir)));
      this.pending.clear();
    });
    this.starting = this.send("initialize", {}).then((init) => {
      if (isObj(init.result) && init.result.instructions != null) this.instructions = String(init.result.instructions);
    });
    try { await this.starting; } finally { this.starting = null; }
  }

  async request(method, params) {
    this.last = Date.now();
    await this.start();
    const r = await this.send(method, params);
    this.last = Date.now();
    return r;
  }

  send(method, params) {
    const id = ++this.seq;
    return new Promise((resolve) => {
      this.pending.set(id, resolve);
      this.proc.stdin.write(JSON.stringify({ jsonrpc: "2.0", id, method, params }) + "\n");
    });
  }

  restIfIdle() {
    if (this.alive() && this.pending.size === 0 && Date.now() - this.last > IDLE_MS) this.stop();
  }

  // the server's input closes and it stops; past five seconds it is killed
  stop() {
    if (this.proc === null) return Promise.resolve();
    const p = this.proc;
    this.proc = null;
    if (!p.running) return Promise.resolve();
    return new Promise((resolve) => {
      const t = setTimeout(() => { try { p.kill(); } catch (e) { } }, 5000);
      p.on("close", () => { clearTimeout(t); resolve(); });
      try { p.stdin.end(); } catch (e) { }
    });
  }
}

// A message that lists the tools or the prompts reads the registry's store, which opens its connection again. It is
// closed when the message is answered: closing only after boot left the store held from the first tool listing on,
// and a check of the registry was refused its store (2026-11-13).
async function handle(msg) {
  try { return await handle1(msg); } finally { require("./registrations.js").unwatch(dir + "/store.db"); }
}

async function handle1(msg) {
  const id = msg.id === undefined ? null : msg.id;
  const method = msg.method == null ? "null" : String(msg.method);
  const p = isObj(msg.params) ? msg.params : {};
  if (method === "initialize") {
    const lines = [];
    for (const a of APPS.values()) if (a.instructions !== null) lines.push([a.name, a.instructions]);
    return serve.reply(id, { protocolVersion: "2024-11-05", capabilities: { tools: {}, prompts: {}, resources: {} },
      serverInfo: { name: "arest", version: "1.0.0" }, instructions: say("router:instructions", names(), lines) });
  }
  if (method === "tools/list") return serve.reply(id, { tools: JSON.parse(say("router:tools_json", names(), serve.read())) });
  if (method === "prompts/list" || method === "prompts/get" || method === "resources/list" || method === "resources/read")
    return serve.handle(msg);
  if (method === "tools/call") {
    const name = p.name == null ? "null" : String(p.name);
    const a = isObj(p.arguments) ? Object.assign({}, p.arguments) : {};
    if (name === "apps") return text(id, JSON.stringify([...APPS.values()].map((x) => [x.name, x.status(), x.dir])), false);
    const app = a.app == null ? "" : String(a.app);
    if (a.app != null) delete a.app;
    const x = APPS.get(app);
    if (!x) return text(id, say("router:no_app", app, names()), true);
    if (name === "apps_check") { const r = await x.check(isObj(p._meta) ? p._meta.progressToken : undefined); return text(id, r[0], r[1]); }
    if (name === "apps_compile") { const r = await x.compile(isObj(p._meta) ? p._meta.progressToken : undefined); return text(id, r[0], r[1]); }
    // the caller is this router's login and no client's word: a call that names another caller is asked as this one
    a.caller = login;
    const r = await x.request("tools/call", { name, arguments: a });
    if (r.error != null) return text(id, String(r.error.message), true);
    const result = r.result;
    let size = 0;
    if (Array.isArray(result.content)) for (const c of result.content) size += String(c.text).length;
    if (size > MAX_ANSWER) return text(id, say("router:too_large", name, app, BigInt(size), BigInt(MAX_ANSWER)), true);
    return serve.reply(id, result);
  }
  if (id === null) return null;
  return serve.fail(id, "unknown method: " + method);
}

// the registry's store, booted as an app's is, and its App table; outside the package like every App's
const dir = slash(process.env.AREST_REGISTRY_STORE || (require("os").homedir() + "/.arest/registry"));
serve.boot(dir);
const read = serve.read();
const rows = (factType) => { const r = A.Ev("system:pop_rows", [factType, read]); return Array.isArray(r) ? r : []; };
const status = new Map(rows("AppHasServingStatus").map((r) => [String(r[0]), String(r[1])]));
const APPS = new Map();
const stores = new Map(rows("AppHasStoreDirectory").map((r) => [String(r[0]), slash(String(r[1]))]));
for (const r of rows("AppHasPackageDirectory")) {
  const name = String(r[0]);
  if (status.get(name) === "suspended") continue;
  if (!stores.has(name)) { process.stderr.write("router: " + name + " has no Store Directory in the registry, so it is not served\n"); continue; }
  APPS.set(name, new App(name, slash(String(r[1])), stores.get(name)));
}
process.stderr.write("router: " + APPS.size + " apps from " + dir + ": " + names().join(", ") + "\n");
// The registry is read above, and again by a message that lists the tools or the prompts (handle). Its connection is
// closed here and after each message, because on Windows an open connection keeps its file from being replaced, and
// a check of the registry replaces its store while routers run.
require("./registrations.js").unwatch(dir + "/store.db");
setInterval(() => { for (const a of APPS.values()) a.restIfIdle(); }, 60000).unref();

// /<app>/<resource> to that app's server; an app the registry does not name is lambda's unknown resource
const httpPort = A.path("AREST_HTTP_PORT", "");
if (httpPort !== "") {
  Bun.serve({ hostname: A.path("AREST_HTTP_HOST", "127.0.0.1"), port: Number(httpPort), async fetch(req) {
    const path = decodeURIComponent(new URL(req.url).pathname);
    const rest = path.startsWith("/") ? path.slice(1) : path;
    const i = rest.indexOf("/");
    const name = i < 0 ? rest : rest.slice(0, i);
    const x = APPS.get(name);
    if (!x) return serve.respond(serve.status(A.Ev("http:status_of", "unknown_resource")), say("router:no_app", name, names()));
    let out;
    try {
      const r = await x.request("http/request", { method: req.method, resource: i < 0 ? "" : rest.slice(i + 1),
        caller: serve.callerOf(req), body: await serve.body(req) });
      out = r.error != null ? [String(r.error.message), 500] : [String(r.result.body), serve.status(r.result.status)];
    } catch (e) { out = [String(e.message), 500]; }
    return serve.respond(out[1], out[0]);
  } });
  process.stderr.write("router: HTTP on " + A.path("AREST_HTTP_HOST", "127.0.0.1") + ":" + httpPort + "\n");
}

const inflight = new Set();
const lines = require("readline").createInterface({ input: process.stdin });
lines.on("line", (line) => {
  if (!line.trim()) return;
  const t = (async () => {
    let r;
    try { r = await handle(JSON.parse(line)); } catch (e) { r = serve.fail(null, String(e.message)); }
    if (r !== null) process.stdout.write(JSON.stringify(r) + "\n");
  })();
  inflight.add(t);
  t.finally(() => inflight.delete(t));
});
// the client has gone: the calls it already made are answered, then every app stops
lines.on("close", async () => {
  await Promise.all([...inflight]);
  for (const a of APPS.values()) await a.stop();
  process.exit(0);
});
