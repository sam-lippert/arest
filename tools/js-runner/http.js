// The generated HTTP of one app, a peer of tools/java-runner/HttpTransport.java: a path is a resource (verb:resource),
// POST submit, navigate and panes are their verbs, POST mcp is a message to the app's tools (mcp.js), and events/<path>
// is a stream that says when a resource has changed. The app owns the addresses, the offers and every write's verdict,
// and lambda/base says which verb a request asks and what is answered. Only HTTP itself is read here.
//
// respond() is the whole surface over a request read as text, so a listener on loopback (listen) and a Durable Object
// (tools/workers-host/worker.js) answer alike. A stream sends no fact: ready, and invalidate when what its caller may
// read of the resource is no longer what it was.
"use strict";
const crypto = require("crypto");
const registrations = require("./registrations.js");
const wire = require("./wire.js");
const host = require("./host.js");
const mcp = require("./mcp.js");

const JSON_TYPE = "application/json; charset=utf-8", HTML = "text/html; charset=utf-8", EVENTS = "text/event-stream";
const MAX_BODY = 1024 * 1024, MAX_STREAMS = 32, HEARTBEAT = 2000;
const HEADERS = {
  "Vary": "Accept", "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff",
  "Cross-Origin-Resource-Policy": "same-origin",
  "Content-Security-Policy": "default-src 'none'; connect-src 'self'; style-src 'unsafe-inline'; " +
    "script-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
};

// ---- an answer -----------------------------------------------------------------------------------------------

// a resource's rows <name, value> as JSON's object of them
const object = (rows) => "{" + rows.map(([k, v]) => JSON.stringify(k) + ":" + wire.write(v)).join(",") + "}";
const json = (status, body) => ({ status: Number(status), type: JSON_TYPE, body });
const error = (status) => json(status, '{"status":"' + status + '"}');

// A path segment is not a form field: a literal + remains +, and %2F stays part of the identifier.
function segment(raw) {
  const s = decodeURIComponent(raw);
  if (s === "" || /[\x00-\x1f\x7f]/.test(s)) throw new Error("not a segment");
  return s;
}
const segments = (raw) => (raw === "" ? [] : raw.split("/").map(segment));

// Which verb a request asks, the shape its body must have and what is answered are lambda/base's (http:asked and
// http:answered), the same in every host.
function asks(p, path, body, caller, page) {
  const app = host.evaluator(), asked = app.Ev("http:asked", [p.method, path, p.type || "", body]), [verb, args, , absent] = asked;
  if (asked.length === 1) return error(verb);
  if (!app.has("verb:" + verb)) return error(absent);
  const out = host.invoke("verb:" + verb, caller, args);
  const [status, kind, value] = app.Ev("http:answered", [host.database(), caller, p.accept || "", asked, out]);
  return kind === "page" ? { status: Number(status), type: HTML, body: page() } : json(status, kind === "object" ? object(value) : wire.write(value));
}

// A request is <method, path, accept, type, body>: the path as sent, without its first slash; the body as text. A
// message to the tools carries its own headers too (message). What it answers is a status, a content type and a body's
// text. page is the browser's viewer.
function answer(p, caller, page) {
  try {
    if (p.path === "mcp") return p.method === "POST" ? mcp.answer(p, caller) : error(405);
    let path, body = "";
    try { path = segments(p.path); } catch (e) { return error(400); }
    // what is no JSON has none of the shapes
    if (p.method === "POST") try { body = wire.parse(p.body); } catch (e) { body = ""; }
    return asks(p, path, body, caller, page);
  } catch (e) {
    if (registrations.waiting(e)) throw e;
    // the caller is told no more than that; the operator reads why
    console.error("host: " + p.method + " /" + p.path + ": " + String(e.message).slice(0, 600));
    return error(500);
  }
}

// The same, each request a call sends outside waited for. A commit leaves what it owes until the reply is in, so a
// POST waits for the one before it, or both would send. A read waits for none.
let posted = Promise.resolve();
function respond(p, caller, page) {
  const ask = () => registrations.settled(() => answer(p, caller, page));
  if (p.method !== "POST") return ask();
  const out = posted.then(ask);
  posted = out.catch(() => { });
  return out;
}

// the viewer with its client in it, and the address it stands at
function viewer(html, client, base = "/") {
  return html.replace("/* AREST_RESOURCE_CLIENT */", () => client)
    .replace('<meta name="arest-base" content="/">', '<meta name="arest-base" content="' + base + '">');
}

// ---- streams -------------------------------------------------------------------------------------------------
//
// A stream keeps what it saw of its resource as a digest, and the identifiers its resource is about (app:watchPlan). A
// commit of this process asks a stream's resource again only where a row it put or dropped meets one of them. A commit
// of another moves the version the store's writer sees, which each heartbeat reads: one pragma where nothing changed.

const streams = new Set();
let statements = null;

// the statement of each put and drop, to the fact type it writes; a statement two would claim says nothing of either
function writes() {
  if (statements) return statements;
  statements = new Map();
  if (!host.evaluator().has("app:watchWrites") || !host.evaluator().has("app:watchPlan")) return statements;
  for (const [name, , put, drop] of host.evaluator().Ev("app:watchWrites", []))
    for (const s of [put, drop]) statements.set(s, statements.has(s) && statements.get(s) !== name ? "" : name);
  return statements;
}

function plan(path) {
  const out = new Map();
  if (writes().size > 0) for (const [name, bindings] of host.evaluator().Ev("app:watchPlan", path)) out.set(name, [...(out.get(name) || []), bindings]);
  return out;
}

const meets = (bindings, values) => bindings.every(([at, v]) => {
  const w = values[Number(at) - 1];
  return typeof w !== "string" || w === v;
});

function touched(s, steps, results) {
  if (s.plan.size === 0) return true;
  return steps.some((step, i) => {
    if (!Array.isArray(step) || step.length !== 3 || step[0] !== "put" || !Array.isArray(step[2])) return true;
    if (results[i] === 0n) return false;
    const name = writes().get(step[1]);
    return !name || (s.plan.get(name) || []).some((b) => meets(b, step[2]));
  });
}

function committed(steps, results) {
  for (const s of streams) if (!s.due && touched(s, steps, results)) s.due = true;
}

const stamp = () => registrations.store().version(host.database());

// what the caller may read of the resource: its digest, or the status that ends the stream
function projection(path, caller) {
  if (!host.evaluator().has("verb:resource")) return 404;
  const out = host.invoke("verb:resource", caller, [path]), status = Number(wire.member(out, "status"));
  if (status !== 200) return status;
  if (path.length === 0 && !((wire.member(out, "links") || []).length > 0)) return 403;
  return crypto.createHash("sha256").update(object(out)).digest("hex");
}

// A stream over events/<path>: send writes text to its reader and throws where they are gone, end closes it. Answers
// the error that refuses it, or the stream, which the caller starts once its headers are out and closes when the
// reader leaves.
function open(raw, caller, send, end) {
  if (streams.size >= MAX_STREAMS) return error(429);
  if (raw !== "events" && !raw.startsWith("events/")) return error(404);
  let path;
  try { path = segments(raw.slice("events/".length)); } catch (e) { return error(400); }
  // the version is read first, so a commit while the resource is read is seen by the next look
  const s = { caller, path, due: false, plan: new Map() };
  let timer = null;
  const say = (name) => send(name === "" ? ": keepalive\n\n" : "event: " + name + "\ndata: {}\n\n");
  const close = () => { if (timer) clearInterval(timer); streams.delete(s); registrations.observe(streams.size > 0 ? committed : null); };
  const stop = () => { close(); end(); };
  const look = () => {
    const at = stamp();
    if (!s.due && at === s.stamp) return;
    s.due = false; s.stamp = at;
    const now = projection(s.path, caller);
    if (now === s.seen) return;
    if (typeof now === "string") { s.seen = now; say("invalidate"); return; }
    if (now === 403 || now === 404) say("invalidate");
    stop();
  };
  const guarded = (f) => { try { f(); } catch (e) { stop(); } };
  try {
    s.stamp = stamp();
    s.seen = projection(path, caller);
    if (typeof s.seen !== "string") return error(s.seen);
    s.plan = plan(path);
  } catch (e) { return error(500); }
  s.look = () => guarded(look);
  streams.add(s);
  registrations.observe(committed);
  s.close = close;
  s.start = () => guarded(() => { say("ready"); timer = setInterval(() => guarded(() => { look(); if (streams.has(s)) say(""); }), HEARTBEAT); });
  return s;
}

// After a request's answer is out: each stream its commits met is asked again.
function settle() { for (const s of [...streams]) if (s.due) s.look(); }

// the headers of a message to the tools, each undefined where it is not sent
const message = (header) => Object.fromEntries([["version", "mcp-protocol-version"], ["asked", "mcp-method"], ["name", "mcp-name"]]
  .map(([k, name]) => [k, header(name) || undefined]));

// ---- a listener on loopback ------------------------------------------------------------------------------------

// A loopback binding alone lets a browser send requests on behalf of an unrelated site.
function local(req, port) {
  const all = (name) => req.rawHeaders.filter((_, i, h) => i % 2 === 1 && h[i - 1].toLowerCase() === name);
  const [at, ...more] = all("host"), here = "http://" + String(at).toLowerCase();
  if (at === undefined || more.length > 0 || !new RegExp("^(localhost|127\\.0\\.0\\.1|\\[::1\\])(:" + port + ")?$", "i").test(at)) return false;
  const site = all("sec-fetch-site")[0], origin = all("origin"), ref = all("referer")[0];
  return (site === undefined || site === "same-origin" || site === "none") &&
    (origin.length === 0 || (origin.length === 1 && origin[0].toLowerCase() === here)) &&
    (ref === undefined || ref.toLowerCase().startsWith(here + "/"));
}

function read(req, then) {
  const parts = [];
  let size = 0;
  req.on("data", (d) => { size += d.length; if (size <= MAX_BODY) parts.push(d); });
  req.on("end", () => {
    let text;
    try { text = new TextDecoder("utf-8", { fatal: true }).decode(Buffer.concat(parts)); } catch (e) { text = ""; }
    then(size > MAX_BODY ? undefined : text);
  });
}

function listen(port, said) {
  const fs = require("fs");
  const beside = (name) => fs.readFileSync(require("path").join(__dirname, "../java-runner", name), "utf8");
  const page = () => viewer(beside("browser.html"), beside("resource-client.mjs"));
  const server = require("http").createServer((req, res) => {
    const out = (r) => {
      const h = { ...HEADERS, "Content-Type": r.type, "Content-Length": Buffer.byteLength(r.body) };
      if (r.status === 405) h.Allow = /^\/mcp(\?|$)/.test(req.url) ? "POST" : /\/(navigate|submit|panes)$/.test(req.url) ? "GET, POST" : "GET";
      res.writeHead(r.status, h);
      res.end(req.method === "HEAD" ? undefined : r.body);
      setImmediate(settle);
    };
    if (!local(req, server.address().port)) return out(error(403));
    const url = req.url.split("?")[0];
    if (!url.startsWith("/") || url.startsWith("//")) return out(error(400));
    const p = { method: req.method, path: url.slice(1), accept: req.headers.accept, type: req.headers["content-type"], body: "",
      ...message((name) => req.headers[name]) };
    const caller = host.login();
    if (p.method === "GET" && p.path !== "mcp" && String(p.accept).toLowerCase() === EVENTS) {
      const s = open(p.path, caller, (text) => { if (res.destroyed) throw new Error("gone"); res.write(text); }, () => res.end());
      if (s.status) return out(s);
      res.on("close", s.close);
      res.writeHead(200, { ...HEADERS, "Content-Type": EVENTS + "; charset=utf-8" });
      return s.start();
    }
    if (p.method !== "POST") return void respond(p, caller, page).then(out);
    read(req, (text) => (text === undefined ? out(error(413)) : void respond({ ...p, body: text }, caller, page).then(out)));
  });
  server.listen(port, "127.0.0.1", () => said("HTTP on 127.0.0.1:" + server.address().port));
}

module.exports = { respond, error, message, read, open, settle, viewer, listen, HEADERS, EVENTS, MAX_BODY };
