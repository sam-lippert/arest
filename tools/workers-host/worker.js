// ONE APP SERVED BY THE CORE AS A CLOUDFLARE WORKER, a peer of tools/java-runner/Host.java's HTTP: the JavaScript host
// (tools/js-runner/host.js and http.js) in a Durable Object whose own SQLite database is the store's database, answered
// through tools/js-runner/storage.js (durableStorage). Every request goes to the one object. A call outside is awaited
// between two applications of the verb that makes it (settled in tools/js-runner/registrations.js).
//
// The object's database starts empty: POST /_arest/import with the store's statements (tools/workers-host/dump.py
// writes them) fills it, a part at a time, one transaction to a part. The core and the app's program come with them, a
// row or more to a DEF (_arest_program), and a DEF is read when it is first applied: a Worker makes no code from text,
// which the core never asks, and has 128 MB, which a large app's program would fill.
//
// Three secrets, each a bearer token. IMPORT_TOKEN lets a store be imported, and without it none is. CALLER_TOKEN lets a
// service in front, which knows who is asking, name them in x-arest-caller. MCP_TOKEN lets an MCP client call the app's
// tools (POST /mcp) as the one caller MCP_LOGIN names, and without either token there are no tools. Any other request is
// nobody's, and may do what the app lets anyone do.
import { DurableObject } from "cloudflare:workers";
import browser from "../java-runner/browser.html";
import client from "../java-runner/resource-client.mjs";
import A from "../js-runner/arest.js";
import storage from "../js-runner/storage.js";
import host from "../js-runner/host.js";
import http from "../js-runner/http.js";

const STORE_DB = "store.db";
const PROGRAM = "_arest_program";
const page = () => http.viewer(browser, client);

const bears = (req, token) => {
  const given = new TextEncoder().encode(req.headers.get("authorization") || ""), want = new TextEncoder().encode("Bearer " + token);
  return Boolean(token) && given.length === want.length && crypto.subtle.timingSafeEqual(given, want);
};

// A refusal reads what was sent and keeps none of it: a body left unread breaks the connection's next request.
async function refused(req, said, status, headers = {}) {
  if (req.body) for await (const part of req.body);
  return new Response(said, { status, headers });
}

export class AppStore extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.booted = false;
  }

  boot() {
    if (this.booted) return;
    const t0 = Date.now(), sql = this.ctx.storage.sql;
    const names = Array.from(sql.exec("select distinct name from " + PROGRAM).raw());
    for (const [name] of names)
      A.later(name, () => Array.from(sql.exec("select text from " + PROGRAM + " where name = ? order by part", name).raw(), ([t]) => t).join(""));
    if (!this.served) {
      host.serve(STORE_DB, "lambda", storage.durableStorage(sql, (fn) => this.ctx.storage.transactionSync(fn), STORE_DB, null));
      this.served = true;
    }
    this.booted = true;
    console.log("host: " + names.length + " definitions named in " + (Date.now() - t0) + " ms");
  }

  // a part is a JSON array of statements, each [sql, value, ...] with its values bound (dump.py), run in order in one
  // transaction; the first part takes away the store that was there
  importPart(partText, first) {
    const statements = JSON.parse(partText);
    const bound = (v) => (v !== null && typeof v === "object" && typeof v.blob === "string"
      ? new Uint8Array(v.blob.match(/../g) || []).map((_, i) => parseInt(v.blob.substr(i * 2, 2), 16)).buffer
      : v);
    const sql = this.ctx.storage.sql;
    this.ctx.storage.transactionSync(() => {
      if (first) {
        // the object's own tables (_cf_*) are the platform's; everything else is the store's and goes
        const names = Array.from(sql.exec("select type, name from sqlite_master where name not like '\\_cf\\_%' escape '\\' and name not like 'sqlite\\_%' escape '\\'").raw());
        for (const kind of ["view", "table"])
          for (const [type, name] of names) if (type === kind) sql.exec("drop " + kind + ' if exists "' + name.replace(/"/g, '""') + '"');
      }
      for (const [statement, ...values] of statements) sql.exec(statement, ...values.map(bound));
    });
    this.booted = false;
    return Array.from(sql.exec("select count(*) from sqlite_master where type = 'table' and name not like '\\_cf\\_%' escape '\\'").raw())[0][0];
  }

  stream(path, caller) {
    const enc = new TextEncoder();
    let s, to;
    const body = new ReadableStream({ start: (c) => { to = c; }, cancel: () => s.close() });
    s = http.open(path, caller, (text) => to.enqueue(enc.encode(text)), () => { try { to.close(); } catch (e) { } });
    if (s.status) return s;
    s.start();
    return new Response(body, { headers: { ...http.HEADERS, "Content-Type": http.EVENTS + "; charset=utf-8" } });
  }

  async fetch(req) {
    const url = new URL(req.url), path = url.pathname.slice(1);
    if (path === "_arest/import") {
      if (!bears(req, this.env.IMPORT_TOKEN)) return refused(req, "no import without the token\n", 401);
      if (req.method !== "POST") return refused(req, "POST a part of the store's statements\n", 405);
      try {
        const tables = this.importPart(await req.text(), url.searchParams.get("first") === "1");
        return Response.json({ tables, bytes: this.ctx.storage.sql.databaseSize });
      } catch (e) { return new Response("import: " + e.message + "\n", { status: 500 }); }
    }
    const front = bears(req, this.env.CALLER_TOKEN), client = path === "mcp" && Boolean(this.env.MCP_LOGIN) && bears(req, this.env.MCP_TOKEN);
    if (path === "mcp" && !front && !client)
      return refused(req, "no tools without the token\n", 401, { ...http.HEADERS, "WWW-Authenticate": "Bearer" });
    const caller = client ? this.env.MCP_LOGIN : front ? req.headers.get("x-arest-caller") || "" : "";
    const origin = req.headers.get("origin"), site = req.headers.get("sec-fetch-site"), from = req.headers.get("referer");
    const elsewhere = (origin !== null && origin !== url.origin) || (site !== null && site !== "same-origin" && site !== "none") ||
      (from !== null && !from.startsWith(url.origin + "/"));
    const text = req.body ? await req.text() : "";
    const p = { method: req.method, path, accept: req.headers.get("accept") || "", type: req.headers.get("content-type") || "", body: text,
      ...http.message((name) => req.headers.get(name)) };
    const ask = async () => {
      if (elsewhere) return http.error(403);
      if (text.length > http.MAX_BODY) return http.error(413);
      this.boot();
      return p.method === "GET" && path !== "mcp" && p.accept.toLowerCase() === http.EVENTS ? this.stream(path, caller) : http.respond(p, caller, page);
    };
    const next = ask();
    // what a call has committed is finished though its reader leaves
    this.ctx.waitUntil(next.then(() => http.settle(), () => { }));
    try {
      const r = await next;
      return r instanceof Response ? r : new Response(r.body, { status: r.status, headers: { ...http.HEADERS, "Content-Type": r.type } });
    } catch (e) { console.error(String(e && e.stack)); return new Response('{"status":"500"}', { status: 500, headers: http.HEADERS }); }
  }
}

export default {
  fetch(req, env) {
    return env.APP_STORE.get(env.APP_STORE.idFromName(env.APP_NAME || "app")).fetch(req);
  },
};
