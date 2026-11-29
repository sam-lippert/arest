// ONE APP'S STORE AS A CLOUDFLARE WORKER, a peer of tools/js-runner/serve.js's HTTP: the JS host's lambda, booted in a
// Durable Object whose own SQLite database is the store's database, registered as the storage the sqlite:*
// registrations answer through (tools/js-runner/storage.js, durableStorage). Every request goes to the one object,
// which answers it as serve.js does (serve.handle, http/request through k:api), one at a time in the order they came.
//
// Lambda is imported as code (bundle.js writes lambda.gen.js), since a Worker makes no code from text. The object's
// database starts empty: POST /_arest/import with the store's statements (tools/workers-host/dump.py writes them) fills
// it, a part at a time, in one transaction per part, and the object boots over it on the next request. Both import calls
// need the bearer token the IMPORT_TOKEN secret holds; there is no import without it.
import { DurableObject } from "cloudflare:workers";
import { TEXTS, COMPILED } from "./lambda.gen.js";
import A from "../js-runner/arest.js";
import registrations from "../js-runner/registrations.js";
import storage from "../js-runner/storage.js";
import serve from "../js-runner/serve.js";

const STORE_DB = "store.db";

export class AppStore extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.booted = false;
    this.last = Promise.resolve();
  }

  // lambda and the kernel from the bundle, the registrations over this object's database, and k:serve_boot, as
  // serve.js boots a store
  boot() {
    if (this.booted) return;
    const t0 = Date.now();
    if (A.DEFS.size === 0) {
      for (const [name, fn] of Object.entries(COMPILED)) A.COMPILED.set(name, fn);
      const read = (name) => {
        if (!(name in TEXTS)) throw new Error("not in the bundle: " + name);
        return TEXTS[name];
      };
      A.load("arest", read, (_, part) => part);
      A.load("kernel", read, (_, part) => part);
      const sql = this.ctx.storage.sql;
      const transactionSync = (fn) => this.ctx.storage.transactionSync(fn);
      registrations.register("arest", A.LOADED.get("arest"), storage.durableStorage(sql, transactionSync, STORE_DB, null));
      A.CELLS.push(["CELL", "state:store_db", STORE_DB]);
    }
    serve.setStore(A.Ev("k:serve_boot", A.CELLS.slice()));
    this.booted = true;
    console.error("worker: booted in " + (Date.now() - t0) + " ms");
  }

  // a part is a JSON array of statements, each [sql, value, ...] with its values bound (dump.py), run in order in one
  // transaction
  importPart(partText, first) {
    const statements = JSON.parse(partText);
    const bound = (v) => (v !== null && typeof v === "object" && typeof v.blob === "string"
      ? new Uint8Array(v.blob.match(/../g) || []).map((_, i) => parseInt(v.blob.substr(i * 2, 2), 16)).buffer
      : v);
    const sql = this.ctx.storage.sql;
    if (first) {
      // the object's own tables (_cf_*) are the platform's; everything else is the store's and goes
      const names = Array.from(sql.exec("select type, name from sqlite_master where name not like '_cf_%' and name not like 'sqlite_%'").raw());
      this.ctx.storage.transactionSync(() => {
        for (const [type, name] of names) if (type === "view") sql.exec('drop view if exists "' + name.replace(/"/g, '""') + '"');
        for (const [type, name] of names) if (type === "table") sql.exec('drop table if exists "' + name.replace(/"/g, '""') + '"');
      });
    }
    this.ctx.storage.transactionSync(() => {
      for (const [statement, ...values] of statements) sql.exec(statement, ...values.map(bound));
    });
    this.booted = false;
    return Array.from(sql.exec("select count(*) from sqlite_master where type = 'table' and name not like '_cf_%'").raw())[0][0];
  }

  async fetch(req) {
    const url = new URL(req.url);
    const path = decodeURIComponent(url.pathname);
    if (path === "/_arest/import") {
      const token = this.env.IMPORT_TOKEN;
      if (!token || req.headers.get("authorization") !== "Bearer " + token) return new Response("no import without the token\n", { status: 401 });
      if (req.method !== "POST") return new Response("POST the store's SQL\n", { status: 405 });
      try {
        const tables = this.importPart(await req.text(), url.searchParams.get("first") === "1");
        return Response.json({ tables, bytes: this.ctx.storage.sql.databaseSize });
      } catch (e) { return new Response("import: " + e.message + "\n", { status: 500 }); }
    }
    const caller = req.headers.get("x-arest-caller") || "";
    const body = await serve.body(req);
    const next = this.last.then(async () => {
      this.boot();
      const msg = { id: 1, method: "http/request", params: { method: req.method, resource: path.startsWith("/") ? path.slice(1) : path, caller, body } };
      const r = await serve.handle(msg);
      return serve.respond(Number(r.result.status), String(r.result.body));
    });
    this.last = next.catch(() => {});
    try { return await next; }
    catch (e) { return new Response(String(e && e.message) + "\n", { status: 500 }); }
  }
}

export default {
  fetch(req, env) {
    return env.APP_STORE.get(env.APP_STORE.idFromName(env.APP_NAME || "app")).fetch(req);
  },
};
