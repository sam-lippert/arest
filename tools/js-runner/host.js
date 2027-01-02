// ONE APP SERVED BY THE CORE, a peer of tools/java-runner/Host.java. JSON-RPC on stdio, one message to a line, and
// every answer is a DEF the census wrote for the app (tools/lean-host, Core.Serve): app:tools for the tools listed,
// verb:<name> for a call, over <database, caller, arguments>. The store directory holds those DEFs (app.lam) and the
// database (store.db), both written by tools/java-runner/Compile.java. The core reads lambda/base, the driver of the store
// and the app's DEFs, and no other lambda.
//
// This file reads JSON into the core's objects and writes them back, and nothing else (wire.js).
//
//   bun host.js <store directory>                        serve MCP on stdio
//   bun host.js <store directory> --call <tool> <json>   one call, answered on stdout
//   bun host.js <store directory> --http <port>          the generated HTTP on loopback (http.js), 0 for a free port
//   bun host.js <store directory> --mcp <port>           MCP over HTTP on loopback, for the bearer of a token (mcp.js)
//
// AREST_BASE names lambda/base, by default where it stands in this repository, and AREST_DRIVER the driver of the store,
// by default the file sqlite beside it. The caller is this process's login, AREST_LOGIN; a login by credential
// (AREST_LOGIN_URL) is the Java host's, and this one does not start with one. A call (--call) the verb does not answer
// exits 1.
"use strict";
const fs = require("fs");
const nodePath = require("path");
const A = require("./arest.js");
const registrations = require("./registrations.js");
const wire = require("./wire.js");

const slash = (p) => nodePath.resolve(p).replace(/\\/g, "/");
let db = null, core = A;

// Serve the database named, over DEFs already read: the registrations are made over the storage the host has. evaluator
// holds the DEFs and applies them: this host's own, or another that answers loadDefs, Ev and has as it does.
function serve(database, base, store, evaluator = A) {
  db = database;
  core = evaluator;
  registrations.register(base, undefined, store, db, evaluator);
  if (core.bridge) core.bridge();
}

// The DEFs of the app in a store directory. A cell of a store holds a whole store, in cells/<name> of its directory, and
// has the program of the one it is in until one of its own is compiled into it.
function program(dir) {
  for (let at = dir; ; ) {
    if (fs.existsSync(at + "/app.lam")) return at + "/app.lam";
    const cells = nodePath.dirname(nodePath.resolve(at));
    if (nodePath.basename(cells) !== "cells") return dir + "/app.lam";
    at = nodePath.dirname(cells);
  }
}

// The core's DEFs and the app's from files.
function boot(dir, evaluator = A) {
  if (A.path("AREST_LOGIN_URL", "") !== "") throw new Error("host: a login by credential is the Java host's");
  const base = slash(A.path("AREST_BASE", nodePath.join(__dirname, "../../lambda/base")));
  if (!fs.existsSync(dir + "/store.db")) throw new Error("host: " + dir + " has no store.db; the Java host's Compile writes one");
  evaluator.loadDefs(base);
  evaluator.loadDefs(slash(A.path("AREST_DRIVER", nodePath.join(nodePath.dirname(base), "sqlite"))));
  evaluator.loadDefs(program(dir));
  serve(dir + "/store.db", base, undefined, evaluator);
}

const login = () => A.path("AREST_LOGIN", "");
const say = (name, ...operands) => wire.write(core.Ev(name, operands));

// What reads the store to say what it writes holds the store's writer from before it reads (lambda/base's host:holds).
function invoke(verb, caller, argv) {
  const ask = () => core.Ev(verb, [db, caller, argv]);
  const store = registrations.store();
  return store.during(() => core.Ev("host:holds", verb) === "T" ? store.reserve(db, ask) : ask());
}

// a call of a verb: the JSON text of its answer, or what went wrong, and whether it went wrong
function call(name, given, caller) {
  let argv = wire.member(given, "args");
  if (argv === undefined) argv = given;
  if (!Array.isArray(argv)) argv = [argv];
  let out;
  try { out = invoke("verb:" + name, caller, argv); }
  catch (e) {
    if (registrations.waiting(e)) throw e;
    return [say("route:unanswered", name, String(e.message)), true];
  }
  return [wire.write(out), false];
}

// the verbs the app serves, as MCP lists them; over a network, those that judge each call by its caller (app:checked)
const tools = (which = "app:tools") => core.Ev(which, db).map((r) => ({ name: String(r[0]), description: String(r[1]),
  inputSchema: { type: "object", properties: { args: { type: "array" } } } }));

const reply = (id, result) => '{"jsonrpc":"2.0","id":' + id + ',"result":' + result + "}";
const fail = (id, message) => '{"jsonrpc":"2.0","id":' + id + ',"error":{"code":-32603,"message":' + JSON.stringify(message) + "}}";

function handle(line) {
  const msg = wire.parse(line);
  const id = wire.source(line, "id");
  const method = String(wire.member(msg, "method"));
  const p = wire.member(msg, "params") || [];
  if (method === "initialize")
    return reply(id, '{"protocolVersion":"2024-11-05","capabilities":{"tools":{}},"serverInfo":{"name":"arest","version":"1.0.0"}}');
  if (method === "tools/list") return reply(id, JSON.stringify({ tools: tools() }));
  if (method === "tools/call") {
    const [text, wrong] = call(String(wire.member(p, "name")), wire.member(p, "arguments") || [], login());
    return reply(id, JSON.stringify({ content: [{ type: "text", text }], isError: wrong }));
  }
  if (id === "null") return null;
  return fail(id, say("route:unknown_method", method));
}

async function main(argv, evaluator) {
  const t0 = process.hrtime.bigint();
  const since = (t) => (process.hrtime.bigint() - t) / 1000000n + " ms\n";
  const dir = slash(argv[0]);
  boot(dir, evaluator);
  process.stderr.write("host: " + dir + " loaded in " + since(t0));
  if (argv[1] === "--call") {
    const t1 = process.hrtime.bigint();
    const given = argv.length > 3 ? wire.parse(argv[3]) : [];
    const [text, wrong] = await registrations.settled(() => call(argv[2], given, login()));
    process.stderr.write("host: " + argv[2] + " answered in " + since(t1));
    fs.writeSync(1, text + "\n");
    if (wrong) process.exit(1);
    return;
  }
  if (argv[1] === "--http" || argv[1] === "--mcp") {
    require(argv[1] === "--mcp" ? "./mcp.js" : "./http.js").listen(Number(argv[2]), (at) => process.stderr.write("host: " + at + "\n"));
    return;
  }
  const lines = require("readline").createInterface({ input: process.stdin, crlfDelay: Infinity });
  for await (const line of lines) {
    if (line.trim() === "") continue;
    let out;
    try { out = await registrations.settled(() => handle(line)); } catch (e) { out = fail("null", String(e.message)); }
    if (out !== null) process.stdout.write(out + "\n");
  }
}

module.exports = { serve, boot, call, tools, handle, invoke, login, main, database: () => db, evaluator: () => core };
if (require.main === module) main(process.argv.slice(2));
