// MCP over HTTP: a message is one POST, and its answer one JSON body. No session is kept and no stream is opened, which
// each revision of the protocol lets a server choose. A client of a revision up to 2025-11-25 opens with initialize; one
// of 2026-07-28 says its revision in every request, beside the headers that repeat what the request says.
//
// The tools are the verbs that judge each call by its caller's grants (app:checked), and no other verb is applied. This
// file reads and writes the protocol. Every answer is the app's (host.js).
"use strict";
const wire = require("./wire.js");
const host = require("./host.js");

const OPENED = ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25"], STATELESS = "2026-07-28";
const META = "io.modelcontextprotocol/";
const SERVER = { name: "arest", version: "1.0.0" };
// a list of tools changes only when the app is compiled again, and is no one's in particular to keep
const KEPT = { ttlMs: 60000, cacheScope: "private" };

const body = (status, value) => ({ status, type: "application/json; charset=utf-8", body: value });
const result = (id, value) => body(200, '{"jsonrpc":"2.0","id":' + id + ',"result":' + JSON.stringify(value) + "}");
const refusal = (status, id, code, message, data) =>
  body(status, '{"jsonrpc":"2.0","id":' + id + ',"error":' + JSON.stringify({ code, message, data }) + "}");

// A request is http.js's, with the headers MCP-Protocol-Version, Mcp-Method and Mcp-Name as version, asked and name, each
// undefined where it is not sent.
function answer(q, caller) {
  if ((q.type || "").split(";")[0].trim().toLowerCase() !== "application/json") return refusal(415, "null", -32700, "a message is JSON");
  let msg;
  try { msg = wire.parse(q.body); } catch (e) { return refusal(400, "null", -32700, "not JSON"); }
  const method = Array.isArray(msg) ? wire.member(msg, "method") : undefined;
  const id = typeof method === "string" ? wire.source(q.body, "id") : "null";
  if (typeof method !== "string") return wire.member(msg, "jsonrpc") === "2.0" ? body(202, "") : refusal(400, "null", -32600, "not a message");
  if (id === "null") return body(202, "");
  const p = wire.member(msg, "params") || [], meta = wire.member(p, "_meta") || [];
  const version = wire.member(meta, META + "protocolVersion"), stateless = version !== undefined || q.version === STATELESS;
  if (stateless) {
    const said = [[q.version, version, "MCP-Protocol-Version"], [q.asked, method, "Mcp-Method"],
      ...(method === "tools/call" ? [[q.name, wire.member(p, "name"), "Mcp-Name"]] : [])];
    for (const [header, inside, name] of said)
      if (header === undefined || header !== inside) return refusal(400, id, -32020, "Header mismatch: " + name);
    if (version !== STATELESS)
      return refusal(400, id, -32022, "Unsupported protocol version", { supported: [STATELESS, ...OPENED], requested: String(version) });
  } else if (q.version !== undefined && !OPENED.includes(q.version))
    return refusal(400, id, -32022, "Unsupported protocol version", { supported: [STATELESS, ...OPENED], requested: q.version });
  const whole = (value, more) => result(id, stateless ? { resultType: "complete", ...value, ...more } : value);
  const tools = method.startsWith("tools/") ? host.tools("app:checked") : [];
  if (method === "tools/list") return whole({ tools }, KEPT);
  if (method === "tools/call") {
    const name = String(wire.member(p, "name"));
    if (!tools.some((t) => t.name === name)) return refusal(stateless ? 400 : 200, id, -32602, "unknown tool " + name);
    const [text, wrong] = host.call(name, wire.member(p, "arguments") || [], caller);
    return whole({ content: [{ type: "text", text }], isError: wrong });
  }
  if (stateless && method === "server/discover")
    return whole({ supportedVersions: [STATELESS], capabilities: { tools: {} }, _meta: { [META + "serverInfo"]: SERVER } }, KEPT);
  if (!stateless && method === "initialize") {
    const asked = wire.member(p, "protocolVersion");
    return whole({ protocolVersion: OPENED.includes(asked) ? asked : OPENED[OPENED.length - 1], capabilities: { tools: {} }, serverInfo: SERVER });
  }
  if (!stateless && method === "ping") return whole({});
  return refusal(stateless ? 404 : 200, id, -32601, "unknown method " + method);
}

// Whether a request bears the token: Authorization: Bearer <token>, compared in a time that says nothing of either.
function bears(header, token) {
  const crypto = require("crypto"), digest = (s) => crypto.createHash("sha256").update(s).digest();
  return Boolean(token) && crypto.timingSafeEqual(digest(String(header || "")), digest("Bearer " + token));
}

// A listener for a tunnel or a proxy on this machine: POST /mcp for whoever bears AREST_MCP_TOKEN, who is AREST_LOGIN,
// and nothing else. What stands in front may be reached by anyone, so it does not start without both.
function listen(port, said) {
  const http = require("./http.js"), A = require("./arest.js"), token = A.path("AREST_MCP_TOKEN", ""), caller = host.login();
  if (token.length < 32 || caller === "") throw new Error("mcp: AREST_MCP_TOKEN, of 32 characters or more, and AREST_LOGIN are not both set");
  const server = require("http").createServer((req, res) => {
    const out = (r, more) => {
      res.writeHead(r.status, { ...http.HEADERS, "Content-Type": r.type, "Content-Length": Buffer.byteLength(r.body), ...more });
      res.end(r.body);
    };
    if (req.url.split("?")[0] !== "/mcp") return out(http.error(404));
    if (!bears(req.headers.authorization, token)) return out(http.error(401), { "WWW-Authenticate": "Bearer" });
    if (req.headers.origin !== undefined) return out(http.error(403));
    if (req.method !== "POST") return out(http.error(405), { Allow: "POST" });
    http.read(req, (text) => (text === undefined ? out(http.error(413)) : void http.respond({ method: "POST", path: "mcp",
      type: req.headers["content-type"], body: text, ...http.message((name) => req.headers[name]) }, caller).then(out)));
  });
  server.listen(port, "127.0.0.1", () => said("MCP over HTTP on 127.0.0.1:" + server.address().port));
}

module.exports = { answer, listen };
