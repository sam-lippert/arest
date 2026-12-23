// A request sent after its wait, and <status, text> of its reply, or status 0 and why there is none. Where the reply
// quotes the credential opened for the request, its text says the reference the store holds.
"use strict";
const LIMIT = 120000;
// what says that no connection was made; where a platform says less, the request may have arrived
const UNREACHED = ["ECONNREFUSED", "ConnectionRefused", "ENOTFOUND", "EAI_AGAIN", "EHOSTUNREACH", "ENETUNREACH", "UND_ERR_CONNECT_TIMEOUT"];

async function reply({ method, url, headers, body, wait, opened, sealed }) {
  if (wait) await new Promise((done) => setTimeout(done, wait));
  try {
    const r = await fetch(url, { method, headers, body, redirect: "manual", signal: AbortSignal.timeout(LIMIT) });
    return [String(r.status), opened.reduce((said, o) => said.replaceAll(o, () => sealed), await r.text())];
  } catch (e) {
    const unreached = [e.code, e.cause && e.cause.code].some((c) => UNREACHED.includes(c));
    return ["0", (unreached ? "not reached: " : "") + e.name + (e.message ? ": " + e.message : "")];
  }
}

module.exports = { reply, LIMIT };
