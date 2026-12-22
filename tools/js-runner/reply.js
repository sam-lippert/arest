// A request sent, and <status, text> of its reply, or status 0 and why there is none.
"use strict";
const LIMIT = 120000;

async function reply({ method, url, headers, body }) {
  try {
    const r = await fetch(url, { method, headers, body, redirect: "manual", signal: AbortSignal.timeout(LIMIT) });
    return [String(r.status), await r.text()];
  } catch (e) { return ["0", e.name + (e.message ? ": " + e.message : "")]; }
}

module.exports = { reply, LIMIT };
