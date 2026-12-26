// ONE APP SERVED BY THE CORE ON THE RUST EVALUATOR IN WASM (src/wasm.rs), a peer of tools/java-runner/Host.java. The
// host is tools/js-runner/host.js with this evaluator in place of the JavaScript one: the module reads the DEFs and
// applies them, and each registration the JavaScript host makes is applied across the boundary, a value written in
// the vocabulary (S, A, N) both ways.
//
//   cargo rustc --release --lib --target wasm32-unknown-unknown --crate-type cdylib --no-default-features
//   bun host.js <store directory> [--call <tool> <json> | --http <port>]
//
// AREST_WASM names the module, by default where cargo writes it.
"use strict";
const A = require("../js-runner/arest.js");
const registrations = require("../js-runner/registrations.js");

const enc = new TextEncoder(), dec = new TextDecoder();
const SPELT = { "\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t" };
function write(x) {
  if (Array.isArray(x)) return "S(" + x.map(write).join(",") + ")";
  if (typeof x === "bigint") return "N(" + x + ")";
  return 'A("' + String(x).replace(/[\\"\n\r\t]/g, (c) => SPELT[c]) + '")';
}

// An evaluator over a compiled module: loadDefs reads a file of DEFs, Ev applies one, has says whether there is one,
// and bridge offers the module the registrations made so far.
function evaluator(module) {
  let X;
  const put = (s) => {
    const b = enc.encode(s), p = X.arest_alloc(b.length);
    new Uint8Array(X.memory.buffer, p, b.length).set(b);
    return [p, b.length];
  };
  const text = (p, n) => dec.decode(new Uint8Array(X.memory.buffer, p, n));
  const call = (fn, ...texts) => {
    const p = X[fn](...texts.flatMap(put)) >>> 0;
    const n = new DataView(X.memory.buffer).getUint32(p, true);
    const flag = text(p + 4, 1), out = text(p + 5, n - 1);
    X.arest_free(p, n + 4);
    if (flag === "E") throw new Error(out);
    return out;
  };
  const arest_host_call = (np, nl, ap, al) => {
    let out;
    try {
      // the key is asked for by the module's own hook:seal, and is no registration that a DEF could apply
      const name = text(np >>> 0, nl), f = name === "platform:master_key" ? registrations.masterKey : A.PRIMS.get(name);
      if (!f) throw new Error("no registration " + name);
      out = "V" + write(f(A.readValue(text(ap >>> 0, al))));
    } catch (e) { out = "E" + String(e && e.message); }
    const [p, n] = put(out);
    return (BigInt(p >>> 0) << 32n) | BigInt(n);
  };
  const own = new Set(A.PRIMS.keys());
  X = new WebAssembly.Instance(module, { env: { arest_host_call } }).exports;
  return {
    loadDefs: (path, read = (p) => require("fs").readFileSync(p, "utf8")) => { call("arest_load", read(path), path); },
    Ev: (name, x) => A.readValue(call("arest_ev", name, write(x))),
    has: (name) => call("arest_has", name) === "T",
    // what the evaluator brings itself is not offered again: the primitives registered before any host's
    bridge: () => { for (const name of A.PRIMS.keys()) if (!own.has(name)) { call("arest_bridge", name); own.add(name); } },
  };
}

module.exports = { evaluator };

if (require.main === module) {
  const at = process.env.AREST_WASM || require("path").join(__dirname, "target/wasm32-unknown-unknown/release/arest_host.wasm");
  require("../js-runner/host.js").main(process.argv.slice(2), evaluator(new WebAssembly.Module(require("fs").readFileSync(at))));
}
