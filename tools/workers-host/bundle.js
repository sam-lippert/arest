// LAMBDA AS CODE, for a host that makes no code from text: a Worker refuses new Function, which is how arest.js reads
// a file's statements. Lambda's files are JS as written (DEF, DOC and PART statements, or one parenthesized literal), so
// each is written here as the function new Function would make of it, beside its text (module:text answers the
// texts), into one ES module the Worker imports. Entries are named as the Worker loads them and parts as their PART
// names them.
//
//   bun tools/workers-host/bundle.js            writes tools/workers-host/lambda.gen.js from arest and kernel
"use strict";
const fs = require("fs");
const path = require("path");

const root = path.resolve(__dirname, "../..");
const out = path.join(__dirname, "lambda.gen.js");
const NAMES = ["DEF", "DOC", "PART", "A", "N", "K", "PHI", "S", "LAMBDA"];

const texts = {}, order = [];
function add(name, file) {
  const t = fs.readFileSync(file, "utf8");
  texts[name] = t;
  order.push(name);
  return t;
}
for (const entry of ["arest", "kernel"]) {
  const t = add(entry, path.join(root, entry));
  // a part is read relative to its entry's directory, as arest.js reads it
  for (const m of t.matchAll(/PART\("([^"]+)"\)/g)) add(m[1], path.join(root, m[1]));
}

const body = (t) => {
  const s = t.trim();
  return s.startsWith("(") ? "return LAMBDA" + s + ";" : s;
};
let js = "// written by tools/workers-host/bundle.js from lambda's files; not edited by hand\n";
js += "export const TEXTS = {\n" + order.map((n) => "  " + JSON.stringify(n) + ": " + JSON.stringify(texts[n])).join(",\n") + "\n};\n";
js += "export const COMPILED = {\n" + order.map((n) => "  " + JSON.stringify(n) + ": function (" + NAMES.join(", ") + ") {\n" + body(texts[n]) + "\n}").join(",\n") + "\n};\n";
fs.writeFileSync(out, js);
process.stderr.write("bundle: " + order.length + " files, " + Math.round(js.length / 1048576 * 10) / 10 + " MB, to " + path.relative(root, out) + "\n");
