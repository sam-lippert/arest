// The cases evaluator.py and worker.py put to crypt:verify, printed as one JSON object: "answered", each a name, the
// operand <algorithm, key, text, signature> and the answer, and "refused", each a name and an operand it is bottom for.
// The keys are made at each run, and only their public halves are said.
"use strict";
const { generateKeyPairSync, sign } = require("node:crypto");

function pair(kind, options) {
  const { publicKey, privateKey } = generateKeyPairSync(kind, options);
  return { jwk: publicKey.export({ format: "jwk" }), privateKey };
}
const rsa = (modulusLength) => pair("rsa", { modulusLength }), ec = (namedCurve) => pair("ec", { namedCurve });
const signed = (key, text, dsaEncoding = "ieee-p1363") =>
  sign("sha256", Buffer.from(text, "utf8"), { key: key.privateKey, dsaEncoding }).toString("base64url");
const b64 = (bytes) => Buffer.from(bytes).toString("base64url"), octets = (s) => Buffer.from(s, "base64url");
const claims = (s) => b64(JSON.stringify({ alg: s })) + "." + b64(JSON.stringify({ aud: ["app"], sub: "ada" }));
// the same octets, with the bits set that the last character of base64url leaves over
const DIGITS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const respelled = (s) => s.slice(0, -1) + DIGITS[DIGITS.indexOf(s.at(-1)) + 1];
const flipped = (s) => { const b = octets(s); b[9] ^= 1; return b64(b); };

const answered = [], refused = [];
function put(name, algorithm, key, text, signature, answer = "F") {
  const jwk = typeof key === "string" ? key : JSON.stringify(key);
  answered.push([algorithm + " " + name, [algorithm, jwk, text, signature], answer]);
}

const r = rsa(2048), r2 = rsa(2048), short = rsa(1024), e = ec("P-256"), e2 = ec("P-256"), p384 = ec("P-384");
for (const [algorithm, key, other, stranger] of [["RS256", r, r2, e], ["ES256", e, e2, r]]) {
  const token = claims(algorithm), good = signed(key, token), jwk = key.jwk;
  put("a token's", algorithm, jwk, token, good, "T");
  const served = { kid: "k1", use: "sig", alg: algorithm, x5c: ["AAAA"], ...jwk };
  put("under a key as a set serves it", algorithm, served, token, good, "T");
  for (const text of ["", 'änne "x" \\ 😀\n#1'])
    put("of " + JSON.stringify(text), algorithm, jwk, text, signed(key, text), "T");
  put("of another text", algorithm, jwk, token + "x", good);
  put("under another key", algorithm, other.jwk, token, good);
  put("under a key of another kind", algorithm, stranger.jwk, token, signed(stranger, token));
  put("under a key that says another kind", algorithm, { ...jwk, kty: stranger.jwk.kty }, token, good);
  put("changed", algorithm, jwk, token, flipped(good));
  put("cut short", algorithm, jwk, token, b64(octets(good).subarray(1)));
  put("with more after it", algorithm, jwk, token, b64([...octets(good), 0]));
  put("of zeros", algorithm, jwk, token, b64(octets(good).fill(0)));
  put("padded", algorithm, jwk, token, good + "==");
  put("spelled another way", algorithm, jwk, token, respelled(good));
  for (const s of ["", "A", "not a signature", good + "\n", " " + good])
    put("written " + JSON.stringify(s.slice(0, 16)), algorithm, jwk, token, s);
  for (const k of ["", "no key", "{", "null", "[]", "{}", '"RSA"', JSON.stringify({ kty: jwk.kty })])
    put("under " + k, algorithm, k, token, good);
  for (const member of algorithm === "RS256" ? ["n", "e"] : ["x", "y"])
    for (const value of [null, 5, "", "?", jwk[member] + "=", b64([0, ...octets(jwk[member])])])
      put(`under a key whose ${member} is ${String(value).slice(0, 8)}`, algorithm, { ...jwk, [member]: value },
        token, good);
  refused.push([algorithm + " with a sequence for a signature", [algorithm, JSON.stringify(jwk), token, [good]]]);
  refused.push([algorithm + " with no signature", [algorithm, JSON.stringify(jwk), token]]);
}
const token = claims("ES256");
put("under a key too short for it", "RS256", short.jwk, token, signed(short, token));
put("in DER", "ES256", e.jwk, token, signed(e, token, "der"));
put("under a key on another curve", "ES256", p384.jwk, token, signed(p384, token));
put("under a point off the curve", "ES256", { ...e.jwk, y: flipped(e.jwk.y) }, token, signed(e, token));
// a coordinate is 32 octets, however small
let low = e;
while (octets(low.jwk.x)[0] !== 0) low = ec("P-256");
put("under a small coordinate", "ES256", low.jwk, token, signed(low, token), "T");
const cut = { ...low.jwk, x: b64(octets(low.jwk.x).subarray(1)) };
put("under a small coordinate cut short", "ES256", cut, token, signed(low, token));
for (const algorithm of ["none", "HS256", "PS256", "ES384", "rs256", "", "constructor"])
  refused.push(["algorithm " + JSON.stringify(algorithm), [algorithm, JSON.stringify(r.jwk), token, signed(r, token)]]);

console.log(JSON.stringify({ answered, refused }));
