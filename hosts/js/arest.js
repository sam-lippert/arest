// AREST in Node: what a host registers beside the shared file, and the turning of requests into answers.
'use strict';
process.removeAllListeners('warning');
const fs = require('fs'), path = require('path'), { DatabaseSync } = require('node:sqlite');
const FP = require('./fp.js'), { registered, items } = FP;
const { A, N, K, S, PHI, DEF } = FP;
const NUL = '\0', bool = b => b ? 'T' : 'F';
// no answer: the state and every store stay as they were
class Bottom extends Error {}
const fail = why => { throw new Bottom(why); };

/* A numeral that reads back as it was written is stored as the number it says, so that numbers order as numbers. */
const sql = x => {
  if (x === NUL) return null;
  if (/^-?[0-9]/.test(x) && x.length <= 24) {
    if (/^(0|-?[1-9][0-9]{0,17})$/.test(x)) return BigInt(x);
    if (/^-?[0-9]+\.[0-9]+$/.test(x) && real(Number(x)) === x) return Number(x);
  }
  return x;
};
// as %.15g writes it
const real = r => {
  if (r === 0) return '0';
  let [m, e] = r.toExponential(14).split('e');
  e = Number(e);
  if (e < -4 || e >= 15) return m.replace(/\.?0+$/, '') + (e < 0 ? 'e-' : 'e+') + String(Math.abs(e)).padStart(2, '0');
  const s = r.toFixed(14 - e);
  return s.includes('.') ? s.replace(/\.?0+$/, '') : s;
};
const shown = x => typeof x === 'string' ? x : x === null ? NUL : typeof x === 'bigint' ? String(x) : real(x);

const stores = new Map();
const side = (file, old) => {
  let s = stores.get(file);
  if (!s) stores.set(file, s = {});
  if (!s[old]) {
    const db = new DatabaseSync(file, { readBigInts: true });
    db.exec('PRAGMA busy_timeout=5000');
    s[old] = { db, prepared: new Map() };
  }
  return s[old];
};
registered.sql = (file, old, text, args) => {
  try {
    const s = side(file, old);
    let p = s.prepared.get(text);
    if (!p) {
      p = s.db.prepare(text);
      p.setReadBigInts(true);
      p.setReturnArrays?.(true);
      p.want = Math.max(0, ...Array.from(text.matchAll(/\?([0-9]+)/g), m => Number(m[1]))) || text.split('?').length - 1;
      if (s.prepared.size > 1000) s.prepared.clear();
      s.prepared.set(text, p);
    }
    const rows = p.all(...items(args).slice(0, p.want).map(sql));
    // a statement knows its columns from when it was prepared
    const { F, T } = stores.get(file), shape = /^(CREATE|ALTER|DROP)/.test(text);
    if (shape || F?.altered && text === 'ROLLBACK') { F?.prepared.clear(); T?.prepared.clear(); }
    if (F) F.altered = shape || F.altered && text !== 'COMMIT' && text !== 'ROLLBACK';
    return rows.map(r => (Array.isArray(r) ? r : Object.values(r)).map(shown));
  } catch (e) { return fail(`${e.message} in ${text}`); }
};
registered.close = (file, gone) => {
  const s = stores.get(file);
  if (s) { s.F?.db.close(); s.T?.db.close(); stores.delete(file); }
  if (gone === 'T') for (const p of [file, file + '-wal', file + '-shm']) fs.rmSync(p, { force: true });
  return [];
};
registered.fail = fail;
registered.clock = () => Math.floor((performance.timeOrigin + performance.now()) * 1000);
registered.file = p => { try { return [fs.readFileSync(p, 'utf8')]; } catch { return []; } };
registered.folder = p => { try { return [fs.readdirSync(p, { withFileTypes: true }).map(e => [e.name, bool(e.isDirectory())])]; } catch { return []; } };
// the text of an app's definitions is calls of the shared file's functions, and nothing else is run
registered.object = t => {
  if (!/^(?:[ANKS]\(|PHI\(\)|"(?:[^"\\]|\\.)*"|[0-9]+|[),])*$/s.test(t)) fail('no object');
  return new Function('A', 'N', 'K', 'S', 'PHI', `return ${t}`)(A, N, K, S, PHI);
};
registered.setting = n => process.env[n] ?? '';
registered.call = (method, url, headers, body) => {
  const args = ['-sS', '--max-time', '30', '-w', '\n%{http_code}', '-X', method, ...items(headers).flatMap(h => ['-H', items(h).join(': ')])];
  if (body) args.push('--data-binary', '@-');
  const r = require('child_process').spawnSync('curl', [...args, url], { input: body, encoding: 'utf8' });
  if (r.status !== 0) return [0, r.stderr || 'no answer'];
  const at = r.stdout.lastIndexOf('\n');
  return [Number(r.stdout.slice(at + 1)), r.stdout.slice(0, at)];
};

new Function('A', 'N', 'K', 'S', 'PHI', 'DEF', fs.readFileSync(process.env.AREST_LAMBDA ?? path.join(__dirname, '../../lambda/arest'), 'utf8'))(A, N, K, S, PHI, DEF);

let state = items(FP.apply('start', []));
const ask = x => {
  try {
    const [reply, next] = items(FP.apply('system', [x, state]));
    state = next;
    return items(reply);
  } catch (e) {
    if (!(e instanceof Bottom)) throw e;
    for (const s of stores.values()) try { s.F?.db.exec('ROLLBACK'); } catch { } // where a step had begun
    return [e.message, 1, ''];
  }
};
const [text, code, next] = ask(process.argv.slice(2));
if (text) console.log(text);
process.exitCode = code;
if (next === 'lines') require('readline').createInterface({ input: process.stdin }).on('line', l => { const [t] = ask(['line', l]); if (t) console.log(t); });
