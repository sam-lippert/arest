// AREST in Node: what a host registers beside the shared file, and the turning of requests into answers.
'use strict';
const fs = require('fs'), path = require('path'), FP = require('./fp.js'), { registered } = FP;
const { A, N, K, S, PHI, DEF } = FP;
// the text of a file, and of a folder the names in it, each on a line
registered.file = p => { try { return [fs.statSync(p).isDirectory() ? fs.readdirSync(p).sort().join('\n') : fs.readFileSync(p, 'utf8')]; } catch { return []; } };
new Function('A', 'N', 'K', 'S', 'PHI', 'DEF', fs.readFileSync(path.join(__dirname, '../../lambda/ast'), 'utf8'))(A, N, K, S, PHI, DEF);
console.log(FP.apply('system', [process.argv.slice(2)]));
