// Read the data from "cold.js SOURCE ... -- program" or "kernel-query FILE program".
const { readFileSync } = require('node:fs');
const { resolve } = require('node:path');
const { load, Ev } = require('./arest.js');

function read(file, op, type, ...values) {
  if (!type || !(op === 'member' || (op === 'rows' && !values.length))) {
    throw new Error('kernel-query.js FILE|- (rows TYPE | member TYPE VALUE ...)');
  }
  for (const name of ['kernel', 'kernel.forms']) load(resolve(__dirname, '../..', name));
  const program = JSON.parse(readFileSync(file === '-' ? 0 : file, 'utf8'), (_, value) => {
    if (typeof value !== 'number') return value;
    if (!Number.isSafeInteger(value)) throw new Error('Invalid position in model');
    return BigInt(value);
  });
  const db = Ev('k:boot_model', program);
  if (db === '#') throw new Error('Kernel refused this model');
  const answer = Ev('k:rho', [[type, ...values], [op, db]]);
  if (op === 'rows' && Array.isArray(answer)) return answer;
  if (op === 'member' && (answer === 'T' || answer === 'F')) return answer === 'T';
  throw new Error('No ' + op + ' answer for ' + type);
}

try {
  const answer = read(...process.argv.slice(2));
  console.log(JSON.stringify(answer, (_, v) => typeof v === 'bigint' ? v.toString() : v));
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
