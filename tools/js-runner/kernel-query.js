// Read the data from "kernel-query FILE program".
const { readFileSync } = require('node:fs');
const { resolve } = require('node:path');
const { load, Ev } = require('./arest.js');

// The database the kernel keeps of a program's text. The kernel needs the two forms of kernel.forms, and what is applied
// to the database beside it may need more: lambda/base has them too.
function boot(text, forms = 'kernel.forms') {
  for (const name of ['kernel', forms]) load(resolve(__dirname, '../..', name));
  const program = JSON.parse(text, (_, value) => {
    if (typeof value !== 'number') return value;
    if (!Number.isSafeInteger(value)) throw new Error('Invalid position in model');
    return BigInt(value);
  });
  const db = Ev('k:boot_model', program);
  if (db === '#') throw new Error('Kernel refused this model');
  return db;
}

function read(file, op, type, ...values) {
  if (!type || !(op === 'member' || (op === 'rows' && !values.length))) {
    throw new Error('kernel-query.js FILE|- (rows TYPE | member TYPE VALUE ...)');
  }
  const answer = Ev('k:rho', [[type, ...values], [op, boot(readFileSync(file === '-' ? 0 : file, 'utf8'))]]);
  if (op === 'rows' && Array.isArray(answer)) return answer;
  if (op === 'member' && (answer === 'T' || answer === 'F')) return answer === 'T';
  throw new Error('No ' + op + ' answer for ' + type);
}

module.exports = { boot };

if (require.main === module) {
  try {
    const answer = read(...process.argv.slice(2));
    console.log(JSON.stringify(answer, (_, v) => typeof v === 'bigint' ? v.toString() : v));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
