// A source is an authored FORML file or a directory of such files. The
// evaluator receives text, never a database, carrier or generated schema.
const fs = require('node:fs');
const path = require('node:path');
const { load, Ev } = require('./arest.js');

function sources(paths) {
  const files = paths.flatMap(p => fs.statSync(p).isDirectory()
    ? fs.readdirSync(p).filter(f => f.endsWith('.md')).sort().map(f => path.join(p, f))
    : [p]);
  return files.map(f => [path.basename(f), fs.readFileSync(f, 'utf8'), f.replaceAll('\\', '/')]);
}

function reader() {
  for (const file of ['arest', 'kernel', 'kernel.boot']) load(path.resolve(__dirname, '../..', file));
  return Ev;
}

function main(args) {
  const i = args.indexOf('--');
  const [op, type, ...values] = args.slice(i + 1);
  const query = type && (op === 'member' || (op === 'rows' && !values.length));
  if (i < 1 || !(query || (!type && ['seed', 'inventory', 'program', 'forml'].includes(op)))) {
    throw new Error('cold.js SOURCE ... -- (seed | inventory | program | forml | rows TYPE | member TYPE VALUE ...)');
  }
  const files = sources(args.slice(0, i));
  const run = reader();
  if (op === 'forml') {
    const lines = run('k:doc_source', files);
    if (!Array.isArray(lines)) throw new Error('Cannot verbalize the program from these declarations');
    return lines.join('\n');
  }
  if (op === 'seed') {
    const seed = run('k:cold_seed', run('k:cold_decls', run('k:cold_parse', files)));
    if (run('k:cd_seed_ok', seed) !== 'T') throw new Error('Self-description failed');
    return seed.map(([name, , , , rows]) => [name, rows]);
  }
  const model = run('k:cold_model', files);
  if (model === '#') throw new Error('Reader refused the self-description, rules or machine plan');
  const db = run('k:boot_model', model);
  if (db === '#') throw new Error('Kernel refused an installation or dependency');
  if (op === 'program') return model;
  if (op === 'inventory') return model[1];
  const answer = run('k:rho', [[type, ...values], [op, db]]);
  if (op === 'rows' && Array.isArray(answer)) return answer;
  if (op === 'member' && (answer === 'T' || answer === 'F')) return answer === 'T';
  throw new Error('No ' + op + ' answer for ' + type);
}

module.exports = { sources, reader };

if (require.main === module) {
  try {
    const args = process.argv.slice(2);
    const result = main(args);
    console.log(args[args.indexOf('--') + 1] === 'forml'
      ? result : JSON.stringify(result, (_, x) => typeof x === 'bigint' ? Number(x) : x));
  } catch (e) {
    console.error(e.message);
    process.exitCode = 1;
  }
}
