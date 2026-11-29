// bun:sqlite in a Worker: the file backend (storage.js) and the emulator require it, and a Worker uses neither; a
// Worker's database is its Durable Object's
class Database {
  constructor() { throw new Error("bun:sqlite: a Worker has no database file; its store is its Durable Object's database"); }
}
module.exports = { Database };
