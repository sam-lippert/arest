/-! What a platform registers: the database, the clock and the sockets (`platform/host.c`). -/
namespace Arest

/-- What a column holds where nothing is known. -/
def nul : String := "\x00"

opaque RawPointed : NonemptyType
/-- A connection to the file of a store. -/
def Raw : Type := RawPointed.type
instance : Nonempty Raw := RawPointed.property

@[extern "arest_db_open"] opaque rawOpen (path : @& String) : IO Raw
@[extern "arest_db_exec"] opaque rawExec (db : @& Raw) (cell : @& String) (sql : @& String) : IO Unit
@[extern "arest_db_query"] opaque rawQuery (db : @& Raw) (cell : @& String) (sql : @& String) (args : @& Array String) :
  IO (Array (Array String))

/-- A store: a file, and the cell of it that holds the store. Every name a question uses is relative to the cell, and the
cell is put before it when the question is asked. So no question to a store can name what is outside its cell. -/
structure Db where
  raw : Raw
  cell : String := ""
  deriving Nonempty

def dbOpen (path : String) : IO Db := return { raw := ← rawOpen path }
def dbExec (db : Db) (sql : String) : IO Unit := rawExec db.raw db.cell sql
def dbQuery (db : Db) (sql : String) (args : Array String) : IO (Array (Array String)) := rawQuery db.raw db.cell sql args

/-- The mark that opens a name in a store, where the cell goes. -/
def cellMark : String := "\x01"

/-- Microseconds since 1970. -/
@[extern "arest_clock"] opaque clock : IO UInt64
@[extern "arest_listen"] opaque listen (port : UInt16) : IO Unit
@[extern "arest_next"] opaque nextRequest (wait : UInt32) : IO (Nat × ByteArray)
@[extern "arest_send"] opaque sendBytes (conn : UInt32) (bytes : @& ByteArray) (how : UInt8) : IO Bool

end Arest
