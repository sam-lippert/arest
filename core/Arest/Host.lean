/-! What a platform registers: the database, the clock and the sockets (`platform/host.c`). -/
namespace Arest

/-- What a column holds where nothing is known. -/
def nul : String := "\x00"

opaque DbPointed : NonemptyType
def Db : Type := DbPointed.type
instance : Nonempty Db := DbPointed.property

@[extern "arest_db_open"] opaque dbOpen (path : @& String) : IO Db
@[extern "arest_db_exec"] opaque dbExec (db : @& Db) (sql : @& String) : IO Unit
@[extern "arest_db_query"] opaque dbQuery (db : @& Db) (sql : @& String) (args : @& Array String) :
  IO (Array (Array String))
/-- Microseconds since 1970. -/
@[extern "arest_clock"] opaque clock : IO UInt64
@[extern "arest_listen"] opaque listen (port : UInt16) : IO Unit
@[extern "arest_next"] opaque nextRequest (wait : UInt32) : IO (Nat × ByteArray)
@[extern "arest_send"] opaque sendBytes (conn : UInt32) (bytes : @& ByteArray) (how : UInt8) : IO Bool

end Arest
