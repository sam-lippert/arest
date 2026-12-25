import Arest.Base
/-! What a host registers beside the functions of `Base`: the database, the files, the clock and calls to other
services. Each takes the state of the world and gives it back with its answer. The program calls nothing else that is not
a definition of its own. -/
namespace Arest

/-- An answer out of the state of the world. -/
abbrev Act := BaseIO

/-- What a column holds where nothing is known. -/
def nul : String := Text.ofCodes #[0]

namespace Raw
@[extern "arest_db_query"] opaque query (path : @& String) (old : Bool) (sql : @& String) (args : @& _root_.Array String) :
  IO (_root_.Array (_root_.Array String))
@[extern "arest_db_close"] opaque close (path : @& String) : IO Unit
@[extern "arest_clock"] opaque clock : IO UInt64
/-- Why the step that is being made has no answer. -/
initialize bottom : IO.Ref (Option String) ← IO.mkRef none
end Raw

/-! Lean's own reading of the shared text, where a host has its language read it. -/
namespace Read
partial def quoted (cs : List Char) (out : List Char) : List Char × List Char := match cs with
  | '\\' :: c :: r => quoted r ((match c with | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | c => c) :: out)
  | '"' :: r => (out.reverse, r)
  | c :: r => quoted r (c :: out)
  | [] => (out.reverse, [])
mutual
partial def object (cs : List Char) : Option Ob × List Char := match cs with
  | 'A' :: '(' :: '"' :: r => let (t, r) := quoted r []; (some (.text (.ofList t)), r.drop 1)
  | 'N' :: '(' :: r => let (n, r) := r.span Char.isDigit; (some (.num ((String.ofList n).toNat?.getD 0)), r.drop 1)
  | 'P' :: 'H' :: 'I' :: '(' :: ')' :: r => (some (.list []), r)
  | 'K' :: '(' :: r => let (x, r) := object r; (x.map fun x => .list [.text "CONST", x], r.drop 1)
  | 'S' :: '(' :: r => let (xs, r) := objects r []; (some (.list xs), r)
  | _ => (none, [])
partial def objects (cs : List Char) (out : List Ob) : List Ob × List Char := match object cs with
  | (some x, ',' :: r) => objects r (x :: out)
  | (some x, r) => ((x :: out).reverse, r.drop 1)
  | (none, r) => (out.reverse, r)
end
end Read

namespace Host

/-- No answer, for a reason: bottom. The host then leaves the state and every store as they were, and says the reason.
Lean goes on with a value of the type, and looks at the reason when it is done. -/
@[noinline] def fail {α : Type} [Inhabited α] (why : String) : Act α := do
  if (← Raw.bottom.get).isNone then Raw.bottom.set (some why)
  return default
/-- Answers a statement in the file of a store, its rows as texts. `old` reads what was there before the step began. -/
@[noinline] def sql (path : String) (old : Bool) (text : String) (args : Array String) : Act (Array (Array String)) := do
  if (← Raw.bottom.get).isSome then return default
  match ← (Raw.query path old text args.items).toBaseIO with
  | .ok rows => return ⟨rows.map (⟨·⟩)⟩
  | .error e => fail e.toString
/-- Forgets the file of a store, and with `gone` takes it away. -/
@[noinline] def close (path : String) (gone : Bool) : Act Unit := do
  match ← (Raw.close path).toBaseIO with | _ => pure ()
  if gone then for p in [path, path ++ "-wal", path ++ "-shm"] do
    match ← (IO.FS.removeFile p).toBaseIO with | _ => pure ()
/-- Microseconds since 1970. -/
@[noinline] def clock : Act Nat := do match ← Raw.clock.toBaseIO with | .ok t => return t.toNat | .error _ => return 0
/-- The text of a file, or nothing where there is none. -/
@[noinline] def fileText (path : String) : Act (Option String) := do
  match ← (IO.FS.readFile path).toBaseIO with | .ok t => return some t | .error _ => return none
/-- The object that a text of the shared language says: what its calls give. -/
@[noinline] def object (text : String) : Act Ob := do
  match (Read.object text.toList).1 with | some x => return x | none => fail "no object"
/-- `apply`: a function of the file, by its name, of an object. Lean's own run has no names for its functions, and gives
nothing. What `laws` asks of a host, `Native` shows of Lean. -/
@[noinline] def applied (f : String) (x : Ob) : Ob := if f.isEmpty then x else .list []
/-- What stands in a folder, each with whether it is a folder; nothing where there is no folder. -/
@[noinline] def folder (path : String) : Act (Option (Array (String × Bool))) := do
  match ← (System.FilePath.readDir path).toBaseIO with
  | .error _ => return none
  | .ok es => do
    let mut out : _root_.Array (String × Bool) := .empty
    for e in es do out := out.push (e.fileName, ← e.path.isDir)
    return some ⟨out⟩
/-- Calls another service: a method, an address, headers and what is sent; the status and what came back, or the status 0
and why nothing did. -/
@[noinline] def call (method url : String) (headers : Array (String × String)) (body : String) : Act (Nat × String) := do
  let q := fun (s : String) => ((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n"
  let mut config := s!"url = \"{q url}\"\nrequest = \"{q method}\"\n"
  for (k, v) in headers do config := config ++ s!"header = \"{q k}: {q v}\"\n"
  if body != "" then config := config ++ s!"data-raw = \"{q body}\"\n"
  match ← (IO.Process.output { cmd := "curl", args := .mk ["-sS", "--max-time", "30", "-w", "\n%{http_code}", "--config", "-"] } (some config)).toBaseIO with
  | .error e => return (0, e.toString)
  | .ok o =>
    if o.exitCode != 0 then return (0, o.stderr)
    let parts := o.stdout.splitOn "\n"
    return ((parts.getLast!.toNat?).getD 0, "\n".intercalate parts.dropLast)
/-- What the one who runs the host has set under a name, as a key to a service. -/
@[noinline] def setting (name : String) : Act String := do
  match ← (IO.getEnv name : BaseIO (Option String)) with | some v => return v | none => return ""

end Host

/-- A store: a file, and the cell of it that holds the store. Every name a question uses is relative to the cell, and the
cell is put before it when the question is asked. So no question to a store can name what is outside its cell. -/
structure Db where
  path : String
  cell : String := ""
  /-- reads the state before the step -/
  old : Bool := false
  deriving Inhabited

/-- A statement with its cell put before each name that is relative to it, which the character 1 marks. -/
def placed (cell sql : String) : String := sql.swap "\x01" cell

def dbExec (db : Db) (sql : String) : Act Unit := do let _ ← Host.sql db.path db.old (placed db.cell sql) #[]
def dbQuery (db : Db) (sql : String) (args : Array String) : Act (Array (Array String)) := Host.sql db.path db.old (placed db.cell sql) args

end Arest
