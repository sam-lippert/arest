/-
The Lean host's registrations: the platform names lambda asks of a host (the 24 every host registers), each written to
the other hosts' semantics (tools/rust-host/src/platform.rs is the reference). SQLite is the amalgamation the Rust host
builds, reached through c/shim.c; every value a query answers is a text, NULL as #.
-/
import LambdaHost.Mu
import LambdaHost.Carrier
open Mu

namespace Platform

@[extern "lean_sqlite_open"] opaque sqliteOpen (path : @& String) (ro : UInt8) : IO USize
@[extern "lean_sqlite_close"] opaque sqliteClose (h : USize) : IO Unit
@[extern "lean_sqlite_exec"] opaque sqliteExec (h : USize) (sql : @& String) : IO Unit
@[extern "lean_sqlite_changes"] opaque sqliteChanges (h : USize) : IO UInt64
@[extern "lean_sqlite_query"] opaque sqliteQuery (h : USize) (sql : @& String) (kinds : @& ByteArray)
  (vals : @& Array String) (rows : UInt8) : IO (Array (Array String))
@[extern "lean_clock_ms"] opaque clockMs : IO UInt64
@[extern "lean_sha256_hex"] opaque sha256Hex (s : @& String) : String

/-- The base64 (RFC 4648, with padding) of a text's UTF-8 bytes. -/
def base64Text (s : String) : String := Id.run do
  let abc := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let bs := s.toUTF8
  let mut out := ""
  for k in [0:(bs.size + 2) / 3] do
    let i := 3 * k
    let b0 := bs[i]!.toNat
    let b1 := if i + 1 < bs.size then bs[i + 1]!.toNat else 0
    let b2 := if i + 2 < bs.size then bs[i + 2]!.toNat else 0
    let n := b0 * 65536 + b1 * 256 + b2
    out := out.push abc[(n / 262144) % 64]!
    out := out.push abc[(n / 4096) % 64]!
    out := out.push (if i + 1 < bs.size then abc[(n / 64) % 64]! else '=')
    out := out.push (if i + 2 < bs.size then abc[n % 64]! else '=')
  return out

abbrev HostM := ExceptT String IO

def io (x : IO α) : HostM α := do
  match ← (EIO.toBaseIO x : BaseIO (Except IO.Error α)) with
  | .ok a => pure a
  | .error e => throw (toString e)

def text (x : V) : HostM String :=
  match x with
  | .s s => pure s
  | .n n => pure (toString n)
  | v => throw s!"a text expected: {showV v}"

def nth (x : V) (i : Nat) : HostM V := do
  let a ← seq (m := HostM) x
  if i ≥ a.size then throw s!"index {i} out of {a.size}"
  pure a[i]!

/-- A statement's parameters: a number binds as an integer, # as NULL where hashIsNull, any other atom as text. -/
def binds (ps : Array V) (hashIsNull : Bool) : HostM (ByteArray × Array String) := do
  let mut k := ByteArray.empty
  let mut vs : Array String := #[]
  for v in ps do
    match v with
    | .q _ => throw "a sequence where a value belongs"
    | .s s =>
      if hashIsNull && s == "#" then
        k := k.push 0
        vs := vs.push ""
      else
        k := k.push 2
        vs := vs.push s
    | .n n =>
      k := k.push 1
      vs := vs.push (toString n)
  pure (k, vs)

def query (h : USize) (sql : String) (ps : Array V) (hashIsNull : Bool) : HostM V := do
  let (k, vs) ← binds ps hashIsNull
  let rows ← io (sqliteQuery h sql k vs 1)
  pure (.q (rows.map fun r => .q (r.map .s)))

def step (h : USize) (sql : String) (ps : Array V) (hashIsNull : Bool) : HostM Unit := do
  let (k, vs) ← binds ps hashIsNull
  let _ ← io (sqliteQuery h sql k vs 0)

def changes (h : USize) : HostM Int := do pure (← io (sqliteChanges h)).toNat

def withDb (p : String) (ro : Bool) (k : USize → HostM α) : HostM α := do
  let h ← io (sqliteOpen p (if ro then 1 else 0))
  try
    let r ← k h
    io (sqliteClose h)
    pure r
  catch e =>
    io (sqliteClose h)
    throw e

/-- One write call, one transaction. -/
def write (p : String) (work : USize → HostM α) : HostM α :=
  withDb p false fun h => do
    io (sqliteExec h "begin")
    try
      let o ← work h
      io (sqliteExec h "commit")
      pure o
    catch e =>
      try io (sqliteExec h "rollback") catch _ => pure ()
      throw e

/-- PRAGMA data_version moves when ANOTHER connection commits, so it is asked on a connection kept read-only, one per
path, closed before its file is removed or renamed; sqlite:query reads on it too. -/
initialize watchedRef : IO.Ref (Std.HashMap String USize) ← IO.mkRef {}

def watched (p : String) : HostM USize := do
  match (← io watchedRef.get)[p]? with
  | some h => pure h
  | none =>
    let h ← io (sqliteOpen p 1)
    io (watchedRef.modify (·.insert p h))
    pure h

def unwatch (p : String) : HostM Unit := do
  match (← io watchedRef.get)[p]? with
  | some h => io (sqliteClose h); io (watchedRef.modify (·.erase p))
  | none => pure ()

def rm (p : String) : HostM Unit := do
  try io (IO.FS.removeFile p) catch _ => pure ()

def exists? (p : String) : HostM Bool := io (System.FilePath.pathExists p)

-- the store's identity: its header's file change counter (bytes 24 to 27), which every commit of a rollback-journal
-- store moves, whoever commits; -1 where there is no file yet; in WAL mode, where no commit moves it, a value that
-- never repeats, the monotonic clock's nanoseconds (compile:mark_commits)
def headerOpen (p : String) : HostM (Option IO.FS.Handle) := do
  if !(← exists? p) then return none
  if ← io (System.FilePath.isDir p) then return none
  pure (some (← io (IO.FS.Handle.mk p .read)))

def identity (hd : Option IO.FS.Handle) : HostM String := do
  let some h := hd | return "-1"
  io h.rewind
  let b ← io (h.read 100)
  if b.size < 100 then return "-1"
  if b.get! 18 == 2 || b.get! 19 == 2 then return s!"wal:{← io IO.monoNanosNow}"
  pure (toString ((b.get! 24).toNat * 16777216 + (b.get! 25).toNat * 65536 + (b.get! 26).toNat * 256 + (b.get! 27).toNat))

def commits (p : String) : HostM String := do identity (← headerOpen p)

inductive StepOut where
  | answer (v : V)
  | refuse (v : V)
  | deny (d : V) (answer : V)

def stepOne (h : USize) (n : Int) (kind sql : String) (ps : Array V) (guard : String) : HostM StepOut := do
  if guard != "" then
    if (← seq (m := HostM) (← query h guard #[] true)).size == 0 then return .answer (.q #[])
  match kind with
  | "exec" =>
    let was ← changes h
    if ps.size > 0 then step h sql ps true else io (sqliteExec h sql)
    pure (.answer (.n ((← changes h) - was)))
  | "rows" => pure (.answer (← query h sql ps true))
  | "fix" =>
    let was ← changes h
    let mut before : Int := -1
    for _ in [0:1000000] do
      let c ← changes h
      if c == before then break
      before := c
      step h sql ps true
    pure (.answer (.n ((← changes h) - was)))
  | "refuse" =>
    let rows ← query h sql ps true
    if (← seq (m := HostM) rows).size > 0 then pure (.refuse (.q #[.s "refused", .n n, rows])) else pure (.answer rows)
  | "deny" =>
    let rows ← query h sql ps true
    if (← seq (m := HostM) rows).size > 0 then pure (.deny (.q #[.n n, rows]) rows) else pure (.answer rows)
  | k => throw s!"no step of kind {k}"

def runSteps (h : USize) (steps : Array V) : HostM V := do
  let mut answers : Array V := #[]
  let mut denied : Array V := #[]
  let mut n : Int := 0
  for stp in steps do
    n := n + 1
    let s ← seq (m := HostM) stp
    let kind ← text s[0]!
    let sql ← text s[1]!
    let ps ← if s.size > 2 then seq (m := HostM) s[2]! else pure #[]
    let guard ← if s.size > 3 && kind != "fix" then text s[3]! else pure ""
    let o ← tryCatch (stepOne h n kind sql ps guard) fun e =>
      throw s!"sqlite:program, step {n} ({kind}): {e} -- {sql.take 300}"
    match o with
    | .refuse v => return v
    | .deny d a => denied := denied.push d; answers := answers.push a
    | .answer a => answers := answers.push a
  if denied.size > 0 then return .q #[.s "denied", .q denied]
  pure (.q #[.s "committed", .q answers])

def pad (w : Nat) (n : Int) : String := let s := toString n; "".pushn '0' (w - s.length) ++ s

/-- The wall clock as ISO 8601 in milliseconds, UTC, as JavaScript's toISOString spells it (H. Hinnant's civil from days). -/
def iso (ms : Int) : String :=
  let days := ms / 86400000
  let rem := ms % 86400000
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let mo := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if mo ≤ 2 then 1 else 0)
  s!"{pad 4 y}-{pad 2 mo}-{pad 2 d}T{pad 2 (rem / 3600000)}:{pad 2 (rem / 60000 % 60)}:{pad 2 (rem / 1000 % 60)}.{pad 3 (rem % 1000)}Z"

/-- Whether a program's answer is <committed, ...>. -/
def isCommitted : V → Bool
  | .q a => match a.toList with
    | .s "committed" :: _ => true
    | _ => false
  | _ => false

/-- What lambda was read from, and what was read as it (module:root, module:text): set by the test run that loads it. -/
initialize moduleRoot : IO.Ref String ← IO.mkRef "."
initialize moduleText : IO.Ref String ← IO.mkRef ""

/-- round <v, s>: v at scale s, half away from zero; a scale of zero or more leaves v as it is. -/
def round (x : V) : HostM V := do
  let v ← int (m := HostM) (← nth x 0)
  let sc ← int (m := HostM) (← nth x 1)
  if sc ≥ 0 then return .n v
  if sc ≤ -20 then return .n 0
  let pow : Int := 10 ^ (-sc).toNat
  let mut q := Int.tdiv v pow
  let r := Int.tmod v pow
  if r.natAbs * 2 ≥ pow.natAbs then q := q + (if v < 0 then -1 else 1)
  num (m := HostM) (q * pow)

def registrations : Std.HashMap String (V → HostM V) := Std.HashMap.ofList [
  ("clock", fun _ => do pure (.s (iso (← io clockMs).toNat))),
  ("carrier:cells", fun x => do
      match ← io (Carrier.cells (← text x)) with
      | .ok v => pure v
      | .error e => throw e),
  ("fs:read", fun x => do pure (.s (← io (IO.FS.readFile (← text x))))),
  ("fs:dir", fun x => do
      let p ← text x
      let entries ← tryCatch (io (System.FilePath.readDir p)) fun _ => throw s!"fs:dir: not a directory: {p}"
      pure (.q (entries.map fun e => .s e.fileName))),
  -- path -> path: the directory and its parents, made where they are not (the copy compile:csdp_check1 checks a draft over)
  ("fs:mkdir", fun x => do
      let p ← text x
      io (IO.FS.createDirAll p)
      pure (.s p)),
  ("fs:write", fun x => do
      let p ← text (← nth x 0)
      io (IO.FS.writeFile (p ++ ".build") (← text (← nth x 1)))
      io (IO.FS.rename (p ++ ".build") p)
      pure (.s p)),
  ("round", round),
  ("module:root", fun _ => do pure (.s (← io moduleRoot.get))),
  ("module:text", fun _ => do pure (.s (← io moduleText.get))),
  ("storage:engine", fun _ => pure (.s "sqlite")),
  ("crypt:digest", fun x => do pure (.s (sha256Hex (← text x)))),
  -- text -> text: the base64 of its UTF-8 bytes
  ("text:base64", fun x => do pure (.s (base64Text (← text x)))),
  ("sqlite:scratch", fun x => withDb ":memory:" false fun h => do
      io (sqliteExec h (← text (← nth x 0)))
      query h (← text (← nth x 1)) (← seq (m := HostM) (← nth x 2)) false),
  -- a failed read names its statement, as sqlite:program's error names its step's
  ("sqlite:query", fun x => do
      let sql ← text (← nth x 1)
      tryCatch (query (← watched (← text (← nth x 0))) sql (← seq (m := HostM) (← nth x 2)) false) fun e =>
        throw s!"sqlite:query: {e} -- {((sql.take 300).toString).replace "\n" " "}"),
  ("sqlite:exec", fun x => do
      let p ← text (← nth x 0)
      let sql ← text (← nth x 1)
      write p fun h => io (sqliteExec h sql)
      pure (.s p)),
  ("sqlite:run", fun x => do
      let p ← text (← nth x 0)
      let sql ← text (← nth x 1)
      let rows ← seq (m := HostM) (← nth x 2)
      write p fun h => do
        let mut n : Int := 0
        for r in rows do
          tryCatch (step h sql (← seq (m := HostM) r) true) fun e => throw s!"{e} -- row {n + 1} of {rows.size}"
          n := n + 1
        pure (.n n)),
  ("sqlite:program", fun x => do
      let p ← text (← nth x 0)
      let steps ← seq (m := HostM) (← nth x 1)
      withDb p false fun h => do
        io (sqliteExec h "begin")
        try
          let o ← runSteps h steps
          io (sqliteExec h (if isCommitted o then "commit" else "rollback"))
          pure o
        catch e =>
          try io (sqliteExec h "rollback") catch _ => pure ()
          throw e),
  -- <script ending in begin immediate, path, identity, script, sql, parameters> -> rows, or #moved: the rest run
  -- only where the store's identity, read while the lock is held, is the one given (a check's put, compile:pt_run)
  -- the header is read through a handle opened before the lock and released after the connection closes: closing a
  -- file on a POSIX system releases every lock the process holds on it, SQLite's among them
  ("sqlite:scratch_if", fun x => do
    let hd ← headerOpen (← text (← nth x 1))
    withDb ":memory:" false fun h => do
      io (sqliteExec h (← text (← nth x 0)))
      if (← identity hd) != (← text (← nth x 2)) then
        io (sqliteExec h "rollback")
        pure (.s "#moved")
      else
        io (sqliteExec h (← text (← nth x 3)))
        query h (← text (← nth x 4)) (← seq (m := HostM) (← nth x 5)) false),
  ("sqlite:commits", fun x => do pure (.s (← commits (← text x)))),
  ("sqlite:data_version", fun x => do
      let rows ← query (← watched (← text x)) "pragma data_version" #[] false
      match rows with
      | .q #[.q #[.s v]] => pure (.n v.toInt!)
      | v => throw s!"sqlite:data_version: {showV v}"),
  ("sqlite:fresh", fun x => do
      let p ← text x
      unwatch p
      for f in [p, p ++ "-wal", p ++ "-shm", p ++ "-journal", p ++ ".commits"] do rm f
      pure (.s p)),
  ("sqlite:install", fun x => do
      let build ← text (← nth x 0)
      let p ← text (← nth x 1)
      if ← exists? p then throw s!"sqlite:install refuses: {p} exists; a store that exists is changed in place, never overwritten by a fresh build"
      unwatch build; unwatch p
      io (IO.FS.rename build p)
      pure (.s p)),
  ("sqlite:copy", fun x => do
      let src ← text (← nth x 0)
      let dst ← text (← nth x 1)
      if src == dst || !(← exists? src) then throw s!"sqlite:copy refuses: nothing to copy from {src} to {dst}"
      unwatch dst
      for f in [dst, dst ++ "-wal", dst ++ "-shm", dst ++ "-journal"] do rm f
      withDb src true fun h => step h "vacuum into ?" #[.s dst] false
      pure (.s dst)),
  ("sqlite:replace", fun x => do
      let build ← text (← nth x 0)
      let p ← text (← nth x 1)
      unwatch build; unwatch p; unwatch (p ++ ".prior")
      if ← exists? p then
        rm (p ++ ".prior")
        io (IO.FS.rename p (p ++ ".prior"))
      io (IO.FS.rename build p)
      pure (.s p))
]

def reg (name : String) : Option (V → HostM V) := registrations[name]?

/-- The steps an evaluation may take where none is named (AREST_STEPS): every run of the host is bounded. -/
def defaultSteps : Nat := 100000000000

/-- AREST_STEPS: a whole number of steps above zero, written in digits with `_` between them if wished, or in
`<m>e<k>` form (`1e11`); `off` for none counted (the mu as fast as it runs, its depth alone bounded); unset,
defaultSteps. Any other value stops the run and names it, so no run seems to keep a budget it was never given. -/
def stepsBudget : IO (Option Nat) := do
  match ← IO.getEnv "AREST_STEPS" with
  | none => pure (some defaultSteps)
  | some raw =>
    let b := raw.trimAscii.toString.toLower
    if b == "off" then pure none
    else
      let digits := b.replace "_" ""
      let n? : Option Nat := match digits.splitOn "e" with
        | [m] => m.toNat?
        | [m, k] => match m.toNat?, k.toNat? with
          | some m, some k => some (m * 10 ^ k)
          | _, _ => none
        | _ => none
      match n? with
      | some n => if n == 0 then throw (IO.userError "AREST_STEPS is 0: no evaluation could take a step; give a budget above zero, or off") else pure (some n)
      | none => throw (IO.userError s!"AREST_STEPS is '{raw}': not a number of steps (digits, or <m>e<k>) and not off")

/-- One evaluation within a budget of steps: the mu ticks once at every application, and past the budget it is ⊥,
"out of steps". Its answer and the steps it took. With no budget it counts nothing. -/
def evalSteps (defs : Defs) (budget : Option Nat) (fuel : Nat) (f x : V) : IO (Except String V × Nat) := do
  match budget with
  | none => pure ((← (ev defs reg (pure ()) fuel f x).run), 0)
  | some b =>
    let count ← IO.mkRef 0
    let tick : HostM Unit := do
      let n ← count.get
      if n ≥ b then throw s!"out of steps: {b}"
      count.set (n + 1)
    let r ← (ev defs reg tick fuel f x).run
    pure (r, ← count.get)

end Platform
