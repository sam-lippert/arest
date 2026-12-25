import Arest.Links
/-! What an instance is shown as: its facts, the facts it is a part of, and the controls it offers to who asks. The
browser, a native window, a client over REST and an agent over MCP all get this one thing. -/
namespace Arest

/-! ### Who may do what -/

def factKey (l : Live) (key : String) : Option Nat := l.v.keys[key]?

/-- Whether an app speaks of users. One that does not has no one to restrict. -/
def restricts (l : Live) : Bool := (factKey l "UserIsAuthorizedForPermissionOnFunction").isSome

/-- Whether a permission on a function is granted to the caller, to a role or an organization of theirs, or to any user. -/
def permits (l : Live) (caller : Option String) (perm fn : String) : IO Bool := do
  if !restricts l then return true
  let some c := caller | return true
  let ask' := fun (key : String) (args : List String) => match factKey l key with
    | some f => holds l l.db { f, args }
    | none => pure false
  if ← ask' "UserIsAuthorizedForPermissionOnFunction" [c, perm, fn] then return true
  ask' "ObjectTypeHasPermission" [fn, perm]

/-- A permission on a type is one on its kinds. -/
def permitsType (l : Live) (caller : Option String) (perm : String) (t : Nat) : IO Bool := do
  if !restricts l || caller.isNone then return true
  for u in l.a.s.up t do if ← permits l caller perm (l.a.s.tname u) then return true
  return false

/-- Whether a function has a grant of its own, which then stands for the one on its type. -/
def ownGrant (l : Live) (fn : String) : IO Bool := do
  for key in ["AccessRoleIsAuthorizedForPermissionOnFunction", "OrganizationIsAuthorizedForPermissionOnFunction", "UserIsAuthorizedForPermissionOnFunction"] do
    if let some f := factKey l key then
      if let some p := l.a.m.places[f]! then
        let tb := l.a.m.tables[p.table]!
        let col := tb.cols[p.roles[2]![0]!]!.name
        if !(← dbQuery l.db s!"SELECT 1 FROM {storeName tb.name} WHERE {sqlName col}=? LIMIT 1" #[fn]).isEmpty then return true
  return false

/-- The role that a fact is about: the one it is a function of, else the first. -/
def subject (l : Live) (f : Nat) : Nat :=
  match l.a.m.places[f]! with
  | some p => if p.own then 0 else (p.roles.findIdx? (· == l.a.m.tables[p.table]!.key)).getD 0
  | none => 0

/-- Whether the caller may say a fact, or take it back. -/
def mayState (l : Live) (caller : Option String) (came : Bool) (x : Fact) : IO Bool := do
  if !restricts l || caller.isNone then return true
  let ft := l.a.s.facts[x.f]!
  if ← ownGrant l ft.key then return ← permits l caller (if came then "create" else "delete") ft.key
  let r := subject l x.f
  let t := ft.players[r]!
  let here ← holds l l.db { f := l.a.s.isA[t]!, args := [x.args[r]!] }
  if ft.kind matches .isA _ then return ← permitsType l caller (if came then (if here then "update" else "create") else "delete") t
  permitsType l caller (if here then "update" else "create") t

/-- A step that the caller asks for: a fact they may not state is refused before anything is done. -/
def stepAs (l : Live) (caller : Option String) (adds dels : Array Fact) : IO Outcome := do
  let mut bad := #[]
  for (came, xs) in [(true, adds), (false, dels)] do
    for x in xs do
      if !(← mayState l caller came x) then
        bad := bad.push ({ text := s!"User '{caller.getD ""}' is not authorized to {if came then "state" else "take back"}: {sayFact l.a.s x}." } : Broken)
  if !bad.isEmpty then return { broken := bad }
  step l adds dels

/-! ### What is shown -/

/-- A fact that an instance is the subject of: one value at most, or whether it holds. -/
structure Field where
  fact : Nat
  /-- the role of the instance, and that of the value where there is one -/
  role : Nat
  other : Option Nat
  label : String
  value : Option String := none
  type : Nat
  /-- the value is an instance with a page of its own -/
  link : Bool := false
  required : Bool := false
  editable : Bool := false
  derived : Bool := false
  deriving Inhabited

/-- Facts that an instance shares with many others. -/
structure Many where
  fact : Nat
  role : Nat
  label : String
  /-- the roles beside the instance's -/
  others : List Nat
  editable : Bool := false
  deriving Inhabited

structure Shown where
  entity : Entity
  exists' : Bool := true
  status : Option String := none
  fields : Array Field := #[]
  many : Array Many := #[]
  actions : Array Action := #[]
  mayUpdate : Bool := true
  mayDelete : Bool := true
  deriving Inhabited

/-- Whether instances of a type have pages: they are entities, and are told apart by more than their name alone. -/
def paged (l : Live) (t : Nat) : Bool :=
  let o := l.a.s.types[t]!
  !o.isValue && (!o.isMeta || l.a.m.tableOf[t]!.isSome)

/-- The fact types an instance of a type may be the subject of, each with the role it plays. -/
def rolesFor (l : Live) (t : Nat) : List (Nat × Nat) := Id.run do
  let s := l.a.s
  let mut out := []
  for f in [0:s.facts.size] do
    let ft := s.facts[f]!
    if !l.a.m.used[f]! || hidden l.a f then continue
    if !(match ft.kind with | .said => true | _ => false) then continue
    for r in [0:ft.players.size] do
      if s.isSub t ft.players[r]! || s.isSub ft.players[r]! t && s.root ft.players[r]! == s.root t then out := out ++ [(f, r)]
  return out

/-- Whether a role alone tells a fact apart. -/
def determines (l : Live) (f r : Nat) : Bool :=
  let n := l.a.s.facts[f]!.players.size
  n == 1 || l.a.m.uniq[f]!.any (fun (rs, _) => rs == [r])

/-- The other side of a fact type, said of the instance that plays role `r`. -/
def otherLabel (l : Live) (f r : Nat) : String :=
  let ft := l.a.s.facts[f]!
  if ft.players.size == 1 then unaryLabel ft
  else if ft.players.size == 2 then roleLabel l.a.s ft (1 - r)
  else ft.text l.a.s

/-- The values of the other roles of the facts an instance plays `r` in. -/
def others (l : Live) (f r : Nat) (id : String) (limit : Nat := 50) (offset : Nat := 0) : IO (Array (List String)) := do
  let ps := l.a.s.facts[f]!.players
  let vs := List.range ps.size
  let outs := vs.filter (· != r)
  let st := ask l.a { vars := ps, clauses := [.fact f (vs.map .var)] } [r] outs
  let n := st.widths.foldl (· + ·) 0
  let order := if n == 0 then "" else " ORDER BY " ++ ", ".intercalate ((List.range n).map fun i => toString (i+1))
  answer l.db { st with sql := s!"{st.sql}{order} LIMIT {limit} OFFSET {offset}" } (splitId (width l.a ps[r]!) id)

/-- An instance as the caller may see it. One of which nothing is said affords nothing. -/
def show' (l : Live) (caller : Option String) (e : Entity) : IO Shown := do
  let s := l.a.s
  let here ← holds l l.db { f := s.isA[e.type]!, args := [e.id] }
  let mayUpdate ← permitsType l caller "update" e.type
  let mut fields := #[]
  let mut many := #[]
  for (f, r) in rolesFor l e.type do
    let ft := s.facts[f]!
    let entered := ft.mark.entered
    let own ← if restricts l && caller.isSome then ownGrant l ft.key else pure false
    let may ← if !entered then pure false else if own then permits l caller "create" ft.key else pure mayUpdate
    if determines l f r then
      let vals ← if here then others l f r e.id 1 else pure #[]
      if ft.players.size == 1 then
        fields := fields.push { fact := f, role := r, other := none, label := unaryLabel ft, type := ft.players[r]!
                                value := if vals.isEmpty then none else some "yes", editable := may, derived := !entered }
      else if ft.players.size == 2 then
        let t := ft.players[1-r]!
        fields := fields.push { fact := f, role := r, other := some (1-r), label := otherLabel l f r, type := t, value := vals[0]?.bind List.head?
                                link := paged l t, required := l.a.m.must[f]!.any (·.1 == r), editable := may, derived := !entered }
      else many := many.push { fact := f, role := r, label := ft.text s, others := (List.range ft.players.size).filter (· != r), editable := may }
    else many := many.push { fact := f, role := r, label := otherLabel l f r, others := (List.range ft.players.size).filter (· != r), editable := may }
  let mut status := none
  for m in s.machines do
    if s.isSub e.type m.type || s.isSub m.type e.type then if let some x ← statusOf l m e.id then status := some x
  let mut acts := #[]
  for a in ← actions l e do
    if ← mayState l caller true { f := a.move.trigger, args := (List.range s.facts[a.move.trigger]!.players.size).map fun r => if r == a.move.role then e.id else "" } then
      acts := acts.push a
  return { entity := e, exists' := here, status, fields, many, actions := if here then acts else #[]
           mayUpdate := here && mayUpdate, mayDelete := here && (← permitsType l caller "delete" e.type) }

/-! ### Links -/

/-- The name of a type in an address: its words in small letters, of many. -/
def plural (s : String) : String :=
  let x := "-".intercalate ((words s).map String.toLower)
  let vowel := fun (c : Char) => "aeiou".contains c
  if x.endsWith "y" && !(vowel ((x.dropEnd 1).toString.back)) then (x.dropEnd 1).toString ++ "ies"
  else if x.endsWith "s" || x.endsWith "x" || x.endsWith "ch" || x.endsWith "sh" then x ++ "es"
  else x ++ "s"

/-- The controls of an instance for a caller: each a relation and where it leads. -/
structure Link where
  rel : String
  title : String
  method : String := "GET"
  path : List String
  deriving Inhabited, BEq, Repr

def pathOfEntity (l : Live) (e : Entity) : List String := [plural (l.a.s.tname e.type), e.id]

/-- `links` of the paper: navigation and the transitions of the status, both only where the caller is authorized. -/
def linksOf (l : Live) (caller : Option String) (x : Shown) : IO (Array Link) := do
  let s := l.a.s
  let here := pathOfEntity l x.entity
  if !x.exists' then return #[]
  let mut out := #[]
  for a in x.actions do
    out := out.push { rel := a.move.name, title := s.facts[a.move.trigger]!.text s, method := "POST", path := here ++ [a.move.name] }
  for f in x.fields do
    if f.link then if let some v := f.value then
      if ← permitsType l caller "read" f.type then
        out := out.push { rel := "peer", title := f.label, path := pathOfEntity l { type := f.type, id := v } }
  for m in x.many do
    let t := s.facts[m.fact]!.players[m.others.headD 0]!
    if ← permitsType l caller "read" t then
      out := out.push { rel := "child", title := m.label, path := here ++ [s.facts[m.fact]!.key] }
  if ← permitsType l caller "read" x.entity.type then
    out := out.push { rel := "collection", title := s.tname x.entity.type, path := [plural (s.tname x.entity.type)] }
  if x.mayUpdate then out := out.push { rel := "update", title := "update", method := "PATCH", path := here }
  if x.mayDelete then out := out.push { rel := "delete", title := "delete", method := "DELETE", path := here }
  return out

end Arest
