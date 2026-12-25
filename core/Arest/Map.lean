import Std.Data.HashMap
import Std.Data.HashSet
import Arest.Schema
/-! The relational mapping: a functional fact is a column in the table of the type it is a function of, every other
fact type has a table of its own, and a fact type that is an object is the table of that object. -/
namespace Arest
open Std (HashMap HashSet)

structure Col where
  name : String
  /-- the type whose value it holds, and which part of its identifier -/
  type : Nat
  notNull : Bool := false
  flag : Bool := false
  deriving Repr, Inhabited, BEq

structure Table where
  name : String
  /-- the type whose instances the rows are -/
  type : Option Nat := none
  cols : Array Col := #[]
  key : Array Nat := #[]
  /-- the alternate keys, each with the sentences that say so -/
  alts : Array (Array Nat × Array String) := #[]
  /-- columns that are looked up by -/
  index : Array (Array Nat) := #[]
  deriving Repr, Inhabited, BEq

/-- Where the facts of a type are kept: a table, the columns of each role, and the column that says they hold. -/
structure Place where
  table : Nat
  roles : Array (Array Nat)
  flag : Option Nat := none
  /-- the row is this fact -/
  own : Bool := false
  deriving Repr, Inhabited, BEq

structure Map where
  tables : Array Table := #[]
  places : Array (Option Place) := #[]
  /-- the table whose rows are the instances of the type -/
  tableOf : Array (Option Nat) := #[]
  /-- the fact types the app keeps or derives -/
  used : Array Bool := #[]
  /-- the parts of each type's identifier: how the text of it is taken apart -/
  comps : Array (Array String) := #[]
  /-- the keys and the mandatory roles of each fact type, with their sentences -/
  uniq : Array (List (List Nat × String)) := #[]
  must : Array (List (Nat × String)) := #[]
  /-- the rules by the fact type they state -/
  rules : Array (List Nat) := #[]
  deriving Inhabited

/-- A noun or a reading as the label of a column: its verb without the auxiliary that opens it. -/
def shortWords (s : String) : String :=
  match words s with
  | w :: r => if ["is", "was", "are", "has", "were", "a", "an"].contains w then
      match r with
      | "a" :: r => " ".intercalate r | "an" :: r => " ".intercalate r | r => " ".intercalate r
    else " ".intercalate (w :: r)
  | [] => ""

def joinWords (xs : List String) : String := " ".intercalate (xs.filter (· != ""))

/-- The label of the role `r` of a fact type, said of the instance that plays the other one. -/
def roleLabel (s : Schema) (f : FType) (r : Nat) : String := Id.run do
  let noun := s.tname f.players[r]!
  let some rd := f.readings.find? fun rd => rd.order.back? == some r && rd.order.size == f.players.size && rd.words.back? == some ""
      && rd.words[0]! == ""
    | -- no reading ends with it: the first one without its other noun
      match f.readings[0]? with
      | some rd =>
        let mut out := []
        for i in [0:rd.words.size] do
          out := out ++ [rd.words[i]!]
          if i < rd.order.size && rd.order[i]! == r then out := out ++ [(rd.adjs[i]!).replace "-" "", noun]
        let t := joinWords out
        return if t == noun ++ " has" then noun else t
      | none => return noun
  let n := rd.words.size
  let verb := shortWords (joinWords (rd.words.toList.take (n-1)))
  return joinWords [verb, (rd.adjs.back?.getD "").replace "-" "", noun]

def unaryLabel (f : FType) : String := match f.readings[0]? with
  | some rd => shortWords (joinWords rd.words.toList)
  | none => f.key

structure MapSt where
  tables : Array Table := #[]
  names : HashSet String := {}
  tableOf : Array (Option Nat) := #[]

abbrev M := StateM MapSt

def freshName (taken : HashSet String) (n : String) : String := Id.run do
  let mut k := 2
  let mut x := n
  while taken.contains x.toLower do x := n ++ " " ++ toString k; k := k + 1
  return x

def newTable (name : String) (type : Option Nat) : M Nat := do
  let st ← get
  let name := freshName st.names name
  set { st with tables := st.tables.push { name, type }, names := st.names.insert name.toLower }
  return st.tables.size

def addCol (t : Nat) (c : Col) : M Nat := do
  let st ← get
  let tb := st.tables[t]!
  let taken := tb.cols.foldl (fun (h : HashSet String) c => h.insert c.name.toLower) {}
  let c := { c with name := freshName taken c.name }
  set { st with tables := st.tables.modify t fun tb => { tb with cols := tb.cols.push c } }
  return tb.cols.size

/-- What the metamodel's own fact types an app speaks of in its rules and constraints, with all they follow from. -/
partial def usedFacts (s : Schema) (rules : Array (List Nat)) : Array Bool := Id.run do
  let mut used := s.facts.map fun f => !f.isMeta
  let mut todo : List Nat := []
  let legs := fun (p : Path) => (legsAll p.clauses).map (·.1)
  for c in s.constraints do if !c.isMeta then for d in c.denials do todo := legs d ++ todo
  for r in s.rules do if !r.isMeta then todo := r.head :: legs r.body ++ todo
  for m in s.machines do for t in m.transitions do todo := t.trigger :: t.guards ++ todo
  let mut seen : HashSet Nat := {}
  while !todo.isEmpty do
    match todo with
    | f :: rest =>
      todo := rest
      if !seen.contains f then
        seen := seen.insert f
        used := used.set! f true
        for r in rules[f]! do todo := legs s.rules[r]!.body ++ todo
    | [] => pure ()
  return used

def isAFact (s : Schema) (f : Nat) : Option Nat := match s.facts[f]!.kind with | .isA t => some t | _ => none

/-- The mapping of a schema. -/
partial def mapSchema (s : Schema) : Map := Id.run do
  let nf := s.facts.size
  let nt := s.types.size
  let mut rules : Array (List Nat) := Array.replicate nf []
  for i in (List.range s.rules.size).reverse do rules := rules.modify s.rules[i]!.head (i :: ·)
  let used := usedFacts s rules
  let mut uniq : Array (List (List Nat × String)) := Array.replicate nf []
  let mut must : Array (List (Nat × String)) := Array.replicate nf []
  for c in s.constraints do
    if !c.deontic then
      match c.shape with
      | .unique f rs => uniq := uniq.modify f fun l => l ++ [(rs.mergeSort, c.text)]
      | .mandatory f r => must := must.modify f fun l => l ++ [(r, c.text)]
      | _ => pure ()
  let roots := (Array.range nt).map s.root
  let keyOf := fun (f : Nat) => match uniq[f]!.head? with
    | some (rs, _) => rs
    | none => List.range s.facts[f]!.players.size
  -- the parts of an identifier
  let byName : HashMap String Nat := s.types.zipIdx.foldl (fun h (o, i) => h.insert o.name.toLower i) {}
  let rec comps (t : Nat) (depth : Nat) : Array (String × Nat) := Id.run do
    let r := roots[t]!
    let o := s.types[r]!
    if depth == 0 then return #[(o.name, r)]
    if o.ref.isEmpty then
      if let some f := o.objectifies then
        return ((keyOf f).toArray.map fun i => comps s.facts[f]!.players[i]! (depth-1)).flatten
    if o.ref.size ≥ 2 then
      return (o.ref.map fun n => match byName[n.toLower]? with
        | some u => if u == r then #[(n, r)] else
            let c := comps u (depth-1)
            if c.size == 1 then #[(n, c[0]!.2)] else c
        | none => #[(n, r)]).flatten
    return #[(match o.ref[0]? with | some n => n | none => o.name, r)]
  let compsOf := (Array.range nt).map fun t => comps t 6
  let mut st : MapSt := { tableOf := Array.replicate nt none }
  let mut places : Array (Option Place) := Array.replicate nf none
  let objOf : HashMap Nat Nat := s.types.zipIdx.foldl (fun h (o, i) => match o.objectifies with | some f => h.insert f i | none => h) {}
  -- the role a fact type is a function of
  let functionalSide := fun (f : Nat) => Id.run do
    let ft := s.facts[f]!
    if objOf.contains f then return none
    if ft.players.size == 1 then return some 0
    if ft.players.size != 2 then return none
    let cands := [0, 1].filter fun r => uniq[f]!.any fun (rs, _) => rs == [r] || rs == []
    match cands with
    | [] => return none
    | [r] => return some r
    | _ =>
      let m := fun r => must[f]!.any (·.1 == r)
      if m 0 && !m 1 then return some 0
      if m 1 && !m 0 then return some 1
      let v := fun (r : Nat) => s.types[ft.players[r]!]!.isValue
      return some (if v 0 && !v 1 then 1 else 0)
  let stored := fun (f : Nat) => used[f]! && (s.facts[f]!.mark.entered || s.facts[f]!.mark.stored)
  -- the table of a type, made when it is first asked for
  let tableFor := fun (t : Nat) (st : MapSt) => Id.run do
    let r := roots[t]!
    if let some k := st.tableOf[r]! then return (k, st)
    let o := s.types[r]!
    let mut (k, st) := (newTable o.name (some r)).run st
    st := { st with tableOf := st.tableOf.set! r (some k) }
    let mut key := #[]
    for (n, u) in compsOf[r]! do
      let (c, st') := (addCol k { name := n, type := u, notNull := true }).run st
      st := st'; key := key.push c
    st := { st with tables := st.tables.modify k fun tb => { tb with key } }
    return (k, st)
  -- types that hold functional facts first, so that they keep their names
  let objects := (List.range nf).filter fun f => match objOf[f]? with | some t => s.types[t]!.ref.isEmpty | none => false
  for f in objects ++ (List.range nf).filter (!objects.contains ·) do
    let ft := s.facts[f]!
    if !stored f then continue
    match ft.kind with
    | .part .. => continue
    | .isA t =>
      -- an asserted subtype is told by a column
      let r := roots[t]!
      if r != t && rules[f]!.isEmpty then
        let (k, st1) := tableFor t st
        let (c, st2) := (addCol k { name := "is " ++ s.tname t, type := t, flag := true }).run st1
        st := st2
        places := places.set! f (some { table := k, roles := #[st.tables[k]!.key], flag := some c })
      else if s.types[r]!.objectifies.isSome then
        let (_, st1) := tableFor t st; st := st1
    | _ =>
      match functionalSide f with
      | some r =>
        let (k, st1) := tableFor ft.players[r]! st
        st := st1
        let key := st.tables[k]!.key
        if ft.players.size == 1 then
          let (c, st1) := (addCol k { name := unaryLabel ft, type := ft.players[0]!, flag := true }).run st
          st := st1
          places := places.set! f (some { table := k, roles := #[key], flag := some c })
        else
          let o := 1 - r
          let u := ft.players[o]!
          let must' := must[f]!.any (·.1 == r) && roots[ft.players[r]!]! == ft.players[r]!
          let cs := compsOf[u]!
          let label := roleLabel s ft o
          let mut cols := #[]
          let taken := st.tables[k]!.cols.map (·.name.toLower)
          for (n, ut) in cs do
            let name := if cs.size == 1 then label else if taken.contains n.toLower then label ++ " " ++ n else n
            let (c, st1) := (addCol k { name, type := ut, notNull := must' }).run st
            st := st1; cols := cols.push c
          let roles := if r == 0 then #[key, cols] else #[cols, key]
          places := places.set! f (some { table := k, roles })
          let alt := (uniq[f]!.filter fun (rs, _) => rs == [o]).map (·.2)
          if !alt.isEmpty then
            st := { st with tables := st.tables.modify k fun tb => { tb with alts := tb.alts.push (cols, alt.toArray) } }
      | none =>
        -- a table of its own, or of the object that it is
        -- what is entered beside what follows; the two together are the view
        let name := match objOf[f]? with
          | some t => s.tname t
          | none => if ft.mark.derived && ft.mark.entered && !ft.mark.stored && !rules[f]!.isEmpty then ft.key ++ " entered" else ft.key
        let obj := objOf[f]?
        let withId := match obj with | some t => s.types[t]!.ref.size > 0 | none => false
        let mut k := 0
        if withId then
          let (k', st1) := tableFor obj.get! st
          k := k'; st := st1
        else
          let (k', st1) := (newTable name (obj.map (roots[·]!))).run st
          k := k'; st := st1
        let mut roles := #[]
        for i in [0:ft.players.size] do
          let u := ft.players[i]!
          let cs := compsOf[u]!
          let adj := match ft.readings[0]? with
            | some rd => match rd.order.findIdx? (· == i) with | some j => (rd.adjs[j]!).replace "-" "" | none => ""
            | none => ""
          let mut cols := #[]
          for (n, ut) in cs do
            let nm := if cs.size == 1 then joinWords [adj, s.tname u] else n
            let (c, st1) := (addCol k { name := nm, type := ut, notNull := true }).run st
            st := st1; cols := cols.push c
          roles := roles.push cols
        let key := ((keyOf f).toArray.map (roles[·]!)).flatten
        if !withId then
          st := { st with tables := st.tables.modify k fun tb => { tb with key } }
          if let some t := obj then st := { st with tableOf := st.tableOf.set! roots[t]! (some k) }
        let us := if withId then uniq[f]! else uniq[f]!.drop 1
        for (rs, text) in us do
          let cols := (rs.toArray.map (roles[·]!)).flatten
          if rs.mergeSort != (keyOf f).mergeSort || withId then
            st := { st with tables := st.tables.modify k fun tb => { tb with alts := tb.alts.push (cols, #[text]) } }
        places := places.set! f (some { table := k, roles, own := true })
  -- a key over several columns of one table
  for c in s.constraints do
    if let .external parts := c.shape then
      if !c.deontic then
        let cols := parts.map fun (f, r) => match places[f]! with
          | some p => if !p.own && p.flag.isNone then some (p.table, p.roles[r]!) else none
          | none => none
        if let some ((k, _) :: _) := cols.mapM id then
          if cols.all fun | some (k', cs) => k' == k && cs != st.tables[k]!.key | none => false then
            let key := (cols.filterMap fun x => x.map (·.2)).toArray.flatten
            st := { st with tables := st.tables.modify k fun tb => { tb with alts := tb.alts.push (key, #[c.text]) } }
  -- an object type that is said to have an instance and plays no role that keeps one
  for x in s.said do
    if let some t := isAFact s x.f then
      if st.tableOf[roots[t]!]!.isNone && !(s.facts.any fun f => f.kind == .said && f.players.any fun p => s.isSub p t) then
        let (_, st1) := tableFor t st; st := st1
  let tableOf := roots.map fun r => st.tableOf[r]!
  for t in [0:nt] do
    if roots[t]! == t then
      if let some k := tableOf[t]! then
        places := places.set! s.isA[t]! (some { table := k, roles := #[st.tables[k]!.key] })
  -- the columns that hold an instance of a type with a table are looked up when it goes, and those the paths join by
  let mut index : Array (HashSet (List Nat)) := Array.replicate st.tables.size {}
  for f in [0:nf] do
    if let some p := places[f]! then
      if (isAFact s f).isSome then continue
      for i in [0:p.roles.size] do
        let cols := p.roles[i]!.toList
        let tb := st.tables[p.table]!
        let isPrefix := fun (k : Array Nat) => k.toList.take cols.length == cols
        if !cols.isEmpty && !isPrefix tb.key && !(tb.alts.any fun (k, _) => isPrefix k) then
          if tableOf[s.facts[f]!.players[i]!]!.isSome || !s.types[s.facts[f]!.players[i]!]!.isValue then
            index := index.modify p.table fun h => h.insert cols
  let tables := st.tables.zipIdx.map fun (tb, i) => { tb with index := (index[i]!.toArray.map (·.toArray)).qsort fun a b => a.toList < b.toList }
  return { tables, places, tableOf, used, comps := compsOf.map (·.map (·.1)), uniq, must, rules }

/-! ### Data definition -/

def sqlName (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

/-- The name of a table or a view, relative to the cell of the store. -/
def storeName (s : String) : String := "\"\x01" ++ s.replace "\"" "\"\"" ++ "\""

/-- A value written into a view. -/
def sqlText (x : String) : String :=
  "'" ++ ((x.replace "'" "''").replace "\x01" "").replace "?" "'||char(63)||'" ++ "'"

def Table.ddl (t : Table) : Array String := Id.run do
  let names := fun (cs : Array Nat) => ", ".intercalate (cs.toList.map fun c => sqlName t.cols[c]!.name)
  let cols := t.cols.toList.map fun c => sqlName c.name ++ (if c.notNull then " NOT NULL" else "")
  let alts := t.alts.toList.map fun (a, _) => s!"UNIQUE ({names a})"
  let mut out := #[s!"CREATE TABLE {storeName t.name} ({", ".intercalate (cols ++ [s!"PRIMARY KEY ({names t.key})"] ++ alts)}) WITHOUT ROWID"]
  for (cs, i) in t.index.zipIdx do
    out := out.push s!"CREATE INDEX {storeName (t.name ++ " by " ++ toString (i+1))} ON {storeName t.name} ({names cs})"
  return out

/-- A table as the books write it: the key first, what is optional in brackets. -/
def Table.notation (t : Table) : String :=
  let col := fun (i : Nat) =>
    let c := t.cols[i]!
    let n := if t.key.contains i then "*" ++ c.name else c.name
    if c.notNull then n else "[" ++ n ++ "]"
  let alts := t.alts.toList.map fun (a, _) => " unique (" ++ ", ".intercalate (a.toList.map fun i => t.cols[i]!.name) ++ ")"
  s!"{t.name}({", ".intercalate ((List.range t.cols.size).map col)}){String.join alts}"

end Arest
