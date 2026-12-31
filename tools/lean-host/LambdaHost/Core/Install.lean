import LambdaHost.Core.NavIndexes
import LambdaHost.Core.DefaultExact
import LambdaHost.Core.Split

/-! # A compile as a change of the store

Schema extension is an ordinary step (AREST, Section 7): what a compile says of a store is facts, the definitions
among them, so a compile over a store that holds facts already is the difference between what it says and what the
compile before it said. Both sides are read back from their facts alone (Bootstrap.replay). The tables gain what is
new; the facts said now and not before are entered, and those said before and not now withdrawn, as any change is;
each fact type whose rules changed is derived anew from the facts its rules read, and the difference from what the
store holds of it is one more change; and each constraint that is new is asked of the whole population.

So the store passes through two changes of facts, of what is said and of the fact types derived anew, by the rules that
both compiles have (changed_exact). A plan is held to what that asks of it: that the two compiles differ in the rules of
no other fact type, and that what the changed rules read is derived from none of them (holdsB, plan_exact).

A new subtype link, or one taken back, changes no row the store keeps of who is an instance of what: those follow from
the rows and the links (Core.Membership). It changes what follows in the types above the link alone (follow_relinked),
so what reads a membership in one of these is derived anew, or asked again.

A Transition that a machine gains or loses moves nobody whose store holds no fact that triggers it, and a machine of a
new object type has nobody to start. So a changed machine asks for such facts, and none may be there. Nor may there be a
fact of a fact type that files its players under other types than before, or that is entered no more, being derived now;
nor a fact of a fact type, or an instance of an object type, that is no longer declared. What the readings said of these
is withdrawn first by the program that has them (serves), so what is there still is what somebody entered.

A declaration read another way is no extension, and the paper asks a migration of its own for it. There the plan says
what changed, and the store is built from the start. So it is where a step is refused. -/

namespace Core.Serve.Install
open Verbalization (Words)

/-- What a compile says of a store. -/
structure Side where
  S : CSchema
  mapping : Bootstrap.Mapping
  /-- The statements that make its tables, indexes and triggers. -/
  ddl : List String
  fts : List (String × List String)
  /-- The fact types that can be entered, by a caller or by what another system answers. -/
  P : List (String × Nat)
  fl : Filing
  /-- Each type with the supertypes above it. -/
  up : Membership.Links
  ms : List Machine
  /-- Instance-of, the Status an instance stands in, and the Transitions it passed. -/
  walked : List String
  /-- Each object type with its kind. -/
  types : List (String × String)
  /-- What else decides how an instance of an object type is kept: that it is independent, or stored through a Function. -/
  marks : List (String × String)
  /-- The facts the readings say, a value of the .env as its mask. -/
  said : List Fact
  /-- The fact types whose facts another system alone gives (readPlaces). -/
  reads : List String := []
  /-- Those that rules alone give. -/
  ruled : List String := []

/-- The mark of an object type whose values are kept as a Function gives them. -/
private def sealing := "stored through a Function"

private def pairsOf (p : List Fact) (k : String) : List (String × String) :=
  (ofType p k).filterMap fun | [a, b] => some (a, b) | _ => none

/-- A side read from the facts of its schema, those its readings say, and its statements. What is entered of a derived
fact type is a fact type of its own to it, so what the store of the compile before holds of that is what was entered. -/
def Side.of (m : Bootstrap.Model) (S : CSchema) (said : List Fact) (ddl : List String) : Side :=
  let D := entersIn m S
  let walked := walkedOf m
  let reads := readPlaces m S said
  let given := inputPlaces m S ++ reads
  let places := given
  { ddl, walked
    reads := reads.map (·.1)
    ruled := (m.fts.map Prod.fst).filter fun k => !given.any (·.1 == k)
    S := marked S D
    P := keptPlaces D places
    said := said ++ (said.map (mark D)).filter fun f => isMark D f.1
    mapping := storedMap m S
    fts := (keptTypes D m.fts).map fun (k, ns) => (k, ns.map (" ".intercalate ·))
    fl := inputFiling m places (walked.headD "")
    up := Membership.linksOf m.links
    ms := (inputMachines { m with controls := said } S).1
    types := pairsOf m.controls Bootstrap.objectKind
    marks := m.independentTypes.map (" ".intercalate ·, "independent") ++
      (ofType said "ObjectTypeIsStoredThroughFunction").filterMap fun r => r.head?.map (·, sealing) }

/-- What a side is by its schema alone, whatever its readings say of instances and whatever makes its tables. A compile
hands it to the next, which says the facts anew over it (Footing.side_eq). -/
structure Footing where
  m : Bootstrap.Model
  S : CSchema
  enters : List Dflt
  inputs : List (String × Nat)
  walked : List String
  marked : CSchema
  mapping : Bootstrap.Mapping
  fts : List (String × List String)
  up : Membership.Links
  types : List (String × String)
  independent : List (String × String)

def Footing.of (m : Bootstrap.Model) (S : CSchema) : Footing :=
  let inputs := inputPlaces m S
  let walked := walkedOf m
  let D := entersOf S inputs walked
  { m, S, inputs, walked
    enters := D
    marked := Core.marked S D
    mapping := storedMap m S D
    fts := (keptTypes D m.fts).map fun (k, ns) => (k, ns.map (" ".intercalate ·))
    up := Membership.linksOf m.links
    types := pairsOf m.controls Bootstrap.objectKind
    independent := m.independentTypes.map (" ".intercalate ·, "independent") }

/-- The side of a schema whose readings say these facts, its tables made by these statements. -/
def Footing.side (o : Footing) (said : List Fact) (ddl : List String) : Side :=
  let reads := readPlaces o.m o.S said
  let given := o.inputs ++ reads
  { ddl, walked := o.walked
    reads := reads.map (·.1)
    ruled := (o.m.fts.map Prod.fst).filter fun k => !given.any (·.1 == k)
    S := o.marked
    P := keptPlaces o.enters given
    said := said ++ (said.map (mark o.enters)).filter fun f => isMark o.enters f.1
    mapping := o.mapping
    fts := o.fts
    fl := inputFiling o.m given (o.walked.headD "")
    up := o.up
    ms := (inputMachines { o.m with controls := said } o.S).1
    types := o.types
    marks := o.independent ++
      (ofType said "ObjectTypeIsStoredThroughFunction").filterMap fun r => r.head?.map (·, sealing) }

/-- A side said over what was handed on is the side read from its schema's facts. -/
theorem Footing.side_eq (m : Bootstrap.Model) (S : CSchema) (said : List Fact) (ddl : List String) :
    (Footing.of m S).side said ddl = Side.of m S said ddl := rfl

/-- What changes a store of one compile into a store of the next. -/
structure Plan where
  /-- What the readings said of a fact type or an object type that is no longer declared, or of a fact type that files
  its players otherwise now. The program of the compile before withdraws it first: it knows what followed from it. -/
  first : List Fact := []
  /-- The constraints the readings declare no longer. What was entered about them goes with them, first as well. -/
  unruled : List String := []
  /-- For each fact type no longer said that could be entered, what its facts are and the statement that reads them. None
  may hold one. One that was only derived holds nothing entered and files nobody, so nothing is asked of it. -/
  gone : List (String × String) := []
  /-- The same for each fact type with facts that the links change, and none may hold one of these. A rule or a
  constraint takes the type of a membership from some: where no fact names a type whose instances change, it reads no
  membership that changed. A rule concludes others: where no player loses the role's type, none needs a row for it. -/
  clear : List (String × String) := []
  /-- The statements that change the tables. -/
  steps : List String := []
  adds : List Fact := []
  drops : List Fact := []
  /-- The fact types derived anew. -/
  heads : List String := []
  /-- Those and the fact types no longer said: the two compiles have the same rules for every other. -/
  moved : List String := []
  /-- What the rules of those derived anew read of the others, with all that is derived from. -/
  above : List String := []
  /-- Of those, the ones whose stored facts were all entered, since no rule gave any. -/
  kept : List String := []
  /-- How the compile before reads them. -/
  read : List Obj := []
  /-- The rules of those derived anew now. -/
  rules : CSchema := { ucs := [], mcs := [], rules := [] }
  /-- The constraints to ask of the whole population. -/
  checks : CSchema := { ucs := [], mcs := [], rules := [] }

/-! ## The difference -/

/-- Those of the second list that are not in the first, found by a key. -/
def fresh {α : Type} [BEq α] (key : α → String) (before now : List α) : List α :=
  let ix : Std.HashMap String (List α) := before.foldl (fun m x => m.insert (key x) (x :: m.getD (key x) [])) {}
  now.filter fun x => !(ix.getD (key x) []).contains x

theorem mem_fresh {α : Type} [BEq α] [LawfulBEq α] {key : α → String} {before now : List α} {x : α} :
    x ∈ fresh key before now ↔ x ∈ now ∧ x ∉ before := by
  have ix : ∀ (xs : List α) (m : Std.HashMap String (List α)) (k : String) (y : α),
      y ∈ (xs.foldl (fun m x => m.insert (key x) (x :: m.getD (key x) [])) m).getD k [] ↔
        (y ∈ xs ∧ key y = k) ∨ y ∈ m.getD k [] := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      intro m k y
      rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
      by_cases h : key a = k
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (⟨h, e⟩ | rfl | h)
          · exact .inl ⟨.inr h, e⟩
          · exact .inl ⟨.inl rfl, rfl⟩
          · exact .inr h
        · rintro (⟨rfl | h, e⟩ | h)
          · exact .inr (.inl rfl)
          · exact .inl ⟨h, e⟩
          · exact .inr (.inr h)
      · simp only [beq_iff_eq, h, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (⟨h, e⟩ | h)
          · exact .inl ⟨.inr h, e⟩
          · exact .inr h
        · rintro (⟨rfl | h', e⟩ | h')
          · exact absurd e h
          · exact .inl ⟨h', e⟩
          · exact .inr h'
  simp [fresh, ix]

/-- What a statement makes, and its name as the statement quotes it. -/
def made (sql : String) : String × String :=
  match sql.splitOn " IF NOT EXISTS " with
  | kind :: rest :: _ => ((kind.splitOn " ").getLastD "", "\"" ++ ((rest.splitOn "\"").getD 1 "") ++ "\"")
  | _ => ("", "")

/-- The fact types the constraints read. -/
def checkReads (S : CSchema) : List String :=
  (S.ucs.map (·.1) ++ S.mcs.flatMap (fun m => m.2.1 :: m.1.map (·.1)) ++
    (S.tests ++ S.xucs ++ S.subs.flatMap fun s => [s.1, s.2]).flatMap (·.legs.map (·.ft))).eraseDups

/-- The heads whose rules changed, with each a change to one of them passes through on its way to another: these are
derived together, from facts none of them derives. -/
def between (S : CSchema) (changed : List String) : List String :=
  let es := edges S
  let after := closeOver (along es) changed
  let up := closeOver (upward S) changed
  (changed ++ (es.map (·.2)).filter fun h => after.contains h && up.contains h).eraseDups

/-- The facts of these fact types the rules of a compile read and do not derive. -/
def readBy (S : CSchema) (moved : List String) : List String := (readsOf S).filter (!moved.contains ·)

/-- The rules for the fact types moved read those and readBy's, and the fact types above are readBy's with all they
are derived from, and none that moved (Apart). -/
def apartB (S : CSchema) (moved above : List String) : Bool :=
  let H := Std.HashSet.ofList moved
  let U := Std.HashSet.ofList above
  let up := fun (r : Join.JRule) => !U.contains r.head || r.legs.all (U.contains ·.ft)
  above.all (!H.contains ·) && (readBy (S.only moved.contains) moved).all U.contains && S.rules.all up &&
    S.aggs.all fun a => up { a.jr with head := a.head }

private def ruleKey (r : Join.JRule) : String := r.head ++ "\t" ++ "\t".intercalate (r.legs.map (·.ft))

/-- Two compiles have the same rules and aggregates for each fact type that did not move (AlikeBut). -/
def alikeB (o n : Side) (moved : List String) : Bool :=
  let H := Std.HashSet.ofList moved
  let same {α : Type} [BEq α] (key head : α → String) (xs ys : List α) : Bool :=
    (fresh key xs ys).all (H.contains <| head ·) && (fresh key ys xs).all (H.contains <| head ·)
  same ruleKey (·.head) o.S.rules n.S.rules && same (·.head) (·.head) o.S.aggs n.S.aggs

/-- What a plan is held to. -/
def holdsB (o n : Side) (p : Plan) : Bool := apartB n.S p.moved p.above && alikeB o n p.moved

deriving instance Hashable for Join.Arg, Join.Leg, Join.Op, Join.Comp, Join.JRule, Agg.AggOp, Agg.ARule, CSchema, Dflt

/-- How a join reads the memberships in some types: not at all, only beside a fact of another fact type that names one
of them at a role counted from 0, or at large. -/
inductive Reads where
  | nothing
  | beside (at_ : List (String × Nat))
  | atLarge

/-- How a join reads the memberships in these types. A leg names a type, or takes it from a fact of another fact type
that is not derived. -/
def readsIn (ik : String) (derived among : String → Bool) (r : Join.JRule) : Reads :=
  (r.legs.filter (·.ft == ik)).foldl (init := .nothing) fun (so : Reads) (l : Join.Leg) =>
    let here : Reads := match (l.args[1]? : Option Join.Arg) with
      | some (.val t) => if among t then .atLarge else .nothing
      | some (.var v) =>
        match r.legs.findSome? fun m => if m.neg || m.ft == ik || derived m.ft then none else
            (m.args.idxOf? (.var v)).map (m.ft, ·) with
        | some at_ => .beside [at_]
        | none => .atLarge
      | none => .atLarge
    match so, here with
    | .atLarge, _ | _, .atLarge => .atLarge
    | .nothing, x => x
    | x, .nothing => x
    | .beside a, .beside b => .beside (a ++ b)


/-- What a compile reads of its declarations that a store depends on: its tables and its rules, and how it files an
instance. These have one model (stands_unique), so a store of one compiler is as well a store of another that
reads the same. -/
def Side.mark (s : Side) : String :=
  toString (hash (s.S, s.P, s.fl, s.fts) :: [hash (s.mapping.tables, s.mapping.ddl, s.mapping.plans.map Obj.lambda),
    hash (toString (repr s.ms), s.walked, s.types, s.up, s.marks)])

private def masked (f : Fact) : Bool := f.2.any fun v => (v.splitOn "⟦env:").length > 1

/-- The constraints that the facts before declare and those now do not. A sentence that gives its constraint no name has
one from the compile, which numbers those of a fact type. So where another sentence has that name now, the constraint
is another. One that the readings name is the same whatever its text. -/
def unruled (before now : List Fact) : List String :=
  let texts := fun (p : List Fact) => Std.HashMap.ofList ((ofType p "ConstraintHasText").filterMap fun
    | [c, text] => some (c, text)
    | _ => none)
  let rules := fun (p : List Fact) => (ofType p classified).filterMap List.head?
  let (then_, now_, here) := (texts before, texts now, Std.HashSet.ofList (rules now))
  ((rules before).filter fun c => !here.contains c || (c.contains '.' && then_[c]? != now_[c]?)).eraseDups

/-- The fact types whose facts were another system's alone to give and that rules give now. What a read of them left in
the store is a copy of what is asked for again, and the rules say it from what is read now, so none of it is carried. -/
def rederived (o n : Side) : List String := o.reads.filter n.ruled.contains

/-- The change from one compile to the next, or what stands in its way. Both were made over one .env, so a value of it
is its place there. -/
def drafted (o n : Side) : Except String Plan := do
  let was {α : Type} (what : String) (ok : Bool) (x : α) : Except String α := if ok then .ok x else .error what
  was "the fact types an instance's type and Status are kept in" (o.walked == n.walked) ()
  -- the object types
  let kinds := Std.HashMap.ofList o.types
  let now := Std.HashMap.ofList n.types
  for (t, k) in o.types do
    was s!"what {t} is" (now.getD t k == k) ()
  -- those no longer said that the store keeps the instances of: it may hold none, so the table of one is empty
  let ceased := (o.types.filter fun x => !now.contains x.1 && x.2 != "value").map Prod.fst
  let theirs := Std.HashSet.ofList (ceased.filterMap fun t =>
    if o.mapping.top (t.splitOn " ") == t.splitOn " " then some (String.join (t.splitOn " ")) else none)
  for x in fresh Prod.fst o.marks n.marks do was s!"that {x.1} is {x.2}" (!kinds.contains x.1) ()
  for x in fresh Prod.fst n.marks o.marks do was s!"that {x.1} is {x.2}" (!now.contains x.1) ()
  -- the fact types, each kept where it was
  let plansOf (s : Side) : Std.HashMap String (List String) := .ofList (s.mapping.plans.filterMap fun
    | .q [.a k, .a read, .a put, .a drop] => some (k, [read, put, drop])
    | _ => none)
  let (fn, po, pn) := (Std.HashMap.ofList n.fts, plansOf o, plansOf n)
  let (lo, ln) := (o.fl.heads.index, n.fl.heads.index)
  let (eo, en) := (Std.HashMap.ofList o.P, Std.HashMap.ofList n.P)
  let mut lost := []
  let mut restated := []
  for (k, ns) in o.fts do
    match fn[k]? with
    | none => if let some (read :: _) := po[k]? then lost := (k, read) :: lost
    | some ns' =>
      was s!"the players of {k}" (ns == ns') ()
      was s!"where {k} is stored" (po[k]? == pn[k]?) ()
      if lo[k]? != ln[k]? || (eo.contains k && !en.contains k) then restated := k :: restated
  -- the tables
  let left := Std.HashSet.ofList (lost.map (·.1))
  let tabs := Std.HashMap.ofList (n.mapping.tables.map fun (t, x) => (t, x))
  let mut steps := []
  let mut altered := []
  let emptied := Std.HashSet.ofList (n.ddl.map made)
  let own := Std.HashSet.ofList (lost.map fun x => o.mapping.own x.1)
  for (t, cs, ks) in o.mapping.tables do
    let q := Sql.quote t
    match tabs[t]? with
    | none =>
      was s!"the table {t}" (if cs.head? == some t then theirs.contains t else own.contains t) ()
      steps := s!"DROP TABLE {q}" :: steps
    | some (cs', ks') =>
      let (less, more) := (cs.filter (!cs'.contains ·), cs'.filter (!cs.contains ·))
      was s!"the table {t}" (ks == ks' && less.all left.contains && (cs.head? == some t || (less.isEmpty && more.isEmpty))) ()
      -- a row that held a dropped column alone is one that a cleared cell would have taken away (referenceDDL)
      let vacant := if less.isEmpty || !emptied.contains ("TRIGGER", Sql.quote (t ++ ".vacant")) then [] else
        [s!"DELETE FROM {q} WHERE " ++ " AND ".intercalate ((cs'.drop 1).map fun c => Sql.quote c ++ " IS NULL")]
      altered := less.map (fun c => s!"ALTER TABLE {q} DROP COLUMN {Sql.quote c}") ++
        more.map (fun c => s!"ALTER TABLE {q} ADD COLUMN {Sql.quote c} TEXT") ++ vacant ++ altered
  let had := Std.HashSet.ofList (o.mapping.tables.map fun x => Sql.quote x.1)
  let undone := (fresh id n.ddl o.ddl).filterMap fun s => match made s with
    | ("TABLE", _) => none
    | (kind, name) => some s!"DROP {kind} IF EXISTS {name}"
  let done := (fresh id o.ddl n.ddl).filter fun s => match made s with
    | ("TABLE", name) => !had.contains name
    | _ => true
  -- the facts said
  let key := fun (f : Fact) => f.1 ++ "\t" ++ f.2.headD ""
  -- What is entered of a derived fact type is a fact type of its own, which goes with the last of its rules. What the
  -- readings said of it is withdrawn there, with what followed from it, and is said of the fact type itself again.
  let whose := Std.HashMap.ofList (n.fts.map fun x => ("entered " ++ x.1, x.1))
  let again := Std.HashSet.ofList (restated ++ lost.filterMap fun x => whose[x.1]?)
  let ik := n.walked.headD ""
  let (off, stays) := o.said.partition fun f => left.contains f.1 || again.contains f.1 ||
    (f.1 == ik && (f.2[1]?).any ceased.contains)
  let first := off.filter fun f => eo.contains f.1 && !masked f
  let said := fresh key stays n.said
  let unsaid := fresh key n.said stays
  for f in unsaid do was s!"a value of the .env in {f.1}" (!masked f) ()
  -- the rules
  let byHead (s : Side) : Std.HashMap String (List Join.JRule × List Agg.ARule) :=
    let m := s.S.rules.reverse.foldl (fun m r => let (a, b) := m.getD r.head ([], []); m.insert r.head (r :: a, b)) {}
    s.S.aggs.reverse.foldl (fun m g => let (a, b) := m.getD g.head ([], []); m.insert g.head (a, g :: b)) m
  let (ro, rn) := (byHead o, byHead n)
  -- what reads a membership in a type whose instances the links change
  let linked := Membership.relinked (fun t => kinds.contains t && now.contains t) o.up n.up
  let among := Std.HashSet.ofList linked
  let concluded := Std.HashSet.ofList (ruleHeads n.S.lv)
  for (t, how) in o.marks ++ n.marks do
    was s!"a supertype of an instance of {t}, which is {how}" (how != "independent" || !among.contains t) ()
  for m in n.ms do was s!"a supertype of an instance of {m.ty}, which has a state machine" (!among.contains m.ty) ()
  was s!"a supertype of what a rule concludes of {ik}" (linked.isEmpty || !concluded.contains ik) ()
  let reads : Join.JRule → Reads := fun r => if linked.isEmpty then .nothing else
    match readsIn ik concluded.contains among.contains r with
    | .beside at_ => if (o.said ++ n.said).any fun f => at_.any fun (k, i) => f.1 == k && (f.2[i]?).any among.contains
        then .atLarge else .beside at_
    | x => x
  let moves : Join.JRule → Bool := fun r => match reads r with | .atLarge => true | _ => false
  let joinsOf := fun (S : CSchema) =>
    S.rules ++ S.aggs.map (·.jr) ++ S.tests ++ S.xucs ++ S.subs.flatMap fun s => [s.1, s.2]
  let besides : List (String × Nat) := ((joinsOf o.S ++ joinsOf n.S).flatMap fun r => match reads r with
    | .beside at_ => at_
    | _ => []).eraseDups
  -- the rows of a fact type of the compile before whose player at a role, counted from 0, is so
  let words := fun (ns : List String) => ns.map (·.splitOn " ")
  let oneOf := fun (ts : List String) => s!" IN ({Sql.commas (ts.map fun t => "'" ++ t.replace "'" "''" ++ "'")})"
  -- a value kept through a Function is kept sealed, and no account of the rows shows it
  let hides := (o.marks.filter (·.2 == sealing)).map (·.1)
  let shown := fun (ns cols : List String) => cols.mapIdx fun i col => if (ns[i]?).any hides.contains then "'⟦sealed⟧'" else col
  let rowsWhere := fun (why k : String) (i : Nat) (so : String → String) => do
    let some ns := o.fts.lookup k | pure []
    let some p := Sql.projectionIn o.mapping.top o.mapping.own o.mapping.group k (words ns) | throw s!"how {k} is read"
    let some col := p.columns[i]? | throw s!"how {k} is read"
    pure [(s!"facts of {k} that {why}", p.selectCols (shown ns p.columns) ++ (if p.group.isSome then " AND " else " WHERE ") ++ so col)]
  let rowsOf := rowsWhere "the subtype links change"
  let mut clear := []
  -- the kept rows of who is an instance of what: a player and its type
  let members := fun (_ : Unit) => do
    let some ps := Bootstrap.keptPlayers o.mapping.group (o.fts.map fun x => (x.1, words x.2)) | throw s!"how {ik} is read"
    pure (Sql.quote (Sql.ownCol ps 0), Sql.quote (Sql.ownCol ps 1), Sql.quote (o.mapping.own Bootstrap.kept))
  if !ceased.isEmpty then
    let (x, y, rows) ← members ()
    clear := [(s!"instances of {", ".intercalate ceased}, no longer declared", s!"SELECT {x}, {y} FROM {rows} WHERE {y}{oneOf ceased}")]
  -- a fact type that files its players under other types, or is entered no more: none of its facts is there
  for k in restated do
    clear := clear ++ (← rowsWhere "file their players under other types now, or are entered no more" k 0 (· ++ " IS NOT NULL"))
  -- the state machines: the Transitions that both have keep their order, and nothing has triggered another
  for t in ((o.ms ++ n.ms).map (·.ty)).eraseDups do
    let (before, after) := (o.ms.filter (·.ty == t), n.ms.filter (·.ty == t))
    if toString (repr before) != toString (repr after) then
      match before, after with
      | [], _ => was "a state machine" (!kinds.contains t && (Membership.below n.up t).all (!kinds.contains ·)) ()
      | _, [] => was "a state machine" (!now.contains t && (Membership.below o.up t).all (!now.contains ·)) ()
      | [a], [b] =>
        was "a state machine" (a.start == b.start && a.ends == b.ends &&
          a.steps.filter b.steps.contains == b.steps.filter a.steps.contains) ()
        for s in a.steps.filter (!b.steps.contains ·) ++ b.steps.filter (!a.steps.contains ·) do
          if (o.fts.lookup s.k).isSome then
            clear := clear ++ (← rowsWhere s!"trigger the Transition '{s.tr}', which changed" s.k (s.pos - 1) (· ++ " IS NOT NULL"))
        for s in a.steps.filter (!b.steps.contains ·) do
          clear := clear ++ (← rowsWhere s!"say that the Transition '{s.tr}' was passed, which changed" (o.walked.getD 2 "") 1 (· ++ oneOf [s.tr]))
      | _, _ => throw "a state machine"
  for (k, i) in besides do clear := clear ++ (← rowsOf k i (· ++ oneOf linked))
  -- a player that only a rule gives the role has a row for the role's type where it is no instance of the type otherwise
  for (k, rs) in n.fl.heads do
    if !linked.isEmpty && concluded.contains k then
      for (i, ns) in rs do
        for t in ns do
          let losing := (o.up.map Prod.fst).filter fun s =>
            now.contains s && (Membership.above o.up s).contains t && !(Membership.above n.up s).contains t
          if !losing.isEmpty then
            let (x, y, rows) ← members ()
            let of := fun ts => s!"(SELECT {x} FROM {rows} WHERE {y}{oneOf ts})"
            clear := clear ++ (← rowsOf k (i - 1) fun c =>
              s!"{c} IN {of losing} AND {c} NOT IN {of (Membership.below n.up t)}")
  let every := ((o.S.rules ++ n.S.rules).map (·.head) ++ (o.S.aggs ++ n.S.aggs).map (·.head)).eraseDups
  let changed := every.filter fun k => !left.contains k && (ro.getD k ([], []) != rn.getD k ([], []) ||
    (let (rs, gs) := rn.getD k ([], []); rs.any moves || gs.any (moves ·.jr)))
  let heads := between n.S changed
  for k in n.walked do was s!"a rule for {k}" (k == "" || !heads.contains k) ()
  -- what was entered of a derived fact type that keeps none under a name of its own is told where no rule gave any
  for k in heads do was s!"what was entered of {k}" (!eo.contains k || ro.getD k ([], []) == ([], [])) ()
  let moved := heads ++ lost.map (·.1)
  let rules := n.S.only moved.contains
  let kept := heads.filter eo.contains
  -- the constraints: those said now and not before, and those that read values stated otherwise or a membership that the
  -- links change
  let lits := fresh Prod.fst o.S.lits n.S.lits ++ fresh Prod.fst n.S.lits o.S.lits
  let stated := Std.HashSet.ofList (lits.map (·.1))
  let anew := fun (r : Join.JRule) => r.legs.any (stated.contains ·.ft) || moves r
  let sign := fun (r : Join.JRule) => r.head ++ "\t" ++ "\t".intercalate (r.legs.map (·.ft))
  let joins (before now : List Join.JRule) := fresh sign (before.filter (!anew ·)) now
  -- a mandatory role that was one before is asked of the roles that now count beside those that did: the players of
  -- the others play it already
  let roleKey := fun (ft : String) (k : Nat) => s!"{k} {ft}"
  let played : Std.HashMap String (Std.HashSet (String × Nat)) := o.S.mcs.foldl (fun h (plays, ft, k) =>
    h.insert (roleKey ft k) ((h.getD (roleKey ft k) {}).insertMany plays)) {}
  let checks : CSchema := {
    ucs := fresh Prod.fst o.S.ucs n.S.ucs
    mcs := (fresh (·.2.1) o.S.mcs n.S.mcs).filterMap fun (plays, ft, k) =>
      let more := plays.filter fun x => !(played.getD (roleKey ft k) {}).contains x
      if more.isEmpty then none else some (more, ft, k)
    rules := []
    tests := joins o.S.tests n.S.tests
    lits := n.S.lits
    xucs := joins o.S.xucs n.S.xucs
    subs := fresh (fun s => sign s.1) (o.S.subs.filter fun s => !anew s.1 && !anew s.2) n.S.subs }
  return {
    first
    unruled := unruled o.said n.said
    gone := ← (lost.filter (eo.contains ·.1)).mapM fun (k, read) => do
      let why := match whose[k]? with
        | some k => s!"what was entered of {k}"
        | none => s!"facts of {k}, which is no longer declared"
      if (o.fts.lookup k).any (·.any hides.contains) then
        pure (why, ((← rowsWhere "" k 0 (· ++ " IS NOT NULL")).head?.map (·.2)).getD read)
      else pure (why, read)
    clear
    heads, moved, checks, kept
    above := (closeOver (upward n.S) (readBy rules moved)).toList
    steps := undone ++ steps ++ altered ++ done
    adds := said, drops := unsaid
    read := o.mapping.plans.filter fun | .q (.a k :: _) => kept.contains k | _ => false }

/-- The change from one compile to the next, held to what makes it exact, or what stands in its way. -/
def plan (o n : Side) : Except String Plan := do
  let p ← drafted o n
  if holdsB o n p then
    return { p with rules := n.S.only p.moved.contains }
  else throw "the order of its rules"

/-- Whether a plan asks any constraint. -/
def Plan.asks (p : Plan) : Bool :=
  !(p.checks.ucs.isEmpty && p.checks.mcs.isEmpty && p.checks.tests.isEmpty && p.checks.xucs.isEmpty && p.checks.subs.isEmpty)

/-! ## What a plan is held to makes it exact -/

theorem mem_readsOf {S : CSchema} {g : String} :
    g ∈ readsOf S ↔ (∃ r ∈ S.rules, ∃ l ∈ r.legs, l.ft = g) ∨ ∃ a ∈ S.aggs, ∃ l ∈ a.jr.legs, l.ft = g := by
  simp only [readsOf, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map]

theorem apartB_sound {S : CSchema} {moved above : List String} (h : apartB S moved above = true) :
    Apart S moved.contains (readBy (S.only moved.contains) moved).contains above.contains := by
  simp only [apartB, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hnone, hbelow⟩, hr⟩, ha⟩ := h
  have hread : ∀ g, g ∈ readsOf (S.only moved.contains) → moved.contains g = true ∨
      (readBy (S.only moved.contains) moved).contains g = true := fun g hg => by
    cases hm : moved.contains g
    · exact .inr (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hg, by rw [hm]; rfl⟩))
    · exact .inl rfl
  exact {
    legs := fun r h hH l hl => hread _ (mem_readsOf.mpr (.inl ⟨r, mem_only_rules.mpr ⟨h, hH⟩, l, hl, rfl⟩))
    folds := fun a h hH l hl => hread _ (mem_readsOf.mpr (.inr ⟨a, mem_only_aggs.mpr ⟨h, hH⟩, l, hl, rfl⟩))
    below := fun g hg => hbelow g (List.contains_iff_mem.mp hg)
    reads := ⟨fun r h hU l hl => (hr r h).resolve_left (by rw [hU]; nofun) l hl,
      fun a h hU l hl => (ha a h).resolve_left (by rw [hU]; nofun) l hl⟩
    none := fun g hg => hnone g (List.contains_iff_mem.mp hg) }

theorem alikeB_sound {o n : Side} {moved : List String} (h : alikeB o n moved = true) :
    AlikeBut moved.contains o.S n.S [] [] := by
  simp only [alikeB, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have both {α : Type} [BEq α] [LawfulBEq α] {key head : α → String} {xs ys : List α}
      (h1 : ∀ x ∈ fresh key xs ys, moved.contains (head x) = true)
      (h2 : ∀ x ∈ fresh key ys xs, moved.contains (head x) = true) (x : α) (hx : moved.contains (head x) = false) :
      x ∈ xs ↔ x ∈ ys := by
    constructor <;> intro h <;> refine Decidable.byContradiction fun hn => ?_
    · rw [h2 x (mem_fresh.mpr ⟨h, hn⟩)] at hx; cases hx
    · rw [h1 x (mem_fresh.mpr ⟨h, hn⟩)] at hx; cases hx
  exact ⟨both h1 h2, both h3 h4, fun _ _ => .rfl⟩

theorem plan_holds {o n : Side} {p : Plan} (h : plan o n = .ok p) :
    holdsB o n p = true ∧ p.rules = n.S.only p.moved.contains := by
  simp only [plan, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · rename_i hb
      cases h
      exact ⟨hb, rfl⟩
    · cases h

/-! ## The change -/

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def bin (k : String) (x y : Form) := op k (.pair x y)
private def append (x y : Form) := bin "concat" x y
private def minus (x y : Form) := Form.comp diffF (.pair x y)
private def names (ks : List String) := Form.const (atoms ks)
private def nilF := Form.const (.q [])

/-- A change weighed for what the store holds of any fact type (weighF), and made. -/
def change : String := "app:install_change"
def firstName : String := "app:install_first"
def putName : String := "app:install_put"
def modelName : String := "app:install_model"
def readName : String := "app:install_read"

private def committed (verdict : Form) := bin "eq" (.comp (.sel 1) verdict) (.const (.a "committed"))
private def rebuild (why : Form) := listF [.const (.a "rebuild"), why]
private def installed := Form.const (.q [.a "installed"])

/-- ⟨database, what was entered of the fact types derived anew, the verdict on the facts said and withdrawn⟩ to
"installed" and the violations of obligations that the change adds, as a write that is made tells them
(commitAfterF). -/
private def installedTelling : Form :=
  let tl := Form.comp (.prim "tl")
  listF [.const (.a "installed"),
    .comp (.prim "concat") (.comp (.alpha (.sel 2)) (tl (tl (tl (.comp (.prim "tl") (.sel 3))))))]

/-- A database of the compile before to its facts of these fact types. -/
private def readF (ks : List String) : Form :=
  .comp factsOfF (op readName (.pair (.prim "id") (names ks)))

/-- A database of the compile before to what was entered of the fact types derived anew that no rule gave any fact of.
What was entered of any other has a name of its own, which stays. -/
def enteredF (p : Plan) : Form := if p.kept.isEmpty then nilF else readF p.kept

/-- The facts that are of the fact types derived anew. -/
private def among (p : Plan) (facts : Form) : Form := .comp (.filter (bin "member" (.sel 1) (names p.heads))) facts

/-- The constraints that read one of these fact types, the names they are told by first. A sentence can give several
under one name, so each of that name is among them. -/
def awaiting (S : CSchema) (names : List String) (heads : List String) : List String × CSchema :=
  let H := Std.HashSet.ofList heads
  let all := if heads.isEmpty then [] else (singles S).zip names
  let told := Std.HashSet.ofList ((all.filter fun x => (checkReads x.1).any H.contains).map (·.2))
  let those := (all.filter (told.contains ·.2)).map (·.1)
  let of {α : Type} (part : CSchema → List α) : List α := those.flatMap part
  (told.toList, { ucs := of (·.ucs), mcs := of (·.mcs), rules := [], tests := of (·.tests), xucs := of (·.xucs), subs := of (·.subs) })

/-- The facts said and withdrawn, as a change of the store at 1. -/
private def theirsF (say : List Fact → Form) (p : Plan) : Form := listF [.sel 1, say p.adds, .const (popObj p.drops)]

/-- A database to it with what was entered of the fact types derived anew, the tables changed, and the verdict on the
facts said and withdrawn. What was entered of these is the readings' to say from now on, so it is no longer kept among
the facts entered since the store was built. -/
def saidF (say : List Fact → Form) (p : Plan) : Form :=
  let theirs := p.adds ++ p.drops ++ p.first
  let tables := if p.steps.isEmpty && theirs.isEmpty then nilF else
    bin "sqlite:program" (.sel 1) (append (.const (.q (p.steps.map fun s => .q [.a "exec", .a s])))
      (op "app:drop_steps" (.comp Sql.sinceF (.const (popObj theirs)))))
  let verdict := op change (theirsF say p)
  .comp (listF [.sel 1, .sel 2, verdict]) (.comp (listF [.sel 1, .sel 2, tables]) (.pair (.prim "id") (enteredF p)))

/-- ⟨database, what was entered of them⟩ to the verdict on the fact types derived anew: the model of what their rules
read and of what is entered of them, less what the store holds of them, put, and what it holds less that model,
withdrawn. -/
def derivedF (say : List Fact → Form) (p : Plan) : Form :=
  let mine := fun (fs : List Fact) => fs.filter fun f => p.heads.contains f.1
  let entered := append (minus (.sel 2) (.const (popObj (mine p.drops)))) (say (mine p.adds))
  let read := readBy p.rules p.moved
  let model := among p (op modelName (append (.comp loadFactsF (.pair (.sel 1) (names read))) entered))
  .comp (op change (listF [.sel 1, minus (.sel 2) (.sel 3), minus (.sel 3) (.sel 2)]))
    (listF [.sel 1, model, .comp loadFactsF (.pair (.sel 1) (names p.heads))])

/-- A database to the violations its facts hold of the constraints that are new, beside their names. -/
def checkedF (ik : String) (player : String → Nat → String) (p : Plan) : Form :=
  .comp (namedF (vnames p.checks player) (tellings p.checks)) (.comp (checkAllF p.checks ik) (.comp (heldF ik)
    (bin "app:load" (.prim "id") (names (checkReads p.checks)))))

/-- A database of the compile before to ⟨"installed"⟩, where it is now one of this compile, or to ⟨"rebuild", why⟩.
A constraint that reads a fact type derived anew can stand in the way of the facts said, as where a new instance has to
have what only a rule gives it. Where nothing else does, they are put with nothing asked, and the constraints that await
the derived facts are asked of the whole population after them.

A change of facts alone, by the rules, the constraints and the obligations of the compile before, is a write like any
other, so the obligations it does not meet are known with its verdict, and it answers them (installedTelling). After any
other change the obligations are asked of the store (unmetF). -/
def installF (ik : String) (player : String → Nat → String) (say : List Fact → Form) (p : Plan)
    (await : List String × CSchema) (alone : Bool := false) : Form :=
  let held := fun (asked : List (String × String)) =>
    Form.comp (.filter (op "not" (op "null" (.sel 2)))) (listF (asked.map fun (what, sql) =>
      listF [.const (.a what), op "sqlite:query" (listF [.prim "id", .const (.a sql), nilF])]))
  let check := fun (p : Plan) => if !p.asks then installed else
    Form.comp (.cond (.prim "null") installed (rebuild (.prim "id"))) (checkedF ik player p)
  let derive := fun (last : Form) => if p.heads.isEmpty then Form.comp last (.sel 1) else
    Form.comp (.cond (committed (.sel 2)) (.comp last (.sel 1)) (rebuild (.comp (.sel 2) (.sel 2))))
      (.pair (.sel 1) (derivedF say p))
  let refused := rebuild (Form.comp (.sel 2) (.sel 3))
  let early := if await.1.isEmpty then refused else
    let others := Form.comp (.filter (op "not" (bin "member" (.sel 1) (names await.1)))) (.comp (.sel 2) (.sel 3))
    let C := await.2
    let all := { p with checks := { p.checks with
      ucs := p.checks.ucs ++ C.ucs, mcs := p.checks.mcs ++ C.mcs, tests := p.checks.tests ++ C.tests
      xucs := p.checks.xucs ++ C.xucs, subs := p.checks.subs ++ C.subs } }
    .cond (op "null" others) (.comp (.cond (committed (.sel 3)) (derive (check all)) refused)
      (listF [.sel 1, .sel 2, op putName (theirsF say p)])) refused
  let go := Form.comp (.cond (committed (.sel 3)) (if alone then installedTelling else derive (check p)) early)
    (saidF say p)
  let clearOf := fun (asked : List (String × String)) (go : Form) => if asked.isEmpty then go else
    .cond (op "null" (held asked)) go (rebuild (held asked))
  clearOf p.gone (clearOf p.clear go)

/-- What a program says for an install: the change of facts that one of its own makes, the same with nothing asked, and
the withdrawal that the next compile's asks of it first (Plan.first), with what was entered about the constraints that
it declares no longer (Plan.unruled). No constraint is asked of that, as the next compile has others: the store it
leaves is the one its own readings give without those facts. -/
def serves (A : App) : List (String × (Unit → V)) :=
  let about := Form.comp (.alpha (.sel 1)) (.comp (.filter (namesRuleF (rulePlaces A.places A.fts A.up) true))
    (bin "distr" Sql.sinceFactsF (rulesF (.prim unruledName))))
  let withdraw : Form := .comp (commitF A "app:install_weigh") (listF [.prim "id", nilF,
    op "dedup" (bothF A (append (.prim firstName) (.cond (op "null" (.prim unruledName)) nilF about)))])
  [(change, fun _ => (commitF A "app:weigh" (since := false)).toV),
   ("app:install_weigh", fun _ => (weighF A (judge := false)).toV),
   (putName, fun _ => (commitF A "app:install_weigh" (since := false)).toV), ("app:install_withdraw", fun _ => withdraw.toV)]

/-- What a compile says beside its program of the constraints that are others now (unruled). -/
def unruledDef (rules : List String) : String × (Unit → V) :=
  (unruledName, fun _ => (Form.const (.q (rules.map fun c => .q [.a c]))).toV)

/-- What a compile says beside its program of the fact types that rules give now and only a read gave before (rederived). -/
def rederivedDef (types : List String) : String × (Unit → V) :=
  (rederivedName, fun _ => (Form.const (.q (types.map .a))).toV)

/-- The definitions an install is run by, beside those of the program it installs. -/
def definitions (ik : String) (player : String → Nat → String) (say : List Fact → Form) (p : Plan)
    (await : List String × CSchema := ([], { ucs := [], mcs := [], rules := [] })) (again : List String := [])
    (alone : Bool := false) : List (String × (Unit → V)) :=
  (if p.read.isEmpty then [] else [(readName, fun _ => (Sql.loadF (Sql.keyed p.read)).toV)]) ++
  (if p.heads.isEmpty then [] else [(modelName, fun _ => closeStrataAV (strataA p.rules))]) ++
  (if p.first.isEmpty && p.unruled.isEmpty then [] else [(firstName, fun _ => (Form.const (popObj p.first)).toV)]) ++
  [unruledDef p.unruled, rederivedDef again] ++
  [("app:install", fun _ => (installF ik player say p await alone).toV)]

/-! ## The statement -/

open Mu Algebra

/-- **A compile installed by its plan is exact.** The store of the compile before stands over what was entered, P, by
that compile's rules (Stands), and the next compile's is the model of what is entered of it, P'. By the rules both
compiles have, those of every fact type but the ones the plan moves, each stands with its facts of those as entered: so
the one becomes the other by changes of facts to a store of these rules. And whatever a store that so stands over P'
holds of the fact types moved, the model of their rules over the facts it holds of those they read, and what is entered
of them, holds the facts the next compile's store has of them (derivedF). Lambda's evaluator answers that model
(closeStrataAV) wherever each aggregate's fold answers.

What is entered of a derived fact type is a fact type of its own (EnteredKept), which no plan moves: it stays as it was.

It is so of every plan there is (plan), wherever each aggregate folds a group's values to one answer in any order, as a
count does. That each change is made so that the store stands after it is the write path's (DeltaExact,
StratifiedInstall), and that the tables keep the facts they hold is what the plan's steps, which only add a column or a
table or drop one that holds nothing, ask of SQL. -/
def Exact (reg : Reg) : Prop :=
  ∀ (o n : Side) (p : Plan), plan o n = .ok p → WF n.S → Stratified n.S.lv → (∀ a ∈ n.S.aggs, a.Sym) →
    ∀ (P P' M : List Fact), Stands o.S [] P M →
    let moved := p.moved.contains
    let kept := n.S.only (!moved ·)
    let M' := modelSpec n.S P'
    let anew := fun X => factsFor (readBy p.rules p.moved).contains X ++ factsFor moved P'
    Stands n.S [] P' M' ∧
    Stands kept [] (factsFor (!moved ·) P ++ factsFor moved M) M ∧
    Stands kept [] (factsFor (!moved ·) P' ++ factsFor moved M') M' ∧
    ∀ X, Stands kept [] (factsFor (!moved ·) P' ++ factsFor moved X) X →
      Core.Same (factsFor moved (modelSpec p.rules (anew X))) (factsFor moved M') ∧
      (answersSpec p.rules (anew X) = true →
        Den dedupTable reg (closeStrataAV (strataA p.rules)) (popObj (anew X)).toV =
          some (popObj (modelSpec p.rules (anew X))).toV)

theorem exact (reg : Reg) : Exact reg := by
  intro o n p hp hw hst hs P P' M hM
  obtain ⟨h, hr⟩ := plan_holds hp
  have h := Bool.and_eq_true_iff.mp h
  have hf : Fresh n.S [] := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hE : Entries [] P' := fun _ _ _ => nofun
  obtain ⟨h1, h2, h3⟩ := changed_exact hst hs hf hE (alikeB_sound h.2) (apartB_sound h.1) hM
  rw [defaultModel_nil] at h2 h3
  refine ⟨modelSpec_stands hst P', h1, h2, fun X hX => ⟨?_, fun hA => ?_⟩⟩
  · have h := h3 X hX
    rw [show dfltsFor p.moved.contains [] = [] from rfl, defaultModel_nil] at h
    rw [hr]
    exact h
  · refine closeStrataAV_den dedupTable_core (dedupSpec dedupTable_defs) _ _ (fun q hq a ha => ?_) hA
    have := (mem_strataA hq).2 a ha
    rw [hr] at this
    exact (hw.2 a (mem_only_aggs.mp this).1).1

end Core.Serve.Install
