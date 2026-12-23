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
  /-- The fact types that can be entered. -/
  P : List (String × Nat)
  fl : Filing
  /-- Each type with the supertypes above it. -/
  up : Membership.Links
  ms : List Machine
  dflts : List Dflt
  /-- Instance-of, the Status an instance stands in, and the Transitions it passed. -/
  walked : List String
  /-- Each object type with its kind. -/
  types : List (String × String)
  /-- What else decides how an instance of an object type is kept: that it is independent, or stored through a Function. -/
  marks : List (String × String)
  /-- The facts the readings say, a value of the .env as its mask. -/
  said : List Fact

private def pairsOf (p : List Fact) (k : String) : List (String × String) :=
  (ofType p k).filterMap fun | [a, b] => some (a, b) | _ => none

/-- A side read from the facts of its schema, those its readings say, and its statements. -/
def Side.of (m : Bootstrap.Model) (S : CSchema) (said : List Fact) (ddl : List String) : Side :=
  let fts := m.fts
  let primary := m.speech.filterMap fun f => do
    let r ← f.readings.head?
    return (Verbalization.render f r, f.name)
  let key := fun (r : Verbalization.BReading) => (primary.lookup r.unbind).getD ""
  let ik := key instReading
  let walked := [ik, key ⟨Join.instanceNoun, [(["is", "currently", "in"], [], ["Status"])], []⟩,
    key ⟨Join.instanceNoun, [(["has", "passed"], [], ["Transition"])], []⟩]
  let P := inputPlaces m S
  { S, ddl, P, walked, said, mapping := m.mapping
    fts := fts.map fun (k, ns) => (k, ns.map (" ".intercalate ·))
    fl := inputFiling m P ik
    up := Membership.linksOf m.links
    ms := (inputMachines { m with controls := said }).1
    dflts := dfltsOf S P walked
    types := pairsOf m.controls Bootstrap.objectKind
    marks := m.independentTypes.map (" ".intercalate ·, "independent") ++
      (ofType said "ObjectTypeIsStoredThroughFunction").filterMap fun r => r.head?.map (·, "stored through a Function") }

/-- What changes a store of one compile into a store of the next. -/
structure Plan where
  /-- Fact types no longer said that could be entered, each with the statement that reads it. None may hold a fact. One
  that was only derived holds nothing entered and files nobody, so nothing is asked of it. -/
  gone : List (String × String) := []
  /-- Fact types with a statement that reads the facts of each that the links change, and none may hold one. A rule or a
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
  /-- Of those, the ones with a default before, and the rules it came from: what was entered is asked of them. -/
  asked : List Dflt := []
  before : CSchema := { ucs := [], mcs := [], rules := [] }
  /-- The facts said before and still, of the fact types with a default that the change reaches: one the store holds is
  entered, whether or not its rules gave it too, and stays where they give it no more. -/
  still : List Fact := []
  /-- How the compile before reads the fact types that this asks. -/
  read : List Obj := []
  /-- Those whose stored facts all count as entered. -/
  kept : List String := []
  /-- Their rules and defaults now. -/
  rules : CSchema := { ucs := [], mcs := [], rules := [] }
  dflts : List Dflt := []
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

/-- Two compiles have the same rules, aggregates and defaults for each fact type that did not move (AlikeBut). -/
def alikeB (o n : Side) (moved : List String) : Bool :=
  let H := Std.HashSet.ofList moved
  let same {α : Type} [BEq α] (key head : α → String) (xs ys : List α) : Bool :=
    (fresh key xs ys).all (H.contains <| head ·) && (fresh key ys xs).all (H.contains <| head ·)
  same ruleKey (·.head) o.S.rules n.S.rules && same (·.head) (·.head) o.S.aggs n.S.aggs &&
    same (·.ft) (·.ft) o.dflts n.dflts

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


/-- What a compile reads of its declarations that a store depends on: its tables, its rules and its defaults, and how it
files an instance. These have one model (stands_unique), so a store of one compiler is as well a store of another that
reads the same. -/
def Side.mark (s : Side) : String :=
  toString (hash (s.S, s.dflts, s.P, s.fl, s.fts) :: [hash (s.mapping.tables, s.mapping.ddl, s.mapping.plans.map Obj.lambda),
    hash (toString (repr s.ms), s.walked, s.types, s.up, s.marks)])

private def masked (f : Fact) : Bool := f.2.any fun v => (v.splitOn "⟦env:").length > 1

/-- The change from one compile to the next, or what stands in its way. Both were made over one .env, so a value of it
is its place there. -/
def drafted (o n : Side) : Except String Plan := do
  let was {α : Type} (what : String) (ok : Bool) (x : α) : Except String α := if ok then .ok x else .error what
  was "the fact types an instance's type and Status are kept in" (o.walked == n.walked) ()
  was "a state machine" (toString (repr o.ms) == toString (repr n.ms)) ()
  -- the object types
  let kinds := Std.HashMap.ofList o.types
  let now := Std.HashMap.ofList n.types
  for (t, k) in o.types do
    was s!"what {t} is" (now.getD t (if k == "value" then k else "") == k) ()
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
  for (k, ns) in o.fts do
    match fn[k]? with
    | none => if let some (read :: _) := po[k]? then lost := (k, read) :: lost
    | some ns' =>
      was s!"the players of {k}" (ns == ns') ()
      was s!"where {k} is stored" (po[k]? == pn[k]?) ()
      was s!"the types {k} files its players under" (lo[k]? == ln[k]?) ()
      was s!"that {k} can be entered" (!eo.contains k || en.contains k) ()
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
      was s!"the table {t}" (own.contains t && cs.head? != some t) ()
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
  let said := fresh key o.said n.said
  let unsaid := fresh key n.said (o.said.filter (!left.contains ·.1))
  for f in unsaid do was s!"a value of the .env in {f.1}" (!masked f) ()
  -- the rules
  let byHead (s : Side) : Std.HashMap String (List Join.JRule × List Agg.ARule) :=
    let m := s.S.rules.reverse.foldl (fun m r => let (a, b) := m.getD r.head ([], []); m.insert r.head (r :: a, b)) {}
    s.S.aggs.reverse.foldl (fun m g => let (a, b) := m.getD g.head ([], []); m.insert g.head (a, g :: b)) m
  let (ro, rn) := (byHead o, byHead n)
  let dflt (s : Side) (k : String) := s.dflts.find? (·.ft == k)
  -- what reads a membership in a type whose instances the links change
  let linked := Membership.relinked (fun t => kinds.contains t && now.contains t) o.up n.up
  let among := Std.HashSet.ofList linked
  let ik := n.walked.headD ""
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
  let rowsOf := fun (k : String) (i : Nat) (so : String → String) => do
    let some ns := o.fts.lookup k | pure []
    let some p := Sql.projectionIn o.mapping.top o.mapping.own o.mapping.group k (words ns) | throw s!"how {k} is read"
    let some col := p.columns[i]? | throw s!"how {k} is read"
    pure [(k, p.selectCols p.columns ++ (if p.group.isSome then " AND " else " WHERE ") ++ so col)]
  let mut clear := []
  for (k, i) in besides do clear := clear ++ (← rowsOf k i (· ++ oneOf linked))
  -- a player that only a rule gives the role has a row for the role's type where it is no instance of the type otherwise
  for (k, rs) in n.fl.heads do
    if !linked.isEmpty && concluded.contains k then
      for (i, ns) in rs do
        for t in ns do
          let losing := (o.up.map Prod.fst).filter fun s =>
            now.contains s && (Membership.above o.up s).contains t && !(Membership.above n.up s).contains t
          if !losing.isEmpty then
            let some ps := Bootstrap.keptPlayers o.mapping.group (o.fts.map fun x => (x.1, words x.2))
              | throw s!"how {ik} is read"
            let (x, y) := (Sql.quote (Sql.ownCol ps 0), Sql.quote (Sql.ownCol ps 1))
            let of := fun ts => s!"(SELECT {x} FROM {Sql.quote (o.mapping.own Bootstrap.kept)} WHERE {y}{oneOf ts})"
            clear := clear ++ (← rowsOf k (i - 1) fun c =>
              s!"{c} IN {of losing} AND {c} NOT IN {of (Membership.below n.up t)}")
  let every := ((o.S.rules ++ n.S.rules).map (·.head) ++ (o.S.aggs ++ n.S.aggs).map (·.head)).eraseDups
  let changed := every.filter fun k => !left.contains k && (ro.getD k ([], []) != rn.getD k ([], []) ||
    dflt o k != dflt n k || (let (rs, gs) := rn.getD k ([], []); rs.any moves || gs.any (moves ·.jr)))
  let heads := between n.S changed
  for k in n.walked do was s!"a rule for {k}" (k == "" || !heads.contains k) ()
  let anewly := Std.HashSet.ofList heads
  -- without a default, what was entered is told only where no rule gave any
  for k in heads do
    was s!"what was entered of {k}" (!eo.contains k || hasDefault o.dflts k || ro.getD k ([], []) == ([], [])) ()
  let moved := heads ++ lost.map (·.1)
  let rules := n.S.only moved.contains
  let asked := o.dflts.filter (anewly.contains ·.ft)
  let before := o.S.only (asked.map (·.ft)).contains
  let kept := heads.filter fun k => eo.contains k && !hasDefault o.dflts k
  let old := Std.HashSet.ofList o.said
  let reached := closeOver (along (edges n.S)) (moved ++ (said ++ unsaid).map (·.1)).eraseDups
  let still := n.said.filter fun f => hasDefault o.dflts f.1 && reached.contains f.1 && old.contains f
  let read := Std.HashSet.ofList (readsOf before ++ asked.map (·.ft) ++ kept ++ still.map (·.1))
  -- the constraints: those said now and not before, and those that read values stated otherwise or a membership that the
  -- links change
  let lits := fresh Prod.fst o.S.lits n.S.lits ++ fresh Prod.fst n.S.lits o.S.lits
  let stated := Std.HashSet.ofList (lits.map (·.1))
  let anew := fun (r : Join.JRule) => r.legs.any (stated.contains ·.ft) || moves r
  let sign := fun (r : Join.JRule) => r.head ++ "\t" ++ "\t".intercalate (r.legs.map (·.ft))
  let joins (before now : List Join.JRule) := fresh sign (before.filter (!anew ·)) now
  let checks : CSchema := {
    ucs := fresh Prod.fst o.S.ucs n.S.ucs
    mcs := fresh (·.2.1) o.S.mcs n.S.mcs
    rules := []
    tests := joins o.S.tests n.S.tests
    lits := n.S.lits
    xucs := joins o.S.xucs n.S.xucs
    subs := fresh (fun s => sign s.1) (o.S.subs.filter fun s => !anew s.1 && !anew s.2) n.S.subs }
  return {
    gone := lost.filter (eo.contains ·.1)
    clear
    heads, moved, asked, checks
    above := (closeOver (upward n.S) (readBy rules moved)).toList
    steps := undone ++ steps ++ altered ++ done
    adds := said, drops := unsaid
    before, kept, still
    read := o.mapping.plans.filter fun | .q (.a k :: _) => read.contains k | _ => false }

/-- The change from one compile to the next, held to what makes it exact, or what stands in its way. -/
def plan (o n : Side) : Except String Plan := do
  let p ← drafted o n
  if holdsB o n p then
    return { p with rules := n.S.only p.moved.contains, dflts := dfltsFor p.moved.contains n.dflts }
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
    AlikeBut moved.contains o.S n.S o.dflts n.dflts := by
  simp only [alikeB, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
  have both {α : Type} [BEq α] [LawfulBEq α] {key head : α → String} {xs ys : List α}
      (h1 : ∀ x ∈ fresh key xs ys, moved.contains (head x) = true)
      (h2 : ∀ x ∈ fresh key ys xs, moved.contains (head x) = true) (x : α) (hx : moved.contains (head x) = false) :
      x ∈ xs ↔ x ∈ ys := by
    constructor <;> intro h <;> refine Decidable.byContradiction fun hn => ?_
    · rw [h2 x (mem_fresh.mpr ⟨h, hn⟩)] at hx; cases hx
    · rw [h1 x (mem_fresh.mpr ⟨h, hn⟩)] at hx; cases hx
  exact ⟨both h1 h2, both h3 h4, both h5 h6⟩

theorem plan_holds {o n : Side} {p : Plan} (h : plan o n = .ok p) :
    holdsB o n p = true ∧ p.rules = n.S.only p.moved.contains ∧ p.dflts = dfltsFor p.moved.contains n.dflts := by
  simp only [plan, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · rename_i hb
      cases h
      exact ⟨hb, rfl, rfl⟩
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
def modelName : String := "app:install_model"
def askedName : String := "app:install_asked"
def readName : String := "app:install_read"

private def committed (verdict : Form) := bin "eq" (.comp (.sel 1) verdict) (.const (.a "committed"))
private def rebuild (why : Form) := listF [.const (.a "rebuild"), why]
private def installed := Form.const (.q [.a "installed"])

/-- A database of the compile before to its facts of these fact types. -/
private def readF (ks : List String) : Form :=
  .comp factsOfF (op readName (.pair (.prim "id") (names ks)))

/-- A database of the compile before to the facts said before and still (Plan.still) that it holds. -/
def stillF (say : List Fact → Form) (p : Plan) : Form :=
  if p.still.isEmpty then nilF else
    .comp (minus (.sel 1) (minus (.sel 1) (.sel 2))) (.pair (say p.still) (readF (p.still.map (·.1)).eraseDups))

/-- A database of the compile before to what was entered of the fact types derived anew: of one with a default, each
fact that is not what its rules gave; of another that can be entered, each. -/
def enteredF (p : Plan) : Form :=
  let ks := p.asked.map (·.ft)
  let ask := op askedName (.pair (readF (readsOf p.before ++ ks).eraseDups) (names ks))
  catF ((if p.asked.isEmpty then [] else [ask]) ++ if p.kept.isEmpty then [] else [readF p.kept])

/-- The facts that are of the fact types derived anew. -/
private def among (p : Plan) (facts : Form) : Form := .comp (.filter (bin "member" (.sel 1) (names p.heads))) facts

/-- A database to it with what was entered of the fact types derived anew, the tables changed, and the verdict on the
facts said and withdrawn. -/
def saidF (say : List Fact → Form) (p : Plan) : Form :=
  let tables := if p.steps.isEmpty then nilF else
    bin "sqlite:program" (.sel 1) (.const (.q (p.steps.map fun s => .q [.a "exec", .a s])))
  let verdict := op change (listF [.sel 1, append (say p.adds) (.sel 3), .const (popObj p.drops)])
  .comp (listF [.sel 1, append (.sel 2) (among p (.sel 3)), verdict])
    (.comp (listF [.sel 1, .sel 2, .sel 3, tables]) (listF [.prim "id", enteredF p, stillF say p]))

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
  .comp (namedF (vnames p.checks player)) (.comp (checkAllF p.checks ik) (.comp (heldF ik)
    (bin "app:load" (.prim "id") (names (checkReads p.checks)))))

/-- A database of the compile before to ⟨"installed"⟩, where it is now one of this compile, or to ⟨"rebuild", why⟩. -/
def installF (ik : String) (player : String → Nat → String) (say : List Fact → Form) (p : Plan) : Form :=
  let rows := fun (asked : List (String × String)) =>
    catF (asked.map fun (_, sql) => op "sqlite:query" (listF [.prim "id", .const (.a sql), nilF]))
  let check := if !p.asks then installed else
    Form.comp (.cond (.prim "null") installed (rebuild (.prim "id"))) (checkedF ik player p)
  let derive := if p.heads.isEmpty then Form.comp check (.sel 1) else
    Form.comp (.cond (committed (.sel 2)) (.comp check (.sel 1)) (rebuild (.comp (.sel 2) (.sel 2))))
      (.pair (.sel 1) (derivedF say p))
  let go := Form.comp (.cond (committed (.sel 3)) derive (rebuild (.comp (.sel 2) (.sel 3)))) (saidF say p)
  let clearOf := fun (asked : List (String × String)) (why : String) (go : Form) => if asked.isEmpty then go else
    .cond (op "null" (rows asked)) go (rebuild (listF [listF [.const (.a why), rows asked]]))
  clearOf p.gone "facts of a fact type no longer declared"
    (clearOf p.clear "facts that the subtype links change" go)

/-- The definitions an install is run by, beside those of the program it installs. -/
def definitions (A : App) (say : List Fact → Form) (p : Plan) : List (String × (Unit → V)) :=
  let player := fun k i => ((A.fts.lookup k).bind (·[i]?)).getD "object"
  (if p.read.isEmpty then [] else [(readName, fun _ => (Sql.loadF (Sql.keyed p.read)).toV)]) ++
  (if p.asked.isEmpty then [] else [(askedName, fun _ => askedV p.before p.asked)]) ++
  (if p.heads.isEmpty then [] else [(modelName, fun _ => defaultModelV p.rules p.dflts)]) ++
  [(change, fun _ => (commitF A "app:weigh").toV),
   ("app:install", fun _ => (installF A.ik player say p).toV)]

/-! ## The statement -/

open Mu Algebra

/-- **A compile installed by its plan is exact.** The store of the compile before stands over what was entered, P, by
that compile's rules (Stands), and the next compile's is the model of what is entered of it, P'. By the rules both
compiles have, those of every fact type but the ones the plan moves, each stands with its facts of those as entered: so
the one becomes the other by changes of facts to a store of these rules. And whatever a store that so stands over P'
holds of the fact types moved, the model of their rules over the facts it holds of those they read, and what is entered
of them, holds the facts the next compile's store has of them (derivedF), each fact type with a default yielding to
what was entered. Lambda's evaluator answers that model (defaultModelV) wherever each aggregate's fold answers.

What was entered need not be kept beside the store. Where its facts keep the keys, it stands as well over what is read
back of it, the facts that are not what the rules give, with any others it holds beside them: with those the readings
say (stillF). So P is what the store itself answers.

It is so of every plan there is (plan), wherever each aggregate folds a group's values to one answer in any order, as a
count does. That each change is made so that the store stands after it is the write path's (DeltaExact,
StratifiedInstall), and that the tables keep the facts they hold is what the plan's steps, which only add a column or a
table or drop one that holds nothing, ask of SQL. -/
def Exact (reg : Reg) : Prop :=
  (∀ (S : CSchema) (I : List (String × Nat)) (skip : List String), Stratified S.lv → let D := dfltsOf S I skip
    ∀ P M : List Fact, (∀ f ∈ P, (f.1, f.2.length) ∈ I) → Stands S D P M → KeysHold D M →
      ∀ Q : List Fact, Finiteness.Sub Q M → Stands S D (readBack S D (I.map (·.1)) M ++ Q) M) ∧
  ∀ (o n : Side) (p : Plan) (skip : List String), plan o n = .ok p → WF n.S → Stratified n.S.lv →
    (∀ a ∈ n.S.aggs, a.Sym) → n.dflts = dfltsOf n.S n.P skip → ∀ (P P' M : List Fact), Stands o.S o.dflts P M →
    (∀ f ∈ P', (f.1, f.2.length) ∈ n.P) →
    let moved := p.moved.contains
    let kept := n.S.only (!moved ·)
    let dflts := dfltsFor (!moved ·) n.dflts
    let M' := defaultModel n.S n.dflts P'
    let anew := fun X => factsFor (readBy p.rules p.moved).contains X ++ factsFor moved P'
    Stands n.S n.dflts P' M' ∧
    Stands kept dflts (factsFor (!moved ·) P ++ factsFor moved M) M ∧
    Stands kept dflts (factsFor (!moved ·) P' ++ factsFor moved M') M' ∧
    ∀ X, Stands kept dflts (factsFor (!moved ·) P' ++ factsFor moved X) X →
      Core.Same (factsFor moved (defaultModel p.rules p.dflts (anew X))) (factsFor moved M') ∧
      (defaultAnswers p.rules p.dflts (anew X) = true →
        Den dedupTable reg (defaultModelV p.rules p.dflts) (popObj (anew X)).toV =
          some (popObj (defaultModel p.rules p.dflts (anew X))).toV)

theorem exact (reg : Reg) : Exact reg := by
  refine ⟨fun S I skip hS P M hP hM hk Q hQ => ?_, ?_⟩
  · have h := dfltsOf_ok hS I skip
    obtain ⟨hρ, hb⟩ := ranks_of_denying h.ranks
    exact (readBack_stands h.fresh.once hρ hb hk (fun f hf => List.mem_map.mpr ⟨_, hP f hf, rfl⟩) hM).also hk hQ
  intro o n p skip hp hw hst hs hd P P' M hM hP'
  obtain ⟨h, hr, hdr⟩ := plan_holds hp
  have h := Bool.and_eq_true_iff.mp h
  have hD := dfltsOf_ok hst n.P skip
  rw [← hd] at hD
  have hE := (hD.entries hP').1
  obtain ⟨h1, h2, h3⟩ := changed_exact hst hs hD.fresh hE (alikeB_sound h.2) (apartB_sound h.1) hM
  refine ⟨defaultModel_stands hD.fresh hE (stratified_marked hD.fresh hst), h1, h2, fun X hX => ⟨?_, fun hA => ?_⟩⟩
  · rw [hr, hdr]
    exact h3 X hX
  · refine defaultModelV_den dedupTable_core (dedupSpec dedupTable_defs) ?_ ?_ _ hA
    · rw [hr]
      exact ⟨fun r h => hw.1 r (mem_only_rules.mp h).1, fun a h => hw.2 a (mem_only_aggs.mp h).1⟩
    · rw [hdr]
      exact Nat.lt_of_le_of_lt (List.length_filter_le ..) hD.size

end Core.Serve.Install
