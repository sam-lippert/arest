import LambdaHost.Core.Commands
import LambdaHost.Core.NavGrant
import LambdaHost.Core.ReadCommands
/-
WHO MAY, AS IT IS SERVED. Definition 8 of the paper: a caller is authorized for a permission on a function when the
store grants it to the caller or to any user, and where nothing says who may, everybody may. app:access asks the store
three statements, whether it says who may at all, whether it knows the caller, and which of the names a page can lead to
are granted, and answers a Scope (accessF_run). What the scope then allows of a name is NavPolicy.projected, the grant
of the name itself or, where nobody has one, that of the collection (Scope.may_iff). What SQLite answers for the three
statements is taken as given, as facts of the store (Policed). An app can name a fact type of its own as the one that
answers for its users, and a user it holds is asked nothing more (Entitled).
-/
namespace Core.Serve
open Mu Algebra Publication Reach

/-! ## Tests, as their values -/

section
variable {f g : Form} {x : Obj} {a b : Bool}

theorem ev_and (hf : evF f x = some (tv a)) (hg : evF g x = some (tv b)) :
    evF (.comp (.prim "and") (.pair f g)) x = some (tv (a && b)) := by
  rw [evF_comp, evF_pair, hf, Option.bind_some, hg, Option.bind_some, Option.bind_some, evF_prim, prim_and]

theorem ev_not (hf : evF f x = some (tv a)) : evF (.comp (.prim "not") f) x = some (tv !a) := by
  rw [evF_comp, hf, Option.bind_some, evF_prim, prim_not]

theorem ev_or (hf : evF f x = some (tv a)) (hg : evF g x = some (tv b)) :
    evF (.comp (.prim "not") (.comp (.prim "and") (.pair (.comp (.prim "not") f) (.comp (.prim "not") g)))) x =
      some (tv (a || b)) := by
  rw [ev_not (ev_and (ev_not hf) (ev_not hg))]
  cases a <;> cases b <;> rfl

theorem ev_member {v : Obj} {ys : List Obj} (hf : evF f x = some v) (hg : evF g x = some (.q ys)) :
    evF (.comp (.prim "member") (.pair f g)) x = some (tv (ys.any (Obj.beq v))) := by
  rw [evF_comp, evF_pair, hf, Option.bind_some, hg, Option.bind_some, Option.bind_some, evF_prim, prim_member]

/-- Whether a fact is among facts. -/
theorem ev_held {h : Fact} {fs : List Fact} (hf : evF f x = some h.obj) (hg : evF g x = some (popObj fs)) :
    evF (.comp (.prim "member") (.pair f g)) x = some (tv (decide (h ∈ fs))) := by
  rw [ev_member hf hg, any_beq_emb Fact.obj fun _ _ => obj_inj]
  exact congrArg (fun b => some (tv b)) (decide_eq_decide.mpr Iff.rfl)

/-- Whether a name is among names. -/
theorem ev_among {s : String} {ss : List String} (hf : evF f x = some (.a s)) (hg : evF g x = some (atoms ss)) :
    evF (.comp (.prim "member") (.pair f g)) x = some (tv (ss.contains s)) := by
  rw [ev_member hf hg, any_beq_atoms, List.contains_eq_mem]

/-- Whether two lists of names have one in common. -/
theorem ev_shared {ss ts : List String} (hf : evF f x = some (atoms ss)) (hg : evF g x = some (atoms ts)) :
    evF (.comp (.prim "not") (.comp (.prim "null") (.comp (.filter (.comp (.prim "member")
      (.pair (.sel 1) (.sel 2)))) (.comp (.prim "distr") (.pair f g))))) x = some (tv (ss.any ts.contains)) := by
  have pairs : evF (.comp (.prim "distr") (.pair f g)) x = some (.q (ss.map fun s => .q [.a s, atoms ts])) := by
    rw [evF_comp, evF_pair, hf, Option.bind_some, hg, Option.bind_some, Option.bind_some, evF_prim, atoms, prim_distr,
      List.map_map]
    rfl
  rw [ev_not (a := (ss.filter ts.contains).isEmpty) (by
    rw [evF_comp, evF_comp, pairs, Option.bind_some,
      filter_ev (b := ts.contains) fun s _ => ev_among (s := s) (ss := ts) rfl rfl, Option.bind_some, evF_prim,
      prim_null, List.isEmpty_map])]
  rw [filter_isEmpty, Bool.not_not]

theorem ev_cond {t : Form} {v : Obj} (ht : evF t x = some (tv a)) (hf : a = true → evF f x = some v)
    (hg : a = false → evF g x = some v) : evF (.cond t f g) x = some v := by
  cases a with
  | true => rw [evF_cond_T _ _ _ _ ht]; exact hf rfl
  | false => rw [evF_cond_F _ _ _ _ ht]; exact hg rfl

theorem ev_equal {u v : Obj} (hf : evF f x = some u) (hg : evF g x = some v) :
    evF (.comp (.prim "eq") (.pair f g)) x = some (tv (Obj.beq u v)) := by
  rw [evF_comp, evF_pair, hf, Option.bind_some, hg, Option.bind_some, Option.bind_some, evF_prim, prim_eq]

/-- What an index holds of a key, or else what is said where it holds nothing. -/
theorem ev_indexed {α : Type} (L : List α) (key val : α → Obj) (few : L.length < 2 ^ 62) {k v : Obj}
    (hf : evF f x = some k) :
    evF (.comp (.cond (.comp (.prim "null") (.prim "id")) (.const v) (.comp (.sel 2) (.sel 1)))
      (.comp (.prim "theta:at_key") (.pair f (.const (Sql.keyed (L.map fun d => .q [key d, val d])))))) x =
      some (((L.find? fun d => Obj.beq (key d) k).map val).getD v) := by
  rw [evF_comp, evF_comp, evF_pair, hf, Option.bind_some, evF_const, Option.bind_some, Option.bind_some, evF_prim,
    Reach.keyed_find L key (fun d => [val d]) few k, Option.bind_some, ← List.head?_filter]
  cases L.filter fun d => Obj.beq (key d) k <;> rfl
end

end Core.Serve

namespace Core.Serve.Commands
open Mu Algebra Publication Reach NavPolicy

/-- What the store says a caller may do in a place: whether anyone may do anything, and of each operation the names it
is granted to the caller of, and those it is granted to somebody of by a name of their own. -/
structure Scope where
  free : Bool
  read : List String := []
  create : List String := []
  readNamed : List String := []
  createNamed : List String := []
  update : List String := []
  updateNamed : List String := []
  delete : List String := []
  deleteNamed : List String := []
  list : List String := []
  listNamed : List String := []

def Scope.obj (s : Scope) : Obj := .q [.a (if s.free then "T" else "F"), atoms s.read, atoms s.create,
  atoms s.readNamed, atoms s.createNamed, atoms s.update, atoms s.updateNamed, atoms s.delete, atoms s.deleteNamed,
  atoms s.list, atoms s.listNamed]

/-- The targets of the rows with a flag and an operation. -/
def flagged (ps : List (String × String × String)) (flag op : String) : List String :=
  (ps.filter fun p => p.1 == flag && p.2.1 == op).map (·.2.2)

/-- What the rows that are answered say of a caller: anything goes where nothing governs, nothing for a caller who is
not known, and else what is granted. -/
def scopeOf (governed known : Bool) (ps : List (String × String × String)) : Scope :=
  if governed then
    if known then ⟨false, flagged ps "allow" "read", flagged ps "allow" "create", flagged ps "specific" "read",
      flagged ps "specific" "create", flagged ps "allow" "update", flagged ps "specific" "update",
      flagged ps "allow" "delete", flagged ps "specific" "delete", flagged ps "allow" "list",
      flagged ps "specific" "list"⟩
    else { free := false }
  else { free := true }

/-- The spellings asked of a place: those of its page, or, where it has none, the name itself. -/
def spellingsAt (places : List ((String × String) × List Request)) (place : String × String) : List Request :=
  match places.find? (·.1 == place) with
  | some x => x.2
  | none => if place.2 = "" then [] else [(place.2, place.2, "read")]

def textAt (places : List ((String × String) × List Request)) (place : String × String) : String :=
  match places.find? (·.1 == place) with
  | some x => wantedText x.2
  | none => "{}"

/-- The alternate readings asked of a place, beside those (NavPolicy.apart). -/
def othersAt (others : List ((String × String) × List Request)) (place : String × String) : List Request :=
  ((others.find? (·.1 == place)).map (·.2)).getD []

/-- All that is asked of it. -/
def askedAt (places others : List ((String × String) × List Request)) (place : String × String) : List Request :=
  spellingsAt places place ++ othersAt others place

def otherTextAt (others : List ((String × String) × List Request)) (place : String × String) : String :=
  match others.find? (·.1 == place) with
  | some x => wantedText x.2
  | none => "[]"

/-- Whether a fact type that an app names as the one that answers for its users holds the caller. -/
def Entitled (P : List Fact) (who : String) : Prop :=
  who ≠ "" ∧ ∃ app k, (designated, [app, k]) ∈ P ∧ (k, [who]) ∈ P

/-- What the store says of who may: it governs a caller where the readings say a user, or it holds one or any fact of
the policy, but for a caller whom an app's own fact type permits. -/
def Governed (users : Bool) (P : List Fact) (ik who : String) : Prop :=
  (users = true ∨ (∃ x, (ik, [x, "User"]) ∈ P) ∨ ∃ f ∈ P, f.1 ∈ policies) ∧ ¬ Entitled P who

/-- Whether an app can name a fact type of its own. -/
def named (fts : Types) : Bool := !(gates fts).isEmpty

/-- What SQLite answers for the policy's three statements, over a store that holds P. -/
structure Policed (defs : Defs) (reg : Reg) (m : Bootstrap.Mapping) (fts : Types) (ik : String) (users : Bool)
    (db : Obj) (P : List Fact) (who : String) (places others : List ((String × String) × List Request))
    (place : String × String) (governed known : Bool) (ps : List (String × String × String)) : Prop where
  governs : ∃ rs : List Obj, Ans defs reg (.prim "sqlite:query")
    (.q [db, .a (activation m fts ik users), .q (if named fts then [.a who] else [])]) (.q rs) ∧
    rs.isEmpty = !governed
  governed : governed = true ↔ Governed users P ik who
  knows : ∃ rs : List Obj,
    Ans defs reg (.prim "sqlite:query") (.q [db, .a (authenticated m fts), .q [.a who]]) (.q rs) ∧
    rs.isEmpty = !known
  known : known = true ↔ who ≠ "" ∧ (auth, [who]) ∈ P
  grants : Ans defs reg (.prim "sqlite:query")
    (.q [db, .a (permissions m fts), .q [.a who, .a (textAt places place), .a place.2, .a (otherTextAt others place)]])
    (.q (ps.map fun p => row [p.1, p.2.1, p.2.2]))
  granted : ∀ op k,
    (("allow", op, k) ∈ ps ↔ ∃ r, (r, k, op) ∈ askedAt places others place ∧ allowed P who op r) ∧
    (("specific", op, k) ∈ ps ↔ ∃ r, (r, k, op) ∈ askedAt places others place ∧ specific P op r)

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- The text that is bound for a place is its page's. -/
theorem textAt_ev {places : List ((String × String) × List Request)} (few : places.length < 2 ^ 62) {x : Obj}
    {place : String × String} (hx : evF (.sel 3) x = some (.q [.a place.1, .a place.2])) :
    evF (.comp (.cond (.comp (.prim "null") (.prim "id")) (.const (.a "{}")) (.comp (.sel 2) (.sel 1)))
      (.comp (.prim "theta:at_key") (.pair (.sel 3) (.const (targets places))))) x =
      some (.a (textAt places place)) := by
  have key : ∀ x : (String × String) × List Request,
      Obj.beq (.q [.a x.1.1, .a x.1.2]) (.q [.a place.1, .a place.2]) = (x.1 == place) := by
    intro x
    rw [Bool.eq_iff_iff, DS.beq_iff, beq_iff_eq]
    simp [Prod.ext_iff]
  refine (ev_indexed places (fun x => .q [.a x.1.1, .a x.1.2]) (fun x => .a (wantedText x.2)) few hx).trans ?_
  simp only [key, textAt]
  cases places.find? (·.1 == place) <;> rfl

/-- And the text of the alternate readings, whatever form gives them by the place. -/
theorem otherTextAt_run {others : List ((String × String) × List Request)} (few : others.length < 2 ^ 62) {T : Form}
    {x : Obj} {place : String × String} (hx : evF (.sel 3) x = some (.q [.a place.1, .a place.2]))
    (given : Ans defs reg T x (targets others)) :
    Ans defs reg (.comp (.cond (.comp (.prim "null") (.prim "id")) (.const (.a "[]")) (.comp (.sel 2) (.sel 1)))
      (.comp (.prim "theta:at_key") (.pair (.sel 3) T))) x (.a (otherTextAt others place)) := by
  have key : ∀ x : (String × String) × List Request,
      Obj.beq (.q [.a x.1.1, .a x.1.2]) (.q [.a place.1, .a place.2]) = (x.1 == place) := by
    intro x
    rw [Bool.eq_iff_iff, DS.beq_iff, beq_iff_eq]
    simp [Prod.ext_iff]
  refine .comp hd (.op hd rfl (.pair hd (.pure hd rfl hx) given)
    (Reach.keyed_find others (fun x => .q [.a x.1.1, .a x.1.2]) (fun x => [.a (wantedText x.2)]) few _)) (.pure hd rfl ?_)
  simp only [key, otherTextAt]
  rw [← List.head?_filter]
  cases others.filter (·.1 == place) <;> rfl

/-- **app:access answers the scope that the store's facts give the caller**, whatever form gives it the alternate
readings. -/
theorem accessF_run {m : Bootstrap.Mapping} {fts : Types} {places others : List ((String × String) × List Request)}
    (few : places.length < 2 ^ 62) (fewer : others.length < 2 ^ 62) {T : Form}
    (given : ∀ x, Ans defs reg T x (targets others)) {ik who : String} {db : Obj} {P : List Fact} {place : String × String}
    {users governed known : Bool} {ps : List (String × String × String)}
    (store : Policed defs reg m fts ik users db P who places others place governed known ps) :
    Ans defs reg (accessOver m fts places ik users T) (.q [db, .a who, .q [.a place.1, .a place.2]])
      (scopeOf ((users && !named fts) || governed) known ps).obj := by
  let X := Obj.q [db, .a who, .q [.a place.1, .a place.2]]
  have some_ : ∀ {sql : String} {params : List Form} {vs rs : List Obj} {b : Bool},
      Ans defs reg (listF params) X (.q vs) →
      Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q vs]) (.q rs) → rs.isEmpty = !b →
      Ans defs reg (.comp (.prim "not") (.comp (.prim "null") (.comp (.prim "sqlite:query")
        (listF [dbF, .const (.a sql), listF params])))) X (tv b) := by
    intro sql params vs rs b hp hs he
    refine .comp hd (.comp hd (.comp hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.const hd)
      (.cons hd hp (.nil hd)))) hs) (.pure (v := tv rs.isEmpty) hd rfl (by rw [evF_prim, prim_null])))
        (.pure hd rfl ?_)
    rw [evF_prim, prim_not, he, Bool.not_not]
  have who_ : Ans defs reg (listF [.sel 2]) X (.q [.a who]) := .cons hd (.pure (v := .a who) hd rfl rfl) (.nil hd)
  let R := Obj.q (ps.map fun p => row [p.1, p.2.1, p.2.2])
  -- the names with a flag and an operation
  have names_ : ∀ flag op : String, Ans defs reg (.comp (.alpha (.sel 3)) (.comp (.filter (.comp (.prim "and") (.pair
      (.comp (.prim "eq") (.pair (.sel 1) (.const (.a flag)))) (.comp (.prim "eq") (.pair (.sel 2) (.const (.a op)))))))
        (.prim "id"))) R (atoms (flagged ps flag op)) := by
    intro flag op
    refine .pure hd rfl ?_
    rw [evF_comp, evF_comp, evF_prim, prim_id, Option.bind_some,
      filter_ev (b := fun p : String × String × String => p.1 == flag && p.2.1 == op) fun p _ => ev_and
        (by rw [evF_comp, show evF (.pair (.sel 1) (.const (.a flag))) (row [p.1, p.2.1, p.2.2]) =
              some (.q [.a p.1, .a flag]) from rfl, Option.bind_some, evF_prim, prim_eq, beq_atoms])
        (by rw [evF_comp, show evF (.pair (.sel 2) (.const (.a op))) (row [p.1, p.2.1, p.2.2]) =
              some (.q [.a p.2.1, .a op]) from rfl, Option.bind_some, evF_prim, prim_eq, beq_atoms]),
      Option.bind_some, flagged, atoms, List.map_map]
    exact each_ev fun _ _ => rfl
  obtain ⟨rs, governs, hrs⟩ := store.governs
  obtain ⟨ks, knows, hks⟩ := store.knows
  refine .cond (b := (users && !named fts) || governed) hd ?_ (fun hg => ?_) fun hg => ?_
  · show Ans defs reg (if (users && !named fts) = true then .const (.a "T") else _) X _
    cases users && !named fts with
    | true => exact .const hd
    | false =>
      refine some_ (vs := if named fts then [.a who] else []) ?_ governs hrs
      show Ans defs reg (listF (if named fts = true then [.sel 2] else [])) X _
      cases named fts with
      | true => exact who_
      | false => exact .nil hd
  · rw [scopeOf, hg, ite_eq_left rfl]
    refine .cond (b := known) hd (some_ who_ knows hks) (fun hk => ?_) fun hk => ?_
    · rw [hk, ite_eq_left rfl]
      refine .comp hd (.comp hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.const hd) (.cons hd
        (.cons hd (.pure (v := .a who) hd rfl rfl) (.cons hd (.pure hd rfl (textAt_ev hd few rfl)) (.cons hd
          (.pure (v := .a place.2) hd rfl rfl) (.cons hd (otherTextAt_run hd fewer rfl (given _)) (.nil hd))))) (.nil hd))))
            store.grants) ?_
      exact .cons hd (.const hd) (.cons hd (names_ ..) (.cons hd (names_ ..) (.cons hd (names_ ..) (.cons hd (names_ ..)
        (.cons hd (names_ ..) (.cons hd (names_ ..) (.cons hd (names_ ..) (.cons hd (names_ ..) (.cons hd (names_ ..)
          (.cons hd (names_ ..) (.nil hd)))))))))))
    · rw [hk, ite_eq_right (by decide)]
      exact .pure hd rfl rfl
  · rw [scopeOf, hg, ite_eq_right (by decide)]
    exact .pure hd rfl rfl

end

/-- What a scope says of a name is what the store grants. -/
theorem flagged_iff {ps : List (String × String × String)} {flag op k : String} :
    k ∈ flagged ps flag op ↔ (flag, op, k) ∈ ps := by
  simp only [flagged, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, _, _⟩, ⟨h, rfl, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨_, ⟨h, rfl, rfl⟩, rfl⟩

/-- What is proved of who may. -/
structure Authorizing (reg : Reg) : Prop where
  /-- app:access answers the scope that the store's facts give -/
  access : ∀ defs, type_of% (@accessF_run defs reg)
  /-- whose names are those the store grants -/
  granted : type_of% @flagged_iff

theorem authorizing (reg : Reg) : Authorizing reg := ⟨fun defs => @accessF_run defs reg, flagged_iff⟩

end Core.Serve.Commands
