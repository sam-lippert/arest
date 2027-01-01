import LambdaHost.Core.ReadCommands
/-
WHAT THE COMMANDS THAT WRITE ASK FOR. Each command that changes the store reads its arguments to facts to add and facts
to drop, and hands both to app:change, whose answer is the command's:

  assert [facts]   adds the facts, and drops those of a second list                                   (assertF_run)
  create [row]     adds the row's facts, or, of a collection and an id alone, that the instance is,
                   under the next number where the store gives the ids                                 (createF_run)
  replace [row]    adds the row's facts and drops those the id has in the fact types it names         (replaceF_run)
  retract [row]    drops the row's facts, or, of a collection and an id alone, those in which the id
                   plays a role of the collection                                                     (retractF_run);
                   of a recipe in the place of the id, those of every entity it answers (retractAllF, said by no
                   theorem here)

The last three take one row, and say so where they are given more (oneRowF_run).

Nothing is handed on where a fact names another than the caller in a role that only the writer fills: the command says
who is not the writer, and names those facts (signedF_run). Actor.signed says that of the core's own evaluator, which
gives a write no answer, since app:change is not the core's to answer; here it is said of the mu, over any table that
serves the app. So it holds of what app:change means there, whatever that is, and each equation says so of a change that
answers nothing too. Neither does a write that names a fact no fact type has a place for hand on anything: it answers
which those are, by whether their fact type is derived or there is none (unplacedO).
-/
namespace Core.Serve
open Mu Algebra Publication Reach

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- A choice whose test answers is the choice it answers. -/
theorem Den_when {p f g : Form} {x : Obj} {b : Bool} (hu : p.usesDedup = false) (hp : evF p x = some (tv b)) :
    Den defs reg (Form.cond p f g).toV x.toV = if b then Den defs reg f.toV x.toV else Den defs reg g.toV x.toV := by
  show Den defs reg (form "COND" [p.toV, f.toV, g.toV]) x.toV = _
  rw [Den_cond defs reg hd.base.cond, bridge_pure hd p hu x _ hp]
  cases b <;> rfl

/-- A form after one that answers is it over that answer. -/
theorem Den_after {f g : Form} {x u : Obj} (hg : Ans defs reg g x u) :
    Den defs reg (Form.comp f g).toV x.toV = Den defs reg f.toV u.toV := by
  show Den defs reg (form "COMP" [f.toV, g.toV]) x.toV = _
  rw [Den_comp defs reg hd.base.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [show Den defs reg g.toV x.toV = some u.toV from hg, Option.bind_some]
end

/-! ## Who writes -/

theorem foreignTF_noDedup : ∀ roles, (Actor.foreignTF roles).usesDedup = false
  | [] => rfl
  | _ :: rest => by simp [Actor.foreignTF, Form.usesDedup, foreignTF_noDedup rest]

/-- What a write that names another answers: the facts that do. -/
def refusedO (roles : List (String × Nat)) (who : String) (I : List Fact) : Obj :=
  .q [.a "refused", .q [.q [.a Actor.refusal, popObj (Actor.foreign roles who I)]]]

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- **A write runs only where the caller is the writer.** -/
theorem signedF_run {roles : List (String × Nat)} {caller facts write : Form} {x : Obj} {who : String} {I : List Fact}
    (hcu : caller.usesDedup = false) (hfu : facts.usesDedup = false) (hc : evF caller x = some (.a who))
    (hf : evF facts x = some (popObj I)) :
    Den defs reg (Actor.signedF roles caller facts write).toV x.toV =
      if Actor.foreign roles who I = [] then Den defs reg write.toV x.toV
      else some (refusedO roles who I).toV := by
  have ho : evF (.comp (Actor.foreignF roles) (.pair caller facts)) x = some (popObj (Actor.foreign roles who I)) := by
    rw [evF_comp, evF_pair, hc, hf]; exact Actor.foreignF_correct roles who I
  have hu : (Form.comp (Actor.foreignF roles) (.pair caller facts)).usesDedup = false := by
    simp [Actor.foreignF, Form.usesDedup, foreignTF_noDedup, hcu, hfu]
  have hn : evF (.comp (.prim "null") (.comp (Actor.foreignF roles) (.pair caller facts))) x =
      some (tv (Actor.foreign roles who I).isEmpty) := by
    rw [evF_comp, ho, popObj, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  unfold Actor.signedF
  by_cases hr : roles.isEmpty = true
  · obtain rfl : roles = [] := List.isEmpty_iff.mp hr
    simp [Actor.foreign, Actor.foreignB]
  rw [if_neg hr]
  dsimp only
  have hF : (Actor.foreignF roles).usesDedup = false := by simp [Actor.foreignF, Form.usesDedup, foreignTF_noDedup]
  rw [Den_when hd (by simp only [Form.usesDedup, hF, hcu, hfu]; decide) hn]
  by_cases h : Actor.foreign roles who I = []
  · rw [if_pos h, h]; rfl
  · rw [if_neg h, List.isEmpty_eq_false_iff.mpr h]
    refine bridge_pure hd _ ?_ x _ ?_
    · simp only [listF, Form.usesDedup, hF, hcu, hfu]; decide
    · simp [evF_listF, evF_const, ho, refusedO]
end

/-! ## The facts of a row -/

/-- A row: a collection and an id, and the values beside the id by fact type. -/
structure Row where
  coll : String
  id : String
  vals : List Fact := []

def Row.key (r : Row) : Obj := .q [.a r.coll, .a r.id]
def Row.obj (r : Row) : Obj := .q (r.key :: r.vals.map Fact.obj)

/-- Its facts: each fact type with the id and the values, or with the id alone where no place takes them all. -/
def Row.facts (P : List (String × Nat)) (r : Row) : List Fact :=
  r.vals.map fun kv => if fitsB P (kv.1, r.id :: kv.2) then (kv.1, r.id :: kv.2) else (kv.1, [r.id])

theorem evF_rowFacts (P : List (String × Nat)) (r : Row) : evF (rowFactsF P) r.obj = some (popObj (r.facts P)) := by
  let enc := fun kv : Fact => Obj.q [.a r.id, kv.obj]
  have h : evF (.comp (.prim "distl") (.pair (.comp (.sel 2) (.sel 1)) (.prim "tl"))) r.obj =
      some (.q (r.vals.map enc)) := by
    rw [evF_comp, show evF (.pair (.comp (.sel 2) (.sel 1)) (.prim "tl")) r.obj =
      some (.q [.a r.id, .q (r.vals.map Fact.obj)]) from rfl, Option.bind_some, evF_prim, prim_distl, List.map_map]
    rfl
  rw [rowFactsF, evF_comp, h, Option.bind_some, popObj, Row.facts, List.map_map]
  refine each_ev (enc := enc) fun kv _ => ?_
  have hf : evF rowFactF (enc kv) = some (Fact.obj (kv.1, r.id :: kv.2)) := rfl
  have ht : evF (.comp (unfitTF P) rowFactF) (enc kv) = some (tv (!fitsB P (kv.1, r.id :: kv.2))) := by
    rw [evF_comp, hf, Option.bind_some, evF_unfitTF]
  rw [Function.comp_apply]
  cases hb : fitsB P (kv.1, r.id :: kv.2) with
  | true => rw [evF_cond_F _ _ _ _ (by rw [ht, hb]; rfl), hf]; rfl
  | false => rw [evF_cond_T _ _ _ _ (by rw [ht, hb]; rfl)]; rfl

/-! ## The facts that have a place -/

/-- The facts that fit no place. -/
def unfit (P : List (String × Nat)) (I : List Fact) : List Fact := I.filter (!fitsB P ·)

theorem evF_unfit (P : List (String × Nat)) (I : List Fact) :
    evF (.filter (unfitTF P)) (popObj I) = some (popObj (unfit P I)) :=
  filter_ev fun f _ => evF_unfitTF P f

theorem evF_fit (P : List (String × Nat)) (I : List Fact) :
    evF (.filter (.comp (.prim "not") (unfitTF P))) (popObj I) = some (popObj (I.filter (fitsB P))) :=
  filter_ev fun f _ => by rw [evF_comp, evF_unfitTF, Option.bind_some, evF_prim, prim_not, Bool.not_not]

/-- How facts that fit no place are answered, known the fact types there are with how many roles each has: those of a
fact type that is derived, and those of none, each kind where there is any. -/
def unplacedO (known : List (String × Nat)) (U : List Fact) : Obj :=
  let told := fun (why : String) (I : List Fact) => if I.isEmpty then [] else [Obj.q [.a why, popObj I]]
  .q [.a "refused", .q (told "is derived, and not entered" (U.filter (fitsB known)) ++
    told "fits no fact type" (unfit known U))]

/-- The fact types of an app, with how many roles each has. -/
def App.known (A : App) : List (String × Nat) := A.fts.map fun (k, ns) => (k, ns.length)

theorem evF_unplaced (A : App) (U : List Fact) : evF (unplacedF A) (popObj U) = some (unplacedO A.known U) := by
  have hp : evF (.pair (.filter (.comp (.prim "not") (unfitTF A.known))) (.filter (unfitTF A.known))) (popObj U) =
      some (.q [popObj (U.filter (fitsB A.known)), popObj (unfit A.known U)]) := by
    rw [evF_pair, evF_fit, evF_unfit]; rfl
  have hn : ∀ I J : List Fact, evF (namedF ["is derived, and not entered", "fits no fact type"])
      (.q [popObj I, popObj J]) =
        some (.q ((if I.isEmpty then [] else [Obj.q [.a "is derived, and not entered", popObj I]]) ++
          (if J.isEmpty then [] else [Obj.q [.a "fits no fact type", popObj J]]))) := by
    intro I J
    have hl : evF (listF (["is derived, and not entered", "fits no fact type"].mapIdx fun i n =>
        Form.pair (.const (.a n)) (([] : List (Form → Form)).getD i id (.sel (i + 1))))) (.q [popObj I, popObj J]) =
        some (.q ([("is derived, and not entered", I), ("fits no fact type", J)].map fun x =>
          Obj.q [.a x.1, popObj x.2])) := rfl
    rw [namedF, evF_comp, hl, Option.bind_some, filter_ev (b := fun x => !x.2.isEmpty) fun x _ => by
      rw [evF_comp, evF_comp, show evF (.sel 2) (Obj.q [.a x.1, popObj x.2]) = some (.q (x.2.map Fact.obj)) from rfl,
        Option.bind_some, evF_prim, prim_null, Option.bind_some, evF_prim, prim_not, List.isEmpty_map]]
    cases I <;> cases J <;> rfl
  show evF (listF [.const (.a "refused"), .comp (namedF _) (.pair (.filter (.comp (.prim "not") (unfitTF A.known)))
    (.filter (unfitTF A.known)))]) (popObj U) = _
  rw [evF_listF]
  simp only [List.mapM_cons, List.mapM_nil, evF_const, evF_comp, hp, Option.bind_some, hn, Option.pure_def,
    Option.bind_eq_bind, Option.map_some]
  rfl

theorem namedF_noDedup (ns : List String) : (namedF ns).usesDedup = false := by
  have : ∀ (l : List String) (j : Nat), (listF (l.mapIdx fun i n =>
      Form.pair (.const (.a n)) (([] : List (Form → Form)).getD (i + j) id (.sel (i + j + 1))))).usesDedup = false := by
    intro l
    induction l with
    | nil => intro j; rfl
    | cons n l ih =>
      intro j
      rw [List.mapIdx_cons]
      have := ih (j + 1)
      have same : (fun i n => Form.pair (.const (.a n)) (([] : List (Form → Form)).getD (i + 1 + j) id
          (.sel (i + 1 + j + 1)))) = fun i n => Form.pair (.const (.a n))
              (([] : List (Form → Form)).getD (i + (j + 1)) id
            (.sel (i + (j + 1) + 1))) := by
        funext i n; rw [Nat.add_assoc i 1 j, Nat.add_comm 1 j]
      rw [same]
      simp only [listF, Form.usesDedup] at this ⊢
      rw [this]
      cases j <;> rfl
  have := this ns 0
  simp only [Nat.add_zero] at this
  simp only [namedF, Form.usesDedup, this]
  rfl

theorem unplacedF_noDedup (A : App) : (unplacedF A).usesDedup = false := by
  simp only [unplacedF, listF, Form.usesDedup, namedF_noDedup, unfitTF_usesDedup]
  rfl

theorem rowFactsF_usesDedup (P : List (String × Nat)) (i : Nat) : ((rowFactsF P).comp (argF i)).usesDedup = false := by
  simp [rowFactsF, rowFactF, argF, listF, Form.usesDedup, unfitTF_usesDedup]

/-! ## The commands -/

/-- What a collection and an id say alone: that the id is an instance of each reference type of that name, the name run
together or apart. -/
def App.refs (A : App) (r : Row) : List Fact :=
  (((A.references.flatMap fun n => [n, n.replace " " ""].eraseDups.map (·, n)).filter (·.1 == r.coll)).map
    fun x => (A.ik, [r.id, x.2]))

/-- How many names its reference types go by. -/
def App.aliases (A : App) : Nat := (A.references.flatMap fun n => [n, n.replace " " ""].eraseDups).length

/-- Whether each statement the commands ask the store by, beside those of a subject (Subject.readable), is among those
of its roles, and each index they find a row in can be made: of each fact type with a place its first role's, which a
replace asks, each role an object type plays in one, which a retract asks, and that of the commands' Descriptions, for
one value and for several, which the list of commands asks. The compile refuses an app where this is not so. -/
def App.asksRoles (A : App) (one many : List Obj) : Bool :=
  let s := stated one
  phrased one && decide (A.aliases < 2 ^ 62 ∧ A.pl.tops.length < 2 ^ 62 ∧ A.pl.roles.length < 2 ^ 62) &&
    (A.P.all fun p => s.contains (DS.vt (Subject.roleO (p.1, 1)))) &&
    (A.pl.roles.all fun x => !A.places.any (·.1 == x.2.1) || (0 < x.2.2 && s.contains (DS.vt (Subject.roleO x.2)))) &&
    (phrased many && s.contains (DS.vt (.q [.a describedIn, .n 1])) &&
      (stated many).contains (DS.vt (.q [.a describedIn, .n 1])))

/-- App.asksRoles, the fact types with a place asked as a set. -/
def App.asksRolesFast (A : App) (one many : List Obj) : Bool :=
  let s := stated one
  let placed := Std.HashSet.ofList (A.places.map (·.1))
  phrased one && decide (A.aliases < 2 ^ 62 ∧ A.pl.tops.length < 2 ^ 62 ∧ A.pl.roles.length < 2 ^ 62) &&
    (A.P.all fun p => s.contains (DS.vt (Subject.roleO (p.1, 1)))) &&
    (A.pl.roles.all fun x => !placed.contains x.2.1 || (0 < x.2.2 && s.contains (DS.vt (Subject.roleO x.2)))) &&
    (phrased many && s.contains (DS.vt (.q [.a describedIn, .n 1])) &&
      (stated many).contains (DS.vt (.q [.a describedIn, .n 1])))

@[csimp] theorem asksRoles_eq_asksRolesFast : @App.asksRoles = @App.asksRolesFast := by
  funext A one many
  simp only [App.asksRoles, App.asksRolesFast, Std.HashSet.contains_ofList, contains_map]

theorem asksRoles_reads {A : App} {one many : List Obj} (h : A.asksRoles one many = true) : Phrased one ∧
    (A.aliases < 2 ^ 62 ∧ A.pl.tops.length < 2 ^ 62 ∧ A.pl.roles.length < 2 ^ 62) ∧
    (∀ k n, (k, n) ∈ A.P → (statement one (Subject.roleO (k, 1))).isSome) ∧
    ∀ t k i, (t, k, i) ∈ A.pl.roles → A.places.any (·.1 == k) = true →
      0 < i ∧ (statement one (Subject.roleO (k, i))).isSome := by
  simp only [App.asksRoles, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := h
  have fit := phrased_fits h1
  refine ⟨fit, h2, fun k n hk => ?_, fun t k i hx hp => ?_⟩
  · have found : (stated one).contains (DS.vt (Subject.roleO (k, 1))) = true := h3 (k, n) hk
    exact stated_statement fit found
  · have := h4 (t, k, i) hx
    simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, stated_statement fit this.2⟩

theorem asksRoles_tools {A : App} {one many : List Obj} (h : A.asksRoles one many = true) : Phrased one ∧
    Phrased many ∧ (statement one (.q [.a describedIn, .n 1])).isSome ∧
      (statement many (.q [.a describedIn, .n 1])).isSome := by
  simp only [App.asksRoles, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, ⟨h2, h3⟩, h4⟩ := h
  exact ⟨phrased_fits h1, phrased_fits h2, stated_statement (phrased_fits h1) h3,
    stated_statement (phrased_fits h2) h4⟩

/-- What app:change answers of a database, facts to add and facts to drop, where the table defs serves the app. -/
noncomputable def change (defs : Defs) (reg : Reg) (db : Obj) (add drop : List Fact) : Option V :=
  Den defs reg (.s "app:change") (Obj.q [db, popObj add, popObj drop]).toV

/-- What a write of facts comes to: the change that adds them, or, where some fit no place, which those are. -/
noncomputable def write (defs : Defs) (reg : Reg) (A : App) (db : Obj) (I : List Fact) : Option V :=
  if unfit A.P I = [] then change defs reg db I [] else some (unplacedO A.known (unfit A.P I)).toV

/-- What a write of facts to add and facts to drop comes to: the change, or, where some to add fit no place, which those
are. -/
noncomputable def writeBoth (defs : Defs) (reg : Reg) (A : App) (db : Obj) (I D : List Fact) : Option V :=
  if unfit A.P I = [] then change defs reg db I D else some (unplacedO A.known (unfit A.P I)).toV

/-- What a verb that takes one row comes to, where it is given these after the first. -/
def alone (more : List Obj) (v : Option V) : Option V := if more = [] then v else some manyO.toV

/-- What a write of facts comes to that a caller asks for. -/
def signedWrite (A : App) (who : String) (I : List Fact) (v : Option V) : Option V :=
  if Actor.foreign A.signed who I = [] then v else some (refusedO A.signed who I).toV

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

theorem writeF_run {A : App} (un : Reach.Stands defs reg "app:unplaced" (unplacedF A)) (db : Obj) (I : List Fact) :
    Den defs reg (writeF A).toV (Obj.q [db, popObj I]).toV = write defs reg A db I := by
  let X := Obj.q [db, popObj I]
  have hU : evF (.comp (.filter (unfitTF A.P)) (.sel 2)) X = some (popObj (unfit A.P I)) := by
    rw [evF_comp, show evF (.sel 2) X = some (popObj I) from rfl, Option.bind_some, evF_unfit]
  have hn : evF (.comp (.prim "null") (.comp (.filter (unfitTF A.P)) (.sel 2))) X =
      some (tv (unfit A.P I).isEmpty) := by
    rw [evF_comp, hU, Option.bind_some, popObj, evF_prim, prim_null, List.isEmpty_map]
  rw [writeF, Den_when hd (by simp [Form.usesDedup, unfitTF_usesDedup]) hn, write]
  by_cases h : unfit A.P I = []
  · rw [if_pos h, h, List.isEmpty_nil, ite_eq_left (rfl : true = true),
        Den_after hd (u := .q [db, popObj I, popObj []]) (.pure hd rfl rfl)]
    rfl
  · rw [if_neg h, List.isEmpty_eq_false_iff.mpr h]
    rw [ite_eq_right (by decide), Den_after hd (.pure hd (by simp [Form.usesDedup, unfitTF_usesDedup]) hU)]
    show Den defs reg (.s "app:unplaced") _ = _
    rw [un]
    exact bridge_pure hd _ (unplacedF_noDedup A) _ _ (evF_unplaced A _)

theorem writeBothF_run {A : App} (un : Reach.Stands defs reg "app:unplaced" (unplacedF A)) (db : Obj) (I D : List Fact) :
    Den defs reg (writeBothF A).toV (Obj.q [db, popObj I, popObj D]).toV = writeBoth defs reg A db I D := by
  let X := Obj.q [db, popObj I, popObj D]
  have hU : evF (.comp (.filter (unfitTF A.P)) (.sel 2)) X = some (popObj (unfit A.P I)) := by
    rw [evF_comp, show evF (.sel 2) X = some (popObj I) from rfl, Option.bind_some, evF_unfit]
  have hn : evF (.comp (.prim "null") (.comp (.filter (unfitTF A.P)) (.sel 2))) X =
      some (tv (unfit A.P I).isEmpty) := by
    rw [evF_comp, hU, Option.bind_some, popObj, evF_prim, prim_null, List.isEmpty_map]
  rw [writeBothF, Den_when hd (by simp [Form.usesDedup, unfitTF_usesDedup]) hn, writeBoth]
  by_cases h : unfit A.P I = []
  · rw [ite_eq_left h, h, List.isEmpty_nil, ite_eq_left (rfl : true = true),
        Den_after hd (u := X) (.pure hd rfl rfl)]
    rfl
  · rw [ite_eq_right h, List.isEmpty_eq_false_iff.mpr h]
    rw [ite_eq_right (by decide), Den_after hd (.pure hd (by simp [Form.usesDedup, unfitTF_usesDedup]) hU)]
    show Den defs reg (.s "app:unplaced") _ = _
    rw [un]
    exact bridge_pure hd _ (unplacedF_noDedup A) _ _ (evF_unplaced A _)

/-- **assert** adds the facts it is given and drops those given after them, in one change, where the caller is the writer
of them all. -/
theorem assertF_run {A : App} (un : Reach.Stands defs reg "app:unplaced" (unplacedF A)) (db : Obj) (who : String)
    (I D : List Fact) (args : List Obj)
    (given : args = [popObj I] ∧ D = [] ∨ ∃ more, args = popObj I :: popObj D :: more) :
    Den defs reg (assertF A).toV (Obj.q [db, .a who, .q args]).toV =
      signedWrite A who (I ++ D) (writeBoth defs reg A db I D) := by
  let X := Obj.q [db, .a who, .q args]
  have first : evF (argF 1) X = some (popObj I) := by rcases given with ⟨rfl, -⟩ | ⟨_, rfl⟩ <;> rfl
  have second : evF withdrawnF X = some (popObj D) := by
    rcases given with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact (evF_cond_F _ _ _ _ rfl).trans rfl
  have both : evF (.comp (.prim "concat") (.pair (argF 1) withdrawnF)) X = some (popObj (I ++ D)) := by
    rw [evF_comp, evF_pair, first, second]
    show evF (.prim "concat") (.q [popObj I, popObj D]) = _
    rw [evF_prim, popObj, popObj]
    have := prim_concat [I.map Fact.obj, D.map Fact.obj]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at this
    rw [this, popObj, List.map_append]
  rw [assertF, signedF_run (who := who) (I := I ++ D) hd rfl rfl rfl both,
    Den_after hd (u := .q [db, popObj I, popObj D]) (.pure hd rfl (by
      show evF (listF [dbF, argF 1, withdrawnF]) X = _
      rw [evF_listF]
      simp only [List.mapM_cons, List.mapM_nil, first, second]
      rfl)), writeBothF_run hd un]
  rfl

/-- A verb that takes one row runs where it is given one, and says so where it is given more. -/
theorem oneRowF_run (write : Form) (db who row : Obj) (more : List Obj) :
    Den defs reg (oneRowF write).toV (Obj.q [db, who, .q (row :: more)]).toV =
      alone more (Den defs reg write.toV (Obj.q [db, who, .q (row :: more)]).toV) := by
  have h : evF aloneF (.q [db, who, .q (row :: more)]) = some (tv more.isEmpty) := by cases more <;> rfl
  rw [oneRowF, Den_when hd rfl h, alone]
  cases more with
  | nil => rfl
  | cons m more => exact (ite_eq_right (by simp)).trans ((bridge_pure hd _ rfl _ _ rfl).trans (ite_eq_right (by simp)).symm)

theorem Row.rowFacts_after (P : List (String × Nat)) (r : Row) {f : Form} {x : Obj} (hf : evF f x = some r.obj) :
    evF (.comp (rowFactsF P) f) x = some (popObj (r.facts P)) := by
  rw [evF_comp, hf, Option.bind_some, evF_rowFacts]

theorem evF_reference {A : App} (few : A.aliases < 2 ^ 62) (r : Row) :
    evF (referenceF A) r.key = some (popObj (A.refs r)) := by
  let L := A.references.flatMap fun n => [n, n.replace " " ""].eraseDups.map (·, n)
  have hL : (A.references.flatMap fun n => [n, n.replace " " ""].eraseDups.map fun alias => Obj.q [.a alias, .a n]) =
      L.map fun x => .q [.a x.1, .a x.2] := by
    simp only [L, List.map_flatMap, List.map_map]; rfl
  have hn : L.length < 2 ^ 62 := by
    have : L.length = A.aliases := by simp [L, App.aliases, List.length_flatMap]
    omega
  have look := Reach.keyed_find L (fun x => .a x.1) (fun x => [.a x.2]) hn (.a r.coll)
  rw [Sql.keyed, ← hL] at look
  have h : evF (.comp (.prim "distl") (.pair (.sel 2) (.comp (.prim "theta:at_key") (.pair (.sel 1)
      (.const ((keyedP (.q [.n 1, .q (A.references.flatMap fun n => [n, n.replace " " ""].eraseDups.map fun alias =>
        Obj.q [.a alias, .a n])])).getD (.q []))))))) r.key =
      some (.q ((L.filter (·.1 == r.coll)).map fun x => .q [.a r.id, .q [.a x.1, .a x.2]])) := by
    rw [evF_comp, evF_pair, evF_comp, evF_pair]
    simp only [Row.key, evF_sel, evF_const, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.sub_self,
      Nat.reduceSub, Option.bind_some, evF_prim, look, prim_distl, List.map_map]
    rfl
  rw [referenceF, evF_comp, h, Option.bind_some, App.refs, popObj, List.map_map]
  exact each_ev fun x _ => rfl

/-- What a create of a row comes to: the row's facts written, or, of a collection and an id alone, that the instance
exists, which a collection that names no reference type cannot say. -/
noncomputable def created (defs : Defs) (reg : Reg) (A : App) (db : Obj) (r : Row) : Option V :=
  if r.vals = [] then
    if A.refs r = [] then some (Obj.q [.a "refused", .q [.q [.a "no reference population", .a r.coll]]]).toV
    else write defs reg A db (A.refs r)
  else write defs reg A db (r.facts A.P)

/-- **create** adds the row's facts, where the caller is their writer. -/
theorem createRowF_run {A : App} (un : Reach.Stands defs reg "app:unplaced" (unplacedF A)) {one many : List Obj}
    (asks : A.asksRoles one many = true) (db : Obj) (who : String) (r : Row) (more : List Obj) :
    Den defs reg (createRowF A).toV (Obj.q [db, .a who, .q (r.obj :: more)]).toV =
      signedWrite A who (r.facts A.P) (created defs reg A db r) := by
  have few := (asksRoles_reads asks).2.1.1
  let X := Obj.q [db, .a who, .q (r.obj :: more)]
  have row : evF (argF 1) X = some r.obj := rfl
  have facts := Row.rowFacts_after hd A.P r row
  have ref : evF (.comp (referenceF A) (.comp (.sel 1) (argF 1))) X = some (popObj (A.refs r)) := by
    rw [evF_comp, show evF (.comp (.sel 1) (argF 1)) X = some r.key from rfl, Option.bind_some, evF_reference hd few]
  have h1 : evF (.comp (.prim "null") (.comp (.prim "tl") (argF 1))) X = some (tv r.vals.isEmpty) := by
    rw [evF_comp, show evF (.comp (.prim "tl") (argF 1)) X =
      some (.q (r.vals.map Fact.obj)) from rfl, Option.bind_some, evF_prim, prim_null,
      List.isEmpty_map]
  have h2 : evF (.comp (.prim "null") (.comp (referenceF A) (.comp (.sel 1) (argF 1)))) X =
      some (tv (A.refs r).isEmpty) := by
    rw [evF_comp, ref, Option.bind_some, popObj, evF_prim, prim_null, List.isEmpty_map]
  show Den defs reg (Actor.signedF A.signed (.sel 2) (.comp (rowFactsF A.P) (argF 1)) (.cond
    (.comp (.prim "null") (.comp (.prim "tl") (argF 1)))
    (.cond (.comp (.prim "null") (.comp (referenceF A) (.comp (.sel 1) (argF 1))))
      (listF [.const (.a "refused"), listF [listF [.const (.a "no reference population"),
        .comp (.sel 1) (.comp (.sel 1) (argF 1))]]])
      (.comp (writeF A) (.pair dbF (.comp (referenceF A) (.comp (.sel 1) (argF 1))))))
    (.comp (writeF A) (.pair dbF (.comp (rowFactsF A.P) (argF 1)))))).toV X.toV = _
  rw [signedF_run (who := who) (I := r.facts A.P) hd rfl (rowFactsF_usesDedup A.P 1) rfl facts, signedWrite, Den_when hd rfl h1, created]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  by_cases hv : r.vals = []
  · rw [if_pos hv, hv, List.isEmpty_nil, ite_eq_left (rfl : true = true), Den_when hd rfl h2]
    by_cases hr : A.refs r = []
    · rw [if_pos hr, hr, List.isEmpty_nil, ite_eq_left (rfl : true = true)]
      exact bridge_pure hd _ rfl _ _ rfl
    · rw [if_neg hr, List.isEmpty_eq_false_iff.mpr hr, ite_eq_right (by decide),
        Den_after hd (u := .q [db, popObj (A.refs r)]) (.pair hd (.pure hd rfl rfl) (.pure hd rfl ref)),
        writeF_run hd un]
  · rw [if_neg hv, List.isEmpty_eq_false_iff.mpr hv, ite_eq_right (by decide),
      Den_after hd (u := .q [db, popObj (r.facts A.P)]) (.pair hd (.pure hd rfl rfl)
        (.pure hd (rowFactsF_usesDedup A.P 1) facts)), writeF_run hd un]

/-- What the statement comes to over the ids held: an id that is no numeral counts as nothing. -/
def nextOf (held : List String) : String := toString ((held.filterMap String.toNat?).foldl max 0 + 1)

omit hd in
private theorem le_foldl : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ n ∈ l, n ≤ l.foldl max a
  | [], a => ⟨Nat.le_refl _, by simp⟩
  | x :: l, a => by
    obtain ⟨h, hl⟩ := le_foldl l (max a x)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) h, fun n hn => ?_⟩
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Nat.le_trans (Nat.le_max_right ..) h
    · exact hl n hn

omit hd in
/-- **The number given is the id of no instance there is.** -/
theorem nextOf_fresh (held : List String) : nextOf held ∉ held := by
  intro h
  have : (nextOf held).toNat? = some ((held.filterMap String.toNat?).foldl max 0 + 1) := Nat.toNat?_repr _
  have := (le_foldl (held.filterMap String.toNat?) 0).2 _ (List.mem_filterMap.mpr ⟨_, h, this⟩)
  omega

/-- A row with the number it is given: its own id, where it has one or its collection is not counted. -/
def Row.numbered (counted : List (String × String)) (next : String → String) (r : Row) : Row :=
  if r.id = "" then match counted.lookup r.coll with
    | some sql => { r with id := next sql }
    | none => r
  else r

omit hd in
/-- What a table of pairs holds under a name begins with what a lookup of the name finds. -/
theorem told_head (c : String) : ∀ L : List (String × String),
    (L.filter fun d => Obj.beq (.a d.1) (.a c)).head? = (L.lookup c).map fun t => (c, t)
  | [] => rfl
  | (k, t) :: L => by
    have ih := told_head c L
    rw [List.filter_cons, List.lookup_cons, beq_atoms]
    by_cases hk : k = c
    · subst hk; simp
    · have : (c == k) = false := by simpa using fun h => hk h.symm
      rw [this]
      simpa [hk] using ih

/-- **A row takes the number that the store's statement answers.** -/
theorem numberedF_run {counted : List (String × String)} (few : counted.length < 2 ^ 62) {next : String → String}
    {db : Obj} (reads : ∀ c sql, (c, sql) ∈ counted → Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q []])
      (.q [.q [.a (next sql)]])) (who : Obj) (r : Row) (more : List Obj) :
    Ans defs reg (numberedF counted) (.q [db, who, .q (r.obj :: more)])
      (.q [db, who, .q ((r.numbered counted next).obj :: more)]) := by
  let X := Obj.q [db, who, .q (r.obj :: more)]
  let L := counted.filter fun d => Obj.beq (.a d.1) (.a r.coll)
  let rows := if r.id = "" then L else []
  have look : prim "theta:at_key" (.q [.a r.coll, Sql.keyed (counted.map fun d => .q [.a d.1, .a d.2])]) =
      some (.q (L.map fun d => .q [.a d.1, .a d.2])) :=
    Reach.keyed_find counted (fun d => .a d.1) (fun d => [.a d.2]) few (.a r.coll)
  have head := told_head r.coll counted
  by_cases hc : counted.isEmpty
  · have : r.numbered counted next = r := by
      rw [List.isEmpty_iff.mp hc, Row.numbered]; split <;> rfl
    rw [numberedF, ite_eq_left hc, this]
    exact .pure hd rfl rfl
  have blank : evF (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 1) (argF 1))) (.const (.a "")))) X =
      some (tv (r.id == "")) := by
    rw [evF_comp, show evF (.pair (.comp (.sel 2) (.comp (.sel 1) (argF 1))) (.const (.a ""))) X =
      some (.q [.a r.id, .a ""]) from rfl, Option.bind_some, evF_prim, prim_eq]
    rfl
  have found : evF (.cond (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 1) (argF 1))) (.const (.a ""))))
      (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.comp (.sel 1) (argF 1)))
        (.const (Sql.keyed (counted.map fun (c, sql) => .q [.a c, .a sql]))))) (.const (.q []))) X =
        some (.q (rows.map fun d => .q [.a d.1, .a d.2])) := by
    by_cases hi : r.id = ""
    · rw [evF_cond_T _ _ _ _ (by rw [blank, hi]; rfl), evF_comp,
        show evF (.pair (.comp (.sel 1) (.comp (.sel 1) (argF 1))) (.const _)) X =
          some (.q [.a r.coll, Sql.keyed (counted.map fun d => .q [.a d.1, .a d.2])]) from rfl, Option.bind_some,
        evF_prim, look, show rows = L from ite_eq_left hi]
    · rw [evF_cond_F _ _ _ _ (by rw [blank, beq_false_of_ne hi]; rfl), evF_const, show rows = [] from ite_eq_right hi]
      rfl
  rw [numberedF, ite_eq_right hc]
  refine .comp hd (.pure hd rfl (by rw [evF_pair, show evF (.prim "id") X = some X from rfl, Option.bind_some, found]; rfl)) ?_
  cases hr : rows with
  | nil =>
    have : r.numbered counted next = r := by
      rw [Row.numbered]
      split
      · rename_i hi
        have : L = [] := by rw [← hr]; exact (ite_eq_left hi).symm
        rw [show (counted.filter _).head? = none from by rw [show counted.filter _ = [] from this]; rfl] at head
        cases h : counted.lookup r.coll with
        | none => rfl
        | some t => rw [h] at head; cases head
      · rfl
    rw [this]
    exact .when hd (b := true) rfl rfl (fun _ => .pure hd rfl rfl) (fun h => by cases h)
  | cons d ds =>
    have hi : r.id = "" := by
      by_cases hi : r.id = ""
      · exact hi
      · rw [show rows = [] from ite_eq_right hi] at hr; cases hr
    have hL : L = d :: ds := by rw [← hr]; exact (ite_eq_left hi).symm
    rw [show (counted.filter _).head? = some d from by rw [show counted.filter _ = d :: ds from hL]; rfl] at head
    obtain ⟨sql, hs, rfl⟩ : ∃ sql, counted.lookup r.coll = some sql ∧ d = (r.coll, sql) := by
      cases h : counted.lookup r.coll with
      | none => rw [h] at head; cases head
      | some t => rw [h] at head; exact ⟨t, rfl, Option.some.inj head⟩
    have mem : (r.coll, sql) ∈ counted := (List.mem_filter.mp (show _ ∈ L from hL ▸ List.mem_cons_self)).1
    have : r.numbered counted next = { r with id := next sql } := by rw [Row.numbered, ite_eq_left hi, hs]
    rw [this]
    refine .when hd (b := false) rfl rfl (fun h => by cases h) fun _ => ?_
    refine .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd ?_ (.nil hd)))
    refine .comp hd (.pair hd (.comp hd (.pair hd (.pair hd (.pure hd rfl rfl) (.comp hd (.comp hd (.comp hd
      (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.nil hd))))
      (reads _ _ mem)) (.pure hd rfl rfl)) (.pure hd rfl rfl))) (.pure hd rfl rfl)) (.pure hd rfl rfl))
      (.pure hd rfl rfl)) (.pure hd rfl rfl)

/-- **create** adds the facts of the one row it is given, or that the instance is. -/
theorem createF_run {A : App} (un : Reach.Stands defs reg "app:unplaced" (unplacedF A)) {one many : List Obj}
    (asks : A.asksRoles one many = true) (few : A.counted.length < 2 ^ 62) {next : String → String} {db : Obj}
    (reads : ∀ c sql, (c, sql) ∈ A.counted → Ans defs reg (.prim "sqlite:query") (.q [db, .a sql, .q []])
      (.q [.q [.a (next sql)]])) (who : String) (r : Row) (more : List Obj) :
    Den defs reg (createF A).toV (Obj.q [db, .a who, .q (r.obj :: more)]).toV =
      alone more (signedWrite A who ((r.numbered A.counted next).facts A.P)
        (created defs reg A db (r.numbered A.counted next))) := by
  rw [createF, Den_after hd (numberedF_run hd few reads (.a who) r more), oneRowF_run hd, createRowF_run hd un asks]

end

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg)
  {one many whole : List Obj} {quote : String → String} {db : Obj} {w : String → Option Nat} {O : Fact → Prop}
  {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
include hd hq

/-- What a replace drops: the facts the id has first in the fact types the row names. -/
def replaced (role : String → Nat → List String → List (List String)) (P : List (String × Nat)) (r : Row) : List Fact :=
  ddS ((((r.facts P).filter (fitsB P)).map fun f => (f.1, 1)).flatMap (Subject.rowsAt role r.id))

/-- **replace** adds the row's facts and drops those the id had in their fact types, in one change, where the caller is
their writer. -/
theorem replaceRowF_run {A : App} (h : Answered defs reg one many whole quote db w O role all)
    (asks : A.asksRoles one many = true) (who : String) (r : Row)
    (small : ((((r.facts A.P).filter (fitsB A.P)).map fun f => (f.1, 1)).flatMap (Subject.rowsAt role r.id)).length <
      2 ^ 62) (more : List Obj) :
    Den defs reg (replaceRowF A).toV (Obj.q [db, .a who, .q (r.obj :: more)]).toV =
      signedWrite A who (r.facts A.P) (change defs reg db (r.facts A.P) (replaced role A.P r)) := by
  obtain ⟨_, _, stated, _⟩ := asksRoles_reads asks
  let X := Obj.q [db, .a who, .q (r.obj :: more)]
  let row : Form := .comp (rowFactsF A.P) (argF 1)
  have facts : evF row X = some (popObj (r.facts A.P)) := Row.rowFacts_after hd A.P r rfl
  have plain : row.usesDedup = false := rowFactsF_usesDedup A.P 1
  let R := ((r.facts A.P).filter (fitsB A.P)).map fun f => (f.1, 1)
  have firsts : ∀ f ∈ r.facts A.P, ∃ vs, f.2 = r.id :: vs := by
    intro f hf
    obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hf
    split <;> exact ⟨_, rfl⟩
  have probes : evF (.comp (.alpha (.pair (.pair (.sel 1) (.const (.n 1))) (.sel 2)))
      (.comp (.filter (.comp (.prim "not") (unfitTF A.P))) row)) X = some (.q (R.map (Subject.probeO r.id))) := by
    rw [evF_comp, evF_comp, facts, Option.bind_some, evF_fit, Option.bind_some, popObj, List.map_map]
    refine each_ev fun f hf => ?_
    obtain ⟨vs, hv⟩ := firsts f (List.mem_filter.mp hf).1
    simp only [Fact.obj, hv]
    rfl
  have ready : ∀ x ∈ R, 0 < x.2 ∧ (statement one (Subject.roleO x)).isSome := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    have : (f.1, f.2.length) ∈ A.P := by simpa [fitsB] using (List.mem_filter.mp hf).2
    exact ⟨Nat.one_pos, stated _ _ this⟩
  have drop : Ans defs reg (.comp (.prim "app:roles") (.pair dbF (.comp (.alpha (.pair (.pair (.sel 1) (.const (.n 1)))
      (.sel 2))) (.comp (.filter (.comp (.prim "not") (unfitTF A.P))) row)))) X (popObj (replaced role A.P r)) :=
    .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.pure hd (by simp [Form.usesDedup, plain, unfitTF_usesDedup]) probes))
      (Subject.readRolesF_all hd hq h r.id R ready small)
  show Den defs reg (Actor.signedF A.signed (.sel 2) row (.comp (.prim "app:change")
    (listF [dbF, row, _]))).toV X.toV = _
  rw [signedF_run (who := who) (I := r.facts A.P) hd rfl plain rfl facts, signedWrite]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [Den_after hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.pure hd plain facts) (.cons hd drop (.nil hd))))]
  rfl

/-- **replace** puts the facts of the one row it is given in the place of those the id had. -/
theorem replaceF_run {A : App} (h : Answered defs reg one many whole quote db w O role all)
    (asks : A.asksRoles one many = true) (who : String) (r : Row)
    (small : ((((r.facts A.P).filter (fitsB A.P)).map fun f => (f.1, 1)).flatMap (Subject.rowsAt role r.id)).length <
      2 ^ 62) (more : List Obj) :
    Den defs reg (replaceF A).toV (Obj.q [db, .a who, .q (r.obj :: more)]).toV =
      alone more (signedWrite A who (r.facts A.P) (change defs reg db (r.facts A.P) (replaced role A.P r))) := by
  rw [replaceF, oneRowF_run hd, replaceRowF_run hd hq h asks who r small]

/-- The roles an entity of a collection plays, of the fact types that have a place: those of each top type the
collection's name names. -/
def App.entityRoles (A : App) (r : Row) : List (String × Nat) :=
  (A.pl.tops.filter (·.1 == r.coll)).flatMap fun nt =>
    ((A.pl.roles.filter fun x => A.places.any (·.1 == x.2.1)).filter (·.1 == nt.2)).map (·.2)

/-- What a retract of an entity drops: the facts in which it plays such a role, and that it exists. -/
def App.entityFacts (A : App) (role : String → Nat → List String → List (List String)) (r : Row) : List Fact :=
  (ddS ((A.entityRoles r).flatMap (Subject.rowsAt role r.id)) ++ A.refs r).filter (fitsB A.places)

/-- What a retract of a row comes to: its facts dropped, or, of a collection and an id alone, those of the entity, which
a collection that names no object type has none of. -/
noncomputable def retracted (defs : Defs) (reg : Reg) (A : App)
    (role : String → Nat → List String → List (List String)) (db : Obj)
    (r : Row) : Option V :=
  if r.vals = [] then
    if A.pl.tops.any (·.1 == r.coll) then change defs reg db [] (A.entityFacts role r)
    else some (Obj.q [.a "refused", .q [.q [.a "no object type", .a r.coll]]]).toV
  else change defs reg db [] (r.facts A.places)

/-- **retract** of one thing drops the row's facts, or those of the entity, where the caller is their writer. -/
theorem retractRowF_run {A : App} (h : Answered defs reg one many whole quote db w O role all)
    (asks : A.asksRoles one many = true) (who : String) (r : Row)
    (small : ((A.entityRoles r).flatMap (Subject.rowsAt role r.id)).length < 2 ^ 62) (more : List Obj) :
    Den defs reg (retractRowF A).toV (Obj.q [db, .a who, .q (r.obj :: more)]).toV =
      signedWrite A who (r.facts A.places) (retracted defs reg A role db r) := by
  obtain ⟨_, few, _, stated⟩ := asksRoles_reads asks
  let X := Obj.q [db, .a who, .q (r.obj :: more)]
  let Y := Obj.q [db, popObj [], r.obj]
  have facts : evF (.comp (rowFactsF A.places) (argF 1)) X = some (popObj (r.facts A.places)) := Row.rowFacts_after hd A.places r rfl
  have key : evF (.comp (.sel 1) (.sel 3)) Y = some r.key := rfl
  -- the tops by name, and the roles by top
  let tops := Sql.keyed (A.pl.tops.map fun nt => .q [.a nt.1, .a nt.2])
  let L := A.pl.roles.filter fun x => A.places.any (·.1 == x.2.1)
  let ix := Sql.keyed (L.map fun x => .q [.a x.1, .q [.a x.2.1, .n x.2.2]])
  have hL : (A.pl.roles.filterMap fun (t, k, i) =>
      if A.places.any (·.1 == k) then some (Obj.q [.a t, .q [.a k, .n i]]) else none) =
        L.map fun x => .q [.a x.1, .q [.a x.2.1, .n x.2.2]] := by
    simp only [L]
    induction A.pl.roles with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨t, k, i⟩ := x
      rw [List.filterMap_cons, List.filter_cons, ih]
      cases A.places.any (·.1 == k) <;> rfl
  have findTop := Reach.keyed_find A.pl.tops (fun nt => .a nt.1) (fun nt => [.a nt.2]) few.2.1 (.a r.coll)
  let rolesOf := fun nt : String × String => Obj.q ((L.filter (·.1 == nt.2)).map fun x : String × String × Nat =>
    .q [.a x.1, .q [.a x.2.1, .n x.2.2]])
  have findRole : ∀ nt : String × String, evF (.comp (.prim "theta:at_key") (.pair (.sel 2) (.const ix)))
      (.q [.a nt.1, .a nt.2]) = some (rolesOf nt) := fun nt =>
    Reach.keyed_find L (fun x => .a x.1) (fun x => [.q [.a x.2.1, .n x.2.2]])
      (Nat.lt_of_le_of_lt (List.length_filter_le _ _) few.2.2) (.a nt.2)
  have names : evF (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3))) (.const tops))) Y =
      some (.q ((A.pl.tops.filter (·.1 == r.coll)).map fun nt => .q [.a nt.1, .a nt.2])) := findTop
  let lookF : Form := .comp (.alpha (.sel 2)) (.comp (.prim "concat")
    (.comp (.alpha (.comp (.prim "theta:at_key") (.pair (.sel 2) (.const ix))))
      (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3))) (.const tops)))))
  let rolesF : Form := .comp (.prim "app:roles") (.pair (.sel 1) (.comp (.prim "distr")
    (.pair lookF (.comp (.sel 2) (.comp (.sel 1) (.sel 3))))))
  have look : evF lookF Y = some (.q ((A.entityRoles r).map Subject.roleO)) := by
    rw [evF_comp, evF_comp, evF_comp, names, Option.bind_some,
      each_ev (enc := fun nt : String × String => Obj.q [.a nt.1, .a nt.2])
        (out := rolesOf) fun nt _ => findRole nt,
      Option.bind_some, evF_prim,
      show (A.pl.tops.filter (·.1 == r.coll)).map rolesOf = ((A.pl.tops.filter (·.1 == r.coll)).map fun nt =>
          (L.filter (·.1 == nt.2)).map fun x => Obj.q [.a x.1, .q [.a x.2.1, .n x.2.2]]).map .q by
        rw [List.map_map]; rfl, prim_concat, Option.bind_some, ← List.flatMap_def, ← List.map_flatMap,
      each_ev (enc := fun x : String × String × Nat => Obj.q [.a x.1, .q [.a x.2.1, .n x.2.2]])
        (out := fun x => Subject.roleO x.2) fun _ _ => rfl]
    simp only [App.entityRoles, List.map_flatMap, List.map_map, L]
    rfl
  have ready : ∀ x ∈ A.entityRoles r, 0 < x.2 ∧ (statement one (Subject.roleO x)).isSome := by
    intro x hx
    obtain ⟨nt, _, h1⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨t, k, i⟩, h2, rfl⟩ := List.mem_map.mp h1
    obtain ⟨hm, hp⟩ := List.mem_filter.mp (List.mem_filter.mp h2).1
    exact stated t k i hm hp
  have roles : Ans defs reg rolesF Y (popObj (ddS ((A.entityRoles r).flatMap (Subject.rowsAt role r.id)))) :=
    .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.comp hd (.pair hd (.pure hd rfl look)
      (.pure (v := .a r.id) hd rfl rfl)) (.pure hd rfl (by rw [evF_prim, prim_distr, List.map_map]; rfl))))
      (Subject.readRolesF_all hd hq h r.id _ ready small)
  have h1 : evF (.comp (.prim "null") (.comp (.prim "tl") (.sel 3))) Y = some (tv r.vals.isEmpty) := by
    rw [evF_comp, show evF (.comp (.prim "tl") (.sel 3)) Y =
      some (.q (r.vals.map Fact.obj)) from rfl, Option.bind_some, evF_prim, prim_null,
      List.isEmpty_map]
  have h2 : evF (.comp (.prim "member") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3)))
      (.const (.q (A.pl.tops.map fun t => .a t.1))))) Y = some (tv (A.pl.tops.any (·.1 == r.coll))) := by
    rw [evF_comp, show evF (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3)))
      (.const (.q (A.pl.tops.map fun t => .a t.1)))) Y =
        some (.q [.a r.coll, .q (A.pl.tops.map fun t => .a t.1)]) from rfl, Option.bind_some, evF_prim, prim_member,
      List.any_map]
    refine congrArg (fun b => some (tv b)) (congrArg (fun p => A.pl.tops.any p) (funext fun t => ?_))
    rw [Function.comp_apply, beq_atoms, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact eq_comm
  have dropped : Ans defs reg (if A.references.isEmpty then rolesF else
      Form.comp (.prim "concat") (.pair rolesF (.comp (referenceF A) (.comp (.sel 1) (.sel 3))))) Y
      (popObj (ddS ((A.entityRoles r).flatMap (Subject.rowsAt role r.id)) ++ A.refs r)) := by
    by_cases hr : A.references = []
    · simp only [hr, List.isEmpty_nil, ite_true, App.refs, List.flatMap_nil, List.filter_nil, List.map_nil,
        List.append_nil]
      exact roles
    · rw [ite_eq_right (by simpa using hr)]
      refine .comp hd (.pair hd roles (.pure (v := popObj (A.refs r)) hd rfl ?_)) (.pure hd rfl ?_)
      · rw [evF_comp, key, Option.bind_some, evF_reference hd few.1]
      · rw [evF_prim, popObj, popObj, prim_concat2, ← List.map_append]; rfl
  show Den defs reg (Actor.signedF A.signed (.sel 2) (.comp (rowFactsF A.places) (argF 1)) (.comp (.cond _ _ _) (listF [dbF,
    .const (.q []), argF 1]))).toV X.toV = _
  rw [signedF_run (who := who) (I := r.facts A.places) hd rfl (rowFactsF_usesDedup A.places 1) rfl facts, signedWrite, retracted]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [Den_after hd (u := Y) (.pure hd rfl rfl), Den_when hd rfl h1]
  by_cases hv : r.vals = []
  · rw [if_pos hv, hv, List.isEmpty_nil, ite_eq_left (rfl : true = true)]
    unfold nounF
    rw [Den_when hd rfl h2]
    refine ite_congr rfl (fun _ => ?_) fun _ => bridge_pure hd _ rfl _ _ rfl
    unfold withdrawnRolesF
    rw [hL]
    refine (Den_after hd (u := .q [db, popObj [], popObj (A.entityFacts role r)]) ?_).trans rfl
    exact .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.comp hd dropped
      (.pure hd (by simp [Form.usesDedup, unfitTF_usesDedup]) (evF_fit A.places _))) (.nil hd)))
  · rw [if_neg hv, List.isEmpty_eq_false_iff.mpr hv, ite_eq_right (by decide),
      Den_after hd (.cons hd (.pure (v := db) hd rfl rfl) (.cons hd (.pure (v := popObj []) hd rfl rfl)
        (.cons hd (.pure hd (by simp [rowFactsF, rowFactF, listF, Form.usesDedup, unfitTF_usesDedup])
          (Row.rowFacts_after hd A.places r rfl)) (.nil hd))))]
    rfl

/-- **retract** of a row that names one thing is that. -/
theorem retractF_run {A : App} (h : Answered defs reg one many whole quote db w O role all)
    (asks : A.asksRoles one many = true) (atom : defs["atom"]? = none) (who : String) (r : Row)
    (small : ((A.entityRoles r).flatMap (Subject.rowsAt role r.id)).length < 2 ^ 62) (more : List Obj) :
    Den defs reg (retractF A).toV (Obj.q [db, .a who, .q (r.obj :: more)]).toV =
      alone more (signedWrite A who (r.facts A.places) (retracted defs reg A role db r)) := by
  rw [retractF, oneRowF_run hd]
  refine congrArg (alone more) ?_
  have named : Den defs reg (Form.comp (.prim "atom") (.comp (.sel 2) (.comp (.sel 1) (argF 1)))).toV
      (Obj.q [db, .a who, .q (r.obj :: more)]).toV = some Mu.T :=
    (Den_after hd (u := .a r.id) (.pure hd rfl rfl)).trans (Den_native atom (by decide) rfl)
  rw [← retractRowF_run hd hq h asks who r small more]
  show Den defs reg (form "COND" [_, _, _]) _ = _
  rw [Den_cond defs reg hd.base.cond, named]
  rfl

end
end Core.Serve
