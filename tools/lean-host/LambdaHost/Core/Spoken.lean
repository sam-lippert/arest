import LambdaHost.Core.WriteCommands
/-
A CONSTRAINT SAID BY ITS NAME. Each constraint that the readings give is an instance of Constraint, by a name its facts are
entered under. verbalize [constraint] answers the sentence of the readings that gives it (verbalizeF_run, givenIn_gives),
which is the sentence a violation of it is answered with (saidBy).
-/
namespace Core.Bootstrap
/-- Each constraint the facts name that refuses a state, as a schema of its own: a uniqueness by its roles, a mandatory
role, a comparison of sets and one of values, which is that test of the program whose facts are its. What a rule
derives is no constraint. -/
def Model.named (m : Model) (S : CSchema) : List (String × CSchema) :=
  let none : CSchema := { ucs := [], mcs := [], rules := [] }
  let must := S.mcs.foldr (fun x h => h.insert x.2 (x :: h.getD x.2 [])) ({} : Std.HashMap (String × Nat) _)
  let compared := S.tests.filter (!·.cmps.isEmpty)
  ((m.schema.ucs.map (·.name)).zip m.keys).map (fun (c, k) => (c, { none with ucs := [k] })) ++
    m.mandatoryById.map (fun (c, at_) => (c, { none with mcs := must.getD at_ [] })) ++
      ((m.implications.filter (!·.fills m.modes)).map fun a => (a.name, { none with tests := a.tests })) ++
        m.comparisons.filterMap fun v => (compared.find? fun t =>
          v.name.startsWith (testOwner t ++ ".value-comparison.") && (ValueComparison.of m.schema.fts v.name t).any v.agrees).map fun t =>
            (v.name, { none with tests := [t] })
/-- Each constraint and each obligation by its name, D what the obligations compile to. -/
def Model.judged (m : Model) (S D : CSchema) : List (String × CSchema) :=
  m.named S ++ (dutyNames D).zip (Serve.singles D)

end Core.Bootstrap

namespace Core.Serve
open Mu Algebra Publication Reach

theorem indexed (player : String → Nat → String) : ∀ (L : List (CSchema × String)) (n : String) (g : CSchema × String),
    g ∈ (L.foldr (fun g (m : Std.HashMap String (List (CSchema × String))) =>
      (vnames g.1 player).foldl (fun m n => m.insert n (g :: m.getD n [])) m) {}).getD n [] → g ∈ L := by
  have one : ∀ (ns : List String) (g : CSchema × String) (m : Std.HashMap String (List (CSchema × String))) (n : String)
      (x : CSchema × String), x ∈ (ns.foldl (fun m n => m.insert n (g :: m.getD n [])) m).getD n [] →
        x = g ∨ x ∈ m.getD n [] := by
    intro ns g
    induction ns with
    | nil => intro m n x h; exact .inr h
    | cons k ns ih =>
      intro m n x h
      rcases ih _ n x h with h | h
      · exact .inl h
      · rw [Std.HashMap.getD_insert] at h
        split at h
        · rename_i he
          rcases List.mem_cons.mp h with h | h
          · exact .inl h
          · exact .inr (by rw [← eq_of_beq he]; exact h)
        · exact .inr h
  intro L
  induction L with
  | nil => intro n g h; simp at h
  | cons a L ih =>
    intro n g h
    rcases one _ a _ n g h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih n g h)

/-- **What is said of a constraint is a sentence of the readings that gives it.** -/
theorem givenIn_gives {player : String → Nat → String} {sentences : List (CSchema × String)}
    {named : List (String × CSchema)} {c t : String} (h : (c, t) ∈ givenIn player sentences named) :
    ∃ s, (c, s) ∈ named ∧ ∃ g, (g, t) ∈ sentences ∧ givesAll g s = true := by
  obtain ⟨⟨c', s⟩, hs, he⟩ := List.mem_filterMap.mp h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨n, _, g, hg, rfl, rfl⟩ := he
  exact ⟨s, hs, g.1, indexed player _ n _ (List.mem_of_find?_eq_some hg), List.find?_some (p := fun g : CSchema × String => givesAll g.1 s) hg⟩

/-- What verbalize answers: the sentence, or that there is none. -/
def verbalized (told : List (String × String)) (c : String) : Obj :=
  match told.lookup c with
  | some t => .a t
  | none => .q [.a "refused", .q [.q [.a "no sentence says a constraint of this name", .a c]]]

/-- **verbalize** answers the sentence told of the constraint. -/
theorem evF_verbalize (told : List (String × String)) (few : told.length < 2 ^ 62) (db who : Obj) (c : String)
    (more : List Obj) : evF (verbalizeF told) (.q [db, who, .q (.a c :: more)]) = some (verbalized told c) := by
  have found : prim "theta:at_key" (.q [.a c, Sql.keyed (told.map fun d => .q [.a d.1, .a d.2])]) =
      some (.q ((told.filter fun d => Obj.beq (.a d.1) (.a c)).map fun d => .q [.a d.1, .a d.2])) :=
    Reach.keyed_find told (fun d => .a d.1) (fun d => [.a d.2]) few (.a c)
  have read : evF (.pair (argF 1) (.comp (.prim "theta:at_key") (.pair (argF 1)
      (.const (Sql.keyed (told.map fun (c, t) => .q [.a c, .a t])))))) (.q [db, who, .q (.a c :: more)]) =
        some (.q [.a c, .q ((told.filter fun d => Obj.beq (.a d.1) (.a c)).map fun d => .q [.a d.1, .a d.2])]) := by
    rw [evF_pair, show evF (argF 1) (.q [db, who, .q (.a c :: more)]) = some (.a c) from rfl, Option.bind_some, evF_comp,
      show evF (.pair (argF 1) (.const _)) (.q [db, who, .q (.a c :: more)]) =
        some (.q [.a c, Sql.keyed (told.map fun d => .q [.a d.1, .a d.2])]) from rfl, Option.bind_some, evF_prim, found]
    rfl
  rw [verbalizeF, evF_comp, read, Option.bind_some, verbalized]
  have := told_head c told
  cases hf : told.filter fun d => Obj.beq (.a d.1) (.a c) with
  | nil =>
    rw [hf] at this
    have : told.lookup c = none := by cases h : told.lookup c <;> simp_all
    rw [this]
    rfl
  | cons d L =>
    rw [hf] at this
    have : told.lookup c = some d.2 := by
      cases h : told.lookup c with
      | none => simp [h] at this
      | some t => rw [h] at this; simp only [List.head?_cons, Option.map_some, Option.some.injEq] at this; rw [this]
    rw [this]
    rfl
end Core.Serve
