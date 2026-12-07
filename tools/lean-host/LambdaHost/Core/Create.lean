import LambdaHost.Core.Derive
/-
THE COMMAND, COMPILED: THEOREM 1 OF THE PAPER OVER THE CORE'S FORMS. create takes ⟨P, I⟩, the population and the input
facts, resolves P' = P ++ I, derives n rounds of the schema's rules over it (each round the population followed by every
rule's derived facts), and validates the result against every compiled uniqueness and mandatory constraint: where none
answers a violation it commits ⟨P'', T⟩, and otherwise answers ⟨P, F⟩, the state as it was. Each stage is a form, and
the whole command is one form (createF).

The schema here is over binary fact types: every fact has two values, every constrained position is one of the two.
A derivation round keeps that, since a derived fact is binary too.

Proved.
  step_correct: a derivation round as a form is the population followed by every rule's derived facts.
  iter_correct: n rounds as a form are n rounds of the specification.
  valid_correct: validity as a form is whether every constraint's violations are empty.
  create_correct: the command as a form commits exactly when the specification's validation passes, with exactly the
    derived population, and otherwise answers the population as it was.
-/
namespace Core

/-- A rule "A r C if A p B and B q C", as ⟨p, q, r⟩. -/
abbrev Rule := String × String × String

/-- A schema over binary fact types: its uniqueness constraints ⟨fact type, positions⟩, its mandatory constraints
⟨played roles, fact type, position⟩, its rules, and the fact type whose facts ⟨caller, fact type⟩ grant a caller the
links of a fact type, where it names one. -/
structure CSchema where
  ucs : List (String × List Nat)
  mcs : List (List (String × Nat) × String × Nat)
  rules : List Rule
  grant : Option String := none

/-- Every fact has two values. -/
def AllBin (P : List Fact) : Prop := ∀ f ∈ P, f.2.length = 2

/-- Every constrained position is one of the two, and no rule derives the grant fact type, whose facts are asserted
only. -/
def WF (S : CSchema) : Prop :=
  (∀ u ∈ S.ucs, ∀ k ∈ u.2, k < 2) ∧ (∀ m ∈ S.mcs, (∀ fp ∈ m.1, fp.2 < 2) ∧ m.2.2 < 2) ∧
    (∀ g, S.grant = some g → ∀ ru ∈ S.rules, ru.2.2 ≠ g)

/-! ## The specification -/

def derivedOf (P : List Fact) (ru : Rule) : List Fact := (joinSpec P ru.1 ru.2.1).map fun ac => (ru.2.2, [ac.1, ac.2])
def stepSpec (R : List Rule) (P : List Fact) : List Fact := P ++ R.flatMap (derivedOf P)
def iterSpec (R : List Rule) (n : Nat) (P : List Fact) : List Fact := n.repeat (stepSpec R) P

def validSpec (S : CSchema) (P : List Fact) : Bool :=
  S.ucs.all (fun u => (ucSpec P u.1 u.2).isEmpty) && S.mcs.all (fun m => (mcSpec P m.1 m.2.1 m.2.2).isEmpty)

/-- What create answers: the derived population and T, or the population as it was and F. -/
def createSpec (S : CSchema) (n : Nat) (P I : List Fact) : Obj :=
  let P'' := iterSpec S.rules n (P ++ I)
  if validSpec S P'' then .q [popObj P'', T] else .q [popObj P, F]

/-! ## The forms -/

def stepF (R : List Rule) : Form :=
  .comp (.prim "concat") (.pair (.prim "id") (catF (R.map fun ru => compileJoin ru.1 ru.2.1 ru.2.2)))

/-- Every form true. -/
def andAllF : List Form → Form
  | [] => .const T
  | f :: fs => and2 f (andAllF fs)

def validF (S : CSchema) : Form :=
  andAllF ((S.ucs.map fun u => Form.comp (.prim "null") (compileUC u.1 u.2)) ++
    (S.mcs.map fun m => Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2)))

def createF (S : CSchema) (n : Nat) : Form :=
  .comp (.cond (.comp (validF S) (.sel 1)) (.pair (.sel 1) (.const T)) (.pair (.sel 2) (.const F)))
    (.pair (.comp (.iter n (stepF S.rules)) (.comp (.prim "concat") (.pair (.sel 1) (.sel 2)))) (.sel 1))

/-! ## Why it is right -/

theorem popObj_append (P Q : List Fact) : popObj (P ++ Q) = .q ((P.map Fact.obj) ++ (Q.map Fact.obj)) := by
  simp [popObj]

/-- Concatenating what the forms answer, for any lists. -/
theorem cat_obj (x : Obj) : ∀ fs : List (Form × List Obj), (∀ fv ∈ fs, evF fv.1 x = some (.q fv.2)) →
    evF (catF (fs.map Prod.fst)) x = some (.q (fs.flatMap Prod.snd))
  | [], _ => rfl
  | fv :: fs, h => by
    rw [List.map_cons, catF, evF_comp, evF_pair, h fv (by simp), Option.bind_some,
      cat_obj x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_concat2]
    simp [List.flatMap_cons]

theorem allBin_binary (P : List Fact) (h : AllBin P) (ft : String) : Binary P ft := by
  intro v hv
  simp only [ofType, List.mem_map, List.mem_filter] at hv
  obtain ⟨f, ⟨hf, _⟩, rfl⟩ := hv
  exact h f hf

theorem allBin_arity (P : List Fact) (h : AllBin P) (ft : String) (k : Nat) (hk : k < 2) : Arity P ft k := by
  intro r hr
  rw [allBin_binary P h ft r hr]
  exact hk

theorem step_correct (R : List Rule) (P : List Fact) (h : AllBin P) :
    evF (stepF R) (popObj P) = some (popObj (stepSpec R P)) := by
  have hc := cat_obj (popObj P) (R.map fun ru => (compileJoin ru.1 ru.2.1 ru.2.2, (derivedOf P ru).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨ru, _, rfl⟩ := List.mem_map.mp hfv
      rw [join_correct P _ _ _ (allBin_binary P h _) (allBin_binary P h _)]
      simp [derivedOf, derived, List.map_map, Function.comp_def])
  rw [List.map_map] at hc
  rw [stepF, evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some]
  have hfst : (Prod.fst ∘ fun ru : Rule => (compileJoin ru.1 ru.2.1 ru.2.2, (derivedOf P ru).map Fact.obj)) =
      fun ru : Rule => compileJoin ru.1 ru.2.1 ru.2.2 := rfl
  rw [hfst] at hc
  rw [hc]
  simp only [Option.bind_some]
  rw [evF_prim, show popObj P = Obj.q (P.map Fact.obj) from rfl, prim_concat2, stepSpec, popObj_append]
  simp [List.flatMap_map, List.map_flatMap]

theorem step_allBin (R : List Rule) (P : List Fact) (h : AllBin P) : AllBin (stepSpec R P) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf
  · obtain ⟨ru, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨ac, _, rfl⟩ := List.mem_map.mp hf
    rfl

theorem iter_allBin (R : List Rule) : ∀ (n : Nat) (P : List Fact), AllBin P → AllBin (iterSpec R n P)
  | 0, _, h => h
  | n + 1, P, h => step_allBin R _ (iter_allBin R n P h)

theorem iter_correct (R : List Rule) : ∀ (n : Nat) (P : List Fact), AllBin P →
    evF (.iter n (stepF R)) (popObj P) = some (popObj (iterSpec R n P))
  | 0, _, _ => rfl
  | n + 1, P, h => by
    rw [evF_iter_succ, iter_correct R n P h, Option.bind_some, step_correct R _ (iter_allBin R n P h)]
    rfl

/-- Every form answering a truth value: their conjunction. -/
theorem andAll_correct (x : Obj) : ∀ fs : List (Form × Bool), (∀ fb ∈ fs, evF fb.1 x = some (tv fb.2)) →
    evF (andAllF (fs.map Prod.fst)) x = some (tv (fs.all Prod.snd))
  | [], _ => rfl
  | fb :: fs, h => by
    rw [List.map_cons, andAllF, and2, evF_comp, evF_pair, h fb (by simp), Option.bind_some,
      andAll_correct x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_and]
    simp [List.all_cons]

theorem valid_correct (S : CSchema) (hS : WF S) (P : List Fact) (h : AllBin P) :
    evF (validF S) (popObj P) = some (tv (validSpec S P)) := by
  have ha := andAll_correct (popObj P)
    ((S.ucs.map fun u => (Form.comp (.prim "null") (compileUC u.1 u.2), (ucSpec P u.1 u.2).isEmpty)) ++
      (S.mcs.map fun m => (Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2), (mcSpec P m.1 m.2.1 m.2.2).isEmpty)))
    (by
      intro fb hfb
      rcases List.mem_append.mp hfb with hu | hm
      · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hu
        rw [evF_comp, compileUC_correct _ _ _ (fun k hk => allBin_arity P h _ _ (hS.1 u hu' k hk)), Option.bind_some,
          evF_prim, prim_null]
        simp
      · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
        have hw := hS.2.1 m hm'
        rw [evF_comp, compileMC_correct P m.1 m.2.1 m.2.2 (fun fp hfp => allBin_arity P h _ _ (hw.1 fp hfp))
          (allBin_arity P h _ _ hw.2), Option.bind_some, evF_prim, prim_null]
        simp)
  rw [List.map_append, List.map_map, List.map_map] at ha
  rw [validF]
  have e1 : (Prod.fst ∘ fun u : String × List Nat => (Form.comp (.prim "null") (compileUC u.1 u.2),
      (ucSpec P u.1 u.2).isEmpty)) = fun u => Form.comp (.prim "null") (compileUC u.1 u.2) := rfl
  have e2 : (Prod.fst ∘ fun m : List (String × Nat) × String × Nat => (Form.comp (.prim "null")
      (compileMC m.1 m.2.1 m.2.2), (mcSpec P m.1 m.2.1 m.2.2).isEmpty)) =
      fun m => Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2) := rfl
  rw [e1, e2] at ha
  rw [ha, validSpec]
  simp [List.all_append, List.all_map, Function.comp_def]

/-- Theorem 1 over the core's forms: create commits exactly the derived population when it validates, and otherwise
leaves the population as it was. -/
theorem create_correct (S : CSchema) (hS : WF S) (n : Nat) (P I : List Fact) (h : AllBin (P ++ I)) :
    evF (createF S n) (.q [popObj P, popObj I]) = some (createSpec S n P I) := by
  have hP'' := iter_allBin S.rules n (P ++ I) h
  rw [createF, evF_comp, evF_pair, evF_comp, evF_comp, evF_pair]
  simp only [evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
  have h1 : ([popObj P, popObj I])[1]? = some (popObj I) := rfl
  rw [h1, Option.bind_some, Option.bind_some, popObj, popObj, evF_prim, prim_concat2, ← List.map_append,
    ← popObj]
  simp only [Option.bind_some]
  rw [iter_correct S.rules n (P ++ I) h]
  simp only [Option.bind_some]
  rw [createSpec]
  by_cases hv : validSpec S (iterSpec S.rules n (P ++ I)) = true
  · rw [evF_cond_T]
    · simp [evF_pair, evF_sel, evF_const, hv]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S hS _ hP'', hv]
      rfl
  · rw [evF_cond_F]
    · simp [evF_pair, evF_sel, evF_const, hv, popObj]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S hS _ hP'']
      simp [hv, tv, F]

end Core
