import LambdaHost.Core.JoinForm
/-
THE COMMAND, COMPILED: THEOREM 1 OF THE PAPER OVER THE CORE'S FORMS. create takes ⟨P, I⟩, the population and the input
facts, resolves P' = P ++ I, derives n rounds of the schema's rules over it (each round the population followed by every
rule's derived facts, each rule a join of any number of legs, Core.JoinCore), and validates the result against every compiled uniqueness and mandatory constraint: where none
answers a violation it commits ⟨P'', T⟩, and otherwise answers ⟨P, F⟩, the state as it was. Each stage is a form, and
the whole command is one form (createF).

The schema here is over binary fact types: every fact has two values, every constrained position is one of the two,
and every rule's consequent has two arguments, so a derivation round keeps that. Its rules compare no values: a
comparison needs an ordering the forms have no primitive for.

Proved.
  step_correct: a derivation round as a form is the population followed by every rule's derived facts.
  iter_correct: n rounds as a form are n rounds of the specification.
  valid_correct: validity as a form is whether every constraint's violations are empty.
  create_correct: the command as a form commits exactly when the specification's validation passes, with exactly the
    derived population, and otherwise answers the population as it was.
-/
namespace Core

/-- A schema over binary fact types: its uniqueness constraints ⟨fact type, positions⟩, its mandatory constraints
⟨played roles, fact type, position⟩, and its rules. -/
structure CSchema where
  ucs : List (String × List Nat)
  mcs : List (List (String × Nat) × String × Nat)
  rules : List Join.JRule

/-- Every fact has two values. -/
def AllBin (P : List Fact) : Prop := ∀ f ∈ P, f.2.length = 2

/-- Rules a round of forms runs: each compares no values and derives binary facts. -/
def RulesWF (R : List Join.JRule) : Prop := ∀ r ∈ R, r.cmps = [] ∧ r.out.length = 2

/-- Every constrained position is one of the two, and every rule is one a round of forms runs. -/
def WF (S : CSchema) : Prop :=
  (∀ u ∈ S.ucs, ∀ k ∈ u.2, k < 2) ∧ (∀ m ∈ S.mcs, (∀ fp ∈ m.1, fp.2 < 2) ∧ m.2.2 < 2) ∧ RulesWF S.rules

/-! ## The specification -/

def stepSpec (R : List Join.JRule) (P : List Fact) : List Fact := P ++ R.flatMap (Join.derive P)
def iterSpec (R : List Join.JRule) (n : Nat) (P : List Fact) : List Fact := n.repeat (stepSpec R) P

def validSpec (S : CSchema) (P : List Fact) : Bool :=
  S.ucs.all (fun u => (ucSpec P u.1 u.2).isEmpty) && S.mcs.all (fun m => (mcSpec P m.1 m.2.1 m.2.2).isEmpty)

/-- What create answers: the derived population and T, or the population as it was and F. -/
def createSpec (S : CSchema) (n : Nat) (P I : List Fact) : Obj :=
  let P'' := iterSpec S.rules n (P ++ I)
  if validSpec S P'' then .q [popObj P'', T] else .q [popObj P, F]

/-! ## The forms -/

def stepF (R : List Join.JRule) : Form :=
  .comp (.prim "concat") (.pair (.prim "id") (catF (R.map JoinForm.compileJR)))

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

theorem step_correct (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) :
    evF (stepF R) (popObj P) = some (popObj (stepSpec R P)) := by
  have hc := cat_obj (popObj P) (R.map fun r => (JoinForm.compileJR r, (Join.derive P r).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfv
      exact JoinForm.compileJR_correct P r (hR r hr).1)
  rw [List.map_map] at hc
  rw [stepF, evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some]
  have hfst : (Prod.fst ∘ fun r : Join.JRule => (JoinForm.compileJR r, (Join.derive P r).map Fact.obj)) =
      JoinForm.compileJR := rfl
  rw [hfst] at hc
  rw [hc]
  simp only [Option.bind_some]
  rw [evF_prim, show popObj P = Obj.q (P.map Fact.obj) from rfl, prim_concat2, stepSpec, popObj_append]
  simp [List.flatMap_map, List.map_flatMap]

/-- A derived fact is of the rule's consequent, with a value for each of its arguments. -/
theorem derive_shape {P : List Fact} {r : Join.JRule} {f : Fact} (h : f ∈ Join.derive P r) :
    f.1 = r.head ∧ f.2.length = r.out.length := by
  simp only [Join.derive, List.mem_filterMap] at h
  obtain ⟨e, _, he⟩ := h
  split at he
  · cases hm : r.out.mapM (Join.inst e) with
    | none => rw [hm] at he; cases he
    | some vs =>
      rw [hm] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨rfl, JoinForm.mapM_length hm⟩
  · cases he

theorem step_allBin (R : List Join.JRule) (hR : RulesWF R) (P : List Fact) (h : AllBin P) : AllBin (stepSpec R P) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf
  · obtain ⟨r, hr, hf⟩ := List.mem_flatMap.mp hf
    rw [(derive_shape hf).2, (hR r hr).2]

theorem iter_allBin (R : List Join.JRule) (hR : RulesWF R) :
    ∀ (n : Nat) (P : List Fact), AllBin P → AllBin (iterSpec R n P)
  | 0, _, h => h
  | n + 1, P, h => step_allBin R hR _ (iter_allBin R hR n P h)

theorem iter_correct (R : List Join.JRule) (hR : RulesWF R) : ∀ (n : Nat) (P : List Fact),
    evF (.iter n (stepF R)) (popObj P) = some (popObj (iterSpec R n P))
  | 0, _ => rfl
  | n + 1, P => by
    rw [evF_iter_succ, iter_correct R hR n P, Option.bind_some, step_correct R hR]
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
  have hP'' := iter_allBin S.rules hS.2.2 n (P ++ I) h
  rw [createF, evF_comp, evF_pair, evF_comp, evF_comp, evF_pair]
  simp only [evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
  have h1 : ([popObj P, popObj I])[1]? = some (popObj I) := rfl
  rw [h1, Option.bind_some, Option.bind_some, popObj, popObj, evF_prim, prim_concat2, ← List.map_append,
    ← popObj]
  simp only [Option.bind_some]
  rw [iter_correct S.rules hS.2.2 n (P ++ I)]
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
