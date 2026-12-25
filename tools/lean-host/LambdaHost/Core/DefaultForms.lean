import LambdaHost.Core.DefaultWrite
import LambdaHost.Core.Delta
import LambdaHost.Core.BuildCost
import LambdaHost.Core.Local

/-! # Entered facts and their marks, as lambda's evaluator runs them

A store keeps what is entered of a derived fact type under a name of its own (Entering). These forms put facts under
those names, take them off, and tell the ones that have one apart, each name found by key. -/
namespace Core
open Finiteness Mu Algebra

/-- Over a fact: whether its fact type is among the names an index holds. -/
def ofF (ix : Obj) : Form := .comp (.prim "theta:has_key") (.pair (.sel 1) (.const ix))

/-- Over a fact: the fact under the name an index gives its fact type. -/
def renameF (ix : Obj) : Form :=
  .comp (.prim "apndl") (.pair (.comp (.sel 2) (.comp (.sel 1)
    (.comp (.prim "theta:at_key") (.pair (.sel 1) (.const ix))))) (.prim "tl"))

/-- Names each paired with another, as an index. -/
def namesIx (T : List (String × String)) : Obj := keyedIx (T.map fun p => .q [.a p.1, .a p.2])

/-- A fact under the name a table gives its fact type, and as it is where the table gives none. -/
def under (T : List (String × String)) (f : Fact) : Fact := (((T.find? (·.1 == f.1)).map (·.2)).getD f.1, f.2)

theorem ofF_correct {T : List (String × String)} (hn : T.length < 2 ^ 62) (f : Fact) :
    evF (ofF (namesIx T)) f.obj = some (tv (T.any (·.1 == f.1))) := by
  have h := (keyedIx_find T (·.1) (fun p => [.a p.2]) hn f.1).2
  simp only [ofF, namesIx, evF_comp, evF_pair, Fact.obj, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some, evF_const, evF_prim]
  exact h

theorem renameF_correct {T : List (String × String)} (hn : T.length < 2 ^ 62) (f : Fact)
    (hf : T.any (·.1 == f.1) = true) : evF (renameF (namesIx T)) f.obj = some (under T f).obj := by
  have h := (keyedIx_find T (·.1) (fun p => [.a p.2]) hn f.1).1
  obtain ⟨p, hp⟩ : ∃ p, T.find? (·.1 == f.1) = some p := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact List.any_eq_true.mp hf
  obtain ⟨rest, hr⟩ : ∃ rest, T.filter (·.1 == f.1) = p :: rest := by
    rw [← List.head?_filter] at hp
    cases h' : T.filter (·.1 == f.1) with
    | nil => rw [h'] at hp; cases hp
    | cons q rest => rw [h'] at hp; exact ⟨rest, by rw [Option.some.inj hp]⟩
  rw [hr] at h
  simp only [renameF, namesIx, evF_comp, evF_pair, Fact.obj, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some, evF_const, evF_prim, prim_tl]
  rw [h]
  simp only [Option.bind_some, evF_sel, List.map_cons, Nat.sub_self, List.getElem?_cons_zero, Nat.add_one_sub_one,
    List.getElem?_cons_succ, evF_prim, prim_apndl, under, hp, Option.map_some, Option.getD_some]

/-- A form over each fact of a population. -/
theorem evF_alpha_pop {g : Form} {h : Fact → Fact} {P : List Fact} (hg : ∀ f ∈ P, evF g f.obj = some (h f).obj) :
    evF (.alpha g) (popObj P) = some (popObj (P.map h)) := by
  rw [popObj, evF_alpha, mapM_map_some _ _ (fun f => (h f).obj) P hg, Option.map_some, popObj, List.map_map]
  rfl

/-- The facts of a population a test answers T of. -/
theorem evF_filter_pop {p : Form} {b : Fact → Bool} {P : List Fact} (hp : ∀ f, evF p f.obj = some (tv (b f))) :
    evF (.filter p) (popObj P) = some (popObj (P.filter b)) := by
  rw [popObj, evF_filter]
  · rw [List.filter_map, popObj]
    congr 3
    exact List.filter_congr fun f _ => by simp [hp, holds_tv]
  · intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [hp]
    rfl

/-! ### Entered facts and their marks -/

/-- Each fact type with a default beside the name its entered facts close under, and the other way round. -/
def markTbl (D : List Dflt) : List (String × String) := D.map fun d => (d.ft, d.mark)
def standTbl (D : List Dflt) : List (String × String) := D.map fun d => (d.mark, d.ft)

/-- Over facts: each fact of a fact type with a default under the name it closes under, the others as they are. -/
def markF (D : List Dflt) : Form :=
  let ix := namesIx (markTbl D)
  .alpha (.cond (ofF ix) (renameF ix) (.prim "id"))

/-- Over facts: the marks alone of the ones of a fact type with a default. -/
def entersF (D : List Dflt) : Form :=
  let ix := namesIx (markTbl D)
  .comp (.alpha (renameF ix)) (.filter (ofF ix))

/-- Over facts: those of no fact type with a default. -/
def othersF (D : List Dflt) : Form := .filter (.comp (.prim "not") (ofF (namesIx (markTbl D))))

/-- Over facts: those that are no mark. -/
def plainF (D : List Dflt) : Form := .filter (.comp (.prim "not") (ofF (namesIx (standTbl D))))

/-- Over facts: the marks. -/
def marksF (D : List Dflt) : Form := .filter (ofF (namesIx (standTbl D)))

/-- Over facts: the facts the marks stand for. -/
def standF (D : List Dflt) : Form := .comp (.alpha (renameF (namesIx (standTbl D)))) (marksF D)

/-- The fact a mark stands for. -/
def stand (D : List Dflt) (f : Fact) : Fact := under (standTbl D) f

def hasDefault (D : List Dflt) (k : String) : Bool := D.any (·.ft == k)

theorem under_mark (D : List Dflt) (f : Fact) : under (markTbl D) f = mark D f := by
  simp only [under, markTbl, List.find?_map, mark, Function.comp_def]
  cases D.find? (·.ft == f.1) <;> rfl

section
variable {D : List Dflt} (hn : D.length < 2 ^ 62)
include hn

private theorem marks_fit : (markTbl D).length < 2 ^ 62 := by simpa [markTbl] using hn
private theorem stands_fit : (standTbl D).length < 2 ^ 62 := by simpa [standTbl] using hn

private theorem of_default (f : Fact) : evF (ofF (namesIx (markTbl D))) f.obj = some (tv (hasDefault D f.1)) := by
  rw [ofF_correct (marks_fit hn), markTbl, List.any_map]; rfl

private theorem of_mark (f : Fact) : evF (ofF (namesIx (standTbl D))) f.obj = some (tv (isMark D f.1)) := by
  rw [ofF_correct (stands_fit hn), standTbl, List.any_map]; rfl

theorem markF_correct (P : List Fact) : evF (markF D) (popObj P) = some (popObj (P.map (mark D))) :=
  evF_alpha_pop fun f _ => by
    rw [Compare.evF_cond_tv (of_default hn f)]
    split
    · rename_i h
      rw [renameF_correct (marks_fit hn) f (by rw [markTbl, List.any_map]; exact h), under_mark]
    · rename_i h
      have hf : D.find? (·.ft == f.1) = none := by
        rw [← Option.not_isSome_iff_eq_none, List.find?_isSome]
        exact fun hs => h (List.any_eq_true.mpr hs)
      rw [evF_prim, prim_id, mark, hf]

theorem entersF_correct (P : List Fact) :
    evF (entersF D) (popObj P) = some (popObj ((P.filter fun f => hasDefault D f.1).map (mark D))) := by
  rw [entersF, evF_comp, evF_filter_pop (of_default hn), Option.bind_some]
  refine evF_alpha_pop fun f hf => ?_
  rw [renameF_correct (marks_fit hn) f (by rw [markTbl, List.any_map]; exact (List.mem_filter.mp hf).2), under_mark]

theorem plainF_correct (P : List Fact) :
    evF (plainF D) (popObj P) = some (popObj (P.filter fun f => !isMark D f.1)) :=
  evF_filter_pop fun f => by rw [evF_comp, of_mark hn, Option.bind_some, evF_prim, prim_not]

theorem marksF_correct (P : List Fact) :
    evF (marksF D) (popObj P) = some (popObj (P.filter fun f => isMark D f.1)) := evF_filter_pop (of_mark hn)

theorem standF_correct (P : List Fact) :
    evF (standF D) (popObj P) = some (popObj ((P.filter fun f => isMark D f.1).map (stand D))) := by
  rw [standF, evF_comp, marksF_correct hn, Option.bind_some]
  exact evF_alpha_pop fun f hf => renameF_correct (stands_fit hn) f
    (by rw [standTbl, List.any_map]; exact (List.mem_filter.mp hf).2)

end

theorem markF_noDedup (D : List Dflt) : (markF D).usesDedup = false := rfl
theorem entersF_noDedup (D : List Dflt) : (entersF D).usesDedup = false := rfl
theorem plainF_noDedup (D : List Dflt) : (plainF D).usesDedup = false := rfl
theorem standF_noDedup (D : List Dflt) : (standF D).usesDedup = false := rfl
/-! ### The strata of a schema -/

end Core
