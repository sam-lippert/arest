import LambdaHost.Core.Theta
/-
A TEXT'S PIECES, AS LAMBDA/BASE TAKES THEM. text:pieces answers the runs of a text between the characters c, the empty ones
among them (Den_pieces): joined by c again they are the text (parts_join), and none of them holds c (parts_free).
-/
namespace Core
namespace Theta
open Mu Algebra

/-- A text's characters between those that are c, the empty runs among them. -/
def parts (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    if x = c then [] :: parts c xs else
      match parts c xs with
      | [] => [[x]]
      | p :: ps => (x :: p) :: ps

theorem parts_some (c : Char) (xs : List Char) : parts c xs ≠ [] := by
  cases xs with
  | nil => simp [parts]
  | cons x xs => 
    simp only [parts]
    split
    · simp
    · split <;> simp

/-- What the pieces hold is the text, and none of them holds c. -/
theorem parts_join (c : Char) : ∀ xs : List Char, [c].intercalate (parts c xs) = xs
  | [] => rfl
  | x :: xs => by
    have ih := parts_join c xs
    simp only [parts]
    split
    · next h =>
      subst h
      cases h : parts x xs with
      | nil => exact absurd h (parts_some x xs)
      | cons p ps => rw [h] at ih; rw [← ih]; simp [List.intercalate]
    · cases h : parts c xs with
      | nil => exact absurd h (parts_some c xs)
      | cons p ps => rw [h] at ih; rw [← ih]; cases ps <;> simp [List.intercalate]

theorem parts_free (c : Char) : ∀ xs : List Char, ∀ p ∈ parts c xs, c ∉ p
  | [], p, h => by simp [parts] at h; simp [h]
  | x :: xs, p, h => by
    have ih := parts_free c xs
    simp only [parts] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact ih p h
    · next hx =>
      split at h
      · simp at h; subst h; simpa using fun h => hx h.symm
      · next q qs hq =>
        rcases List.mem_cons.mp h with rfl | h
        · have := ih q (by simp [hq])
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hx h.symm, this⟩
        · exact ih p (by simp [hq, h])

/-- The definitions that take a text apart. -/
structure TextDefs (defs : Defs) : Prop extends DedupDefs defs where
  reverse : defs["reverse"]? = none
  pieces : defs["text:pieces"]? = some L.«text:pieces»

section text
variable {defs : Defs} {reg : Reg} (hd : TextDefs defs)
include hd

/-- A character, and a run of them, as the mu holds them. -/
def one (c : Char) : V := .s (String.singleton c)
def run (l : List Char) : V := .q (l.map one).toArray

omit hd in
theorem Den_implode_run {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (l : List Char) :
    Den defs reg (.q #[.s "COMP", .s "implode", .q #[.s "CONS", .q #[.s "CONST", .s ""], .s "id"]]) (run l) =
      some (.s (String.ofList l)) := by
  have said : Den defs reg (.s "implode") (.q #[.s "", run l]) = some (.s (String.ofList l)) := by
    have atoms : ∀ p ∈ l.map one, isAtomV p = true := by
      intro p h
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
      rfl
    refine (Den_implode hd "" _ atoms).trans ?_
    congr 2
    apply String.toList_injective
    rw [String.toList_intercalate, String.toList_ofList, List.map_map, List.map_map]
    show List.intercalate [] _ = _
    rw [show ∀ l : List (List Char), List.intercalate [] l = l.flatten from fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => cases l with | nil => simp | cons b l => rw [List.intercalate_cons_cons, ih]; simp]
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.flatten_cons, ih fun p h => atoms p (List.mem_cons_of_mem _ h)]
      simp [one, txt]
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]
  exact said

/-- What one more character before the pieces makes of them. -/
def cutF : V := .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 1], .q #[.s "COMP", .n 2, .n 1]]],
  .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .q #[]], .n 2]],
  .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "COMP", .n 2, .n 1],
    .q #[.s "COMP", .n 1, .n 2]]], .q #[.s "COMP", .s "tl", .n 2]]]]

theorem Den_cut (c x : Char) (p : List Char) (ps : List (List Char)) :
    Den defs reg cutF (.q #[.q #[one c, one x], .q ((p :: ps).map run).toArray]) =
      some (.q ((if x = c then [] :: p :: ps else (x :: p) :: ps).map run).toArray) := by
  have e1 : Den defs reg (.n 1) (.q #[.q #[one c, one x], .q ((p :: ps).map run).toArray]) = some (.q #[one c, one x]) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[.q #[one c, one x], .q ((p :: ps).map run).toArray]) = some (.q ((p :: ps).map run).toArray) :=
    eN2 _ _ _
  have c1 : Den defs reg (.n 1) (.q #[one c, one x]) = some (one c) := eN1 _ _
  have c2 : Den defs reg (.n 2) (.q #[one c, one x]) = some (one x) := eN2 _ _ _
  have p1 : Den defs reg (.n 1) (.q ((p :: ps).map run).toArray) = some (run p) := eN1 _ _
  have tail : Den defs reg (.s "tl") (.q ((p :: ps).map run).toArray) = some (.q (ps.map run).toArray) := by
    rw [eP hd.base.tl (by decide), List.map_cons]
    generalize ps.map run = l
    simp [primOr, Mu.prim, Mu.seq]
  have same : veq (one c) (one x) = decide (x = c) := by
    show (String.singleton c == String.singleton x) = _
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by simpa using (congrArg String.toList h).symm, fun h => by rw [h]⟩
  simp only [cutF, eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, e1, e2, c1, c2, p1, tail,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Den_eq_v hd.toDedupDefs, same, isT_tv]
  by_cases h : x = c
  · simp only [h, decide_true, ite_true]
    exact Den_apndl_v hd.toDedupDefs _ _
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, run, Den_apndl_v hd.toDedupDefs, Option.bind_some]
    exact Den_apndl_v hd.toDedupDefs _ _

theorem Den_cuts (c : Char) : ∀ l : List Char,
    insL (Den defs reg) cutF (l.map (fun x => V.q #[one c, one x]) ++ [.q #[.q #[]]]) = some (.q ((parts c l).map run).toArray)
  | [] => rfl
  | x :: xs => by
    have ih := Den_cuts c xs
    obtain ⟨z, zs, hz⟩ : ∃ z zs, xs.map (fun x => V.q #[one c, one x]) ++ [V.q #[.q #[]]] = z :: zs := by
      cases xs <;> exact ⟨_, _, rfl⟩
    rw [List.map_cons, List.cons_append, hz, insL, ← hz, ih, Option.bind_some]
    cases h : parts c xs with
    | nil => exact absurd h (parts_some c xs)
    | cons p ps => rw [Den_cut hd c x p ps]; simp only [parts, h]

theorem Den_pieces (c : Char) (t : String) :
    Den defs reg (.s "text:pieces") (.q #[one c, .s t]) =
      some (.q ((parts c t.toList).map fun p => V.s (String.ofList p)).toArray) := by
  have form : L.«text:pieces» = .q #[.s "COMP", .q #[.s "ALPHA", .q #[.s "COMP", .s "implode", .q #[.s "CONS", .q #[.s "CONST", .s ""],
      .s "id"]]], .q #[.s "INSERT", cutF], .s "apndr", .q #[.s "CONS", .q #[.s "COMP", .s "distl", .q #[.s "CONS", .n 1,
      .q #[.s "COMP", .s "chars", .n 2]]], .q #[.s "CONST", .q #[.q #[]]]]] := rfl
  have e1 : Den defs reg (.n 1) (.q #[one c, .s t]) = some (one c) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[one c, .s t]) = some (.s t) := eN2 _ _ _
  have chars : Den defs reg (.s "chars") (.s t) = some (.q (t.toList.map one).toArray) := by
    refine (Den_chars_obj hd.toBaseDefs (reg := reg) t).trans ?_
    rw [toV_q, List.map_map]; rfl
  have append : ∀ (l : List V) (z : V), Den defs reg (.s "apndr") (.q #[.q l.toArray, z]) = some (.q (l ++ [z]).toArray) := fun l z => by
    rw [eP hd.apndr (by decide)]; simp [primOr, Mu.prim, Mu.pair, Mu.seq]
  have last := Den_each hd.toBaseDefs (reg := reg) (.q #[.s "COMP", .s "implode", .q #[.s "CONS", .q #[.s "CONST", .s ""], .s "id"]]) run
    (fun p => V.s (String.ofList p)) (parts c t.toList) fun p _ => Den_implode_run hd.toDedupDefs p
  rw [Den_def defs reg hd.pieces, form]
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, e1, e2, chars, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, Den_distl_v hd.toDedupDefs, append, List.map_map]
  have fold := (Den_insert defs reg hd.insert cutF _).trans (Den_cuts hd c t.toList)
  refine (congrArg (Option.bind · _) fold).trans ?_
  simpa only [Option.bind_some, eC hd.base] using last

end text
end Theta
end Core
