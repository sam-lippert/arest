import LambdaHost.Core.Theta
import LambdaHost.Core.SortCost
/-
A TEXT'S PIECES, AS LAMBDA/BASE TAKES THEM. text:pieces answers the runs of a text between the characters c, the empty ones
among them (Den_pieces): joined by c again they are the text (parts_join), and none of them holds c (parts_free).

It reads the characters from the first to the last, each once, and pushes each on the run that is open, so a text of n
characters takes at most 194 + 167n steps of the mu (k_pieces), and no push copies more than the builder's chunks and its
open one (Core.SortCost: pushed_cells).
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
  cut_ : defs["text:cut"]? = some L.«text:cut»
  stream : defs["theta:stream"]? = some L.«theta:stream»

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

/-- theta:stream: 20 steps and 10 for each member. -/
theorem k_stream (l : List V) : DenK defs reg (.s "theta:stream") (.q l.toArray) = some (streamV l, 20 + 10 * l.length) := by
  have fold : StepsF defs reg (.q #[.s "CONS", .n 1, .n 2]) l (.q #[]) (streamV l) (10 * l.length) := by
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      have e : DenK defs reg (.q #[.s "CONS", .n 1, .n 2]) (.q #[a, streamV l]) = some (streamV (a :: l), 10) := by
        rw [kS hd.base (reg := reg) [.n 1, .n 2] (.q #[a, streamV l])]
        simp only [seqK, kN1, kN2, Option.bind_some, Option.map_some]
        rfl
      exact (StepsF.cons ih (DenK_iff.mp e))
  have ap := DenK_iff.mpr (steps_append_phi hd.toBaseDefs (reg := reg) l)
  have go := DenK_iff.mpr (steps_insert_mk hd.insert fold)
  rw [kD hd.stream, show L.«theta:stream» = .q #[.s "COMP", form "INSERT" [.q #[.s "CONS", .n 1, .n 2]], .s "theta:append_phi"] from rfl]
  simp only [kC hd.base, Steps.compR, ap, go, Option.bind_some, Option.map_some]
  congr 2
  omega

/-- What stands before the first of some pieces joined to it. -/
def joined (r : List Char) : List (List Char) → List (List Char)
  | [] => [r]
  | p :: ps => (r ++ p) :: ps

omit hd in
theorem joined_nil (c : Char) (l : List Char) : joined [] (parts c l) = parts c l := by
  cases h : parts c l with
  | nil => exact absurd h (parts_some c l)
  | cons p ps => rfl

omit hd in
theorem parts_count (c : Char) : ∀ l : List Char, (parts c l).length ≤ l.length + 1
  | [] => by simp [parts]
  | x :: l => by
    have ih := parts_count c l
    simp only [parts]
    split
    · simp only [List.length_cons]; omega
    · split <;> simp_all <;> omega

/-- text:cut: the run that is open, closed and put after the pieces before it. -/
theorem k_cut {a P R s : V} {ps : List V} {r : List V} (hP : BuiltN P ps) (hR : BuiltN R r) :
    ∃ P', Within defs reg (.s "text:cut") (.q #[a, P, R, s]) P' (101 + r.length) ∧ BuiltN P' (ps ++ [.q r.toArray]) := by
  obtain ⟨k, hk, hk'⟩ := k_pushed hd.toDedupDefs (reg := reg) hR
  obtain ⟨P', ⟨j, hj, hj'⟩, hP'⟩ := k_push hd.toDedupDefs (reg := reg) hP (.q r.toArray)
  refine ⟨P', ⟨?_, ?_, ?_⟩, hP'⟩
  rotate_left
  · rw [kD hd.cut_, show L.«text:cut» = .q #[.s "COMP", .s "theta:push", .q #[.s "CONS", .n 2, .q #[.s "COMP", .s "theta:pushed", .n 3]]] from rfl]
    simp only [kC hd.base, kS hd.base, Steps.compR, seqK, kN2, kN3, hk, hj, Option.bind_some, Option.map_some]
    rfl
  · simp only [List.length_cons, List.length_nil]; omega

/-- The loop's test, its body, and both. -/
def moreF : V := lam% S(A("COMP"), A("not"), A("null"), N(4))
def nextF : V := lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), N(1), S(A("COMP"), N(1), N(4)))), S(A("CONS"), N(1), A("text:cut"), K(S(PHI(), PHI())), S(A("COMP"), N(2), N(4))), S(A("CONS"), N(1), N(2), S(A("COMP"), A("theta:push"), S(A("CONS"), N(3), S(A("COMP"), N(1), N(4)))), S(A("COMP"), N(2), N(4))))
def cutsF : V := .q #[.s "WHILE", moreF, nextF]

theorem k_cuts (c : Char) : ∀ (l : List Char) (P R : V) (ps : List (List Char)) (r : List Char),
    BuiltN P (ps.map run) → BuiltN R (r.map one) → ∃ P' R' ps' r',
      Within defs reg cutsF (.q #[one c, P, R, streamV (l.map one)]) (.q #[one c, P', R', .q #[]]) (5 + 139 * l.length + r.length) ∧
        BuiltN P' (ps'.map run) ∧ BuiltN R' (r'.map one) ∧ ps' ++ [r'] = ps ++ joined r (parts c l) ∧ r'.length ≤ r.length + l.length
  | [], P, R, ps, r, hP, hR => by
    refine ⟨P, R, ps, r, ⟨_, kW_stop hd.while_ (b := Mu.F) (a := 4) ?_ rfl, by simp⟩, hP, hR, by simp [parts, joined], by simp⟩
    have n := k_null hd.toDedupDefs (reg := reg) []
    have t := k_not hd.toDedupDefs (reg := reg) true
    simp only [moreF, kC hd.base, Steps.compR, kN4, streamV, List.map_nil, List.foldr_nil, Option.bind_some, Option.map_some]
    simp only [show (V.q #[]) = .q ([] : List V).toArray from rfl, n, List.isEmpty_nil, Option.bind_some, t, Option.map_some]
    rfl
  | x :: l, P, R, ps, r, hP, hR => by
    have n := k_null hd.toDedupDefs (reg := reg) [one x, streamV (l.map one)]
    have t := k_not hd.toDedupDefs (reg := reg) false
    have more : DenK defs reg moreF (.q #[one c, P, R, streamV ((x :: l).map one)]) = some (Mu.tv true, 4) := by
      simp only [moreF, kC hd.base, Steps.compR, kN4, Option.bind_some]
      simp only [show streamV ((x :: l).map one) = .q [one x, streamV (l.map one)].toArray from rfl, n, List.isEmpty_cons, Option.bind_some, t, Option.map_some]
      rfl
    have same : veq (one c) (one x) = decide (x = c) := by
      show (String.singleton c == String.singleton x) = _
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h => by simpa using (congrArg String.toList h).symm, fun h => by rw [h]⟩
    have q := k_eq hd.toDedupDefs (reg := reg) (one c) (one x)
    by_cases h : x = c
    · obtain ⟨P1, ⟨k, hk, hk'⟩, hP1⟩ := k_cut hd (reg := reg) (a := one c) (s := streamV ((x :: l).map one)) hP hR
      rw [decide_eq_true h] at same
      have next : DenK defs reg nextF (.q #[one c, P, R, streamV ((x :: l).map one)]) =
          some (.q #[one c, P1, .q #[.q #[], .q #[]], streamV (l.map one)], 34 + k) := by
        simp only [show streamV ((x :: l).map one) = .q [one x, streamV (l.map one)].toArray from rfl] at hk ⊢
        simp only [nextF, kIf hd.base, kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN1, kN2, kN4, Option.bind_some, Option.map_some,
          List.length_cons, List.length_nil]
        simp only [q, same, hk, isT_tv, ite_true, Option.bind_some, Option.map_some]
        congr 2
        omega
      obtain ⟨P', R', ps', r', ⟨j, hj, hj'⟩, h1, h2, h3, h4⟩ := k_cuts c l P1 _ (ps ++ [r]) [] (by rw [List.map_append]; exact hP1) builtN_empty
      refine ⟨P', R', ps', r', ⟨_, kW_step hd.while_ more rfl next hj, ?_⟩, h1, h2, ?_, ?_⟩
      · simp only [List.length_cons, List.length_map, List.length_nil] at hk' hj' ⊢; omega
      · rw [h3, joined_nil, parts, ite_eq_left h]; simp [joined]
      · simp only [List.length_cons, List.length_nil] at h4 ⊢; omega
    · obtain ⟨R1, ⟨k, hk, hk'⟩, hR1⟩ := k_push hd.toDedupDefs (reg := reg) hR (one x)
      rw [decide_eq_false h] at same
      have next : DenK defs reg nextF (.q #[one c, P, R, streamV ((x :: l).map one)]) =
          some (.q #[one c, P, R1, streamV (l.map one)], 43 + k) := by
        simp only [show streamV ((x :: l).map one) = .q [one x, streamV (l.map one)].toArray from rfl]
        simp only [nextF, kIf hd.base, kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN1, kN2, kN3, kN4, Option.bind_some, Option.map_some,
          List.length_cons, List.length_nil]
        simp only [q, same, hk, isT_tv, Bool.false_eq_true, ite_false, Option.bind_some, Option.map_some]
        congr 2
        omega
      obtain ⟨P', R', ps', r', ⟨j, hj, hj'⟩, h1, h2, h3, h4⟩ := k_cuts c l P R1 ps (r ++ [x]) hP (by rw [List.map_append]; exact hR1)
      refine ⟨P', R', ps', r', ⟨_, kW_step hd.while_ more rfl next hj, ?_⟩, h1, h2, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, List.length_nil] at hj' ⊢; omega
      · rw [h3, parts, ite_eq_right h]
        cases e : parts c l with
        | nil => exact absurd e (parts_some c l)
        | cons p qs => simp [joined]
      · simp only [List.length_cons, List.length_append, List.length_nil] at h4 ⊢; omega

/-- A run as the text it says. -/
theorem k_said (p : List Char) : DenK defs reg (lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), A("id")))) (run p) =
    some (.s (String.ofList p), 16) := by
  have a := kS hd.base (reg := reg) [lam% K(A("")), .s "id"] (run p)
  simp only [seqK, kK hd.base, kId hd.base, Option.bind_some, Option.map_some, List.length_cons, List.length_nil] at a
  have d : DenK defs reg (.s "implode") (.q #[.s "", run p]) = some (.s (String.ofList p), 1) := by
    have d := Den_implode_run hd.toDedupDefs (reg := reg) p
    simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.map_some] at d
    rw [kP hd.implode (by decide)]
    exact congrArg (Option.map (·, 1)) d
  simp only [kC hd.base, Steps.compR, a, d, Option.bind_some, Option.map_some]

/-- text:pieces: what it answers, and that the steps to it grow with the text's length. -/
theorem k_pieces (c : Char) (t : String) :
    Within defs reg (.s "text:pieces") (.q #[one c, .s t]) (.q ((parts c t.toList).map fun p => V.s (String.ofList p)).toArray) (194 + 167 * t.length) := by
  have e1 : DenK defs reg (.n 1) (.q #[one c, .s t]) = some (one c, 1) := kN1 _ _
  have e2 : DenK defs reg (.n 2) (.q #[one c, .s t]) = some (.s t, 1) := kN2 _ _ _
  have chars : DenK defs reg (.s "chars") (.s t) = some (.q (t.toList.map one).toArray, 1) := by
    have d : Den defs reg (.s "chars") (.s t) = _ := Den_chars_obj hd.toBaseDefs (reg := reg) t
    rw [toV_q, List.map_map] at d
    rw [kP hd.chars (by decide), d]; rfl
  have str := k_stream hd (reg := reg) (t.toList.map one)
  obtain ⟨P, R, ps, r, ⟨k, hk, hk'⟩, hP, hR, all, len⟩ := k_cuts hd (reg := reg) c t.toList _ _ [] [] builtN_empty builtN_empty
  obtain ⟨Q, ⟨j, hj, hj'⟩, hQ⟩ := k_cut hd (reg := reg) (a := one c) (s := .q #[]) hP hR
  obtain ⟨i, hi, hi'⟩ := k_pushed hd.toDedupDefs (reg := reg) hQ
  rw [joined_nil, List.nil_append] at all
  rw [show ps.map run ++ [V.q (r.map one).toArray] = (parts c t.toList).map run by rw [← all, List.map_append]; rfl] at hi hi'
  have each : seqK (DenK defs reg (lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), A("id")))))
      ((parts c t.toList).map run) = some ((parts c t.toList).map fun p => V.s (String.ofList p), 16 * (parts c t.toList).length) := by
    rw [seqK_map]
    exact seqK_const _ _ 16 _ fun p _ => k_said hd p
  have n := parts_count c t.toList
  refine ⟨47 + 10 * t.toList.length + k + j + i + 16 * (parts c t.toList).length, ?_, ?_⟩
  · rw [kD hd.pieces, show L.«text:pieces» = .q #[.s "COMP", .q #[.s "ALPHA", lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), A("id")))], .s "theta:pushed", .s "text:cut", cutsF,
      lam% S(A("CONS"), N(1), K(S(PHI(), PHI())), K(S(PHI(), PHI())), S(A("COMP"), A("theta:stream"), A("chars"), N(2)))] from rfl]
    simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, e1, e2, chars, str, hk, hj, hi, kA hd.base, each, Option.bind_some, Option.map_some,
      List.length_map, List.length_cons, List.length_nil]
    congr 2
    omega
  · simp only [List.length_map, List.length_cons, List.length_nil] at hk' hj' hi' len ⊢
    have : t.toList.length = t.length := String.length_toList
    omega

theorem Den_pieces (c : Char) (t : String) :
    Den defs reg (.s "text:pieces") (.q #[one c, .s t]) =
      some (.q ((parts c t.toList).map fun p => V.s (String.ofList p)).toArray) := (k_pieces hd c t).den

end text
end Theta
end Core
