import LambdaHost.Core.CharForms
import LambdaHost.Core.DedupSort
/-
WHETHER A VALUE IS OF A DATA TYPE IS A FORM. What a shape says of a text (DataTypes.Shape.says) is a form over the text's
characters (Shape.form, evF_form), built of primitives alone, so it answers for every text. A cut is a fold of the
characters from the right: what stands before the first separator, what follows it, and all that was read (cutF).
-/
namespace Core.DataTypes
open Compare

/-- A text's characters as the core reads them. -/
def chars (t : List Char) : Obj := .q (t.map chObj)

theorem chObj_inj {c d : Char} (h : chObj c = chObj d) : c = d := singleton_inj (Obj.a.inj h)

theorem beq_chars (s t : List Char) : Obj.beq (chars s) (chars t) = (s == t) := by
  rw [Bool.eq_iff_iff, DS.beq_iff, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  exact (List.map_inj_right fun _ _ => chObj_inj).mp (Obj.q.inj h)

/-- Whether an object is one of some. -/
def oneOf (os : List Obj) : Form := .comp (.prim "member") (.pair (.prim "id") (.const (.q os)))

theorem evF_oneOf (os : List Obj) (x : Obj) : evF (oneOf os) x = some (tv (os.any (Obj.beq x))) := by
  rw [oneOf, evF_comp, evF_pair, evF_prim, prim_id]
  rfl

/-- Whether a character is one of some. -/
def isOne (cs : List Char) : Form := oneOf (cs.map chObj)

theorem evF_isOne (cs : List Char) (c : Char) : evF (isOne cs) (chObj c) = some (tv (cs.contains c)) := by
  rw [isOne, evF_oneOf, List.any_map]
  congr 2
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨d, hd, e⟩
    exact chObj_inj ((DS.beq_iff _ _).mp e) ▸ hd
  · exact fun h => ⟨c, h, (DS.beq_iff _ _).mpr rfl⟩

/-- The digits. -/
def tens : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

theorem tens_contains (c : Char) : tens.contains c = c.isDigit := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    simp only [tens, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h
    rcases isDigit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Whether each character is a digit: none is left that is not. -/
def digitsF : Form := .comp (.prim "null") (.filter (.comp (.prim "not") (isOne tens)))

theorem evF_digitsF (t : List Char) : evF digitsF (chars t) = some (tv (t.all Char.isDigit)) := by
  have one : ∀ c, evF (.comp (.prim "not") (isOne tens)) (chObj c) = some (tv (!c.isDigit)) := by
    intro c
    rw [evF_comp, evF_isOne, tens_contains]
    cases c.isDigit <;> rfl
  rw [digitsF, evF_comp, chars, evF_filter _ _ (by
    intro y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    rw [one]; rfl), Option.bind_some, evF_prim, prim_null, List.filter_map]
  congr 2
  rw [List.isEmpty_map, Bool.eq_iff_iff, List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true]
  refine forall_congr' fun c => forall_congr' fun _ => ?_
  simp only [Function.comp_apply, one]
  cases c.isDigit <;> simp [tv, T, F, holds]

/-! ### A cut -/

/-- What the fold holds of a text: what stands before the first separator, what follows it, in a sequence of its own, and
the text. -/
def held (cs t : List Char) : Obj :=
  .q [chars (cutAt cs t).1, .q ((cutAt cs t).2.toList.map chars), chars t]

/-- One character further to the left. -/
def cutStep (cs : List Char) : Form :=
  .cond (.comp (isOne cs) (.sel 1))
    (listF [.const (.q []), listF [.comp (.sel 3) (.sel 2)], .comp (.prim "apndl") (.pair (.sel 1) (.comp (.sel 3) (.sel 2)))])
    (listF [.comp (.prim "apndl") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))), .comp (.sel 2) (.sel 2),
      .comp (.prim "apndl") (.pair (.sel 1) (.comp (.sel 3) (.sel 2)))])

theorem evF_cutStep (cs t : List Char) (c : Char) :
    evF (cutStep cs) (.q [chObj c, held cs t]) = some (held cs (c :: t)) := by
  have h : evF (.comp (isOne cs) (.sel 1)) (.q [chObj c, held cs t]) = some (tv (cs.contains c)) := evF_isOne cs c
  rw [cutStep, evF_cond_tv h]
  have e1 : evF (.sel 1) (.q [chObj c, held cs t]) = some (chObj c) := rfl
  have b : evF (.comp (.sel 1) (.sel 2)) (.q [chObj c, held cs t]) = some (chars (cutAt cs t).1) := rfl
  have a : evF (.comp (.sel 2) (.sel 2)) (.q [chObj c, held cs t]) = some (.q ((cutAt cs t).2.toList.map chars)) := rfl
  have w : evF (.comp (.sel 3) (.sel 2)) (.q [chObj c, held cs t]) = some (chars t) := rfl
  have all : evF (.comp (.prim "apndl") (.pair (.sel 1) (.comp (.sel 3) (.sel 2)))) (.q [chObj c, held cs t]) =
      some (chars (c :: t)) := by
    rw [evF_comp, evF_pair, e1, w, Option.bind_some, Option.bind_some, Option.bind_some, evF_prim, chars, prim_apndl]; rfl
  have pre : evF (.comp (.prim "apndl") (.pair (.sel 1) (.comp (.sel 1) (.sel 2)))) (.q [chObj c, held cs t]) =
      some (chars (c :: (cutAt cs t).1)) := by
    rw [evF_comp, evF_pair, e1, b, Option.bind_some, Option.bind_some, Option.bind_some, evF_prim, chars, prim_apndl]; rfl
  have single : evF (listF [.comp (.sel 3) (.sel 2)]) (.q [chObj c, held cs t]) = some (.q [chars t]) := by
    rw [evF_listF]; simp only [List.mapM_cons, List.mapM_nil, w]; rfl
  cases hc : cs.contains c with
  | true =>
    rw [ite_eq_left rfl, evF_listF]
    simp only [List.mapM_cons, List.mapM_nil, evF_const, single, all]
    simp only [held, cutAt, hc]
    rfl
  | false =>
    rw [ite_eq_right (by decide), evF_listF]
    simp only [List.mapM_cons, List.mapM_nil, pre, a, all]
    simp only [held, cutAt, hc]
    rfl

/-- A text cut at the first of some characters. -/
def cutF (cs : List Char) : Form :=
  .comp (.insert (cutStep cs)) (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [.q [.q [], .q [], .q []]]))))

theorem insO_cons (g : Obj → Option Obj) (x : Obj) : ∀ l : List Obj, l ≠ [] →
    insO g (x :: l) = (insO g l).bind fun acc => g (.q [x, acc])
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem insO_cut (cs : List Char) : ∀ t : List Char,
    insO (evF (cutStep cs)) (t.map chObj ++ [held cs []]) = some (held cs t)
  | [] => rfl
  | c :: t => by
    rw [List.map_cons, List.cons_append, insO_cons _ _ _ (by simp), insO_cut cs t, Option.bind_some, evF_cutStep]

theorem evF_cutF (cs t : List Char) : evF (cutF cs) (chars t) = some (held cs t) := by
  have h : evF (.comp (.prim "concat") (.pair (.prim "id") (.const (.q [.q [.q [], .q [], .q []]])))) (chars t) =
      some (.q (t.map chObj ++ [held cs []])) := by
    rw [evF_comp, evF_pair, evF_prim, prim_id, evF_const, Option.bind_some, Option.bind_some, Option.bind_some, evF_prim]
    have := prim_concat [t.map chObj, [held cs []]]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at this
    exact this
  rw [cutF, evF_comp, h]
  exact insO_cut cs t

/-! ### A shape -/

/-- Whether nothing was cut off. -/
def uncutF : Form := .comp (.prim "null") (.sel 2)

theorem evF_uncutF (cs t : List Char) : evF uncutF (held cs t) = some (tv (cutAt cs t).2.isNone) := by
  have : evF uncutF (held cs t) = prim "null" (.q ((cutAt cs t).2.toList.map chars)) := rfl
  rw [this, prim_null]
  cases (cutAt cs t).2 <;> rfl

/-- What a shape says, as a form over a text's characters. -/
def Shape.form : Shape → Form
  | .digits n => .cond (.prim "null") (.const F)
      (if n = 0 then digitsF else .cond digitsF (eqF (.prim "length") (.const (.n n))) (.const F))
  | .among ts => oneOf (ts.map chars)
  | .signed cs s => .comp s.form (.cond (.prim "null") (.prim "id") (.cond (.comp (isOne cs) (.sel 1)) (.prim "tl") (.prim "id")))
  | .cut cs a b => .comp (.cond uncutF (.const F) (.cond (.comp a.form (.sel 1)) (.comp b.form (.comp (.sel 1) (.sel 2))) (.const F))) (cutF cs)
  | .maybe cs a b => .comp (.cond (.comp a.form (.sel 1)) (.cond uncutF (.const T) (.comp b.form (.comp (.sel 1) (.sel 2)))) (.const F)) (cutF cs)
  | .either a b => .cond a.form (.const T) b.form

theorem evF_null_chars (t : List Char) : evF (.prim "null") (chars t) = some (tv t.isEmpty) := by
  rw [evF_prim, chars, prim_null, List.isEmpty_map]

/-- **A shape's form answers what it says**, of every text. -/
theorem evF_form : ∀ (s : Shape) (t : List Char), evF s.form (chars t) = some (tv (s.says t))
  | .digits n, t => by
    rw [Shape.form, evF_cond_tv (evF_null_chars t), Shape.says]
    cases t.isEmpty with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      by_cases hn : n = 0
      · subst hn; simp [evF_digitsF]
      · rw [ite_eq_right hn, evF_cond_tv (evF_digitsF t)]
        have l : evF (eqF (.prim "length") (.const (.n n))) (chars t) = some (tv (t.length == n)) := by
          have hl : evF (.prim "length") (chars t) = some (.n t.length) := by
            rw [evF_prim, chars]; simp [prim]
          rw [evF_eqF hl (evF_const _ _)]; rfl
        have hz : (n == 0) = false := by simpa using hn
        rw [l, hz]
        cases t.all Char.isDigit <;> simp [evF_const, tv]
  | .among ts, t => by
    rw [Shape.form, evF_oneOf, Shape.says, List.any_map]
    congr 2
    rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨s, hs, e⟩
      have e : Obj.beq (chars t) (chars s) = true := e
      rw [beq_chars, beq_iff_eq] at e
      exact e ▸ hs
    · intro h
      exact ⟨t, h, by show Obj.beq (chars t) (chars t) = true; rw [beq_chars]; simp⟩
  | .signed cs s, t => by
    have h : evF (.cond (.prim "null") (.prim "id") (.cond (.comp (isOne cs) (.sel 1)) (.prim "tl") (.prim "id"))) (chars t) =
        some (chars (unsigned cs t)) := by
      rw [evF_cond_tv (evF_null_chars t)]
      cases t with
      | nil => simp [evF_prim, prim_id, unsigned]
      | cons c t =>
        have i : evF (.comp (isOne cs) (.sel 1)) (chars (c :: t)) = some (tv (cs.contains c)) := evF_isOne cs c
        rw [List.isEmpty_cons, ite_eq_right (by decide), evF_cond_tv i, unsigned]
        cases cs.contains c
        · simp [evF_prim, prim_id]
        · simp [evF_prim, chars, prim_tl]
    rw [Shape.form, evF_comp, h, Option.bind_some, evF_form s, Shape.says]
  | .cut cs a b, t => by
    have ha : evF (.comp a.form (.sel 1)) (held cs t) = some (tv (a.says (cutAt cs t).1)) := evF_form a _
    have hb : ∀ r, (cutAt cs t).2 = some r → evF (.comp b.form (.comp (.sel 1) (.sel 2))) (held cs t) = some (tv (b.says r)) := by
      intro r hr
      have : evF (.comp (.sel 1) (.sel 2)) (held cs t) = some (chars r) := by rw [held, hr]; rfl
      rw [evF_comp, this]; exact evF_form b r
    rw [Shape.form, evF_comp, evF_cutF, Option.bind_some, evF_cond_tv (evF_uncutF cs t), Shape.says]
    cases hr : (cutAt cs t).2 with
    | none => simp [evF_const, tv]
    | some r =>
      rw [Option.isNone_some, ite_eq_right (by decide), evF_cond_tv ha, hb r hr]
      cases a.says (cutAt cs t).1 <;> simp [evF_const, tv]
  | .maybe cs a b, t => by
    have ha : evF (.comp a.form (.sel 1)) (held cs t) = some (tv (a.says (cutAt cs t).1)) := evF_form a _
    have hb : ∀ r, (cutAt cs t).2 = some r → evF (.comp b.form (.comp (.sel 1) (.sel 2))) (held cs t) = some (tv (b.says r)) := by
      intro r hr
      have : evF (.comp (.sel 1) (.sel 2)) (held cs t) = some (chars r) := by rw [held, hr]; rfl
      rw [evF_comp, this]; exact evF_form b r
    rw [Shape.form, evF_comp, evF_cutF, Option.bind_some, evF_cond_tv ha, Shape.says, evF_cond_tv (evF_uncutF cs t)]
    cases hr : (cutAt cs t).2 with
    | none => cases a.says (cutAt cs t).1 <;> simp [evF_const, tv]
    | some r =>
      rw [Option.isNone_some, ite_eq_right (by decide : ¬ (false = true)), hb r hr]
      cases a.says (cutAt cs t).1 <;> simp [evF_const, tv]
  | .either a b, t => by
    rw [Shape.form, evF_cond_tv (evF_form a t), evF_form b t, Shape.says]
    cases a.says t <;> simp [evF_const, tv]

/-! ### A data type -/

/-- Whether a value is a constant of a data type, as a form over the value. -/
def typeF (t : String) : Form := match shapeOf t with
  | some s => .comp s.form (.prim "chars")
  | none => .const T

theorem evF_shape (s : Shape) (x : String) : evF (.comp s.form (.prim "chars")) (.a x) = some (tv (s.says x.toList)) := by
  rw [evF_comp, evF_prim, prim_chars]
  exact evF_form s x.toList

/-- **Whether a value is of a data type is a form**: it answers ofType of every value. -/
theorem evF_typeF (t x : String) : evF (typeF t) (.a x) = some (tv (ofType t x)) := by
  unfold typeF ofType
  cases shapeOf t with
  | none => rfl
  | some s => exact evF_shape s x

/-- The same over a pair of a value and the name of the data type. -/
def typesF : List (List String × Shape) → Form
  | [] => .const T
  | (ts, s) :: l => .cond (.comp (oneOf (ts.map .a)) (.sel 2)) (.comp (.comp s.form (.prim "chars")) (.sel 1)) (typesF l)

theorem evF_typesF (x t : String) : ∀ l, evF (typesF l) (.q [.a x, .a t]) =
    some (tv (match shapeIn t l with | some s => s.says x.toList | none => true))
  | [] => rfl
  | (ts, s) :: l => by
    have h : evF (.comp (oneOf (ts.map .a)) (.sel 2)) (.q [.a x, .a t]) = some (tv (ts.contains t)) := by
      show evF (oneOf (ts.map .a)) (.a t) = _
      rw [evF_oneOf, List.any_map]
      congr 2
      rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
      constructor
      · rintro ⟨u, hu, e⟩
        have := (DS.beq_iff _ _).mp e
        exact Obj.a.inj this ▸ hu
      · exact fun h => ⟨t, h, (DS.beq_iff _ _).mpr rfl⟩
    rw [typesF, evF_cond_tv h, shapeIn]
    cases ts.contains t with
    | true => exact evF_shape s x
    | false => simpa using evF_typesF x t l
end Core.DataTypes
