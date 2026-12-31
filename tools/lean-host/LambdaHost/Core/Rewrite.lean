import LambdaHost.Core.DedupRuns
/-
THE ALGEBRA OF PROGRAMS, AS LAMBDA/BASE REWRITES BY IT (Backus 12.4). rewrite:step takes a function as an object and
rewrites it by laws that LambdaHost.Algebra proves: i∘[f1, ..., fn] to fi (law_I5_le), αf∘αg to α(f∘g) (law_III4), a
composition within a composition to one (Den_comp_append), and id left out of one (law_III2); rewrite:normalize repeats
it until nothing changes. What either answers of a function answers wherever that function does, and the same
(step_below, normalize_below). The laws hold of parts, so this rests on the forms keeping the order of definedness: a
part that answers more makes a whole that answers no less (comp_below, cons_below, and so on).

i∘[f1, ..., fn] ≡ fi fails where some fj does and fi does not (law_I5), so the two are ordered and not equal.
-/

DEFS_OF("../../../../lambda/base", "rewrite:is_comp", "rewrite:is_cons", "rewrite:is_alpha2", "rewrite:splice",
  "rewrite:drop_id", "rewrite:index", "rewrite:pick", "rewrite:cancel", "rewrite:scan", "rewrite:rebuild",
  "rewrite:step", "rewrite:normalize");

namespace Core
namespace Rewriting
open Mu Algebra

/-- The rewriting definitions as lambda/base writes them, with what they apply. -/
structure RewriteDefs (defs : Defs) : Prop extends DedupDefs defs where
  is_comp : defs["rewrite:is_comp"]? = some L.«rewrite:is_comp»
  is_cons : defs["rewrite:is_cons"]? = some L.«rewrite:is_cons»
  is_alpha2 : defs["rewrite:is_alpha2"]? = some L.«rewrite:is_alpha2»
  splice : defs["rewrite:splice"]? = some L.«rewrite:splice»
  drop_id : defs["rewrite:drop_id"]? = some L.«rewrite:drop_id»
  index : defs["rewrite:index"]? = some L.«rewrite:index»
  pick : defs["rewrite:pick"]? = some L.«rewrite:pick»
  cancel : defs["rewrite:cancel"]? = some L.«rewrite:cancel»
  scan : defs["rewrite:scan"]? = some L.«rewrite:scan»
  rebuild : defs["rewrite:rebuild"]? = some L.«rewrite:rebuild»
  step : defs["rewrite:step"]? = some L.«rewrite:step»
  normalize : defs["rewrite:normalize"]? = some L.«rewrite:normalize»

/-! ## The forms keep the order of definedness -/

section order
variable {defs : Defs} {reg : Reg}

theorem Below.refl (f : V) : Below defs reg f f := fun _ => Le.refl _
theorem Below.trans {f g h : V} (h₁ : Below defs reg f g) (h₂ : Below defs reg g h) : Below defs reg f h :=
  fun x => (h₁ x).trans (h₂ x)

/-- One list's members each below the other's at the same place. -/
inductive Belows (defs : Defs) (reg : Reg) : List V → List V → Prop
  | nil : Belows defs reg [] []
  | cons {f g : V} {fs gs : List V} : Below defs reg f g → Belows defs reg fs gs → Belows defs reg (f :: fs) (g :: gs)

theorem compL_belows {fs gs : List V} (h : Belows defs reg fs gs) :
    ∀ x, Le (compL (Den defs reg) fs x) (compL (Den defs reg) gs x) := by
  induction h with
  | nil => exact fun x => Le.refl _
  | cons hf _ ih =>
    intro x v hv
    simp only [compL, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨y, hy, hv⟩ := hv
    exact ⟨y, ih x y hy, hf y v hv⟩

theorem mapM_belows {fs gs : List V} (h : Belows defs reg fs gs) (x : V) :
    Le (fs.mapM fun f => Den defs reg f x) (gs.mapM fun f => Den defs reg f x) := by
  induction h with
  | nil => exact Le.refl _
  | cons hf _ ih =>
    intro v hv
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨y, hy, ys, hys, hv⟩ := hv
    exact ⟨y, hf x y hy, ys, ih ys hys, hv⟩

variable (hb : Base defs)
include hb

theorem comp_below {fs gs : List V} (h : Belows defs reg fs gs) :
    Below defs reg (form "COMP" fs) (form "COMP" gs) := by
  intro x
  rw [Den_comp _ _ hb.comp, Den_comp _ _ hb.comp]
  exact compL_belows h x

theorem cons_below {fs gs : List V} (h : Belows defs reg fs gs) :
    Below defs reg (form "CONS" fs) (form "CONS" gs) := by
  intro x v hv
  rw [Den_cons reg hb] at hv ⊢
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact Option.map_eq_some_iff.mpr ⟨l, mapM_belows h x l hl, rfl⟩

theorem alpha_below {f g : V} (h : Below defs reg f g) : Below defs reg (form "ALPHA" [f]) (form "ALPHA" [g]) := by
  intro x v hv
  cases x with
  | q xs =>
    rw [Den_alpha _ _ hb.alpha] at hv ⊢
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hv
    refine Option.map_eq_some_iff.mpr ⟨l, ?_, rfl⟩
    clear hv
    generalize xs.toList = zs at hl ⊢
    induction zs generalizing l with
    | nil => exact hl
    | cons z zs ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl ⊢
      obtain ⟨y, hy, ys, hys, hl⟩ := hl
      exact ⟨y, h z y hy, ys, ih _ hys, hl⟩
  | s a => rw [Den_alpha_atom _ _ hb.alpha _ _ (by intro _ h; cases h)] at hv; exact nomatch hv
  | n a => rw [Den_alpha_atom _ _ hb.alpha _ _ (by intro _ h; cases h)] at hv; exact nomatch hv

theorem cond_below {p f g p' f' g' : V} (hp : Below defs reg p p') (hf : Below defs reg f f')
    (hg : Below defs reg g g') : Below defs reg (form "COND" [p, f, g]) (form "COND" [p', f', g']) := by
  intro x v hv
  rw [Den_cond _ _ hb.cond] at hv ⊢
  obtain ⟨b, hbv, hv⟩ := Option.bind_eq_some_iff.mp hv
  refine Option.bind_eq_some_iff.mpr ⟨b, hp x b hbv, ?_⟩
  split at hv
  · rename_i ht; rw [ite_eq_left ht]; exact hf x v hv
  · rename_i ht; rw [ite_eq_right ht]; exact hg x v hv

omit hb in
theorem while_below (hw : defs["WHILE"]? = none) {p f p' f' : V} (hp : Below defs reg p p') (hf : Below defs reg f f') :
    Below defs reg (form "WHILE" [p, f]) (form "WHILE" [p', f']) := by
  intro x v hv
  obtain ⟨n, hn⟩ := (Den_eq_some defs reg).mp hv
  cases n with
  | zero => exact nomatch hn
  | succ n =>
    rw [den_while defs reg hw] at hn
    have run : ∀ k x, itO (den defs reg n) p f k x = some v → Den defs reg (form "WHILE" [p', f']) x = some v := by
      intro k
      induction k with
      | zero => intro x h; exact nomatch h
      | succ k ih =>
        intro x h
        simp only [itO, Option.bind_eq_some_iff] at h
        obtain ⟨b, hb, h⟩ := h
        rw [Den_while defs reg hw, hp x b (den_le_Den defs reg n p x b hb), Option.bind_some]
        split at h
        · rename_i ht
          obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
          rw [ite_eq_left ht, hf x y (den_le_Den defs reg n f x y hy), Option.bind_some]
          exact ih y h
        · rename_i ht
          rw [ite_eq_right ht]; exact h
    exact run n x hn

omit hb in
theorem insert_below (hi : defs["INSERT"]? = none) {f g : V} (h : Below defs reg f g) :
    Below defs reg (form "INSERT" [f]) (form "INSERT" [g]) := by
  intro x v hv
  cases x with
  | q xs =>
    obtain ⟨l⟩ := xs
    rw [Den_insert _ _ hi] at hv ⊢
    have run : ∀ (l : List V) v, insL (Den defs reg) f l = some v → insL (Den defs reg) g l = some v := by
      intro l
      induction l with
      | nil => intro v h'; exact nomatch h'
      | cons a l ih =>
        intro v h'
        cases l with
        | nil => exact h'
        | cons b l =>
          simp only [insL, Option.bind_eq_some_iff] at h' ⊢
          obtain ⟨acc, ha, h'⟩ := h'
          exact ⟨acc, ih acc ha, h _ v h'⟩
    exact run l v hv
  | s a =>
    obtain ⟨n, hn⟩ := (Den_eq_some defs reg).mp hv
    cases n with
    | zero => exact nomatch hn
    | succ n =>
      exfalso
      simp [den, evE, ev, not_contains hi] at hn
      exact nomatch hn
  | n a =>
    obtain ⟨n, hn⟩ := (Den_eq_some defs reg).mp hv
    cases n with
    | zero => exact nomatch hn
    | succ n =>
      exfalso
      simp [den, evE, ev, not_contains hi] at hn
      exact nomatch hn

end order

/-! ## The definitions, each as what it answers -/

/-- What follows a form's name, where the object is the form of that name. -/
def parts (h : String) : V → Option (List V)
  | .q ⟨y :: r⟩ => if veq y (.s h) then some r else none
  | _ => none

theorem parts_some {h : String} {v : V} {r : List V} (e : parts h v = some r) : v = form h r := by
  unfold parts at e
  split at e
  · rename_i y r'
    split at e
    · rename_i hy
      rw [(veq_iff _ _).mp hy, Option.some.inj e]
    · exact nomatch e
  · exact nomatch e

section defs
variable {defs : Defs} {reg : Reg} (hd : RewriteDefs defs)
include hd

theorem Den_gt_n (a b : Int) : Den defs reg (.s "gt") (.q #[.n a, .n b]) = some (Mu.tv (decide (b < a))) := by
  rw [eP hd.gt (by decide)]
  have h : (compare a b == .gt) = decide (b < a) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact Int.compare_eq_gt
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms, h]

/-- A test of an object's form: no atom and not empty, and what follows. -/
theorem Den_formed (t v : V) : Den defs reg (.q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"],
      .q #[.s "COND", .s "null", .q #[.s "CONST", .s "F"], t]]) v =
    match v with
    | .q ⟨y :: r⟩ => Den defs reg t (.q ⟨y :: r⟩)
    | _ => some (Mu.tv false) := by
  rw [eIf hd.base, Den_atom hd.toDedupDefs]
  cases v with
  | s a => simp [isAtomV, isT_tv, eK hd.base]; rfl
  | n a => simp [isAtomV, isT_tv, eK hd.base]; rfl
  | q xs =>
    obtain ⟨l⟩ := xs
    simp only [isAtomV, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false]
    rw [eIf hd.base, Den_null_v hd.toDedupDefs]
    cases l with
    | nil => simp [isT_tv, eK hd.base]; rfl
    | cons y r => simp [isT_tv]

theorem Den_is_comp (v : V) : Den defs reg (.s "rewrite:is_comp") v = some (Mu.tv (parts "COMP" v).isSome) := by
  rw [Den_def defs reg hd.is_comp]
  simp only [L.«rewrite:is_comp», Den_formed hd]
  split
  · rename_i y r
    simp [eC hd.base, eS hd.base, eK hd.base, compL, eN1, Den_eq_v hd.toDedupDefs, parts]
    split <;> simp_all
  · simp_all [parts]

theorem Den_is_cons (v : V) : Den defs reg (.s "rewrite:is_cons") v = some (Mu.tv (parts "CONS" v).isSome) := by
  rw [Den_def defs reg hd.is_cons]
  simp only [L.«rewrite:is_cons», Den_formed hd]
  split
  · rename_i y r
    simp [eC hd.base, eS hd.base, eK hd.base, compL, eN1, Den_eq_v hd.toDedupDefs, parts]
    split <;> simp_all
  · simp_all [parts]

/-- A test of an object's form and of its length, k in all. -/
theorem Den_form_of (h : String) (k : Nat) (v : V) : Den defs reg (.q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"],
      .q #[.s "COND", .s "null", .q #[.s "CONST", .s "F"], .q #[.s "COMP", .s "and", .q #[.s "CONS",
        .q #[.s "COMP", .s "eq", .q #[.s "CONS", .n 1, .q #[.s "CONST", .s h]]],
        .q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "length", .q #[.s "CONST", .n k]]]]]]]) v =
    some (Mu.tv ((parts h v).any fun r => r.length + 1 == k)) := by
  rw [Den_formed hd]
  split
  · rename_i y r
    have hl : veq (.n ((r.length + 1 : Nat) : Int)) (.n (k : Int)) = (r.length + 1 == k) := by
      rw [Bool.eq_iff_iff, veq_iff]; simp; omega
    have := Den_length_v (reg := reg) hd.toDedupDefs (y :: r)
    simp only [List.length_cons] at this
    simp [eC hd.base, eS hd.base, eK hd.base, compL, eN1, Den_eq_v hd.toDedupDefs, parts, this,
      Den_and_v hd.toDedupDefs]
    split <;> simp_all
  · simp_all [parts]

theorem Den_is_alpha2 (v : V) : Den defs reg (.s "rewrite:is_alpha2") v =
    some (Mu.tv ((parts "ALPHA" v).any fun r => r.length + 1 == 2)) := by
  rw [Den_def defs reg hd.is_alpha2]
  exact Den_form_of hd "ALPHA" 2 v

/-- The members of a composition, those of a composition among them in its place. -/
def splice (l : List V) : List V := l.flatMap fun x => (parts "COMP" x).getD [x]

theorem splice_loop (body : V)
    (step : ∀ (acc : List V) (x : V) (l : List V), Den defs reg body (.q #[.q acc.toArray, .q (x :: l).toArray]) =
      some (.q #[.q (acc ++ (parts "COMP" x).getD [x]).toArray, .q l.toArray])) :
    ∀ (l acc : List V), Den defs reg (.q #[.s "WHILE", .q #[.s "COMP", .s "not", .s "null", .n 2], body])
      (.q #[.q acc.toArray, .q l.toArray]) = some (.q #[.q (acc ++ splice l).toArray, .q #[]]) := by
  intro l
  induction l with
  | nil => intro acc; rw [eW hd.while_]; simp [eC hd.base, compL, eN2, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, isT_tv, splice]
  | cons x l ih =>
    intro acc
    rw [eW hd.while_]
    simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN2, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs,
      isT_tv, List.isEmpty_cons, Bool.not_false, ite_true, step, ih]
    simp [splice]

theorem Den_splice (l : List V) : Den defs reg (.s "rewrite:splice") (.q l.toArray) = some (.q (splice l).toArray) := by
  rw [Den_def defs reg hd.splice]
  simp only [L.«rewrite:splice», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, eId hd.base,
    List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some]
  rw [splice_loop hd _ (by
    intro acc x l
    simp only [eS hd.base, List.mapM_cons, List.mapM_nil, eIf hd.base, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some,
      eN1, eN2, Den_is_comp hd, isT_tv]
    cases h : parts "COMP" x with
    | none => simp [Den_apndr' hd.toDedupDefs, Den_tl_v hd.toDedupDefs]
    | some r =>
      have := parts_some h
      subst this
      have ht : Den defs reg (.s "tl") (form "COMP" r) = some (.q r.toArray) := Den_tl_v hd.toDedupDefs _ r
      simp [ht, Den_cat_v hd.toDedupDefs, Den_tl_v hd.toDedupDefs]) l []]
  simp [eN1]

/-- A composition's members but for id. -/
def dropId (l : List V) : List V := l.filter fun x => !veq x (.s "id")

theorem Den_drop_id (l : List V) :
    Den defs reg (.s "rewrite:drop_id") (.q l.toArray) = some (.q (dropId l).toArray) := by
  rw [Den_def defs reg hd.drop_id]
  simp only [L.«rewrite:drop_id», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, eId hd.base,
    List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some]
  have loop : ∀ (l acc : List V), Den defs reg (.q #[.s "WHILE", .q #[.s "COMP", .s "not", .s "null", .n 2],
      .q #[.s "CONS", .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 2],
        .q #[.s "CONST", .s "id"]]], .n 1, .q #[.s "COMP", .s "apndr", .q #[.s "CONS", .n 1, .q #[.s "COMP", .n 1, .n 2]]]],
        .q #[.s "COMP", .s "tl", .n 2]]]) (.q #[.q acc.toArray, .q l.toArray]) =
      some (.q #[.q (acc ++ dropId l).toArray, .q #[]]) := by
    intro l
    induction l with
    | nil =>
      intro acc; rw [eW hd.while_]
      simp [eC hd.base, compL, eN2, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, isT_tv, dropId]
    | cons x l ih =>
      intro acc
      rw [eW hd.while_]
      simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN1, eN2, Den_null_v hd.toDedupDefs,
        Den_not_v hd.toDedupDefs, isT_tv, List.isEmpty_cons, Bool.not_false, ite_true, eS hd.base, eK hd.base, eIf hd.base,
        List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some, Den_eq_v hd.toDedupDefs, Den_apndr' hd.toDedupDefs,
        Den_tl_v hd.toDedupDefs]
      cases hx : veq x (.s "id") <;> simp [ih, dropId, hx]
  rw [show (V.q #[]) = V.q ([] : List V).toArray from rfl, loop l []]
  simp [eN1]

theorem Den_plus_eq {a b : Int} {v : V} (h : Den defs reg (.s "+") (.q #[.n a, .n b]) = some v) : v = .n (a + b) := by
  rw [eP hd.plus (by decide)] at h
  simp only [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num] at h
  simp at h
  split at h
  · exact nomatch h
  · simpa using h.symm

/-- Functions each beside its place, from k. -/
def places : Int → List V → List V
  | _, [] => []
  | k, x :: l => .q #[.n k, x] :: places (k + 1) l

theorem Den_index {l : List V} {v : V} (h : Den defs reg (.s "rewrite:index") (.q l.toArray) = some v) :
    v = .q (places 1 l).toArray := by
  rw [Den_def defs reg hd.index] at h
  simp only [L.«rewrite:index», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, eId hd.base,
    List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some] at h
  have loop : ∀ (l acc : List V) (k : Int) (w : V), Den defs reg (.q #[.s "WHILE", .q #[.s "COMP", .s "not", .s "null", .n 3],
      .q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 1]]],
        .q #[.s "COMP", .s "apndr", .q #[.s "CONS", .n 2, .q #[.s "CONS", .n 1, .q #[.s "COMP", .n 1, .n 3]]]],
        .q #[.s "COMP", .s "tl", .n 3]]]) (.q #[.n k, .q acc.toArray, .q l.toArray]) = some w →
      ∃ k', w = .q #[.n k', .q (acc ++ places k l).toArray, .q #[]] := by
    intro l
    induction l with
    | nil =>
      intro acc k w hw; rw [eW hd.while_] at hw
      simp [eC hd.base, compL, eN3, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, isT_tv] at hw
      exact ⟨k, by simp [places, ← hw]⟩
    | cons x l ih =>
      intro acc k w hw
      rw [eW hd.while_] at hw
      simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN1, eN2, eN3, Den_null_v hd.toDedupDefs,
        Den_not_v hd.toDedupDefs, isT_tv, List.isEmpty_cons, Bool.not_false, ite_true, eS hd.base, eK hd.base,
        List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some, Den_apndr' hd.toDedupDefs,
        Den_tl_v hd.toDedupDefs] at hw
      cases hp : Den defs reg (.s "+") (.q #[.n k, .n 1]) with
      | none => rw [hp] at hw; exact nomatch hw
      | some s =>
        rw [hp] at hw
        cases Den_plus_eq hd hp
        obtain ⟨k', hk⟩ := ih _ _ _ hw
        exact ⟨k', by rw [hk]; simp [places]⟩
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k', rfl⟩ := loop l [] 1 u hu
  simpa [eN2] using h.symm

/-- The functions whose place, from k, is i. -/
def picks (i : V) : Int → List V → List V
  | _, [] => []
  | k, x :: l => if veq (.n k) i then x :: picks i (k + 1) l else picks i (k + 1) l

omit hd in
theorem mem_picks {i x : V} : ∀ {l : List V} {k : Int}, x ∈ picks i k l →
    ∃ (j : Nat) (hj : j < l.length), i = .n (k + j) ∧ l[j] = x
  | [], _, h => nomatch h
  | y :: l, k, h => by
    have later : x ∈ picks i (k + 1) l → ∃ (j : Nat) (hj : j < (y :: l).length), i = .n (k + j) ∧ (y :: l)[j] = x := by
      intro h'
      obtain ⟨j, hj, hi, hx⟩ := mem_picks h'
      exact ⟨j + 1, by simpa using hj, by rw [hi]; congr 1; omega, by simpa using hx⟩
    unfold picks at h
    split at h
    · rename_i hv
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, by simp, by simpa using ((veq_iff _ _).mp hv).symm, rfl⟩
      · exact later h
    · exact later h

theorem Den_pick (i : V) (l : List V) : Den defs reg (.s "rewrite:pick") (.q #[i, .q (places 1 l).toArray]) =
    some (.q (picks i 1 l).toArray) := by
  rw [Den_def defs reg hd.pick]
  simp only [L.«rewrite:pick», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, eN1, eN2,
    List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some]
  have loop : ∀ (l acc : List V) (k : Int), Den defs reg (.q #[.s "WHILE", .q #[.s "COMP", .s "not", .s "null", .n 3],
      .q #[.s "CONS", .n 1, .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .n 1, .q #[.s "COMP", .n 1, .n 3]],
        .n 1]], .q #[.s "COMP", .s "apndr", .q #[.s "CONS", .n 2, .q #[.s "COMP", .n 2, .q #[.s "COMP", .n 1, .n 3]]]], .n 2],
        .q #[.s "COMP", .s "tl", .n 3]]]) (.q #[i, .q acc.toArray, .q (places k l).toArray]) =
      some (.q #[i, .q (acc ++ picks i k l).toArray, .q #[]]) := by
    intro l
    induction l with
    | nil =>
      intro acc k; rw [eW hd.while_]
      simp [eC hd.base, compL, eN3, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, isT_tv, places, picks]
    | cons x l ih =>
      intro acc k
      rw [eW hd.while_]
      simp only [places, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN1, eN2, eN3, Den_null_v hd.toDedupDefs,
        Den_not_v hd.toDedupDefs, isT_tv, List.isEmpty_cons, Bool.not_false, ite_true, eS hd.base, eIf hd.base,
        List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some, Den_eq_v hd.toDedupDefs, Den_apndr' hd.toDedupDefs,
        Den_tl_v hd.toDedupDefs]
      cases hx : veq (.n k) i <;> simp [ih, picks, hx]
  rw [show (V.q #[]) = V.q ([] : List V).toArray from rfl, loop l [] 1]
  simp [eN2]

/-- What a construction f leaves of itself where the selector i follows it: the function at that place alone. -/
def cancels (i f : V) : List V := ((parts "CONS" f).map (picks i 1)).getD []

theorem Den_cancel {i f v : V} (h : Den defs reg (.s "rewrite:cancel") (.q #[i, f]) = some v) :
    v = .q (cancels i f).toArray := by
  rw [Den_def defs reg hd.cancel] at h
  simp only [L.«rewrite:cancel», eIf hd.base, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN2, Den_is_cons hd, isT_tv] at h
  cases hf : parts "CONS" f with
  | none => rw [hf] at h; simpa [eK hd.base, cancels, hf] using h.symm
  | some fs =>
    have := parts_some hf
    subst this
    have ht : Den defs reg (.s "tl") (form "CONS" fs) = some (.q fs.toArray) := Den_tl_v hd.toDedupDefs _ fs
    rw [hf] at h
    simp only [Option.isSome_some, ite_true, eS hd.base, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN1, eN2, ht,
      List.mapM_cons, List.mapM_nil, Option.pure_def] at h
    cases hx : Den defs reg (.s "rewrite:index") (.q fs.toArray) with
    | none => rw [hx] at h; exact nomatch h
    | some w =>
      rw [hx, Den_index hd hx] at h
      simp only [Option.bind_some, Option.map_some, Den_pick hd] at h
      simpa [cancels, hf] using h.symm

/-! ### The laws, tried along a composition -/

/-- Whether an object is α of one function. -/
def isAlpha (v : V) : Bool := (parts "ALPHA" v).any fun r => r.length + 1 == 2

omit hd in
theorem isAlpha_some {v : V} (h : isAlpha v = true) : ∃ f, v = form "ALPHA" [f] := by
  unfold isAlpha at h
  cases hp : parts "ALPHA" v with
  | none => rw [hp] at h; exact nomatch h
  | some r =>
    rw [hp] at h
    match r, h with
    | [f], _ => exact ⟨f, parts_some hp⟩

/-- What two functions that follow each other in a composition become: the function a selector picks out of a
construction, or one α of two; and none where neither law is theirs. -/
def joined (x y : V) : Option V :=
  match cancels x y with
  | [f] => some f
  | _ => if isAlpha x && isAlpha y then
      match parts "ALPHA" x, parts "ALPHA" y with
      | some [f], some [g] => some (form "ALPHA" [form "COMP" [f, g]])
      | _, _ => none
    else none

/-- The members of a composition from the left, two that a law joins becoming one, and that one tried with the next. -/
def scan : List V → List V
  | [] => []
  | [x] => [x]
  | x :: y :: l =>
    match joined x y with
    | some f => scan (f :: l)
    | none => x :: scan (y :: l)
termination_by l => l.length

theorem Den_scan {l : List V} {v : V} (h : Den defs reg (.s "rewrite:scan") (.q l.toArray) = some v) :
    v = .q (scan l).toArray := by
  rw [Den_def defs reg hd.scan] at h
  simp only [L.«rewrite:scan», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, eId hd.base,
    List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some] at h
  generalize hb : (V.q #[.s "COND", .q #[.s "COMP", .s "gt", _], _, _]) = body at h
  have loop : ∀ (n : Nat) (l : List V), l.length ≤ n → ∀ (acc : List V) (w : V),
      Den defs reg (.q #[.s "WHILE", .q #[.s "COMP", .s "not", .s "null", .n 2], body])
        (.q #[.q acc.toArray, .q l.toArray]) = some w → w = .q #[.q (acc ++ scan l).toArray, .q #[]] := by
    intro n
    induction n with
    | zero =>
      intro l hl acc w hw
      have := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl); subst this
      rw [eW hd.while_] at hw
      simp [eC hd.base, compL, eN2, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, isT_tv] at hw
      simp [scan, ← hw]
    | succ n ih =>
      intro l hl acc w hw
      rw [eW hd.while_] at hw
      match l, hl with
      | [], _ =>
        simp [eC hd.base, compL, eN2, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, isT_tv] at hw
        simp [scan, ← hw]
      | [x], _ =>
        simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN2, Den_null_v hd.toDedupDefs,
          Den_not_v hd.toDedupDefs, isT_tv, List.isEmpty_cons, Bool.not_false, ite_true] at hw
        have step : Den defs reg body (.q #[.q acc.toArray, .q [x].toArray]) =
            some (.q #[.q (acc ++ [x]).toArray, .q ([] : List V).toArray]) := by
          have h1 : Den defs reg (.s "length") (.q [x].toArray) = some (.n 1) := by
            simpa using Den_length_v (reg := reg) hd.toDedupDefs [x]
          rw [← hb]
          simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, eIf hd.base, eN1, eN2, h1,
            List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some, Den_gt_n hd, isT_tv,
            Den_apndr' hd.toDedupDefs, Den_tl_v hd.toDedupDefs]
          simp
        rw [step] at hw
        simpa [scan] using ih [] (Nat.zero_le _) _ _ hw
      | x :: y :: l, hl =>
        simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eN2, Den_null_v hd.toDedupDefs,
          Den_not_v hd.toDedupDefs, isT_tv, List.isEmpty_cons, Bool.not_false, ite_true] at hw
        obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.mp hw
        have step : u = match joined x y with
            | some f => .q #[.q acc.toArray, .q (f :: l).toArray]
            | none => .q #[.q (acc ++ [x]).toArray, .q (y :: l).toArray] := by
          have h2 : decide ((1 : Int) < ((x :: y :: l).length : Nat)) = true := by simp; omega
          rw [← hb] at hu
          simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, eIf hd.base, eN1, eN2,
            Den_length_v hd.toDedupDefs, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some, Den_gt_n hd,
            isT_tv, h2, ite_true, Den_tl_v hd.toDedupDefs] at hu
          cases hc : Den defs reg (.s "rewrite:cancel") (.q [x, y].toArray) with
          | none => rw [hc] at hu; exact nomatch hu
          | some c =>
            rw [hc, Den_cancel hd hc] at hu
            have hone : veq (.n ((cancels x y).length : Int)) (.n 1) = decide ((cancels x y).length = 1) := by
              rw [Bool.eq_iff_iff, veq_iff]; simp; omega
            simp only [Option.bind_some, Den_length_v hd.toDedupDefs, Den_eq_v hd.toDedupDefs, Option.map_some, isT_tv, hone] at hu
            by_cases h1 : (cancels x y).length = 1
            · obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp h1
              simp only [joined, hf]
              simp [hf, eN1, Den_apndl_v hd.toDedupDefs] at hu
              simpa using hu.symm
            · have ha : ∀ v, Den defs reg (.s "rewrite:is_alpha2") v = some (Mu.tv (isAlpha v)) := Den_is_alpha2 hd
              simp only [h1, decide_false, Bool.false_eq_true, ite_false, ha, Option.bind_some, Option.map_some,
                Den_and_v hd.toDedupDefs, isT_tv] at hu
              have hj : joined x y = if isAlpha x && isAlpha y then
                  match parts "ALPHA" x, parts "ALPHA" y with
                  | some [f], some [g] => some (form "ALPHA" [form "COMP" [f, g]])
                  | _, _ => none
                else none := by
                unfold joined
                split
                · rename_i f hf; simp [hf] at h1
                · rfl
              rw [hj]
              cases hxy : (isAlpha x && isAlpha y) with
              | false => simp [hxy, Den_apndr' hd.toDedupDefs] at hu; simpa using hu.symm
              | true =>
                obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hxy
                obtain ⟨f, rfl⟩ := isAlpha_some hx
                obtain ⟨g, rfl⟩ := isAlpha_some hy
                have e2 : ∀ f : V, Den defs reg (.n 2) (form "ALPHA" [f]) = some f := fun f => eN2 _ _ _
                have pa : ∀ f : V, parts "ALPHA" (form "ALPHA" [f]) = some [f] := fun f => by
                  simp [parts, (veq_iff _ _).mpr rfl]
                simp only [hxy, ite_true, e2, Option.bind_some, Option.map_some, Den_apndl_v hd.toDedupDefs] at hu
                simp only [ite_true, pa]
                simpa [form] using hu.symm
        subst step
        cases hj : joined x y with
        | none =>
          rw [hj] at hw
          have := ih (y :: l) (by simpa using hl) _ _ hw
          rw [this]; simp [scan, hj]
        | some f =>
          rw [hj] at hw
          have := ih (f :: l) (by simpa using hl) _ _ hw
          rw [this]; conv => rhs; unfold scan
          simp [hj]
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  have := loop l.length l (Nat.le_refl _) [] u hu
  subst this
  simpa [eN1] using h.symm

/-! ### What is rewritten answers what it did -/

abbrev comp (l : List V) : V := form "COMP" l

theorem Den_id_name : Den defs reg (.s "id") = some := funext fun x => eId hd.base x

theorem splice_same (l : List V) : Den defs reg (comp (splice l)) = Den defs reg (comp l) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    funext x
    have hs : splice (f :: l) = (parts "COMP" f).getD [f] ++ splice l := by simp [splice]
    rw [hs, Den_comp_append hd.base.comp, Den_comp_cons hd.base.comp, ih]
    cases h : parts "COMP" f with
    | none => rw [Option.getD_none, Den_comp_single hd.base.comp]
    | some r => rw [Option.getD_some, ← parts_some h]

theorem dropId_same (l : List V) : Den defs reg (comp (dropId l)) = Den defs reg (comp l) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    funext x
    rw [Den_comp_cons hd.base.comp, ← ih]
    cases h : veq f (.s "id") with
    | true =>
      rw [show dropId (f :: l) = dropId l by simp [dropId, h], (veq_iff _ _).mp h, Den_id_name hd]
      simp
    | false => rw [show dropId (f :: l) = f :: dropId l by simp [dropId, h], Den_comp_cons hd.base.comp]

theorem joined_below {x y f : V} (h : joined x y = some f) : Below defs reg (comp [x, y]) f := by
  unfold joined at h
  split at h
  · rename_i g hg
    obtain rfl := Option.some.inj h
    have hm : g ∈ cancels x y := by rw [hg]; exact List.mem_singleton.mpr rfl
    unfold cancels at hm
    cases hp : parts "CONS" y with
    | none => rw [hp] at hm; exact nomatch hm
    | some fs =>
      rw [hp] at hm
      obtain ⟨j, hj, hx, hg⟩ := mem_picks hm
      rw [parts_some hp, hx, ← hg, Int.add_comm]
      exact law_I5_le hd.base fs j hj
  · split at h
    · split at h
      · rename_i f' g' hf hg
        cases h
        rw [parts_some hf, parts_some hg]
        exact fun z => (law_III4 hd.base f' g' z) ▸ Le.refl _
      · exact nomatch h
    · exact nomatch h

theorem scan_below (l : List V) : Below defs reg (comp l) (comp (scan l)) := by
  induction l using scan.induct with
  | case1 => rw [scan]; exact Below.refl _
  | case2 x => rw [scan]; exact Below.refl _
  | case3 x y l f hj ih =>
    rw [scan, hj]
    refine Below.trans (fun z => ?_) ih
    show Le (Den defs reg (comp ([x, y] ++ l)) z) _
    rw [Den_comp_append hd.base.comp, Den_comp_cons hd.base.comp]
    intro v hv
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hv
    exact Option.bind_eq_some_iff.mpr ⟨u, hu, joined_below hd hj u v hv⟩
  | case4 x y l hj ih =>
    rw [scan, hj]
    intro z v hv
    rw [Den_comp_cons hd.base.comp] at hv ⊢
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hv
    exact Option.bind_eq_some_iff.mpr ⟨u, ih z u hu, hv⟩

/-- A composition of those members, one of none being id and one of a single member that member. -/
def rebuilt : List V → V
  | [] => .s "id"
  | [f] => f
  | l => comp l

theorem Den_rebuild (l : List V) : Den defs reg (.s "rewrite:rebuild") (.q l.toArray) = some (rebuilt l) := by
  have hone : veq (.n (l.length : Int)) (.n 1) = decide (l.length = 1) := by
    rw [Bool.eq_iff_iff, veq_iff]; simp; omega
  rw [Den_def defs reg hd.rebuild]
  simp only [L.«rewrite:rebuild», eIf hd.base, Den_null_v hd.toDedupDefs, Option.bind_some, isT_tv, eC hd.base, compL,
    Option.bind_eq_bind, eS hd.base, eK hd.base, eId hd.base, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.map_some,
    Den_length_v hd.toDedupDefs, Den_eq_v hd.toDedupDefs, hone]
  match l with
  | [] => rfl
  | [f] => simp [rebuilt, eN1]
  | f :: g :: l => simp [rebuilt, Den_apndl_v hd.toDedupDefs]

theorem rebuilt_same (l : List V) : Den defs reg (rebuilt l) = Den defs reg (comp l) := by
  match l with
  | [] => funext x; rw [rebuilt, Den_id_name hd, Den_comp_nil hd.base.comp]
  | [f] => rw [rebuilt, Den_comp_single hd.base.comp]
  | f :: g :: l => rfl

omit hd in
theorem belows_of_mapM {g : V} : ∀ {l l' : List V}, (∀ f ∈ l, ∀ f', Den defs reg g f = some f' → Below defs reg f f') →
    l.mapM (Den defs reg g) = some l' → Belows defs reg l l'
  | [], l', _, h => by
    rw [List.mapM_nil] at h; cases h; exact .nil
  | f :: l, l', hf, h => by
    rw [List.mapM_cons] at h
    obtain ⟨f', h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons (hf f List.mem_cons_self f' h1) (belows_of_mapM (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h2)

omit hd in
theorem size_mem {h : String} {r : List V} {f : V} (hf : f ∈ r) : sizeOf f < sizeOf (form h r) := by
  have := List.sizeOf_lt_of_mem hf
  simp [form]
  omega

omit hd in
theorem formed_of {h : String} {k : Nat} {v : V} (e : ((parts h v).any fun r => r.length + 1 == k) = true) :
    ∃ r, v = form h r ∧ r.length + 1 = k := by
  cases hp : parts h v with
  | none => rw [hp] at e; exact nomatch e
  | some r => rw [hp] at e; exact ⟨r, parts_some hp, by simpa using e⟩

theorem cond_cases {p f g x v : V} {c : Bool} (hp : Den defs reg p x = some (Mu.tv c))
    (h : Den defs reg (.q #[.s "COND", p, f, g]) x = some v) :
    c = true ∧ Den defs reg f x = some v ∨ c = false ∧ Den defs reg g x = some v := by
  rw [eIf hd.base, hp, Option.bind_some, isT_tv] at h
  cases c
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩

/-- What rewrite:step answers of a function answers wherever the function does, and the same. -/
theorem step_below (n : Nat) : ∀ {f g : V}, sizeOf f ≤ n → Den defs reg (.s "rewrite:step") f = some g →
    Below defs reg f g := by
  induction n with
  | zero => intro f g hn; cases f <;> simp at hn
  | succ n ih =>
    intro f g hn h
    have same : Den defs reg (.s "id") f = some g → Below defs reg f g := fun h => by
      rw [eId hd.base] at h; cases h; exact Below.refl _
    -- the parts, each smaller than the whole
    have each_ : ∀ (k : String) {r : List V}, f = form k r → ∀ x ∈ r, ∀ x', Den defs reg (.s "rewrite:step") x = some x' →
        Below defs reg x x' := fun k _ hf x hx x' hx' => ih (by have := size_mem (h := k) hx; rw [← hf] at this; omega) hx'
    rw [Den_def defs reg hd.step] at h
    unfold L.«rewrite:step» at h
    rcases cond_cases hd (Den_atom hd.toDedupDefs f) h with ⟨_, h⟩ | ⟨ha, h⟩
    · exact same h
    obtain ⟨l, rfl⟩ : ∃ l : List V, f = .q l.toArray := by
      cases f with
      | q xs => exact ⟨xs.toList, rfl⟩
      | s a => exact nomatch ha
      | n a => exact nomatch ha
    rcases cond_cases hd (Den_null_v hd.toDedupDefs l) h with ⟨_, h⟩ | ⟨hl, h⟩
    · exact same h
    obtain ⟨y, r, rfl⟩ : ∃ y r, l = y :: r := by
      cases l with
      | nil => exact nomatch hl
      | cons y r => exact ⟨y, r, rfl⟩
    have tl : Den defs reg (.s "tl") (.q (y :: r).toArray) = some (.q r.toArray) := Den_tl_v hd.toDedupDefs y r
    have named : Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .n 1, .q #[.s "CONST", .s "CONST"]]])
        (.q (y :: r).toArray) = some (Mu.tv (veq y (.s "CONST"))) := by
      simp [eC hd.base, compL, eS hd.base, eK hd.base, eN1, Den_eq_v hd.toDedupDefs]
    rcases cond_cases hd named h with ⟨_, h⟩ | ⟨_, h⟩
    · exact same h
    rcases cond_cases hd (Den_is_comp hd _) h with ⟨hc, h⟩ | ⟨_, h⟩
    · -- a composition
      obtain ⟨r', hr⟩ := Option.isSome_iff_exists.mp hc
      have hf := parts_some hr
      simp only [form, V.q.injEq, Array.mk.injEq, List.cons.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, tl, eA hd.base] at h
      cases hm : r.mapM (Den defs reg (.s "rewrite:step")) with
      | none => rw [hm] at h; exact nomatch h
      | some l =>
        rw [hm] at h
        simp only [Option.map_some, Option.bind_some, Den_splice hd, Den_drop_id hd] at h
        obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
        rw [Den_scan hd hu, Den_rebuild hd] at h
        obtain rfl := Option.some.inj h
        intro x
        rw [rebuilt_same hd]
        have h1 := comp_below hd.base (belows_of_mapM (each_ "COMP" rfl) hm) x
        rw [← splice_same hd l, ← dropId_same hd (splice l)] at h1
        exact h1.trans (scan_below hd _ x)
    rcases cond_cases hd (Den_is_cons hd _) h with ⟨hc, h⟩ | ⟨_, h⟩
    · -- a construction
      obtain ⟨r', hr⟩ := Option.isSome_iff_exists.mp hc
      have hf := parts_some hr
      simp only [form, V.q.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, eS hd.base, eK hd.base, tl, eA hd.base,
        List.mapM_cons, List.mapM_nil, Option.pure_def] at h
      cases hm : r.mapM (Den defs reg (.s "rewrite:step")) with
      | none => rw [hm] at h; exact nomatch h
      | some l =>
        rw [hm] at h
        simp only [Option.map_some, Option.bind_some, Den_apndl_v hd.toDedupDefs] at h
        obtain rfl := Option.some.inj h
        exact cons_below hd.base (belows_of_mapM (each_ "CONS" rfl) hm)
    rcases cond_cases hd (Den_is_alpha2 hd _) h with ⟨hc, h⟩ | ⟨_, h⟩
    · obtain ⟨r', hf, hl⟩ := formed_of hc
      obtain ⟨p, rfl⟩ : ∃ p, r' = [p] := by
        match r', hl with
        | [p], _ => exact ⟨p, rfl⟩
      rw [hf] at h ⊢
      have e2 : Den defs reg (.n 2) (form "ALPHA" [p]) = some p := eN2 _ _ _
      simp only [eS hd.base, eK hd.base, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e2,
        List.mapM_cons, List.mapM_nil, Option.pure_def] at h
      cases hp : Den defs reg (.s "rewrite:step") p with
      | none => simp [hp] at h
      | some p' =>
        simp only [hp, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        exact alpha_below hd.base (each_ "ALPHA" hf _ (by simp) _ hp)
    rcases cond_cases hd (Den_form_of hd "COND" 4 _) h with ⟨hc, h⟩ | ⟨_, h⟩
    · obtain ⟨r', hf, hl⟩ := formed_of hc
      obtain ⟨p, a, b, rfl⟩ : ∃ p a b, r' = [p, a, b] := by
        match r', hl with
        | [p, a, b], _ => exact ⟨p, a, b, rfl⟩
      rw [hf] at h ⊢
      have e2 : Den defs reg (.n 2) (form "COND" [p, a, b]) = some p := eN2 _ _ _
      have e3 : Den defs reg (.n 3) (form "COND" [p, a, b]) = some a := eN3 _ _ _ _
      have e4 : Den defs reg (.n 4) (form "COND" [p, a, b]) = some b := eN4 _ _ _ _ _
      simp only [eS hd.base, eK hd.base, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e2, e3, e4,
        List.mapM_cons, List.mapM_nil, Option.pure_def] at h
      cases hp : Den defs reg (.s "rewrite:step") p with
      | none => simp [hp] at h
      | some p' =>
        cases ha : Den defs reg (.s "rewrite:step") a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : Den defs reg (.s "rewrite:step") b with
          | none => simp [hb] at h
          | some b' =>
            simp only [hp, ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at h
            subst h
            exact cond_below hd.base (each_ "COND" hf _ (by simp) _ hp) (each_ "COND" hf _ (by simp) _ ha) (each_ "COND" hf _ (by simp) _ hb)
    rcases cond_cases hd (Den_form_of hd "WHILE" 3 _) h with ⟨hc, h⟩ | ⟨_, h⟩
    · obtain ⟨r', hf, hl⟩ := formed_of hc
      obtain ⟨p, a, rfl⟩ : ∃ p a, r' = [p, a] := by
        match r', hl with
        | [p, a], _ => exact ⟨p, a, rfl⟩
      rw [hf] at h ⊢
      have e2 : Den defs reg (.n 2) (form "WHILE" [p, a]) = some p := eN2 _ _ _
      have e3 : Den defs reg (.n 3) (form "WHILE" [p, a]) = some a := eN3 _ _ _ _
      simp only [eS hd.base, eK hd.base, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e2, e3,
        List.mapM_cons, List.mapM_nil, Option.pure_def] at h
      cases hp : Den defs reg (.s "rewrite:step") p with
      | none => simp [hp] at h
      | some p' =>
        cases ha : Den defs reg (.s "rewrite:step") a with
        | none => simp [ha] at h
        | some a' =>
          simp only [hp, ha, Option.bind_some, Option.map_some, Option.some.injEq] at h
          subst h
          exact while_below hd.while_ (each_ "WHILE" hf _ (by simp) _ hp) (each_ "WHILE" hf _ (by simp) _ ha)
    rcases cond_cases hd (Den_form_of hd "INSERT" 2 _) h with ⟨hc, h⟩ | ⟨_, h⟩
    · obtain ⟨r', hf, hl⟩ := formed_of hc
      obtain ⟨p, rfl⟩ : ∃ p, r' = [p] := by
        match r', hl with
        | [p], _ => exact ⟨p, rfl⟩
      rw [hf] at h ⊢
      have e2 : Den defs reg (.n 2) (form "INSERT" [p]) = some p := eN2 _ _ _
      simp only [eS hd.base, eK hd.base, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, e2,
        List.mapM_cons, List.mapM_nil, Option.pure_def] at h
      cases hp : Den defs reg (.s "rewrite:step") p with
      | none => simp [hp] at h
      | some p' =>
        simp only [hp, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        exact insert_below hd.insert (each_ "INSERT" hf _ (by simp) _ hp)
    exact same h

/-- rewrite:step until it changes nothing. -/
theorem normalize_below {f g : V} (h : Den defs reg (.s "rewrite:normalize") f = some g) : Below defs reg f g := by
  rw [Den_def defs reg hd.normalize] at h
  unfold L.«rewrite:normalize» at h
  obtain ⟨n, hn⟩ := (Den_eq_some defs reg).mp h
  match n, hn with
  | n + 1, hn =>
    rw [show (V.q #[.s "WHILE", _, _]) = form "WHILE" [_, _] from rfl, den_while defs reg hd.while_] at hn
    have loop : ∀ (k : Nat) (f : V), itO (den defs reg n) (.q #[.s "COMP", .s "not", .s "eq",
        .q #[.s "CONS", .s "rewrite:step", .s "id"]]) (.s "rewrite:step") k f = some g → Below defs reg f g := by
      intro k
      induction k with
      | zero => intro f h; exact nomatch h
      | succ k ih =>
        intro f h
        rw [itO] at h
        obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨f', hs, h⟩ := Option.bind_eq_some_iff.mp h
          exact Below.trans (step_below hd _ (Nat.le_refl _) (den_le_Den defs reg n _ _ _ hs)) (ih f' h)
        · cases h; exact Below.refl _
    exact loop n f hn

end defs

end Rewriting
end Core
