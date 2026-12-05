import LambdaHost.Steps

/-
The algebra of programs over lambda's actual definitions. Five DEFs are read from lambda's own files, by the host's
parser and DEF's own elaborator (DEFS_OF): CONS, CONST, BU and fp:swap from lambda/base, compile:path from lambda/read.
What a law of LambdaHost.Algebra assumes of CONS, CONST and BU is what lambda/base defines (cons_is_lambdas,
const_is_lambdas, bu_is_lambdas), so the identities are about lambda's forms as written, and the two properties below are
about lambda's definitions as written: a change to either file that changes them fails this module's build.

fp:swap, the non-recursive one, DEF("fp:swap", S(A("CONS"), N(2), N(1))). Its square is [1, 2], proved as Backus
proves his examples, by rewriting with the identities (swap_swap): fp:swap∘fp:swap ≡ [2,1]∘[2,1] by its definition,
≡ [2∘[2,1], 1∘[2,1]] by I.1, and ≡ [1, 2] by I.5 at each member, where 2:x is defined (the other member, 1:x, is
then defined too); where 2:x is ⊥ both sides are ⊥ (I.9, construction is strict). On a pair it is the identity
(swap_swap_pair).

compile:path, the recursive one, DEF("compile:path", S(A("COND"), S(A("COMP"), A("atom"), N(1)),
S(A("COMP"), A("implode"), S(A("CONS"), K(A("/")), A("id"))), S(A("COMP"), A("compile:path"), N(1)))): f ≡ atom∘1 →
implode∘[x̄, id]; f∘1, the form f ≡ p → g; h∘f∘k with no h and k = 1. The expansion theorem gives its infinite expansion
(compile_path_expansion), and from it what it does: it descends through first members until a sequence whose first
member is an atom, and joins that sequence's texts with "/" (compile_path_nested: n levels down, any n), so that
compile:path:<<<"a", "b">>> = "a/b" (compile_path_example). It terminates exactly where the expansion says, and nowhere
else (the expansion is an iff).

What they cost, in steps of the mu (LambdaHost.Steps): fp:swap takes 11 on a pair (swap_steps), 11 wherever it answers
whatever its argument's size (swap_steps_const); compile:path takes 21 + 7·n on a sequence of texts n singletons down
(compile_path_steps), by the cost identities of COND, COMP, CONS and the constant, in the same induction as its expansion.
-/

DEFS_OF("../../../lambda/base", "CONS", "CONST", "BU", "fp:swap");
DEFS_OF("../../../lambda/read", "compile:path");

namespace AlgebraLambda
open Algebra Mu Steps

/-- CONS as lambda/base defines it is the body the identities assume. -/
theorem cons_is_lambdas : L.CONS = consBody := rfl
/-- CONST as lambda/base defines it is the body the identities assume. -/
theorem const_is_lambdas : L.CONST = constBody := rfl
/-- BU as lambda/base defines it is the body law I.4 assumes. -/
theorem bu_is_lambdas : L.BU = buBody := rfl
/-- fp:swap as lambda/base defines it: [2, 1]. -/
theorem swap_is_lambdas : L.«fp:swap» = lam% S(A("CONS"), N(2), N(1)) := rfl

/-- A table holding exactly the DEFs read here, as the runner's would hold them among the others: the hypotheses of
the theorems below are met, so they are not vacuous. -/
def table : Defs :=
  (({} : Defs).insert "CONS" L.CONS |>.insert "CONST" L.CONST |>.insert "BU" L.BU |>.insert "fp:swap" L.«fp:swap»
    |>.insert "compile:path" L.«compile:path»)

/-- A name's binding in the table, read off its inserts. -/
macro "table_lookup" : tactic =>
  `(tactic| (simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl))

theorem table_base : Base table := by
  constructor <;> table_lookup

section swap
variable {defs : Defs} {reg : Reg} (hb : Base defs) (hs : defs["fp:swap"]? = some L.«fp:swap»)
include hb hs

/-- fp:swap∘fp:swap ≡ [1, 2]: by its definition, I.1, and I.5 at each member. -/
theorem swap_swap :
    Equiv defs reg (lam% S(A("COMP"), A("fp:swap"), A("fp:swap"))) (lam% S(A("CONS"), N(1), N(2))) := by
  intro x
  -- fp:swap ≡ [2, 1], its definition
  have hdef : Den defs reg (.s "fp:swap") = Den defs reg (lam% S(A("CONS"), N(2), N(1))) := Den_def defs reg hs
  rw [Den_comp2 hb, hdef, ← Den_comp2 hb]
  -- [2, 1]∘[2, 1] ≡ [2∘[2, 1], 1∘[2, 1]], I.1
  rw [law_I1_pair hb]
  -- I.5 at each member
  have I5₁ := law_I5 (reg := reg) hb [.n 2, .n 1] 0 (by decide) x
  have I5₂ := law_I5 (reg := reg) hb [.n 2, .n 1] 1 (by decide) x
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at I5₁ I5₂
  show Den defs reg (form "CONS" [form "COMP" [.n 2, form "CONS" [.n 2, .n 1]],
    form "COMP" [.n 1, form "CONS" [.n 2, .n 1]]]) x = Den defs reg (form "CONS" [.n 1, .n 2]) x
  cases h2 : Den defs reg (.n 2) x with
  | none =>
    -- 2:x is ⊥: so is [2, 1]:x, and with it both members on the left; 2:x on the right
    have hc : Den defs reg (form "CONS" [.n 2, .n 1]) x = none := by
      rw [Den_cons reg hb]
      simp [h2]
    rw [Den_cons reg hb, Den_cons reg hb]
    simp [Den_comp _ _ hb.comp, compL, hc, h2]
  | some b =>
    -- 2:x is defined, so x is a sequence of at least two members and 1:x is defined
    have h1 : Den defs reg (.n 1) x ≠ none := by
      have h2' : Den defs reg (.n 2) x ≠ none := by simp [h2]
      rw [Den_sel] at h2' ⊢
      obtain ⟨xs, rfl, _, hle⟩ := (select_defined 2 x).mp h2'
      exact (select_defined 1 _).mpr ⟨xs, rfl, by omega, by omega⟩
    have e₁ := I5₁ (fun i hi hne => by
      have : i = 1 := by simp at hi; omega
      subst this; simpa using h1)
    have e₂ := I5₂ (fun i hi hne => by
      have : i = 0 := by simp at hi; omega
      subst this; simp [h2])
    rw [Den_cons reg hb, Den_cons reg hb]
    simp only [List.mapM_cons, List.mapM_nil]
    rw [show ((0 : Nat) : Int) + 1 = 1 from rfl] at e₁
    rw [show ((1 : Nat) : Int) + 1 = 2 from rfl] at e₂
    rw [e₁, e₂]

/-- On a pair, fp:swap∘fp:swap is the identity. -/
theorem swap_swap_pair (a b : V) :
    Den defs reg (lam% S(A("COMP"), A("fp:swap"), A("fp:swap"))) (.q #[a, b]) = some (.q #[a, b]) := by
  rw [swap_swap hb hs]
  show Den defs reg (form "CONS" [.n 1, .n 2]) _ = _
  rw [Den_cons reg hb]
  simp [Den_sel, select]

end swap

section path
variable {defs : Defs} {reg : Reg} (hb : Base defs) (hp : defs["compile:path"]? = some L.«compile:path»)
  (hatom : defs["atom"]? = none) (himp : defs["implode"]? = none)

/-- compile:path's body, as lambda/read writes it, is f ≡ p → g; h∘f∘k with no h and k = 1. -/
theorem path_body : L.«compile:path» = form "COND" [lam% S(A("COMP"), A("atom"), N(1)),
    lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("/")), A("id"))), form "COMP" ([] ++ .s "compile:path" :: [.n 1])] :=
  rfl

include hb hp in
/-- compile:path's infinite expansion (the expansion theorem): compile:path:x = v exactly where some n has
atom∘1∘1ⁱ:x defined and not T for every i < n, atom∘1∘1ⁿ:x = T, and implode∘[x̄, id]∘1ⁿ:x = v. -/
theorem compile_path_expansion (x v : V) :
    Den defs reg (.s "compile:path") x = some v ↔ ∃ n,
      (∀ i < n, ∃ b, Den defs reg (form "COMP" (lam% S(A("COMP"), A("atom"), N(1)) :: pow [.n 1] i)) x = some b ∧
        isT b = false) ∧
      Den defs reg (form "COMP" (lam% S(A("COMP"), A("atom"), N(1)) :: pow [.n 1] n)) x = some T ∧
      Den defs reg (form "COMP" (pow [] n ++ lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("/")), A("id"))) ::
        pow [.n 1] n)) x = some v :=
  expansion_iterate hb.comp hb.cond (by rw [hp, path_body]) x v

/-- y inside n singletons: <<...<y>...>>. -/
def wrap (y : V) : Nat → V
  | 0 => y
  | n + 1 => .q #[wrap y n]

theorem pow_nil : ∀ n, pow [] n = []
  | 0 => rfl
  | n + 1 => by simp [pow, pow_nil n]

include hb in
/-- 1ⁱ takes i singletons off. -/
theorem descend (y : V) : ∀ i j, Den defs reg (form "COMP" (pow [.n 1] i)) (wrap y (j + i)) = some (wrap y j)
  | 0, j => Den_comp_nil hb.comp _
  | i + 1, j => by
    show Den defs reg (form "COMP" (pow [.n 1] i ++ [.n 1])) (.q #[wrap y (j + i)]) = _
    rw [Den_comp_append hb.comp, Den_comp_single hb.comp, Den_sel]
    simp [select]
    exact descend y i j

include hatom in
theorem Den_atom (z : V) : Den defs reg (.s "atom") z = some (tv (match z with | .q _ => false | _ => true)) := by
  rw [Den_prim defs reg hatom (by decide)]
  cases z <;> rfl

theorem mapM_texts (g : V → Except String String) (hg : ∀ s, g (V.s s) = pure s) :
    ∀ l : List String, List.mapM (g ∘ V.s) l = pure l
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, hg, mapM_texts g hg l]

include himp in
theorem Den_implode (sep : String) (l : List String) :
    Den defs reg (.s "implode") (.q #[.s sep, .q (l.map V.s).toArray]) = some (.s (sep.intercalate l)) := by
  rw [Den_prim defs reg himp (by decide)]
  simp [primOr, prim, pair, seq, Array.mapM_eq_mapM_toList]
  rw [mapM_texts _ (fun _ => rfl)]
  rfl

include hb hp hatom himp in
/-- What compile:path does, from its expansion: n levels of first members down, a sequence of texts whose first is
an atom is joined with "/". -/
theorem compile_path_nested (a : String) (l : List String) (n : Nat) :
    Den defs reg (.s "compile:path") (wrap (.q ((a :: l).map V.s).toArray) n) =
      some (.s ("/".intercalate (a :: l))) := by
  rw [compile_path_expansion hb hp]
  refine ⟨n, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = (j + 1) + i := ⟨n - i - 1, by omega⟩
    refine ⟨F, ?_, rfl⟩
    rw [Den_comp_cons hb.comp, descend hb, Option.bind_some, Den_comp2 hb, Den_sel]
    simp [select, wrap]
    rw [Den_atom hatom]
    cases j <;> rfl
  · rw [Den_comp_cons hb.comp]
    have := descend (reg := reg) hb (.q ((a :: l).map V.s).toArray) n 0
    rw [Nat.zero_add] at this
    rw [this, Option.bind_some, Den_comp2 hb, Den_sel]
    simp [select, wrap]
    rw [ite_eq_right (by omega), toOption_pure, Option.bind_some, Den_atom hatom]
    rfl
  · rw [pow_nil, List.nil_append, Den_comp_cons hb.comp]
    have := descend (reg := reg) hb (.q ((a :: l).map V.s).toArray) n 0
    rw [Nat.zero_add] at this
    rw [this, Option.bind_some, Den_comp2 hb]
    show (Den defs reg (form "CONS" [form "CONST" [.s "/"], .s "id"]) _).bind _ = _
    rw [Den_cons reg hb]
    simp only [List.mapM_cons, List.mapM_nil, Den_const reg hb, Den_id reg hb]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
    exact Den_implode himp "/" (a :: l)

include hb hp hatom himp in
/-- compile:path:<<<"a", "b">>> = "a/b". -/
theorem compile_path_example :
    Den defs reg (.s "compile:path") (lam% S(S(S(A("a"), A("b"))))) = some (.s "a/b") := by
  have := compile_path_nested hb hp hatom himp (reg := reg) "a" ["b"] 2
  rw [show "/".intercalate ["a", "b"] = "a/b" by decide] at this
  exact this

end path

/-- Over the table of the DEFs read here, with any registrations: fp:swap∘fp:swap ≡ [1, 2]. -/
theorem swap_swap_table (reg : Reg) :
    Equiv table reg (lam% S(A("COMP"), A("fp:swap"), A("fp:swap"))) (lam% S(A("CONS"), N(1), N(2))) :=
  swap_swap table_base (by table_lookup)

/-- Over the table of the DEFs read here, with any registrations: compile:path:<<<"a", "b">>> = "a/b". -/
theorem compile_path_example_table (reg : Reg) :
    Den table reg (.s "compile:path") (lam% S(S(S(A("a"), A("b"))))) = some (.s "a/b") :=
  compile_path_example table_base (by table_lookup)
    (by table_lookup) (by table_lookup)

/-! ## Steps: what the two DEFs cost -/

section steps
variable {defs : Defs} {reg : Reg} (hb : Base defs)

include hb in
/-- fp:swap takes 11 steps on a pair: its atom, then CONS's 6 + 2, and a selector for each member. -/
theorem swap_steps (hs : defs["fp:swap"]? = some L.«fp:swap») (a b : V) :
    Steps defs reg (.s "fp:swap") (.q #[a, b]) (.q #[b, a]) 11 :=
  steps_def hs (steps_cons (rs := [(b, 1), (a, 1)]) hb rfl fun i hi hr => by
    match i with
    | 0 => exact steps_sel 2 1 rfl [a, b] (by simp)
    | 1 => exact steps_sel 1 0 rfl [a, b] (by simp))

include hb in
/-- fp:swap takes 11 steps wherever it answers, whatever the size of its argument: its cost is a constant. -/
theorem swap_steps_const (hs : defs["fp:swap"]? = some L.«fp:swap») {x v : V} {k : Nat}
    (h : Steps defs reg (.s "fp:swap") x v k) : k = 11 := by
  have hd : Den defs reg (.s "fp:swap") x = some v := Steps.den_iff.mp ⟨k, h⟩
  rw [Den_def defs reg hs] at hd
  have hd' : Den defs reg (form "CONS" [.n 2, .n 1]) x = some v := hd
  rw [Den_cons reg hb] at hd'
  simp only [List.mapM_cons, List.mapM_nil, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hd'
  obtain ⟨_, ⟨u, hu, _⟩, _⟩ := hd'
  have hu' : (select (m := Except String) 2 x).toOption ≠ none := by rw [← Den_sel defs reg]; simp [hu]
  obtain ⟨xs, rfl, _, h2⟩ := (select_defined 2 x).mp hu'
  have hx : xs = xs.toList.toArray := by simp
  rw [hx] at h
  have h1 : 1 < xs.toList.length := by simp; omega
  have h0 : 0 < xs.toList.length := by omega
  have := steps_def (reg := reg) hs (steps_cons (rs := [(xs.toList[1]'h1, 1), (xs.toList[0]'h0, 1)]) hb rfl
    fun i hi hr => by
      match i with
      | 0 => exact steps_sel 2 1 rfl xs.toList h1
      | 1 => exact steps_sel 1 0 rfl xs.toList h0)
  exact (Steps.unique h this).2

end steps

section pathsteps
variable {defs : Defs} {reg : Reg}

theorem prim_atom (z : V) : prim "atom" z = some (.ok (tv (match z with | .q _ => false | _ => true))) := by
  cases z <;> rfl

theorem prim_implode (sep : String) (l : List String) :
    prim "implode" (.q #[.s sep, .q (l.map V.s).toArray]) = some (.ok (.s (sep.intercalate l))) := by
  simp [prim, pair, seq, Array.mapM_eq_mapM_toList]
  rw [mapM_texts _ (fun _ => rfl)]
  rfl

theorem wrap_seq (ys : Array V) : ∀ n, ∃ ws : List V, wrap (.q ys) n = .q ws.toArray
  | 0 => ⟨ys.toList, by simp [wrap]⟩
  | n + 1 => ⟨[wrap (.q ys) n], rfl⟩

variable (hb : Base defs) (hp : defs["compile:path"]? = some L.«compile:path»)
  (hatom : defs["atom"]? = none) (himp : defs["implode"]? = none)
include hb hp hatom himp

/-- compile:path, n singletons down to a sequence of texts whose first is an atom, takes 21 + 7·n steps: 7 a level
(its atom, COND, atom∘1, COMP, 1), and 21 at the last (with implode∘[x̄, id], 16 of them). Linear in the depth. -/
theorem compile_path_steps (a : String) (l : List String) :
    ∀ n, Steps defs reg (.s "compile:path") (wrap (.q ((a :: l).map V.s).toArray) n)
      (.s ("/".intercalate (a :: l))) (21 + 7 * n)
  | 0 => by
    have hT : Steps defs reg (lam% S(A("COMP"), A("atom"), N(1))) (.q ((a :: l).map V.s).toArray) T 3 :=
      (steps_comp2 hb.comp).mpr ⟨.s a, 1, 1, steps_sel 1 0 rfl _ (by simp),
        steps_prim hatom (by decide) (prim_atom _), rfl⟩
    have hg : Steps defs reg (lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("/")), A("id"))))
        (.q ((a :: l).map V.s).toArray) (.s ("/".intercalate (a :: l))) 16 := by
      refine (steps_comp2 hb.comp).mpr ⟨.q #[.s "/", .q ((a :: l).map V.s).toArray], 14, 1, ?_,
        steps_prim himp (by decide) (prim_implode "/" (a :: l)), rfl⟩
      exact steps_cons (rs := [(.s "/", 5), (.q ((a :: l).map V.s).toArray, 1)]) hb rfl fun i hi hr => by
        match i with
        | 0 => exact steps_const hb _ _
        | 1 => exact steps_prim hb.id (by decide) rfl
    exact steps_def (reg := reg) hp ((steps_cond hb.cond).mpr ⟨T, 3, 16, hT, by simpa [isT_T] using hg, rfl⟩)
  | n + 1 => by
    obtain ⟨ws, hws⟩ := wrap_seq (((a :: l).map V.s).toArray) n
    have hF : Steps defs reg (lam% S(A("COMP"), A("atom"), N(1))) (wrap (.q ((a :: l).map V.s).toArray) (n + 1)) F 3 :=
      (steps_comp2 hb.comp).mpr ⟨wrap (.q ((a :: l).map V.s).toArray) n, 1, 1,
        steps_sel 1 0 rfl [wrap (.q ((a :: l).map V.s).toArray) n] (by simp),
        steps_prim hatom (by decide) (by rw [prim_atom, hws]; rfl), rfl⟩
    have hrec : Steps defs reg (form "COMP" ([] ++ .s "compile:path" :: [.n 1]))
        (wrap (.q ((a :: l).map V.s).toArray) (n + 1)) (.s ("/".intercalate (a :: l))) (2 + (21 + 7 * n)) :=
      (steps_comp2 hb.comp).mpr ⟨wrap (.q ((a :: l).map V.s).toArray) n, 1, 21 + 7 * n,
        steps_sel 1 0 rfl [wrap (.q ((a :: l).map V.s).toArray) n] (by simp),
        compile_path_steps a l n, by omega⟩
    have := steps_def (reg := reg) hp ((steps_cond hb.cond).mpr ⟨F, 3, _, hF,
      by simp only [show isT F = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hrec, rfl⟩)
    rw [show 1 + (1 + 3 + (2 + (21 + 7 * n))) = 21 + 7 * (n + 1) by omega] at this
    exact this

end pathsteps

end AlgebraLambda
