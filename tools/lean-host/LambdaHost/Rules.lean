import LambdaHost.Algebra
/-
THE MU'S RULES. What an FFP expression means, one rule to a constructor (Backus 1978, sections 11.2.3, 11.2.4 and
13.3): Means f x v says that f applied to x is v, and an application no derivation gives a value is ⊥. This is the one
statement of the evaluator: means_iff proves that Mu.ev, over any table of definitions and any registered functions,
answers v at some depth exactly where the rules say v, so its loops, its fuel and its order of evaluation add nothing to
them and leave nothing out. LambdaHost/ConformanceTests.lean writes from the same evaluator the suite each other host is
held to, with cases for each rule named here.

What is Backus's, by section:

  selector         11.2.3  s:<x1, ..., xn> = xs, for 1 ≤ s ≤ n
  definition       13.3.5  an atom DEFS holds a definition of stands for it: the store is asked before the primitives
  apply            13.3.1  apply:<f, x> = f:x
  primitive        11.2.3  a primitive function's name, at an object the function is defined at (Mu.prim)
  registered       14.3    an atom only the platform gives a function
  metacomposition  13.3.2  (ρ<f, x1, ..., xn>):y = (ρf):<<f, x1, ..., xn>, y>, f a defined atom
  controlled       13.3.2  the same rule where the controlling operator is itself no atom
  compose          11.2.4  (f1 ∘ ... ∘ fk):x, fk applied first; the composition of no functions is the identity
  condition        11.2.4  (p → f; g):x is f:x where p:x is T, else g:x
  applyToAll       11.2.4  αf:<x1, ..., xn> = <f:x1, ..., f:xn>, and αf:φ = φ
  insert           11.2.4  /f:<x> = x and /f:<x1, ..., xn> = f:<x1, /f:<x2, ..., xn>>
  while            11.2.4  (while p f):x is (while p f):(f:x) where p:x is T, else x

Two readings are wider than Backus's text. He takes a condition's test and a while's to be T or F and has ⊥ at any other
answer; here any answer but T is the test failing. And he gives apply and the pair functions an operand of exactly two
members; here a longer sequence's first two are read (Mu.pair). Construction, constant and binary-to-unary are no rules:
lambda/base defines CONS, CONST and BU by metacomposition, as 13.3.2 defines a new form.
-/
namespace Rules
open Mu Algebra

/-- f applied to x is v. -/
inductive Means (defs : Defs) (reg : Reg) : V → V → V → Prop
  | selector {s : Nat} {xs : List V} {v : V} : xs[s]? = some v → Means defs reg (.n (s + 1)) (.q ⟨xs⟩) v
  | definition {name : String} {body x v : V} : defs[name]? = some body → Means defs reg body x v →
      Means defs reg (.s name) x v
  | apply {f x v : V} {rest : List V} : defs["apply"]? = none → Means defs reg f x v →
      Means defs reg (.s "apply") (.q ⟨f :: x :: rest⟩) v
  | primitive {name : String} {x v : V} : defs[name]? = none → name ≠ "apply" → prim name x = some (.ok v) →
      Means defs reg (.s name) x v
  | registered {name : String} {r : V → Except String V} {x v : V} : defs[name]? = none → name ≠ "apply" →
      prim name x = none → reg name = some r → r x = .ok v → Means defs reg (.s name) x v
  | metacomposition {f : String} {fs : List V} {x v : V} : defs.contains f = true →
      Means defs reg (.s f) (.q #[.q ⟨.s f :: fs⟩, x]) v → Means defs reg (.q ⟨.s f :: fs⟩) x v
  | controlled {f : V} {fs : List V} {x v : V} : (∀ name, f ≠ .s name) → Means defs reg f (.q #[.q ⟨f :: fs⟩, x]) v →
      Means defs reg (.q ⟨f :: fs⟩) x v
  | composeNone {x : V} : defs["COMP"]? = none → Means defs reg (.q ⟨[.s "COMP"]⟩) x x
  | compose {f : V} {fs : List V} {x y v : V} : defs["COMP"]? = none → Means defs reg (.q ⟨.s "COMP" :: fs⟩) x y →
      Means defs reg f y v → Means defs reg (.q ⟨.s "COMP" :: f :: fs⟩) x v
  | conditionT {p f x b v : V} {rest : List V} : defs["COND"]? = none → Means defs reg p x b → isT b = true →
      Means defs reg f x v → Means defs reg (.q ⟨.s "COND" :: p :: f :: rest⟩) x v
  | conditionF {p f g x b v : V} {rest : List V} : defs["COND"]? = none → Means defs reg p x b → isT b = false →
      Means defs reg g x v → Means defs reg (.q ⟨.s "COND" :: p :: f :: g :: rest⟩) x v
  | applyToAllNone {fs : List V} : defs["ALPHA"]? = none → Means defs reg (.q ⟨.s "ALPHA" :: fs⟩) (.q ⟨[]⟩) (.q ⟨[]⟩)
  | applyToAll {f x v : V} {rest xs vs : List V} : defs["ALPHA"]? = none → Means defs reg f x v →
      Means defs reg (.q ⟨.s "ALPHA" :: f :: rest⟩) (.q ⟨xs⟩) (.q ⟨vs⟩) →
      Means defs reg (.q ⟨.s "ALPHA" :: f :: rest⟩) (.q ⟨x :: xs⟩) (.q ⟨v :: vs⟩)
  | insertOne {fs : List V} {x : V} : defs["INSERT"]? = none → Means defs reg (.q ⟨.s "INSERT" :: fs⟩) (.q ⟨[x]⟩) x
  | insert {f x y w v : V} {rest ys : List V} : defs["INSERT"]? = none →
      Means defs reg (.q ⟨.s "INSERT" :: f :: rest⟩) (.q ⟨y :: ys⟩) w → Means defs reg f (.q #[x, w]) v →
      Means defs reg (.q ⟨.s "INSERT" :: f :: rest⟩) (.q ⟨x :: y :: ys⟩) v
  | whileStop {p x b : V} {rest : List V} : defs["WHILE"]? = none → Means defs reg p x b → isT b = false →
      Means defs reg (.q ⟨.s "WHILE" :: p :: rest⟩) x x
  | whileStep {p f x b y v : V} {rest : List V} : defs["WHILE"]? = none → Means defs reg p x b → isT b = true →
      Means defs reg f x y → Means defs reg (.q ⟨.s "WHILE" :: p :: f :: rest⟩) y v →
      Means defs reg (.q ⟨.s "WHILE" :: p :: f :: rest⟩) x v

/-! ## The evaluator at a form of any length

A form with fewer functions than its rule takes has the empty name in the place of one, which means nothing. -/

section forms
variable (defs : Defs) (reg : Reg)

theorem den_applyL {n : Nat} (h : defs["apply"]? = none) (f x : V) (rest : List V) :
    den defs reg (n + 1) (.s "apply") (.q ⟨f :: x :: rest⟩) = den defs reg n f x := by
  simp only [den, evE]
  rw [ev.eq_3]
  simp only [pure_bind]
  have hs : ¬ rest.length + 1 + 1 < 2 := by omega
  simp [h, pair, seq, hs]

theorem den_apply_none {n : Nat} (h : defs["apply"]? = none) {x : V} (hx : ∀ f y rest, x ≠ .q ⟨f :: y :: rest⟩) :
    den defs reg (n + 1) (.s "apply") x = none := by
  simp only [den, evE]
  rw [ev.eq_3]
  simp only [pure_bind]
  match x, hx with
  | .s _, _ => simp [h, pair, seq]; rfl
  | .n _, _ => simp [h, pair, seq]; rfl
  | .q ⟨[]⟩, _ => simp [h, pair, seq]; rfl
  | .q ⟨[_]⟩, _ => simp [h, pair, seq]; rfl
  | .q ⟨f :: y :: rest⟩, hx => exact absurd rfl (hx f y rest)

theorem den_empty (n : Nat) (x : V) : den defs reg n (.q ⟨[]⟩) x = none := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [den, evE]
    rw [ev.eq_4]
    simp only [pure_bind]
    simp
    rfl

theorem den_controlled {n : Nat} {f : V} (hf : ∀ name, f ≠ .s name) (fs : List V) (x : V) :
    den defs reg (n + 1) (.q ⟨f :: fs⟩) x = den defs reg n f (.q #[.q ⟨f :: fs⟩, x]) := by
  simp only [den, evE]
  rw [ev.eq_4]
  simp only [pure_bind]
  match f, hf with
  | .s name, hf => exact absurd rfl (hf name)
  | .n _, _ => simp
  | .q _, _ => simp

theorem den_unknown {n : Nat} {f : String} (hd : defs[f]? = none)
    (hf : f ∉ ["COMP", "COND", "ALPHA", "INSERT", "WHILE"]) (fs : List V) (x : V) :
    den defs reg (n + 1) (form f fs) x = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hd]
  all_goals (split <;> first
    | (rename_i he; first | exact absurd he h1 | exact absurd he h2 | exact absurd he h3 | exact absurd he h4 |
        exact absurd he h5)
    | rfl)

theorem den_condL {n : Nat} (hc : defs["COND"]? = none) (fs : List V) (x : V) :
    den defs reg (n + 1) (form "COND" fs) x =
      (den defs reg n (fs[0]?.getD default) x).bind fun b =>
        if isT b then den defs reg n (fs[1]?.getD default) x else den defs reg n (fs[2]?.getD default) x := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hc]
  rw [toOption_bind]
  show _ = (_ : Option V) >>= _
  congr 1
  funext b
  split <;> rfl

theorem den_alphaL {n : Nat} (ha : defs["ALPHA"]? = none) (fs : List V) (xs : List V) :
    den defs reg (n + 1) (form "ALPHA" fs) (.q ⟨xs⟩) =
      (xs.mapM (den defs reg n (fs[0]?.getD default))).map fun l => V.q l.toArray := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains ha, seq, toOption_map]
  rw [toOption_mapM]
  rfl

theorem den_alphaL_atom {n : Nat} (ha : defs["ALPHA"]? = none) (fs : List V) (x : V) (hx : ∀ xs, x ≠ .q xs) :
    den defs reg (n + 1) (form "ALPHA" fs) x = none := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  cases x with
  | q xs => exact absurd rfl (hx xs)
  | s _ => simp [not_contains ha, seq]; rfl
  | n _ => simp [not_contains ha, seq]; rfl

theorem den_insertL {n : Nat} (hi : defs["INSERT"]? = none) (fs : List V) (l : List V) :
    den defs reg (n + 1) (form "INSERT" fs) (.q l.toArray) = insL (den defs reg n) (fs[0]?.getD default) l := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hi, seq]
  cases l with
  | nil => rfl
  | cons x rest =>
    rw [ite_eq_right (List.cons_ne_nil x rest), fold_toOption _ _ _ _ (by simp),
      insL_foldO _ _ _ (List.cons_ne_nil x rest)]
    have hd : ((x :: rest).toArray.toList).take ((x :: rest).length - 1) = (x :: rest).dropLast := by
      rw [List.toList_toArray, List.dropLast_eq_take]
    have hl : (x :: rest)[(x :: rest).length - 1]?.getD default =
        (x :: rest).getLast (List.cons_ne_nil x rest) := by
      rw [List.getLast_eq_getElem]
      simp
    rw [hd, hl]
    rfl

theorem den_insertL_atom {n : Nat} (hi : defs["INSERT"]? = none) (fs : List V) (x : V) (hx : ∀ xs, x ≠ .q xs) :
    den defs reg (n + 1) (form "INSERT" fs) x = none := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  cases x with
  | q xs => exact absurd rfl (hx xs)
  | s _ => simp [not_contains hi, seq]; rfl
  | n _ => simp [not_contains hi, seq]; rfl

theorem den_whileL {n : Nat} (hw : defs["WHILE"]? = none) (fs : List V) (x : V) :
    den defs reg (n + 1) (form "WHILE" fs) x =
      itO (den defs reg n) (fs[0]?.getD default) (fs[1]?.getD default) n x := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hw]
  exact iterate_toOption _ _ _ n x

/-- The empty name means nothing: no definition has it and the platform registers none. -/
def Nameless : Prop := defs[""]? = none ∧ reg "" = none

theorem den_nameless (h : Nameless defs reg) (n : Nat) (x : V) : den defs reg n default x = none := by
  cases n with
  | zero => rfl
  | succ n =>
    show den defs reg (n + 1) (.s "") x = none
    rw [den_prim defs reg h.1 (by decide)]
    have : prim "" x = none := rfl
    simp only [primOr, this, h.2]
    rfl

end forms

/-! ## The rules are the evaluator -/

section agree
variable {defs : Defs} {reg : Reg}

/-- Each value the evaluator reaches has a derivation. -/
theorem means_of_den (h0 : Nameless defs reg) : ∀ (n : Nat) (f x v : V), den defs reg n f x = some v →
    Means defs reg f x v
  | 0, _, _, _ => nofun
  | n + 1, f, x, v => by
    have ih := means_of_den h0 n
    match f with
    | .n i =>
      intro h
      rw [den_sel] at h
      match x, h with
      | .s _, h => cases h
      | .n _, h => cases h
      | .q ⟨xs⟩, h =>
        have h := toOption_eq_some.mp h
        simp only [select, pure_bind] at h
        split at h
        · cases h
        · rename_i hr
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt, gt_iff_lt] at hr
          obtain ⟨s, rfl⟩ : ∃ s : Nat, i = s + 1 := ⟨(i - 1).toNat, by omega⟩
          have hs : s < xs.length := by
            have := hr.2
            simp only [List.size_toArray] at this
            omega
          refine .selector ?_
          have e : ((s : Int) + 1 - 1).toNat = s := by omega
          rw [e] at h
          injection h with h
          rw [← h]
          simp [List.getElem?_eq_getElem hs]
    | .s name =>
      intro h
      cases hd : defs[name]? with
      | some body =>
        rw [den_def defs reg hd] at h
        exact .definition hd (ih _ _ _ h)
      | none =>
        by_cases ha : name = "apply"
        · subst ha
          by_cases hx : ∃ g y rest, x = .q ⟨g :: y :: rest⟩
          · obtain ⟨g, y, rest, rfl⟩ := hx
            rw [den_applyL defs reg hd] at h
            exact .apply hd (ih _ _ _ h)
          · rw [den_apply_none defs reg hd fun g y rest he => hx ⟨g, y, rest, he⟩] at h
            cases h
        · rw [den_prim defs reg hd ha] at h
          have h := toOption_eq_some.mp h
          unfold primOr at h
          split at h
          · rename_i r hr
            exact .primitive hd ha (by rw [hr, h])
          · rename_i hr
            split at h
            · rename_i r hi
              exact .registered hd ha hr hi h
            · cases h
    | .q ⟨[]⟩ => rw [den_empty]; exact nofun
    | .q ⟨.n i :: fs⟩ =>
      intro h
      rw [den_controlled defs reg (fun _ he => by cases he)] at h
      exact .controlled (fun _ he => by cases he) (ih _ _ _ h)
    | .q ⟨.q g :: fs⟩ =>
      intro h
      rw [den_controlled defs reg (fun _ he => by cases he)] at h
      exact .controlled (fun _ he => by cases he) (ih _ _ _ h)
    | .q ⟨.s g :: fs⟩ =>
      intro h
      by_cases hg : defs.contains g = true
      · have e := den_meta defs reg (n := n) hg fs x
        exact .metacomposition hg (ih _ _ _ (e ▸ h))
      · have hd : defs[g]? = none := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, Bool.not_eq_true, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] at hg
          exact hg
        by_cases hk : g ∈ ["COMP", "COND", "ALPHA", "INSERT", "WHILE"]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl
          · replace h := (den_comp defs reg (n := n) hd fs x).symm.trans h
            clear hg
            induction fs generalizing v with
            | nil => cases h; exact .composeNone hd
            | cons f fs ihf =>
              simp only [compL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨y, hy, hv⟩ := h
              exact .compose hd (ihf y hy) (ih _ _ _ hv)
          · replace h := (den_condL defs reg (n := n) hd fs x).symm.trans h
            obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.mp h
            match fs, hb, hv with
            | [], hb, _ =>
              rw [show ([] : List V)[0]?.getD default = default from rfl, den_nameless defs reg h0] at hb
              cases hb
            | p :: fs, hb, hv =>
              by_cases hT : isT b = true
              · rw [ite_eq_left hT] at hv
                match fs, hv with
                | [], hv =>
                  rw [show [p][1]?.getD default = default from rfl, den_nameless defs reg h0] at hv
                  cases hv
                | f :: rest, hv => exact .conditionT hd (ih _ _ _ hb) hT (ih _ _ _ hv)
              · rw [ite_eq_right hT] at hv
                match fs, hv with
                | [], hv =>
                  rw [show [p][2]?.getD default = default from rfl, den_nameless defs reg h0] at hv
                  cases hv
                | [f], hv =>
                  rw [show [p, f][2]?.getD default = default from rfl, den_nameless defs reg h0] at hv
                  cases hv
                | f :: g :: rest, hv =>
                  exact .conditionF hd (ih _ _ _ hb) (Bool.not_eq_true _ ▸ hT) (ih _ _ _ hv)
          · by_cases hx : ∃ xs, x = .q xs
            · obtain ⟨⟨xs⟩, rfl⟩ := hx
              replace h := (den_alphaL defs reg (n := n) hd fs xs).symm.trans h
              obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
              clear h hg
              induction xs generalizing vs with
              | nil => cases hvs; exact .applyToAllNone hd
              | cons a xs iha =>
                simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
                  Option.some.injEq] at hvs
                obtain ⟨w, hw, ws, hws, rfl⟩ := hvs
                match fs, hw, iha ws hws with
                | [], hw, _ =>
                  rw [show ([] : List V)[0]?.getD default = default from rfl, den_nameless defs reg h0] at hw
                  cases hw
                | f :: rest, hw, hr => exact .applyToAll hd (ih _ _ _ hw) hr
            · exact nomatch (den_alphaL_atom defs reg (n := n) hd fs x fun xs he => hx ⟨xs, he⟩).symm.trans h
          · by_cases hx : ∃ xs, x = .q xs
            · obtain ⟨⟨xs⟩, rfl⟩ := hx
              replace h := (den_insertL defs reg (n := n) hd fs xs).symm.trans h
              clear hg
              induction xs generalizing v with
              | nil => cases h
              | cons a xs iha =>
                match xs, h, iha with
                | [], h, _ => cases h; exact .insertOne hd
                | y :: ys, h, iha =>
                  simp only [insL, Option.bind_eq_some_iff] at h
                  obtain ⟨w, hw, hv⟩ := h
                  match fs, hv, iha w hw with
                  | [], hv, _ =>
                    rw [show ([] : List V)[0]?.getD default = default from rfl, den_nameless defs reg h0] at hv
                    cases hv
                  | f :: rest, hv, hr => exact .insert hd hr (ih _ _ _ hv)
            · exact nomatch (den_insertL_atom defs reg (n := n) hd fs x fun xs he => hx ⟨xs, he⟩).symm.trans h
          · replace h := (den_whileL defs reg (n := n) hd fs x).symm.trans h
            clear hg
            have loop : ∀ (k : Nat) (x : V),
                itO (den defs reg n) (fs[0]?.getD default) (fs[1]?.getD default) k x = some v →
                Means defs reg (.q ⟨.s "WHILE" :: fs⟩) x v := by
              intro k
              induction k with
              | zero => intro x h; cases h
              | succ k ihk =>
                intro x h
                simp only [itO, Option.bind_eq_some_iff] at h
                obtain ⟨b, hb, h⟩ := h
                match fs, hb, h, ihk with
                | [], hb, _, _ =>
                  rw [show ([] : List V)[0]?.getD default = default from rfl, den_nameless defs reg h0] at hb
                  cases hb
                | p :: fs, hb, h, ihk =>
                  by_cases hT : isT b = true
                  · rw [ite_eq_left hT] at h
                    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
                    match fs, hy, h, ihk with
                    | [], hy, _, _ =>
                      rw [show [p][1]?.getD default = default from rfl, den_nameless defs reg h0] at hy
                      cases hy
                    | f :: rest, hy, h, ihk => exact .whileStep hd (ih _ _ _ hb) hT (ih _ _ _ hy) (ihk y h)
                  · rw [ite_eq_right hT] at h
                    cases h
                    exact .whileStop hd (ih _ _ _ hb) (Bool.not_eq_true _ ▸ hT)
            exact loop n x h
        · exact nomatch (den_unknown defs reg (n := n) hd hk fs x).symm.trans h

/-- Each derivation's value is one the evaluator reaches. -/
theorem den_of_means {f x v : V} (h : Means defs reg f x v) : ∃ n, den defs reg n f x = some v := by
  induction h with
  | @selector s xs v hs =>
    refine ⟨1, ?_⟩
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    rw [den_sel]
    exact select_list xs s hl
  | definition hd _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by rw [den_def defs reg hd]; exact hn⟩
  | apply hd _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by rw [den_applyL defs reg hd]; exact hn⟩
  | primitive hd ha hp => exact ⟨1, by rw [den_prim defs reg hd ha]; simp only [primOr, hp]; rfl⟩
  | registered hd ha hp hr hv => exact ⟨1, by rw [den_prim defs reg hd ha]; simp only [primOr, hp, hr, hv]; rfl⟩
  | metacomposition hc _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, (den_meta defs reg hc _ _).trans hn⟩
  | controlled hf _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, (den_controlled defs reg hf _ _).trans hn⟩
  | composeNone hc => exact ⟨1, (den_comp defs reg hc [] _).trans rfl⟩
  | @compose f fs x y v hc _ _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    cases n with
    | zero => cases hn
    | succ n =>
      replace hn := (den_comp defs reg hc fs x).symm.trans hn
      refine ⟨max n m + 1, (den_comp defs reg hc (f :: fs) x).trans ?_⟩
      simp only [compL, Option.bind_eq_bind, Option.bind_eq_some_iff]
      exact ⟨y, compL_le (fun f x v h => den_le defs reg (Nat.le_max_left n m) h) fs x y hn,
        den_le defs reg (Nat.le_max_right n m) hm⟩
  | conditionT hc _ hT _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    refine ⟨max n m + 1, (den_condL defs reg hc _ _).trans (Option.bind_eq_some_iff.mpr
      ⟨_, den_le defs reg (Nat.le_max_left n m) hn, ?_⟩)⟩
    rw [ite_eq_left hT]
    exact den_le defs reg (Nat.le_max_right n m) hm
  | conditionF hc _ hT _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    refine ⟨max n m + 1, (den_condL defs reg hc _ _).trans (Option.bind_eq_some_iff.mpr
      ⟨_, den_le defs reg (Nat.le_max_left n m) hn, ?_⟩)⟩
    rw [ite_eq_right (by simp [hT])]
    exact den_le defs reg (Nat.le_max_right n m) hm
  | applyToAllNone hc => exact ⟨1, (den_alphaL defs reg hc _ []).trans rfl⟩
  | @applyToAll f x v rest xs vs hc _ _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    cases m with
    | zero => cases hm
    | succ m =>
      replace hm := (den_alphaL defs reg hc (f :: rest) xs).symm.trans hm
      obtain ⟨ws, hws, he⟩ := Option.map_eq_some_iff.mp hm
      injection he with he
      have he : ws = vs := congrArg Array.toList he
      subst he
      refine ⟨max n m + 1, (den_alphaL defs reg hc (f :: rest) (x :: xs)).trans ?_⟩
      have h1 := den_le defs reg (Nat.le_max_left n m) hn
      have h2 := Rising.mapM (fun a => den_rising defs reg f a) xs |>.le (Nat.le_max_right n m) hws
      simp only [List.getElem?_cons_zero, Option.getD_some] at h2 ⊢
      simp only [List.mapM_cons, h1, Option.bind_eq_bind, Option.bind_some, h2, Option.pure_def, Option.map_some]
  | insertOne hc => exact ⟨1, (den_insertL defs reg hc _ [_]).trans rfl⟩
  | @insert f x y w v rest ys hc _ _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    cases n with
    | zero => cases hn
    | succ n =>
      replace hn := (den_insertL defs reg hc (f :: rest) (y :: ys)).symm.trans hn
      refine ⟨max n m + 1, (den_insertL defs reg hc (f :: rest) (x :: y :: ys)).trans ?_⟩
      simp only [insL, Option.bind_eq_some_iff]
      refine ⟨w, ?_, den_le defs reg (Nat.le_max_right n m) hm⟩
      exact Rising.insL (fun f x => den_rising defs reg f x) _ (y :: ys) |>.le (Nat.le_max_left n m) hn
  | whileStop hc _ hT ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1 + 1, (den_whileL defs reg hc _ _).trans ?_⟩
    simp only [itO, Option.bind_eq_some_iff]
    exact ⟨_, den_le defs reg (Nat.le_succ n) hn, by rw [ite_eq_right (by simp [hT])]⟩
  | @whileStep p f x b y v rest hc _ hT _ _ ih1 ih2 ih3 =>
    obtain ⟨n, hn⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    obtain ⟨k, hk⟩ := ih3
    cases k with
    | zero => cases hk
    | succ k =>
      replace hk := (den_whileL defs reg hc (p :: f :: rest) y).symm.trans hk
      let N := max n (max m k) + 1
      refine ⟨N + 1, (den_whileL defs reg hc (p :: f :: rest) x).trans ?_⟩
      show itO (den defs reg N) p f (max n (max m k) + 1) x = some v
      simp only [itO, Option.bind_eq_some_iff]
      refine ⟨b, den_le defs reg (by omega) hn, ?_⟩
      rw [ite_eq_left hT]
      refine Option.bind_eq_some_iff.mpr ⟨y, den_le defs reg (by omega) hm, ?_⟩
      exact itO_le (fun f x v hv => den_le defs reg (by omega) hv) p f k _ (by omega) y v hk

/-- THE EVALUATOR IS THE RULES: the mu answers v at f and x, at some depth, exactly where the rules give f:x the value
v. So where no rule does, f:x is ⊥: the mu stops with an error or does not stop. -/
theorem means_iff (h0 : Nameless defs reg) {f x v : V} : Means defs reg f x v ↔ Den defs reg f x = some v :=
  ⟨fun h => (Den_eq_some defs reg).mpr (den_of_means h),
    fun h => let ⟨n, hn⟩ := (Den_eq_some defs reg).mp h; means_of_den h0 n f x v hn⟩

end agree
end Rules
