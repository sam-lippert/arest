import LambdaHost.Algebra
/-
AN APP'S LAMBDA WITH EACH FORM IT REPEATS WRITTEN ONCE. The forms an app's DEFs are written from repeat one another: the
closing of each stratum stands in the create, the local create, the judged write and the model alike, and each
constraint's check in each write that asks it. A name a DEF gives a form denotes what the form denotes (Den_def,
Backus's DEFS), so the census writes such a form once, as a DEF of its own, and calls it by name at each place
it recurs, at the places a function stands: each argument of COMP and of CONS, COND's three, ALPHA's and INSERT's one
and WHILE's two. Data, CONST's argument, and a form of any other head, which its definition reads, are written as they
are.

Each form's meaning reads its arguments only by their meanings (Den_args): COMP's, CONS's, COND's and ALPHA's by
Den_comp, Den_cons, Den_cond and Den_alpha, INSERT's on a sequence by Den_insert and on anything else as ⊥, and WHILE's
(Den_while_congr) because each fuel's loop of one is reached, at some fuel, by the loop of the other (itO_den). So a
form with a name in the place of a function means what it meant, under any definition table that holds the name's body,
leaves COMP, COND, ALPHA, INSERT and WHILE to the mu and holds lambda/base's CONS and CONST (Base); Core.Written proves
it of everything the writer below writes.

A list of functions is written as one CONS of them all. The core builds it function by function, apndl of the first and
the list of the rest, so a list of n functions nests n deep, and a host that evaluates by its own stack runs out of it.
listed reads each such construction as the CONS it means (Den_listed), which nests one deep and appends nothing.

A key is looked up in a table by theta:at_key, and a table is a function from a key's text to its rows (Core.FP: treeO).
Where the table is a constant, listed applies it instead (Den_tabled): the table then stands where a function does, so
its halves and its rows have names of their own, a host reads those on the way to the key that is asked for, and two
tables that differ in one row are written alike but for that row and the conditions above it.

shareV is the census's writer: it reads a definition bottom up and names each form that stands where a function does and
is left with cut values or more, its own forms so named. A form's name is its hash, so a form has one name in whatever
definition and in whatever compile it stands, and what is written of a definition depends on that definition alone
(rowsOf). Definitions are written side by side and put together by name (joined). A definition holds fewer than cut
values for each function it calls, so a host that reads a definition when it is first applied reads what a call uses.
-/

namespace Core
open Mu Algebra

/-- A form's arguments with each function among them read by u: each argument of COMP and of CONS, COND's three, ALPHA's
and INSERT's one and WHILE's two; none for a form of any other head or of another count of arguments. -/
def overForm (u : V → V) : List V → Option V
  | .s h :: as =>
    if h == "COMP" || h == "CONS" then some (form h (as.map u))
    else match as with
      | [p, f, g] => if h == "COND" then some (form h [u p, u f, u g]) else none
      | [p, g] => if h == "WHILE" then some (form h [u p, u g]) else none
      | [f] => if h == "ALPHA" || h == "INSERT" then some (form h [u f]) else none
      | _ => none
  | _ => none

theorem overForm_some {u : V → V} {l : List V} {v : V} (h : overForm u l = some v) :
    ∃ f as, l = .s f :: as ∧ v = form f (as.map u) ∧ (overForm id (.s f :: as)).isSome = true := by
  match l, h with
  | [], h => simp [overForm] at h
  | .n _ :: _, h => simp [overForm] at h
  | .q _ :: _, h => simp [overForm] at h
  | .s f :: as, h =>
    refine ⟨f, as, rfl, ?_⟩
    simp only [overForm] at h ⊢
    split at h
    · rename_i hc
      injection h with h
      simp [hc, h]
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split at h <;> first
        | (split at h <;> first | (rename_i hd; injection h with h; simp [hd, h]) | cases h)
        | cases h

theorem insL_den (defs : Defs) (reg : Reg) {f g : V} (h : Den defs reg f = Den defs reg g) :
    ∀ l : List V, insL (Den defs reg) f l = insL (Den defs reg) g l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by simp only [insL, insL_den defs reg h (y :: l), h]

theorem den_insert_atom (defs : Defs) (reg : Reg) {n : Nat} (hi : defs["INSERT"]? = none) (f x : V)
    (hx : ∀ xs, x ≠ .q xs) : den defs reg (n + 1) (form "INSERT" [f]) x = none := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  cases x with
  | q xs => exact absurd rfl (hx xs)
  | s _ => simp [not_contains hi, seq]; rfl
  | n _ => simp [not_contains hi, seq]; rfl

/-- INSERT on anything but a sequence is ⊥. -/
theorem Den_insert_atom (defs : Defs) (reg : Reg) (hi : defs["INSERT"]? = none) (f x : V) (hx : ∀ xs, x ≠ .q xs) :
    Den defs reg (form "INSERT" [f]) x = none := by
  rw [Den_succ]
  simp only [den_insert_atom defs reg hi f x hx]
  exact lim_const _

/-- A loop of p₁ and g₁ some fuel reaches is reached, at some fuel, by the loop of p₂ and g₂ where these mean what
those mean. -/
theorem itO_den (defs : Defs) (reg : Reg) {p₁ g₁ p₂ g₂ : V} (hp : Den defs reg p₁ = Den defs reg p₂)
    (hg : Den defs reg g₁ = Den defs reg g₂) (m : Nat) :
    ∀ k v w, itO (den defs reg m) p₁ g₁ k v = some w → ∃ M, itO (den defs reg M) p₂ g₂ k v = some w
  | 0, _, _, h => nomatch h
  | k + 1, v, w, h => by
    simp only [itO, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    have hb' : Den defs reg p₂ v = some b := by rw [← hp]; exact (Den_eq_some defs reg).mpr ⟨m, hb⟩
    obtain ⟨m₁, h₁⟩ := (Den_eq_some defs reg).mp hb'
    cases hT : isT b with
    | false =>
      simp only [hT, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨m₁, ?_⟩
      simp only [itO, Option.bind_eq_some_iff]
      exact ⟨b, h₁, by simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact h⟩
    | true =>
      simp only [hT, ↓reduceIte] at h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      have hy' : Den defs reg g₂ v = some y := by rw [← hg]; exact (Den_eq_some defs reg).mpr ⟨m, hy⟩
      obtain ⟨m₂, h₂⟩ := (Den_eq_some defs reg).mp hy'
      obtain ⟨M₃, h₃⟩ := itO_den defs reg hp hg m k y w h
      refine ⟨max m₁ (max m₂ M₃), ?_⟩
      simp only [itO, Option.bind_eq_some_iff]
      refine ⟨b, den_le defs reg (by omega) h₁, ?_⟩
      simp only [hT, ↓reduceIte]
      exact Option.bind_eq_some_iff.mpr ⟨y, den_le defs reg (by omega) h₂,
        itO_le (fun _ _ _ hv => den_le defs reg (by omega) hv) p₂ g₂ k k (Nat.le_refl k) y w h₃⟩

theorem Den_while_le (defs : Defs) (reg : Reg) (hw : defs["WHILE"]? = none) {p₁ g₁ p₂ g₂ : V}
    (hp : Den defs reg p₁ = Den defs reg p₂) (hg : Den defs reg g₁ = Den defs reg g₂) (x w : V)
    (h : Den defs reg (form "WHILE" [p₁, g₁]) x = some w) : Den defs reg (form "WHILE" [p₂, g₂]) x = some w := by
  obtain ⟨N, hN⟩ := (Den_eq_some defs reg).mp h
  cases N with
  | zero => exact nomatch hN
  | succ m =>
    rw [den_while defs reg hw] at hN
    obtain ⟨M, hM⟩ := itO_den defs reg hp hg m m x w hN
    refine (Den_eq_some defs reg).mpr ⟨max M m + 1, ?_⟩
    rw [den_while defs reg hw]
    exact itO_le (fun _ _ _ hv => den_le defs reg (by omega) hv) p₂ g₂ m (max M m) (by omega) x w hM

/-- A WHILE whose test and body mean what another's do means what it does. -/
theorem Den_while_congr (defs : Defs) (reg : Reg) (hw : defs["WHILE"]? = none) {p₁ g₁ p₂ g₂ : V}
    (hp : Den defs reg p₁ = Den defs reg p₂) (hg : Den defs reg g₁ = Den defs reg g₂) :
    Den defs reg (form "WHILE" [p₁, g₁]) = Den defs reg (form "WHILE" [p₂, g₂]) := by
  funext x
  exact opt_ext fun w => ⟨Den_while_le defs reg hw hp hg x w, Den_while_le defs reg hw hp.symm hg.symm x w⟩

/-! ## A form means what its functions mean -/

section forms
variable (defs : Defs) (reg : Reg)

theorem compL_means : ∀ (as bs : List V), as.map (Den defs reg) = bs.map (Den defs reg) → ∀ x,
    compL (Den defs reg) as x = compL (Den defs reg) bs x
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, x => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    simp only [compL, compL_means as bs h.2 x, h.1]

theorem mapM_means : ∀ (as bs : List V), as.map (Den defs reg) = bs.map (Den defs reg) → ∀ x,
    (as.mapM fun f => Den defs reg f x) = bs.mapM fun f => Den defs reg f x
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, x => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    simp only [List.mapM_cons, mapM_means as bs h.2 x, h.1]

/-- A form overForm knows, with other functions in the place of its own that mean what they mean, means what it did. -/
theorem Den_args (hb : Base defs) (hi : defs["INSERT"]? = none) (hw : defs["WHILE"]? = none) {h : String}
    {as bs : List V} (hq : (overForm id (.s h :: as)).isSome = true)
    (hm : as.map (Den defs reg) = bs.map (Den defs reg)) :
    Den defs reg (.q ⟨.s h :: as⟩) = Den defs reg (.q ⟨.s h :: bs⟩) := by
  have hl : as.length = bs.length := by simpa using congrArg List.length hm
  show Den defs reg (form h as) = Den defs reg (form h bs)
  simp only [overForm] at hq
  by_cases hc : (h == "COMP" || h == "CONS") = true
  · funext x
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · rw [beq_iff_eq] at hc
      subst hc
      rw [Den_comp defs reg hb.comp, Den_comp defs reg hb.comp]
      exact compL_means defs reg as bs hm x
    · rw [beq_iff_eq] at hc
      subst hc
      rw [Den_cons reg hb, Den_cons reg hb, mapM_means defs reg as bs hm x]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hq
    match as, bs, hl, hm, hq with
    | [p, f, g], [p', f', g'], _, hm, hq =>
      by_cases hd : (h == "COND") = true
      · rw [beq_iff_eq] at hd
        subst hd
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
        funext x
        rw [Den_cond defs reg hb.cond, Den_cond defs reg hb.cond, hm.1, hm.2.1, hm.2.2]
      · simp [hd] at hq
    | [p, g], [p', g'], _, hm, hq =>
      by_cases hd : (h == "WHILE") = true
      · rw [beq_iff_eq] at hd
        subst hd
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
        exact Den_while_congr defs reg hw hm.1 hm.2
      · simp [hd] at hq
    | [f], [f'], _, hm, hq =>
      by_cases hd : (h == "ALPHA" || h == "INSERT") = true
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
        funext x
        rcases Bool.or_eq_true_iff.mp hd with hd | hd
        · rw [beq_iff_eq] at hd
          subst hd
          cases x with
          | q ys => rw [Den_alpha defs reg hb.alpha, Den_alpha defs reg hb.alpha, hm]
          | s _ =>
            rw [Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h),
              Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h)]
          | n _ =>
            rw [Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h),
              Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h)]
        · rw [beq_iff_eq] at hd
          subst hd
          cases x with
          | q ys =>
            show Den defs reg (form "INSERT" [f]) (.q ys.toList.toArray) =
              Den defs reg (form "INSERT" [f']) (.q ys.toList.toArray)
            rw [Den_insert defs reg hi, Den_insert defs reg hi]
            exact insL_den defs reg hm ys.toList
          | s _ =>
            rw [Den_insert_atom defs reg hi _ _ (fun _ h => by cases h),
              Den_insert_atom defs reg hi _ _ (fun _ h => by cases h)]
          | n _ =>
            rw [Den_insert_atom defs reg hi _ _ (fun _ h => by cases h),
              Den_insert_atom defs reg hi _ _ (fun _ h => by cases h)]
      · simp [hd] at hq
    | [], [], _, _, hq => simp at hq
    | _ :: _ :: _ :: _ :: _, _, _, _, hq => simp at hq

end forms

/-- A form whose functions are read by u, where u keeps what each means, means what the form does. -/
theorem Den_overForm (defs : Defs) (reg : Reg) (hb : Base defs) (hi : defs["INSERT"]? = none)
    (hw : defs["WHILE"]? = none) (u : V → V) (hu : ∀ a, Den defs reg (u a) = Den defs reg a) (l : List V) (v' : V)
    (h : overForm u l = some v') : Den defs reg v' = Den defs reg (.q l.toArray) := by
  obtain ⟨f, as, rfl, rfl, hq⟩ := overForm_some h
  refine (Den_args defs reg hb hi hw hq ?_).symm
  rw [List.map_map]
  exact List.map_congr_left fun a _ => (hu a).symm

/-! ## Lists of functions -/

/-- The functions a construction lists: CONS's arguments, and none for the empty sequence. -/
def listOf? : V → Option (List V)
  | .q xs => match xs.toList with
    | .s "CONS" :: gs => some gs
    | [.s "CONST", .q ys] => if ys.isEmpty then some [] else none
    | _ => none
  | _ => none

/-- apndl of a function and a construction, as the construction with the function first. -/
def consOf (v : V) : V :=
  match v with
  | .q xs => match xs.toList with
    | [.s "COMP", .s "apndl", .q ys] => match ys.toList with
      | [.s "CONS", f, g] => match listOf? g with
        | some gs => form "CONS" (f :: gs)
        | none => v
      | _ => v
    | _ => v
  | _ => v

/-- The same, asked before any of the value is copied: none where it is no apndl of two functions. -/
def consV? (v : V) : Option V :=
  match v with
  | .q xs => match xs[1]? with
    | some (V.s k) => if xs.size == 3 && k == "apndl" then some (consOf v) else none
    | _ => none
  | _ => none

def consV (v : V) : V := (consV? v).getD v

/-- What theta:at_key is in lambda/base: the keyed rows applied to the key's text. -/
def atKeyBody : V := form "COMP" [.s "apply", form "CONS" [.n 2, form "COMP" [.s "rmap:vtext", .n 1]]]

/-- What theta:has_key is there: whether that answers a row. -/
def hasKeyBody : V := form "COMP" [.s "not", .s "null", .s "theta:at_key"]

/-- A key looked up in a constant table of more than one key, as the table applied to the key's text. -/
def tableV (v : V) : V :=
  match v with
  | .q ⟨[.s "COMP", .s "theta:has_key", .q ⟨[.s "CONS", key, .q ⟨[.s "CONST", .q ⟨.s "COND" :: rest⟩]⟩]⟩]⟩ =>
    form "COMP" [.s "not", .s "null", .q ⟨.s "COND" :: rest⟩, .s "rmap:vtext", key]
  | .q ⟨[.s "COMP", .s "theta:at_key", .q ⟨[.s "CONS", key, .q ⟨[.s "CONST", .q ⟨.s "COND" :: rest⟩]⟩]⟩]⟩ =>
    form "COMP" [.q ⟨.s "COND" :: rest⟩, .s "rmap:vtext", key]
  | _ => v

/-- A value with each list of functions one construction (consV) and each constant table applied (tableV), k levels
deep. -/
def listed : Nat → V → V
  | k + 1, .q xs => tableV <| consV ((overForm (listed k) xs.toList).getD (.q xs))
  | _, v => v

theorem listOf?_den (defs : Defs) (reg : Reg) (hb : Base defs) {g : V} {gs : List V} (h : listOf? g = some gs) (x : V) :
    Den defs reg g x = (gs.mapM fun f => Den defs reg f x).map fun l => V.q l.toArray := by
  unfold listOf? at h
  split at h
  · rename_i xs
    split at h
    · rename_i e
      injection h with h
      subst h
      rw [show V.q xs = form "CONS" _ by rw [form, ← e, Array.toArray_toList], Den_cons reg hb]
    · rename_i ys e
      split at h
      · rename_i hy
        injection h with h
        subst h
        rw [show V.q xs = form "CONST" [.q ys] by rw [form, ← e, Array.toArray_toList], Den_const reg hb,
          Array.isEmpty_iff.mp hy]
        rfl
      · cases h
    · cases h
  · cases h

theorem Den_consOf (defs : Defs) (reg : Reg) (hb : Base defs) (ha : defs["apndl"]? = none) (v : V) :
    Den defs reg (consOf v) = Den defs reg v := by
  unfold consOf
  split
  · rename_i xs
    split
    · rename_i ys e
      split
      · rename_i f g e'
        split
        · rename_i gs hg
          funext x
          rw [show V.q xs = form "COMP" [.s "apndl", form "CONS" [f, g]] by
            rw [form, form, ← e', Array.toArray_toList, ← e]]
          rw [Den_comp defs reg hb.comp, Den_cons reg hb]
          simp only [compL, Option.bind_eq_bind, Option.bind_some]
          rw [Den_cons reg hb]
          simp only [List.mapM_cons, List.mapM_nil, listOf?_den defs reg hb hg x]
          cases Den defs reg f x with
          | none => rfl
          | some a =>
            cases gs.mapM (fun f => Den defs reg f x) with
            | none => rfl
            | some as =>
              simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]
              rw [Den_prim defs reg ha (by decide)]
              simp [primOr, prim, pair, seq]
        · rfl
      · rfl
    · rfl
  · rfl

theorem Den_consV (defs : Defs) (reg : Reg) (hb : Base defs) (ha : defs["apndl"]? = none) (v : V) :
    Den defs reg (consV v) = Den defs reg v := by
  unfold consV consV?
  split
  · split
    · split
      · rw [Option.getD_some]
        exact Den_consOf defs reg hb ha _
      · rfl
    · rfl
  · rfl

/-- A key looked up in a constant is the constant applied to the key's text. -/
theorem Den_atKey (defs : Defs) (reg : Reg) (hb : Base defs) (hk : defs["theta:at_key"]? = some atKeyBody)
    (key ix x : V) : ((Den defs reg (form "CONS" [key, form "CONST" [ix]]) x).bind (Den defs reg (.s "theta:at_key"))) =
      ((Den defs reg key x).bind (Den defs reg (.s "rmap:vtext"))).bind (Den defs reg ix) := by
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Den_const reg hb]
  cases Den defs reg key x with
  | none => rfl
  | some y =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]
    rw [Den_def defs reg hk, atKeyBody, Den_comp defs reg hb.comp]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [Den_cons reg hb]
    simp only [List.mapM_cons, List.mapM_nil, Den_comp defs reg hb.comp, compL, Option.bind_eq_bind, Option.bind_some,
      Den_sel, select]
    cases ht : Den defs reg (.s "rmap:vtext") y with
    | none => simp [ht]
    | some t =>
      simp [ht]
      exact Den_apply defs reg hb.apply ix t

/-- A constant table applied means what the look-up in it does. -/
theorem Den_tabled (defs : Defs) (reg : Reg) (hb : Base defs) (hk : defs["theta:at_key"]? = some atKeyBody)
    (hh : defs["theta:has_key"]? = some hasKeyBody) (v : V) : Den defs reg (tableV v) = Den defs reg v := by
  unfold tableV
  split
  · rename_i key rest
    funext x
    show Den defs reg (form "COMP" [.s "not", .s "null", .q ⟨.s "COND" :: rest⟩, .s "rmap:vtext", key]) x =
      Den defs reg (form "COMP" [.s "theta:has_key", form "CONS" [key, form "CONST" [.q ⟨.s "COND" :: rest⟩]]]) x
    rw [Den_comp defs reg hb.comp, Den_comp defs reg hb.comp]
    have h := Den_atKey defs reg hb hk key (.q ⟨.s "COND" :: rest⟩) x
    simp only [compL, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc] at h ⊢
    rw [Den_def defs reg hh, hasKeyBody]
    simp only [← Option.bind_assoc] at h ⊢
    rw [← h]
    cases Den defs reg (form "CONS" [key, form "CONST" [.q ⟨.s "COND" :: rest⟩]]) x with
    | none => rfl
    | some y =>
      simp only [Option.bind_some]
      rw [Den_comp defs reg hb.comp]
      simp only [compL, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc]
  · rename_i key rest
    funext x
    show Den defs reg (form "COMP" [.q ⟨.s "COND" :: rest⟩, .s "rmap:vtext", key]) x =
      Den defs reg (form "COMP" [.s "theta:at_key", form "CONS" [key, form "CONST" [.q ⟨.s "COND" :: rest⟩]]]) x
    rw [Den_comp defs reg hb.comp, Den_comp defs reg hb.comp]
    have h := Den_atKey defs reg hb hk key (.q ⟨.s "COND" :: rest⟩) x
    simp only [compL, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc] at h ⊢
    exact h.symm
  · rfl

/-- A value with each list of functions one construction and each constant table applied means what the value does. -/
theorem Den_listed (defs : Defs) (reg : Reg) (hb : Base defs) (hi : defs["INSERT"]? = none)
    (hw : defs["WHILE"]? = none) (ha : defs["apndl"]? = none) (ht : defs["theta:at_key"]? = some atKeyBody)
    (hh : defs["theta:has_key"]? = some hasKeyBody) : ∀ k v, Den defs reg (listed k v) = Den defs reg v
  | 0, .s _ => rfl
  | 0, .n _ => rfl
  | 0, .q _ => rfl
  | _ + 1, .s _ => rfl
  | _ + 1, .n _ => rfl
  | k + 1, .q xs => by
    rw [listed, Den_tabled defs reg hb ht hh, Den_consV defs reg hb ha]
    cases hq : overForm (listed k) xs.toList with
    | none => rfl
    | some v' => exact Den_overForm defs reg hb hi hw (listed k) (Den_listed defs reg hb hi hw ha ht hh k) xs.toList v' hq

/-! ## The census's writer -/

/-- A value's hash, read bottom up. -/
partial def hashV : V → UInt64
  | .s s => mixHash 11 (hash s)
  | .n i => mixHash 13 (hash i)
  | .q xs => xs.foldl (fun h c => mixHash h (hashV c)) 17

/-- What is left of a number once one is taken for each value in v: none where v is of so many values or more. -/
partial def restV : Nat → V → Nat
  | 0, _ => 0
  | n + 1, .q xs => xs.foldl restV n
  | n + 1, _ => n

/-- Whether a value is a form each of whose arguments stands where a function does, as overForm reads it. -/
def isForm : List V → Bool
  | .s h :: as =>
    if h == "COMP" || h == "CONS" then true
    else match as with
      | [_, _, _] => h == "COND"
      | [_, _] => h == "WHILE"
      | [_] => h == "ALPHA" || h == "INSERT"
      | _ => false
  | _ => false

theorem isForm_eq (xs : List V) : isForm xs = (overForm id xs).isSome := by
  match xs with
  | [] => rfl
  | .n _ :: _ => rfl
  | .q _ :: _ => rfl
  | .s h :: as =>
    simp only [isForm, overForm]
    split
    · rfl
    · split <;> first
        | rfl
        | (split <;> rename_i hh <;> simp [hh])

theorem overForm_form (u : V → V) {h : String} {as : List V} (hf : isForm (.s h :: as) = true) :
    overForm u (.s h :: as) = some (form h (as.map u)) := by
  simp only [isForm] at hf
  simp only [overForm]
  split
  · rfl
  · rename_i hc
    rw [ite_eq_right hc] at hf
    split at hf <;> simp_all

theorem overForm_other (u : V → V) {l : List V} (hf : ¬isForm l = true) : overForm u l = none := by
  cases h : overForm u l with
  | none => rfl
  | some v =>
    obtain ⟨f, as, rfl, _, hs⟩ := overForm_some h
    exact absurd ((isForm_eq _).trans hs) hf

/-- Whether a sequence is a form each of whose arguments stands where a function does (isForm), its members asked in
place. -/
def isFormA (xs : Array V) : Bool :=
  match xs[0]? with
  | some (V.s h) =>
    if h == "COMP" || h == "CONS" then true
    else match xs.size with
      | 4 => h == "COND"
      | 3 => h == "WHILE"
      | 2 => h == "ALPHA" || h == "INSERT"
      | _ => false
  | _ => false

theorem isFormA_eq (xs : Array V) : isFormA xs = isForm xs.toList := by
  rcases xs with ⟨xs⟩
  match xs with
  | [] => rfl
  | .n _ :: _ => simp [isFormA, isForm]
  | .q _ :: _ => simp [isFormA, isForm]
  | [.s h] => simp [isFormA, isForm]
  | [.s h, _] => simp [isFormA, isForm]
  | [.s h, _, _] => simp [isFormA, isForm]
  | [.s h, _, _, _] => simp [isFormA, isForm]
  | .s h :: _ :: _ :: _ :: _ :: _ => simp [isFormA, isForm]

/-- consOf, the function put into the construction where that stands. -/
def consOfFast (v : V) : V :=
  match v with
  | .q xs => match xs.toList with
    | [.s "COMP", .s "apndl", .q ys] => match ys.toList with
      | [.s "CONS", f, .q gs] => match gs[0]? with
        | some (V.s "CONS") => .q (gs.insertIdxIfInBounds 1 f)
        | _ => consOf v
      | _ => consOf v
    | _ => consOf v
  | _ => consOf v

@[csimp] theorem consOf_eq_consOfFast : @consOf = @consOfFast := by
  funext v
  unfold consOfFast
  split
  · rename_i xs
    split
    · rename_i ys e
      split
      · rename_i f gs e'
        split
        · rename_i h0
          rcases gs with ⟨gs⟩
          cases gs with
          | nil => simp at h0
          | cons g gs =>
            obtain rfl : g = .s "CONS" := by simpa using h0
            have put : (⟨.s "CONS" :: gs⟩ : Array V).insertIdxIfInBounds 1 f = ⟨.s "CONS" :: f :: gs⟩ := by
              have h1 : 1 ≤ (⟨.s "CONS" :: gs⟩ : Array V).size := by simp
              rw [Array.insertIdxIfInBounds, dite_cond_eq_true (eq_true h1)]
              apply Array.ext'
              simp [Array.toList_insertIdx]
            simp only [consOf, e, e', listOf?, form, put]
        · rfl
      · rfl
    · rfl
  · rfl

/-- tableV, the names asked before any of the value is taken apart. -/
def tableFast (v : V) : V :=
  match v with
  | .q xs => match xs[1]? with
    | some (V.s k) => if k == "theta:at_key" || k == "theta:has_key" then tableV v else v
    | _ => v
  | _ => v

@[csimp] theorem tableV_eq_tableFast : @tableV = @tableFast := by
  funext v
  unfold tableFast
  split
  · rename_i xs
    split
    · rename_i k h1
      split
      · rfl
      · rename_i hk
        unfold tableV
        split
        all_goals first
          | rfl
          | (rename_i h; injection h with h; subst h; simp at h1; simp [← h1] at hk)
    · rename_i h1
      unfold tableV
      split
      all_goals first
        | rfl
        | (rename_i h; injection h with h; subst h; simp at h1)
  · rename_i h
    unfold tableV
    split
    all_goals first
      | rfl
      | exact absurd rfl (h _)

/-- listed, each member changed where it stands. -/
def listedFast : Nat → V → V
  | k + 1, .q xs => tableV (if isFormA xs then consV (.q (xs.map (listedFast k))) else consV (.q xs))
  | _, v => v

theorem listed_atom (k : Nat) (s : String) : listed k (.s s) = .s s := by cases k <;> rfl

@[csimp] theorem listed_eq_listedFast : @listed = @listedFast := by
  funext k
  induction k with
  | zero => funext v; cases v <;> rfl
  | succ k ih =>
    funext v
    cases v with
    | s _ => rfl
    | n _ => rfl
    | q xs =>
      rw [listed, listedFast, isFormA_eq, ← ih]
      split
      · rename_i h
        rcases xs with ⟨xs⟩
        match xs, h with
        | .s f :: as, h =>
          rw [overForm_form _ h, Option.getD_some, form]
          simp [listed_atom]
      · rename_i h
        rw [overForm_other _ h]; rfl

/-- A number's digits to the base 16, without zeros before them. -/
def hex (h : UInt64) : String := Id.run do
  let mut out := ""
  let mut shift : UInt64 := 64
  for _ in [0:16] do
    shift := shift - 4
    let d := (h >>> shift) &&& 15
    if d != 0 || out != "" || shift == 0 then out := out.push (Nat.digitChar d.toNat)
  return out

#guard [0, 9, 10, 255, 4096, 0xfedcba9876543210, 0x0123456789abcdef].all fun h : UInt64 =>
  hex h == String.ofList (Nat.toDigits 16 h.toNat)

/-- The name of a form: its hash, and which body of that hash it is where there are several. -/
def formName (h : UInt64) (k : Nat) : String :=
  "app:f" ++ hex h ++ if k = 0 then "" else s!".{k}"

/-- The writer's state: the values left in a form that give it a name of its own (0 for none), each name's body by the
body's hash, and the definitions written. -/
structure Sharing where
  cut : Nat := 0
  named : Std.HashMap UInt64 (List (String × V)) := {}
  defs : Array (String × V) := #[]

instance : Inhabited Sharing := ⟨{}⟩

/-- A form, called by its name where it is left with cut values or more: the name of the held form that is this one, or
a name given now. -/
def nameV (fpos : Bool) (st : Sharing) (body : V) : Sharing × V :=
  if fpos && st.cut != 0 && restV st.cut body == 0 then
    let h := hashV body
    let held := st.named.getD h []
    match held.find? fun p => veq p.2 body with
    | some p => (st, .s p.1)
    | none =>
      let nm := formName h held.length
      ({ st with named := st.named.insert h ((nm, body) :: held), defs := st.defs.push (nm, body) }, .s nm)
  else (st, body)

mutual
/-- A value with each form left with cut values or more called by its name, the name given where the form, its own forms
so named, is no name's body. The state is taken apart where it is answered, so that only one holds it and it is added to
in place, and a member of fewer values holds no such form and is handed on as it is. -/
def shareV : Bool → Sharing → V → Sharing × V
  | fpos, st, .q ⟨xs⟩ =>
    if isForm xs then match shareL st xs with
      | (st, ys) => nameV fpos st (.q ⟨ys⟩)
    else nameV fpos st (.q ⟨xs⟩)
  | _, st, v => (st, v)
/-- The members of a form so. -/
def shareL : Sharing → List V → Sharing × List V
  | st, [] => (st, [])
  | st, x :: xs =>
    if st.cut != 0 && restV st.cut x != 0 then match shareL st xs with
      | (st, ys) => (st, x :: ys)
    else match shareV true st x with
      | (st, y) => match shareL st xs with
        | (st, ys) => (st, y :: ys)
end

/-- shareV, each member put back where it stood. -/
def shareFast (fpos : Bool) (st : Sharing) : V → Sharing × V
  | .q xs =>
    if isForm xs.toList then
      match xs.attach.mapM (m := StateM Sharing) (fun x st =>
          if st.cut != 0 && restV st.cut x.1 != 0 then (x.1, st) else
            match shareFast true st x.1 with | (st, y) => (y, st)) st with
      | (ys, st) => nameV fpos st (.q ys)
    else nameV fpos st (.q xs)
  | v => (st, v)
termination_by v => sizeOf v
decreasing_by
  have := Array.sizeOf_lt_of_mem x.2
  simp_wf; omega

theorem shareL_mapM (P : V → Prop) (g : V → StateM Sharing V) : ∀ (l : List V) (h : ∀ x ∈ l, P x) (st : Sharing),
    (∀ x ∈ l, ∀ st, g x st = if st.cut != 0 && restV st.cut x != 0 then (x, st) else
      ((shareV true st x).2, (shareV true st x).1)) →
    (l.attachWith P h).mapM (m := StateM Sharing) (fun (x : {x // P x}) => g x.1) st = ((shareL st l).2, (shareL st l).1)
  | [], _, st, _ => by simp [shareL]; rfl
  | x :: xs, h, st, hg => by
    have ih := fun st => shareL_mapM P g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) st
      fun y hy => hg y (List.mem_cons_of_mem _ hy)
    have h1 := hg x List.mem_cons_self st
    rw [List.attachWith_cons, List.mapM_cons]
    change (match g x st with | (a, s) => (match (List.mapM (m := StateM Sharing) (fun (x : {x // P x}) => g x.1) _) s with
      | (b, s) => (a :: b, s))) = _
    rw [h1, shareL]
    cases st.cut != 0 && restV st.cut x != 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, ih]

theorem shareV_eq_shareFast : ∀ (v : V) (fpos : Bool) (st : Sharing), shareV fpos st v = shareFast fpos st v
  | .s _, _, _ => by rw [shareV, shareFast] <;> simp
  | .n _, _, _ => by rw [shareV, shareFast] <;> simp
  | .q ⟨xs⟩, fpos, st => by
    have ih : ∀ x ∈ xs, ∀ fpos st, shareV fpos st x = shareFast fpos st x := fun x hx => shareV_eq_shareFast x
    rw [shareV, shareFast]
    split
    · have h := shareL_mapM (· ∈ (⟨xs⟩ : Array V)) (fun x st => if st.cut != 0 && restV st.cut x != 0 then (x, st) else
          match shareFast true st x with | (st, y) => (y, st)) xs (fun x hx => by simpa using hx) st
          (fun x hx st => by simp only [ih x hx])
      have ha : (⟨xs⟩ : Array V).attach = (xs.attachWith (· ∈ (⟨xs⟩ : Array V)) (fun x hx => by simpa using hx)).toArray :=
        rfl
      rw [ha, List.mapM_toArray]
      change _ = match (match List.mapM (m := StateM Sharing) _ _ st with | (l, s) => (l.toArray, s)) with
        | (ys, st) => nameV fpos st (V.q ys)
      rw [h]
    · rfl
termination_by v => sizeOf v
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  simp_wf; omega

@[csimp] theorem shareV_csimp : @shareV = @shareFast := by
  funext fpos st v
  exact shareV_eq_shareFast v fpos st

/-- A definition written after the others: the forms that it is the first to use, then what its own name stands for. -/
def written (st : Sharing) (name : String) (v : V) : Sharing :=
  match shareV false st v with
  | (st, v) => { st with defs := st.defs.push (name, v) }

/-- What is said of one name, its lists of functions one construction each (listed), written after the others. -/
def writtenOf (st : Sharing) (p : String × (Unit → V)) : Sharing :=
  written st p.1 (listed 1000000 (p.2 ()))

/-- The definitions of some names: the forms that they are written with, each a definition of its own, and their own. -/
def rowsOf (cut : Nat) (ps : List (String × (Unit → V))) : List (String × V) := (ps.foldl writtenOf { cut }).defs.toList

/-- The definitions said, in their order, as those written together: the many small ones of a kind for each fact type,
whose names say the kind and then the fact type, some hundreds at a time, and each other one alone. -/
def together (said : List (String × (Unit → V))) : List (List (String × (Unit → V))) :=
  let small := fun (p : String × (Unit → V)) => p.1.contains ' '
  said.foldr (init := []) fun p gs => match gs with
    | (q :: g) :: rest => if small p && small q && g.length < 255 then (p :: q :: g) :: rest else [p] :: gs
    | _ => [p] :: gs

/-- The definitions that stand first under their name, in their order, and beside each other one's body that of the first
of its name. -/
def joinedFrom (seen : Std.HashMap String V) (out : Array (String × V)) (others : List (V × V)) :
    List (String × V) → Array (String × V) × List (V × V)
  | [] => (out, others)
  | d :: ds => match seen[d.1]? with
    | some v => joinedFrom seen out ((v, d.2) :: others) ds
    | none => joinedFrom (seen.insert d.1 d.2) (out.push d) others ds

/-- Whether each two values are the same, n pairs at a time looked at side by side. -/
def alike (n : Nat) (ps : List (V × V)) : Bool :=
  ((List.range (ps.length / n + 1)).map fun i => Task.spawn fun _ =>
    ((ps.drop (i * n)).take n).all fun p => veq p.1 p.2).all Task.get

/-- Definitions put together, each name's once and where it stands first, or none where a name has two bodies. -/
def joined (ds : List (String × V)) : Option (Array (String × V)) :=
  let r := joinedFrom {} #[] [] ds
  if alike 2000 r.2 then some r.1 else none

/-- The definitions an app is served as. A form's name is the hash of what it stands for, so a definition is written
alike in every compile that says it so, and whatever is written beside it: some are written side by side with the
others (together). Where two forms have one hash they are written one after the other, so that the second has another
name. -/
def rows (cut : Nat) (said : List (String × (Unit → V))) : List (String × V) :=
  let parts := (together said).map fun ps => Task.spawn fun _ => rowsOf cut ps
  match joined (parts.flatMap Task.get) with
  | some ds => ds.toList
  | none => (said.foldl writtenOf { cut }).defs.toList

end Core
