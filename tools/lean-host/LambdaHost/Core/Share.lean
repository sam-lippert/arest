import LambdaHost.Algebra
/-
AN APP'S LAMBDA WITH EACH FORM IT REPEATS WRITTEN ONCE. The forms an app's DEFs are written from repeat one another: the
closing of each stratum stands in the create, the local create, the judged write and the model alike, and each
constraint's check in each write that asks it. A name a DEF gives a form denotes what the form denotes (Den_def,
Backus's DEFS), so the census writes each form that recurs once, as a DEF of its own, and calls it by name at each place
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

shareV is the census's writer: it reads each value bottom up, counting each form of at least th values that stands where
a function does by its hash (countV), and then names each such form counted twice or more, where the form, its own
recurring forms named, is the body a name holds or the body of a name it adds; a hash two bodies share names each apart.
It also names a form that is left with cut values or more, so a definition holds fewer than cut values for each function
it calls, and a host that reads a definition when it is first applied reads what a call uses. So each name's body is the
form it stands for with its forms named.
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
def consV (v : V) : V :=
  match v with
  | .q xs => match xs.toList with
    | [.s "COMP", .s "apndl", .q ys] => match ys.toList with
      | [.s "CONS", f, g] => match listOf? g with
        | some gs => form "CONS" (f :: gs)
        | none => v
      | _ => v
    | _ => v
  | _ => v

/-- A value with each list of functions one construction (consV), k levels deep. -/
def listed : Nat → V → V
  | k + 1, .q xs => consV ((overForm (listed k) xs.toList).getD (.q xs))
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

theorem Den_consV (defs : Defs) (reg : Reg) (hb : Base defs) (ha : defs["apndl"]? = none) (v : V) :
    Den defs reg (consV v) = Den defs reg v := by
  unfold consV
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

/-- A value with each list of functions one construction means what the value does. -/
theorem Den_listed (defs : Defs) (reg : Reg) (hb : Base defs) (hi : defs["INSERT"]? = none)
    (hw : defs["WHILE"]? = none) (ha : defs["apndl"]? = none) : ∀ k v, Den defs reg (listed k v) = Den defs reg v
  | 0, .s _ => rfl
  | 0, .n _ => rfl
  | 0, .q _ => rfl
  | _ + 1, .s _ => rfl
  | _ + 1, .n _ => rfl
  | k + 1, .q xs => by
    rw [listed, Den_consV defs reg hb ha]
    cases hq : overForm (listed k) xs.toList with
    | none => rfl
    | some v' => exact Den_overForm defs reg hb hi hw (listed k) (Den_listed defs reg hb hi hw ha k) xs.toList v' hq

/-! ## The census's writer -/

/-- A value's hash and its count of values, read bottom up. -/
partial def hashV : V → UInt64 × Nat
  | .s s => (mixHash 11 (hash s), 1)
  | .n i => (mixHash 13 (hash i), 1)
  | .q xs => xs.foldl (fun (h, n) c => let (hc, nc) := hashV c; (mixHash h hc, n + nc)) (17, 1)

/-- Each form of at least th values that stands where a function does (overForm), counted by its hash, with the
value's hash and count. -/
partial def countV (th : Nat) (fpos : Bool) (m : Std.HashMap UInt64 Nat) (v : V) :
    Std.HashMap UInt64 Nat × UInt64 × Nat :=
  let (m, h, n) := match v with
    | .q xs =>
      if (overForm id xs.toList).isSome then
        xs.foldl (fun (m, h, n) c => let (m, hc, nc) := countV th true m c; (m, mixHash h hc, n + nc)) (m, 17, 1)
      else let (h, n) := hashV v; (m, h, n)
    | _ => let (h, n) := hashV v; (m, h, n)
  (if fpos && th ≤ n then m.insert h (m.getD h 0 + 1) else m, h, n)

/-- The writer's state: the counts, the values left in a form that give it a name of its own (0 for none), each name's
body by its hash, and the names in the order given. -/
structure Sharing where
  counts : Std.HashMap UInt64 Nat
  cut : Nat := 0
  named : Std.HashMap UInt64 (List (String × V)) := {}
  defs : Array (String × V) := #[]

instance : Inhabited Sharing := ⟨{ counts := {} }⟩

/-- A form, called by its name where it counts twice or more or is left with cut values or more: the name of the held
form that is this one, or a name given now. An atom is no such form. -/
def nameV (th : Nat) (fpos : Bool) (st : Sharing) (body : V) (h : UInt64) (n left : Nat) :
    Sharing × V × UInt64 × Nat × Nat :=
  if fpos && ((th ≤ n && 2 ≤ st.counts.getD h 0) || (st.cut != 0 && st.cut ≤ left)) then
    match (st.named.getD h []).find? fun p => veq p.2 body with
    | some p => (st, .s p.1, h, n, 1)
    | none =>
      let nm := s!"app:f{st.defs.size}"
      ({ st with named := st.named.insert h ((nm, body) :: st.named.getD h []), defs := st.defs.push (nm, body) },
        .s nm, h, n, 1)
  else (st, body, h, n, left)

mutual
/-- A value with each form counted twice or more, and each left with cut values or more, called by its name, the name
given where the form, its own forms so named, is no name's body; with the value's hash, its count and the count of the
values left in it. -/
def shareV (th : Nat) : Bool → Sharing → V → Sharing × V × UInt64 × Nat × Nat
  | fpos, st, .q ⟨xs⟩ =>
    if (overForm id xs).isSome then
      let r := shareL th st xs 17 1 1
      nameV th fpos r.1 (.q ⟨r.2.1⟩) r.2.2.1 r.2.2.2.1 r.2.2.2.2
    else let h := hashV (.q ⟨xs⟩); nameV th fpos st (.q ⟨xs⟩) h.1 h.2 h.2
  | _, st, v => let h := hashV v; (st, v, h.1, h.2, h.2)
/-- The members of a form so, from the hash, the count and the values left of those before them. -/
def shareL (th : Nat) : Sharing → List V → UInt64 → Nat → Nat → Sharing × List V × UInt64 × Nat × Nat
  | st, [], h, n, l => (st, [], h, n, l)
  | st, x :: xs, h, n, l =>
    let r := shareV th true st x
    let s := shareL th r.1 xs (mixHash h r.2.2.1) (n + r.2.2.2.1) (l + r.2.2.2.2)
    (s.1, r.2.1 :: s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
end

/-- The definitions written of some, from a state: before each, the forms it names that no definition before it did. -/
def rowsFrom (th : Nat) : Sharing → List (String × V) → List (String × V)
  | _, [] => []
  | st, (name, v) :: ds =>
    let r := shareV th false st v
    (r.1.defs.extract st.defs.size r.1.defs.size).toList ++ (name, r.2.1) :: rowsFrom th r.1 ds

/-- A list cut into parts of a size, as many as said, and what is left. -/
def inParts {α : Type} (size : Nat) : Nat → List α → List (List α)
  | 0, l => [l]
  | n + 1, l => l.take size :: inParts size n (l.drop size)

theorem inParts_flatten {α : Type} (size : Nat) : ∀ (n : Nat) (l : List α), (inParts size n l).flatten = l
  | 0, l => by simp [inParts]
  | n + 1, l => by rw [inParts, List.flatten_cons, inParts_flatten size n, List.take_append_drop]

/-- Definitions with each list of functions one construction (listed), and how often each form stands in them, worked
out in 16 parts side by side. -/
def listedIn (th : Nat) (said : List (String × V)) : List (Task (List (String × V) × Std.HashMap UInt64 Nat)) :=
  (inParts (said.length / 16 + 1) 16 said).map fun part => Task.spawn fun _ =>
    let ds := part.map fun p => (p.1, listed 1000000 p.2)
    (ds, ds.foldl (fun m p => (countV th false m p.2).1) {})

theorem listedIn_all (th : Nat) (said : List (String × V)) :
    (listedIn th said).flatMap (·.get.1) = said.map fun p => (p.1, listed 1000000 p.2) := by
  rw [listedIn, List.flatMap_map]
  show ((inParts (said.length / 16 + 1) 16 said).flatMap fun part => part.map fun p => (p.1, listed 1000000 p.2)) = _
  rw [List.flatMap_def, ← List.map_flatten, inParts_flatten]

/-- The state the writer starts from: how often each form of the definitions stands in them. -/
def sharing (cut : Nat) (counts : List (Std.HashMap UInt64 Nat)) : Sharing :=
  { counts := match counts with
      | [] => {}
      | m :: ms => ms.foldl (fun m q => q.fold (fun m h n => m.insert h (m.getD h 0 + n)) m) m
    cut }

/-- The definitions an app is served as: each said, its lists of functions one construction each (listed), and the forms
they share, or that are left with cut values or more, each a definition of its own. -/
def rows (th cut : Nat) (said : List (String × V)) : List (String × V) :=
  let ds := listedIn th said
  rowsFrom th (sharing cut (ds.map (·.get.2))) (ds.flatMap (·.get.1))

end Core
