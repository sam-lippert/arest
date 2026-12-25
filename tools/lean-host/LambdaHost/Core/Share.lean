import LambdaHost.Algebra
/-
AN APP'S LAMBDA WITH EACH FORM IT REPEATS WRITTEN ONCE. The forms an app's DEFs are written from repeat one another: the
closing of each stratum stands in the create, the local create, the judged write and the model alike, and each
constraint's check in each write that asks it. A name a DEF gives a form denotes what the form denotes (Den_def,
Backus's DEFS), so the census writes each form that recurs once, as a DEF of its own, and calls it by name at each place
it recurs, at the places a function stands: each argument of COMP and of CONS, COND's three, ALPHA's and INSERT's one
and WHILE's two. Data, CONST's argument, and a form of any other head, which its definition reads, are written as they
are.

unshare expands each name a table holds to its body at those places, as deep as its count, and Den_unshare proves that a
value so expanded denotes what the value denotes, under any definition table holding each name's body that leaves COMP,
COND, ALPHA, INSERT and WHILE to the mu and holds lambda/base's CONS and CONST (Base). The census's DEFs expand so to
the values the theorems are about, so they denote what those values denote. Each form's meaning reads its arguments only
by their meanings: COMP's, CONS's, COND's and ALPHA's by Den_comp, Den_cons, Den_cond and Den_alpha, INSERT's on a
sequence by Den_insert and on anything else as ⊥, and WHILE's (Den_while_congr) because each fuel's loop of one is
reached, at some fuel, by the loop of the other (itO_den).

A list of functions is written as one CONS of them all. The core builds it function by function, apndl of the first and
the list of the rest, so a list of n functions nests n deep, and a host that evaluates by its own stack runs out of it.
listed reads each such construction as the CONS it means (Den_listed), which nests one deep and appends nothing.

shareV is the census's writer: it reads each value bottom up, counting each form of at least th values that stands where
a function does by its hash (countV), and then names each such form counted twice or more, where the form, its own
recurring forms named, is the body a name holds or the body of a name it adds; a hash two bodies share names each apart.
It also names a form that is left with cut values or more, so a definition holds fewer than cut values for each function
it calls, and a host that reads a definition when it is first applied reads what a call uses. So each name's body is the
form it stands for with its forms named, and unshare expands the written value to the value read.
-/

namespace Core
open Mu Algebra

/-- A form's arguments with each function among them read by u: each argument of COMP and of CONS, COND's three, ALPHA's
and INSERT's one and WHILE's two; none for a form of any other head or of another count of arguments. -/
def unshareQ (u : V → V) : List V → Option V
  | .s h :: as =>
    if h == "COMP" || h == "CONS" then some (form h (as.map u))
    else match as with
      | [p, f, g] => if h == "COND" then some (form h [u p, u f, u g]) else none
      | [p, g] => if h == "WHILE" then some (form h [u p, u g]) else none
      | [f] => if h == "ALPHA" || h == "INSERT" then some (form h [u f]) else none
      | _ => none
  | _ => none

/-- A value with each name T holds expanded to its body where a function stands (unshareQ), k levels deep. -/
def unshare (T : String → Option V) : Nat → V → V
  | 0, v => v
  | _ + 1, .n i => .n i
  | k + 1, .s n => match T n with
    | some b => unshare T k b
    | none => .s n
  | k + 1, .q xs => (unshareQ (unshare T k) xs.toList).getD (.q xs)

theorem compL_map (defs : Defs) (reg : Reg) (u : V → V) (hu : ∀ a, Den defs reg (u a) = Den defs reg a) :
    ∀ (fs : List V) (x : V), compL (Den defs reg) (fs.map u) x = compL (Den defs reg) fs x
  | [], _ => rfl
  | f :: fs, x => by simp only [List.map_cons, compL, compL_map defs reg u hu fs x, hu f]

theorem mapM_map_den (defs : Defs) (reg : Reg) (u : V → V) (hu : ∀ a, Den defs reg (u a) = Den defs reg a) (x : V) :
    ∀ fs : List V, (fs.map u).mapM (fun f => Den defs reg f x) = fs.mapM fun f => Den defs reg f x
  | [] => rfl
  | f :: fs => by simp only [List.map_cons, List.mapM_cons, hu f, mapM_map_den defs reg u hu x fs]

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

/-- A form whose functions are read by u, where u keeps what each means, means what the form does. -/
theorem Den_unshareQ (defs : Defs) (reg : Reg) (hb : Base defs) (hi : defs["INSERT"]? = none)
    (hw : defs["WHILE"]? = none) (u : V → V) (hu : ∀ a, Den defs reg (u a) = Den defs reg a) :
    ∀ (l : List V) (v' : V), unshareQ u l = some v' → Den defs reg v' = Den defs reg (.q l.toArray)
  | [], _, h => by simp [unshareQ] at h
  | .n _ :: _, _, h => by simp [unshareQ] at h
  | .q _ :: _, _, h => by simp [unshareQ] at h
  | .s h :: as, v', hv => by
    simp only [unshareQ] at hv
    by_cases hc : (h == "COMP" || h == "CONS") = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      funext x
      rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · rw [beq_iff_eq] at hc
        subst hc
        show Den defs reg (form "COMP" (as.map u)) x = Den defs reg (form "COMP" as) x
        rw [Den_comp defs reg hb.comp, Den_comp defs reg hb.comp]
        exact compL_map defs reg u hu as x
      · rw [beq_iff_eq] at hc
        subst hc
        show Den defs reg (form "CONS" (as.map u)) x = Den defs reg (form "CONS" as) x
        rw [Den_cons reg hb, Den_cons reg hb, mapM_map_den defs reg u hu x as]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv
      match as, hv with
      | [p, f, g], hv =>
        by_cases hd : (h == "COND") = true
        · simp only [hd, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          rw [beq_iff_eq] at hd
          subst hd
          funext x
          show Den defs reg (form "COND" [u p, u f, u g]) x = Den defs reg (form "COND" [p, f, g]) x
          rw [Den_cond defs reg hb.cond, Den_cond defs reg hb.cond, hu p, hu f, hu g]
        · simp [hd] at hv
      | [p, g], hv =>
        by_cases hd : (h == "WHILE") = true
        · simp only [hd, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          rw [beq_iff_eq] at hd
          subst hd
          exact Den_while_congr defs reg hw (hu p) (hu g)
        · simp [hd] at hv
      | [f], hv =>
        by_cases hd : (h == "ALPHA" || h == "INSERT") = true
        · simp only [hd, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          funext x
          rcases Bool.or_eq_true_iff.mp hd with hd | hd
          · rw [beq_iff_eq] at hd
            subst hd
            show Den defs reg (form "ALPHA" [u f]) x = Den defs reg (form "ALPHA" [f]) x
            cases x with
            | q ys => rw [Den_alpha defs reg hb.alpha, Den_alpha defs reg hb.alpha, hu f]
            | s _ =>
              rw [Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h),
                Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h)]
            | n _ =>
              rw [Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h),
                Den_alpha_atom defs reg hb.alpha _ _ (fun _ h => by cases h)]
          · rw [beq_iff_eq] at hd
            subst hd
            show Den defs reg (form "INSERT" [u f]) x = Den defs reg (form "INSERT" [f]) x
            cases x with
            | q ys =>
              show Den defs reg (form "INSERT" [u f]) (.q ys.toList.toArray) =
                Den defs reg (form "INSERT" [f]) (.q ys.toList.toArray)
              rw [Den_insert defs reg hi, Den_insert defs reg hi]
              exact insL_den defs reg (hu f) ys.toList
            | s _ =>
              rw [Den_insert_atom defs reg hi _ _ (fun _ h => by cases h),
                Den_insert_atom defs reg hi _ _ (fun _ h => by cases h)]
            | n _ =>
              rw [Den_insert_atom defs reg hi _ _ (fun _ h => by cases h),
                Den_insert_atom defs reg hi _ _ (fun _ h => by cases h)]
        · simp [hd] at hv
      | [], hv => simp at hv
      | _ :: _ :: _ :: _ :: _, hv => simp at hv

/-- A value with the names a table holds expanded to their bodies means what the value does, under any definition
table holding each name's body (Den_def) that leaves lambda's forms to the mu (Base, INSERT and WHILE). -/
theorem Den_unshare (defs : Defs) (reg : Reg) (hb : Base defs) (hi : defs["INSERT"]? = none)
    (hw : defs["WHILE"]? = none) (T : String → Option V) (hT : ∀ n b, T n = some b → defs[n]? = some b) :
    ∀ k v, Den defs reg (unshare T k v) = Den defs reg v
  | 0, _ => rfl
  | _ + 1, .n _ => rfl
  | k + 1, .s n => by
    simp only [unshare]
    split
    · rename_i b hn
      rw [Den_unshare defs reg hb hi hw T hT k b, Den_def defs reg (hT n b hn)]
    · rfl
  | k + 1, .q xs => by
    simp only [unshare]
    cases hq : unshareQ (unshare T k) xs.toList with
    | none => rfl
    | some v' =>
      exact Den_unshareQ defs reg hb hi hw (unshare T k) (Den_unshare defs reg hb hi hw T hT k) xs.toList v' hq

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
  | k + 1, .q xs => consV ((unshareQ (listed k) xs.toList).getD (.q xs))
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
    cases hq : unshareQ (listed k) xs.toList with
    | none => rfl
    | some v' => exact Den_unshareQ defs reg hb hi hw (listed k) (Den_listed defs reg hb hi hw ha k) xs.toList v' hq

/-! ## The census's writer -/

/-- A value's hash and its count of values, read bottom up. -/
partial def hashV : V → UInt64 × Nat
  | .s s => (mixHash 11 (hash s), 1)
  | .n i => (mixHash 13 (hash i), 1)
  | .q xs => xs.foldl (fun (h, n) c => let (hc, nc) := hashV c; (mixHash h hc, n + nc)) (17, 1)

/-- Each form of at least th values that stands where a function does (unshareQ), counted by its hash, with the
value's hash and count. -/
partial def countV (th : Nat) (fpos : Bool) (m : Std.HashMap UInt64 Nat) (v : V) :
    Std.HashMap UInt64 Nat × UInt64 × Nat :=
  let (m, h, n) := match v with
    | .q xs =>
      if (unshareQ id xs.toList).isSome then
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

/-- A value with each form counted twice or more, and each left with cut values or more, called by its name, the name
given where the form, its own forms so named, is no name's body; with the value's hash, its count and the count of the
values left in it. -/
partial def shareV (th : Nat) (fpos : Bool) (st : Sharing) (v : V) : Sharing × V × UInt64 × Nat × Nat :=
  let (st, body, h, n, left) := match v with
    | .q xs =>
      if (unshareQ id xs.toList).isSome then
        let (st, ys, h, n, l) := xs.foldl (fun (acc : Sharing × Array V × UInt64 × Nat × Nat) c =>
          let (st, c', hc, nc, lc) := shareV th true acc.1 c
          (st, acc.2.1.push c', mixHash acc.2.2.1 hc, acc.2.2.2.1 + nc, acc.2.2.2.2 + lc)) (st, #[], 17, 1, 1)
        (st, V.q ys, h, n, l)
      else let (h, n) := hashV v; (st, v, h, n, n)
    | _ => let (h, n) := hashV v; (st, v, h, n, n)
  if fpos && ((th ≤ n && 2 ≤ st.counts.getD h 0) || (st.cut != 0 && st.cut ≤ left)) then
    let held := st.named.getD h []
    match held.find? (fun (p : String × V) => p.2 == body) with
    | some (nm, _) => (st, .s nm, h, n, 1)
    | none =>
      let nm := s!"app:f{st.defs.size}"
      ({ st with named := st.named.insert h ((nm, body) :: held), defs := st.defs.push (nm, body) }, .s nm, h, n, 1)
  else (st, body, h, n, left)

end Core
