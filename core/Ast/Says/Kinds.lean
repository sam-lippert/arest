import Ast.Says.State
import Ast.Step
/-! Lemma 2 of AREST, "Statement and object", for each kind: what each kind of constraint says, as a statement of the population, for a fact type of any arity and any of its roles, and that
what the kind asks gives nothing just where the statement holds. A rule says that its fact type has the facts of its definition. -/
namespace Ast
open Sq

variable {w : World}

/-! ### Asking whether a path holds at all -/

theorem agrees_blank (n : Nat) (env : Env) : Agrees (blank n) env := by
  intro i _ h
  have : (blank n).part i = .nil := by
    simp only [blank, part_ofList, fill_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split
    · rfl
    · split <;> rfl
  rw [this] at h; simp at h

/-- A path gives nothing just where no values make all its legs hold. -/
theorem ask_none (made : w.Made) {path : List Ob} {n : Nat} {after : Ob} (able : w.able path (blank n) = some after) :
    w.ask path (blank n) = [] ↔ ∀ env, ¬ ∀ leg ∈ path, Holds w.meaning leg.den env := by
  have s := (ask_says made able).1
  constructor
  · intro h env hold
    obtain ⟨e', he, -⟩ := (s env).2 ⟨agrees_blank n env, hold⟩
    rw [h] at he; simp at he
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun e' he => ?_
    exact h _ ((s fun i => (e'.part i).den).1 ⟨e', he, fun i _ _ => rfl⟩).2

/-- A denial that finds nothing. -/
def Clean (w : World) (dn : Ob) : Prop := w.ask (dn.part 2).items (blank (dn.part 1).number) = []
/-- A denial that can be worked out, as compile asks of each. -/
def Workable (w : World) (dn : Ob) : Prop := ∃ after, w.able (dn.part 2).items (blank (dn.part 1).number) = some after

theorem clean_iff (made : w.Made) {n : Nat} {legs keys each' : List Ob} (work : Workable w (denial n legs keys each')) :
    Clean w (denial n legs keys each') ↔ ∀ env, ¬ ∀ leg ∈ legs, Holds w.meaning leg.den env := by
  obtain ⟨after, able⟩ := work
  have p1 : (denial n legs keys each').part 1 = .ofNat n := rfl
  have p2 : (denial n legs keys each').part 2 = .ofList legs := rfl
  rw [p1, p2] at able
  rw [Clean, p1, p2]
  exact ask_none made able

/-! ### Values of the variables 1, 2, … -/

theorem mean_nat (env : Env) (n : Nat) : mean env (Ob.ofNat n).den = env n := by
  rw [mean_den]; rfl
theorem number_ofNat (n : Nat) : (Ob.ofNat n).number = n := rfl

theorem mem_upTo (n : Nat) (v : Ob) : v ∈ upTo n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ v = .ofNat i := by
  simp only [upTo, each_eq, List.mem_map, Prod.exists, mem_numbered, fill_eq, List.getElem?_replicate]
  constructor
  · rintro ⟨i, x, ⟨h1, h2⟩, rfl⟩
    split at h2
    · exact ⟨i, by omega, by omega, rfl⟩
    · simp at h2
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, .nil, ⟨by omega, by rw [ite_eq_left (by omega)]⟩, rfl⟩
theorem upTo_get (n i : Nat) : (upTo n)[i]? = if i < n then some (Ob.ofNat (i + 1)) else none := by
  simp only [upTo, each_eq, numbered, countFrom_eq, fill_eq, List.map_map, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_replicate]
  split <;> simp [Nat.add_comm]
@[simp] theorem length_upTo (n : Nat) : (upTo n).length = n := by
  have h1 := upTo_get n n
  rw [ite_eq_right (by omega), List.getElem?_eq_none_iff] at h1
  cases n with
  | zero => omega
  | succ n =>
    have h2 := upTo_get (n + 1) n
    rw [ite_eq_left (by omega)] at h2
    have := (List.getElem?_eq_some_iff.1 h2).1
    omega

/-- What the variables 1, 2, … mean, each with a change of its number. -/
theorem means_get (f : Nat → Ob) (n : Nat) (env : Env) (i : Nat) :
    ((((upTo n).map fun v => f v.number).map Ob.den).map (mean env))[i]? = if i < n then some (mean env (f (i + 1)).den) else none := by
  simp only [List.getElem?_map, upTo_get]; split <;> simp only [Option.map_some, Option.map_none, number_ofNat]
theorem means_up (n : Nat) (env : Env) (i : Nat) : (((upTo n).map Ob.den).map (mean env))[i]? = if i < n then some (env (i + 1)) else none := by
  simp only [List.getElem?_map, upTo_get]; split <;> simp only [Option.map_some, Option.map_none, mean_nat]

/-- Any values are those of the variables 1, 2, … -/
def given (xs : List Obj) : Env := fun i => xs.getD (i - 1) .nil
theorem mean_upTo (xs : List Obj) : ((upTo xs.length).map Ob.den).map (mean (given xs)) = xs := by
  apply List.ext_getElem?
  intro i
  rw [means_up]
  split
  · rename_i h; simp [given, List.getD_eq_getElem?_getD, h]
  · rename_i h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-! ### The statements. `P` is the population, `p` a fact type of `n` roles, and roles are counted from 1. -/

/-- Two facts that agree on the roles of the key are the same. -/
def Unique (P : Obj → List Obj → Prop) (p : Obj) (n : Nat) (key : List Nat) : Prop :=
  ∀ xs ys : List Obj, xs.length = n → ys.length = n → P p xs → P p ys → (∀ k ∈ key, xs[k - 1]? = ys[k - 1]?) → xs = ys
/-- Everything of the type fills one of the roles. -/
def Mandatory (P : Obj → List Obj → Prop) (t : Obj) (alternatives : List (Obj × Nat × Nat)) : Prop :=
  ∀ x, P t [x] → ∃ a ∈ alternatives, ∃ xs : List Obj, xs.length = a.2.1 ∧ xs[a.2.2 - 1]? = some x ∧ P a.1 xs
/-- Nothing is so related to itself. -/
def Irreflexive (P : Obj → List Obj → Prop) (p : Obj) : Prop := ∀ x, ¬ P p [x, x]
/-- There is no such fact. -/
def Never (P : Obj → List Obj → Prop) (p : Obj) (n : Nat) : Prop := ∀ xs : List Obj, xs.length = n → ¬ P p xs

/-- What a name has to stand for to have facts of its own. -/
def IsPredicate (w : World) (p : Ob) : Prop :=
  (w.meaning.look p.den).kind ≠ "none" ∧ (w.meaning.look p.den).kind ≠ "other" ∧ (w.meaning.look p.den).kind ≠ "count"

theorem holds_leg {p : Ob} (h : IsPredicate w p) (ts : List Ob) (env : Env) :
    Holds w.meaning (Ob.ofList (p :: ts)).den env ↔ w.meaning.P p.den ((ts.map Ob.den).map (mean env)) := by
  rw [Ob.den_ofList, List.map_cons, holds_fact _ _ _ _ h]

/-- A role as a member of an object. -/
def role (k : Nat) : Obj := .atom (toString k)
theorem role_inj {a b : Nat} : role a = role b ↔ a = b := by
  simp only [role, Obj.atom.injEq]; exact Nat.repr_inj

theorem mem_roles {vs : List Ob} {ks : List Nat} (h : vs.map Ob.den = ks.map role) (i : Nat) : member (.ofNat i) vs = true ↔ i ∈ ks := by
  rw [member_iff, ← List.mem_map (f := Ob.den) (l := vs) (b := (Ob.ofNat i).den), h, List.mem_map]
  constructor
  · rintro ⟨k, hk, e⟩; rw [Ob.den_ofNat] at e; rwa [role_inj.1 e] at hk
  · intro hi; exact ⟨i, hi, by rw [Ob.den_ofNat]; rfl⟩

/-! ### Uniqueness -/

/-- ⟨uniqueness, p, ⟨k, …⟩⟩ -/
theorem uniqueness_says (made : w.Made) {o : Ob} {key : List Nat} (o3 : (o.part 3).items.map Ob.den = key.map role) (pos : ∀ k ∈ key, k ≠ 0)
    (h : IsPredicate w (o.part 2)) (other : (w.look "other").kind = "other") (work : ∀ dn ∈ uniquenessAsks o w, Workable w dn) :
    (∀ dn ∈ uniquenessAsks o w, Clean w dn) ↔ Unique w.meaning.P (o.part 2).den (w.typesOf (o.part 2)).length key := by
  simp only [uniquenessAsks, List.mem_singleton, forall_eq] at work ⊢
  rw [clean_iff made work]
  generalize (w.typesOf (o.part 2)).length = n
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  -- the second fact has variables of its own where the role is not of the key
  let f : Nat → Ob := fun i => if member (.ofNat i) (o.part 3).items then .ofNat i else .ofNat (i + n)
  have again : (each (fun v => if member v (o.part 3).items then v else Ob.ofNat (v.number + n)) (upTo n)) = (upTo n).map fun v => f v.number := by
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨i, -, -, rfl⟩ := (mem_upTo n v).1 hv
    rfl
  have ot : ∀ env, Holds w.meaning (Ob.ofList ["other", .ofList (upTo n), .ofList ((upTo n).map fun v => f v.number)]).den env ↔
      ((upTo n).map Ob.den).map (mean env) ≠ (((upTo n).map fun v => f v.number).map Ob.den).map (mean env) := by
    intro env
    rw [Ob.den_ofList, List.map_cons, List.map_cons, List.map_cons, List.map_nil, Ob.den_ofList, Ob.den_ofList, holds_other _ _ _ _ _ (by rw [meaning_kind, other])]
  rw [again]
  simp only [holds_leg h, ot]
  constructor
  · intro none xs ys lx ly px py agree
    refine Classical.byContradiction fun ne => ?_
    have m1 : ((upTo n).map Ob.den).map (mean (given (xs ++ ys))) = xs := by
      apply List.ext_getElem?
      intro i
      rw [means_up]
      split
      · rename_i lt; simp only [given, List.getD_eq_getElem?_getD, Nat.add_sub_cancel]
        rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
      · rw [List.getElem?_eq_none (by omega)]
    have m2 : ((((upTo n).map fun v => f v.number).map Ob.den).map (mean (given (xs ++ ys)))) = ys := by
      apply List.ext_getElem?
      intro i
      rw [means_get]
      split
      · rename_i lt
        simp only [f]
        split
        · rename_i mk
          have := agree _ ((mem_roles o3 _).1 mk)
          rw [Nat.add_sub_cancel] at this
          rw [mean_nat, ← this]
          simp only [given, List.getD_eq_getElem?_getD, Nat.add_sub_cancel]
          rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
        · rw [mean_nat]
          simp only [given, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          have : i + 1 + n - 1 - xs.length = i := by omega
          rw [this, List.getElem?_eq_getElem (by omega)]; rfl
      · rw [List.getElem?_eq_none (by omega)]
    refine none (given (xs ++ ys)) ⟨by rw [m1]; exact px, ?_, ?_⟩
    · rw [m2]; exact py
    · rw [m1, m2]; exact ne
  · rintro unique env ⟨p1, p2, ne⟩
    refine ne (unique _ _ (by simp) (by simp) p1 p2 fun k hk => ?_)
    rw [means_up, means_get]
    split
    · have k0 := pos k hk
      have : k - 1 + 1 = k := by omega
      simp only [f, this, (mem_roles o3 k).2 hk, ite_true, mean_nat]
    · rfl

/-! ### What fills a role elsewhere too: subset, mandatory roles, exclusion -/

/-- `filler`, of numbers. -/
def fill' (n v : Nat) : List Nat → List Nat → Nat
  | j :: js, k :: ks => if v = j then k else fill' n v js ks
  | _, _ => v + n

theorem filler_den (n v : Nat) : ∀ {js ks : List Ob} {js' ks' : List Nat}, js.map Ob.den = js'.map role → ks.map Ob.den = ks'.map role →
    (filler n (.ofNat v) js ks).den = role (fill' n v js' ks')
  | [], _, [], _, _, _ => by simp only [filler, fill']; exact Ob.den_ofNat _
  | _ :: _, [], _ :: _, [], _, _ => by simp only [filler, fill']; exact Ob.den_ofNat _
  | j :: js, k :: ks, j' :: js', k' :: ks', hj, hk => by
    simp only [List.map_cons, List.cons.injEq] at hj hk
    have : (Ob.ofNat v == j) = true ↔ v = j' := by rw [Ob.beq_iff, hj.1, Ob.den_ofNat]; exact role_inj
    simp only [filler, fill']
    by_cases e : v = j'
    · rw [ite_eq_left (this.2 e), ite_eq_left e, hk.1]
    · rw [ite_eq_right (fun h => e (this.1 h)), ite_eq_right e]; exact filler_den n v hj.2 hk.2

theorem fill_mem (n v : Nat) : ∀ {js ks : List Nat}, (∃ k, (k, v) ∈ ks.zip js ∧ fill' n v js ks = k) ∨ fill' n v js ks = v + n
  | [], ks => by cases ks <;> exact .inr rfl
  | _ :: _, [] => .inr rfl
  | j :: js, k :: ks => by
    simp only [fill']
    split
    · rename_i e; exact .inl ⟨k, by simp [e], rfl⟩
    · rcases fill_mem n v (js := js) (ks := ks) with ⟨k', h, e⟩ | e
      · exact .inl ⟨k', by simp [h], e⟩
      · exact .inr e
theorem fill_of (n : Nat) : ∀ {js ks : List Nat} {k v : Nat}, js.Nodup → (k, v) ∈ ks.zip js → fill' n v js ks = k
  | [], ks, _, _, _, h => by cases ks <;> simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | j :: js, k' :: ks, k, v, nd, h => by
    rw [List.nodup_cons] at nd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [fill']
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · rw [ite_eq_right (fun e => nd.1 (by rw [← e]; exact (List.of_mem_zip h).2))]; exact fill_of n nd.2 h

/-- The values that these variables fill the roles of a fact with. -/
def filled (n m : Nat) (js ks : List Nat) (env : Env) : List Obj := (List.range m).map fun i => env (fill' n (i + 1) js ks)
theorem filled_get {n m : Nat} {js ks : List Nat} (env : Env) (nd : js.Nodup) {k j : Nat} (h : (k, j) ∈ ks.zip js) (lo : j ≠ 0) (hi : j ≤ m) :
    (filled n m js ks env)[j - 1]? = some (env k) := by
  have : j - 1 + 1 = j := by omega
  simp [filled, this, fill_of n nd h, show j - 1 < m by omega]
/-- Whatever fact agrees with these values in the roles, some values of the variables of its own make it. -/
theorem filled_way {n : Nat} {js ks : List Nat} (env : Env) {ys : List Obj} (small : ∀ k ∈ ks, k ≤ n)
    (same : ∀ i ∈ ks.zip js, ys[i.2 - 1]? = some (env i.1)) :
    ∃ env' : Env, (∀ i, i ≤ n → env' i = env i) ∧ filled n ys.length js ks env' = ys := by
  refine ⟨fun i => if i ≤ n then env i else ys.getD (i - n - 1) .nil, fun i h => ite_eq_left h, ?_⟩
  apply List.ext_getElem?
  intro i
  simp only [filled, List.getElem?_map]
  by_cases lt : i < ys.length
  · rw [List.getElem?_range lt, Option.map_some]
    rcases fill_mem n (i + 1) (js := js) (ks := ks) with ⟨k, h, e⟩ | e
    · rw [e, ite_eq_left (small k (List.of_mem_zip h).1)]
      have := same _ h
      simpa using this.symm
    · rw [e, ite_eq_right (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl

theorem holds_filling {a : Ob} (h : IsPredicate w (a.part 1)) {n : Nat} {ks : List Ob} {js' ks' : List Nat}
    (hj : (rolesIn a).map Ob.den = js'.map role) (hk : ks.map Ob.den = ks'.map role) (env : Env) :
    Holds w.meaning (filling w n ks a).den env ↔ w.meaning.P (a.part 1).den (filled n (w.typesOf (a.part 1)).length js' ks' env) := by
  unfold filling
  rw [holds_leg h, each_eq, List.map_map, List.map_map]
  refine iff_of_eq (congrArg _ ?_)
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, upTo_get, filled]
  split
  · rename_i lt
    rw [List.getElem?_range lt]
    simp only [Option.map_some, Function.comp, filler_den n (i + 1) hj hk]
    exact congrArg some (mean_nat env _)
  · rename_i lt
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- What is in the roles `ks` of a fact of `p`, of `n` roles, is in the roles of one of the others too. -/
def Subset (P : Obj → List Obj → Prop) (p : Obj) (n : Nat) (ks : List Nat) (others : List (Obj × Nat × List Nat)) : Prop :=
  ∀ xs : List Obj, xs.length = n → P p xs → ∃ a ∈ others, ∃ ys : List Obj, ys.length = a.2.1 ∧ P a.1 ys ∧ ∀ i ∈ ks.zip a.2.2, ys[i.2 - 1]? = xs[i.1 - 1]?
/-- No two of these have facts with the same in their roles. -/
def Exclusive (P : Obj → List Obj → Prop) (these : List (Obj × Nat × List Nat)) : Prop :=
  these.Pairwise fun a b => ∀ xs ys : List Obj, xs.length = a.2.1 → ys.length = b.2.1 → P a.1 xs → P b.1 ys → ¬ ∀ i ∈ a.2.2.zip b.2.2, ys[i.2 - 1]? = xs[i.1 - 1]?

/-- The first and each of the others have the same in their roles. -/
def Equal (P : Obj → List Obj → Prop) (a : Obj × Nat × List Nat) (others : List (Obj × Nat × List Nat)) : Prop :=
  ∀ b ∈ others, Subset P a.1 a.2.1 a.2.2 [b] ∧ Subset P b.1 b.2.1 b.2.2 [a]

/-- That objects ⟨fact type, roles⟩ say these roles, each of which there is. -/
structure Roles (w : World) (others : List Ob) (rs : List (Ob × List Nat)) : Prop where
  same : others.map (fun a => (a.part 1, (rolesIn a).map Ob.den)) = rs.map fun a => (a.1, a.2.map role)
  known : ∀ a ∈ rs, IsPredicate w a.1
  good : ∀ a ∈ rs, a.2.Nodup ∧ ∀ j ∈ a.2, j ≠ 0 ∧ j ≤ (w.typesOf a.1).length
/-- With how many roles its fact type has. -/
def World.size (w : World) (a : Ob × List Nat) : Obj × Nat × List Nat := (a.1.den, (w.typesOf a.1).length, a.2)
def World.sized (w : World) (rs : List (Ob × List Nat)) : List (Obj × Nat × List Nat) := rs.map w.size

theorem Roles.of {others : List Ob} {rs : List (Ob × List Nat)} (r : Roles w others rs) {a : Ob} (h : a ∈ others) :
    ∃ b ∈ rs, a.part 1 = b.1 ∧ (rolesIn a).map Ob.den = b.2.map role := by
  obtain ⟨b, hb, e⟩ := List.mem_map.1 (r.same ▸ List.mem_map_of_mem (f := fun a : Ob => (a.part 1, (rolesIn a).map Ob.den)) h)
  simp only [Prod.mk.injEq] at e
  exact ⟨b, hb, e.1.symm, e.2.symm⟩
theorem Roles.has {others : List Ob} {rs : List (Ob × List Nat)} (r : Roles w others rs) {b : Ob × List Nat} (h : b ∈ rs) :
    ∃ a ∈ others, a.part 1 = b.1 ∧ (rolesIn a).map Ob.den = b.2.map role := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 (r.same ▸ List.mem_map_of_mem (f := fun a : Ob × List Nat => (a.1, a.2.map role)) h)
  simp only [Prod.mk.injEq] at e
  exact ⟨a, ha, e.1, e.2⟩

theorem given_get {xs : List Obj} {i : Nat} (lo : i ≠ 0) (hi : i ≤ xs.length) : xs[i - 1]? = some (given xs i) := by
  simp [given, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i - 1 < xs.length by omega)]

/-- ⟨subset, ⟨p, ks⟩, ⟨q, js⟩⟩, and every kind that asks as much. -/
theorem subset_says (made : w.Made) {p : Ob} {ts ks others : List Ob} {ks' : List Nat} {rs : List (Ob × List Nat)} (h : IsPredicate w p)
    (hk : ks.map Ob.den = ks'.map role) (small : ∀ k ∈ ks', k ≠ 0 ∧ k ≤ ts.length) (r : Roles w others rs)
    (none : (w.look "none").kind = "none") (work : ∀ dn ∈ subsetOf w p ts ks others, Workable w dn) :
    (∀ dn ∈ subsetOf w p ts ks others, Clean w dn) ↔ Subset w.meaning.P p.den ts.length ks' (w.sized rs) := by
  simp only [subsetOf, List.mem_singleton, forall_eq] at work ⊢
  rw [clean_iff made work]
  simp only [List.mem_cons, forall_eq_or_imp, each_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  generalize ts.length = n at small
  have kmem : ∀ v ∈ ks.map Ob.den, ∃ k ∈ ks', v = role k := by
    intro v hv; rw [hk] at hv; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv; exact ⟨k, hk, rfl⟩
  have memk : ∀ k ∈ ks', role k ∈ ks.map Ob.den := by intro k h; rw [hk]; exact List.mem_map_of_mem h
  -- that no fact of an alternative has these in its roles
  have alt : ∀ a ∈ others, ∀ b ∈ rs, a.part 1 = b.1 → (rolesIn a).map Ob.den = b.2.map role → ∀ env,
      Holds w.meaning (Ob.ofList ["none", .ofList [filling w n ks a], .ofList ks]).den env ↔
      ∀ ys : List Obj, ys.length = (w.typesOf b.1).length → (∀ i ∈ ks'.zip b.2, ys[i.2 - 1]? = some (env i.1)) → ¬ w.meaning.P b.1.den ys := by
    intro a _ b hb e1 e2 env
    rw [Ob.den_ofList, List.map_cons, List.map_cons, List.map_cons, List.map_nil, Ob.den_ofList, Ob.den_ofList, holds_none _ _ _ _ _ (by rw [meaning_kind, none])]
    simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq, not_exists, not_and]
    have hp := r.known b hb
    obtain ⟨nd, bs⟩ := r.good b hb
    have says := fun env => holds_filling (w := w) (a := a) (by rw [e1]; exact hp) (n := n) e2 hk env
    simp only [says, e1]
    constructor
    · intro none ys ly same py
      obtain ⟨env', h1, h2⟩ := filled_way env (fun k h => (small k h).2) same
      refine none env' (fun v hv => ?_) (by rw [← ly, h2]; exact py)
      obtain ⟨k, hk, rfl⟩ := kmem v hv
      show mean env' (role k) = mean env (role k)
      rw [show role k = (Ob.ofNat k).den from (Ob.den_ofNat k).symm, mean_nat, mean_nat, h1 k (small k hk).2]
    · intro all env' h1 py
      refine all _ (by simp [filled]) (fun i hi => ?_) py
      have := bs _ (List.of_mem_zip hi).2
      rw [filled_get env' nd hi this.1 this.2]
      have e := h1 (role i.1) (memk _ (List.of_mem_zip hi).1)
      rw [show role i.1 = (Ob.ofNat i.1).den from (Ob.den_ofNat _).symm, mean_nat, mean_nat] at e
      rw [e]
  constructor
  · intro clean xs lx px
    subst lx
    have := clean (given xs)
    refine Classical.byContradiction fun ne => this ⟨by rw [holds_leg h, mean_upTo]; exact px, fun a ha => ?_⟩
    obtain ⟨b, hb, e1, e2⟩ := r.of ha
    refine (alt a ha b hb e1 e2 _).2 fun ys ly same py => ne ?_
    refine ⟨_, List.mem_map_of_mem hb, ys, ly, py, fun i hi => ?_⟩
    have := small _ (List.of_mem_zip hi).1
    rw [same i hi, given_get this.1 this.2]
  · rintro sub env ⟨hp, all⟩
    rw [holds_leg h] at hp
    obtain ⟨b', hb', ys, ly, py, same⟩ := sub _ (by simp) hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨a, ha, e1, e2⟩ := r.has hb
    refine (alt a ha b hb e1 e2 env).1 (all a ha) ys ly (fun i hi => ?_) py
    have := small _ (List.of_mem_zip hi).1
    have e : i.1 - 1 + 1 = i.1 := by omega
    rw [same i hi, means_up, ite_eq_left (by omega), e]

/-- That what the one has in its roles, the other has. -/
theorem within_says (made : w.Made) {a b : Ob} {a' b' : Ob × List Nat} (r : Roles w [a, b] [a', b']) (none : (w.look "none").kind = "none")
    (work : ∀ dn ∈ within w a [b], Workable w dn) :
    (∀ dn ∈ within w a [b], Clean w dn) ↔ Subset w.meaning.P (w.size a').1 (w.size a').2.1 (w.size a').2.2 [w.size b'] := by
  have same := r.same
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at same
  have r' : Roles w [b] [b'] := ⟨by simp [same.2], fun x h => r.known x (.tail _ h), fun x h => r.good x (.tail _ h)⟩
  have := subset_says made (by rw [same.1.1]; exact r.known a' (.head _)) same.1.2 (by rw [same.1.1]; exact (r.good a' (.head _)).2) r' none work
  rw [within, this, same.1.1]; rfl
/-- ⟨equality, ⟨p, ks⟩, ⟨q, js⟩, …⟩ -/
theorem equality_says (made : w.Made) {o : Ob} {a' : Ob × List Nat} {rs : List (Ob × List Nat)} (r : Roles w (o.part 2 :: drop 2 o.items) (a' :: rs))
    (none : (w.look "none").kind = "none") (work : ∀ dn ∈ equalityAsks o w, Workable w dn) :
    (∀ dn ∈ equalityAsks o w, Clean w dn) ↔ Equal w.meaning.P (w.size a') (w.sized rs) := by
  have same := r.same
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
  obtain ⟨⟨e1, e2⟩, same⟩ := same
  have rest : Roles w (drop 2 o.items) rs := ⟨same, fun a h => r.known a (.tail _ h), fun a h => r.good a (.tail _ h)⟩
  have two : ∀ b ∈ drop 2 o.items, ∀ b' ∈ rs, b.part 1 = b'.1 → (rolesIn b).map Ob.den = b'.2.map role → Roles w [o.part 2, b] [a', b'] ∧ Roles w [b, o.part 2] [b', a'] := by
    intro b _ b' hb' f1 f2
    refine ⟨⟨by simp [e1, e2, f1, f2], ?_, ?_⟩, ⟨by simp [e1, e2, f1, f2], ?_, ?_⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨r.known _ (.head _), rest.known _ hb'⟩
    · exact ⟨r.good _ (.head _), rest.good _ hb'⟩
    · exact ⟨rest.known _ hb', r.known _ (.head _)⟩
    · exact ⟨rest.good _ hb', r.good _ (.head _)⟩
  simp only [equalityAsks, gather_eq, List.mem_flatMap, List.mem_append, forall_exists_index, and_imp] at work ⊢
  have pair := fun b hb b' hb' f1 f2 => and_congr (within_says made (two b hb b' hb' f1 f2).1 none fun dn h => work dn b hb (.inl h))
    (within_says made (two b hb b' hb' f1 f2).2 none fun dn h => work dn b hb (.inr h))
  constructor
  · intro clean b'' hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    obtain ⟨b, hb, f1, f2⟩ := rest.has hb'
    exact (pair b hb b' hb' f1 f2).1 ⟨fun dn h => clean dn b hb (.inl h), fun dn h => clean dn b hb (.inr h)⟩
  · intro eq dn b hb h
    obtain ⟨b', hb', f1, f2⟩ := rest.of hb
    have := (pair b hb b' hb' f1 f2).2 (eq _ (List.mem_map_of_mem hb'))
    exact h.elim (this.1 dn) (this.2 dn)

/-- ⟨mandatory, t, ⟨p, r⟩, …⟩ -/
theorem mandatory_says (made : w.Made) {o : Ob} {rs : List (Ob × Nat)} (r : Roles w (drop 2 o.items) (rs.map fun a => (a.1, [a.2])))
    (h : IsPredicate w (o.part 2)) (one : (w.typesOf (o.part 2)).length = 1) (none : (w.look "none").kind = "none")
    (work : ∀ dn ∈ mandatoryAsks o w, Workable w dn) :
    (∀ dn ∈ mandatoryAsks o w, Clean w dn) ↔
      Mandatory w.meaning.P (o.part 2).den (rs.map fun a => (a.1.den, (w.typesOf a.1).length, a.2)) := by
  rw [mandatoryAsks, subset_says (ks' := [1]) made h (by simp [show (1 : Ob) = .ofNat 1 from rfl, Ob.den_ofNat, role]) (by simp [one]) r none work, one]
  constructor
  · intro sub x px
    obtain ⟨a', ha', ys, ly, py, same⟩ := sub [x] rfl px
    simp only [World.sized, List.map_map, List.mem_map] at ha'
    obtain ⟨a, ha, rfl⟩ := ha'
    exact ⟨_, List.mem_map_of_mem ha, ys, ly, by simpa using same (1, a.2) (by simp [World.size]), py⟩
  · intro must xs lx px
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 lx
    obtain ⟨a', ha', ys, ly, e, py⟩ := must x px
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    refine ⟨w.size (a.1, [a.2]), by simp only [World.sized, List.map_map, List.mem_map]; exact ⟨a, ha, rfl⟩, ys, ly, py, ?_⟩
    simpa [World.size] using e

/-- ⟨exclusion, t, ⟨p, r⟩, …⟩ -/
theorem apart_says (made : w.Made) : ∀ {these : List Ob} {rs : List (Ob × List Nat)}, Roles w these rs → (∀ dn ∈ apart w these, Workable w dn) →
    ((∀ dn ∈ apart w these, Clean w dn) ↔ Exclusive w.meaning.P (w.sized rs))
  | [], rs, r, _ => by
    have : rs = [] := by simpa using r.same.symm
    subst this; simp [apart, Exclusive, World.sized]
  | a :: rest, [], r, _ => by simpa using r.same
  | a :: rest, b :: rs, r, work => by
    have same := r.same
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
    have r' : Roles w rest rs := ⟨same.2, fun a h => r.known a (.tail _ h), fun a h => r.good a (.tail _ h)⟩
    obtain ⟨⟨e1, e2⟩, -⟩ := same
    obtain ⟨-, bs⟩ := r.good b (.head _)
    have hb := r.known b (.head _)
    simp only [apart, each_eq, List.mem_append, List.mem_map] at work ⊢
    have ih := apart_says made r' fun dn h => work dn (.inr h)
    simp only [World.sized, List.map_cons, Exclusive, List.pairwise_cons, or_imp, forall_and] at ih ⊢
    refine and_congr ?_ ih
    simp only [forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_map]
    have pair : ∀ c ∈ rest, ∀ d ∈ rs, c.part 1 = d.1 → (rolesIn c).map Ob.den = d.2.map role →
        (Clean w (denial ((w.typesOf (a.part 1)).length + (w.typesOf (c.part 1)).length) [.ofList (a.part 1 :: upTo (w.typesOf (a.part 1)).length),
          filling w (w.typesOf (a.part 1)).length (rolesIn a) c] (typed (w.typesOf (a.part 1)) (rolesIn a)) []) ↔
        ∀ xs ys : List Obj, xs.length = (w.typesOf b.1).length → ys.length = (w.typesOf d.1).length → w.meaning.P b.1.den xs → w.meaning.P d.1.den ys →
          ¬ ∀ i ∈ b.2.zip d.2, ys[i.2 - 1]? = xs[i.1 - 1]?) := by
      intro c hc d hd c1 c2
      rw [clean_iff made (work _ (.inl ⟨c, hc, rfl⟩))]
      obtain ⟨nd, ds⟩ := r.good d (.tail _ hd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_and]
      have h1 := fun env => holds_leg (w := w) (p := a.part 1) (by rw [e1]; exact hb) (upTo (w.typesOf (a.part 1)).length) env
      have h2 := fun env => holds_filling (w := w) (a := c) (by rw [c1]; exact r.known d (.tail _ hd)) (n := (w.typesOf (a.part 1)).length) c2 e2 env
      simp only [h1, h2]
      rw [e1, c1]
      constructor
      · intro none xs ys lx ly px py same
        obtain ⟨env, he, hf⟩ := filled_way (n := xs.length) (js := d.2) (ks := b.2) (given xs) (ys := ys) (fun k h => by rw [lx]; exact (bs k h).2) (fun i hi => by
          have := bs _ (List.of_mem_zip hi).1
          rw [same i hi, given_get this.1 (by omega)])
        have all : ((upTo xs.length).map Ob.den).map (mean env) = xs := by
          apply List.ext_getElem?
          intro i
          rw [means_up]
          by_cases lt : i < xs.length
          · rw [ite_eq_left lt, he _ (by omega)]
            exact (given_get (i := i + 1) (by omega) (by omega)).symm
          · rw [ite_eq_right lt, List.getElem?_eq_none (by omega)]
        refine none env (by rw [← lx, all]; exact px) ?_
        rw [← lx, ← ly, hf]; exact py
      · intro no env px py
        refine no _ _ (by simp) (by simp [filled]) px py fun i hi => ?_
        have h1 := bs _ (List.of_mem_zip hi).1
        have h2 := ds _ (List.of_mem_zip hi).2
        have e : i.1 - 1 + 1 = i.1 := by omega
        rw [filled_get env nd hi h2.1 h2.2, means_up, ite_eq_left (by omega), e]
    constructor
    · intro clean d hd
      obtain ⟨c, hc, c1, c2⟩ := r'.has hd
      exact (pair c hc d hd c1 c2).1 (clean c hc)
    · intro ex c hc
      obtain ⟨d, hd, c1, c2⟩ := r'.of hc
      exact (pair c hc d hd c1 c2).2 (ex d hd)

theorem exclusion_says (made : w.Made) {o : Ob} {rs : List (Ob × List Nat)} (r : Roles w (drop 2 o.items) rs)
    (work : ∀ dn ∈ exclusionAsks o w, Workable w dn) :
    (∀ dn ∈ exclusionAsks o w, Clean w dn) ↔ Exclusive w.meaning.P (w.sized rs) := apart_says made r work

/-- ⟨either, t, ⟨p, r⟩, …⟩: just one of the roles. -/
theorem either_says (made : w.Made) {o : Ob} {rs : List (Ob × Nat)} (r : Roles w (drop 2 o.items) (rs.map fun a => (a.1, [a.2])))
    (h : IsPredicate w (o.part 2)) (one : (w.typesOf (o.part 2)).length = 1) (none : (w.look "none").kind = "none")
    (work : ∀ dn ∈ eitherAsks o w, Workable w dn) :
    (∀ dn ∈ eitherAsks o w, Clean w dn) ↔ Mandatory w.meaning.P (o.part 2).den (rs.map fun a => (a.1.den, (w.typesOf a.1).length, a.2)) ∧
      Exclusive w.meaning.P (w.sized (rs.map fun a => (a.1, [a.2]))) := by
  simp only [eitherAsks, List.mem_append, or_imp, forall_and] at work ⊢
  exact and_congr (mandatory_says made r h one none work.1) (exclusion_says made r work.2)

/-! ### Values -/

/-- Everything of the type is one of these. -/
def Among (P : Obj → List Obj → Prop) (t : Obj) (vs : List Obj) : Prop := ∀ x, P t [x] → x ∈ vs
/-- ⟨among, t, v, …⟩ -/
theorem among_says (made : w.Made) {o : Ob} (h : IsPredicate w (o.part 2)) (other : (w.look "other").kind = "other")
    (work : ∀ dn ∈ amongAsks o w, Workable w dn) :
    (∀ dn ∈ amongAsks o w, Clean w dn) ↔ Among w.meaning.P (o.part 2).den ((drop 2 o.items).map Ob.den) := by
  simp only [amongAsks, List.mem_singleton, forall_eq] at work ⊢
  rw [clean_iff made work]
  simp only [List.mem_cons, forall_eq_or_imp, each_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have type : ∀ env, Holds w.meaning (Ob.ofList [o.part 2, 1]).den env ↔ w.meaning.P (o.part 2).den [env 1] := by
    intro env; rw [holds_leg h]; simp only [List.map_cons, List.map_nil]; rw [show (1 : Ob) = .ofNat 1 from rfl, mean_nat]
  have value : ∀ v : Ob, ∀ env, Holds w.meaning (Ob.ofList ["other", .ofList [1], .ofList [.ofList ["CONST", v]]]).den env ↔ env 1 ≠ v.den := by
    intro v env
    rw [Ob.den_ofList, List.map_cons, List.map_cons, List.map_cons, List.map_nil, Ob.den_ofList, Ob.den_ofList, holds_other _ _ _ _ _ (by rw [meaning_kind, other])]
    simp only [List.map_cons, List.map_nil, ne_eq, List.cons.injEq, and_true]
    rw [show (1 : Ob) = .ofNat 1 from rfl, mean_nat, Ob.den_ofList]; simp [mean, Obj.part, Obj.items]
  simp only [type, value]
  constructor
  · intro none x px
    have := none fun _ => x
    simp only [not_and, Classical.not_forall, Classical.not_not] at this
    obtain ⟨v, hv, e⟩ := this px
    exact List.mem_map.2 ⟨v, hv, e.symm⟩
  · rintro all env ⟨px, ne⟩
    obtain ⟨v, hv, e⟩ := List.mem_map.1 (all _ px)
    exact ne v hv e.symm

/-! ### Rings, and what there is not -/

/-- ⟨irreflexive, p⟩ -/
theorem irreflexive_says (made : w.Made) {o : Ob} (h : IsPredicate w (o.part 2)) (work : ∀ dn ∈ irreflexiveAsks o w, Workable w dn) :
    (∀ dn ∈ irreflexiveAsks o w, Clean w dn) ↔ Irreflexive w.meaning.P (o.part 2).den := by
  simp only [irreflexiveAsks, List.mem_singleton, forall_eq] at work ⊢
  rw [clean_iff made work]
  simp only [List.mem_singleton, forall_eq, holds_leg h, List.map_cons, List.map_nil]
  rw [show (1 : Ob) = .ofNat 1 from rfl]
  simp only [mean_nat]
  exact ⟨fun none x => none fun _ => x, fun none env => none _⟩

/-- ⟨never, p⟩ -/
theorem never_says (made : w.Made) {o : Ob} (h : IsPredicate w (o.part 2)) (work : ∀ dn ∈ neverAsks o w, Workable w dn) :
    (∀ dn ∈ neverAsks o w, Clean w dn) ↔ Never w.meaning.P (o.part 2).den (w.typesOf (o.part 2)).length := by
  simp only [neverAsks, List.mem_singleton, forall_eq] at work ⊢
  rw [clean_iff made work]
  generalize (w.typesOf (o.part 2)).length = n
  simp only [List.mem_singleton, forall_eq, holds_leg h]
  constructor
  · rintro none xs rfl; have := none (given xs); rwa [mean_upTo] at this
  · intro none env; exact none _ (by simp)

/-! ### Rules, and the facts of a name -/

theorem numbers_eq (vs : List Ob) : each (fun (i, _) => Ob.ofNat i) (numbered vs) = upTo vs.length := by
  apply List.ext_getElem?
  intro i
  simp only [upTo_get, each_eq, numbered, countFrom_eq, List.map_map, List.getElem?_map, List.getElem?_zipIdx]
  split
  · rename_i h; rw [List.getElem?_eq_getElem h]; simp [Nat.add_comm]
  · rename_i h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem good_upTo (n : Nat) : goodTerms (upTo n) = true := by
  simp only [goodTerms, all_eq, List.all_eq_true]
  intro v hv
  obtain ⟨i, h1, -, rfl⟩ := (mem_upTo n v).1 hv
  simp only [goodTerm, show (Ob.ofNat i).atomic = true from rfl, ite_true, number_ofNat, bne_iff_ne, ne_eq]; omega

/-- The ways of asking a name for its facts have a value in every role. -/
theorem facts_known {f : Ob} {vs : List Ob} {q after : Ob} (made : w.Made) (able : w.able [.ofList (f :: upTo vs.length)] q = some after) (al : Alike (.ofList vs) q) :
    ∀ e' ∈ w.ask [.ofList (f :: upTo vs.length)] (.ofList vs), ∀ t ∈ upTo vs.length, (value t e').den ≠ .nil := by
  have s := ask_says made able al
  obtain ⟨-, rfl⟩ := single_able (M := w.meaning) meaning_kind 1000 _ _ _ _ (good_upTo _) able
  have g := all_good (good_upTo vs.length)
  intro e' he t ht
  have al := alike_iff.1 (s.2 e' he) t.number
  rw [has_mark _ _ (fun u hu ua => by
    obtain ⟨u', hu', ua', e'⟩ := (mem_variables _ u.number).1 ⟨u, hu, ua, rfl⟩
    rw [← e']; exact ((goodTerm_iff u').1 (g u' hu')).1 ua'), mem_variables] at al
  have ta : t.atomic = true := by obtain ⟨i, -, -, rfl⟩ := (mem_upTo _ t).1 ht; rfl
  rw [value_part, ite_eq_left ta]
  exact al.2 (.inr ⟨t, ht, ta, rfl⟩)
theorem facts_full {f : Ob} {vs : List Ob} {q after : Ob} (made : w.Made) (able : w.able [.ofList (f :: upTo vs.length)] q = some after) (al : Alike (.ofList vs) q) :
    ∀ v ∈ w.facts f vs, ∀ x ∈ v.items, x.den ≠ .nil := by
  intro v hv x hx
  simp only [World.facts, numbers_eq] at hv
  obtain ⟨e', he, rfl⟩ := List.mem_map.1 (mem_of_distinct (by simpa [project] using hv))
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact facts_known made able al e' he t ht

/-- **A name gives just the facts that it has** with these values, where φ leaves a value open. -/
theorem facts_says (made : w.Made) {f : Ob} {vs : List Ob} {q after : Ob} (able : w.able [.ofList (f :: upTo vs.length)] q = some after)
    (al : Alike (.ofList vs) q) (xs : List Obj) : (∃ v ∈ w.facts f vs, v.den = .seq xs) ↔
      w.meaning.P f.den xs ∧ xs.length = vs.length ∧ ∀ (i : Nat) (v : Ob), vs[i]? = some v → v.den ≠ .nil → xs[i]? = some v.den := by
  have s := ask_says made able al
  have known := facts_known made able al
  obtain ⟨h, -⟩ := single_able (M := w.meaning) meaning_kind 1000 _ _ _ _ (good_upTo _) able
  have g := all_good (good_upTo vs.length)
  simp only [World.facts, numbers_eq]
  constructor
  · rintro ⟨v, hv, ev⟩
    obtain ⟨e', he, rfl⟩ := List.mem_map.1 (mem_of_distinct (by simpa [project] using hv))
    have own : Agrees e' fun i => (e'.part i).den := fun i _ _ => rfl
    obtain ⟨a, hold⟩ := (s.1 _).1 ⟨e', he, own⟩
    have hold := (holds_leg h _ _).1 (hold _ (List.mem_singleton.2 rfl))
    rw [Ob.den_ofList, values_mean own g (known e' he)] at ev
    have ev := Obj.seq.inj ev
    rw [ev] at hold
    refine ⟨hold, by rw [← ev]; simp, fun i v hi n => ?_⟩
    have lt := (List.getElem?_eq_some_iff.1 hi).1
    have := a (i + 1) (by omega) (by simp [part_ofList, List.getD_eq_getElem?_getD, hi, n])
    rw [← ev, means_up, ite_eq_left lt]
    refine congrArg some (this.symm.trans ?_)
    simp [part_ofList, List.getD_eq_getElem?_getD, hi]
  · rintro ⟨hp, len, fill⟩
    have a : Agrees (.ofList vs) (given xs) := by
      intro i hi n
      have e : (Ob.ofList vs).part i = (vs[i - 1]?).getD .nil := by simp [part_ofList, hi, List.getD_eq_getElem?_getD]
      rw [e] at n ⊢
      cases hv : vs[i - 1]? with
      | none => rw [hv] at n; simp at n
      | some v =>
        rw [hv] at n
        have := fill _ _ hv n
        simp only [given, List.getD_eq_getElem?_getD, this, Option.getD_some]
    have m := mean_upTo xs
    rw [len] at m
    obtain ⟨e', he, a'⟩ := (s.1 (given xs)).2 ⟨a, fun leg hl => by rw [List.mem_singleton.1 hl, holds_leg h, m]; exact hp⟩
    obtain ⟨y, hy, ey⟩ := distinct_has (List.mem_map_of_mem (f := fun e => Ob.ofList (values (upTo vs.length) e)) he)
    refine ⟨y, by simpa [project] using hy, ?_⟩
    rw [ey, Ob.den_ofList, values_mean a' g (known e' he), m]

/-- **A path as a fact type of its own has just the facts of its definition**: those for which some values make the head and every leg of it hold. -/
theorem path_says (h : Ob) (k : (w.look h).kind = "rule") {deep : Nat} (work : ∃ q after, ableTo w deep ((w.look h).part 3).items q = some after) (xs : List Obj) :
    w.meaning.P h.den xs ↔ ∃ env, xs = ((w.look h).part 2).items.map (fun t => mean env t.den) ∧ ∀ leg ∈ ((w.look h).part 3).items, Holds w.meaning leg.den env := by
  obtain ⟨q, after, ab⟩ := work
  rw [(meaning_populated w deep).rule h k q after ab]
  refine exists_congr fun env => ?_
  rw [← Ob.den_part, ← Ob.den_part, Ob.den_items, Ob.den_items, List.map_map, den_mem]
  rfl

/-! ### The completing mode: a constraint that supplies the facts which it asks for holds by that -/

theorem kind_list {x : Ob} (k : x.kind ≠ "") : x.atomic = false := by
  cases h : x.atomic with
  | false => rfl
  | true => cases x <;> first | exact absurd rfl k | cases h
/-- What is given by paths has just the facts that one of them has. -/
theorem given_says {leg q : Ob} {deep : Nat} (k : (w.look (leg.part 1)).kind = "any") (fit : fits (w.look (leg.part 1)) (ableTo w deep) leg q = true)
    (env : Env) : w.meaning.P (leg.part 1).den ((leg.items.tail.map Ob.den).map (mean env)) ↔
      ∃ x ∈ (w.look (leg.part 1)).items.tail, w.meaning.P x.den ((leg.items.tail.map Ob.den).map (mean env)) := by
  rw [fits_kind] at fit
  simp only [k, String.reduceEq, ite_true, ite_false, anyFits, Bool.and_eq_true, all_eq, List.all_eq_true, Option.isSome_iff_exists] at fit
  rw [(meaning_populated w deep).any _ k _ q fit.1 fit.2 env, AnySays]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [Ob.den_items, ← List.map_tail, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x.den, by rw [Ob.den_items, ← List.map_tail]; exact List.mem_map_of_mem hx, h⟩

/-- **What a path gives of a fact type, there is no need to look for**: a denial that asks for it finds nothing in any state. -/
theorem byDefinition_clean (made : w.Made) (none : (w.look "none").kind = "none") {dn : Ob} (h : byDefinition w dn = true) (work : Workable w dn) : Clean w dn := by
  obtain ⟨after, able⟩ := work
  rw [Clean, ask_none made able]
  intro env all
  unfold byDefinition at h
  split at h
  case h_2 => simp at h
  rename_i a n e
  simp only [Bool.and_eq_true, beq_iff_eq, Ob.is_iff, Text.same, Bool.or_eq_true, Ob.beq_iff, member_iff] at h
  obtain ⟨⟨⟨n1, len⟩, same⟩, giv⟩ := h
  have mem := able_mem (deep := 999) able
  rw [e] at all mem
  have ha := all a (.head _)
  have hn := all n (.tail _ (.head _))
  obtain ⟨qa, fa⟩ := mem a (.head _)
  obtain ⟨qn, fn⟩ := mem n (.tail _ (.head _))
  have kn : (w.look (n.part 1)).kind = "none" := by
    have : (n.part 1).den = (Ob.ofText "none").den := by rw [n1, Ob.den_ofText]
    rw [← kind_den, look_den w this, kind_den]; exact none
  rw [fits_kind] at fn
  simp only [kn, String.reduceEq, ite_true, ite_false, noneFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists] at fn
  obtain ⟨⟨⟨⟨⟨l3, a2⟩, a3⟩, -⟩, -⟩, inner, ab⟩ := fn
  rw [three l3 a2 a3, holds_none _ _ _ _ _ (by rw [meaning_kind, kn])] at hn
  refine hn ⟨env, fun _ _ => rfl, ?_⟩
  obtain ⟨b, eb⟩ : ∃ b, (n.part 2).items = [b] := List.length_eq_one_iff.1 len
  have pb : (n.part 2).part 1 = b := by unfold Ob.part at eb ⊢; simp only [eb]; rfl
  rw [pb] at same giv
  rw [eb] at ab ⊢
  obtain ⟨qb, fb⟩ := able_mem (deep := 998) ab b (.head _)
  simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq]
  have ne : ∀ {leg q : Ob} {deep : Nat}, fits (w.look (leg.part 1)) (ableTo w deep) leg q = true → (w.look (leg.part 1)).kind ≠ "" := by
    intro leg q deep f e; rw [fits_kind] at f; simp [e] at f
  have terms : a.items.tail.map Ob.den = b.items.tail.map Ob.den := by simpa using same
  -- a path stands for itself
  have own : ∀ {p : Ob}, p.kind = "rule" → w.look p = p := fun k => by unfold World.look; rw [kind_list (by rw [k]; decide)]; rfl
  have says : ∀ {leg : Ob}, (w.look (leg.part 1)).kind = "any" ∨ (leg.part 1).kind = "rule" → (w.look (leg.part 1)).kind ≠ "" →
      (Holds w.meaning leg.den env ↔ w.meaning.P (leg.part 1).den ((leg.items.tail.map Ob.den).map (mean env))) := by
    intro leg k ne
    rw [leg_den leg ne]
    refine holds_fact _ _ _ _ ?_
    rw [meaning_kind]
    rcases k with k | k
    · rw [k]; decide
    · rw [own k, k]; decide
  rcases giv with ⟨⟨kf, kp⟩, y, hy, ey⟩ | ⟨⟨⟨kf, kp⟩, y, hy, ey⟩, two⟩
  · rw [says (.inl kf) (ne fb), given_says kf fb]
    refine ⟨y, hy, ?_⟩
    rw [ey, ← terms]; exact (says (.inr kp) (ne fa)).1 ha
  · rw [says (.inr kp) (ne fb), ← terms]
    obtain ⟨x, hx, px⟩ := (given_says kf fa env).1 ((says (.inl kf) (ne fa)).1 ha)
    obtain ⟨z, ez⟩ : ∃ z, (w.look (a.part 1)).items.tail = [z] := List.length_eq_one_iff.1 (by simp [two])
    rw [ez, List.mem_singleton] at hx hy
    rw [← ey, hy, ← hx]; exact px

end Ast
