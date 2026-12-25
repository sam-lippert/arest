import Ast.Says.State
import Ast.Step
/-! What each kind of constraint says, as a statement of the population, for a fact type of any arity and any of its roles, and that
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

/-! ### Mandatory roles -/

theorem filling_eq (w : World) (a : Ob) : filling w a =
    .ofList (a.part 1 :: (upTo (w.typesOf (a.part 1)).length).map fun v => if Ob.ofNat v.number == a.part 2 then Ob.ofNat 1 else .ofNat (v.number + 1)) := by
  unfold filling
  congr 2
  refine List.map_congr_left fun v hv => ?_
  obtain ⟨i, -, -, rfl⟩ := (mem_upTo _ v).1 hv
  rfl

/-- ⟨mandatory, t, ⟨p, r⟩, …⟩ -/
theorem mandatory_says (made : w.Made) {o : Ob} {rs : List (Ob × Nat)}
    (alts : (drop 2 o.items).map (fun a => (a.part 1, (a.part 2).den)) = rs.map fun a => (a.1, role a.2))
    (roles : ∀ a ∈ rs, a.2 ≠ 0 ∧ a.2 ≤ (w.typesOf a.1).length) (h : IsPredicate w (o.part 2)) (hs : ∀ a ∈ rs, IsPredicate w a.1)
    (none : (w.look "none").kind = "none") (work : ∀ dn ∈ mandatoryAsks o w, Workable w dn) :
    (∀ dn ∈ mandatoryAsks o w, Clean w dn) ↔
      Mandatory w.meaning.P (o.part 2).den (rs.map fun a => (a.1.den, (w.typesOf a.1).length, a.2)) := by
  simp only [mandatoryAsks, List.mem_singleton, forall_eq] at work ⊢
  rw [clean_iff made work]
  simp only [List.mem_cons, forall_eq_or_imp, each_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have type : ∀ env, Holds w.meaning (Ob.ofList [o.part 2, 1]).den env ↔ w.meaning.P (o.part 2).den [env 1] := by
    intro env; rw [holds_leg h]; simp only [List.map_cons, List.map_nil]; rw [show (1 : Ob) = .ofNat 1 from rfl, mean_nat]
  -- that nothing fills the role of an alternative with what variable 1 is
  have alt : ∀ a ∈ drop 2 o.items, ∀ env, Holds w.meaning (Ob.ofList ["none", .ofList [filling w a], .ofList [1]]).den env ↔
      ∀ xs : List Obj, xs.length = (w.typesOf (a.part 1)).length → (∀ r, (a.part 2).den = role r → xs[r - 1]? = some (env 1)) → ¬ w.meaning.P (a.part 1).den xs := by
    intro a ha env
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (alts ▸ List.mem_map_of_mem (f := fun a : Ob => (a.part 1, (a.part 2).den)) ha)
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hp := hs b hb
    obtain ⟨r0, rn⟩ := roles b hb
    rw [e1] at hp rn
    rw [Ob.den_ofList, List.map_cons, List.map_cons, List.map_cons, List.map_nil, Ob.den_ofList, Ob.den_ofList, holds_none _ _ _ _ _ (by rw [meaning_kind, none])]
    simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq, filling_eq]
    rw [show (1 : Ob) = .ofNat 1 from rfl]
    simp only [mean_nat, holds_leg hp, not_exists, not_and]
    generalize (w.typesOf (a.part 1)).length = n at rn
    have same : ∀ i, (Ob.ofNat i == a.part 2) = true ↔ i = b.2 := by
      intro i; rw [Ob.beq_iff, ← e2, Ob.den_ofNat]; exact role_inj
    constructor
    · intro none xs lx fill px
      have fill := fill b.2 e2.symm
      refine none (fun i => if i = 1 then env 1 else xs.getD (i - 2) .nil) (by simp) ?_
      have : ((((upTo n).map fun v => if Ob.ofNat v.number == a.part 2 then Ob.ofNat 1 else .ofNat (v.number + 1)).map Ob.den).map
          (mean fun i => if i = 1 then env 1 else xs.getD (i - 2) .nil)) = xs := by
        apply List.ext_getElem?
        intro i
        rw [means_get (fun i => if Ob.ofNat i == a.part 2 then Ob.ofNat 1 else .ofNat (i + 1))]
        split
        · rename_i lt
          split
          · rename_i e
            have := (same _).1 e
            have at' : xs[i]? = some (env 1) := by rw [← fill, ← this, Nat.add_sub_cancel]
            rw [mean_nat, at']; rfl
          · rw [mean_nat]
            have : i + 1 + 1 - 2 = i := by omega
            simp [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < xs.length by omega)]
        · rw [List.getElem?_eq_none (by omega)]
      rw [this]; exact px
    · intro all env' h1 px
      refine all _ (by simp) (fun r e => ?_) px
      obtain rfl : b.2 = r := role_inj.1 (e2.trans e)
      rw [means_get (fun i => if Ob.ofNat i == a.part 2 then Ob.ofNat 1 else .ofNat (i + 1)), ite_eq_left (by omega)]
      have : b.2 - 1 + 1 = b.2 := by omega
      rw [this, ite_eq_left ((same _).2 rfl), mean_nat, h1]
  constructor
  · intro clean x px
    have := clean fun _ => x
    refine Classical.byContradiction fun ne => this ⟨(type _).2 px, fun a ha => (alt a ha _).2 fun xs lx fill pa => ne ?_⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (alts ▸ List.mem_map_of_mem (f := fun a : Ob => (a.part 1, (a.part 2).den)) ha)
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    exact ⟨_, List.mem_map_of_mem hb, xs, by rw [e1]; exact lx, fill b.2 e2.symm, by rw [e1]; exact pa⟩
  · rintro must env ⟨t, others⟩
    obtain ⟨a', ha', xs, lx, fill, pa⟩ := must _ ((type env).1 t)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨a, ha, e⟩ := List.mem_map.1 (alts ▸ List.mem_map_of_mem (f := fun a : Ob × Nat => (a.1, role a.2)) hb)
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    refine (alt a ha env).1 (others a ha) xs (by rw [e1]; exact lx) (fun r e => ?_) (by rw [e1]; exact pa)
    rw [e2] at e
    rw [← role_inj.1 e]; exact fill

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

/-- **A name gives just the facts that it has** with these values, where φ leaves a value open. -/
theorem facts_says (made : w.Made) {f : Ob} {vs : List Ob} (work : ∃ after, w.able [.ofList (f :: upTo vs.length)] (.ofList vs) = some after)
    (xs : List Obj) : (∃ v ∈ w.facts f vs, v.den = .seq xs) ↔
      w.meaning.P f.den xs ∧ xs.length = vs.length ∧ ∀ (i : Nat) (v : Ob), vs[i]? = some v → v.den ≠ .nil → xs[i]? = some v.den := by
  obtain ⟨after, able⟩ := work
  have s := ask_says made able
  obtain ⟨h, rfl⟩ := single_able (M := w.meaning) meaning_kind 1000 _ _ _ _ (good_upTo _) able
  have g := all_good (good_upTo vs.length)
  have known : ∀ e' ∈ w.ask [.ofList (f :: upTo vs.length)] (.ofList vs), ∀ t ∈ upTo vs.length, (value t e').den ≠ .nil := by
    intro e' he t ht
    have al := alike_iff.1 (s.2 e' he) t.number
    rw [has_mark _ _ (fun u hu ua => by
      obtain ⟨u', hu', ua', e'⟩ := (mem_variables _ u.number).1 ⟨u, hu, ua, rfl⟩
      rw [← e']; exact ((goodTerm_iff u').1 (g u' hu')).1 ua'), mem_variables] at al
    have ta : t.atomic = true := by obtain ⟨i, -, -, rfl⟩ := (mem_upTo _ t).1 ht; rfl
    rw [value_part, ite_eq_left ta]
    exact al.2 (.inr ⟨t, ht, ta, rfl⟩)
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

/-- **A rule has just the facts of its definition**: those for which some values make the head and every leg of its path hold. -/
theorem rule_says (h : Ob) (k : (w.look h).kind = "rule") (work : ∃ q after, w.able ((w.look h).part 3).items q = some after) (xs : List Obj) :
    w.meaning.P h.den xs ↔ ∃ env, xs = ((w.look h).part 2).items.map (fun t => mean env t.den) ∧ ∀ leg ∈ ((w.look h).part 3).items, Holds w.meaning leg.den env := by
  obtain ⟨q, after, ab⟩ := work
  rw [(meaning_populated w 1000).rule h k q after ab]
  refine exists_congr fun env => ?_
  rw [← Ob.den_part, ← Ob.den_part, Ob.den_items, Ob.den_items, List.map_map, den_mem]
  rfl

end Ast
