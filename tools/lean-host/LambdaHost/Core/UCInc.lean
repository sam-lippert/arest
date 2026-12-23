import LambdaHost.Core.UCr
/-
A UNIQUENESS CONSTRAINT CHECKED PER WRITE, IN A COUNT THAT DOES NOT GROW WITH THE RELATION. A relation that satisfies
the constraint still satisfies it with one more fact exactly when that fact is already there or its key is not yet
taken (incUC_spec): Codd's consistency checked per update, not over the whole relation again. The check reads the new
fact, the relation's facts and the relation's key index:

  incUC ks = member ∘ [1, 2] → T̄ ; not ∘ member ∘ [keyForm ks ∘ 1, 3]

It reads the key with the key form the relation's verdict uses (keyForm, UCr.lean), so one key index serves both:
keyIndex_eq says that index is keyForm applied to each fact. incUC_correct says the check answers T exactly when the
relation with the fact added satisfies the constraint, wherever the relation satisfied it before; incUC_cost says it
takes 7 applications for a fact already there and 14 + keyCost ks otherwise (15 for a key of one role, 15 + 4k for k
roles), whatever the size of the relation. Its two member lookups are besides that count: a store answers them from an
index (SQLite's UNIQUE index, a hash set) without a scan, where a host given a plain sequence scans it.

The key a fact is read under (key, UCr.lean) reads a position the fact does not have as the empty text, so the check
is ucSpec's verdict where every fact of the relation has the positions the key spans, as compileUCr_correct supposes;
the arity of the new fact is a hypothesis here (hx), and the relation's is the store's, which writes no shorter fact.
-/
namespace Core

theorem prim_member (x : Obj) (ys : List Obj) : prim "member" (.q [x, .q ys]) = some (tv (ys.any (Obj.beq x))) := by
  simp [prim]

/-- Where the hosts' equality on an embedding is equality, membership among embedded elements is membership. -/
theorem any_beq_emb {α : Type} [DecidableEq α] (emb : α → Obj)
    (he : ∀ a b, Obj.beq (emb a) (emb b) = decide (a = b)) (a : α) :
    ∀ L : List α, (L.map emb).any (Obj.beq (emb a)) = decide (a ∈ L)
  | [] => rfl
  | b :: L => by
    simp only [List.map_cons, List.any_cons, he, any_beq_emb emb he a L, List.mem_cons]
    by_cases h : a = b <;> simp [h]

theorem dedupL_emb {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y)) :
    ∀ xs : List α, dedupL (xs.map enc) = (ddS xs).map enc
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, dedupL, any_beq_emb enc h, ddS, dedupL_emb h xs]
    by_cases hx : x ∈ xs <;> simp [hx]

theorem beq_rows_eq (x y : List String) : Obj.beq (row x) (row y) = decide (x = y) := by
  rw [beq_rows]; by_cases h : x = y <;> simp [h]

theorem beq_atoms_eq (s t : String) : Obj.beq (.a s) (.a t) = decide (s = t) := by
  rw [beq_atoms]; by_cases h : s = t <;> simp [h]

/-- With one fact more, a relation that satisfied the constraint still does exactly when the fact was there already or
its key is not yet taken. -/
theorem incUC_spec {β : Type} (f : List String → β) (x : List String) (R : List (List String)) (h : InjOn f R) :
    InjOn f (x :: R) ↔ (x ∈ R ∨ f x ∉ R.map f) := by
  constructor
  · intro hi
    by_cases hx : x ∈ R
    · exact Or.inl hx
    · refine Or.inr fun hm => ?_
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      have hyx : y = x := hi y (List.mem_cons_of_mem _ hy) x (by simp) hfy
      exact hx (hyx ▸ hy)
  · intro hc a ha b hb hab
    rcases hc with hx | hk
    · have ha' : a ∈ R := by rcases List.mem_cons.mp ha with e | e; exact e ▸ hx; exact e
      have hb' : b ∈ R := by rcases List.mem_cons.mp hb with e | e; exact e ▸ hx; exact e
      exact h a ha' b hb' hab
    · rcases List.mem_cons.mp ha with ea | ea <;> rcases List.mem_cons.mp hb with eb | eb
      · rw [ea, eb]
      · rw [ea] at hab; exact absurd (List.mem_map.mpr ⟨b, eb, hab.symm⟩) hk
      · rw [eb] at hab; exact absurd (List.mem_map.mpr ⟨a, ea, hab⟩) hk
      · exact h a ea b eb hab

/-! ## The check, for any key form -/

/-- The check of one write with a key form: the new fact, the relation's facts, the relation's key index. -/
def incG (kf : Form) : Form :=
  .cond (.comp (.prim "member") (.pair (.sel 1) (.sel 2))) (.const T)
    (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp kf (.sel 1)) (.sel 3))))

/-- What it reads, for keys embedded by emb. -/
def incObjG {α : Type} (emb : α → Obj) (kfun : List String → α) (x : List String) (R : List (List String)) : Obj :=
  .q [row x, .q (R.map row), .q ((R.map kfun).map emb)]

theorem incG_member {α : Type} (emb : α → Obj) (kfun : List String → α) (x : List String) (R : List (List String)) :
    evF (.comp (.prim "member") (.pair (.sel 1) (.sel 2))) (incObjG emb kfun x R) = some (tv (decide (x ∈ R))) := by
  have h2 : ([row x, Obj.q (R.map row), Obj.q ((R.map kfun).map emb)])[2 - 1]? = some (Obj.q (R.map row)) := rfl
  simp only [incObjG, evF_comp, evF_pair, evF_sel, Nat.sub_self, List.getElem?_cons_zero, h2, Option.bind_some,
    evF_prim, prim_member, any_beq_rows]

theorem incG_correct {α : Type} [DecidableEq α] (kf : Form) (emb : α → Obj)
    (he : ∀ a b, Obj.beq (emb a) (emb b) = decide (a = b)) (kfun : List String → α) (x : List String)
    (R : List (List String)) (h : InjOn kfun R) (hk : evF kf (row x) = some (emb (kfun x))) :
    ∃ b, evF (incG kf) (incObjG emb kfun x R) = some (tv b) ∧ (b = true ↔ InjOn kfun (x :: R)) := by
  have hm := incG_member emb kfun x R
  rw [incUC_spec _ x R h]
  by_cases hin : x ∈ R
  · refine ⟨true, ?_, by simp [hin]⟩
    rw [incG, evF_cond_T _ _ _ _ (by rw [hm]; simp [hin, tv])]
    rfl
  · refine ⟨!decide (kfun x ∈ R.map kfun), ?_, by simp [hin]⟩
    rw [incG, evF_cond_F _ _ _ _ (by rw [hm]; simp [hin, tv])]
    have h3 : ([row x, Obj.q (R.map row), Obj.q ((R.map kfun).map emb)])[3 - 1]? =
        some (Obj.q ((R.map kfun).map emb)) := rfl
    simp only [incObjG, evF_comp, evF_pair, evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, hk, h3]
    rw [evF_prim, prim_member, any_beq_emb emb he, Option.bind_some, evF_prim, prim_not]

theorem evC_cond_T (p f g : Form) (x : Obj) (c : Nat) (h : evC p x = some (T, c)) :
    evC (.cond p f g) x = (evC f x).map fun (v, d) => (v, 1 + c + d) := by
  simp [evC, h, T]

theorem evC_cond_F (p f g : Form) (x : Obj) (c : Nat) (h : evC p x = some (F, c)) :
    evC (.cond p f g) x = (evC g x).map fun (v, d) => (v, 1 + c + d) := by
  simp [evC, h, F]

theorem incG_cost {α : Type} (kf : Form) (emb : α → Obj) (kfun : List String → α) (x : List String)
    (R : List (List String)) (c : Nat) (hk : evC kf (row x) = some (emb (kfun x), c)) :
    (evC (incG kf) (incObjG emb kfun x R)).map Prod.snd = some (if x ∈ R then 7 else 14 + c) := by
  have h2 : ([row x, Obj.q (R.map row), Obj.q ((R.map kfun).map emb)])[2 - 1]? = some (Obj.q (R.map row)) := rfl
  have hm : evC (.comp (.prim "member") (.pair (.sel 1) (.sel 2))) (incObjG emb kfun x R) =
      some (tv (decide (x ∈ R)), 5) := by
    simp only [incObjG, evC_comp, evC_pair, evC_sel, Nat.sub_self, List.getElem?_cons_zero, h2, Option.map_some,
      Option.bind_some, evC_prim, prim_member, any_beq_rows]
  by_cases hin : x ∈ R
  · rw [incG, evC_cond_T _ _ _ _ 5 (by rw [hm]; simp [hin, tv])]
    simp [hin, evC_const]
  · rw [incG, evC_cond_F _ _ _ _ 5 (by rw [hm]; simp [hin, tv])]
    have h3 : ([row x, Obj.q (R.map row), Obj.q ((R.map kfun).map emb)])[3 - 1]? =
        some (Obj.q ((R.map kfun).map emb)) := rfl
    simp only [incObjG, evC_comp, evC_pair, evC_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some,
      Option.map_some, hk, h3, evC_prim, prim_member, prim_not, hin, ite_false]
    congr 1
    omega

/-! ## The check of a uniqueness constraint -/

/-- The check of one write against a uniqueness constraint's relation and key index. -/
def incUC (ks : List Nat) : Form := incG (keyForm ks)

/-- What it reads: the fact, the relation, and the relation's key index. -/
def incObj (ks : List Nat) (x : List String) (R : List (List String)) : Obj := .q [row x, .q (R.map row), keyIndex ks R]

theorem incUC_correct (ks : List Nat) (x : List String) (R : List (List String)) (h : InjOn (key ks) R)
    (hx : ∀ k ∈ ks, k < x.length) :
    ∃ b, evF (incUC ks) (incObj ks x R) = some (tv b) ∧ (b = true ↔ InjOn (key ks) (x :: R)) := by
  have gen := incG_correct (keyF ks) row beq_rows_eq (key ks) x R h (keyF_correct x ks hx)
  match ks, h, hx, gen with
  | [k], h, hx, _ =>
    obtain ⟨b, hb, hi⟩ := incG_correct (.sel (k + 1)) Obj.a beq_atoms_eq (valAt k) x R ((injOn_valAt k R).mpr h)
      (sel_val k x (hx k (by simp)))
    exact ⟨b, hb, hi.trans (injOn_valAt k (x :: R))⟩
  | [], _, _, g => exact g
  | _ :: _ :: _, _, _, g => exact g

/-- A write's check takes 7 applications when the fact is there already and 14 + keyCost ks when it is not (15 for a
key of one role, 15 + 4k for k roles), whatever the size of the relation, besides its two member lookups. -/
theorem incUC_cost (ks : List Nat) (x : List String) (R : List (List String)) (hx : ∀ k ∈ ks, k < x.length) :
    (evC (incUC ks) (incObj ks x R)).map Prod.snd = some (if x ∈ R then 7 else 14 + keyCost ks) := by
  have gen := incG_cost (keyF ks) row (key ks) x R (1 + 4 * ks.length) (keyF_cost x ks hx)
  match ks, hx, gen with
  | [k], hx, _ => exact incG_cost (.sel (k + 1)) Obj.a (valAt k) x R 1 (sel_val_cost k x (hx k (by simp)))
  | [], _, g => exact g
  | _ :: _ :: _, _, g => exact g

end Core
