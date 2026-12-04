import LambdaHost.OpenWorld

/-
The three-valued evaluator over relational recipes (fed:ev3) against the open-world semantics of LambdaHost.OpenWorld:
Definition 3 lifted from ground facts to the rows of a recipe, and to derived fact types defined in terms of themselves.

What is modelled. Populations (fact types, `φ`) whose rows are lists of values; a ground fact (GFact) is a fact type and
a row, so OpenWorld's Schema and Knowledge apply as they are. Each population has finite candidate rows (`cand`: the
rows over the instances the store holds, as fed:dom and fed:ev3_pos take them). A completion of what is known
(Completion) is a two-valued population agreeing with every value val3 knows (stored facts, the read entities'
documents, closed-world types) and holding no row outside the candidates. Recipes (Recipe): a population, flat (one
row to rows: sel, starts, contains, cmp, proj, calc, pairwith, flat), join (join, joinon), union (a derived fact type
stated by several rules), minus, and agg (count, sum, min, max). Their two-valued meaning over a population (mem2) and
their three-valued answer (val, Kleene's strong logic over rows) range over candidates, so both are computable; ev3
lists a recipe's candidates known true (T) and unknown (U), every other row known false.

Proved. (5) Soundness: each row of T is in the recipe's meaning in every completion (ev3_sound_T), each row outside T
and U in none (ev3_sound_F), T and U disjoint (ev3_disjoint); per form: a minus row is known in exactly where known in
the first and known out of the second (val_minus_true, val_minus_false), an aggregate row is known exactly where no
candidate row of its group is unknown (val_agg_known), and flat, join and union rows as Kleene's "some"
(val_flat_true, val_flat_false, val_join_true, val_union_true); by induction over recipes, val_sound. (6) Recursion:
Fitting's operator (step) over a program whose rules may read their own heads is monotone in the information order;
iterated from all unknown it reaches a fixpoint within as many rounds as there are candidate head rows (lfp,
lfp_fixpoint), the least one (lfp_least), sound for every model of the rules over every completion (fitting_sound), a
model being any fixpoint of the immediate consequence operator, the least model of a positive program and the perfect
model of a stratified one among them. A head met again while it is evaluated, answered unknown in every row not already
known true by a sound approximation, as fed:ev3_ft answers it with nothing known true, is sound (meet_again_sound,
meet_again_bottom_sound); answered by its two-valued rows as known true it is not (meet_again_two_valued_unsound).
(7) Coverage: a row's membership is a function of the facts it rests on (rests, mem2_local); its dependence set (dep,
the entities owning the facts it rests on that are not known) is every entity a completion can change it through
(dep_semantic); where every fact it rests on is covered, it is decided (decided_of_covered, OpenWorld.complete_on_cover
for a recipe row), so where the entity of each external fact it rests on was read (decided_of_read), or each entity of
its dependence set was read and each of its gaps is external (decided_of_dep_read); a walk over links closed under
every link and holding the row's own entities reaches every entity of the dependence set reachable from them
(walk_covers_dep), and a walk so read decides the row (decided_of_walk). (8) Monotonicity: reading more never moves a
row out of T nor makes a row known false unknown (ev3_read_monotone).

Corrected. As phrased, "every entity of the dependence set read decides the row" is false where a gap is an open-world
stored fact, which no read decides (dep_read_owa_undecided): every gap must be external. A completion must hold no row
outside the candidates: a finite U cannot list every row an unread entity's facts may make true otherwise, so the
candidates are an assumption here as in fed:ev3_pos. Fitting's fixpoint is sound for every model, and not complete for
the least one (lfp_not_complete: under the rule "h if h", h(1) is false in every completion's least model and is left
unknown).

The implementation's shapes, set at a time with X none (Brackets: T within the meaning, the meaning within T and U, in
a completion): a form of one source as fed:ev3_one2 with fed:tu3 (brackets_flat), a join as fed:ev3_two2
(brackets_join), the rules of a fact type as fed:ev3_ft3 (brackets_union), a minus as fed:mi3 and fed:mi_known, with
the second operand's lists bracketing it (brackets_minus) or a gap it may lack beyond them that its coverage asks of
each row (brackets_minus_gap) — each sound. An aggregate as fed:ag4 is not (ag4_unsound): a group with an unknown row
is answered with one unknown row, the fold of every row of the group, so a value the group takes in a completion where
the unknown row does not hold is answered false.

Executable: uniq, subs, kex, cands, mem2, val, leaves, ev3, rests, dep, walk, step, fit, lfp, tp, tu, joinRows,
aggRows, ag4 (the exhibits are checked by `decide`). Propositions: ILe, LeafSound, Completion, Reach, IsModel, SoundFor,
IntLe, Stable, Brackets.

What is not modelled. X as fed:ev3 lists it (entities, links, federated types): here U lists every unknown candidate,
and a gap a set-at-a-time answer leaves out is a predicate on rows (brackets_minus_gap). How the store's candidates are
found, and an entity a document names that the store does not hold. Time, and the fetch itself, as in OpenWorld.
-/

namespace OpenWorldEval
open OpenWorld

set_option linter.unusedSectionVars false

abbrev Row (V : Type) := List V

/-! ## Lists -/

/-- A list without repeats, in the order of first occurrence from the right. -/
def uniq {β : Type} [DecidableEq β] : List β → List β
  | [] => []
  | x :: xs => if x ∈ uniq xs then uniq xs else x :: uniq xs

theorem mem_uniq {β : Type} [DecidableEq β] {x : β} {l : List β} : x ∈ uniq l ↔ x ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons y ys ih =>
    unfold uniq
    by_cases h : y ∈ uniq ys
    · rw [ite_eq_left h, ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem _ hx
      · intro hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst hx; exact ih.mp h
        · exact hx
    · rw [ite_eq_right h, List.mem_cons, List.mem_cons, ih]

/-- Every sublist, order kept. -/
def subs {β : Type} : List β → List (List β)
  | [] => [[]]
  | x :: xs => (subs xs).map (x :: ·) ++ subs xs

theorem filter_mem_subs {β : Type} (p : β → Bool) (l : List β) : l.filter p ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons x xs ih =>
    unfold subs
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · rw [List.filter_cons_of_neg hp]
      exact List.mem_append_right _ ih

/-! ## Kleene's existential over a finite list -/

/-- Kleene's strong "some": true if some element is true, false if every one is false, unknown otherwise. -/
def kex {β : Type} (l : List β) (q : β → Option Bool) : Option Bool :=
  l.foldr (fun x acc => kor (q x) acc) (some false)

/-- The information order on three values: `a ⊑ b` when every value `a` knows, `b` knows alike. -/
def ILe (a b : Option Bool) : Prop := ∀ x, a = some x → b = some x

theorem ILe.refl (a : Option Bool) : ILe a a := fun _ h => h

theorem ILe.antisymm {a b : Option Bool} (h₁ : ILe a b) (h₂ : ILe b a) : a = b := by
  cases a with
  | some x => exact (h₁ x rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some y => exact h₂ y rfl

theorem kor_some (a b : Bool) : kor (some a) (some b) = some (a || b) := by
  cases a <;> cases b <;> rfl

theorem kand_some (a b : Bool) : kand (some a) (some b) = some (a && b) := by
  cases a <;> cases b <;> rfl

theorem kex_sound {β : Type} {l : List β} {q : β → Option Bool} {p : β → Bool}
    (h : ∀ x ∈ l, ∀ b, q x = some b → p x = b) : ∀ {b}, kex l q = some b → l.any p = b := by
  induction l with
  | nil => intro b hb; simp [kex] at hb; subst hb; rfl
  | cons x xs ih =>
    intro b hb
    have hx : ∀ c, q x = some c → p x = c := h x (List.mem_cons_self ..)
    have hxs : ∀ c, kex xs q = some c → xs.any p = c :=
      fun c hc => ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hc
    rw [List.any_cons]
    exact kor_sound hx hxs hb

theorem kex_mono {β : Type} {l : List β} {q q' : β → Option Bool} (h : ∀ x ∈ l, ILe (q x) (q' x)) :
    ILe (kex l q) (kex l q') := by
  induction l with
  | nil => exact ILe.refl _
  | cons x xs ih =>
    intro b hb
    exact kor_mono (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) hb

theorem kex_cover {β : Type} {l : List β} {q : β → Option Bool} {p : β → Bool}
    (h : ∀ x ∈ l, q x = some (p x)) : kex l q = some (l.any p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show kor (q x) (kex xs q) = some ((x :: xs).any p)
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.any_cons, kor_some]

theorem kex_true {β : Type} {l : List β} {q : β → Option Bool} :
    kex l q = some true ↔ ∃ x ∈ l, q x = some true := by
  induction l with
  | nil => simp [kex]
  | cons x xs ih =>
    show kor (q x) (kex xs q) = some true ↔ _
    rw [kor_true, ih]
    simp

theorem kex_false {β : Type} {l : List β} {q : β → Option Bool} :
    kex l q = some false ↔ ∀ x ∈ l, q x = some false := by
  induction l with
  | nil => simp [kex]
  | cons x xs ih =>
    show kor (q x) (kex xs q) = some false ↔ _
    rw [kor_false, ih]
    simp

/-! ## Recipes, their two-valued meaning and their three-valued answer -/

/-- Recipes over the populations named by `φ`, rows of values `V`. -/
inductive Recipe (φ V : Type) where
  /-- a population: a fact type's rows -/
  | atom (f : φ)
  /-- each row of the source to the rows `g` makes of it: sel, starts, contains, cmp, proj, calc, pairwith and flat
  are each one (Recipe.sel, Recipe.proj, Recipe.compute) -/
  | flat (g : Row V → List (Row V)) (r : Recipe φ V)
  /-- `a ++ b` for each row `a` of the first and `b` of the second with `θ a b`: join and joinon (Recipe.joinon) -/
  | join (θ : Row V → Row V → Bool) (r s : Recipe φ V)
  /-- the rows of either: a derived fact type stated by several rules -/
  | union (r s : Recipe φ V)
  /-- the rows of the first not rows of the second: the anti-join -/
  | minus (r s : Recipe φ V)
  /-- for each key some row of the source has, the key followed by the fold of that key's group: count, sum, min,
  max (Recipe.count, Recipe.sum) -/
  | agg (key : Row V → Row V) (fold : List (Row V) → V) (r : Recipe φ V)

namespace Recipe
variable {φ V : Type}

/-- The rows satisfying `p`: sel, starts, contains and cmp. -/
def sel (p : Row V → Bool) (r : Recipe φ V) : Recipe φ V := .flat (fun x => if p x then [x] else []) r
/-- The columns `cs`, in order. -/
def proj (cs : List Nat) (r : Recipe φ V) : Recipe φ V := .flat (fun x => [cs.filterMap fun i => x[i]?]) r
/-- Each row with a value computed from it appended. -/
def compute (c : Row V → V) (r : Recipe φ V) : Recipe φ V := .flat (fun x => [x ++ [c x]]) r
/-- The join on column `i` of the first and column `j` of the second. -/
def joinon [DecidableEq V] (i j : Nat) (r s : Recipe φ V) : Recipe φ V :=
  .join (fun a b => (a[i]?).isSome && decide (a[i]? = b[j]?)) r s
/-- The count of each group, a number written as a value by `num`. -/
def count (key : Row V → Row V) (num : Nat → V) (r : Recipe φ V) : Recipe φ V :=
  .agg key (fun G => num G.length) r
/-- The sum over column `col` of each group. -/
def sum (key : Row V → Row V) (num : Nat → V) (nat : V → Nat) (col : Nat) (r : Recipe φ V) : Recipe φ V :=
  .agg key (fun G => num (G.foldl (fun acc x => acc + (x[col]?).elim 0 nat) 0)) r

end Recipe

section Eval
variable {φ V : Type} [DecidableEq V] (cand : φ → List (Row V))

/-- The candidate rows of a recipe: every row it can have, the candidates of each population (`cand`, the rows over the
instances the store holds) carried through each form. An aggregate's candidates are each key followed by the fold of
each sublist of the key's candidate group. -/
def cands : Recipe φ V → List (Row V)
  | .atom f => uniq (cand f)
  | .flat g r => uniq ((cands r).flatMap g)
  | .join θ r s => uniq ((cands r).flatMap fun a => (cands s).filterMap fun b => if θ a b then some (a ++ b) else none)
  | .union r s => uniq (cands r ++ cands s)
  | .minus r _ => cands r
  | .agg key fold r => uniq ((uniq ((cands r).map key)).flatMap fun k =>
      (subs ((cands r).filter fun x => decide (key x = k))).map fun G => k ++ [fold G])

/-- The two-valued meaning of a recipe over `μ`, the rows each population holds: whether `row` is a row of it. Every
quantifier ranges over candidates, so the meaning is computable. -/
def mem2 (μ : φ → Row V → Bool) : Recipe φ V → Row V → Bool
  | .atom f, row => μ f row && decide (row ∈ cand f)
  | .flat g r, row => (cands cand r).any fun x => decide (row ∈ g x) && mem2 μ r x
  | .join θ r s, row => (cands cand r).any fun a => (cands cand s).any fun b =>
      (θ a b && decide (a ++ b = row)) && (mem2 μ r a && mem2 μ s b)
  | .union r s, row => mem2 μ r row || mem2 μ s row
  | .minus r s, row => mem2 μ r row && !mem2 μ s row
  | .agg key fold r, row =>
      !(((cands cand r).filter fun x => decide (key x = row.dropLast)).filter fun x => mem2 μ r x).isEmpty &&
        decide (row = row.dropLast ++ [fold (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter
          fun x => mem2 μ r x)])

/-- The three-valued answer of a recipe from `ν`, what is known of each population's rows (some true, some false, or
none for unknown): Kleene's strong logic over rows. A row of a flat or a join is true if some row it is made from is
true, false if every one is false. A minus row is true only if true of the first and false of the second. An aggregate
row is known only where every candidate row of its group is known; then it is computed over the rows known true. -/
def val (ν : φ → Row V → Option Bool) : Recipe φ V → Row V → Option Bool
  | .atom f, row => if row ∈ cand f then ν f row else some false
  | .flat g r, row => kex (cands cand r) fun x => if row ∈ g x then val ν r x else some false
  | .join θ r s, row => kex (cands cand r) fun a => kex (cands cand s) fun b =>
      if (θ a b && decide (a ++ b = row)) = true then kand (val ν r a) (val ν s b) else some false
  | .union r s, row => kor (val ν r row) (val ν s row)
  | .minus r s, row => kand (val ν r row) (knot (val ν s row))
  | .agg key fold r, row =>
      if ((cands cand r).filter fun x => decide (key x = row.dropLast)).all (fun x => (val ν r x).isSome) then
        some (!(((cands cand r).filter fun x => decide (key x = row.dropLast)).filter
            fun x => val ν r x == some true).isEmpty &&
          decide (row = row.dropLast ++ [fold (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter
            fun x => val ν r x == some true)]))
      else none

/-- What a known value of a population's candidate row says is so of `μ`. -/
def LeafSound (ν : φ → Row V → Option Bool) (μ : φ → Row V → Bool) : Prop :=
  ∀ f row b, row ∈ cand f → ν f row = some b → μ f row = b

/-- A row of the two-valued meaning is a candidate. -/
theorem mem2_cands (μ : φ → Row V → Bool) : ∀ (r : Recipe φ V) (row : Row V), mem2 cand μ r row = true →
    row ∈ cands cand r := by
  intro r
  induction r with
  | atom f =>
    intro row h
    simp only [mem2, Bool.and_eq_true, decide_eq_true_eq] at h
    exact mem_uniq.mpr h.2
  | flat g r ih =>
    intro row h
    simp only [mem2, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hx, hrow, hm⟩ := h
    exact mem_uniq.mpr (List.mem_flatMap.mpr ⟨x, ih x hm, hrow⟩)
  | join θ r s ihr ihs =>
    intro row h
    simp only [mem2, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, _, b, _, ⟨hθ, hab⟩, hma, hmb⟩ := h
    refine mem_uniq.mpr (List.mem_flatMap.mpr ⟨a, ihr a hma, List.mem_filterMap.mpr ⟨b, ihs b hmb, ?_⟩⟩)
    rw [hθ, hab]; rfl
  | union r s ihr ihs =>
    intro row h
    simp only [mem2, Bool.or_eq_true] at h
    rcases h with h | h
    · exact mem_uniq.mpr (List.mem_append_left _ (ihr row h))
    · exact mem_uniq.mpr (List.mem_append_right _ (ihs row h))
  | minus r s ihr _ =>
    intro row h
    simp only [mem2, Bool.and_eq_true] at h
    exact ihr row h.1
  | agg key fold r ih =>
    intro row h
    simp only [mem2, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at h
    obtain ⟨hne, hrow⟩ := h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hx' := List.mem_filter.mp hx
    have hx'' := List.mem_filter.mp hx'.1
    refine mem_uniq.mpr (List.mem_flatMap.mpr ⟨row.dropLast, mem_uniq.mpr (List.mem_map.mpr ⟨x, hx''.1, ?_⟩), ?_⟩)
    · exact of_decide_eq_true hx''.2
    · exact List.mem_map.mpr ⟨_, filter_mem_subs _ _, hrow.symm⟩

/-- Soundness, by induction over recipes: a known answer is the meaning, wherever what is known of each population is
so. -/
theorem val_sound {ν : φ → Row V → Option Bool} {μ : φ → Row V → Bool} (hL : LeafSound cand ν μ) :
    ∀ (r : Recipe φ V) (row : Row V) (b : Bool), val cand ν r row = some b → mem2 cand μ r row = b := by
  intro r
  induction r with
  | atom f =>
    intro row b h
    simp only [val] at h
    by_cases hm : row ∈ cand f
    · rw [ite_eq_left hm] at h
      simp only [mem2, hL f row b hm h, hm, decide_true, Bool.and_true]
    · rw [ite_eq_right hm] at h
      injection h with h; subst h
      simp only [mem2, hm, decide_false, Bool.and_false]
  | flat g r ih =>
    intro row b h
    simp only [val] at h
    simp only [mem2]
    refine kex_sound (fun x _ c hc => ?_) h
    by_cases hx : row ∈ g x
    · rw [ite_eq_left hx] at hc
      simp only [hx, decide_true, Bool.true_and, ih x c hc]
    · rw [ite_eq_right hx] at hc
      injection hc with hc; subst hc
      simp only [hx, decide_false, Bool.false_and]
  | join θ r s ihr ihs =>
    intro row b h
    simp only [val] at h
    simp only [mem2]
    refine kex_sound (fun a _ c hc => kex_sound (fun x _ d hd => ?_) hc) h
    by_cases hx : (θ a x && decide (a ++ x = row)) = true
    · rw [ite_eq_left hx] at hd
      rw [hx, Bool.true_and]
      exact kand_sound (ihr a) (ihs x) hd
    · rw [ite_eq_right hx] at hd
      injection hd with hd; subst hd
      simp only [Bool.not_eq_true] at hx
      rw [hx, Bool.false_and]
  | union r s ihr ihs =>
    intro row b h
    exact kor_sound (ihr row) (ihs row) h
  | minus r s ihr ihs =>
    intro row b h
    exact kand_sound (ihr row) (fun c hc => knot_sound (ihs row) hc) h
  | agg key fold r ih =>
    intro row b h
    simp only [val] at h
    split at h
    · rename_i hall
      injection h with h
      rw [← h]
      simp only [mem2]
      have hf : (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter fun x => mem2 cand μ r x) =
          (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter fun x => val cand ν r x == some true) := by
        apply List.filter_congr
        intro x hx
        have hs := List.all_eq_true.mp hall x hx
        cases hv : val cand ν r x with
        | none => rw [hv] at hs; cases hs
        | some c => rw [ih x c hv]; cases c <;> rfl
      rw [hf]
    · cases h

/-- Monotonicity in what is known: knowing more of the populations never unknows nor changes a known answer. -/
theorem val_mono {ν ν' : φ → Row V → Option Bool} (hle : ∀ f row, row ∈ cand f → ILe (ν f row) (ν' f row)) :
    ∀ (r : Recipe φ V) (row : Row V), ILe (val cand ν r row) (val cand ν' r row) := by
  intro r
  induction r with
  | atom f =>
    intro row
    simp only [val]
    by_cases hm : row ∈ cand f
    · rw [ite_eq_left hm, ite_eq_left hm]; exact hle f row hm
    · rw [ite_eq_right hm, ite_eq_right hm]; exact ILe.refl _
  | flat g r ih =>
    intro row
    simp only [val]
    refine kex_mono (fun x _ => ?_)
    by_cases hx : row ∈ g x
    · rw [ite_eq_left hx, ite_eq_left hx]; exact ih x
    · rw [ite_eq_right hx, ite_eq_right hx]; exact ILe.refl _
  | join θ r s ihr ihs =>
    intro row
    simp only [val]
    refine kex_mono (fun a _ => kex_mono (fun x _ => ?_))
    by_cases hx : (θ a x && decide (a ++ x = row)) = true
    · rw [ite_eq_left hx, ite_eq_left hx]; exact fun c hc => kand_mono (ihr a) (ihs x) hc
    · rw [ite_eq_right hx, ite_eq_right hx]; exact ILe.refl _
  | union r s ihr ihs =>
    intro row c hc
    exact kor_mono (ihr row) (ihs row) hc
  | minus r s ihr ihs =>
    intro row c hc
    exact kand_mono (ihr row) (fun d hd => knot_mono (ihs row) hd) hc
  | agg key fold r ih =>
    intro row c hc
    simp only [val] at hc ⊢
    split at hc
    · rename_i hall
      have hsame : ∀ x ∈ ((cands cand r).filter fun x => decide (key x = row.dropLast)),
          val cand ν' r x = val cand ν r x := by
        intro x hx
        have hs := List.all_eq_true.mp hall x hx
        cases hv : val cand ν r x with
        | none => rw [hv] at hs; cases hs
        | some d => exact ih x d hv
      have hall' : (((cands cand r).filter fun x => decide (key x = row.dropLast)).all
          fun x => (val cand ν' r x).isSome) = true := by
        apply List.all_eq_true.mpr
        intro x hx
        rw [hsame x hx]
        exact List.all_eq_true.mp hall x hx
      rw [ite_eq_left hall']
      have hf : (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter
          fun x => val cand ν' r x == some true) =
          (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter
          fun x => val cand ν r x == some true) := by
        apply List.filter_congr
        intro x hx
        rw [hsame x hx]
      rw [hf]
      exact hc
    · cases hc

/-- The answer depends on what is known of the populations' candidate rows only. -/
theorem val_congr {ν ν' : φ → Row V → Option Bool} (heq : ∀ f row, row ∈ cand f → ν f row = ν' f row)
    (r : Recipe φ V) (row : Row V) : val cand ν r row = val cand ν' r row :=
  ILe.antisymm (val_mono cand (fun f x hx => by rw [heq f x hx]; exact ILe.refl _) r row)
    (val_mono cand (fun f x hx => by rw [heq f x hx]; exact ILe.refl _) r row)

/-- The populations' candidate rows a row of a recipe rests on: its membership is a function of their truth
(mem2_local), and is known wherever theirs is (val_of_cover). -/
def leaves : Recipe φ V → Row V → List (φ × Row V)
  | .atom f, row => if row ∈ cand f then [(f, row)] else []
  | .flat g r, row => (cands cand r).flatMap fun x => if row ∈ g x then leaves r x else []
  | .join θ r s, row => (cands cand r).flatMap fun a => (cands cand s).flatMap fun b =>
      if (θ a b && decide (a ++ b = row)) = true then leaves r a ++ leaves s b else []
  | .union r s, row => leaves r row ++ leaves s row
  | .minus r s, row => leaves r row ++ leaves s row
  | .agg key _ r, row => ((cands cand r).filter fun x => decide (key x = row.dropLast)).flatMap fun x => leaves r x

/-- Completeness on a cover, for a recipe row: where every population row it rests on is known as `μ` has it, the
answer is known and is the meaning. -/
theorem val_of_cover {ν : φ → Row V → Option Bool} {μ : φ → Row V → Bool} :
    ∀ (r : Recipe φ V) (row : Row V), (∀ p ∈ leaves cand r row, ν p.1 p.2 = some (μ p.1 p.2)) →
      val cand ν r row = some (mem2 cand μ r row) := by
  intro r
  induction r with
  | atom f =>
    intro row hc
    simp only [val, mem2]
    by_cases hm : row ∈ cand f
    · rw [ite_eq_left hm, hc (f, row) (by simp [leaves, hm])]
      simp [hm]
    · rw [ite_eq_right hm]; simp [hm]
  | flat g r ih =>
    intro row hc
    simp only [val, mem2]
    refine kex_cover (fun x hx => ?_)
    by_cases hg : row ∈ g x
    · rw [ite_eq_left hg, ih x (fun p hp => hc p ?_)]
      · simp [hg]
      · simp only [leaves]
        exact List.mem_flatMap.mpr ⟨x, hx, by rw [ite_eq_left hg]; exact hp⟩
    · rw [ite_eq_right hg]; simp [hg]
  | join θ r s ihr ihs =>
    intro row hc
    simp only [val, mem2]
    refine kex_cover (fun a ha => kex_cover (fun x hx => ?_))
    by_cases hθ : (θ a x && decide (a ++ x = row)) = true
    · have hin : ∀ p, p ∈ leaves cand r a ++ leaves cand s x → p ∈ leaves cand (.join θ r s) row := by
        intro p hp
        simp only [leaves]
        exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨x, hx, by rw [ite_eq_left hθ]; exact hp⟩⟩
      rw [ite_eq_left hθ, ihr a (fun p hp => hc p (hin p (List.mem_append_left _ hp))),
        ihs x (fun p hp => hc p (hin p (List.mem_append_right _ hp))), kand_some, hθ, Bool.true_and]
    · rw [ite_eq_right hθ]
      simp only [Bool.not_eq_true] at hθ
      rw [hθ, Bool.false_and]
  | union r s ihr ihs =>
    intro row hc
    simp only [val, mem2]
    rw [ihr row (fun p hp => hc p (List.mem_append_left _ hp)), ihs row (fun p hp => hc p (List.mem_append_right _ hp)),
      kor_some]
  | minus r s ihr ihs =>
    intro row hc
    simp only [val, mem2]
    rw [ihr row (fun p hp => hc p (List.mem_append_left _ hp)), ihs row (fun p hp => hc p (List.mem_append_right _ hp))]
    cases mem2 cand μ r row <;> cases mem2 cand μ s row <;> rfl
  | agg key fold r ih =>
    intro row hc
    have hx : ∀ x ∈ ((cands cand r).filter fun x => decide (key x = row.dropLast)),
        val cand ν r x = some (mem2 cand μ r x) :=
      fun x hx => ih x (fun p hp => hc p (List.mem_flatMap.mpr ⟨x, hx, hp⟩))
    have hall : (((cands cand r).filter fun x => decide (key x = row.dropLast)).all
        fun x => (val cand ν r x).isSome) = true :=
      List.all_eq_true.mpr (fun x h => by rw [hx x h]; rfl)
    simp only [val, mem2]
    rw [ite_eq_left hall]
    have hf : (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter
        fun x => val cand ν r x == some true) =
        (((cands cand r).filter fun x => decide (key x = row.dropLast)).filter fun x => mem2 cand μ r x) := by
      apply List.filter_congr
      intro x h
      rw [hx x h]
      cases mem2 cand μ r x <;> rfl
    rw [hf]

/-- Locality: a row's membership is a function of the truth of the population rows it rests on, so two populations that
agree there agree on the row. -/
theorem mem2_local {μ μ' : φ → Row V → Bool} (r : Recipe φ V) (row : Row V)
    (h : ∀ p ∈ leaves cand r row, μ p.1 p.2 = μ' p.1 p.2) : mem2 cand μ r row = mem2 cand μ' r row := by
  have h₁ := val_of_cover cand (ν := fun f x => some (μ f x)) (μ := μ) r row (fun _ _ => rfl)
  have h₂ := val_of_cover cand (ν := fun f x => some (μ f x)) (μ := μ') r row (fun p hp => by rw [h p hp])
  rw [h₁] at h₂
  injection h₂

/-! ### Each form, three-valued -/

/-- A minus row is known in exactly where it is known in the first and known out of the second. -/
theorem val_minus_true {ν : φ → Row V → Option Bool} (r s : Recipe φ V) (row : Row V) :
    val cand ν (.minus r s) row = some true ↔ val cand ν r row = some true ∧ val cand ν s row = some false := by
  simp only [val]
  rw [kand_true, knot_some]
  rfl

/-- A minus row is known out exactly where it is known out of the first or known in the second. -/
theorem val_minus_false {ν : φ → Row V → Option Bool} (r s : Recipe φ V) (row : Row V) :
    val cand ν (.minus r s) row = some false ↔ val cand ν r row = some false ∨ val cand ν s row = some true := by
  simp only [val]
  rw [kand_false, knot_some]
  rfl

/-- A union row is known in exactly where it is known in either. -/
theorem val_union_true {ν : φ → Row V → Option Bool} (r s : Recipe φ V) (row : Row V) :
    val cand ν (.union r s) row = some true ↔ val cand ν r row = some true ∨ val cand ν s row = some true := by
  simp only [val]; exact kor_true

/-- An aggregate row is known exactly where every candidate row of its group (the candidates with its key) is known:
a group none of whose rows is unknown. -/
theorem val_agg_known {ν : φ → Row V → Option Bool} (key : Row V → Row V) (fold : List (Row V) → V)
    (r : Recipe φ V) (row : Row V) :
    (val cand ν (.agg key fold r) row).isSome = true ↔
      ∀ x ∈ cands cand r, key x = row.dropLast → (val cand ν r x).isSome = true := by
  simp only [val]
  split
  · rename_i hall
    simp only [Option.isSome_some, true_iff]
    intro x hx hk
    exact List.all_eq_true.mp hall x (List.mem_filter.mpr ⟨hx, decide_eq_true hk⟩)
  · rename_i hall
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro h
    apply hall
    apply List.all_eq_true.mpr
    intro x hx
    have hx' := List.mem_filter.mp hx
    exact h x hx'.1 (of_decide_eq_true hx'.2)

/-- A flat row (a selection's, a projection's, ...) is known in exactly where some source row it is made from is known
in. -/
theorem val_flat_true {ν : φ → Row V → Option Bool} (g : Row V → List (Row V)) (r : Recipe φ V) (row : Row V) :
    val cand ν (.flat g r) row = some true ↔ ∃ x ∈ cands cand r, row ∈ g x ∧ val cand ν r x = some true := by
  simp only [val]
  rw [kex_true]
  constructor
  · rintro ⟨x, hx, h⟩
    by_cases hg : row ∈ g x
    · rw [ite_eq_left hg] at h; exact ⟨x, hx, hg, h⟩
    · rw [ite_eq_right hg] at h; cases h
  · rintro ⟨x, hx, hg, h⟩
    exact ⟨x, hx, by rw [ite_eq_left hg]; exact h⟩

/-- A flat row is known out exactly where every source row it is made from is known out. -/
theorem val_flat_false {ν : φ → Row V → Option Bool} (g : Row V → List (Row V)) (r : Recipe φ V) (row : Row V) :
    val cand ν (.flat g r) row = some false ↔ ∀ x ∈ cands cand r, row ∈ g x → val cand ν r x = some false := by
  simp only [val]
  rw [kex_false]
  constructor
  · intro h x hx hg
    have := h x hx
    rwa [ite_eq_left hg] at this
  · intro h x hx
    by_cases hg : row ∈ g x
    · rw [ite_eq_left hg]; exact h x hx hg
    · rw [ite_eq_right hg]

/-- A join row is known in exactly where it is made of a pair known in on both sides. -/
theorem val_join_true {ν : φ → Row V → Option Bool} (θ : Row V → Row V → Bool) (r s : Recipe φ V) (row : Row V) :
    val cand ν (.join θ r s) row = some true ↔ ∃ a ∈ cands cand r, ∃ b ∈ cands cand s, θ a b = true ∧ a ++ b = row ∧
      val cand ν r a = some true ∧ val cand ν s b = some true := by
  simp only [val]
  rw [kex_true]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, h⟩ := kex_true.mp h
    by_cases hθ : (θ a b && decide (a ++ b = row)) = true
    · rw [ite_eq_left hθ, kand_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hθ
      exact ⟨a, ha, b, hb, hθ.1, hθ.2, h.1, h.2⟩
    · rw [ite_eq_right hθ] at h; cases h
  · rintro ⟨a, ha, b, hb, hθ, hab, h₁, h₂⟩
    refine ⟨a, ha, kex_true.mpr ⟨b, hb, ?_⟩⟩
    have : (θ a b && decide (a ++ b = row)) = true := by simp [hθ, hab]
    rw [ite_eq_left this, kand_true]
    exact ⟨h₁, h₂⟩

/-- A known-true row of a recipe is a candidate. -/
theorem val_true_cands {ν : φ → Row V → Option Bool} (r : Recipe φ V) (row : Row V)
    (h : val cand ν r row = some true) : row ∈ cands cand r := by
  have hL : LeafSound cand ν (fun f x => decide (ν f x = some true)) := by
    intro f x b _ hb
    show decide (ν f x = some true) = b
    rw [hb]; cases b <;> rfl
  exact mem2_cands cand _ r row (val_sound cand hL r row true h)

end Eval

/-! ## Over what is known: completions, ev3 and its soundness (5) -/

/-- A ground fact of a population: its fact type and its row. -/
structure GFact (φ V : Type) where
  ft : φ
  row : Row V
deriving DecidableEq

section Known
variable {φ V τ ε : Type} [DecidableEq φ] [DecidableEq V] [DecidableEq ε]
variable (S : Schema (GFact φ V) τ ε) (K : Knowledge (GFact φ V) ε) (cand : φ → List (Row V))

/-- What is known of each population's rows: Definition 3 (OpenWorld.val3). -/
def known : φ → Row V → Option Bool := fun f row => val3 S K ⟨f, row⟩

/-- A completion of what is known: a two-valued population that agrees with every known value of val3 (stored facts,
the read entities' documents, closed-world types) and holds no row outside its fact type's candidates. -/
structure Completion (C : GFact φ V → Bool) : Prop where
  agrees : ∀ g b, val3 S K g = some b → C g = b
  dom : ∀ g, C g = true → g.row ∈ cand g.ft

/-- A completion's rows of each population. -/
def pop (C : GFact φ V → Bool) : φ → Row V → Bool := fun f row => C ⟨f, row⟩

/-- A full truth consistent with what is known (OpenWorld.Consistent) that holds only candidate rows is a
completion. -/
theorem completion_of_consistent {C : GFact φ V → Bool} (hK : Consistent S K C)
    (hdom : ∀ g, C g = true → g.row ∈ cand g.ft) : Completion S K cand C :=
  ⟨fun _ _ h => val3_sound hK h, hdom⟩

theorem leafSound_of_completion {C : GFact φ V → Bool} (hC : Completion S K cand C) :
    LeafSound cand (known S K) (pop C) :=
  fun f row b _ h => hC.agrees ⟨f, row⟩ b h

/-- In a completion, the meaning of a population is its rows. -/
theorem mem2_atom {C : GFact φ V → Bool} (hC : Completion S K cand C) (f : φ) (row : Row V) :
    mem2 cand (pop C) (.atom f) row = C ⟨f, row⟩ := by
  simp only [mem2, pop]
  cases h : C ⟨f, row⟩
  · rfl
  · simp only [Bool.true_and, decide_eq_true_eq]; exact hC.dom _ h

/-- The three-valued evaluator: T the candidate rows known true, U those unknown; every other row is known false. -/
def ev3 (r : Recipe φ V) : List (Row V) × List (Row V) :=
  ((cands cand r).filter fun x => val cand (known S K) r x == some true,
   (cands cand r).filter fun x => val cand (known S K) r x == none)

theorem mem_ev3_T {r : Recipe φ V} {x : Row V} : x ∈ (ev3 S K cand r).1 ↔ val cand (known S K) r x = some true := by
  simp only [ev3, List.mem_filter, beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨val_true_cands cand r x h, h⟩⟩

/-- T and U are disjoint. -/
theorem ev3_disjoint (r : Recipe φ V) (x : Row V) : x ∈ (ev3 S K cand r).1 → x ∉ (ev3 S K cand r).2 := by
  intro hT hU
  simp only [ev3, List.mem_filter, beq_iff_eq] at hT hU
  rw [hT.2] at hU; cases hU.2

/-- A row outside T and U is known false. -/
theorem ev3_out {r : Recipe φ V} {x : Row V} (hT : x ∉ (ev3 S K cand r).1) (hU : x ∉ (ev3 S K cand r).2) :
    x ∉ cands cand r ∨ val cand (known S K) r x = some false := by
  by_cases hc : x ∈ cands cand r
  · right
    cases hv : val cand (known S K) r x with
    | none => exact absurd (List.mem_filter.mpr ⟨hc, by rw [hv]; rfl⟩) hU
    | some b =>
      cases b
      · rfl
      · exact absurd (List.mem_filter.mpr ⟨hc, by rw [hv]; rfl⟩) hT
  · left; exact hc

/-- Soundness of T: a row known true is a row of the recipe in every completion. -/
theorem ev3_sound_T {C : GFact φ V → Bool} (hC : Completion S K cand C) (r : Recipe φ V) (x : Row V)
    (h : x ∈ (ev3 S K cand r).1) : mem2 cand (pop C) r x = true :=
  val_sound cand (leafSound_of_completion S K cand hC) r x true ((mem_ev3_T S K cand).mp h)

/-- Soundness of what is known false: a row in neither T nor U is a row of the recipe in no completion. -/
theorem ev3_sound_F {C : GFact φ V → Bool} (hC : Completion S K cand C) (r : Recipe φ V) (x : Row V)
    (hT : x ∉ (ev3 S K cand r).1) (hU : x ∉ (ev3 S K cand r).2) : mem2 cand (pop C) r x = false := by
  rcases ev3_out S K cand hT hU with hc | hv
  · cases hm : mem2 cand (pop C) r x
    · rfl
    · exact absurd (mem2_cands cand _ r x hm) hc
  · exact val_sound cand (leafSound_of_completion S K cand hC) r x false hv

/-! ## Coverage (7): what a row rests on, and reading it decides the row -/

/-- The ground facts a row of a recipe rests on. -/
def rests (r : Recipe φ V) (row : Row V) : List (GFact φ V) :=
  (leaves cand r row).map fun p => ⟨p.1, p.2⟩

/-- A row's dependence set: the owning entities of the facts it rests on that are not known. -/
def dep (r : Recipe φ V) (row : Row V) : List ε :=
  ((rests cand r row).filter fun g => val3 S K g == none).map S.ent

theorem mem_rests {r : Recipe φ V} {row : Row V} {p : φ × Row V} (h : p ∈ leaves cand r row) :
    (⟨p.1, p.2⟩ : GFact φ V) ∈ rests cand r row :=
  List.mem_map.mpr ⟨p, h, rfl⟩

/-- The dependence set is the set of entities a completion can change the row through: two completions that agree on
every fact of an entity in it agree on the row. -/
theorem dep_semantic {C C' : GFact φ V → Bool} (hC : Completion S K cand C) (hC' : Completion S K cand C')
    (r : Recipe φ V) (row : Row V) (h : ∀ g, S.ent g ∈ dep S K cand r row → C g = C' g) :
    mem2 cand (pop C) r row = mem2 cand (pop C') r row := by
  apply mem2_local cand r row
  intro p hp
  show C ⟨p.1, p.2⟩ = C' ⟨p.1, p.2⟩
  cases hv : val3 S K ⟨p.1, p.2⟩ with
  | some b => rw [hC.agrees _ b hv, hC'.agrees _ b hv]
  | none =>
    apply h
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_rests cand hp, by rw [hv]; rfl⟩, rfl⟩

/-- Coverage decides a row, generalizing OpenWorld.complete_on_cover from one fact to a recipe row: where every fact
the row rests on is covered (closed-world, stored, negated, or external of an entity read), its answer is known and
is its meaning in every completion. -/
theorem decided_of_covered {C : GFact φ V → Bool} (hC : Completion S K cand C) (r : Recipe φ V) (row : Row V)
    (h : ∀ g ∈ rests cand r row, Covered S K g) :
    val cand (known S K) r row = some (mem2 cand (pop C) r row) := by
  apply val_of_cover cand r row
  intro p hp
  have hc := h _ (mem_rests cand hp)
  show val3 S K ⟨p.1, p.2⟩ = some (C ⟨p.1, p.2⟩)
  cases hv : val3 S K ⟨p.1, p.2⟩ with
  | none => exact absurd hv (val3_ne_none_of_covered hc)
  | some b => rw [hC.agrees _ b hv]

/-- Reading decides a row: where the entity of every external fact it rests on was read, and every open-world stored
fact it rests on is stored or negated, the row is decided. -/
theorem decided_of_read {C : GFact φ V → Bool} (hC : Completion S K cand C) (r : Recipe φ V) (row : Row V)
    (hext : ∀ g ∈ rests cand r row, S.kind g = .ext → S.ent g ∈ K.R)
    (howa : ∀ g ∈ rests cand r row, S.kind g = .owa → g ∈ K.P ∨ g ∈ K.N) :
    val cand (known S K) r row = some (mem2 cand (pop C) r row) := by
  apply decided_of_covered S K cand hC r row
  intro g hg
  cases hk : S.kind g with
  | cwa => exact Or.inl hk
  | owa =>
    rcases howa g hg hk with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  | ext => exact Or.inr (Or.inr (Or.inr ⟨hk, hext g hg hk⟩))

/-- The coverage lemma in terms of the dependence set: from what was known before (K₀), read on to K. Where each gap
of the row under K₀ is external (none is an open-world stored fact, which no read decides), K knows all K₀ knew, and
every entity of the dependence set under K₀ has been read in K, the row is decided under K. -/
theorem decided_of_dep_read (K₀ : Knowledge (GFact φ V) ε) {C : GFact φ V → Bool} (hC : Completion S K cand C)
    (r : Recipe φ V) (row : Row V) (hle : ∀ g, ILe (val3 S K₀ g) (val3 S K g))
    (hgap : ∀ g ∈ rests cand r row, val3 S K₀ g = none → S.kind g = .ext)
    (hread : ∀ e ∈ dep S K₀ cand r row, e ∈ K.R) :
    val cand (known S K) r row = some (mem2 cand (pop C) r row) := by
  apply val_of_cover cand r row
  intro p hp
  have hg := mem_rests cand hp
  show val3 S K ⟨p.1, p.2⟩ = some (C ⟨p.1, p.2⟩)
  cases h0 : val3 S K₀ ⟨p.1, p.2⟩ with
  | some b =>
    have h := hle _ b h0
    rw [h, hC.agrees _ b h]
  | none =>
    have hk := hgap _ hg h0
    have hr := hread _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hg, by rw [h0]; rfl⟩, rfl⟩)
    have hcov : Covered S K ⟨p.1, p.2⟩ := Or.inr (Or.inr (Or.inr ⟨hk, hr⟩))
    cases hv : val3 S K ⟨p.1, p.2⟩ with
    | none => exact absurd hv (val3_ne_none_of_covered hcov)
    | some b => rw [hC.agrees _ b hv]

/-! ### The walk over links -/

/-- The entities reached from the seeds over the links (each entity to those its document's links lead to). -/
inductive Reach (links : ε → List ε) (seeds : List ε) : ε → Prop
  | seed {e : ε} : e ∈ seeds → Reach links seeds e
  | step {e e' : ε} : Reach links seeds e → e' ∈ links e → Reach links seeds e'

/-- A set of entities closed under the links and holding the seeds holds every entity reached. -/
theorem reach_sub {links : ε → List ε} {seeds W : List ε} (hs : ∀ e ∈ seeds, e ∈ W)
    (hc : ∀ e ∈ W, ∀ e' ∈ links e, e' ∈ W) {e : ε} (h : Reach links seeds e) : e ∈ W := by
  induction h with
  | seed h => exact hs _ h
  | step _ hl ih => exact hc _ ih _ hl

/-- The walk: n rounds of following every link from what is reached. -/
def walk (links : ε → List ε) (seeds : List ε) : Nat → List ε
  | 0 => seeds
  | n + 1 => uniq (walk links seeds n ++ (walk links seeds n).flatMap links)

theorem walk_succ_sub {links : ε → List ε} {seeds : List ε} {n : Nat} {e : ε} (h : e ∈ walk links seeds n) :
    e ∈ walk links seeds (n + 1) :=
  mem_uniq.mpr (List.mem_append_left _ h)

theorem walk_mono {links : ε → List ε} {seeds : List ε} {n : Nat} {e : ε} (h : e ∈ walk links seeds n) :
    ∀ m, e ∈ walk links seeds (n + m)
  | 0 => h
  | m + 1 => walk_succ_sub (walk_mono h m)

/-- The walk reaches every entity reachable, in some number of rounds. -/
theorem walk_reach {links : ε → List ε} {seeds : List ε} {e : ε} (h : Reach links seeds e) :
    ∃ n, e ∈ walk links seeds n := by
  induction h with
  | seed h => exact ⟨0, h⟩
  | step _ hl ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, mem_uniq.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hn, hl⟩))⟩

/-- Every entity the walk reaches is reachable. -/
theorem walk_sound {links : ε → List ε} {seeds : List ε} : ∀ {n : Nat} {e : ε}, e ∈ walk links seeds n →
    Reach links seeds e
  | 0, _, h => .seed h
  | n + 1, _, h => by
    rcases List.mem_append.mp (mem_uniq.mp h) with h | h
    · exact walk_sound h
    · obtain ⟨e₀, h₀, hl⟩ := List.mem_flatMap.mp h
      exact .step (walk_sound h₀) hl

/-- When a walk reaches a superset of the dependence set: where every entity of the dependence set is reached from the
seeds (the row's own entities) over the links (the walk closed under every link the recipe joins through), a set of
entities closed under the links that holds the seeds holds the dependence set, and some round of the walk does. -/
theorem walk_covers_dep (K₀ : Knowledge (GFact φ V) ε) (links : ε → List ε) (seeds : List ε) (r : Recipe φ V)
    (row : Row V) (hreach : ∀ e ∈ dep S K₀ cand r row, Reach links seeds e) :
    (∀ W : List ε, (∀ e ∈ seeds, e ∈ W) → (∀ e ∈ W, ∀ e' ∈ links e, e' ∈ W) → ∀ e ∈ dep S K₀ cand r row, e ∈ W) ∧
    ∃ n, ∀ e ∈ dep S K₀ cand r row, e ∈ walk links seeds n := by
  refine ⟨fun W hs hc e he => reach_sub hs hc (hreach e he), ?_⟩
  have : ∀ l : List ε, (∀ e ∈ l, Reach links seeds e) → ∃ n, ∀ e ∈ l, e ∈ walk links seeds n := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, fun e he => absurd he (List.not_mem_nil)⟩
    | cons x xs ih =>
      intro h
      obtain ⟨n, hn⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      obtain ⟨m, hm⟩ := walk_reach (h x (List.mem_cons_self ..))
      refine ⟨n + m, fun e he => ?_⟩
      rcases List.mem_cons.mp he with he | he
      · subst he; rw [Nat.add_comm]; exact walk_mono hm n
      · exact walk_mono (hn e he) m
  exact this _ hreach

/-- A walk that decides: where the walk is closed under the links, holds the seeds, and was read (each entity it holds
is in R), and every entity of the row's dependence set under K₀ is reached from the seeds, the row is decided. -/
theorem decided_of_walk (K₀ : Knowledge (GFact φ V) ε) {C : GFact φ V → Bool} (hC : Completion S K cand C)
    (links : ε → List ε) (seeds W : List ε) (r : Recipe φ V) (row : Row V)
    (hle : ∀ g, ILe (val3 S K₀ g) (val3 S K g))
    (hgap : ∀ g ∈ rests cand r row, val3 S K₀ g = none → S.kind g = .ext)
    (hreach : ∀ e ∈ dep S K₀ cand r row, Reach links seeds e)
    (hs : ∀ e ∈ seeds, e ∈ W) (hc : ∀ e ∈ W, ∀ e' ∈ links e, e' ∈ W) (hW : ∀ e ∈ W, e ∈ K.R) :
    val cand (known S K) r row = some (mem2 cand (pop C) r row) :=
  decided_of_dep_read S K cand K₀ hC r row hle hgap
    (fun e he => hW e ((walk_covers_dep S cand K₀ links seeds r row hreach).1 W hs hc e he))

/-! ## Monotonicity in R (8) -/

/-- Reading more documents, the stored population and the negations as they were and each read entity-complete for one
full truth, never unknows a fact known (OpenWorld.read_monotone at an atom). -/
theorem known_read_mono (K' : Knowledge (GFact φ V) ε) (T : GFact φ V → Bool) (hP : K'.P = K.P) (hN : K'.N = K.N)
    (hR : ∀ e ∈ K.R, e ∈ K'.R) (hK : Consistent S K T) (hK' : Consistent S K' T) (g : GFact φ V) :
    ILe (val3 S K g) (val3 S K' g) :=
  fun b h => read_monotone S K K' T hP hN hR hK hK' (.atom g) b h

/-- Monotonicity of ev3 in what is known: a row of T stays in T, and a row known false (in neither T nor U) stays known
false. -/
theorem ev3_mono (K' : Knowledge (GFact φ V) ε) (hle : ∀ g, ILe (val3 S K g) (val3 S K' g)) (r : Recipe φ V)
    (x : Row V) :
    (x ∈ (ev3 S K cand r).1 → x ∈ (ev3 S K' cand r).1) ∧
    (x ∉ (ev3 S K cand r).1 → x ∉ (ev3 S K cand r).2 → x ∉ (ev3 S K' cand r).1 ∧ x ∉ (ev3 S K' cand r).2) := by
  have hm := val_mono cand (ν := known S K) (ν' := known S K') (fun f row _ => hle ⟨f, row⟩) r x
  constructor
  · intro h
    exact (mem_ev3_T S K' cand).mpr (hm true ((mem_ev3_T S K cand).mp h))
  · intro hT hU
    rcases ev3_out S K cand hT hU with hc | hv
    · constructor
      · intro h; exact hc (List.mem_filter.mp h).1
      · intro h; exact hc (List.mem_filter.mp h).1
    · have hv' := hm false hv
      constructor
      · intro h
        rw [(mem_ev3_T S K' cand).mp h] at hv'; cases hv'
      · intro h
        have := (List.mem_filter.mp h).2
        rw [hv'] at this; cases this

/-- Monotonicity of ev3 in R: reading the documents of more entities (OpenWorld.read_monotone's terms) never moves a
row out of T nor makes a row known false unknown. -/
theorem ev3_read_monotone (K' : Knowledge (GFact φ V) ε) (T : GFact φ V → Bool) (hP : K'.P = K.P) (hN : K'.N = K.N)
    (hR : ∀ e ∈ K.R, e ∈ K'.R) (hK : Consistent S K T) (hK' : Consistent S K' T) (r : Recipe φ V) (x : Row V) :
    (x ∈ (ev3 S K cand r).1 → x ∈ (ev3 S K' cand r).1) ∧
    (x ∉ (ev3 S K cand r).1 → x ∉ (ev3 S K cand r).2 → x ∉ (ev3 S K' cand r).1 ∧ x ∉ (ev3 S K' cand r).2) :=
  ev3_mono S K cand K' (known_read_mono S K K' T hP hN hR hK hK') r x

end Known

/-! ## Recursion (6): Fitting's three-valued least fixed point

A program gives each derived fact type (a head, of `η`) its rules, recipes over the populations (`φ`) and the heads
themselves, so a head may be defined in terms of itself. In a completion the meaning of the heads is a two-valued model
of the rules: a fixpoint of the immediate consequence operator (`IsModel`), the least model for a positive program, the
perfect model for a stratified one. Fitting's operator (`step`) answers each head's rows three-valued from a three-valued
interpretation of the heads, by the evaluator above; it is monotone in the information order, and iterated from all
unknown it reaches its least fixpoint in at most as many rounds as there are candidate head rows. -/

section Fitting
variable {φ η V : Type} [DecidableEq V]
variable (bcand : φ → List (Row V)) (hcand : η → List (Row V)) (rules : η → List (Recipe (φ ⊕ η) V))

/-- The candidates of populations and heads alike. -/
def pcand : φ ⊕ η → List (Row V) := Sum.elim bcand hcand

/-- Fitting's operator: each head's row is the Kleene "some" of its rules' answers, from what is known of the
populations (`νb`) and the interpretation `I` of the heads; a row outside the head's candidates is false. -/
def step (νb : φ → Row V → Option Bool) (I : η → Row V → Option Bool) : η → Row V → Option Bool :=
  fun h row => if row ∈ hcand h then kex (rules h) (fun body => val (pcand bcand hcand) (Sum.elim νb I) body row)
    else some false

/-- The iteration from all unknown. -/
def fit (νb : φ → Row V → Option Bool) : Nat → η → Row V → Option Bool
  | 0 => fun _ _ => none
  | n + 1 => step bcand hcand rules νb (fit νb n)

/-- The immediate consequence operator, two-valued over populations `μb` and heads `M`. -/
def tp (μb : φ → Row V → Bool) (M : η → Row V → Bool) : η → Row V → Bool :=
  fun h row => decide (row ∈ hcand h) && (rules h).any fun body => mem2 (pcand bcand hcand) (Sum.elim μb M) body row

/-- A two-valued meaning of the heads over populations `μb`: a model of the rules, each head's rows exactly those some
rule gives. -/
def IsModel (μb : φ → Row V → Bool) (M : η → Row V → Bool) : Prop :=
  ∀ h row, M h row = tp bcand hcand rules μb M h row

/-- A three-valued interpretation sound for a two-valued one. -/
def SoundFor (I : η → Row V → Option Bool) (M : η → Row V → Bool) : Prop := ∀ h row b, I h row = some b → M h row = b

/-- The information order on interpretations. -/
def IntLe (I J : η → Row V → Option Bool) : Prop := ∀ h row, ILe (I h row) (J h row)

theorem leafSound_sum {νb : φ → Row V → Option Bool} {μb : φ → Row V → Bool} {I : η → Row V → Option Bool}
    {M : η → Row V → Bool} (hb : LeafSound bcand νb μb) (hI : SoundFor I M) :
    LeafSound (pcand bcand hcand) (Sum.elim νb I) (Sum.elim μb M) := by
  intro f row b hm h
  cases f with
  | inl f => exact hb f row b hm h
  | inr f => exact hI f row b h

/-- One round of Fitting's operator keeps soundness for every model. -/
theorem step_sound {νb : φ → Row V → Option Bool} {μb : φ → Row V → Bool} {I : η → Row V → Option Bool}
    {M : η → Row V → Bool} (hb : LeafSound bcand νb μb) (hM : IsModel bcand hcand rules μb M) (hI : SoundFor I M) :
    SoundFor (step bcand hcand rules νb I) M := by
  intro h row b hs
  rw [hM h row]
  simp only [step] at hs
  simp only [tp]
  by_cases hm : row ∈ hcand h
  · rw [ite_eq_left hm] at hs
    rw [decide_eq_true hm, Bool.true_and]
    exact kex_sound (fun body _ c hc => val_sound _ (leafSound_sum bcand hcand hb hI) body row c hc) hs
  · rw [ite_eq_right hm] at hs
    injection hs with hs; subst hs
    rw [decide_eq_false hm, Bool.false_and]

/-- All unknown is sound for every model. -/
theorem bot_sound (M : η → Row V → Bool) : SoundFor (fun (_ : η) (_ : Row V) => (none : Option Bool)) M :=
  fun _ _ _ h => by cases h

/-- Every round of the iteration is sound for every model. -/
theorem fit_sound {νb : φ → Row V → Option Bool} {μb : φ → Row V → Bool} {M : η → Row V → Bool}
    (hb : LeafSound bcand νb μb) (hM : IsModel bcand hcand rules μb M) : ∀ n, SoundFor (fit bcand hcand rules νb n) M
  | 0 => bot_sound M
  | n + 1 => step_sound bcand hcand rules hb hM (fit_sound hb hM n)

theorem step_mono {νb : φ → Row V → Option Bool} {I J : η → Row V → Option Bool} (hIJ : IntLe I J) :
    IntLe (step bcand hcand rules νb I) (step bcand hcand rules νb J) := by
  intro h row
  simp only [step]
  by_cases hm : row ∈ hcand h
  · rw [ite_eq_left hm, ite_eq_left hm]
    refine kex_mono (fun body _ => val_mono _ (fun f x _ => ?_) body row)
    cases f with
    | inl f => exact ILe.refl _
    | inr f => exact hIJ f x
  · rw [ite_eq_right hm, ite_eq_right hm]; exact ILe.refl _

/-- The operator reads the heads at their candidate rows only. -/
theorem step_congr {νb : φ → Row V → Option Bool} {I J : η → Row V → Option Bool}
    (hIJ : ∀ h row, row ∈ hcand h → I h row = J h row) (h : η) (row : Row V) :
    step bcand hcand rules νb I h row = step bcand hcand rules νb J h row := by
  simp only [step]
  by_cases hm : row ∈ hcand h
  · rw [ite_eq_left hm, ite_eq_left hm]
    have : (fun body => val (pcand bcand hcand) (Sum.elim νb I) body row) =
        (fun body => val (pcand bcand hcand) (Sum.elim νb J) body row) :=
      funext fun body => val_congr _ (fun f x hx => by
        cases f with
        | inl f => rfl
        | inr f => exact hIJ f x hx) body row
    rw [this]
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- The iteration grows in information. -/
theorem fit_chain (νb : φ → Row V → Option Bool) : ∀ n, IntLe (fit bcand hcand rules νb n) (fit bcand hcand rules νb (n + 1))
  | 0 => fun _ _ _ h => by cases h
  | n + 1 => step_mono bcand hcand rules (fit_chain νb n)

theorem fit_out (νb : φ → Row V → Option Bool) (n : Nat) (h : η) (row : Row V) (hm : row ∉ hcand h) :
    fit bcand hcand rules νb (n + 1) h row = some false := by
  simp only [fit, step, ite_eq_right hm]

/-- The candidate head rows. -/
def hdom (heads : List η) : List (η × Row V) := heads.flatMap fun h => (hcand h).map fun row => (h, row)

/-- How many of the listed head rows an interpretation knows. -/
def defined (I : η → Row V → Option Bool) : List (η × Row V) → Nat
  | [] => 0
  | p :: ps => (if (I p.1 p.2).isSome then 1 else 0) + defined I ps

theorem defined_le_length (I : η → Row V → Option Bool) : ∀ l : List (η × Row V), defined I l ≤ l.length
  | [] => Nat.le_refl _
  | p :: ps => by
    simp only [defined, List.length_cons]
    have := defined_le_length I ps
    split <;> omega

theorem isSome_of_ILe {a b : Option Bool} (h : ILe a b) (ha : a.isSome = true) : b.isSome = true := by
  cases a with
  | none => cases ha
  | some x => rw [h x rfl]; rfl

theorem defined_mono {I J : η → Row V → Option Bool} (hIJ : IntLe I J) :
    ∀ l : List (η × Row V), defined I l ≤ defined J l
  | [] => Nat.le_refl _
  | p :: ps => by
    simp only [defined]
    have := defined_mono hIJ ps
    by_cases hI : (I p.1 p.2).isSome = true
    · rw [ite_eq_left hI, ite_eq_left (isSome_of_ILe (hIJ p.1 p.2) hI)]; omega
    · rw [ite_eq_right hI]; split <;> omega

theorem defined_eq {I J : η → Row V → Option Bool} (hIJ : IntLe I J) :
    ∀ l : List (η × Row V), defined I l = defined J l → ∀ p ∈ l, (J p.1 p.2).isSome = true → (I p.1 p.2).isSome = true
  | [] => fun _ _ h => absurd h List.not_mem_nil
  | q :: qs => by
    intro heq p hp hJ
    simp only [defined] at heq
    have hle := defined_mono hIJ qs
    by_cases hI : (I q.1 q.2).isSome = true
    · rw [ite_eq_left hI, ite_eq_left (isSome_of_ILe (hIJ q.1 q.2) hI)] at heq
      rcases List.mem_cons.mp hp with hp | hp
      · subst hp; exact hI
      · exact defined_eq hIJ qs (by omega) p hp hJ
    · rw [ite_eq_right hI] at heq
      by_cases hJq : (J q.1 q.2).isSome = true
      · rw [ite_eq_left hJq] at heq; omega
      · rw [ite_eq_right hJq] at heq
        rcases List.mem_cons.mp hp with hp | hp
        · subst hp; exact absurd hJ hJq
        · exact defined_eq hIJ qs (by omega) p hp hJ

/-- Fitting's least fixed point over a finite domain: the iteration from all unknown, as many rounds as there are
candidate head rows, and one more. Executable. -/
def lfp (νb : φ → Row V → Option Bool) (heads : List η) : η → Row V → Option Bool :=
  fit bcand hcand rules νb ((hdom hcand heads).length + 1)

/-- A round that changes nothing at the candidate head rows. -/
def Stable (νb : φ → Row V → Option Bool) (k : Nat) : Prop :=
  ∀ h row, row ∈ hcand h → fit bcand hcand rules νb (k + 1) h row = fit bcand hcand rules νb k h row

theorem stable_succ {νb : φ → Row V → Option Bool} {k : Nat} (hk : Stable bcand hcand rules νb k) :
    Stable bcand hcand rules νb (k + 1) :=
  fun h row _ => step_congr bcand hcand rules hk h row

theorem stable_add {νb : φ → Row V → Option Bool} {k : Nat} (hk : Stable bcand hcand rules νb k) :
    ∀ j, Stable bcand hcand rules νb (k + j)
  | 0 => hk
  | j + 1 => stable_succ bcand hcand rules (stable_add hk j)

/-- Over finite domains the iteration stops growing within as many rounds as there are candidate head rows. -/
theorem fit_stabilizes (νb : φ → Row V → Option Bool) (heads : List η) (hall : ∀ h, h ∈ heads) :
    ∃ k, k ≤ (hdom hcand heads).length ∧ Stable bcand hcand rules νb k := by
  have hprog : ∀ n, (∃ k, k < n ∧ defined (fit bcand hcand rules νb (k + 1)) (hdom hcand heads) =
      defined (fit bcand hcand rules νb k) (hdom hcand heads)) ∨
      n ≤ defined (fit bcand hcand rules νb n) (hdom hcand heads) := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with ⟨k, hk, he⟩ | hn
      · exact Or.inl ⟨k, by omega, he⟩
      · by_cases he : defined (fit bcand hcand rules νb (n + 1)) (hdom hcand heads) =
            defined (fit bcand hcand rules νb n) (hdom hcand heads)
        · exact Or.inl ⟨n, by omega, he⟩
        · have := defined_mono (fit_chain bcand hcand rules νb n) (hdom hcand heads)
          exact Or.inr (by omega)
  rcases hprog ((hdom hcand heads).length + 1) with ⟨k, hk, he⟩ | hn
  · refine ⟨k, by omega, ?_⟩
    intro h row hm
    have hD : (h, row) ∈ hdom hcand heads := List.mem_flatMap.mpr ⟨h, hall h, List.mem_map.mpr ⟨row, hm, rfl⟩⟩
    have hsub := defined_eq (fit_chain bcand hcand rules νb k) (hdom hcand heads) he.symm (h, row) hD
    cases hv : fit bcand hcand rules νb k h row with
    | some x => exact fit_chain bcand hcand rules νb k h row x hv
    | none =>
      cases hv' : fit bcand hcand rules νb (k + 1) h row with
      | none => rfl
      | some y =>
        have := hsub (by simp only [hv']; rfl)
        simp only [hv] at this; cases this
  · have := defined_le_length (fit bcand hcand rules νb ((hdom hcand heads).length + 1)) (hdom hcand heads)
    exact absurd (Nat.le_trans hn this) (by omega)

/-- The fixpoint exists: Fitting's operator leaves `lfp` as it is, at every row of every head. -/
theorem lfp_fixpoint (νb : φ → Row V → Option Bool) (heads : List η) (hall : ∀ h, h ∈ heads) (h : η) (row : Row V) :
    step bcand hcand rules νb (lfp bcand hcand rules νb heads) h row = lfp bcand hcand rules νb heads h row := by
  obtain ⟨k, hk, hs⟩ := fit_stabilizes bcand hcand rules νb heads hall
  have hst := stable_add bcand hcand rules hs ((hdom hcand heads).length + 1 - k)
  rw [show k + ((hdom hcand heads).length + 1 - k) = (hdom hcand heads).length + 1 by omega] at hst
  show fit bcand hcand rules νb ((hdom hcand heads).length + 1 + 1) h row = _
  by_cases hm : row ∈ hcand h
  · exact hst h row hm
  · unfold lfp
    rw [fit_out bcand hcand rules νb _ h row hm, fit_out bcand hcand rules νb _ h row hm]

/-- It is the least fixpoint in the information order: below every fixpoint. -/
theorem lfp_least (νb : φ → Row V → Option Bool) (heads : List η) (J : η → Row V → Option Bool)
    (hJ : ∀ h row, step bcand hcand rules νb J h row = J h row) : IntLe (lfp bcand hcand rules νb heads) J := by
  have : ∀ n, IntLe (fit bcand hcand rules νb n) J := by
    intro n
    induction n with
    | zero => intro _ _ _ h; cases h
    | succ n ih =>
      intro h row x hx
      rw [← hJ h row]
      exact step_mono bcand hcand rules ih h row x hx
  exact this _

/-- Sound: Fitting's least fixpoint is sound for every model of the rules over populations what is known of which is
so. -/
theorem lfp_sound {νb : φ → Row V → Option Bool} {μb : φ → Row V → Bool} {M : η → Row V → Bool} (heads : List η)
    (hb : LeafSound bcand νb μb) (hM : IsModel bcand hcand rules μb M) : SoundFor (lfp bcand hcand rules νb heads) M :=
  fit_sound bcand hcand rules hb hM _

/-! ### The approximation of a head met again while it is evaluated -/

/-- Below a sound interpretation is sound. -/
theorem sound_of_le {I J : η → Row V → Option Bool} {M : η → Row V → Bool} (hJI : IntLe J I) (hI : SoundFor I M) :
    SoundFor J M :=
  fun h row b hb => hI h row b (hJI h row b hb)

/-- The whole fact type unknown, but for the rows already known true. -/
def keepTrue (I : η → Row V → Option Bool) : η → Row V → Option Bool :=
  fun h row => if I h row = some true then some true else none

theorem keepTrue_le (I : η → Row V → Option Bool) : IntLe (keepTrue I) I := by
  intro h row b hb
  simp only [keepTrue] at hb
  split at hb
  · rename_i h'; injection hb with hb; subst hb; exact h'
  · cases hb

/-- The sound approximation: a head met again answered unknown in every row not already known true by a sound
approximation (by none at all, as fed:ev3_ft answers it), and the head's rules evaluated over that, is sound for every
model. -/
theorem meet_again_sound {νb : φ → Row V → Option Bool} {μb : φ → Row V → Bool} {I : η → Row V → Option Bool}
    {M : η → Row V → Bool} (hb : LeafSound bcand νb μb) (hM : IsModel bcand hcand rules μb M) (hI : SoundFor I M) :
    SoundFor (step bcand hcand rules νb (keepTrue I)) M :=
  step_sound bcand hcand rules hb hM (sound_of_le (keepTrue_le I) hI)

/-- As fed:ev3_ft answers it: nothing known true, every row unknown. -/
theorem meet_again_bottom_sound {νb : φ → Row V → Option Bool} {μb : φ → Row V → Bool} {M : η → Row V → Bool}
    (hb : LeafSound bcand νb μb) (hM : IsModel bcand hcand rules μb M) :
    SoundFor (step bcand hcand rules νb fun _ _ => none) M :=
  step_sound bcand hcand rules hb hM (bot_sound M)

end Fitting

section FittingKnown
variable {φ η V τ ε : Type} [DecidableEq φ] [DecidableEq V] [DecidableEq ε]
variable (S : Schema (GFact φ V) τ ε) (K : Knowledge (GFact φ V) ε) (bcand : φ → List (Row V))
  (hcand : η → List (Row V)) (rules : η → List (Recipe (φ ⊕ η) V))

/-- Fitting's least fixpoint from what is known is sound against all completions: for every completion of what is
known and every model of the rules over it, a head row known true is in the model and one known false is not. -/
theorem fitting_sound (heads : List η) {C : GFact φ V → Bool} (hC : Completion S K bcand C) {M : η → Row V → Bool}
    (hM : IsModel bcand hcand rules (pop C) M) :
    SoundFor (lfp bcand hcand rules (known S K) heads) M :=
  lfp_sound bcand hcand rules heads (leafSound_of_completion S K bcand hC) hM

end FittingKnown

/-! ## The implementation's shapes, set at a time

fed:ev3 answers a term with lists <T, U, X>. Where X is none, every row outside T and U is answered false; so <T, U> must
bracket the meaning in every completion: T within it, it within T and U. Each rule below is the form fed:ev3 takes,
proved to keep that bracket (or shown not to). -/

section Bridge
variable {φ V : Type} [DecidableEq V] (cand : φ → List (Row V)) (μ : φ → Row V → Bool)

/-- <T, U> brackets the rows `m` holds: each row of T is held, and each held row is in T or U. -/
def Brackets (m : Row V → Bool) (T U : List (Row V)) : Prop :=
  (∀ x ∈ T, m x = true) ∧ ∀ x, m x = true → x ∈ T ∨ x ∈ U

/-- fed:tu3: <T, rows true or unknown> to <T, the rest unknown>. -/
def tu (T TU : List (Row V)) : List (Row V) × List (Row V) := (T, TU.filter fun x => !decide (x ∈ T))

theorem brackets_tu {m : Row V → Bool} {T TU : List (Row V)} (hT : ∀ x ∈ T, m x = true)
    (hTU : ∀ x, m x = true → x ∈ TU) : Brackets m (tu T TU).1 (tu T TU).2 := by
  refine ⟨hT, fun x hx => ?_⟩
  by_cases h : x ∈ T
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.mpr ⟨hTU x hx, by simp [h]⟩)

/-- ev3's lists bracket the meaning in every completion. -/
theorem brackets_ev3 {φ V τ ε : Type} [DecidableEq φ] [DecidableEq V] [DecidableEq ε]
    (S : Schema (GFact φ V) τ ε) (K : Knowledge (GFact φ V) ε) (cand : φ → List (Row V)) {C : GFact φ V → Bool}
    (hC : Completion S K cand C) (r : Recipe φ V) :
    Brackets (mem2 cand (pop C) r) (ev3 S K cand r).1 (ev3 S K cand r).2 := by
  refine ⟨fun x hx => ev3_sound_T S K cand hC r x hx, fun x hx => ?_⟩
  by_cases hT : x ∈ (ev3 S K cand r).1
  · exact Or.inl hT
  · by_cases hU : x ∈ (ev3 S K cand r).2
    · exact Or.inr hU
    · rw [ev3_sound_F S K cand hC r x hT hU] at hx; cases hx

/-- A form of one source, as fed:ev3_one2 answers it: T the form of the source's T, U what the form of its T and U
adds. -/
theorem brackets_flat (g : Row V → List (Row V)) (r : Recipe φ V) {T U : List (Row V)}
    (h : Brackets (mem2 cand μ r) T U) :
    Brackets (mem2 cand μ (.flat g r)) (tu (T.flatMap g) ((T ++ U).flatMap g)).1
      (tu (T.flatMap g) ((T ++ U).flatMap g)).2 := by
  apply brackets_tu
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    have hm := h.1 x hx
    simp only [mem2, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨x, mem2_cands cand μ r x hm, hy, hm⟩
  · intro y hy
    simp only [mem2, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨x, _, hyx, hm⟩ := hy
    exact List.mem_flatMap.mpr ⟨x, List.mem_append.mpr (h.2 x hm), hyx⟩

/-- The join of two lists of rows. -/
def joinRows (θ : Row V → Row V → Bool) (A B : List (Row V)) : List (Row V) :=
  A.flatMap fun a => B.filterMap fun b => if θ a b then some (a ++ b) else none

theorem mem_joinRows {θ : Row V → Row V → Bool} {A B : List (Row V)} {y : Row V} :
    y ∈ joinRows θ A B ↔ ∃ a ∈ A, ∃ b ∈ B, θ a b = true ∧ a ++ b = y := by
  simp only [joinRows, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    by_cases hθ : θ a b = true
    · rw [ite_eq_left hθ] at h; injection h with h; exact ⟨a, ha, b, hb, hθ, h⟩
    · rw [ite_eq_right hθ] at h; cases h
  · rintro ⟨a, ha, b, hb, hθ, h⟩
    exact ⟨a, ha, b, hb, by rw [ite_eq_left hθ, h]⟩

/-- A join of two, as fed:ev3_two2 answers it: T the join of the two T, U what the join of their T and U adds. -/
theorem brackets_join (θ : Row V → Row V → Bool) (r s : Recipe φ V) {T₁ U₁ T₂ U₂ : List (Row V)}
    (h₁ : Brackets (mem2 cand μ r) T₁ U₁) (h₂ : Brackets (mem2 cand μ s) T₂ U₂) :
    Brackets (mem2 cand μ (.join θ r s)) (tu (joinRows θ T₁ T₂) (joinRows θ (T₁ ++ U₁) (T₂ ++ U₂))).1
      (tu (joinRows θ T₁ T₂) (joinRows θ (T₁ ++ U₁) (T₂ ++ U₂))).2 := by
  apply brackets_tu
  · intro y hy
    obtain ⟨a, ha, b, hb, hθ, hab⟩ := mem_joinRows.mp hy
    have hma := h₁.1 a ha
    have hmb := h₂.1 b hb
    simp only [mem2, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨a, mem2_cands cand μ r a hma, b, mem2_cands cand μ s b hmb, ⟨hθ, hab⟩, hma, hmb⟩
  · intro y hy
    simp only [mem2, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨a, _, b, _, ⟨hθ, hab⟩, hma, hmb⟩ := hy
    exact mem_joinRows.mpr ⟨a, List.mem_append.mpr (h₁.2 a hma), b, List.mem_append.mpr (h₂.2 b hmb), hθ, hab⟩

/-- A union, as fed:ev3_ft3 unites a fact type's rules: T either T, U either U less T. -/
theorem brackets_union (r s : Recipe φ V) {T₁ U₁ T₂ U₂ : List (Row V)}
    (h₁ : Brackets (mem2 cand μ r) T₁ U₁) (h₂ : Brackets (mem2 cand μ s) T₂ U₂) :
    Brackets (mem2 cand μ (.union r s)) (tu (T₁ ++ T₂) (T₁ ++ T₂ ++ U₁ ++ U₂)).1
      (tu (T₁ ++ T₂) (T₁ ++ T₂ ++ U₁ ++ U₂)).2 := by
  apply brackets_tu
  · intro y hy
    simp only [mem2, Bool.or_eq_true]
    rcases List.mem_append.mp hy with hy | hy
    · exact Or.inl (h₁.1 y hy)
    · exact Or.inr (h₂.1 y hy)
  · intro y hy
    simp only [mem2, Bool.or_eq_true] at hy
    simp only [List.mem_append]
    rcases hy with hy | hy
    · rcases h₁.2 y hy with h | h <;> simp [h]
    · rcases h₂.2 y hy with h | h <;> simp [h]

/-- A minus, as fed:mi3 and fed:mi_known answer it where the second operand's <T, U> brackets it (X none, or the
second covered at every row, fed:gapnone_t): a candidate is a row of the first's T or U not in the second's T; it is
known true where it is in the first's T and in neither of the second's. -/
theorem brackets_minus (r s : Recipe φ V) {T₁ U₁ T₂ U₂ : List (Row V)}
    (h₁ : Brackets (mem2 cand μ r) T₁ U₁) (h₂ : Brackets (mem2 cand μ s) T₂ U₂) :
    Brackets (mem2 cand μ (.minus r s)) (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂))
      ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).1
      (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂)) ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).2 := by
  apply brackets_tu
  · intro y hy
    have hy := List.mem_filter.mp hy
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hy
    simp only [mem2, h₁.1 y hy.1, Bool.true_and, Bool.not_eq_true']
    cases hm : mem2 cand μ s y
    · rfl
    · rcases h₂.2 y hm with h | h
      · exact absurd h hy.2.1
      · exact absurd h hy.2.2
  · intro y hy
    simp only [mem2, Bool.and_eq_true, Bool.not_eq_true'] at hy
    refine List.mem_filter.mpr ⟨List.mem_append.mpr (h₁.2 y hy.1), ?_⟩
    have : y ∉ T₂ := fun h => by rw [h₂.1 y h] at hy; cases hy.2
    simp [this]

/-- The minus where the second operand's <T, U> may lack rows (X not none): `gap` says which rows it may lack, and a
row the gap may hold is never known out of the second (fed:mi_known asks fed:gapnone_t of the row). -/
theorem brackets_minus_gap (r s : Recipe φ V) {T₁ U₁ T₂ U₂ : List (Row V)} (gap : Row V → Bool)
    (h₁ : Brackets (mem2 cand μ r) T₁ U₁)
    (h₂T : ∀ x ∈ T₂, mem2 cand μ s x = true) (h₂ : ∀ x, mem2 cand μ s x = true → x ∈ T₂ ∨ x ∈ U₂ ∨ gap x = true) :
    Brackets (mem2 cand μ (.minus r s))
      (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂) && !gap x)
        ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).1
      (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂) && !gap x)
        ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).2 := by
  apply brackets_tu
  · intro y hy
    have hy := List.mem_filter.mp hy
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hy
    simp only [mem2, h₁.1 y hy.1, Bool.true_and, Bool.not_eq_true']
    cases hm : mem2 cand μ s y
    · rfl
    · rcases h₂ y hm with h | h | h
      · exact absurd h hy.2.1.1
      · exact absurd h hy.2.1.2
      · rw [h] at hy; cases hy.2.2
  · intro y hy
    simp only [mem2, Bool.and_eq_true, Bool.not_eq_true'] at hy
    refine List.mem_filter.mpr ⟨List.mem_append.mpr (h₁.2 y hy.1), ?_⟩
    have : y ∉ T₂ := fun h => by rw [h₂T y h] at hy; cases hy.2
    simp [this]

/-- The rows of an aggregate over a list of rows: each key, followed by the fold of its group. -/
def aggRows (key : Row V → Row V) (fold : List (Row V) → V) (rows : List (Row V)) : List (Row V) :=
  (uniq (rows.map key)).map fun k => k ++ [fold (rows.filter fun x => decide (key x = k))]

/-- fed:ag4 where the source reads nothing live or is not covered at any key (fed:ag_known): T the aggregate of the
known groups' rows, a group known where none of its rows is unknown; U the aggregate of every row of the other groups,
one row per group. -/
def ag4 (key : Row V → Row V) (fold : List (Row V) → V) (T U : List (Row V)) : List (Row V) × List (Row V) :=
  (aggRows key fold (T.filter fun x => !decide (key x ∈ U.map key)),
   aggRows key fold ((T ++ U).filter fun x => decide (key x ∈ U.map key)))

end Bridge

/-! ## Exhibits -/

section Exhibits

/-- Two populations: `a` stored under the closed world, `e` read live. -/
inductive Pop where
  | a
  | e
deriving DecidableEq

/-- Every fact is of entity 1; `a` is closed-world, `e` external. -/
def sch : Schema (GFact Pop Nat) Pop Nat where
  ty := GFact.ft
  ent := fun _ => 1
  world
    | .a => .cwa
    | .e => .ext

/-- a(1) is stored, entity 1's document is not read. -/
def kn : Knowledge (GFact Pop Nat) Nat := { P := [⟨.a, [1]⟩], N := [], R := [], D := [] }

def cand1 : Pop → List (Row Nat) := fun _ => [[1]]

/-- One head, `h`: h(x) if a(x) and not e(x), or if h(x). -/
def rules1 : Unit → List (Recipe (Pop ⊕ Unit) Nat) :=
  fun _ => [.minus (.atom (.inl .a)) (.atom (.inl .e)), .atom (.inr ())]

def hcand1 : Unit → List (Row Nat) := fun _ => [[1]]

/-- The completion in which e(1) holds. -/
def cE : GFact Pop Nat → Bool := fun g => decide (g.row = [1])

/-- The completion that reads every unread fact false: the store as read. -/
def c0 : GFact Pop Nat → Bool := fun g => decide (g = ⟨.a, [1]⟩)

theorem val3_kn (g : GFact Pop Nat) (b : Bool) (h : val3 sch kn g = some b) : g.ft = .a ∧ (b = decide (g.row = [1])) := by
  obtain ⟨ft, row⟩ := g
  cases ft
  · by_cases hr : row = [1]
    · subst hr
      have : val3 sch kn ⟨.a, [1]⟩ = some true := by decide
      rw [this] at h; injection h with h; subst h; exact ⟨rfl, rfl⟩
    · have : val3 sch kn ⟨.a, row⟩ = some false := by
        simp [val3, kn, sch, Schema.kind, hr]
      rw [this] at h; injection h with h; subst h; exact ⟨rfl, by simp [hr]⟩
  · have : val3 sch kn ⟨.e, row⟩ = none := by simp [val3, kn, sch, Schema.kind]
    rw [this] at h; cases h

theorem completion_cE : Completion sch kn cand1 cE where
  agrees := by
    intro g b h
    obtain ⟨_, hb⟩ := val3_kn g b h
    rw [hb]; rfl
  dom := by
    intro g h
    simp only [cE, decide_eq_true_eq] at h
    simp [cand1, h]

theorem completion_c0 : Completion sch kn cand1 c0 where
  agrees := by
    intro g b h
    obtain ⟨hf, hb⟩ := val3_kn g b h
    rw [hb]
    obtain ⟨ft, row⟩ := g
    simp only at hf; subst hf
    simp [c0]
  dom := by
    intro g h
    simp only [c0, decide_eq_true_eq] at h
    subst h; simp [cand1]

/-- Over the completion in which e(1) holds, h holds of no row: the least model, a model of the rules. -/
theorem model_cE : IsModel cand1 hcand1 rules1 (pop cE) (fun _ _ => false) := by
  intro h row
  by_cases hr : row = [1]
  · subst hr; rfl
  · simp [tp, hcand1, hr]

/-- Over the store as read, h holds of row 1: the two-valued rows a recursive head would be answered with. -/
theorem model_c0 : IsModel cand1 hcand1 rules1 (pop c0) (fun _ row => decide (row = [1])) := by
  intro h row
  by_cases hr : row = [1]
  · subst hr; rfl
  · simp [tp, hcand1, hr]

/-- Not sound by itself: a head met again answered by its two-valued rows (those of the store as read, model_c0) as
known true answers h(1) true, while in a completion of what is known (e(1) held) h holds of no row in its least
model. -/
theorem meet_again_two_valued_unsound :
    Completion sch kn cand1 cE ∧ IsModel cand1 hcand1 rules1 (pop cE) (fun _ _ => false) ∧
    IsModel cand1 hcand1 rules1 (pop c0) (fun _ row => decide (row = [1])) ∧
    step cand1 hcand1 rules1 (known sch kn) (fun _ row => some (decide (row = [1]))) () [1] = some true ∧
    (fun (_ : Unit) (_ : Row Nat) => false) () [1] = false :=
  ⟨completion_cE, model_cE, model_c0, by decide, rfl⟩

/-- Fitting's least fixpoint answers h(1) unknown: sound (fitting_sound), and here the least it can be, since h(1) is
true in one completion's least model and false in another's. -/
theorem lfp_exhibit : lfp cand1 hcand1 rules1 (known sch kn) [()] () [1] = none := by decide

/-- Not complete for the least model: h(x) if h(x) holds of no row in any completion's least model, and Fitting's
fixpoint leaves it unknown. -/
theorem lfp_not_complete :
    IsModel cand1 hcand1 (fun _ => [.atom (.inr ())]) (pop cE) (fun _ _ => false) ∧
    lfp cand1 hcand1 (fun _ => [.atom (.inr ())]) (known sch kn) [()] () [1] = none := by
  refine ⟨fun h row => ?_, by decide⟩
  by_cases hr : row = [1]
  · subst hr; rfl
  · simp [tp, hcand1, hr]

/-- A count by first column over `e`, whose rows are <group, member>: e(1,1) stored, e(1,2) of entity 1 not read. -/
def kn2 : Knowledge (GFact Pop Nat) Nat := { P := [⟨.e, [1, 1]⟩], N := [], R := [], D := [] }

def cand2 : Pop → List (Row Nat) := fun _ => [[1, 1], [1, 2]]

def countE : Recipe Pop Nat := Recipe.count (fun x => x.take 1) id (.atom .e)

/-- The completion in which e(1,2) does not hold. -/
def c2 : GFact Pop Nat → Bool := fun g => decide (g = ⟨.e, [1, 1]⟩)

theorem completion_c2 : Completion sch kn2 cand2 c2 where
  agrees := by
    intro g b h
    obtain ⟨ft, row⟩ := g
    cases ft
    · by_cases hr : row = [1, 1]
      · subst hr
        have : val3 sch kn2 ⟨.a, [1, 1]⟩ = some false := by decide
        rw [this] at h; injection h
      · have : val3 sch kn2 ⟨.a, row⟩ = some false := by simp [val3, kn2, sch, Schema.kind]
        rw [this] at h; injection h
    · by_cases hr : row = [1, 1]
      · subst hr
        have : val3 sch kn2 ⟨.e, [1, 1]⟩ = some true := by decide
        rw [this] at h; injection h
      · have : val3 sch kn2 ⟨.e, row⟩ = none := by simp [val3, kn2, sch, Schema.kind, hr]
        rw [this] at h; cases h
  dom := by
    intro g h
    simp only [c2, decide_eq_true_eq] at h
    subst h; simp [cand2]

/-- fed:ag4 is unsound: the source's lists are <[[1,1]], [[1,2]]>, group 1 is unknown, and ag4 answers it with the one
row <1, 2>, the count of every row of the group; the row <1, 1> is then in neither list, so answered false, while in a
completion (e(1,2) not held) group 1 counts 1. The reference evaluator answers <1, 1> unknown. -/
theorem ag4_unsound :
    Completion sch kn2 cand2 c2 ∧
    ev3 sch kn2 cand2 (.atom .e) = ([[1, 1]], [[1, 2]]) ∧
    ag4 (fun x => x.take 1) (fun G => G.length) [[1, 1]] [[1, 2]] = ([], [[1, 2]]) ∧
    mem2 cand2 (pop c2) countE [1, 1] = true ∧
    val cand2 (known sch kn2) countE [1, 1] = none := by
  refine ⟨completion_c2, by decide, by decide, by decide, by decide⟩

/-- `a` open-world over a stored population instead. -/
def schO : Schema (GFact Pop Nat) Pop Nat where
  ty := GFact.ft
  ent := fun _ => 1
  world
    | .a => .owa
    | .e => .ext

/-- Entity 1's document read, nothing stored. -/
def knO : Knowledge (GFact Pop Nat) Nat := { P := [], N := [], R := [1], D := [] }

/-- Reading the dependence set does not decide a row resting on an open-world stored fact: a(1) is unknown, its
entity is the dependence set and was read, and the row is still unknown. So the coverage lemma asks that every gap be
external (decided_of_dep_read's `hgap`, decided_of_read's `howa`). -/
theorem dep_read_owa_undecided :
    dep schO knO cand1 (.atom .a) [1] = [1] ∧ (∀ e ∈ dep schO knO cand1 (.atom .a) [1], e ∈ knO.R) ∧
    val cand1 (known schO knO) (.atom .a) [1] = none :=
  ⟨by decide, by decide, by decide⟩

end Exhibits

end OpenWorldEval
