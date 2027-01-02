import LambdaHost.Core.ChangeLoop

/-! # The instances of rules over a store and a schema's constants -/
namespace Core.Change
open Mu Algebra JoinForm

/-- What a rule derives from facts D in one said leg is what its instances over Q conclude whose fact in that leg is of D. -/
theorem mem_saidLeg {Q D : List Fact} {r : Join.JRule} (hs : Join.Safe { r with legs := saidOf r }) {l : Join.Leg} (hl : l ∈ saidOf r)
    (hD : ∀ x ∈ D, x ∈ Q) {f : Fact} : f ∈ Join.deriveFrom Q D (fromLeg r l) ↔
      ∃ σ, Fires Q r σ ∧ (l.ft, l.args.map (Join.ev σ)) ∈ D ∧ f = (instOf r σ).head := by
  have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
  constructor
  · intro hf
    have sf := fromLeg_saidFirst hl hs
    obtain ⟨σ, hlD, hb, hn, hc, rfl⟩ := deriveFrom_sound sf.1 sf.2.1 sf.2.2.1 hf
    refine ⟨σ, ⟨⟨hs, hc⟩, fun b hb' => ?_, ?_⟩, hlD, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
      rcases List.mem_cons.mp ((hm x).mpr hx) with rfl | hx
      · exact hD _ hlD
      · exact hb x hx
    · rintro f ⟨x, hx, τ, ht, rfl⟩
      exact hn x hx τ fun y hy => ht y ((hm y).mp hy)
  · rintro ⟨σ, ⟨⟨hs, hc⟩, hb, hn⟩, hbD, rfl⟩
    exact deriveFrom_complete (fromLeg_saidFirst hl hs) hbD
      (fun x hx => hb _ (List.mem_map.mpr ⟨x, (hm x).mp (List.mem_cons_of_mem _ hx), rfl⟩))
      (fun x hx τ ht => hn _ ⟨x, hx, τ, fun y hy => ht y ((hm y).mpr hy), rfl⟩) hc

/-- What a rule derives from facts D in one denied leg is what its instances over Q conclude that a fact of D would stand
in the way of in that leg. -/
theorem mem_deniedLeg {Q D : List Fact} {r : Join.JRule} (hs : Join.Safe { r with legs := saidOf r }) {l : Join.Leg} (hl : l ∈ negLegs r)
    {f : Fact} : f ∈ Join.deriveFrom Q D (seedR r ⟨l.ft, l.args.map (apart r (past r)), false⟩) ↔
      ∃ σ, Fires Q r σ ∧ (∃ τ : Nat → String, (∀ l' ∈ saidOf r, ∀ i ∈ Join.vars l'.args, τ i = σ i) ∧
        (l.ft, l.args.map (Join.ev τ)) ∈ D) ∧ f = (instOf r σ).head := by
  have legs : ∀ l ∈ saidOf r, l ∈ r.legs := fun l hl => (List.mem_filter.mp hl).1
  have negs : ∀ l ∈ negLegs r, l ∈ r.legs := fun l hl => (List.mem_filter.mp hl).1
  constructor
  · intro hf
    have hm := fun x => (joinOrder_perm (saidOf r).length
      (Join.vars (l.args.map (apart r (past r)))) (saidOf r)).mem_iff (a := x)
    have sf := seedR_saidFirst (s := ⟨l.ft, l.args.map (apart r (past r)), false⟩) hs rfl
    obtain ⟨σ, hlD, hb, hn, hc, rfl⟩ := deriveFrom_sound sf.1 sf.2.1 sf.2.2.1 hf
    refine ⟨σ, ⟨⟨hs, hc⟩, fun b hb' => ?_, ?_⟩, ⟨fun i =>
        if (saidOf r).any (fun l => (Join.vars l.args).contains i) then σ i else σ (i + past r), ?_, ?_⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb'
      exact hb x ((hm x).mpr hx)
    · rintro f ⟨x, hx, τ, ht, rfl⟩
      have := hn x hx (fun i => if past r ≤ i then σ i else τ i) fun y hy i hi => by
        by_cases hp : past r ≤ i
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨a, ha, hai⟩ := List.mem_filterMap.mp hi
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
            cases a' with
            | val c => simp [apart] at hai
            | var j =>
              by_cases hj : ((saidOf r).any fun l => (Join.vars l.args).contains j) = true
              · simp only [apart, hj, ↓reduceIte, Option.some.injEq] at hai
                obtain ⟨z, hz, hjz⟩ := bound_iff.mp hj
                exact ht z hz i (hai ▸ hjz)
              · simp only [apart, hj, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hai
                omega
          · exact ht y ((hm y).mp hy) i hi
      rw [map_ev_congr (τ := τ) fun i hi => by
        have := le_past_leg (negs x hx) hi
        simp [Nat.not_le.mpr this]] at this
      exact this
    · intro x hx i hi
      have : ((saidOf r).any fun l => (Join.vars l.args).contains i) = true := bound_iff.mpr ⟨x, hx, hi⟩
      simp only [this, ↓reduceIte]
    · rw [show (l.args.map (apart r (past r))).map (Join.ev σ) = l.args.map (Join.ev fun i =>
          if (saidOf r).any (fun l => (Join.vars l.args).contains i) then σ i else σ (i + past r)) from by
        rw [List.map_map]
        refine List.map_congr_left fun a _ => ?_
        cases a with
        | val c => rfl
        | var j => simp only [Function.comp_apply, apart]; split <;> simp_all [Join.ev]] at hlD
      exact hlD
  · rintro ⟨σ, ⟨⟨hs, hc⟩, hb, hn⟩, ⟨τ, ht, hJ⟩, rfl⟩
    have hm := fun x => (joinOrder_perm (saidOf r).length
      (Join.vars (l.args.map (apart r (past r)))) (saidOf r)).mem_iff (a := x)
    let ρ : Nat → String := fun i => if past r ≤ i then τ (i - past r) else σ i
    have small : ∀ i, i < past r → ρ i = σ i := fun i h => by simp [ρ, Nat.not_le.mpr h]
    have hout : r.out.map (Join.ev ρ) = r.out.map (Join.ev σ) :=
      map_ev_congr fun i hi => small i (le_past_out hi)
    show (r.head, r.out.map (Join.ev σ)) ∈ _
    rw [← hout]
    refine deriveFrom_complete (q := seedR r ⟨l.ft, l.args.map (apart r (past r)), false⟩) (σ := ρ)
      (seedR_saidFirst hs rfl) ?_ ?_ ?_ ?_
    · have : (l.args.map (apart r (past r))).map (Join.ev ρ) = l.args.map (Join.ev τ) := by
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        cases a with
        | val c => rfl
        | var j =>
          have hj : j ∈ Join.vars l.args := List.mem_filterMap.mpr ⟨_, ha, rfl⟩
          simp only [Function.comp_apply, apart]
          split
          · rename_i hb'
            obtain ⟨z, hz, hjz⟩ := bound_iff.mp hb'
            show ρ j = τ j
            rw [small j (le_past_leg (negs l hl) hj), ht z hz j hjz]
          · show ρ (j + past r) = τ j
            simp [ρ]
      rw [this]; exact hJ
    · intro x hx
      have hx := (hm x).mp hx
      rw [map_ev_congr (τ := σ) fun i hi => small i (le_past_leg (legs x hx) hi)]
      exact hb _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · intro x hx υ hυ
      refine hn _ ⟨x, hx, υ, fun y hy i hi => ?_, rfl⟩
      rw [hυ y (List.mem_cons_of_mem _ ((hm y).mpr hy)) i hi, small i (le_past_leg (legs y hy) hi)]
    · intro c hcm
      have h2 := hc c hcm
      have ha : Join.ev ρ c.a = Join.ev σ c.a := by
        have := map_ev_congr (as := [c.a]) (σ := ρ) (τ := σ) fun i hi => small i (le_past_cmp (r := r) hcm (Join.vars_pair hi))
        simpa using this
      have hb' : Join.ev ρ c.b = Join.ev σ c.b := by
        have := map_ev_congr (as := [c.b]) (σ := ρ) (τ := σ) fun i hi => small i (le_past_cmp (r := r) hcm (Join.vars_pair' hi))
        simpa using this
      rw [ha, hb']; exact h2

/-! ## With a schema's constants

The facts of some fact types are given with the schema. No change touches them, so no definition waits for one: a rule's
instance is one that they let hold, and what it asks of the store is its other facts. -/

section
variable (lit : String → Bool) (C : List Fact)

/-- An instance of a rule by what it asks of the facts that a change may touch. -/
def instBy (r : Join.JRule) (σ : Nat → String) : Inst Fact where
  head := (instOf r σ).head
  body := (instOf r σ).body.filter fun b => !lit b.1
  stops f := lit f.1 = false ∧ Stops r σ f

/-- An assignment that a rule can be read under, and that the constants let hold. -/
def ReadsBy (r : Join.JRule) (σ : Nat → String) : Prop :=
  Reads r σ ∧ (∀ b ∈ (instOf r σ).body, lit b.1 = true → b ∈ C) ∧ ∀ f, lit f.1 = true → Stops r σ f → f ∉ C

/-- The instances of some rules. -/
def instsBy (R : List Join.JRule) (g : Inst Fact) : Prop := ∃ r ∈ R, ∃ σ, ReadsBy lit C r σ ∧ g = instBy lit r σ

/-- Q lists what a store holds, and the constants. -/
structure Lists (Q : List Fact) (H : Fact → Prop) : Prop where
  held : ∀ x, lit x.1 = false → (x ∈ Q ↔ H x)
  const : ∀ x, lit x.1 = true → (x ∈ Q ↔ x ∈ C)

variable {lit C} {Q : List Fact} {H : Fact → Prop} (ov : Lists lit C Q H)
include ov

theorem fires_by {r : Join.JRule} {σ : Nat → String} :
    Fires Q r σ ↔ ReadsBy lit C r σ ∧ (∀ b ∈ (instBy lit r σ).body, H b) ∧ ∀ f, (instBy lit r σ).stops f → ¬ H f := by
  have split : ∀ b : Fact, lit b.1 = true ∨ lit b.1 = false := fun b => by cases lit b.1 <;> simp
  constructor
  · rintro ⟨rd, hb, hs⟩
    refine ⟨⟨rd, fun b hb' l => (ov.const b l).mp (hb b hb'), fun f l hf c => hs f hf ((ov.const f l).mpr c)⟩, fun b hb' => ?_, fun f hf c => ?_⟩
    · obtain ⟨hb', l⟩ := List.mem_filter.mp hb'
      exact (ov.held b (by simpa using l)).mp (hb b hb')
    · exact hs f hf.2 ((ov.held f hf.1).mpr c)
  · rintro ⟨⟨rd, lb, ls⟩, hb, hs⟩
    refine ⟨rd, fun b hb' => ?_, fun f hf c => ?_⟩
    · rcases split b with l | l
      · exact (ov.const b l).mpr (lb b hb' l)
      · exact (ov.held b l).mpr (hb b (List.mem_filter.mpr ⟨hb', by simp [l]⟩))
    · rcases split f with l | l
      · exact ls f l hf ((ov.const f l).mp c)
      · exact hs f ⟨l, hf⟩ ((ov.held f l).mp c)

theorem firesIn_by {R : List Join.JRule} {g : Inst Fact} : FiresIn (instsBy lit C R) H g ↔ ∃ r ∈ R, ∃ σ, Fires Q r σ ∧ g = instBy lit r σ := by
  constructor
  · rintro ⟨⟨r, hr, σ, rd, rfl⟩, hb, hs⟩
    exact ⟨r, hr, σ, (fires_by ov).mpr ⟨rd, hb, hs⟩, rfl⟩
  · rintro ⟨r, hr, σ, f, rfl⟩
    obtain ⟨rd, hb, hs⟩ := (fires_by ov).mp f
    exact ⟨⟨r, hr, σ, rd, rfl⟩, hb, hs⟩

/-- What the joins from the said legs of some rules draw from facts of Q is what the rules' instances conclude that are
drawn from one of them. -/
theorem mem_drawn {R : List Join.JRule} {D : List Fact} (hD : ∀ x ∈ D, x ∈ Q) {x : Fact} :
    (∃ r ∈ R, Join.Safe { r with legs := saidOf r } ∧ ∃ l ∈ saidOf r, lit l.ft = false ∧ x ∈ Join.deriveFrom Q D (fromLeg r l)) ↔
      ∃ g, FiresIn (instsBy lit C R) H g ∧ (∃ b ∈ g.body, b ∈ D) ∧ g.head = x := by
  constructor
  · rintro ⟨r, hr, hs, l, hl, hc, hx⟩
    obtain ⟨σ, f, hb, rfl⟩ := (mem_saidLeg hs hl hD).mp hx
    exact ⟨_, (firesIn_by ov).mpr ⟨r, hr, σ, f, rfl⟩, ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, by simp [hc]⟩, hb⟩, rfl⟩
  · rintro ⟨g, hg, ⟨b, hb, hbD⟩, rfl⟩
    obtain ⟨r, hr, σ, f, rfl⟩ := (firesIn_by ov).mp hg
    obtain ⟨hb, hc⟩ := List.mem_filter.mp hb
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
    exact ⟨r, hr, f.1.1, l, hl, by simpa using hc, (mem_saidLeg f.1.1 hl hD).mpr ⟨σ, f, hbD, rfl⟩⟩

/-- What the joins from their denied legs draw from some facts is what the instances conclude that one of these would stand
in the way of. -/
theorem mem_opposed {R : List Join.JRule} {D : List Fact} {x : Fact} :
    (∃ r ∈ R, Join.Safe { r with legs := saidOf r } ∧ ∃ l ∈ negLegs r, lit l.ft = false ∧
        x ∈ Join.deriveFrom Q D (seedR r ⟨l.ft, l.args.map (apart r (past r)), false⟩)) ↔
      ∃ g, FiresIn (instsBy lit C R) H g ∧ (∃ f ∈ D, g.stops f) ∧ g.head = x := by
  constructor
  · rintro ⟨r, hr, hs, l, hl, hc, hx⟩
    obtain ⟨σ, f, ⟨τ, ht, hJ⟩, rfl⟩ := (mem_deniedLeg hs hl).mp hx
    exact ⟨_, (firesIn_by ov).mpr ⟨r, hr, σ, f, rfl⟩, ⟨_, hJ, hc, l, hl, τ, ht, rfl⟩, rfl⟩
  · rintro ⟨g, hg, ⟨d, hJ, hs⟩, rfl⟩
    obtain ⟨r, hr, σ, f, rfl⟩ := (firesIn_by ov).mp hg
    obtain ⟨hc, l, hl, τ, ht, rfl⟩ := hs
    exact ⟨r, hr, f.1.1, l, hl, hc, (mem_deniedLeg f.1.1 hl).mpr ⟨σ, f, ⟨τ, ht, hJ⟩, rfl⟩⟩

/-- What a rule gives again of some facts: those that an instance concludes. -/
theorem mem_again {R : List Join.JRule} (hsf : ∀ r ∈ R, Join.saidFirst r.legs = r.legs) {D : List Fact} {x : Fact} :
    (∃ r ∈ R, Join.Safe { r with legs := saidOf r } ∧ x ∈ Join.deriveFrom Q D (heldR r)) ↔
      x ∈ D ∧ ∃ g, FiresIn (instsBy lit C R) H g ∧ g.head = x := by
  constructor
  · rintro ⟨r, hr, hs, hx⟩
    obtain ⟨hx, hJ⟩ := (mem_heldR (hsf r hr) hs x).mp hx
    obtain ⟨σ, f, rfl⟩ := (mem_derive_fires (hsf r hr)).mp hx
    exact ⟨hJ, _, (firesIn_by ov).mpr ⟨r, hr, σ, f, rfl⟩, rfl⟩
  · rintro ⟨hJ, g, hg, rfl⟩
    obtain ⟨r, hr, σ, f, rfl⟩ := (firesIn_by ov).mp hg
    exact ⟨r, hr, f.1.1, (mem_heldR (hsf r hr) f.1.1 _).mpr ⟨(mem_derive_fires (hsf r hr)).mpr ⟨σ, f, rfl⟩, hJ⟩⟩

end

/-! ## Aggregates

An aggregate folds the rows of each group of its join. The group is a fact of its own, which the group's rule concludes
of every row, and what is folded is the rows of the instances that conclude it. -/

section
open Agg

/-- What an aggregate concludes of a group's rows. -/
def foldOf (a : ARule) (k : List String) (rows : List (List String)) : List Fact :=
  if a.op.single then rows.filterMap a.rowFact? else match evF a.fold (.q ((rows.filterMap (·[a.nkey]?)).map .a)) with
    | some (.a s) => [(a.head, a.place k s)]
    | _ => []

/-- A key's facts are what its rows fold to. -/
theorem facts_foldOf (a : ARule) (P : List Fact) (k : List String) :
    a.facts P k = foldOf a k ((a.rows P).filter fun r => decide (k = r.take a.nkey)) := by
  unfold ARule.facts foldOf ARule.fact? ARule.vals
  split
  · rfl
  · generalize evF a.fold _ = v
    cases v with
    | none => rfl
    | some o => cases o <;> rfl

theorem foldOf_perm {a : ARule} (hs : a.Sym) {k : List String} {A B : List (List String)} (h : A.Perm B) {x : Fact} :
    x ∈ foldOf a k A ↔ x ∈ foldOf a k B := by
  unfold foldOf
  split
  · exact (h.filterMap _).mem_iff
  · rename_i hn
    rw [hs (by simpa using hn) _ _ (h.filterMap _)]

variable (lit : String → Bool) (C : List Fact)

/-- The rows of a group: those of the instances of the group's rule that conclude it. -/
def RowOf (q : Join.JRule) (out : List Join.Arg) (H : Fact → Prop) (t : Fact) (row : List String) : Prop :=
  ∃ σ, ReadsBy lit C q σ ∧ (∀ b ∈ (instBy lit q σ).body, H b) ∧ (∀ f, (instBy lit q σ).stops f → ¬ H f) ∧
    (instBy lit q σ).head = t ∧ row = out.map (Join.ev σ)

/-- What the aggregates F, each with its number among those of its head, fold a group to. -/
def FoldsTo (F : List (ARule × Nat)) (H : Fact → Prop) (t x : Fact) : Prop :=
  ∃ p ∈ F, ∃ rows : List (List String), rows.Nodup ∧ rows ≠ [] ∧ (∀ row, row ∈ rows ↔ RowOf lit C (groupRule p.1 p.2) p.1.jr.out H t row) ∧
    x ∈ foldOf p.1 t.2 rows

/-- What is folded depends on the instances of the group's rule that conclude the group. -/
theorem foldsTo_made {F : List (ARule × Nat)} {H H' : Fact → Prop} {t x : Fact}
    (h : ∀ g, instsBy lit C (F.map fun p => groupRule p.1 p.2) g → g.head = t →
      (FiresIn (instsBy lit C (F.map fun p => groupRule p.1 p.2)) H g ↔ FiresIn (instsBy lit C (F.map fun p => groupRule p.1 p.2)) H' g)) :
    FoldsTo lit C F H t x ↔ FoldsTo lit C F H' t x := by
  have one : ∀ p ∈ F, ∀ row, RowOf lit C (groupRule p.1 p.2) p.1.jr.out H t row ↔ RowOf lit C (groupRule p.1 p.2) p.1.jr.out H' t row := by
    intro p hp row
    refine exists_congr fun σ => ⟨fun ⟨a, b, c, d, e⟩ => ?_, fun ⟨a, b, c, d, e⟩ => ?_⟩
    · have i : instsBy lit C (F.map fun p => groupRule p.1 p.2) (instBy lit (groupRule p.1 p.2) σ) := ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, σ, a, rfl⟩
      obtain ⟨_, b', c'⟩ := (h _ i d).mp ⟨i, b, c⟩
      exact ⟨a, b', c', d, e⟩
    · have i : instsBy lit C (F.map fun p => groupRule p.1 p.2) (instBy lit (groupRule p.1 p.2) σ) := ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, σ, a, rfl⟩
      obtain ⟨_, b', c'⟩ := (h _ i d).mpr ⟨i, b, c⟩
      exact ⟨a, b', c', d, e⟩
  constructor
  · rintro ⟨p, hp, rows, nd, ne, hr, hx⟩
    exact ⟨p, hp, rows, nd, ne, fun row => (hr row).trans (one p hp row), hx⟩
  · rintro ⟨p, hp, rows, nd, ne, hr, hx⟩
    exact ⟨p, hp, rows, nd, ne, fun row => (hr row).trans (one p hp row).symm, hx⟩

theorem foldsTo_head {F : List (ARule × Nat)} {H : Fact → Prop} {t x : Fact} (h : FoldsTo lit C F H t x) :
    ∃ p ∈ F, t.1 = (groupRule p.1 p.2).head ∧ x.1 = p.1.head := by
  obtain ⟨p, hp, rows, _, ne, hr, hx⟩ := h
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨σ, _, _, _, rfl, _⟩ := (hr row).mp hrow
    rfl
  · unfold foldOf at hx
    split at hx
    · obtain ⟨r, _, hx⟩ := List.mem_filterMap.mp hx
      obtain ⟨_, rfl⟩ := rowFact?_place hx
      rfl
    · split at hx
      · rw [List.mem_singleton.mp hx]
      · cases hx

variable {lit C} {Q : List Fact} {H : Fact → Prop} (ov : Lists lit C Q H)
include ov

/-- A group's rows over a store are the aggregate's own, by the key that the group names. -/
theorem rowOf_rows {a : ARule} {i : Nat} (hs : Join.Safe { a.jr with legs := saidOf a.jr }) (hsf : Join.saidFirst a.jr.legs = a.jr.legs)
    {t : Fact} {row : List String} :
    RowOf lit C (groupRule a i) a.jr.out H t row ↔ t.1 = (groupRule a i).head ∧ row ∈ a.rows Q ∧ t.2 = row.take a.nkey := by
  have safe : Join.Safe { groupRule a i with legs := saidOf (groupRule a i) } :=
    ⟨fun j hj => hs.1 j (by
      obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hj
      exact List.mem_filterMap.mpr ⟨b, List.mem_of_mem_take hb, e⟩), hs.2⟩
  have same : ∀ σ, Fires Q (groupRule a i) σ ↔ Fires Q a.jr σ := fun σ =>
    ⟨fun f => ⟨⟨hs, f.1.2⟩, f.2⟩, fun f => ⟨⟨safe, f.1.2⟩, f.2⟩⟩
  have rows : row ∈ a.rows Q ↔ ∃ σ, Fires Q a.jr σ ∧ row = a.jr.out.map (Join.ev σ) := by
    simp only [ARule.rows, mem_ddS, List.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨σ, hσ, rfl⟩ := (mem_derive_fires hsf).mp hf
      exact ⟨σ, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨_, (mem_derive_fires hsf).mpr ⟨σ, hσ, rfl⟩, rfl⟩
  have head : ∀ σ : Nat → String, (instBy lit (groupRule a i) σ).head = ((groupRule a i).head, (a.jr.out.map (Join.ev σ)).take a.nkey) := fun σ =>
    Prod.ext rfl List.map_take
  rw [rows]
  constructor
  · rintro ⟨σ, rd, hb, hst, rfl, rfl⟩
    exact ⟨rfl, ⟨σ, (same σ).mp ((fires_by ov).mpr ⟨rd, hb, hst⟩), rfl⟩, congrArg (·.2) (head σ)⟩
  · rintro ⟨e1, ⟨σ, f, rfl⟩, e2⟩
    obtain ⟨rd, hb, hst⟩ := (fires_by ov).mp ((same σ).mpr f)
    exact ⟨σ, rd, hb, hst, (head σ).trans (Prod.ext e1.symm e2.symm), rfl⟩

/-- **What an aggregate concludes of a group over a store is what the instances that conclude the group fold to.** -/
theorem facts_folds {a : ARule} {i : Nat} (hs : Join.Safe { a.jr with legs := saidOf a.jr }) (hsf : Join.saidFirst a.jr.legs = a.jr.legs)
    (sym : a.Sym) {t x : Fact} : FoldsTo lit C [(a, i)] H t x ↔ t.1 = (groupRule a i).head ∧ t.2 ∈ a.keys Q ∧ x ∈ a.facts Q t.2 := by
  have mem : ∀ row, row ∈ (a.rows Q).filter (fun r => decide (t.2 = r.take a.nkey)) ↔ row ∈ a.rows Q ∧ t.2 = row.take a.nkey := fun row => by
    rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, rows, nd, ne, hr, hx⟩
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil _ ne
    have h1 := (rowOf_rows ov hs hsf).mp ((hr row).mp hrow)
    refine ⟨h1.1, mem_ddS.mpr (List.mem_map.mpr ⟨row, h1.2.1, h1.2.2.symm⟩), ?_⟩
    rw [facts_foldOf]
    refine (foldOf_perm sym ((List.perm_ext_iff_of_nodup nd ((nodup_ddS _).sublist List.filter_sublist)).mpr fun r => ?_)).mp hx
    exact ((hr r).trans (rowOf_rows ov hs hsf)).trans (Iff.trans ⟨fun h => h.2, fun h => ⟨h1.1, h⟩⟩ (mem r).symm)
  · rintro ⟨e, hk, hx⟩
    obtain ⟨row, hrow, ek⟩ := List.mem_map.mp (mem_ddS.mp hk)
    rw [facts_foldOf] at hx
    exact ⟨_, List.mem_singleton.mpr rfl, _, (nodup_ddS _).sublist List.filter_sublist, List.ne_nil_of_mem ((mem row).mpr ⟨hrow, ek.symm⟩),
      fun r => (mem r).trans ((rowOf_rows ov hs hsf).trans ⟨fun h => h.2, fun h => ⟨e, h⟩⟩).symm, hx⟩

end

/-! ## The definitions of an aggregate's groups -/

section
open Agg

/-- An aggregate of rows given as facts has those of its own name that are as wide. -/
theorem ofRows_rows {a : ARule} {P : List Fact} {row : List String} :
    row ∈ (ofRows a).rows P ↔ (a.jr.head, row) ∈ P ∧ row.length = a.jr.out.length := by
  have sf : Join.saidFirst (ofRows a).jr.legs = (ofRows a).jr.legs := rfl
  have vars : ∀ (n : Nat) (σ : Nat → String), ((List.range n).map Join.Arg.var).map (Join.ev σ) = (List.range n).map σ := fun n σ => by
    rw [List.map_map]; rfl
  simp only [ARule.rows, mem_ddS, List.mem_map, mem_derive_fires sf]
  constructor
  · rintro ⟨f, ⟨σ, ⟨_, hb, _⟩, rfl⟩, rfl⟩
    have := hb (a.jr.head, ((List.range a.jr.out.length).map Join.Arg.var).map (Join.ev σ)) (List.mem_singleton.mpr rfl)
    exact ⟨this, by show (((List.range a.jr.out.length).map Join.Arg.var).map (Join.ev σ)).length = _; simp⟩
  · rintro ⟨h, e⟩
    have r : (List.range a.jr.out.length).map (fun i => row.getD i "") = row := by
      rw [← e]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    refine ⟨(a.jr.head, row), ⟨fun i => row.getD i "", ⟨⟨⟨fun i hi => ⟨_, List.mem_singleton.mpr rfl, hi⟩, fun c hc => absurd hc List.not_mem_nil⟩,
      fun c hc => absurd hc List.not_mem_nil⟩, fun b hb => ?_, fun f hf => ?_⟩, ?_⟩, rfl⟩
    · obtain rfl := List.mem_singleton.mp hb
      show (a.jr.head, ((List.range a.jr.out.length).map Join.Arg.var).map (Join.ev fun i => row.getD i "")) ∈ P
      rw [vars, r]; exact h
    · obtain ⟨l, hl, _⟩ := hf
      exact absurd hl List.not_mem_nil
    · show (a.jr.head, row) = (a.jr.head, ((List.range a.jr.out.length).map Join.Arg.var).map (Join.ev fun i => row.getD i ""))
      rw [vars, r]

/-- The rows that the definition of an aggregate's groups folds are those of the groups it is asked for. -/
theorem seeded_rows {Q : List Fact} {a : ARule} {i : Nat} (hs : Join.Safe { a.jr with legs := saidOf a.jr }) (hsf : Join.saidFirst a.jr.legs = a.jr.legs)
    {T : List Fact} {row : List String} :
    row ∈ (ofRows a).rows (Join.deriveFrom Q T (seedR a.jr ⟨(groupRule a i).head, (groupRule a i).out, false⟩)) ↔
      row ∈ a.rows Q ∧ ((groupRule a i).head, row.take a.nkey) ∈ T := by
  have hm := fun f => mem_seedR (Q := Q) (K := T) hsf hs ⟨(groupRule a i).head, (groupRule a i).out, false⟩ rfl
    (fun j hj => hs.1 j (by
      obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hj
      exact List.mem_filterMap.mpr ⟨b, List.mem_of_mem_take hb, e⟩)) (·.take a.nkey) (fun σ => List.map_take) f
  rw [ofRows_rows, hm]
  simp only [ARule.rows, mem_ddS, List.mem_map]
  constructor
  · rintro ⟨⟨h, t⟩, _⟩
    exact ⟨⟨_, h, rfl⟩, t⟩
  · rintro ⟨⟨f, h, rfl⟩, t⟩
    obtain ⟨σ, _, rfl⟩ := (mem_derive_fires hsf).mp h
    exact ⟨⟨h, t⟩, by show (a.jr.out.map _).length = _; simp⟩

variable {lit : String → Bool} {C : List Fact} {Q : List Fact} {H : Fact → Prop} (ov : Lists lit C Q H)
include ov

/-- **The definition of an aggregate's groups answers what each group it is asked for folds to.** -/
theorem mem_foldsTo {a : ARule} {i : Nat} (hs : Join.Safe { a.jr with legs := saidOf a.jr }) (hsf : Join.saidFirst a.jr.legs = a.jr.legs)
    (sym : a.Sym) {T : List Fact} {x : Fact} :
    x ∈ (ofRows a).derive (Join.deriveFrom Q T (seedR a.jr ⟨(groupRule a i).head, (groupRule a i).out, false⟩)) ↔
      ∃ t ∈ T, FoldsTo lit C [(a, i)] H t x := by
  have rows := fun row => seeded_rows (Q := Q) (i := i) hs hsf (T := T) (row := row)
  generalize Join.deriveFrom Q T (seedR a.jr ⟨(groupRule a i).head, (groupRule a i).out, false⟩) = P at *
  have group : ∀ k, ((groupRule a i).head, k) ∈ T → (x ∈ (ofRows a).facts P k ↔ x ∈ a.facts Q k) := fun k hk => by
    rw [facts_foldOf, facts_foldOf]
    refine foldOf_perm (a := a) sym ((List.perm_ext_iff_of_nodup ((nodup_ddS _).sublist List.filter_sublist) ((nodup_ddS _).sublist List.filter_sublist)).mpr fun r => ?_)
    rw [List.mem_filter, List.mem_filter]
    refine ⟨fun h => ⟨((rows r).mp h.1).1, h.2⟩, fun h => ⟨(rows r).mpr ⟨h.1, ?_⟩, h.2⟩⟩
    rw [← of_decide_eq_true h.2]; exact hk
  rw [mem_derive]
  constructor
  · rintro ⟨k, hk, hx⟩
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (mem_ddS.mp hk)
    obtain ⟨h1, h2⟩ := (rows row).mp hrow
    exact ⟨_, h2, (facts_folds ov hs hsf sym).mpr ⟨rfl, mem_ddS.mpr (List.mem_map.mpr ⟨row, h1, rfl⟩), (group _ h2).mp hx⟩⟩
  · rintro ⟨⟨n, k⟩, ht, f⟩
    obtain ⟨rfl, hk, hx⟩ := (facts_folds ov hs hsf sym).mp f
    obtain ⟨row, hrow, e⟩ := List.mem_map.mp (mem_ddS.mp hk)
    have e : row.take a.nkey = k := e
    subst e
    exact ⟨_, mem_ddS.mpr (List.mem_map.mpr ⟨row, (rows row).mpr ⟨hrow, ht⟩, rfl⟩), (group _ ht).mpr hx⟩

end

end Core.Change
