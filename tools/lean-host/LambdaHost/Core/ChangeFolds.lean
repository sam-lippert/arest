import LambdaHost.Core.ChangeCells

/-! # The definitions of an aggregate's groups, as a compile writes them -/
namespace Core.Change
open Mu Algebra JoinForm Agg
open Reach (Calc Steady meets_aggF)

/-- The leg that an aggregate's groups are asked for by. -/
def seedOf (p : ARule × Nat) : Join.Leg := ⟨(groupRule p.1 p.2).head, (groupRule p.1 p.2).out, false⟩

/-- What of the setting the definition of an aggregate's groups asks. -/
def Source.foldAsked (D : Source) (p : ARule × Nat) : Asked :=
  D.setting.of ((byKey (·.1) D.singles).map fun _ xs => xs.map (·.2)) (Part.groups p.1 (seedOf p)).reads

theorem fold_item {D : Source} {p : ARule × Nat} (h : p ∈ D.folds) :
    Item.folds (seedOf p).ft p.1 (seedOf p) (D.foldAsked p) ∈ D.items := by
  unfold Source.items
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, ?_⟩))
  rfl

theorem fold_same {D : Source} {p : ARule × Nat} : joinF (D.foldAsked p).setting (seedR p.1.jr (seedOf p)) = joinF D.setting (seedR p.1.jr (seedOf p)) := by
  have reads : ∀ l ∈ (seedR p.1.jr (seedOf p)).legs, l.ft ∈ (Part.groups p.1 (seedOf p)).reads := fun l hl => List.mem_map.mpr ⟨l, hl, rfl⟩
  exact joinF_agree (fun l hl => (asked_same rfl (reads l hl)).1) fun l hl => (asked_same rfl (reads l hl)).2

theorem joins_fold {D : Source} {p : ARule × Nat} (h : p ∈ D.folds) : seedR p.1.jr (seedOf p) ∈ D.joins :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, h, List.mem_cons_self⟩)

section
variable {J : Calc} (hJ : Steady J) {D : Source} (here : Compiled D J) {X : Obj} {P : List Fact}
  {read : String → Option Nat → List String → List Fact} (rd : Reader J D.asks X P read)
include hJ here rd

/-- What the groups that facts name fold to: each aggregate's, of those that are its own. -/
def folded (D : Source) (read : String → Option Nat → List String → List Fact) (T : List Fact) : List Fact :=
  (ddS ((groupsO (cellName [] "") T).map (·.1))).flatMap fun n => (D.folds.filter fun p => (seedOf p).ft == n).flatMap fun p =>
    (ofRows p.1).derive (joinAt D.setting read (under (cellName [] "") T n) (seedR p.1.jr (seedOf p)))

omit hJ here rd in
theorem cellName_bare (f : Fact) : cellName [] "" f = f.1 := by
  simp [cellName, String.intercalate_cons_cons, String.intercalate_singleton]

/-- **The definition of an aggregate's groups, run: what each group asked for folds to over the facts of the state.** -/
theorem fold_run (ord : D.Ordered) (wf : ∀ p ∈ D.folds, p.1.WF) {T : List Fact} (few : T.length < 2 ^ 61)
    (own : ∀ t ∈ T, ∃ p ∈ D.folds, t.1 = (seedOf p).ft) (rows : ∀ p ∈ D.folds, ∀ N', N'.Sublist T → FewOf D.setting read N' (seedR p.1.jr (seedOf p)))
    (sums : ∀ p ∈ D.folds, ∀ N', N'.Sublist T → (ofRows p.1).answers (joinAt D.setting read N' (seedR p.1.jr (seedOf p))) = true) :
    J.R (callF [] "") (.q [popObj T, X]) (popObj (folded D read T)) := by
  refine callF_run hJ few (fun _ _ h => by cases h) fun t ht => ?_
  obtain ⟨p, hp, e⟩ := own t ht
  have one : D.folds.filter (fun p => (seedOf p).ft == cellName [] "" t) = [p] := by
    rw [cellName_bare, e]
    exact filter_one (f := fun p : ARule × Nat => (seedOf p).ft) ord.named hp
  have sub : (under (cellName [] "") T (cellName [] "" t)).Sublist T := List.filter_sublist
  rw [one]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cellName_bare, e]
  refine hJ.said (here _ (fold_item hp) ⟨(seedOf p).ft, fun _ => foldF (D.foldAsked p).setting p.1 (seedOf p), _⟩ (by simp [Item.said]; rfl)) ?_
  show J.R (foldF (D.foldAsked p).setting p.1 (seedOf p)) _ _
  unfold foldF
  rw [fold_same]
  rw [cellName_bare, e] at sub
  refine .comp hJ (joinF_run hJ rd (asks_mem (joins_fold hp)) (rows p hp _ sub)) ?_
  exact hJ.toWay.evals _ (meets_aggF _ _)
    (aggF_correct (ofRows p.1) _ (by simpa [ARule.WF, ofRows] using wf p hp) (sums p hp _ sub))

end

/-- What an aggregate folds of given rows is the same of two lists of the same facts. -/
theorem derive_join {a : ARule} (sym : a.Sym) {A B : List Fact} (same : ∀ f, f ∈ A ↔ f ∈ B) (x : Fact) : x ∈ (ofRows a).derive A ↔ x ∈ (ofRows a).derive B := by
  have sf : Join.saidFirst (ofRows a).jr.legs = (ofRows a).jr.legs := rfl
  refine derive_sym (a := ofRows a) sym (fun f => ?_) x
  rw [mem_derive_fires sf, mem_derive_fires sf]
  simp only [Fires, same]

/-- **What the groups fold to is what the aggregates conclude of them.** -/
theorem mem_folded {D : Source} (ord : D.Ordered) {P T : List Fact} {H : Fact → Prop} {J : Calc} {X : Obj}
    {read : String → Option Nat → List String → List Fact} {asks : List (String × Option Nat)} (rd : Reader J asks X P read) (set : Lits D.setting P)
    (ov : Lists D.lit D.S.lits P H) {x : Fact} :
    x ∈ folded D read T ↔ ∃ t ∈ T, ∃ m, D.app.fold m H t x := by
  have one : ∀ p ∈ D.folds, ∀ N, x ∈ (ofRows p.1).derive (joinAt D.setting read N (seedR p.1.jr (seedOf p))) ↔
      ∃ t ∈ N, FoldsTo D.lit D.S.lits [p] H t x := fun p hp N => by
    exact (derive_join (ord.sym p hp) (fun f => mem_joinAt rd set f) x).trans (mem_foldsTo ov (ord.safe p hp) (ord.first.2 p hp) (ord.sym p hp))
  have at' : ∀ t, (∃ m, D.app.fold m H t x) ↔ ∃ p ∈ D.folds, FoldsTo D.lit D.S.lits [p] H t x := fun t => by
    constructor
    · rintro ⟨m, p, hp, h⟩
      exact ⟨p, (List.mem_filter.mp hp).1, p, List.mem_singleton.mpr rfl, h⟩
    · rintro ⟨p, hp, q, hq, h⟩
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨_, q, List.mem_filter.mpr ⟨hp, beq_self_eq_true _⟩, h⟩
  simp only [at', folded, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨n, hn, p, ⟨hp, e⟩, hx⟩
    obtain ⟨t, ht, f⟩ := (one p hp _).mp hx
    exact ⟨t, (List.mem_filter.mp ht).1, p, hp, f⟩
  · rintro ⟨t, ht, p, hp, f⟩
    obtain ⟨q, hq, e, _⟩ := foldsTo_head _ _ f
    obtain rfl := List.mem_singleton.mp hq
    refine ⟨t.1, ?_, q, ⟨hp, by simp [e, seedOf]⟩, (one q hp _).mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp [cellName_bare]⟩, f⟩⟩
    exact mem_names.mpr ⟨t, ht, cellName_bare t⟩

end Core.Change
