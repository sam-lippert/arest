import LambdaHost.Core.ChangeStore

/-! # The definitions of a fact type, as a compile writes them -/
namespace Core.Change
open Mu Algebra JoinForm
open Reach (Calc Steady)

/-! ## What an item holds of a setting -/

private theorem single_mem {ucs : List (String × Nat)} {k : String} {i : Nat} :
    i ∈ ((byKey (·.1) ucs).map fun _ xs => xs.map (·.2)).getD k [] ↔ (k, i) ∈ ucs := by
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_map]
  have : ((byKey (·.1) ucs)[k]?.map fun xs => xs.map (·.2)).getD [] = ((byKey (·.1) ucs).getD k []).map (·.2) := by
    rw [Std.HashMap.getD_eq_getD_getElem?]; cases (byKey (·.1) ucs)[k]? <;> rfl
  rw [this, byKey_get]
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, ⟨h, rfl⟩, rfl⟩ => h, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩

/-- What an item asks of a setting is what the setting says of the fact types that its parts read. -/
theorem asked_same {E : Setting} {ucs : List (String × Nat)} (hE : E.single = .ofList ucs) {fts : List String} {k : String} (h : k ∈ fts) :
    (∀ i, (E.of ((byKey (·.1) ucs).map fun _ xs => xs.map (·.2)) fts).setting.single.contains (k, i) = E.single.contains (k, i)) ∧
      (E.of ((byKey (·.1) ucs).map fun _ xs => xs.map (·.2)) fts).setting.lits[k]? = E.lits[k]? := by
  have hk : k ∈ (Std.HashSet.ofList fts).toList := by
    rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]; exact h
  constructor
  · intro i
    simp only [Asked.setting, Setting.of, hE, Std.HashSet.contains_ofList]
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_flatMap]
    constructor
    · rintro ⟨k', _, h⟩
      obtain ⟨j, hj, e⟩ := List.mem_map.mp h
      cases e
      exact single_mem.mp hj
    · exact fun h => ⟨k, hk, List.mem_map.mpr ⟨i, single_mem.mpr h, rfl⟩⟩
  · simp only [Asked.setting, Setting.of]
    cases e : E.lits[k]? with
    | none =>
      rw [Std.HashMap.getElem?_ofList_of_contains_eq_false]
      rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]
      intro c
      obtain ⟨⟨k1, v⟩, h1, e1⟩ := List.mem_map.mp c
      obtain ⟨k', _, h2⟩ := List.mem_filterMap.mp h1
      obtain ⟨v', h3, e'⟩ := Option.map_eq_some_iff.mp h2
      cases e'
      cases e1
      rw [e] at h3; cases h3
    | some fs =>
      refine Std.HashMap.getElem?_ofList_of_mem (k := k) (by simp) ?_ (List.mem_filterMap.mpr ⟨k, hk, by rw [e]; rfl⟩)
      have nd := Std.HashSet.distinct_toList (m := Std.HashSet.ofList fts)
      generalize (Std.HashSet.ofList fts).toList = L at nd
      clear hk
      induction L with
      | nil => exact List.Pairwise.nil
      | cons x L ih =>
        obtain ⟨hx, nd⟩ := List.pairwise_cons.mp nd
        rw [List.filterMap_cons]
        split
        · exact ih nd
        · rename_i b hb
          obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hb
          refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih nd⟩
          obtain ⟨z, hz, hy⟩ := List.mem_filterMap.mp hy
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
          exact hx z hz

/-! ## The item of a fact type's definitions -/

/-- The parts under a name. -/
def partsAt {α : Type} (c : String) (ps : List (String × α)) : List α := (ps.filter (·.1 == c)).map (·.2)

/-- The rules with a sentence that conclude what a name's facts are, where the fact type has any. -/
def Source.whysAt (D : Source) (k c : String) : Option (List (Join.JRule × String)) :=
  if (Std.HashSet.ofList (D.wording.map (·.1.head))).contains k then some (partsAt c (D.reasons D.ix)) else none

/-- The fact types that the definitions of a name read. -/
def Source.readsAt (D : Source) (k c : String) : List String :=
  (partsAt c (D.saids D.ix) ++ partsAt c (D.denieds D.ix)).flatMap (·.2.reads) ++ (partsAt c (D.agains D.ix)).flatMap (·.reads) ++
    ((D.whysAt k c).getD []).flatMap fun (r, _) => (heldR r).legs.map (·.ft)

/-- The roles of fact types whose value names one fact. -/
def Source.singles (D : Source) : List (String × Nat) := D.S.ucs.filterMap fun (k, span) => match span with | [i] => some (k, i) | _ => none

/-- What of the setting the definitions of a name ask. -/
def Source.askedAt (D : Source) (k c : String) : Asked :=
  D.setting.of ((byKey (·.1) D.singles).map fun _ xs => xs.map (·.2)) (D.readsAt k c)

/-- The level of a fact type's conclusions, where anything concludes it. -/
def Source.ownAt (D : Source) (k : String) : Option Nat := if (Std.HashSet.ofList (ruleHeads D.S.lv)).contains k then some (D.level k) else none

theorem cell_item {D : Source} {k c : String} (h : (k, c) ∈ D.cells D.ix) :
    Item.cell c k (partsAt c (D.saids D.ix)) (partsAt c (D.denieds D.ix)) (partsAt c (D.agains D.ix)) (D.whysAt k c) (D.ownAt k)
      ((partsAt k D.subjects).eraseDups) (heldAt D.setting k) (D.askedAt k c) ∈ D.items := by
  unfold Source.items
  refine List.mem_append_right _ (List.mem_map.mpr ⟨_, h, ?_⟩)
  simp only [byKey_get]
  rfl

theorem askedAt_same {D : Source} {k c ft : String} (h : ft ∈ D.readsAt k c) :
    (∀ i, (D.askedAt k c).setting.single.contains (ft, i) = D.setting.single.contains (ft, i)) ∧
      (D.askedAt k c).setting.lits[ft]? = D.setting.lits[ft]? := asked_same rfl h

/-- A join of a definition's parts asks the definition's own setting what it would ask the schema's. -/
theorem join_same {D : Source} {k c : String} {q : Join.JRule} (h : ∀ l ∈ q.legs, l.ft ∈ D.readsAt k c) :
    joinF (D.askedAt k c).setting q = joinF D.setting q :=
  joinF_agree (fun l hl => (askedAt_same (h l hl)).1) fun l hl => (askedAt_same (h l hl)).2

/-! ## Which reads of the store they make -/

/-- Every join that a changed fact may wake, and the two of each aggregate's groups. -/
def Source.joins (D : Source) : List Join.JRule :=
  (D.staged.flatMap fun (_, r, _) => (heldR r :: (saidOf r).map (fromLeg r) ++ fromDenied r)) ++
    D.folds.flatMap fun (a, i) => let g := groupRule a i
      [seedR a.jr ⟨g.head, g.out, false⟩, seedR a.jr ⟨a.head, (Reach.grouped a).out, false⟩]

theorem asks_mem {D : Source} {q : Join.JRule} (h : q ∈ D.joins) : ∀ a ∈ joinAsks D.setting q, a ∈ D.asks := by
  intro a ha
  unfold Source.asks
  rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, List.mem_append_left _ h, ha⟩))

theorem asks_held {D : Source} {k : String} (h : k ∈ D.types) : (k, some (heldAt D.setting k + 1)) ∈ D.asks := by
  unfold Source.asks
  rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, h, rfl⟩))

theorem joins_said {D : Source} {s : Nat} {r : Join.JRule} {only : Option Form} (h : (s, r, only) ∈ D.staged) {l : Join.Leg} (hl : l ∈ saidOf r) :
    fromLeg r l ∈ D.joins :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, h, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩))⟩)

theorem joins_denied {D : Source} {s : Nat} {r : Join.JRule} {only : Option Form} (h : (s, r, only) ∈ D.staged)
    (safe : Join.Safe { r with legs := saidOf r }) {l : Join.Leg} (hl : l ∈ negLegs r) : fromStop r l ∈ D.joins := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, h, List.mem_append_right _ ?_⟩)
  rw [fromDenied, ite_eq_left ((Join.safeB_iff _).mpr safe)]
  exact List.mem_map.mpr ⟨l, hl, rfl⟩

/-! ## They stand in the program -/

/-- A program has each definition that a compile writes, as the form that it means (Item.definitions_mean). -/
def Compiled (D : Source) (J : Calc) : Prop :=
  ∀ i ∈ D.items, ∀ d ∈ i.said, J.Std d.name (d.means ())

/-- The name of a fact's definitions is one of a declared fact type's. -/
theorem cell_of {D : Source} {f : Fact} (ht : f.1 ∈ D.types) (hp : Placed D.ix f) : (f.1, cellOf D.ix f) ∈ D.cells D.ix := by
  unfold Source.cells cellOf
  refine List.mem_flatMap.mpr ⟨_, ht, ?_⟩
  cases e : D.ix[f.1]? with
  | none => exact List.mem_singleton.mpr rfl
  | some vs => exact List.mem_map.mpr ⟨_, (hp vs e).2, rfl⟩

theorem stage_parts (c : String) (s : Nat) (ps : List (String × Nat × Part)) :
    ((partsAt c ps).filter (·.1 == s)).map (·.2) = partsAt c (ofStage s ps) := by
  unfold partsAt ofStage
  rw [List.filter_map, List.map_map, List.filter_map, List.map_map, List.filter_filter, List.filter_filter]
  exact congrArg (List.map _) (List.filter_congr fun _ _ => Bool.and_comm _ _)

section
variable {J : Calc} (hJ : Steady J) {D : Source} (here : Compiled D J) {X : Obj} {P : List Fact}
  {read : String → Option Nat → List String → List Fact} (rd : Reader J D.asks X P read)
include hJ here rd

omit here in
/-- **The definitions of a name, asked at a stage of the rules, say what its parts of the stage do.** -/
theorem stage_run {word c : String} {ps : List (String × Nat × Part)} {E : Setting} {s : Nat} {N : List Fact} {gives : Form → List Fact → List Fact}
    (stands : J.Std (word ++ c) ((Made.stagedSaid (word ++ c) E (partsAt c ps)).means ()))
    (joined : ∀ a ∈ partsAt c (ofStage s ps), ∃ q, a = .joins q none ∧ joinF E q = joinF D.setting q ∧
      (∀ x ∈ joinAsks D.setting q, x ∈ D.asks) ∧ FewOf D.setting read N q) :
    J.C (word ++ c) (.q [popObj N, .q [.n s, X]]) (popObj ((partsAt c (ofStage s ps)).flatMap fun a => a.says (joinAt D.setting read) gives N)) := by
  refine hJ.said stands ?_
  have parts := byStage_find (partsAt c ps) s
  rw [stage_parts] at parts
  have := stagesF_run hJ (fun p : Part => p.form E) (fun a => a.says (joinAt D.setting read) gives N) (s := s) (F := popObj N) (X := X)
    (Made.byStage (partsAt c ps)) fun p hp e a ha => by
      have ha : a ∈ partsAt c (ofStage s ps) := by
        rw [← stage_parts]
        simp only [Made.byStage, List.mem_map] at hp
        obtain ⟨n, _, rfl⟩ := hp
        obtain rfl : n = s := e
        exact ha
      obtain ⟨q, rfl, same, asks, few⟩ := joined a ha
      show J.R (joinF E q) _ _
      rw [same]
      exact joinF_run hJ rd asks few
  rw [parts] at this
  exact this

omit here rd in
/-- What the facts' own definitions say of them, as the program asks each by its name. -/
theorem spoken_run {word : String} {parts : List (String × Part)} {M : Obj} {N : List Fact}
    {r : Part → List Fact → List Fact} (few : N.length < 2 ^ 61) (at' : ∀ f ∈ N, Placed D.ix f)
    (say : ∀ f ∈ N, J.C (word ++ cellOf D.ix f) (.q [popObj (under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f)), M])
      (popObj ((partsAt (cellOf D.ix f) parts).flatMap fun a => r a (under (fun f => word ++ cellOf D.ix f) N (word ++ cellOf D.ix f))))) :
    J.R (callF (D.apart.map (·.1)) word) (.q [popObj N, M]) (popObj (spoken (fun f => word ++ cellOf D.ix f) word parts r N)) := by
  have cell : cellName (D.apart.map (·.1)) word = fun f => word ++ cellOf D.ix f := funext fun f => cellName_eq D word f
  have := callF_run hJ (apart := D.apart.map (·.1)) (p := word) (D := N) (M := M)
    (out := fun n => (parts.filter (word ++ ·.1 == n)).flatMap fun a => r a.2 (under (cellName (D.apart.map (·.1)) word) N n)) few
    (fun f hf h => by obtain ⟨vs, e⟩ := ix_apart.mp h; exact (at' f hf vs e).1) (fun f hf => by
      rw [cell]
      have : parts.filter (word ++ ·.1 == word ++ cellOf D.ix f) = parts.filter (·.1 == cellOf D.ix f) :=
        List.filter_congr fun p _ => by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact String.append_right_inj _
      simpa only [this, partsAt, List.flatMap_map] using say f hf)
  rw [cell] at this
  exact this

variable {R : List Join.JRule} {s : Nat} (hs : 4 ≤ s) (stage : ∀ r only, (s, r, only) ∈ D.staged ↔ only = none ∧ r ∈ R)
  {N : List Fact} (fewN : N.length < 2 ^ 61) (typed : ∀ f ∈ N, f.1 ∈ D.types) (at' : ∀ f ∈ N, Placed D.ix f)
  (few : ∀ q ∈ D.joins, ∀ N', N'.Sublist N → FewOf D.setting read N' q) {gives : Form → List Fact → List Fact}
include hs stage fewN typed at' few

/-- **What a write asks of the definitions of the facts lost or gained: what waits for them, at a stage of the rules.** -/
theorem from_run : J.R (callF (D.apart.map (·.1)) "from ") (.q [popObj N, .q [.n s, X]])
    (popObj (spoken (fun f => "from " ++ cellOf D.ix f) "from " (ofStage s (D.saids D.ix)) (fun a N => a.says (joinAt D.setting read) gives N) N)) := by
  refine spoken_run hJ fewN at' fun f hf => ?_
  have cell := cell_of (typed f hf) (at' f hf)
  refine stage_run hJ rd (here _ (cell_item cell) (Made.stagedSaid ("from " ++ cellOf D.ix f) (D.askedAt f.1 (cellOf D.ix f)).setting (partsAt (cellOf D.ix f) (D.saids D.ix))) (by simp [Item.said])) fun a ha => ?_
  obtain ⟨⟨c, a⟩, h, rfl⟩ := List.mem_map.mp ha
  obtain ⟨h, e⟩ := List.mem_filter.mp h
  obtain rfl : c = cellOf D.ix f := by simpa using e
  have inAll : ∃ p ∈ partsAt (cellOf D.ix f) (D.saids D.ix), p.2 = a :=
    ⟨(s, a), List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_ofStage.mp h, by simp⟩, rfl⟩, rfl⟩
  obtain ⟨r, only, st, safe, l, hl, _, _, rfl⟩ := (said_parts hs).mp h
  obtain ⟨rfl, _⟩ := (stage _ _).mp st
  refine ⟨_, rfl, join_same fun l' hl' => ?_, asks_mem (joins_said st hl), few _ (joins_said st hl) _ List.filter_sublist⟩
  obtain ⟨p, hp, e⟩ := inAll
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_append_left _ hp, ?_⟩))
  rw [e]
  exact List.mem_map.mpr ⟨l', hl', rfl⟩

/-- **And what waits for their lack.** -/
theorem against_run : J.R (callF (D.apart.map (·.1)) "against ") (.q [popObj N, .q [.n s, X]])
    (popObj (spoken (fun f => "against " ++ cellOf D.ix f) "against " (ofStage s (D.denieds D.ix)) (fun a N => a.says (joinAt D.setting read) gives N) N)) := by
  refine spoken_run hJ fewN at' fun f hf => ?_
  have cell := cell_of (typed f hf) (at' f hf)
  refine stage_run hJ rd (here _ (cell_item cell) (Made.stagedSaid ("against " ++ cellOf D.ix f) (D.askedAt f.1 (cellOf D.ix f)).setting (partsAt (cellOf D.ix f) (D.denieds D.ix))) (by simp [Item.said])) fun a ha => ?_
  obtain ⟨⟨c, a⟩, h, rfl⟩ := List.mem_map.mp ha
  obtain ⟨h, e⟩ := List.mem_filter.mp h
  obtain rfl : c = cellOf D.ix f := by simpa using e
  have inAll : ∃ p ∈ partsAt (cellOf D.ix f) (D.denieds D.ix), p.2 = a :=
    ⟨(s, a), List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_ofStage.mp h, by simp⟩, rfl⟩, rfl⟩
  obtain ⟨r, only, st, safe, l, hl, _, _, rfl⟩ := (denied_parts hs).mp h
  obtain ⟨rfl, _⟩ := (stage _ _).mp st
  refine ⟨_, rfl, join_same fun l' hl' => ?_, asks_mem (joins_denied st safe hl), few _ (joins_denied st safe hl) _ List.filter_sublist⟩
  obtain ⟨p, hp, e⟩ := inAll
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, List.mem_append_right _ hp, ?_⟩))
  rw [e]
  exact List.mem_map.mpr ⟨l', hl', rfl⟩

end

end Core.Change
