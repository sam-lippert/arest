import LambdaHost.Core.Serve
import LambdaHost.Core.DefaultExact

namespace Core.Serve
open Verbalization

/-- File mapped roles under their declared players and supertypes when the
store holds the binary instance-of relation. Only independent value types
have identifiers of their own. Role positions are counted from one. -/
def filing (ik : Option String) (fts : List (String × List Words)) (P : List (String × Nat))
    (sps : List (Words × Words)) (valueTypes independent : List Words) : Filing :=
  match ik with
  | some ikk =>
    if P.contains (ikk, 2) then
      fts.filterMap fun x =>
        if x.1 == ikk || !P.any (·.1 == x.1) then none
        else
          let rs := (x.2.mapIdx fun i n => (i, n)).filterMap fun (i, n) =>
            if valueTypes.contains n && !independent.contains n then none
            else some (i + 1, (ancestors sps n).map (" ".intercalate ·))
          if rs.isEmpty then none else some (x.1, rs)
    else []
  | none => []

/-- filing, the fact types with a place asked as a set. -/
def filingFast (ik : Option String) (fts : List (String × List Words)) (P : List (String × Nat))
    (sps : List (Words × Words)) (valueTypes independent : List Words) : Filing :=
  match ik with
  | some ikk =>
    if P.contains (ikk, 2) then
      let placed := Std.HashSet.ofList (P.map (·.1))
      let kept := Std.HashSet.ofList independent
      let values := Std.HashSet.ofList valueTypes
      fts.filterMap fun x =>
        if x.1 == ikk || !placed.contains x.1 then none
        else
          let rs := (x.2.mapIdx fun i n => (i, n)).filterMap fun (i, n) =>
            if values.contains n && !kept.contains n then none
            else some (i + 1, (ancestors sps n).map (" ".intercalate ·))
          if rs.isEmpty then none else some (x.1, rs)
    else []
  | none => []

@[csimp] theorem filing_eq_filingFast : @filing = @filingFast := by
  funext ik fts P sps valueTypes independent
  simp only [filing, filingFast, Std.HashSet.contains_ofList, contains_map]

/-! ### What a store answers

A store keeps a row for the type of each role a thing plays and for each membership a sentence states, and reads what
follows from them. One with a row for each supertype beside these holds the same facts, so a question, a check, a
default and a derived fact get the same from both. -/

/-- One row for each role a thing plays, of the type that plays it, and what
follows from these rows is its instance of every type the role is filed under. -/
theorem follow_heads {ik own : String} {fl : Filing} {up : Membership.Links} (follows : fl.follows up = true)
    (P : List Fact) :
    Same (Membership.follow ik own up (filed own fl.heads P)) (filed ik fl P) := by
  simp only [Filing.follows, List.all_eq_true] at follows
  have found : ∀ k, (fl.heads.lookup k).getD [] = ((fl.lookup k).getD []).map fun (i, ns) => (i, ns.take 1) := by
    intro k
    unfold Filing.heads
    clear follows
    induction fl with
    | nil => rfl
    | cons x fl ih =>
      obtain ⟨k', rs⟩ := x
      simp only [List.map_cons, List.lookup_cons]
      split
      · rfl
      · exact ih
  have typed : ∀ k, ∀ x ∈ (fl.lookup k).getD [], ∃ t, x.2 = t :: Membership.above up t := by
    intro k x hx
    cases h : fl.lookup k with
    | none => simp [h] at hx
    | some rs =>
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp h
      have := follows (k, rs) (e ▸ List.mem_append_right _ (List.mem_cons_self ..)) x (by simpa [h] using hx)
      obtain ⟨i, ns⟩ := x
      cases ns with
      | nil => simp at this
      | cons t us => exact ⟨t, by simpa using this⟩
  have rows : ∀ v t, (own, [v, t]) ∈ filed own fl.heads P ↔
      ∃ f ∈ P, ∃ i, (i, t :: Membership.above up t) ∈ (fl.lookup f.1).getD [] ∧ f.2[i - 1]? = some v := by
    intro v t
    simp only [filed, List.mem_flatMap, found, List.mem_map]
    constructor
    · rintro ⟨f, hf, _, ⟨⟨i, ns⟩, hx, rfl⟩, h⟩
      obtain ⟨t', rfl : ns = _⟩ := typed f.1 _ hx
      cases he : f.2[i - 1]? with
      | none => simp [he] at h
      | some w =>
        simp only [he, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.mem_singleton,
          Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨f, hf, i, hx, he⟩
    · rintro ⟨f, hf, i, hx, he⟩
      exact ⟨f, hf, _, ⟨_, hx, rfl⟩, by simp [he]⟩
  have pairs : ∀ f ∈ sliceOf (filed own fl.heads P) own, f.2.length = 2 := by
    intro f hf
    obtain ⟨g, _, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hf).1
    obtain ⟨⟨i, ns⟩, _, h⟩ := List.mem_flatMap.mp h
    cases he : g.2[i - 1]? with
    | none => simp [he] at h
    | some w =>
      simp only [he] at h
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  have member : ∀ v u, (ik, [v, u]) ∈ filed ik fl P ↔
      ∃ f ∈ P, ∃ x ∈ (fl.lookup f.1).getD [], f.2[x.1 - 1]? = some v ∧ u ∈ x.2 := by
    intro v u
    simp only [filed, List.mem_flatMap]
    refine exists_congr fun f => and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => ?_
    cases he : f.2[x.1 - 1]? with
    | none => simp
    | some w =>
      simp only [List.mem_map, Prod.mk.injEq, List.cons.injEq, and_true, true_and, Option.some.injEq]
      constructor
      · rintro ⟨n, hn, rfl, rfl⟩; exact ⟨rfl, hn⟩
      · rintro ⟨rfl, hn⟩; exact ⟨u, hn, rfl, rfl⟩
  have shape : ∀ {f : Fact}, f ∈ Membership.follow ik own up (filed own fl.heads P) ∨ f ∈ filed ik fl P →
      ∃ v u, f = (ik, [v, u]) := by
    rintro f (h | h)
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        have := pairs g hg
        obtain ⟨k, vs⟩ := g
        match vs, this with
        | [v, u], _ => exact ⟨v, u, rfl⟩
      · obtain ⟨g, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
        exact ⟨_, u, rfl⟩
    · obtain ⟨g, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨i, ns⟩, _, h⟩ := List.mem_flatMap.mp h
      cases he : g.2[i - 1]? with
      | none => simp [he] at h
      | some w =>
        simp only [he] at h
        obtain ⟨n, _, rfl⟩ := List.mem_map.mp h; exact ⟨w, n, rfl⟩
  have same : ∀ v u, (ik, [v, u]) ∈ Membership.follow ik own up (filed own fl.heads P) ↔
      (ik, [v, u]) ∈ filed ik fl P := by
    intro v u
    rw [Membership.mem_follow pairs, member]
    constructor
    · rintro ⟨t, ht, hu⟩
      obtain ⟨f, hf, i, hx, he⟩ := (rows v t).mp ht
      exact ⟨f, hf, _, hx, he, List.mem_cons.mpr hu⟩
    · rintro ⟨f, hf, ⟨i, ns⟩, hx, he, hu⟩
      obtain ⟨t, rfl : ns = _⟩ := typed f.1 _ hx
      exact ⟨t, (rows v t).mpr ⟨f, hf, i, hx, he⟩, List.mem_cons.mp hu⟩
  intro f
  constructor <;> intro h
  · obtain ⟨v, u, rfl⟩ := shape (.inl h); exact (same v u).mp h
  · obtain ⟨v, u, rfl⟩ := shape (.inr h); exact (same v u).mpr h

/-- Leaving the types out of the filing table leaves out their rows, and no other. -/
theorem filed_without (own : String) (fl : Filing) (out : List String) (P : List Fact) :
    filed own (fl.heads.without out) P = (filed own fl.heads P).filter fun f => !f.2[1]?.any out.contains := by
  have found : ∀ k, ((fl.heads.without out).lookup k).getD [] =
      ((fl.heads.lookup k).getD []).filter fun r => !r.2.all out.contains := by
    intro k
    generalize fl.heads = hs
    unfold Filing.without
    induction hs with
    | nil => rfl
    | cons x hs ih =>
      obtain ⟨k', rs⟩ := x
      simp only [List.map_cons, List.lookup_cons]
      split
      · rfl
      · exact ih
  have one : ∀ k, ∀ r ∈ (fl.heads.lookup k).getD [], r.2.length ≤ 1 := by
    intro k r hr
    cases h : fl.heads.lookup k with
    | none => simp [h] at hr
    | some rs =>
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp h
      have hm : (k, rs) ∈ fl.heads := e ▸ List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨⟨k', rs'⟩, _, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [h, Option.getD_some] at hr
      obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
      exact List.length_take_le 1 _
  unfold filed
  rw [List.filter_flatMap]
  refine flatMap_congr_mem _ _ _ fun f _ => ?_
  rw [found, List.filter_flatMap]
  generalize hg : (fl.heads.lookup f.1).getD [] = rs
  have short := hg ▸ one f.1
  clear hg
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ih := ih fun r hr => short r (List.mem_cons_of_mem _ hr)
    have hl := short r (List.mem_cons_self ..)
    obtain ⟨i, ns⟩ := r
    rw [List.filter_cons, List.flatMap_cons, ← ih]
    match ns, hl with
    | [], _ => cases hv : f.2[i - 1]? <;> simp [hv]
    | [n], _ => cases hv : f.2[i - 1]? <;> by_cases hn : n ∈ out <;> simp [hn, hv]

/-- The facts a store holds that has a row for each supertype of a role's type: the facts themselves, the filings of
their players, and the memberships that sentences state. -/
def everyRow (ik : String) (fl : Filing) (stated : List (String × String)) (P : List Fact) : List Fact :=
  P ++ (filed ik fl P ++ stated.map fun s => (ik, [s.1, s.2]))

/-- The memberships a store keeps: one for each role a thing plays, and each that a sentence states. -/
def keptRows (own : String) (fl : Filing) (stated : List (String × String)) (P : List Fact) : List Fact :=
  filed own fl.heads P ++ stated.map fun s => (own, [s.1, s.2])

/-- The facts read of that store: the facts themselves and the memberships that follow. -/
def readRows (ik own : String) (up : Membership.Links) (fl : Filing) (stated : List (String × String))
    (P : List Fact) : List Fact :=
  P ++ Membership.follow ik own up (keptRows own fl stated P)

/-- What is read is what the store with every row holds, and the supertypes of a type that a sentence states. -/
theorem mem_readRows {ik own : String} {up : Membership.Links} {fl : Filing} (follows : fl.follows up = true)
    (stated : List (String × String)) (P : List Fact) (f : Fact) :
    f ∈ readRows ik own up fl stated P ↔ f ∈ everyRow ik fl stated P ∨
      ∃ s ∈ stated, ∃ u ∈ Membership.above up s.2, f = (ik, [s.1, u]) := by
  have split_ : ∀ A B : List Fact, f ∈ Membership.follow ik own up (A ++ B) ↔
      f ∈ Membership.follow ik own up A ∨ f ∈ Membership.follow ik own up B := by
    intro A B
    simp only [Membership.follow, sliceOf, List.filter_append, List.map_append, List.flatMap_append, List.mem_append]
    exact or_or_or_comm
  have told : f ∈ Membership.follow ik own up (stated.map fun s => (own, [s.1, s.2])) ↔
      f ∈ (stated.map fun s => ((ik, [s.1, s.2]) : Fact)) ∨
        ∃ s ∈ stated, ∃ u ∈ Membership.above up s.2, f = (ik, [s.1, u]) := by
    have all : sliceOf (stated.map fun s => ((own, [s.1, s.2]) : Fact)) own =
        stated.map fun s => (own, [s.1, s.2]) := by
      refine List.filter_eq_self.mpr fun g hg => ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
      simp
    simp only [Membership.follow, all, List.mem_append, List.map_map, List.flatMap_map, List.mem_flatMap, List.mem_map,
      Function.comp_apply, List.getD_cons_zero, List.getD_cons_succ]
    exact or_congr Iff.rfl (exists_congr fun s => and_congr_right fun _ => exists_congr fun u =>
      and_congr_right fun _ => eq_comm)
  rw [readRows, everyRow, keptRows, List.mem_append, split_, follow_heads follows P f, told, List.mem_append,
    List.mem_append]
  simp only [or_assoc]

/-- Where the supertypes of what sentences state are held too, both hold the same facts. -/
theorem readRows_same {ik own : String} {up : Membership.Links} {fl : Filing} (follows : fl.follows up = true)
    {stated : List (String × String)} {P : List Fact}
    (closed : ∀ s ∈ stated, ∀ u ∈ Membership.above up s.2, (ik, [s.1, u]) ∈ everyRow ik fl stated P) :
    Same (readRows ik own up fl stated P) (everyRow ik fl stated P) := fun f => by
  rw [mem_readRows follows]
  exact ⟨fun h => h.elim id fun ⟨s, hs, u, hu, e⟩ => e ▸ closed s hs u hu, .inl⟩

/-- The rules are given the facts of a population without the rows kept, which pass beside them (closeF). -/
theorem shownF_correct (A : App) (P : List Fact) :
    evF (shownF A) (popObj P) = some (popObj (P.filter fun f => f.1 != A.kept)) := by
  refine evF_filter_pop fun f => ?_
  simp only [isKeptF, Fact.obj, evF_comp, evF_pair, evF_sel, evF_const, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some, evF_prim, prim_eq]
  by_cases h : f.1 = A.kept <;> simp [h, Obj.beq, tv, bne, prim] <;> rfl

/-- A store that keeps no row for a supertype answers as one that keeps them all. -/
structure SameAnswers (ik own : String) (up : Membership.Links) (fl : Filing) (stated : List (String × String))
    (P : List Fact) : Prop where
  /-- it holds the same facts -/
  facts : Same (readRows ik own up fl stated P) (everyRow ik fl stated P)
  /-- a question, a rule or a test finds the same -/
  question : ∀ q : Join.JRule,
    Same (Join.derive (readRows ik own up fl stated P) q) (Join.derive (everyRow ik fl stated P) q)
  /-- the constraints hold of both or of neither -/
  check : ∀ S : CSchema, validSpec S (readRows ik own up fl stated P) = validSpec S (everyRow ik fl stated P)
  /-- the rules, the counts and the defaults give the same -/
  model : ∀ (S : CSchema) (D : List Dflt), Stratified S.lv → (∀ a ∈ S.aggs, a.Sym) → Fresh S D →
    Entries D (everyRow ik fl stated P) →
    Same (defaultModel S D (readRows ik own up fl stated P)) (defaultModel S D (everyRow ik fl stated P))

theorem sameAnswers {ik own : String} {up : Membership.Links} {fl : Filing} (follows : fl.follows up = true)
    {stated : List (String × String)} {P : List Fact}
    (closed : ∀ s ∈ stated, ∀ u ∈ Membership.above up s.2, (ik, [s.1, u]) ∈ everyRow ik fl stated P) :
    SameAnswers ik own up fl stated P :=
  have same := readRows_same follows closed
  { facts := same
    question := fun q => derive_same same q
    check := fun S => validSpec_same S same
    model := fun _ _ hs hsym hf hP => defaultModel_same hs hsym hf (fun f h => hP f ((same f).mp h)) same }

/-- What is proved of the answers over kept rows: what is read, for any filings under the types above each role's; the
same answers where the supertypes of what sentences state are held; the facts the rules are given; and the rows that the
roles of some types give, had by a table without those types. -/
structure RowsCorrect : Prop where
  read : type_of% @mem_readRows
  same : type_of% @sameAnswers
  shown : type_of% @shownF_correct
  without : type_of% @filed_without

theorem rowsCorrect : RowsCorrect := ⟨@mem_readRows, @sameAnswers, @shownF_correct, @filed_without⟩

end Core.Serve
