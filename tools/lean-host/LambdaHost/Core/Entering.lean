import LambdaHost.Core.DefaultForms

/-! # What is entered of a derived fact type is a fact type of its own

A semi-derived fact type holds the facts entered of it together with those its rules give (Halpin). So a store that
holds their union alone can't tell, once a rule stops giving a fact, whether anybody entered it. It keeps what was
entered under a name of its own, which no rule derives (entersOf), and the fact type is derived from that and from its
rules (marked). Both are then ordinary fact types of one stratified schema, and what a write, a withdrawal and a
compile are proved to do of any schema they do of this one.

At a key an entered value takes the place of the one a rule gives, and with it withdrawn the rule's is back. A fact
type that depends on itself is no exception: nothing derives what was entered. -/
namespace Core
open Finiteness

/-- Of a list whose images are apart, two members with one image are one. -/
theorem inj_of_nodup {α β : Type} {f : α → β} : ∀ {L : List α}, (L.map f).Nodup → ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b
  | [], _, _, h, _, _, _ => by cases h
  | x :: L, hn, a, ha, b, hb, he => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with rfl | h1 <;> rcases List.mem_cons.mp hb with rfl | h2
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, h2, he.symm⟩) hx
    · exact absurd (List.mem_map.mpr ⟨a, h1, he⟩) hx
    · exact inj_of_nodup hn a h1 b h2 he

/-- Whether no name is said twice, nor is any of those seen before, in one pass. -/
def apartB : Std.HashSet String → List String → Bool
  | _, [] => true
  | seen, x :: xs => !seen.contains x && apartB (seen.insert x) xs

theorem apartB_sound : ∀ (xs : List String) (seen : Std.HashSet String), apartB seen xs = true →
    xs.Nodup ∧ ∀ x ∈ xs, seen.contains x = false
  | [], _, _ => ⟨.nil, nofun⟩
  | x :: xs, seen, h => by
    simp only [apartB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hs⟩ := apartB_sound xs _ h.2
    simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at hs
    refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_, hn⟩, fun y hy => ?_⟩
    · simpa using (hs x hx).1
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact (hs y hy).2

/-- What the proofs ask, decided: the names what is entered is kept under are apart from each other and from every fact
type's, a rule and a place give each role of such a fact type a value, and no aggregate derives one. One pass over the
rules' legs and the places, each name found by its hash. -/
def entersB (S : CSchema) (P : List (String × Nat)) (D : List Dflt) : Bool :=
  let fts := D.map (·.ft)
  let marks := D.map (·.mark)
  let said := Std.HashSet.ofList fts
  let kept := Std.HashSet.ofList marks
  let roles := Std.HashMap.ofList (D.map fun d => (d.ft, d.n))
  decide (D.length < 2 ^ 62) && apartB {} (fts ++ marks) &&
    S.lv.all (fun r => !kept.contains r.head && r.legs.all fun l => !kept.contains l.ft) &&
    S.rules.all (fun r => (roles[r.head]?).all (r.out.length == ·)) &&
    S.aggs.all (fun a => !said.contains a.head) &&
    P.all fun p => !kept.contains p.1 && (roles[p.1]?).all (p.2 == ·)

/-- What entersB decides. -/
structure Enters (S : CSchema) (P : List (String × Nat)) (D : List Dflt) : Prop where
  fresh : Fresh S D
  places : ∀ p ∈ P, ∀ d ∈ D, p.1 ≠ d.mark ∧ (p.1 = d.ft → p.2 = d.n)
  size : D.length < 2 ^ 62

theorem entersB_sound {S : CSchema} {P : List (String × Nat)} {D : List Dflt} (h : entersB S P D = true) :
    Enters S P D := by
  simp only [entersB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and] at h
  obtain ⟨⟨⟨⟨⟨hz, hn⟩, hR⟩, hr⟩, ha⟩, hP⟩ := h
  obtain ⟨n1, n2, a1⟩ := List.nodup_append.mp (apartB_sound _ _ hn).1
  -- what is found by a fact type's name is the number of its roles
  have found : ∀ {k : String} {n : Nat}, ((Std.HashMap.ofList (D.map fun d => (d.ft, d.n)))[k]?).all (n == ·) = true →
      ∀ d ∈ D, k = d.ft → n = d.n := by
    intro k n hk d hd he
    rw [Std.HashMap.getElem?_ofList_of_mem (k := d.ft) (v := d.n) (by simp [he])
      (List.pairwise_map.mpr ((List.pairwise_map.mp n1).imp fun h => by simpa using h))
      (List.mem_map.mpr ⟨d, hd, rfl⟩)] at hk
    simpa using hk
  have m := fun {f : Dflt → String} {d : Dflt} (hd : d ∈ D) => List.mem_map_of_mem (f := f) hd
  exact {
    fresh := {
      once := inj_of_nodup n1
      apart := inj_of_nodup n2
      other := fun d hd d' hd' he => a1 _ (m hd') _ (m hd) he.symm
      free := fun d hd r hr' => ⟨fun he => (hR r hr').1 d hd he.symm, fun l hl he => (hR r hr').2 l hl d hd he.symm⟩
      arity := fun d hd r hr' he => found (hr r hr') d hd he
      rules := fun d hd a ha' he => ha a ha' d hd he.symm }
    places := fun p hp d hd => ⟨fun he => (hP p hp).1 d hd he.symm, found (hP p hp).2 d hd⟩
    size := hz }

/-- The fact types that rules derive and that take input, each with the number of its roles. -/
def enterable (S : CSchema) (P : List (String × Nat)) : List (String × Nat) :=
  (S.rules.map (·.head)).eraseDups.filterMap fun k => P.find? (·.1 == k)

/-- The fact types that rules derive and that take input, but those an aggregate derives and those to skip. Each has
the name that what is entered of it is kept under, and its keys, the uniqueness constraints over fewer than all its
roles. -/
def entersOf (S : CSchema) (P : List (String × Nat)) (skip : List String) : List Dflt :=
  let D := ((enterable S P).filter fun p => !skip.contains p.1 && !S.aggs.any (·.head == p.1)).map fun p =>
    { ft := p.1, mark := "entered " ++ p.1, n := p.2
      keys := (S.ucs.filter fun u => u.1 == p.1 && u.2.length < p.2).map (·.2) }
  if entersB S P D then D else []

theorem entersOf_ok (S : CSchema) (P : List (String × Nat)) (skip : List String) : Enters S P (entersOf S P skip) := by
  simp only [entersOf]
  split
  · exact entersB_sound ‹_›
  · exact ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, fun _ _ => nofun, Nat.two_pow_pos 62⟩

theorem entersOf_placed {S : CSchema} {P : List (String × Nat)} {skip : List String} {d : Dflt}
    (h : d ∈ entersOf S P skip) : (d.ft, d.n) ∈ P := by
  simp only [entersOf] at h
  split at h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp (List.mem_filter.mp hp).1
    exact List.mem_of_find?_eq_some hk
  · cases h

/-- The places of the schema that keeps what is entered. -/
def keptPlaces (D : List Dflt) (P : List (String × Nat)) : List (String × Nat) :=
  P.map fun p => ((mark D (p.1, [])).1, p.2)

/-- The fact types a store holds, each with what it is given: those the readings declare and, for each that keeps what
is entered, the name that is kept under. They come last, so that a table with too many columns gives up theirs first. -/
def keptTypes {α : Type} (D : List Dflt) (fts : List (String × α)) : List (String × α) :=
  fts ++ D.filterMap fun d => (fts.lookup d.ft).map (d.mark, ·)

/-- The uniqueness constraints the store's map groups by: what is entered of a fact type keeps the fact type's. -/
def keptKeys (S : CSchema) (D : List Dflt) : List (String × List Nat) :=
  S.ucs ++ D.flatMap fun d => (S.ucs.filter (·.1 == d.ft)).map fun u => (d.mark, u.2)

theorem yield_shape (D : List Dflt) (r : Join.JRule) : (yield D r).head = r.head ∧ (yield D r).out = r.out := by
  unfold yield
  split <;> exact ⟨rfl, rfl⟩

/-- The rules of such a schema list their said legs first. -/
theorem marked_saidFirst {S : CSchema} {D : List Dflt} (h : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) :
    ∀ r ∈ (marked S D).rules, Join.saidFirst r.legs = r.legs := by
  intro r' hr'
  rcases mem_marked.mp hr' with ⟨r, hr, rfl⟩ | ⟨d, -, rfl⟩
  · unfold yield
    split
    · rename_i d _
      have hn : ∀ l ∈ d.keys.map (holdLeg d r), l.neg = true := by
        intro l hl
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hl
        rfl
      have h1 : (d.keys.map (holdLeg d r)).filter (!·.neg) = [] :=
        List.filter_eq_nil_iff.mpr fun l hl => by simp [hn l hl]
      have h2 : (d.keys.map (holdLeg d r)).filter (·.neg) = d.keys.map (holdLeg d r) :=
        List.filter_eq_self.mpr hn
      have hr := h r hr
      simp only [Join.saidFirst] at hr ⊢
      rw [List.filter_append, List.filter_append, h1, h2, List.append_nil, ← List.append_assoc, hr]
    · exact h r hr
  · exact Join.saidFirst_said fun l hl => by
      simp only [standRule, List.mem_singleton] at hl
      rw [hl]

/-- Where each place holds what the mandatory constraints read, so does each rule of such a schema. -/
theorem marked_wf {S : CSchema} {P : List (String × Nat)} {skip : List String} (hS : WF S) :
    WF (marked S (entersOf S (fitPlaces S P) skip)) := by
  refine ⟨fun r' hr' p hp => ?_, hS.2⟩
  rcases mem_marked.mp hr' with ⟨r, hr, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [(yield_shape _ r).2]
    exact hS.1 r hr p ((yield_shape _ r).1 ▸ hp)
  · have := fitPlaces_hold S P _ (entersOf_placed hd) _ hp rfl
    simpa [standRule] using this

/-- **What was entered is kept.** Over facts E that each fit a place, the schema that keeps what is entered is
stratified; its model holds under the kept names exactly what E enters, so a fact entered stays for as long as nobody
withdraws it, whatever the rules give; and the rest of it is the population of E: each fact entered, and each fact the
rules give where no entered value stands at a key. -/
def EnteredKept (S : CSchema) : Prop :=
  ∀ (P : List (String × Nat)) (skip : List String) (E : List Fact), (∀ f ∈ E, (f.1, f.2.length) ∈ P) →
    let D := entersOf S P skip
    let M := modelSpec (marked S D) (E.map (mark D))
    Stratified (marked S D).lv ∧
    (∀ d ∈ D, ∀ v, (d.mark, v) ∈ M ↔ (d.ft, v) ∈ E) ∧
    Stands S D E (M.filter fun f => !isMark D f.1)

theorem enteredKept {S : CSchema} (hs : Stratified S.lv) : EnteredKept S := by
  intro P skip E hE
  have h := entersOf_ok S P skip
  have he : Entries (entersOf S P skip) E := fun f hf d hd => h.places _ (hE f hf) d hd
  have hst := stratified_marked h.fresh hs
  exact ⟨hst, fun d hd v => mem_marks h.fresh he hst hd, defaultModel_stands h.fresh he hst⟩

end Core
