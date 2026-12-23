import LambdaHost.Core.ReachReads

/-! # The facts of a subject, read by the roles it plays

What files a subject says its object types, an object type the roles its instances play (Serve.Roles), and a subject's
facts are read at those roles, each bound to it. This is nav(e) of the paper's HATEOAS theorem as a read: a projection
for each declared fact type in which e plays a role, each an equality restriction. A rule files nothing, so a role that
a rule can fill with what no leg reads as an instance of the role's object type is open, and asked of every subject.
What is read is every fact of the model in which the subject plays a role and nothing that does not name it, and how
often the store is asked does not depend on what it holds. -/
namespace Core.Subject
open Mu Algebra Publication Serve Reach Join

/-- The facts of a role, counted from 1, that hold a value there. -/
def rowsAt (role : String → Nat → List String → List (List String)) (e : String) (r : String × Nat) : List Fact :=
  (role r.1 (r.2 - 1) [e]).map (r.1, ·)

/-- The facts that file a subject. -/
def filing (R : Roles) (role : String → Nat → List String → List (List String)) (e : String) : List Fact :=
  ddS (rowsAt role e (R.ik, 1))

/-- The roles the types played by those facts say. -/
def asks (R : Roles) (own : List Fact) : List (String × Nat) :=
  own.flatMap fun f => (R.played.filter (·.1 == f.2.getD 1 "")).map (·.2)

/-- The facts read of a subject. -/
def facts (R : Roles) (role : String → Nat → List String → List (List String)) (e : String) : List Fact :=
  let own := filing R role e
  if own.isEmpty then ddS ((R.values ++ R.opened).flatMap (rowsAt role e))
  else ddS (own ++ ddS ((asks R own ++ R.opened).flatMap (rowsAt role e)))

/-- Every role a subject can be read at has a statement. -/
def readable (R : Roles) (one : List Obj) : Bool :=
  let s := stated one
  phrased one && decide (R.played.length < 2 ^ 62) &&
    ((R.ik, 1) :: (R.played.map (·.2) ++ R.values ++ R.opened)).all fun (k, i) => 0 < i && s.contains (DS.vt (.q [.a k, .n i]))

/-! ## Which facts those are -/

section
variable {R : Roles} {role : String → Nat → List String → List (List String)} {O : Fact → Prop} {e : String}

theorem mem_rowsAt (held : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs) {r : String × Nat}
    {f : Fact} : f ∈ rowsAt role e r ↔ O f ∧ f.1 = r.1 ∧ valueAt? f (some (r.2 - 1)) = e := by
  simp only [rowsAt, List.mem_map, held, List.mem_singleton]
  constructor
  · rintro ⟨vs, ⟨h, h'⟩, rfl⟩; exact ⟨h, rfl, h'⟩
  · obtain ⟨k, vs⟩ := f
    rintro ⟨h, rfl, h'⟩; exact ⟨vs, ⟨h, h'⟩, rfl⟩

/-- **Nothing else is read.** Each fact read of a subject is held, and names the subject at the role it was read by. -/
theorem sound (held : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs) {f : Fact}
    (h : f ∈ facts R role e) : O f ∧ ∃ i, valueAt? f (some i) = e := by
  have at_ : ∀ {r}, f ∈ rowsAt role e r → O f ∧ ∃ i, valueAt? f (some i) = e := fun h =>
    ⟨((mem_rowsAt held).mp h).1, _, ((mem_rowsAt held).mp h).2.2⟩
  simp only [facts] at h
  split at h
  · obtain ⟨r, _, h⟩ := List.mem_flatMap.mp (mem_ddS.mp h)
    exact at_ h
  · rcases List.mem_append.mp (mem_ddS.mp h) with h | h
    · exact at_ (mem_ddS.mp h)
    · obtain ⟨r, _, h⟩ := List.mem_flatMap.mp (mem_ddS.mp h)
      exact at_ h

/-- A fact at a role that a type of the subject plays is among them. -/
theorem played_read {n k : String} {i : Nat} (type : (R.ik, [e, n]) ∈ filing R role e) (plays : (n, k, i) ∈ R.played)
    {f : Fact} (h : f ∈ rowsAt role e (k, i)) : f ∈ facts R role e := by
  have : (filing R role e).isEmpty = false := by cases hf : filing R role e <;> simp_all
  simp only [facts, this, Bool.false_eq_true, ↓reduceIte]
  refine mem_ddS.mpr (List.mem_append_right _ (mem_ddS.mpr (List.mem_flatMap.mpr
    ⟨(k, i), List.mem_append_left _ ?_, h⟩)))
  exact List.mem_flatMap.mpr ⟨_, type, List.mem_map.mpr ⟨(n, k, i), List.mem_filter.mpr ⟨plays, by simp⟩, rfl⟩⟩

/-- A fact at an open role is among them. -/
theorem opened_read {r : String × Nat} (open_ : r ∈ R.opened) {f : Fact} (h : f ∈ rowsAt role e r) :
    f ∈ facts R role e := by
  simp only [facts]
  split
  · exact mem_ddS.mpr (List.mem_flatMap.mpr ⟨r, List.mem_append_right _ open_, h⟩)
  · exact mem_ddS.mpr (List.mem_append_right _ (mem_ddS.mpr (List.mem_flatMap.mpr ⟨r, List.mem_append_right _ open_, h⟩)))

end

/-! ## What files a subject, over the facts the rules conclude -/

theorem index_getD (k : String) : ∀ fl : Filing, fl.index.getD k [] = (fl.lookup k).getD []
  | [] => by simp [Filing.index]
  | (k', rs) :: fl => by
    have ih := index_getD k fl
    simp only [Filing.index, List.foldr_cons, Std.HashMap.getD_insert] at ih ⊢
    rw [List.lookup_cons]
    by_cases h : k' = k
    · subst h; simp
    · rw [ite_eq_right (by simpa using h), ih]
      simp [show (k == k') = false by simpa using Ne.symm h]

section
variable {fl : Filing} {ik : String} {opened : List (String × Nat)}

/-- A fact's subjects are filed: under the role's object type and each supertype of it, or at an open role. -/
def Holds (fl : Filing) (ik : String) (opened : List (String × Nat)) (O : Fact → Prop) (f : Fact) : Prop :=
  ∀ i ns, (i, ns) ∈ (fl.lookup f.1).getD [] → ∀ e, f.2[i - 1]? = some e → (∀ n ∈ ns, O (ik, [e, n])) ∨ (f.1, i) ∈ opened

/-- The types a filing puts above another are supertypes of it. -/
theorem supers_above {up : Membership.Links} (follows : fl.follows up = true) :
    ∀ n, ∀ m ∈ fl.supers.getD n [], m = n ∨ m ∈ Membership.above up n := by
  simp only [Filing.follows, List.all_eq_true] at follows
  have roles : ∀ (rs : List (Nat × List String)), (∀ x ∈ rs, ∃ t, x.2 = t :: Membership.above up t) →
      ∀ M : Std.HashMap String (List String), (∀ n, ∀ m ∈ M.getD n [], m = n ∨ m ∈ Membership.above up n) →
      ∀ n, ∀ m ∈ (rs.foldl (fun M (_, ns) => match ns with | n :: _ => M.insert n ns | [] => M) M).getD n [],
        m = n ∨ m ∈ Membership.above up n := by
    intro rs
    induction rs with
    | nil => exact fun _ _ hM => hM
    | cons x rs ih =>
      intro hr M hM
      obtain ⟨t, ht⟩ := hr x (List.mem_cons_self ..)
      obtain ⟨i, ns⟩ := x
      obtain rfl : ns = _ := ht
      refine ih (fun y hy => hr y (List.mem_cons_of_mem _ hy)) _ fun n m hm => ?_
      rw [Std.HashMap.getD_insert] at hm
      split at hm
      · rename_i h
        obtain rfl : t = n := by simpa using h
        exact List.mem_cons.mp hm
      · exact hM n m hm
  have all : ∀ (l : Filing), (∀ x ∈ l, x ∈ fl) → ∀ M : Std.HashMap String (List String),
      (∀ n, ∀ m ∈ M.getD n [], m = n ∨ m ∈ Membership.above up n) →
      ∀ n, ∀ m ∈ (l.foldl (fun m (_, rs) => rs.foldl (fun m (_, ns) =>
        match ns with | n :: _ => m.insert n ns | [] => m) m) M).getD n [], m = n ∨ m ∈ Membership.above up n := by
    intro l
    induction l with
    | nil => exact fun _ _ hM => hM
    | cons x l ih =>
      intro hl M hM
      refine ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ (roles x.2 (fun y hy => ?_) M hM)
      have := follows x (hl x (List.mem_cons_self ..)) y hy
      obtain ⟨i, ns⟩ := y
      cases ns with
      | nil => simp at this
      | cons t us => exact ⟨t, by simpa using this⟩
  exact all fl (fun _ h => h) {} (by simp)

/-- What a rule concludes over facts whose subjects are filed has its subjects filed. -/
theorem holds_rule {O : Fact → Prop} (up : ∀ e n, O (ik, [e, n]) → ∀ m ∈ fl.supers.getD n [], O (ik, [e, m]))
    {r : JRule} (settled : ∀ x ∈ Filing.opens fl.index fl.supers ik opened r, x ∈ opened) {σ : Nat → String}
    (live : Live σ r.legs fun f => O f ∧ Holds fl ik opened O f) : Holds fl ik opened O (says r σ) := by
  intro i ns hr e he
  by_cases hs : Filing.says fl.index fl.supers ik opened r i ns = true
  · refine .inl fun n hn => ?_
    simp only [says, List.getElem?_map, Option.map_eq_some_iff] at he
    obtain ⟨a, ha, rfl⟩ := he
    simp only [Filing.says, ha] at hs
    cases a with
    | val c => simp at hs
    | var v =>
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
      obtain ⟨l, hl, hneg, hs⟩ := hs
      obtain ⟨hO, hH⟩ := live l hl hneg
      rcases hs with ⟨⟨p, ms⟩, hp, ⟨harg, hsub⟩, hclosed⟩ | ⟨⟨hik, hv⟩, hs⟩
      · rw [index_getD] at hp
        have := hH p ms hp (σ v) (by simp [rowOf, harg, Join.ev])
        rcases this with h | h
        · exact h n (List.contains_iff_mem.mp (List.all_eq_true.mp hsub n hn))
        · have : opened.contains (l.ft, p) = true := List.contains_iff_mem.mpr h
          rw [this] at hclosed; cases hclosed
      · split at hs
        · rename_i a t hargs
          rw [hargs] at hv
          obtain rfl : a = .var v := by simpa using hv
          have : O (ik, [σ v, t]) := by simpa [rowOf, hargs, hik, Join.ev] using hO
          exact up _ _ this n (List.contains_iff_mem.mp (List.all_eq_true.mp hs n hn))
        · cases hs
  · refine .inr (settled _ (List.mem_filterMap.mpr ⟨(i, ns), ?_, by simp [says, hs]⟩))
    rw [index_getD]; exact hr

/-! ### Closing keeps it -/

private theorem close_holds {O : Fact → Prop} {p : Fact → Prop} (R : List JRule)
    (step : ∀ C : List Fact, (∀ x ∈ C, O x ∧ p x) → ∀ r ∈ R, ∀ x ∈ derive C r, p x) :
    ∀ k s, (∀ x ∈ closeN R k s, O x) → (∀ x ∈ s, p x) → ∀ x ∈ closeN R k s, p x
  | 0, _, _, h => h
  | k + 1, s, hO, h => by
    unfold closeN at hO ⊢
    split
    · exact h
    · rename_i hn
      rw [ite_eq_right hn] at hO
      refine close_holds R step k _ hO fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
        exact step s (fun y hy => ⟨hO y (sub_closeN R k _ y (List.mem_append_left _ hy)), h y hy⟩) r hr x hx

/-- A property of facts that each rule and each aggregate keeps is had by the whole model where the facts entered have
it. A rule may use that what it reads is of the model. -/
theorem model_holds {O : Fact → Prop} {p : Fact → Prop} {S : CSchema}
    (step : ∀ C : List Fact, (∀ x ∈ C, O x ∧ p x) → ∀ r ∈ S.rules, ∀ x ∈ derive C r, p x)
    (fold : ∀ C : List Fact, (∀ x ∈ C, O x ∧ p x) → ∀ a ∈ S.aggs, ∀ x ∈ a.derive C, p x) {P : List Fact}
    (all : ∀ x ∈ modelSpec S P, O x) (base : ∀ x ∈ P, p x) : ∀ x ∈ modelSpec S P, p x := by
  have go : ∀ (ps : List (List JRule × List Agg.ARule)), (∀ q ∈ ps, (∀ r ∈ q.1, r ∈ S.rules) ∧ ∀ a ∈ q.2, a ∈ S.aggs) →
      ∀ s, (∀ x ∈ closeStrataA ps s, O x) → (∀ x ∈ s, p x) → ∀ x ∈ closeStrataA ps s, p x := by
    intro ps
    induction ps with
    | nil => exact fun _ _ _ h => h
    | cons q ps ih =>
      obtain ⟨Rk, Ak⟩ := q
      intro hq s hO h
      have after : ∀ x ∈ closeSpec Rk (aggStep Ak s), O x := fun x hx => hO x (sub_closeStrataA ps _ x hx)
      have folded : ∀ x ∈ aggStep Ak s, O x := fun x hx => after x (sub_closeN Rk _ _ x hx)
      refine ih (fun q h => hq q (List.mem_cons_of_mem _ h)) _ hO ?_
      refine close_holds Rk (fun C hC r hr => step C hC r ((hq _ (List.mem_cons_self ..)).1 r hr)) _ _ after fun x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
        exact fold s (fun y hy => ⟨folded y (List.mem_append_left _ hy), h y hy⟩) a
          ((hq _ (List.mem_cons_self ..)).2 a ha) x hx
  refine go (strataA S) (fun q hq => ?_) P all base
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨fun r h => (List.mem_filter.mp h).1, fun a h => (List.mem_filter.mp h).1⟩

/-- **Whatever a rule concludes of a subject is filed, or at an open role.** The store holds the model of what is
entered, each fact under its own fact type's name; what is entered is filed; the memberships it answers are those that
follow from the ones it keeps, by the links that give each role's supertypes; and every role a rule can fill otherwise is
open. -/
theorem model_filed {S : CSchema} {D : List Dflt} (settled : fl.settled ik (plainRules S D) opened = true)
    {O : Fact → Prop} {P : List Fact} (stored : ∀ f ∈ modelSpec (marked S D) P, O (plain D f))
    {up : Membership.Links} (whole : up.whole = true) (follows : fl.follows up = true) {kept : String → String → Prop}
    (answered : ∀ e n, O (ik, [e, n]) ↔ ∃ t, kept e t ∧ (n = t ∨ n ∈ Membership.above up t))
    (entered : ∀ f ∈ P, Holds fl ik opened O (plain D f)) :
    ∀ f ∈ modelSpec (marked S D) P, Holds fl ik opened O (plain D f) := by
  have closed : ∀ e n, O (ik, [e, n]) → ∀ m ∈ fl.supers.getD n [], O (ik, [e, m]) := by
    intro e n hn m hm
    rcases supers_above follows n m hm with rfl | hm
    · exact hn
    · obtain ⟨t, ht, h⟩ := (answered e n).mp hn
      refine (answered e m).mpr ⟨t, ht, ?_⟩
      rcases h with rfl | h
      · exact .inr hm
      · exact Membership.mem_above whole h hm
  simp only [Filing.settled, List.all_eq_true] at settled
  have rule : ∀ r ∈ (marked S D).rules ++ S.aggs.map grouped, ∀ σ : Nat → String,
      Live σ r.legs (fun f => O (plain D f) ∧ Holds fl ik opened O (plain D f)) →
      Holds fl ik opened O (plain D (says r σ)) := by
    intro r hr σ live
    refine holds_rule (r := { unmarked D r with head := unmark D r.head }) closed
      (fun x hx => List.contains_iff_mem.mp (settled _ (List.mem_map_of_mem hr) x hx)) ?_
    intro l hl hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact live m hm hn
  refine model_holds (O := fun f => O (plain D f)) ?_ ?_ stored entered
  · intro C hC r hr x hx
    obtain ⟨σ, rfl, live, _⟩ := Reach.derived hx
    exact rule r (List.mem_append_left _ hr) σ fun l hl hn => hC _ (live l hl hn)
  · intro C hC a ha x hx
    obtain ⟨σ, he, live⟩ := aggregated hx
    rw [he]
    exact rule (grouped a) (List.mem_append_right _ (List.mem_map_of_mem ha)) σ fun l hl hn => hC _ (live l hl hn)

end

/-! ## Every fact of a subject is read -/

section
variable {ik : String} {fts : List (String × List String)} {fl : Filing} {names : List String}
  {opened : List (String × Nat)} {role : String → Nat → List String → List (List String)} {O : Fact → Prop} {e : String}

private theorem mem_of_lookup {β : Type} {k : String} {v : β} : ∀ {l : List (String × β)}, l.lookup k = some v → (k, v) ∈ l
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      obtain rfl := eq_of_beq he
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- **Every fact in which a subject plays a role is read.** -/
theorem complete (held : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs)
    {f : Fact} (hf : O f) (filed : Holds fl ik opened O f) {i : Nat} {n : String} {ns : List String}
    (hr : (i, n :: ns) ∈ (fl.lookup f.1).getD []) (he : f.2[i - 1]? = some e) :
    f ∈ facts (rolesIn ik fts fl names opened) role e := by
  have at_ : f ∈ rowsAt role e (f.1, i) := (mem_rowsAt held).mpr ⟨hf, rfl, by simp [valueAt?, he]⟩
  rcases filed i _ hr e he with own | open_
  · have own : (ik, [e, n]) ∈ filing (rolesIn ik fts fl names opened) role e :=
      mem_ddS.mpr ((mem_rowsAt held).mpr ⟨own n (List.mem_cons_self ..), rfl, rfl⟩)
    refine played_read own (k := f.1) (i := i) ?_ at_
    cases hl : fl.lookup f.1 with
    | none => simp [hl] at hr
    | some rs =>
      rw [hl, Option.getD_some] at hr
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(f.1, rs), mem_of_lookup hl,
        List.mem_filterMap.mpr ⟨(i, n :: ns), hr, rfl⟩⟩)
  · exact opened_read open_ at_

/-- What is filed under a type is read of the type, by the name of the type of the object types. -/
theorem complete_type (held : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs)
    {a t : String} {more : List String} (declared : fts.lookup ik = some (a :: t :: more)) (own : O (ik, [e, t]))
    {x : String} (hf : O (ik, [x, e])) : (ik, [x, e]) ∈ facts (rolesIn ik fts fl names opened) role e := by
  have own : (ik, [e, t]) ∈ filing (rolesIn ik fts fl names opened) role e :=
    mem_ddS.mpr ((mem_rowsAt held).mpr ⟨own, rfl, rfl⟩)
  refine played_read own (k := ik) (i := 2) ?_ ((mem_rowsAt held).mpr ⟨hf, rfl, rfl⟩)
  exact List.mem_append_right _ (by simp [declared])

/-- **A value is read at each role a value plays.** What nothing files is no entity, so each fact that names it is
read. -/
theorem complete_value (held : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs)
    (typed : ∀ k rs, fl.lookup k = some rs → ∀ r ∈ rs, r.2 ≠ [])
    (value : ∀ vs, valueAt? (ik, vs) (some 0) = e → ¬O (ik, vs)) {f : Fact} (hf : O f)
    (filed : Holds fl ik opened O f) {ts : List String} (hk : (f.1, ts) ∈ fts)
    (wide : f.2.length = ts.length) (named : f.1 ∈ names) (entered : f.1 ≠ ik) {j : Nat} (he : f.2[j]? = some e) :
    f ∈ facts (rolesIn ik fts fl names opened) role e := by
  have at_ : f ∈ rowsAt role e (f.1, j + 1) := (mem_rowsAt held).mpr ⟨hf, rfl, by simp [valueAt?, he]⟩
  have none : filing (rolesIn ik fts fl names opened) role e = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun g hg => ?_
    obtain ⟨hO, hk, hv⟩ := (mem_rowsAt held).mp (mem_ddS.mp hg)
    obtain ⟨k, vs⟩ := g
    obtain rfl : k = ik := hk
    exact value vs hv hO
  by_cases h : ((fl.lookup f.1).getD []).any (·.1 == j + 1) = true
  · obtain ⟨⟨i, ns⟩, hr, hi⟩ := List.any_eq_true.mp h
    obtain rfl : i = j + 1 := eq_of_beq hi
    rcases filed _ _ hr e (by simpa using he) with own | open_
    · cases hl : fl.lookup f.1 with
      | none => simp [hl] at hr
      | some rs =>
        rw [hl, Option.getD_some] at hr
        cases ns with
        | nil => exact absurd rfl (typed _ _ hl _ hr)
        | cons n ns => exact absurd (own n (List.mem_cons_self ..)) (value [e, n] rfl)
    · exact opened_read open_ at_
  · simp only [facts, none, List.isEmpty_nil, ↓reduceIte]
    refine mem_ddS.mpr (List.mem_flatMap.mpr ⟨(f.1, j + 1), List.mem_append_left _ ?_, at_⟩)
    have hj : j < ts.length := wide ▸ (List.getElem?_eq_some_iff.mp he).1
    refine List.mem_flatMap.mpr ⟨(f.1, ts), List.mem_filter.mpr ⟨hk, by simp [named, entered]⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨j + 1, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
    rw [index_getD, ite_eq_right h]

end

/-! ## How often the store is asked -/

private theorem picked_le {β : Type} (L : List (String × β)) : ∀ ns : List String, ns.Nodup →
    (ns.map fun n => (L.filter (·.1 == n)).length).sum ≤ L.length := by
  induction L with
  | nil => intro ns _; induction ns <;> simp_all
  | cons x L ih =>
    intro ns hn
    have one : ∀ ns : List String, ns.Nodup →
        (ns.map fun n => ((x :: L).filter (·.1 == n)).length).sum ≤ (ns.map fun n => (L.filter (·.1 == n)).length).sum + 1 ∧
          (x.1 ∉ ns → (ns.map fun n => ((x :: L).filter (·.1 == n)).length).sum =
            (ns.map fun n => (L.filter (·.1 == n)).length).sum) := by
      intro ns
      induction ns with
      | nil => intro _; simp
      | cons n ns ih =>
        intro h
        obtain ⟨hx, h⟩ := List.nodup_cons.mp h
        obtain ⟨le, eq⟩ := ih h
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hn : x.1 = n
        · subst hn
          have := eq hx
          simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or, not_true_eq_false,
            false_implies, and_true]
          simp only [List.filter_cons] at this ⊢
          omega
        · simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
          simp only [List.filter_cons] at le eq ⊢
          exact ⟨by omega, fun h => by have := eq h.2; omega⟩
    have := (one ns hn).1
    have := ih ns hn
    simp only [List.length_cons]
    omega

/-- **What is asked does not grow with the store.** The facts of a subject are read by at most one statement for what
files it, one for each role its types play and one for each open role. -/
theorem asks_le (R : Roles) {own : List Fact} (once : (own.map fun f => f.2.getD 1 "").Nodup) :
    (asks R own ++ R.opened).length ≤ R.played.length + R.opened.length := by
  have := picked_le R.played _ once
  simpa [asks, List.length_flatMap, List.map_map, Function.comp_def] using this

/-! ## The program that reads them -/

section
variable {defs : Defs} {reg : Reg} {one many whole : List Obj} {quote : String → String} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}

/-- A role's key, and a role with the value it is read at. -/
def roleO (r : String × Nat) : Obj := .q [.a r.1, .n r.2]
def probeO (e : String) (r : String × Nat) : Obj := .q [roleO r, .a e]

variable (hd : CoreDefs defs) (hq : DedupSpec defs reg)
include hd hq

/-- The reader of roles answers the facts of each role asked, each once. -/
theorem readRolesF_all (h : Answered defs reg one many whole quote db w O role all) (fit : Phrased one) (e : String)
    (rs : List (String × Nat)) (stated : ∀ r ∈ rs, 0 < r.2 ∧ (statement one (roleO r)).isSome)
    (small : (rs.flatMap (rowsAt role e)).length < 2 ^ 62) :
    Ans defs reg (.prim "app:roles") (.q [db, .q (rs.map (probeO e))]) (popObj (ddS (rs.flatMap (rowsAt role e)))) := by
  refine .named rfl h.roles ?_
  let ix := Sql.keyed one
  have facts : ∀ r ∈ rs, Ans defs reg (.comp (.alpha (.prim "apndl")) (.comp (.prim "distl")
      (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 2))) (.comp (.prim "sqlite:query") (listF [.sel 1,
        .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.sel 2)) (.const ix)))),
        listF [.comp (.sel 2) (.sel 2)]]))))) (.q [db, probeO e r]) (popObj (rowsAt role e r)) := by
    rintro ⟨k, n⟩ hr
    obtain ⟨hn, hs⟩ := stated _ hr
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp only at hn; omega⟩
    obtain ⟨sql, hs⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨⟨k', rest, more, found⟩, _⟩ := statement_found fit hs
    let X := Obj.q [db, probeO e (k, j + 1)]
    have at_ : Ans defs reg (.prim "theta:at_key") (.q [roleO (k, j + 1), ix]) (.q (.q (k' :: .a sql :: rest) :: more)) :=
      .pure hd rfl (by rw [evF_prim, JoinForm.prim_atKey]; exact found)
    have sel : Ans defs reg (.comp (.sel 2) (.comp (.sel 1) (.comp (.prim "theta:at_key")
        (.pair (.comp (.sel 1) (.sel 2)) (.const ix))))) X (.a sql) :=
      .comp hd (.comp hd (.comp hd (.pure hd rfl rfl) at_) (.pure (v := .q (k' :: .a sql :: rest)) hd rfl rfl))
        (.pure hd rfl rfl)
    have asked := Ans.comp hd (.cons hd (.pure (f := .sel 1) (x := X) hd rfl rfl) (.cons hd sel (.cons hd
      (.cons hd (.pure (f := .comp (.sel 2) (.sel 2)) hd rfl rfl) (.nil hd)) (.nil hd)))) (h.byOne _ _ _ hs e)
    exact Reach.tagged (defs := defs) (reg := reg) hd (.pair hd (.pure (f := .comp (.sel 1) (.comp (.sel 1) (.sel 2))) (v := .a k) hd rfl rfl) asked)
  have each := Ans.each (enc := fun r => .q [db, probeO e r]) (out := fun r => popObj (rowsAt role e r)) hd facts
  have probes : evF (.prim "distl") (.q [db, .q (rs.map (probeO e))]) = some (.q (rs.map fun r => .q [db, probeO e r])) := by
    rw [evF_prim, prim_distl, List.map_map]; rfl
  have joined : evF (.prim "concat") (.q (rs.map fun r => popObj (rowsAt role e r))) =
      some (popObj (rs.flatMap (rowsAt role e))) := by
    rw [evF_prim, show (rs.map fun r => popObj (rowsAt role e r)) = (rs.map fun r => (rowsAt role e r).map Fact.obj).map .q
      by rw [List.map_map]; rfl, prim_concat, popObj, List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  have : popObj (ddS (rs.flatMap (rowsAt role e))) = .q (dedupL ((rs.flatMap (rowsAt role e)).map Fact.obj)) := by
    rw [dedupL_emb fun _ _ => obj_inj]; rfl
  rw [this]
  exact .dedup hd hq (.comp hd (.comp hd (.pure hd rfl probes) each) (.pure hd rfl joined)) (by simpa using small)

/-- **What a subject's reader answers** are its facts, wherever its roles have their statements. -/
theorem subjectF_run (h : Answered defs reg one many whole quote db w O role all) {R : Roles}
    (ready : readable R one = true) (pairs : w R.ik = some 2) (e : String)
    (small : ((R.values ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62 ∧
      (filing R role e ++ (asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62) :
    Ans defs reg (subjectF R) (.q [db, .a e]) (popObj (facts R role e)) := by
  simp only [readable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ready
  obtain ⟨⟨fit, few⟩, ready⟩ := ready
  have fit : Phrased one := phrased_fits fit
  have ready : ∀ r ∈ (R.ik, 1) :: (R.played.map (·.2) ++ R.values ++ R.opened), 0 < r.2 ∧ (statement one (roleO r)).isSome :=
    fun r hr => ⟨(ready r hr).1, stated_statement fit (ready r hr).2⟩
  -- the roles beside the value, as they are asked
  have probe : ∀ {f : Form} {x : Obj} {rs : List (String × Nat)}, Ans defs reg (.sel 1) x db → Ans defs reg (.sel 2) x (.a e) →
      Ans defs reg f x (.q (rs.map roleO)) → (∀ r ∈ rs, 0 < r.2 ∧ (statement one (roleO r)).isSome) →
      (rs.flatMap (rowsAt role e)).length < 2 ^ 62 →
      Ans defs reg (.comp (.prim "app:roles") (.pair (.sel 1) (.comp (.prim "distr") (.pair f (.sel 2))))) x
        (popObj (ddS (rs.flatMap (rowsAt role e)))) := by
    intro f x rs h1 h2 hf hs small
    refine .comp hd (.pair hd h1 (.comp hd (.pair hd hf h2) (.pure hd rfl ?_))) (readRolesF_all hd hq h fit e rs hs small)
    rw [evF_prim, prim_distr, List.map_map]; rfl
  have own : filing R role e = ddS ([(R.ik, 1)].flatMap (rowsAt role e)) := by simp [filing]
  have two : ∀ f ∈ filing R role e, ∃ a n, f = (R.ik, [a, n]) := by
    intro f hf
    obtain ⟨hO, hk, _⟩ := (mem_rowsAt h.heldAt).mp (mem_ddS.mp hf)
    obtain ⟨k, vs⟩ := f
    obtain rfl : k = R.ik := hk
    have := (h.wide _ _ hO).symm.trans pairs
    match vs, this with
    | [a, n], _ => exact ⟨a, n, rfl⟩
  let X := Obj.q [db, .a e]
  let Y := Obj.q [db, .a e, popObj (filing R role e)]
  have first : Ans defs reg (listF [.sel 1, .sel 2, .comp (.prim "app:roles") (.pair (.sel 1) (.comp (.prim "distr")
      (.pair (.const (.q [.q [.a R.ik, .n 1]])) (.sel 2))))]) X Y := by
    refine .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd ?_ (.nil hd)))
    rw [own]
    refine probe (.pure hd rfl rfl) (.pure hd rfl rfl) (rs := [(R.ik, 1)]) (.const hd)
      (fun r hr => ready r (by simp_all)) ?_
    simpa [rowsAt] using h.fewAt R.ik 0 [e]
  refine .comp hd first (.cond (b := (filing R role e).isEmpty) hd (.pure hd rfl ?_) (fun he => ?_) fun he => ?_)
  · simp [evF_comp, evF_sel, evF_prim, Y, popObj, prim_null]
  · simp only [facts, he, ↓reduceIte]
    exact probe (.pure hd rfl rfl) (.pure hd rfl rfl) (.const hd) (fun r hr => ready r (by
      rw [List.append_assoc]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hr))) small.1
  · simp only [facts, he, Bool.false_eq_true, ↓reduceIte]
    have types : ∀ f ∈ filing R role e, Ans defs reg (.comp (.prim "theta:at_key") (.pair (.sel 3)
        (.const (Sql.keyed (R.played.map fun (n, k, i) => .q [.a n, .q [.a k, .n i]]))))) f.obj
        (.q ((R.played.filter (·.1 == f.2.getD 1 "")).map fun p => .q [.a p.1, roleO p.2])) := by
      intro f hf
      obtain ⟨a, n, rfl⟩ := two f hf
      refine .comp hd (.pure (v := .q [.a n, _]) hd rfl rfl) (.pure hd rfl ?_)
      rw [evF_prim]
      exact keyed_find R.played (fun p => .a p.1) (fun p => [roleO p.2]) few (.a n)
    have roles : Ans defs reg (.comp (.alpha (.sel 2)) (.comp (.prim "concat") (.comp (.alpha
        (.comp (.prim "theta:at_key") (.pair (.sel 3)
          (.const (Sql.keyed (R.played.map fun (n, k, i) => .q [.a n, .q [.a k, .n i]])))))) (.sel 3)))) Y
        (.q ((asks R (filing R role e)).map roleO)) := by
      refine .comp hd (.comp hd (.comp hd (.pure (v := popObj (filing R role e)) hd rfl rfl) (Ans.each hd types))
        (.pure (v := .q ((filing R role e).flatMap fun f => (R.played.filter (·.1 == f.2.getD 1 "")).map fun p =>
          .q [.a p.1, roleO p.2])) hd rfl ?_)) (.pure hd rfl ?_)
      · rw [evF_prim, ← Function.comp_def (g := fun f : Fact => (R.played.filter (·.1 == f.2.getD 1 "")).map fun p =>
          Obj.q [.a p.1, roleO p.2]) (f := Obj.q), ← List.map_map, prim_concat, List.flatMap_def]
      · rw [show ((filing R role e).flatMap fun f => (R.played.filter (·.1 == f.2.getD 1 "")).map fun p =>
          Obj.q [.a p.1, roleO p.2]) = ((filing R role e).flatMap fun f => R.played.filter (·.1 == f.2.getD 1 "")).map
            fun p => Obj.q [.a p.1, roleO p.2] by rw [List.map_flatMap]]
        rw [each_ev (out := fun p => roleO p.2) fun _ _ => rfl]
        simp [asks, List.map_flatMap, List.map_map, Function.comp_def]
    have also : Ans defs reg (.comp (.prim "concat") (.pair _ (.const (.q (R.opened.map fun (k, i) => .q [.a k, .n i]))))) Y
        (.q ((asks R (filing R role e) ++ R.opened).map roleO)) :=
      .comp hd (.pair hd roles (.const hd)) (.pure hd rfl (by
        rw [evF_prim, show ∀ a b : List Obj, Obj.q [.q a, .q b] = .q ([a, b].map .q) from fun _ _ => rfl, prim_concat]
        simp [roleO]))
    have asked := probe (.pure (v := db) (x := Y) hd rfl rfl) (.pure hd rfl rfl) also (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨f, _, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact ready _ (by simp only [List.mem_cons, List.mem_append, List.mem_map]
                          exact .inr (.inl (.inl ⟨p, (List.mem_filter.mp hp).1, rfl⟩)))
      · exact ready r (by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr hr)))
      (by have := small.2; rw [List.length_append] at this; omega)
    have both : Ans defs reg (.comp (.prim "concat") (.pair (.sel 3) _)) Y (popObj (filing R role e ++
        ddS ((asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e)))) :=
      .comp hd (.pair hd (.pure (v := popObj (filing R role e)) hd rfl rfl) asked) (.pure hd rfl (by
        rw [evF_prim]
        simp only [popObj]
        rw [show ∀ a b : List Obj, Obj.q [.q a, .q b] = .q ([a, b].map .q) from fun _ _ => rfl, prim_concat]
        simp))
    have : popObj (ddS (filing R role e ++ ddS ((asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e)))) =
        .q (dedupL ((filing R role e ++ ddS ((asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e))).map Fact.obj)) := by
      rw [dedupL_emb fun _ _ => obj_inj]; rfl
    rw [this]
    refine .dedup hd hq both ?_
    have := small.2
    have := length_ddS_le ((asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e))
    simp only [List.length_append, List.length_map] at *
    omega

/-- The reader of one role's facts for a value answers the rows of those that hold it. -/
theorem whereF_run (h : Answered defs reg one many whole quote db w O role all) (fit : Phrased one) {held : List String}
    {n : String} (known : held.contains n = true) {j : Nat} (stated : (statement one (roleO (n, j + 1))).isSome) (v : String) :
    Ans defs reg (whereF held n (j + 1)) (.q [db, .a v]) (.q ((ddS (rowsAt role v (n, j + 1))).map fun f => row f.2)) := by
  simp only [whereF, known, ↓reduceIte]
  have few : (role n j [v]).length < 2 ^ 62 := h.fewAt n j [v]
  have run := readRolesF_all hd hq h fit v [(n, j + 1)] (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos j, stated⟩) (by simpa [rowsAt] using few)
  rw [List.flatMap_singleton] at run
  exact .comp hd (.comp hd (.pure (v := .q [db, .q [probeO v (n, j + 1)]]) hd rfl rfl) run)
    (.pure hd rfl (each_ev fun f _ => rfl))

end

/-! ## The constraints asked about a subject -/

/-- The name a join's rows are under changes none of them. -/
theorem derive_named {P : List Fact} {r : JRule} {said denied : List Leg} (first : SaidFirst r said denied) (k : String)
    (vs : List String) : (r.head, vs) ∈ derive P r ↔ (k, vs) ∈ derive P { r with head := k } := by
  have first' : SaidFirst { r with head := k } said denied := first
  rw [mem_derive_saidFirst first, mem_derive_saidFirst first']
  simp only [Prod.mk.injEq, true_and]

/-- **A constraint asked about a subject answers as it does over the store.** E are the marks, which say the subject
stands at a role, N what the store holds, with the facts the schema states, and Z any slice of these that holds the
marks and what the plan reads from them. Over Z the join asked at a role gives exactly the rows the constraint's join
gives over the store that hold a marked value at the role: a violation about the subject is found, and none is said that
the store does not have. -/
theorem about_rows {p : Plan} {T : Values} {O : Fact → Prop} {E N Z : List Fact} {e : Reach.Schema} {rules : List JRule}
    (closed : Closed p T O (· ∈ E)) (ok : Checked p e rules) (tabled : ∀ f, O f → e.tables.contains f.1 = true)
    (changed : ∀ f ∈ E, f.1 ∈ p.changes) (held : ∀ f ∈ N, O f ∨ e.literal.contains f.1 = true)
    (slice : ∀ f ∈ Z, f ∈ N ∨ f ∈ E) (marks : ∀ f ∈ E, f ∈ Z) (loaded : ∀ f, Read p T O f → f ∈ Z)
    (stated : ∀ f ∈ N, e.literal.contains f.1 = true → f ∈ Z) {h : String} {q : Nat} {r : JRule} {said denied : List Leg}
    (first : SaidFirst r said denied) (hr : demand h (some q) r.out r ∈ rules) (fresh : ∀ f ∈ N, ∀ g ∈ E, f.1 ≠ g.1)
    (named : ∀ f ∈ N, f.1 ≠ asked h) (apart : ∀ l ∈ r.legs, ∀ g ∈ E, g.1 ≠ l.ft) (f : Fact) :
    f ∈ derive Z (demand h (some q) r.out r) ↔ f ∈ derive N r ∧ (asked h, [valueAt? f (some q)]) ∈ E := by
  have covers : ∀ f ∈ E, Covered p T f := fun f hf => ⟨changed f hf, fun es hs x hx => closed.seeds f hf es hs x hx⟩
  let A : Fact → Prop := fun f => O f ∨ Covered p T f ∨ e.literal.contains f.1 = true
  have within : Within p T e A O := ⟨tabled, fun _ h => h⟩
  have hN : ∀ f ∈ N, A f := fun f hf => (held f hf).elim .inl fun h => .inr (.inr h)
  have notMark : ∀ f ∈ N, f ∉ E := fun f hf hE => fresh f hf f hE rfl
  have rest : ∀ f, f ∈ Z.filter (!E.contains ·) ↔ f ∈ Z ∧ f ∉ E := fun f => by simp
  have loads : ∀ f ∈ N, Covered p T f ∨ e.literal.contains f.1 = true ∨ Read p T O f → f ∈ Z := by
    intro f hf h
    by_cases hl : e.literal.contains f.1 = true
    · exact stated f hf hl
    · have hO := (held f hf).resolve_right hl
      exact loaded f (h.elim (covered_read ok tabled · hO) fun h => h.resolve_left hl)
  have key := verdict closed ok within hr (M := N) (N := N ++ E) (Y := Z.filter (!E.contains ·)) (Z := Z) hN
    (fun f hf => (List.mem_append.mp hf).elim (hN f) fun h => .inr (.inl (covers f h)))
    (fun f hc => ⟨List.mem_append_left _, fun h => (List.mem_append.mp h).resolve_right fun hE => hc (covers f hE)⟩)
    ⟨fun f hf _ _ _ => (slice f ((rest f).mp hf).1).resolve_right ((rest f).mp hf).2,
      fun f hf h => (rest f).mpr ⟨loads f hf h, notMark f hf⟩⟩
    ⟨fun f hf _ _ _ => List.mem_append.mpr (slice f hf),
      fun f hf h => (List.mem_append.mp hf).elim (fun hf => loads f hf h) (marks f)⟩
    (fun f hc _ _ _ => (rest f).trans ⟨And.left, fun h => ⟨h, fun hE => hc (covers f hE)⟩⟩) f
  have none1 : f ∉ derive (Z.filter (!E.contains ·)) (demand h (some q) r.out r) := fun hf => by
    have hm := (rest _).mp ((derive_asked first h (some q) f).mp hf).2
    exact named _ ((slice _ hm.1).resolve_right hm.2) rfl
  have none2 : f ∉ derive N (demand h (some q) r.out r) := fun hf =>
    named _ ((derive_asked first h (some q) f).mp hf).2 rfl
  simp only [none1, none2, not_false_eq_true, and_true] at key
  rw [key, derive_asked first h (some q) f]
  refine and_congr ⟨fun hf => ?_, fun hf => ?_⟩ ⟨fun hm => (List.mem_append.mp hm).resolve_left fun hm => named _ hm rfl,
    List.mem_append_right _⟩
  · obtain ⟨σ, rfl, live, replay⟩ := Reach.derived hf
    exact replay N (fun l hl hn => (List.mem_append.mp (live l hl hn)).resolve_right fun hE => apart l hl _ hE rfl)
      fun _ _ _ _ _ _ _ hg => List.mem_append_left _ hg
  · obtain ⟨σ, rfl, live, replay⟩ := Reach.derived hf
    exact replay (N ++ E) (fun l hl hn => List.mem_append_left _ (live l hl hn)) fun before l post eq _ g sees hg =>
      (List.mem_append.mp hg).resolve_right fun hE => apart l (by simp [eq]) g hE sees.ft

/-- The same where the join is read for under a name of its own. -/
theorem about_named {p : Plan} {T : Values} {O : Fact → Prop} {E N Z : List Fact} {e : Reach.Schema} {rules : List JRule}
    (closed : Closed p T O (· ∈ E)) (ok : Checked p e rules) (tabled : ∀ f, O f → e.tables.contains f.1 = true)
    (changed : ∀ f ∈ E, f.1 ∈ p.changes) (held : ∀ f ∈ N, O f ∨ e.literal.contains f.1 = true)
    (slice : ∀ f ∈ Z, f ∈ N ∨ f ∈ E) (marks : ∀ f ∈ E, f ∈ Z) (loaded : ∀ f, Read p T O f → f ∈ Z)
    (stated : ∀ f ∈ N, e.literal.contains f.1 = true → f ∈ Z) {h k : String} {q : Nat} {r : JRule}
    {said denied : List Leg} (first : SaidFirst r said denied)
    (hr : { demand h (some q) r.out r with head := k } ∈ rules) (fresh : ∀ f ∈ N, ∀ g ∈ E, f.1 ≠ g.1)
    (named : ∀ f ∈ N, f.1 ≠ asked h) (apart : ∀ l ∈ r.legs, ∀ g ∈ E, g.1 ≠ l.ft) (vs : List String) :
    (r.head, vs) ∈ derive Z (demand h (some q) r.out r) ↔ (r.head, vs) ∈ derive N r ∧
      (asked h, [valueAt? (r.head, vs) (some q)]) ∈ E := by
  have := about_rows (r := { r with head := k }) closed ok tabled changed held slice marks loaded stated first hr fresh
    named apart (k, vs)
  rw [derive_named first k vs]
  refine Iff.trans ?_ this
  rw [derive_asked first h (some q), derive_asked (r := { r with head := k }) first h (some q), derive_named first k vs]
  rfl

/-- What is proved of reading a subject. -/
structure Correct (reg : Reg) : Prop where
  /-- the program answers the subject's facts -/
  reads : ∀ defs, type_of% (@subjectF_run defs reg)
  /-- a role asked for one value answers the rows that hold it -/
  rows : ∀ defs, type_of% (@whereF_run defs reg)
  /-- each fact read names the subject -/
  sound : type_of% @sound
  /-- what is concluded of a subject is filed, or at an open role -/
  filed : type_of% @model_filed
  /-- so each fact in which it plays a role is read -/
  complete : type_of% @complete
  /-- and the instances of an object type of the object type -/
  instances : type_of% @complete_type
  /-- and of what nothing files, each fact that names it -/
  values : type_of% @complete_value
  /-- by as many statements as its types and the schema say, whatever the store holds -/
  bound : type_of% @asks_le
  /-- and a constraint asked about it answers over what it reads from its roles as over the store -/
  about : type_of% @about_named

theorem correct (reg : Reg) : Correct reg :=
  ⟨fun defs => @subjectF_run defs reg, fun defs => @whereF_run defs reg, @sound, @model_filed, @complete, @complete_type,
    @complete_value, @asks_le, @about_named⟩

end Core.Subject
