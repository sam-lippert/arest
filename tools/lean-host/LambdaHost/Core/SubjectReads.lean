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
  rowsAt role e (R.ik, 1)

/-- The roles the types played by those facts say. -/
def asks (R : Roles) (own : List Fact) : List (String × Nat) :=
  own.flatMap fun f => (R.played.filter (·.1 == f.2.getD 1 "")).map (·.2)

/-- A fact type with rows of it. -/
abbrev Entry := String × List (List String)

/-- What these roles answer of a value: each fact type with the rows at its role, but where there are none. -/
def answered (role : String → Nat → List String → List (List String)) (e : String) (rs : List (String × Nat)) :
    List Entry :=
  (rs.map fun r => (r.1, role r.1 (r.2 - 1) [e])).filter fun x => !x.2.isEmpty

/-- A fact type's rows, from each of its roles that answered: the one's own, or those of several, each once. -/
def rowsOf (es : List Entry) (k : String) : List (List String) :=
  match es.filter (·.1 == k) with
  | [x] => x.2
  | xs => ddS (xs.flatMap (·.2))

/-- Each fact type of these once, with its rows. -/
def together (es : List Entry) : List Entry := (ddS (es.map (·.1))).map fun k => (k, rowsOf es k)

/-- What is read of a subject: each fact type in which it plays a role, with those rows. -/
def played (R : Roles) (role : String → Nat → List String → List (List String)) (e : String) : List Entry :=
  let own := answered role e [(R.ik, 1)]
  together (if own.isEmpty then answered role e (R.values ++ R.opened)
    else own ++ answered role e (asks R (filing R role e) ++ R.opened))

/-- The facts read of a subject. -/
def facts (R : Roles) (role : String → Nat → List String → List (List String)) (e : String) : List Fact :=
  (played R role e).flatMap fun x => x.2.map (x.1, ·)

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

private theorem mem_answered {rs : List (String × Nat)} {f : Fact} :
    (∃ x ∈ answered role e rs, x.1 = f.1 ∧ f.2 ∈ x.2) ↔ ∃ r ∈ rs, f ∈ rowsAt role e r := by
  simp only [answered, List.mem_filter, List.mem_map, rowsAt]
  constructor
  · rintro ⟨_, ⟨⟨r, hr, rfl⟩, _⟩, h1, h2⟩
    exact ⟨r, hr, f.2, h2, by rw [show r.1 = f.1 from h1]⟩
  · rintro ⟨r, hr, vs, hv, rfl⟩
    exact ⟨_, ⟨⟨r, hr, rfl⟩, by cases h : role r.1 (r.2 - 1) [e] <;> simp_all⟩, rfl, hv⟩

private theorem mem_rowsOf {es : List Entry} {k : String} {vs : List String} :
    vs ∈ rowsOf es k ↔ ∃ x ∈ es, x.1 = k ∧ vs ∈ x.2 := by
  have : (∃ x ∈ es, x.1 = k ∧ vs ∈ x.2) ↔ ∃ x ∈ es.filter (·.1 == k), vs ∈ x.2 := by
    simp only [List.mem_filter, beq_iff_eq, and_assoc]
  rw [this, rowsOf]
  split
  · rename_i x h; simp [h]
  · rw [mem_ddS, List.mem_flatMap]

/-- Putting them together loses no row and adds none, and each fact type stands once. -/
theorem mem_together {es : List Entry} {f : Fact} :
    f ∈ (together es).flatMap (fun x => x.2.map (x.1, ·)) ↔ ∃ x ∈ es, x.1 = f.1 ∧ f.2 ∈ x.2 := by
  simp only [together, List.mem_flatMap, List.mem_map, mem_ddS]
  constructor
  · rintro ⟨_, ⟨k, _, rfl⟩, vs, hv, rfl⟩
    exact mem_rowsOf.mp hv
  · rintro ⟨x, hx, hk, hv⟩
    exact ⟨_, ⟨f.1, ⟨x, hx, hk⟩, rfl⟩, f.2, mem_rowsOf.mpr ⟨x, hx, hk, hv⟩, rfl⟩

theorem together_once (es : List Entry) : ((together es).map (·.1)).Nodup := by
  rw [together, List.map_map, show ((fun x : Entry => x.1) ∘ fun k => (k, rowsOf es k)) = id from rfl, List.map_id]
  exact nodup_ddS _

private theorem own_empty : (answered role e [(R.ik, 1)]).isEmpty = (filing R role e).isEmpty := by
  simp only [answered, filing, rowsAt, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
  cases role R.ik (1 - 1) [e] <;> simp

/-- Which facts are read: what files the subject and what its roles hold, or of a value what each role of a value
holds. -/
theorem mem_facts {f : Fact} : f ∈ facts R role e ↔
    if (filing R role e).isEmpty then ∃ r ∈ R.values ++ R.opened, f ∈ rowsAt role e r
    else f ∈ filing R role e ∨ ∃ r ∈ asks R (filing R role e) ++ R.opened, f ∈ rowsAt role e r := by
  rw [facts, played, mem_together, own_empty]
  split
  · exact mem_answered
  · simp only [List.mem_append, or_and_right, exists_or]
    refine or_congr (mem_answered.trans (by simp [filing])) (mem_answered.trans ?_)
    simp only [List.mem_append, or_and_right, exists_or]

/-- **Nothing else is read.** Each fact read of a subject is held, and names the subject at the role it was read by. -/
theorem sound (held : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs) {f : Fact}
    (h : f ∈ facts R role e) : O f ∧ ∃ i, valueAt? f (some i) = e := by
  have at_ : ∀ {r}, f ∈ rowsAt role e r → O f ∧ ∃ i, valueAt? f (some i) = e := fun h =>
    ⟨((mem_rowsAt held).mp h).1, _, ((mem_rowsAt held).mp h).2.2⟩
  have h := mem_facts.mp h
  split at h
  · obtain ⟨r, _, h⟩ := h
    exact at_ h
  · rcases h with h | ⟨r, _, h⟩
    · exact at_ h
    · exact at_ h

/-- A fact at a role that a type of the subject plays is among them. -/
theorem played_read {n k : String} {i : Nat} (type : (R.ik, [e, n]) ∈ filing R role e) (plays : (n, k, i) ∈ R.played)
    {f : Fact} (h : f ∈ rowsAt role e (k, i)) : f ∈ facts R role e := by
  have : (filing R role e).isEmpty = false := by cases hf : filing R role e <;> simp_all
  rw [mem_facts, this]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact .inr ⟨(k, i), List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, type, List.mem_map.mpr
    ⟨(n, k, i), List.mem_filter.mpr ⟨plays, by simp⟩, rfl⟩⟩), h⟩

/-- A fact at an open role is among them. -/
theorem opened_read {r : String × Nat} (open_ : r ∈ R.opened) {f : Fact} (h : f ∈ rowsAt role e r) :
    f ∈ facts R role e := by
  rw [mem_facts]
  split
  · exact ⟨r, List.mem_append_right _ open_, h⟩
  · exact .inr ⟨r, List.mem_append_right _ open_, h⟩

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

/-- **Whether one is an instance is asked where no filing says so, and nowhere else.** Where the subjects of the facts
are filed, a mandatory constraint finds those that it finds at the roles it is narrowed to (Filing.narrow). -/
theorem narrow_same {P : List Fact} (filed : ∀ f ∈ P, Holds fl ik opened (· ∈ P) f)
    (m : List (String × Nat) × String × Nat) (x : String) :
    let n := fl.narrow ik opened m
    x ∈ mcSpec P n.1 n.2.1 n.2.2 ↔ x ∈ mcSpec P m.1 m.2.1 m.2.2 := by
  obtain ⟨ps, r⟩ := m
  by_cases h : r = (ik, 0)
  · subst h
    simp only [Filing.narrow, ite_true, mcSpec, List.mem_filter, List.mem_flatMap, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem]
    refine ⟨fun ⟨⟨r, hr, h⟩, hx⟩ => ⟨⟨r, hr.1, h⟩, hx⟩, fun ⟨⟨r, hr, h⟩, hx⟩ => ⟨⟨r, ⟨hr, ?_⟩, h⟩, hx⟩⟩
    obtain ⟨k, j⟩ := r
    obtain ⟨vs, hv, he⟩ := List.mem_filterMap.mp h
    have mem : ∀ {k : String} {vs : List String}, vs ∈ ofType P k ↔ (k, vs) ∈ P := by simp [ofType]
    refine Classical.byContradiction fun hn => hx ?_
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true',
      Classical.not_and_iff_not_or_not, Classical.not_not, not_or, Bool.not_eq_false, List.any_eq_true, beq_iff_eq,
      index_getD, List.isEmpty_eq_false_iff_exists_mem] at hn
    rcases hn with hn | ⟨closed, ⟨i, ns⟩, hi, rfl, n, hm⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hn
      exact List.mem_filterMap.mpr ⟨vs, hv, he⟩
    · rcases filed _ (mem.mp hv) _ ns hi x (by simpa using he) with h | h
      · exact List.mem_filterMap.mpr ⟨_, mem.mpr (h n hm), rfl⟩
      · exact absurd h closed
  · simp [Filing.narrow, h]

/-- What it asks does not grow with the roles that file who plays them: it asks an open role, or one that files no
one. -/
theorem narrow_asks {ps : List (String × Nat)}
    {k : String} {j : Nat} (h : (k, j) ∈ (fl.narrow ik opened (ps, ik, 0)).1) :
    (k, j) ∈ ps ∧ ((k, j + 1) ∈ opened ∨ ∀ x ∈ fl.index.getD k [], x.1 = j + 1 → x.2 = []) := by
  simp only [Filing.narrow, ite_true, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at h
  refine ⟨h.1, h.2.2.imp id fun f x hx hj => Classical.byContradiction fun hn => ?_⟩
  have files : (fl.index.getD k []).any (fun x => x.1 == j + 1 && !x.2.isEmpty) = true :=
    List.any_eq_true.mpr ⟨x, hx, by simp [hj, hn]⟩
  simp [files] at f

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

/-- A fact at a role that a type of the subject plays is read: under the type, or as at an open role. -/
private theorem typed_read {n k : String} {i : Nat} (type : (ik, [e, n]) ∈ filing (rolesIn ik fts fl names opened) role e)
    (plays : (n, k, i) ∈ (fl.flatMap fun (k, rs) => rs.filterMap fun (i, ns) => ns.head?.map (·, k, i)) ++
      ((fts.lookup ik).bind (·[1]?)).toList.map (·, ik, 2))
    {f : Fact} (h : f ∈ rowsAt role e (k, i)) : f ∈ facts (rolesIn ik fts fl names opened) role e := by
  by_cases hi : (k, i) ∈ opened
  · exact opened_read hi h
  · exact played_read type (List.mem_filter.mpr ⟨plays, by simpa using hi⟩) h

/-- **Every fact in which a subject plays a role is read.** -/
theorem complete (held : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs)
    {f : Fact} (hf : O f) (filed : Holds fl ik opened O f) {i : Nat} {n : String} {ns : List String}
    (hr : (i, n :: ns) ∈ (fl.lookup f.1).getD []) (he : f.2[i - 1]? = some e) :
    f ∈ facts (rolesIn ik fts fl names opened) role e := by
  have at_ : f ∈ rowsAt role e (f.1, i) := (mem_rowsAt held).mpr ⟨hf, rfl, by simp [valueAt?, he]⟩
  rcases filed i _ hr e he with own | open_
  · have own : (ik, [e, n]) ∈ filing (rolesIn ik fts fl names opened) role e :=
      (mem_rowsAt held).mpr ⟨own n (List.mem_cons_self ..), rfl, rfl⟩
    refine typed_read own ?_ at_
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
    (mem_rowsAt held).mpr ⟨own, rfl, rfl⟩
  refine typed_read own (k := ik) (i := 2) ?_ ((mem_rowsAt held).mpr ⟨hf, rfl, rfl⟩)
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
    obtain ⟨hO, hk, hv⟩ := (mem_rowsAt held).mp hg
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
  · rw [mem_facts, none]
    simp only [List.isEmpty_nil, ↓reduceIte]
    refine ⟨(f.1, j + 1), List.mem_append_left _ ?_, at_⟩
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

/-- The reader of roles answers the facts of each role asked, each with the value it is read at, each once. -/
theorem probes_run (h : Answered defs reg one many whole quote db w O role all)
    (rs : List ((String × Nat) × String)) (stated : ∀ r ∈ rs, 0 < r.1.2 ∧ (statement one (roleO r.1)).isSome)
    (small : (rs.flatMap fun r => rowsAt role r.2 r.1).length < 2 ^ 62) :
    Ans defs reg (.prim "app:roles") (.q [db, .q (rs.map fun r => probeO r.2 r.1)])
      (popObj (ddS (rs.flatMap fun r => rowsAt role r.2 r.1))) := by
  refine .named rfl h.roles ?_
  have facts : ∀ r ∈ rs, Ans defs reg (.comp (.alpha (.prim "apndl")) (.comp (.prim "distl")
      (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 2))) (.comp (.prim "sqlite:query") (listF [.sel 1,
        Sql.statementF Sql.oneAt [.comp (.sel 1) (.comp (.sel 1) (.sel 2)), .const (.a " "),
          .comp (.sel 2) (.comp (.sel 1) (.sel 2))],
        listF [.comp (.sel 2) (.sel 2)]]))))) (.q [db, probeO r.2 r.1]) (popObj (rowsAt role r.2 r.1)) := by
    rintro ⟨⟨k, n⟩, e⟩ hr
    obtain ⟨hn, hs⟩ := stated _ hr
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp only at hn; omega⟩
    obtain ⟨sql, hs⟩ := Option.isSome_iff_exists.mp hs
    let X := Obj.q [db, probeO e (k, j + 1)]
    have sel := roleSql_run (reg := reg) (db := db) (y := .a e) hd h.implode (h.oneSaid _ _ _ hs)
    have asked := Ans.comp hd (.cons hd (.pure (f := .sel 1) (x := X) hd rfl rfl) (.cons hd sel (.cons hd
      (.cons hd (.pure (f := .comp (.sel 2) (.sel 2)) hd rfl rfl) (.nil hd)) (.nil hd)))) (h.byOne _ _ _ hs e)
    exact Reach.tagged (defs := defs) (reg := reg) hd (.pair hd (.pure (f := .comp (.sel 1) (.comp (.sel 1) (.sel 2))) (v := .a k) hd rfl rfl) asked)
  have each := Ans.each (enc := fun r : (String × Nat) × String => .q [db, probeO r.2 r.1])
    (out := fun r => popObj (rowsAt role r.2 r.1)) hd facts
  have probes : evF (.prim "distl") (.q [db, .q (rs.map fun r => probeO r.2 r.1)]) =
      some (.q (rs.map fun r => .q [db, probeO r.2 r.1])) := by
    rw [evF_prim, prim_distl, List.map_map]; rfl
  have joined : evF (.prim "concat") (.q (rs.map fun r => popObj (rowsAt role r.2 r.1))) =
      some (popObj (rs.flatMap fun r => rowsAt role r.2 r.1)) := by
    rw [evF_prim, show (rs.map fun r => popObj (rowsAt role r.2 r.1)) =
      (rs.map fun r => (rowsAt role r.2 r.1).map Fact.obj).map .q
      by rw [List.map_map]; rfl, prim_concat, popObj, List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  have : popObj (ddS (rs.flatMap fun r => rowsAt role r.2 r.1)) =
      .q (dedupL ((rs.flatMap fun r => rowsAt role r.2 r.1).map Fact.obj)) := by
    rw [dedupL_emb fun _ _ => obj_inj]; rfl
  rw [this]
  exact .dedup hd hq (.comp hd (.comp hd (.pure hd rfl probes) each) (.pure hd rfl joined)) (by simpa using small)

/-- Several roles of one subject. -/
theorem readRolesF_all (h : Answered defs reg one many whole quote db w O role all) (e : String)
    (rs : List (String × Nat)) (stated : ∀ r ∈ rs, 0 < r.2 ∧ (statement one (roleO r)).isSome)
    (small : (rs.flatMap (rowsAt role e)).length < 2 ^ 62) :
    Ans defs reg (.prim "app:roles") (.q [db, .q (rs.map (probeO e))]) (popObj (ddS (rs.flatMap (rowsAt role e)))) := by
  have run := probes_run hd hq h (rs.map (·, e)) (fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact stated r hr) (by simpa only [List.flatMap_map] using small)
  simpa only [List.map_map, List.flatMap_map, Function.comp_def] using run

/-- A fact type with its rows, as an answer tells them. -/
def entryO (x : Entry) : Obj := .q [.a x.1, .q (x.2.map row)]

/-- The rows of each role asked, but of a role that has none. -/
theorem roleRows_run (h : Answered defs reg one many whole quote db w O role all) (e : String)
    (rs : List (String × Nat)) (stated : ∀ r ∈ rs, 0 < r.2 ∧ (statement one (roleO r)).isSome) :
    Ans defs reg (.prim "app:rows") (.q [db, .q (rs.map (probeO e))]) (.q ((answered role e rs).map entryO)) := by
  refine .named rfl h.rows ?_
  have each : ∀ r ∈ rs, Ans defs reg (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 2)))
      (.comp (.prim "sqlite:query") (listF [.sel 1, Sql.statementF Sql.oneAt [.comp (.sel 1) (.comp (.sel 1) (.sel 2)),
        .const (.a " "), .comp (.sel 2) (.comp (.sel 1) (.sel 2))], listF [.comp (.sel 2) (.sel 2)]])))
      (.q [db, probeO e r]) (entryO (r.1, role r.1 (r.2 - 1) [e])) := by
    rintro ⟨k, n⟩ hr
    obtain ⟨hn, hs⟩ := stated _ hr
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp only at hn; omega⟩
    obtain ⟨sql, hs⟩ := Option.isSome_iff_exists.mp hs
    let X := Obj.q [db, probeO e (k, j + 1)]
    have sel := roleSql_run (reg := reg) (db := db) (y := .a e) hd h.implode (h.oneSaid _ _ _ hs)
    have asked := Ans.comp hd (.cons hd (.pure (f := .sel 1) (x := X) hd rfl rfl) (.cons hd sel (.cons hd
      (.cons hd (.pure (f := .comp (.sel 2) (.sel 2)) hd rfl rfl) (.nil hd)) (.nil hd)))) (h.byOne _ _ _ hs e)
    exact .pair hd (.pure (f := .comp (.sel 1) (.comp (.sel 1) (.sel 2))) (v := .a k) hd rfl rfl) asked
  have rows := Ans.each (enc := fun r => .q [db, probeO e r]) (out := fun r => entryO (r.1, role r.1 (r.2 - 1) [e])) hd each
  have probes : evF (.prim "distl") (.q [db, .q (rs.map (probeO e))]) = some (.q (rs.map fun r => .q [db, probeO e r])) := by
    rw [evF_prim, prim_distl, List.map_map]; rfl
  have some_ : ∀ x : Entry, evF (.comp (.prim "not") (.comp (.prim "null") (.sel 2))) (entryO x) = some (tv (!x.2.isEmpty)) := by
    intro x
    simp [evF_comp, evF_sel, evF_prim, entryO, prim_null, prim_not]
  refine .comp hd (.comp hd (.pure hd rfl probes) rows) (.pure hd rfl ?_)
  rw [show (rs.map fun r => entryO (r.1, role r.1 (r.2 - 1) [e])) = (rs.map fun r => (r.1, role r.1 (r.2 - 1) [e])).map entryO
    by rw [List.map_map]; rfl, evF_filter _ _ fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; rw [some_ x]; rfl, List.filter_map]
  refine congrArg (fun l => some (Obj.q (List.map entryO l))) (List.filter_congr fun x _ => ?_)
  rw [Function.comp_apply, some_ x, holds_tv]

/-- Rows put together by fact type, where a fact type's come from one role as they are. -/
theorem joined_run (es : List Entry) (small : es.length < 2 ^ 62) (few : ∀ k, ((es.filter (·.1 == k)).flatMap (·.2)).length < 2 ^ 62) :
    Ans defs reg joinedF (.q (es.map entryO)) (.q ((together es).map entryO)) := by
  obtain ⟨ix, hix, look⟩ := Keyed.keyed_find (es.map entryO) (fun r hr => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, _, rfl⟩) (by simpa using small)
  have types : Ans defs reg (.comp (.prim "dedup") (.alpha (.sel 1))) (.q (es.map entryO)) (.q ((ddS (es.map (·.1))).map .a)) := by
    have h : Ans defs reg (.alpha (.sel 1)) (.q (es.map entryO)) (.q ((es.map (·.1)).map .a)) :=
      .pure hd rfl (by rw [List.map_map]; exact each_ev fun _ _ => rfl)
    rw [← dedupL_emb beq_atoms_eq]
    exact .dedup hd hq h (by simpa using small)
  have index : Ans defs reg (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))) (.q (es.map entryO)) ix :=
    .pure hd rfl (by rw [evF_comp, evF_pair, evF_const, evF_prim, prim_id]; exact hix)
  have pairs := Ans.comp hd (.pair hd types index) (.pure (f := .prim "distr") hd rfl
    (v := .q ((ddS (es.map (·.1))).map fun k => .q [.a k, ix])) (by rw [evF_prim, prim_distr, List.map_map]; rfl))
  have found : ∀ k, evF (.prim "theta:at_key") (.q [.a k, ix]) = some (.q ((es.filter (·.1 == k)).map entryO)) := by
    intro k
    rw [evF_prim, JoinForm.prim_atKey, (look (.a k)).1, List.filter_map]; rfl
  rw [together, List.map_map]
  refine .comp hd pairs (.each hd fun k hk => .pair hd (.pure hd rfl rfl) (.comp hd (.pure hd rfl (found k)) ?_))
  obtain ⟨x, hx, hxk⟩ : ∃ x ∈ es, x.1 = k := by simpa using mem_ddS.mp hk
  have some_ : x ∈ es.filter (·.1 == k) := List.mem_filter.mpr ⟨hx, by simp [hxk]⟩
  have small := few k
  simp only [rowsOf]
  obtain ⟨l, hl⟩ : ∃ l, es.filter (·.1 == k) = l := ⟨_, rfl⟩
  rw [hl] at some_ small ⊢
  match l with
  | [] => cases some_
  | [y] =>
    exact .cond (b := true) hd (.pure hd rfl rfl) (fun _ => .pure hd rfl rfl) nofun
  | y :: z :: l =>
    refine .cond (b := false) hd (.pure hd rfl rfl) nofun fun _ => ?_
    have joined : Ans defs reg (.comp (.prim "concat") (.alpha (.sel 2))) (.q ((y :: z :: l).map entryO))
        (.q (((y :: z :: l).flatMap (·.2)).map row)) := by
      refine .pure hd rfl ?_
      rw [evF_comp, each_ev (enc := entryO) (out := fun x => Obj.q (x.2.map row)) fun _ _ => rfl, Option.bind_some, evF_prim,
        show ((y :: z :: l).map fun x => Obj.q (x.2.map row)) = ((y :: z :: l).map fun x => x.2.map row).map .q by
          rw [List.map_map]; rfl, prim_concat, List.flatMap_def, List.map_flatten, List.map_map]
      rfl
    have := Ans.dedup hd hq joined (by simpa using small)
    rwa [dedupL_emb Agg.beq_row] at this

omit hq in
/-- Fact types with their rows to the facts. -/
theorem factsOf_run (es : List Entry) :
    Ans defs reg factsOfF (.q (es.map entryO)) (popObj (es.flatMap fun x => x.2.map (x.1, ·))) := by
  refine .comp hd (.each hd (out := fun x : Entry => .q ((x.2.map fun vs => (x.1, vs)).map Fact.obj)) fun x _ =>
    .comp hd (.pure hd rfl (by rw [entryO, evF_prim, prim_distl])) (.pure hd rfl (by
      rw [List.map_map, List.map_map]; exact each_ev fun vs _ => rfl))) (.pure hd rfl ?_)
  rw [evF_prim, show (es.map fun x : Entry => Obj.q ((x.2.map fun vs => (x.1, vs)).map Fact.obj)) =
    (es.map fun x : Entry => (x.2.map fun vs => (x.1, vs)).map Fact.obj).map .q by rw [List.map_map]; rfl, prim_concat,
    popObj, List.flatMap_def, List.map_flatten, List.map_map]
  rfl

omit hd hq in
private theorem answered_rows (e : String) (rs : List (String × Nat)) (k : String) :
    (((answered role e rs).filter (·.1 == k)).flatMap (·.2)).length ≤ (rs.flatMap (rowsAt role e)).length := by
  induction rs with
  | nil => simp [answered]
  | cons r rs ih =>
    simp only [answered, List.map_cons, List.filter_cons, List.flatMap_cons, List.length_append, rowsAt, List.length_map] at ih ⊢
    split
    · simp only [List.filter_cons]
      split
      · simp only [List.flatMap_cons, List.length_append]; omega
      · omega
    · omega

omit hd hq in
private theorem answered_length (e : String) (rs : List (String × Nat)) :
    (answered role e rs).length ≤ (rs.flatMap (rowsAt role e)).length := by
  induction rs with
  | nil => simp [answered]
  | cons r rs ih =>
    simp only [answered, List.map_cons, List.filter_cons, List.flatMap_cons, List.length_append, rowsAt, List.length_map] at ih ⊢
    split
    · rename_i h
      cases hr : role r.1 (r.2 - 1) [e] <;> simp_all <;> omega
    · omega

/-- **What is read of a subject by fact type** is each fact type in which it plays a role with its rows, wherever its
roles have their statements. -/
theorem playedF_run (h : Answered defs reg one many whole quote db w O role all) {R : Roles}
    (ready : readable R one = true) (pairs : w R.ik = some 2) (e : String)
    (small : ((R.values ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62 ∧
      (filing R role e ++ (asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62) :
    Ans defs reg (playedF R) (.q [db, .a e]) (.q ((played R role e).map entryO)) := by
  simp only [readable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ready
  obtain ⟨⟨fit, few⟩, ready⟩ := ready
  have fit : Phrased one := phrased_fits fit
  have ready : ∀ r ∈ (R.ik, 1) :: (R.played.map (·.2) ++ R.values ++ R.opened), 0 < r.2 ∧ (statement one (roleO r)).isSome :=
    fun r hr => ⟨(ready r hr).1, stated_statement fit (ready r hr).2⟩
  -- the roles beside the value, as they are asked
  have probe : ∀ {f : Form} {x : Obj} {rs : List (String × Nat)}, Ans defs reg (.sel 1) x db → Ans defs reg (.sel 2) x (.a e) →
      Ans defs reg f x (.q (rs.map roleO)) → (∀ r ∈ rs, 0 < r.2 ∧ (statement one (roleO r)).isSome) →
      Ans defs reg (.comp (.prim "app:rows") (.pair (.sel 1) (.comp (.prim "distr") (.pair f (.sel 2))))) x
        (.q ((answered role e rs).map entryO)) := by
    intro f x rs h1 h2 hf hs
    refine .comp hd (.pair hd h1 (.comp hd (.pair hd hf h2) (.pure hd rfl ?_))) (roleRows_run hd hq h e rs hs)
    rw [evF_prim, prim_distr, List.map_map]; rfl
  have two : ∀ f ∈ filing R role e, ∃ a n, f = (R.ik, [a, n]) := by
    intro f hf
    obtain ⟨hO, hk, _⟩ := (mem_rowsAt h.heldAt).mp hf
    obtain ⟨k, vs⟩ := f
    obtain rfl : k = R.ik := hk
    have := (h.wide _ _ hO).symm.trans pairs
    match vs, this with
    | [a, n], _ => exact ⟨a, n, rfl⟩
  let own := answered role e [(R.ik, 1)]
  let Y := Obj.q [db, .a e, .q (own.map entryO)]
  have first : Ans defs reg (listF [.sel 1, .sel 2, .comp (.prim "app:rows") (.pair (.sel 1) (.comp (.prim "distr")
      (.pair (.const (.q [.q [.a R.ik, .n 1]])) (.sel 2))))]) (.q [db, .a e]) Y :=
    .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (probe (.pure hd rfl rfl) (.pure hd rfl rfl)
      (rs := [(R.ik, 1)]) (.const hd) (fun r hr => ready r (by simp_all))) (.nil hd)))
  have least : ∀ rs : List (String × Nat), (rs.flatMap (rowsAt role e)).length < 2 ^ 62 →
      Ans defs reg joinedF (.q ((answered role e rs).map entryO)) (.q ((together (answered role e rs)).map entryO)) :=
    fun rs hs => joined_run hd hq _ (Nat.lt_of_le_of_lt (answered_length e rs) hs)
      fun k => Nat.lt_of_le_of_lt (answered_rows e rs k) hs
  simp only [playedF, played]
  refine .comp hd (.comp hd first (.cond (v := .q ((if own.isEmpty then answered role e (R.values ++ R.opened)
    else own ++ answered role e (asks R (filing R role e) ++ R.opened)).map entryO)) (b := own.isEmpty) hd
      (.pure hd rfl ?_) (fun he => ?_) fun he => ?_)) ?_
  · simp [evF_comp, evF_sel, evF_prim, Y, prim_null]
  · simp only [he, ↓reduceIte]
    exact probe (.pure hd rfl rfl) (.pure hd rfl rfl) (.const hd) (fun r hr => ready r (by
      rw [List.append_assoc]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have only : own = [(R.ik, role R.ik 0 [e])] := by
      simp only [own, answered, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil] at he ⊢
      split at he
      · rename_i h; simp only [h, ↓reduceIte]
      · simp at he
    have rows : Ans defs reg (.comp (.sel 2) (.comp (.sel 1) (.sel 3))) Y (.q ((filing R role e).map fun f => row f.2)) := by
      refine .pure hd rfl ?_
      simp only [Y, only, filing, rowsAt, entryO, List.map_cons, List.map_nil, List.map_map]
      rfl
    have types : ∀ f ∈ filing R role e, Ans defs reg (.comp (.prim "theta:at_key") (.pair (.sel 2)
        (.const (Sql.keyed (R.played.map fun (n, k, i) => .q [.a n, .q [.a k, .n i]]))))) (row f.2)
        (.q ((R.played.filter (·.1 == f.2.getD 1 "")).map fun p => .q [.a p.1, roleO p.2])) := by
      intro f hf
      obtain ⟨a, n, rfl⟩ := two f hf
      refine .comp hd (.pure (v := .q [.a n, _]) hd rfl rfl) (.pure hd rfl ?_)
      rw [evF_prim]
      exact keyed_find R.played (fun p => .a p.1) (fun p => [roleO p.2]) few (.a n)
    have roles : Ans defs reg (.comp (.alpha (.sel 2)) (.comp (.prim "concat") (.comp (.alpha
        (.comp (.prim "theta:at_key") (.pair (.sel 2)
          (.const (Sql.keyed (R.played.map fun (n, k, i) => .q [.a n, .q [.a k, .n i]]))))))
        (.comp (.sel 2) (.comp (.sel 1) (.sel 3)))))) Y
        (.q ((asks R (filing R role e)).map roleO)) := by
      refine .comp hd (.comp hd (.comp hd rows (Ans.each hd types))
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
        rw [evF_prim, prim_concat2]
        simp [roleO]))
    have asked := probe (.pure (v := db) (x := Y) hd rfl rfl) (.pure hd rfl rfl) also (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨f, _, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact ready _ (by simp only [List.mem_cons, List.mem_append, List.mem_map]
                          exact .inr (.inl (.inl ⟨p, (List.mem_filter.mp hp).1, rfl⟩)))
      · exact ready r (by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr hr)))
    exact .comp hd (.pair hd (.pure (v := .q (own.map entryO)) hd rfl rfl) asked) (.pure hd rfl (by
      rw [evF_prim, prim_concat2, List.map_append]))
  · split
    · exact least _ small.1
    · have join : own ++ answered role e (asks R (filing R role e) ++ R.opened) =
          answered role e ((R.ik, 1) :: (asks R (filing R role e) ++ R.opened)) := by
        simp only [own, answered, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
        split <;> rfl
      rw [join]
      exact least _ (by simpa [filing] using small.2)

/-- **What a subject's reader answers** are its facts. -/
theorem subjectF_run (h : Answered defs reg one many whole quote db w O role all) {R : Roles}
    (ready : readable R one = true) (pairs : w R.ik = some 2) (e : String)
    (small : ((R.values ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62 ∧
      (filing R role e ++ (asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62) :
    Ans defs reg (subjectF R) (.q [db, .a e]) (popObj (facts R role e)) :=
  .comp hd (playedF_run hd hq h ready pairs e small) (factsOf_run hd _)

/-- **get answers the facts of the id**, each fact type once with its rows. -/
theorem getF_run (h : Answered defs reg one many whole quote db w O role all) {R : Roles}
    (ready : readable R one = true) (pairs : w R.ik = some 2) (e : String)
    (small : ((R.values ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62 ∧
      (filing R role e ++ (asks R (filing R role e) ++ R.opened).flatMap (rowsAt role e)).length < 2 ^ 62)
    (caller : Obj) (more : List Obj) :
    Ans defs reg (getF R) (.q [db, caller, .q (.a e :: more)]) (.q ((played R role e).map entryO)) :=
  .comp hd (.pure (v := .q [db, .a e]) hd rfl rfl) (playedF_run hd hq h ready pairs e small)

/-- The reader of one role's facts for a value answers the rows of those that hold it. -/
theorem whereF_run (h : Answered defs reg one many whole quote db w O role all) {held : List String}
    {n : String} (known : held.contains n = true) {j : Nat} (stated : (statement one (roleO (n, j + 1))).isSome) (v : String) :
    Ans defs reg (whereF held n (j + 1)) (.q [db, .a v]) (.q ((ddS (rowsAt role v (n, j + 1))).map fun f => row f.2)) := by
  simp only [whereF, known, ↓reduceIte]
  have few : (role n j [v]).length < 2 ^ 62 := h.fewAt n j [v]
  have run := readRolesF_all hd hq h v [(n, j + 1)] (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos j, stated⟩) (by simpa [rowsAt] using few)
  rw [List.flatMap_singleton] at run
  exact .comp hd (.comp hd (.pure (v := .q [db, .q [probeO v (n, j + 1)]]) hd rfl rfl) run)
    (.pure hd rfl (each_ev fun f _ => rfl))

end

/-- What is proved of reading a subject. -/
structure Correct (reg : Reg) : Prop where
  /-- the program answers the subject's facts -/
  reads : ∀ defs, type_of% (@subjectF_run defs reg)
  /-- and get answers them by fact type -/
  get : ∀ defs, type_of% (@getF_run defs reg)
  /-- each fact type once, with exactly the rows read of it -/
  once : type_of% @together_once
  put : type_of% @mem_together
  /-- a role asked for one value answers the rows that hold it -/
  rows : ∀ defs, type_of% (@whereF_run defs reg)
  /-- each fact read names the subject -/
  sound : type_of% @sound
  /-- what is concluded of a subject is filed, or at an open role -/
  filed : type_of% @model_filed
  /-- so a write asks of no role that files its players whether one of them is an instance -/
  narrowed : type_of% @narrow_same
  /-- and what it asks does not grow with those roles -/
  narrowAsks : type_of% @narrow_asks
  /-- so each fact in which it plays a role is read -/
  complete : type_of% @complete
  /-- and the instances of an object type of the object type -/
  instances : type_of% @complete_type
  /-- and of what nothing files, each fact that names it -/
  values : type_of% @complete_value
  /-- by as many statements as its types and the schema say, whatever the store holds -/
  bound : type_of% @asks_le

theorem correct (reg : Reg) : Correct reg :=
  ⟨fun defs => @subjectF_run defs reg, fun defs => @getF_run defs reg, together_once, @mem_together,
    fun defs => @whereF_run defs reg, @sound, @model_filed, @narrow_same, @narrow_asks,
    @complete, @complete_type, @complete_value, @asks_le⟩

end Core.Subject
