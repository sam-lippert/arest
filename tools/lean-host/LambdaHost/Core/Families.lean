import LambdaHost.Core.Close
import LambdaHost.Core.JoinCore
/-
DEFINITION 2'S TWO FAMILIES. The paper compiles every constraint of its Definition 2 to a restriction whose predicate is
a cardinality count against declared bounds or a membership test against a target population, polarity the only
parameter separating symmetric from asymmetric and subset from exclusion (Section 2), and Definition 6 reads each by its
violations, the bindings that offend it. The two families are stated here, each by its violations, over any population.

A count (Count) counts, for a key, the distinct facts of each of its source role sequences that hold the key at the
counted positions, summed over the sequences, so a fact holding the key in two of them counts twice (countOf_spec), and
is offended by a key whose count falls outside its bounds (mem_countViol). The keys counted are those the source's facts
hold and every player of the roles it names, a key of one value (mem_keysCounted), so a player that holds no fact of the
source counts zero, and roles are named only for a count whose source keys are single positions. A uniqueness constraint
is the count of at most one over the keys its fact type's facts hold, offended at the key of each pair of facts the
development's check of it answers, and a mandatory constraint the count of at least one over the players of the roles
its noun plays, offended at each player the check answers (ucs_viol, mcs_viol), though no fact files the player as one
of the noun's instances (mandatory_over_players); a frequency is written as the count between its bounds.

A membership test is a join whose bindings offend (Core.JoinCore's JRule, its consequent the binding reported): the
target population is one of its legs, denied for a subset (a binding offends where the target does not hold its
instance) and said for an exclusion (where it does). With its said legs first and every variable of its consequent and
of its comparisons occurring in a said leg (SaidFirst), a binding offends exactly where its said legs are facts, no
assignment agreeing with it on their variables makes a denied leg a fact, and its comparisons hold
(mem_derive_saidFirst, mem_denialViol). A denied leg's own variables are read inside its negation, so a subset onto a
role of a fact type whose other roles the source does not bind, `R1(x, y)` and no `R2(x, z)`, is such a test. So the
test of a target and the test of the opposite polarity differ in that leg alone, and the bindings of the one and of the
other are together the source's (polarity_split): a subset and an exclusion are such a pair, and so are a symmetric ring
constraint, `R(x, y)` and not `R(y, x)`, and an asymmetric one, `R(x, y)` and `R(y, x)`. A comparison is written as the
source join with the comparison's complement (Join.holds_not). A value constraint's target is its values, a literal
relation the schema states, which a leg over its fact type reads in place of the population's facts of that fact type
(denialViol's lits, withLits), so a population or an input holding facts of that fact type does not add to it. The app's
validation is the two families': no key offends a count, an external uniqueness's counted over the rows of its join, and
no membership test's join answers a binding over the population beside the literal relations (validSpec_families). Every
test of a schema whose joins are as a reader reads them (JoinsWF) lists its said legs first and binds in them every
variable it reads (joinsWF_saidFirst), and its bindings are the same whatever the order of its said legs and of its
denied legs (derive_perm). -/
namespace Core

/-! ## Counts -/

/-- A count against declared bounds: the role sequences counted (a fact type and the positions read together as the
key, several for a disjunctive source), the least and the most count, and the roles each of whose players is a key
whether or not it holds a fact of the source. -/
structure Count where
  src : List (String × List Nat)
  lo : Nat
  hi : Option Nat
  over : List (String × Nat) := []
deriving DecidableEq, Repr

/-- A fact's key: its values at the positions, where it has every one. -/
def keyAt (ks : List Nat) (v : List String) : Option (List String) := ks.mapM (v[·]?)

/-- The keys the source's facts hold. -/
def srcKeys (P : List Fact) (src : List (String × List Nat)) : List (List String) :=
  src.flatMap fun s => (ofType P s.1).filterMap (keyAt s.2)

/-- The players of the roles, each a key of one value. -/
def players (P : List Fact) (over : List (String × Nat)) : List (List String) :=
  over.flatMap fun r => (ofType P r.1).filterMap fun v => (v[r.2]?).map ([·])

/-- A key's count: for each role sequence of the source, the distinct facts of its fact type holding the key there,
summed over the sequences. -/
def countOf (P : List Fact) (src : List (String × List Nat)) (k : List String) : Nat :=
  (src.map fun s => (ddS (ofType P s.1)).countP fun v => keyAt s.2 v == some k).sum

/-- The keys counted, once each: those the source's facts hold and the players of the roles named. -/
def keysCounted (P : List Fact) (c : Count) : List (List String) := ddS (srcKeys P c.src ++ players P c.over)

/-- Whether a count lies within the bounds. -/
def within (c : Count) (n : Nat) : Bool := decide (c.lo ≤ n) && c.hi.all fun h => decide (n ≤ h)

/-- Definition 6 for a count: the keys counted whose count lies outside the bounds. -/
def countViol (P : List Fact) (c : Count) : List (List String) :=
  (keysCounted P c).filter fun k => !within c (countOf P c.src k)

theorem mem_keysCounted {P : List Fact} {c : Count} {k : List String} :
    k ∈ keysCounted P c ↔ (∃ s ∈ c.src, ∃ v, (s.1, v) ∈ P ∧ keyAt s.2 v = some k) ∨
      ∃ r ∈ c.over, ∃ v x, (r.1, v) ∈ P ∧ v[r.2]? = some x ∧ k = [x] := by
  simp only [keysCounted, mem_ddS, List.mem_append, srcKeys, players, List.mem_flatMap, List.mem_filterMap,
    Option.map_eq_some_iff, mem_ofType]
  constructor
  · rintro (⟨s, hs, v, hv, hk⟩ | ⟨r, hr, v, hv, x, hx, rfl⟩)
    · exact .inl ⟨s, hs, v, hv, hk⟩
    · exact .inr ⟨r, hr, v, x, hv, hx, rfl⟩
  · rintro (⟨s, hs, v, hv, hk⟩ | ⟨r, hr, v, x, hv, hx, rfl⟩)
    · exact .inl ⟨s, hs, v, hv, hk⟩
    · exact .inr ⟨r, hr, v, hv, x, hx, rfl⟩

theorem mem_countViol {P : List Fact} {c : Count} {k : List String} :
    k ∈ countViol P c ↔ k ∈ keysCounted P c ∧
      ¬(c.lo ≤ countOf P c.src k ∧ ∀ h, c.hi = some h → countOf P c.src k ≤ h) := by
  obtain ⟨src, lo, hi, over⟩ := c
  cases hi <;> simp [countViol, within, List.mem_filter]
  intro _
  omega

theorem countViol_isEmpty {P : List Fact} {c : Count} :
    (countViol P c).isEmpty = true ↔ ∀ k ∈ keysCounted P c, within c (countOf P c.src k) = true := by
  simp [countViol, List.isEmpty_iff, List.filter_eq_nil_iff]

/-- A key's count is, summed over the source's role sequences, the length of a list of exactly the distinct facts of
each sequence's fact type that hold the key there. -/
theorem countOf_spec (P : List Fact) (src : List (String × List Nat)) (k : List String) :
    ∃ L : String × List Nat → List (List String),
      (∀ s, (L s).Nodup ∧ ∀ v, v ∈ L s ↔ (s.1, v) ∈ P ∧ keyAt s.2 v = some k) ∧
      countOf P src k = (src.map fun s => (L s).length).sum := by
  refine ⟨fun s => (ddS (ofType P s.1)).filter fun v => keyAt s.2 v == some k, fun s => ⟨?_, fun v => ?_⟩, ?_⟩
  · exact (nodup_ddS _).sublist List.filter_sublist
  · simp [List.mem_filter, mem_ddS, mem_ofType]
  · simp [countOf, List.countP_eq_length_filter]

/-- A fact's key at a single position is its value there. -/
theorem keyAt_one (k : Nat) (v : List String) : keyAt [k] v = (v[k]?).map ([·]) := by
  cases h : v[k]? <;> simp [keyAt, List.mapM_cons, h]

/-- Two facts agree at every position, each present, exactly where they hold one key. -/
theorem agree_keyAt (ks : List Nat) (x y : List String) :
    (ks.all fun k => (x[k]?).isSome && x[k]? == y[k]?) = true ↔
      ∃ key, keyAt ks x = some key ∧ keyAt ks y = some key := by
  induction ks with
  | nil => simp [keyAt]
  | cons k ks ih =>
    have hk : ∀ v : List String, keyAt (k :: ks) v = (v[k]?).bind fun a => (keyAt ks v).map (a :: ·) := by
      intro v
      simp only [keyAt, List.mapM_cons]
      cases v[k]? <;> cases ks.mapM (v[·]?) <;> rfl
    rw [hk x, hk y]
    simp only [List.all_cons, Bool.and_eq_true, ih]
    cases hx : x[k]? with
    | none => simp
    | some a =>
      cases hy : y[k]? with
      | none => simp
      | some b =>
        simp only [Option.isSome_some, Option.bind_some, Option.map_eq_some_iff, true_and]
        constructor
        · rintro ⟨hab, key, h1, h2⟩
          have : a = b := by simpa using hab
          subst this
          exact ⟨a :: key, ⟨key, h1, rfl⟩, ⟨key, h2, rfl⟩⟩
        · rintro ⟨_, ⟨kx, h1, rfl⟩, ⟨ky, h2, he⟩⟩
          simp only [List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨by simp, _, h1, h2⟩

/-- Of distinct elements, two or more pass a test exactly where two different ones do. -/
theorem two_le_countP {α : Type} [DecidableEq α] {p : α → Bool} {L : List α} (hn : L.Nodup) :
    2 ≤ L.countP p ↔ ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ p x = true ∧ p y = true := by
  rw [List.countP_eq_length_filter]
  have hf : (L.filter p).Nodup := hn.sublist List.filter_sublist
  constructor
  · intro h
    match hl : L.filter p, hf with
    | a :: b :: _, hf' =>
      have ha : a ∈ L.filter p := by rw [hl]; simp
      have hb : b ∈ L.filter p := by rw [hl]; simp
      simp only [List.mem_filter] at ha hb
      have hab : a ≠ b := fun e => (List.nodup_cons.mp hf').1 (by simp [e])
      exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩
    | [], _ => rw [hl] at h; simp at h
    | [_], _ => rw [hl] at h; simp at h
  · rintro ⟨x, hx, y, hy, hxy, px, py⟩
    have hx' : x ∈ L.filter p := List.mem_filter.mpr ⟨hx, px⟩
    have hy' : y ∈ L.filter p := List.mem_filter.mpr ⟨hy, py⟩
    match hl : L.filter p with
    | [] => rw [hl] at hx'; simp at hx'
    | [a] => rw [hl] at hx' hy'; simp at hx' hy'; exact absurd (hx'.trans hy'.symm) hxy
    | _ :: _ :: _ => simp

/-- A uniqueness constraint as a count: at most one fact of its fact type holds each key. -/
def ucCount (u : String × List Nat) : Count := { src := [(u.1, u.2)], lo := 0, hi := some 1 }

/-- A mandatory constraint as a count: each player of the roles its noun plays holds at least one fact of the
mandatory role. -/
def mcCount (m : List (String × Nat) × String × Nat) : Count :=
  { src := [(m.2.1, [m.2.2])], lo := 1, hi := none, over := m.1 }

/-- A uniqueness constraint is offended exactly where its count is. -/
theorem ucs_count (P : List Fact) (u : String × List Nat) :
    (ucSpec P u.1 u.2).isEmpty = (countViol P (ucCount u)).isEmpty := by
  obtain ⟨ft, ks⟩ := u
  apply Bool.eq_iff_iff.mpr
  rw [ucSpec_nil, countViol_isEmpty]
  simp only [ucCount, countOf, within, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.zero_le, decide_true, Bool.true_and, Option.all_some, decide_eq_true_eq]
  have key : ∀ k, (ddS (ofType P ft)).countP (fun v => keyAt ks v == some k) ≤ 1 ↔
      ¬∃ x, (ft, x) ∈ P ∧ ∃ y, (ft, y) ∈ P ∧ x ≠ y ∧ keyAt ks x = some k ∧ keyAt ks y = some k := by
    intro k
    rw [← Nat.not_lt, Nat.lt_iff_add_one_le, two_le_countP (nodup_ddS _)]
    simp only [mem_ddS, mem_ofType, beq_iff_eq]
  constructor
  · intro h k _
    rw [key]
    rintro ⟨x, hx, y, hy, hxy, h1, h2⟩
    have := h x hx y hy
    simp only [Bool.and_eq_false_iff] at this
    rcases this with h' | h'
    · exact hxy (by simpa using h')
    · exact Bool.eq_false_iff.mp h' ((agree_keyAt ks x y).mpr ⟨k, h1, h2⟩)
  · intro h x hx y hy
    apply Bool.eq_false_iff.mpr
    intro hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨k, h1, h2⟩ := (agree_keyAt ks x y).mp hc.2
    have hk : k ∈ keysCounted P (ucCount (ft, ks)) :=
      mem_keysCounted.mpr (.inl ⟨(ft, ks), by simp [ucCount], x, hx, h1⟩)
    exact (key k).mp (h k hk) ⟨x, hx, y, hy, hc.1, h1, h2⟩

/-- A mandatory constraint is offended exactly where its count is. -/
theorem mcs_count (P : List Fact) (m : List (String × Nat) × String × Nat) :
    (mcSpec P m.1 m.2.1 m.2.2).isEmpty = (countViol P (mcCount m)).isEmpty := by
  obtain ⟨plays, ft, k⟩ := m
  apply Bool.eq_iff_iff.mpr
  rw [mcSpec_nil, countViol_isEmpty]
  have pos : ∀ x, 1 ≤ countOf P [(ft, [k])] [x] ↔ ∃ v, (ft, v) ∈ P ∧ v[k]? = some x := by
    intro x
    simp only [countOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_le_iff_ne_zero,
      ← Nat.pos_iff_ne_zero, List.countP_pos_iff, mem_ddS, mem_ofType, keyAt_one, beq_iff_eq, Option.map_eq_some_iff,
      List.cons.injEq, and_true]
    constructor
    · rintro ⟨v, hv, y, hy, rfl⟩; exact ⟨v, hv, hy⟩
    · rintro ⟨v, hv, hy⟩; exact ⟨v, hv, x, hy, rfl⟩
  simp only [mcCount, within, Option.all_none, Bool.and_true]
  constructor
  · intro h key hk
    rcases mem_keysCounted.mp hk with ⟨s, hs, v, hv, hkey⟩ | ⟨r, hr, v, x, hv, hx, rfl⟩
    · simp only [List.mem_singleton] at hs
      subst hs
      rw [keyAt_one, Option.map_eq_some_iff] at hkey
      obtain ⟨x, hx, rfl⟩ := hkey
      exact decide_eq_true ((pos x).mpr ⟨v, hv, hx⟩)
    · exact decide_eq_true ((pos x).mpr (h r hr v hv x hx))
  · intro h fp hfp r hr x hx
    have hk : [x] ∈ keysCounted P (mcCount (plays, ft, k)) :=
      mem_keysCounted.mpr (.inr ⟨fp, hfp, r, x, hr, hx, rfl⟩)
    exact (pos x).mp (of_decide_eq_true (h [x] hk))

/-- A uniqueness constraint's count is offended at exactly the keys of the pairs of facts its check answers. -/
theorem ucs_viol (P : List Fact) (u : String × List Nat) (k : List String) :
    k ∈ countViol P (ucCount u) ↔ ∃ x y, (x, y) ∈ ucSpec P u.1 u.2 ∧ keyAt u.2 x = some k := by
  obtain ⟨ft, ks⟩ := u
  have key : 2 ≤ countOf P [(ft, ks)] k ↔
      ∃ x, (ft, x) ∈ P ∧ ∃ y, (ft, y) ∈ P ∧ x ≠ y ∧ keyAt ks x = some k ∧ keyAt ks y = some k := by
    simp only [countOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [two_le_countP (nodup_ddS _)]
    simp only [mem_ddS, mem_ofType, beq_iff_eq]
  have mem_uc : ∀ x y, (x, y) ∈ ucSpec P ft ks ↔ (ft, x) ∈ P ∧ (ft, y) ∈ P ∧ x ≠ y ∧
      ∃ key, keyAt ks x = some key ∧ keyAt ks y = some key := by
    intro x y
    rw [← agree_keyAt]
    simp only [ucSpec, List.mem_filter, List.mem_flatMap, List.mem_map, mem_ofType, Prod.mk.injEq,
      Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨⟨a, ha, b, hb, rfl, rfl⟩, hne, hk⟩; exact ⟨ha, hb, hne, hk⟩
    · rintro ⟨ha, hb, hne, hk⟩; exact ⟨⟨x, ha, y, hb, rfl, rfl⟩, hne, hk⟩
  rw [mem_countViol]
  simp only [ucCount]
  constructor
  · rintro ⟨-, hc⟩
    have h2 : 2 ≤ countOf P [(ft, ks)] k := Classical.byContradiction fun hlt =>
      hc ⟨Nat.zero_le _, fun h hh => by cases hh; omega⟩
    obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := key.mp h2
    exact ⟨x, y, (mem_uc x y).mpr ⟨hx, hy, hne, k, h1, h2⟩, h1⟩
  · rintro ⟨x, y, hxy, h1⟩
    obtain ⟨hx, hy, hne, k', h1', h2'⟩ := (mem_uc x y).mp hxy
    rw [h1] at h1'
    cases h1'
    refine ⟨mem_keysCounted.mpr (.inl ⟨(ft, ks), by simp, x, hx, h1⟩), ?_⟩
    rintro ⟨-, hle⟩
    have := key.mpr ⟨x, hx, y, hy, hne, h1, h2'⟩
    have := hle 1 rfl
    omega

/-- A mandatory constraint's count is offended at exactly the players its check answers, each a key of one value. -/
theorem mcs_viol (P : List Fact) (m : List (String × Nat) × String × Nat) (k : List String) :
    k ∈ countViol P (mcCount m) ↔ ∃ x, k = [x] ∧ x ∈ mcSpec P m.1 m.2.1 m.2.2 := by
  obtain ⟨plays, ft, p⟩ := m
  have pos : ∀ x, 1 ≤ countOf P [(ft, [p])] [x] ↔ ∃ v, (ft, v) ∈ P ∧ v[p]? = some x := by
    intro x
    simp only [countOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_le_iff_ne_zero,
      ← Nat.pos_iff_ne_zero, List.countP_pos_iff, mem_ddS, mem_ofType, keyAt_one, beq_iff_eq, Option.map_eq_some_iff,
      List.cons.injEq, and_true]
    constructor
    · rintro ⟨v, hv, y, hy, rfl⟩; exact ⟨v, hv, hy⟩
    · rintro ⟨v, hv, hy⟩; exact ⟨v, hv, x, hy, rfl⟩
  have mem_mc : ∀ x, x ∈ mcSpec P plays ft p ↔ (∃ fp ∈ plays, ∃ r, (fp.1, r) ∈ P ∧ r[fp.2]? = some x) ∧
      ¬∃ v, (ft, v) ∈ P ∧ v[p]? = some x := by
    intro x
    simp only [mcSpec, List.mem_filter, List.mem_flatMap, List.mem_filterMap, mem_ofType', Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  rw [mem_countViol, mem_keysCounted]
  simp only [mcCount]
  constructor
  · rintro ⟨hk | hk, hc⟩
    · obtain ⟨s, hs, v, hv, hkey⟩ := hk
      simp only [List.mem_singleton] at hs
      subst hs
      rw [keyAt_one, Option.map_eq_some_iff] at hkey
      obtain ⟨x, hx, rfl⟩ := hkey
      exact absurd ⟨(pos x).mpr ⟨v, hv, hx⟩, fun h hh => by cases hh⟩ hc
    · obtain ⟨r, hr, v, x, hv, hx, rfl⟩ := hk
      refine ⟨x, rfl, (mem_mc x).mpr ⟨⟨r, hr, v, hv, hx⟩, fun hm => hc ⟨(pos x).mpr hm, fun h hh => by cases hh⟩⟩⟩
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨⟨r, hr, v, hv, hvx⟩, hn⟩ := (mem_mc x).mp hx
    exact ⟨.inr ⟨r, hr, v, x, hv, hvx, rfl⟩, fun ⟨h1, _⟩ => hn ((pos x).mp h1)⟩

/-- A mandatory is judged over the players of its noun's roles, filed as instances or not: p1 plays a role of Person,
and no fact files it as a Person, so the mandatory that each Person was born in some Country is offended at p1. -/
theorem mandatory_over_players (k : List String) :
    k ∈ countViol [("Person has Name", ["p1", "Ann"])]
      (mcCount ([("Person has Name", 0)], "Person was born in Country", 0)) ↔ k = ["p1"] := by
  have h : mcSpec [("Person has Name", ["p1", "Ann"])] [("Person has Name", 0)] "Person was born in Country" 0 =
      ["p1"] := by decide
  rw [mcs_viol]
  simp [h]

/-! ## Membership tests -/

/-- A membership test's join as Definition 6 reads it: its said legs, then its denied ones, every variable of its
consequent and of its comparisons occurring in a said leg. -/
def SaidFirst (q : Join.JRule) (said denied : List Join.Leg) : Prop :=
  q.legs = said ++ denied ∧ (∀ l ∈ said, l.neg = false) ∧ (∀ l ∈ denied, l.neg = true) ∧
    Join.Safe { q with legs := said }

namespace Join

/-- Denied legs joined in keep the assignments no fact of each matches. -/
theorem fold_denied {P : List Fact} : ∀ (ds : List Leg) (E : List Env), (∀ l ∈ ds, l.neg = true) →
    ds.foldl (step P) E = E.filter fun e => ds.all fun l => (ofType P l.ft).all fun v => (matchArgs e l.args v).isNone
  | [], E, _ => by simp only [List.foldl_nil, List.all_nil]; exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | l :: ds, E, h => by
    rw [List.foldl_cons, fold_denied ds _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [step, h l List.mem_cons_self, ite_true, List.filter_filter, List.all_cons]
    congr 1
    funext e
    exact Bool.and_comm _ _

/-- An assignment that gives an argument list its values binds each of its variables. -/
theorem mapM_inst_isSome {e : Env} : ∀ {as : List Arg} {vs : List String},
    as.mapM (inst e) = some vs → ∀ i ∈ vars as, (e.lookup i).isSome
  | [], _, _, i, hi => by simp [vars] at hi
  | a :: as, vs, h, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases h1 : inst e a with
    | none => rw [h1] at h; simp at h
    | some v =>
      cases h2 : as.mapM (inst e) with
      | none => rw [h1, h2] at h; simp at h
      | some ws =>
        cases a with
        | var j =>
          simp only [vars, List.filterMap_cons, List.mem_cons] at hi
          rcases hi with rfl | hi
          · simp only [inst] at h1; simp [h1]
          · exact mapM_inst_isSome h2 i hi
        | val c =>
          simp only [vars, List.filterMap_cons] at hi
          exact mapM_inst_isSome h2 i hi

/-- An assignment binds only variables of which D holds. -/
def BindsIn (D : Nat → Prop) (e : Env) : Prop := ∀ i w, e.lookup i = some w → D i

/-- Matching an argument binds at most its own variable. -/
theorem matchArg_bindsIn {D : Nat → Prop} {e e' : Env} {a : Arg} {v : String} (h : matchArg e a v = some e')
    (he : BindsIn D e) (ha : ∀ i, a = .var i → D i) : BindsIn D e' := by
  cases a with
  | var j =>
    simp only [matchArg] at h
    split at h
    · split at h
      · cases h; exact he
      · cases h
    · cases h
      intro i w hi
      rw [lookup_cons] at hi
      by_cases hij : i = j
      · exact ha i (by rw [hij])
      · simp only [hij, ↓reduceIte] at hi; exact he i w hi
  | val c =>
    simp only [matchArg] at h
    split at h
    · cases h; exact he
    · cases h

/-- Matching an argument list binds at most its variables. -/
theorem matchArgs_bindsIn {D : Nat → Prop} : ∀ {e e' : Env} {as : List Arg} {vs : List String},
    matchArgs e as vs = some e' → BindsIn D e → (∀ i ∈ vars as, D i) → BindsIn D e'
  | e, e', [], [], h, he, _ => by simp [matchArgs] at h; subst h; exact he
  | e, e', a :: as, v :: vs, h, he, hd => by
    simp only [matchArgs] at h
    cases h1 : matchArg e a v with
    | none => rw [h1] at h; simp at h
    | some e1 =>
      rw [h1, Option.bind_some] at h
      have hv : ∀ i ∈ vars as, D i := by
        intro i hi
        apply hd i
        cases a with
        | var j => simp only [vars, List.filterMap_cons, List.mem_cons] at hi ⊢; exact Or.inr hi
        | val c => simp only [vars, List.filterMap_cons] at hi ⊢; exact hi
      refine matchArgs_bindsIn h (matchArg_bindsIn h1 he fun i hi => hd i ?_) hv
      subst hi
      simp [vars]
  | _, _, [], _ :: _, h, _, _ => by simp [matchArgs] at h
  | _, _, _ :: _, [], h, _, _ => by simp [matchArgs] at h

/-- Said legs joined in bind at most their variables beside those bound before. -/
theorem fold_bindsIn {P : List Fact} {D : Nat → Prop} : ∀ (legs : List Leg) (envs : List Env),
    (∀ l ∈ legs, l.neg = false) → (∀ l ∈ legs, ∀ i ∈ vars l.args, D i) → (∀ e ∈ envs, BindsIn D e) →
    ∀ e' ∈ legs.foldl (step P) envs, BindsIn D e'
  | [], _, _, _, he, e', h => he e' h
  | l :: ls, envs, hp, hd, he, e', h => by
    refine fold_bindsIn ls (step P envs l) (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hd x (List.mem_cons_of_mem _ hx)) ?_ e' h
    intro e1 he1
    obtain ⟨e, he0, v, -, hm⟩ := (mem_step_pos (hp l List.mem_cons_self)).mp he1
    exact matchArgs_bindsIn hm (he e he0) (hd l List.mem_cons_self)

end Join

/-- What a join whose said legs come first derives: the consequent under each assignment that makes its said legs facts
of P and passes its comparisons, where no assignment agreeing with it on the said legs' variables makes a denied leg a
fact of P. A denied leg's own variables are read inside its negation. -/
theorem mem_derive_saidFirst {P : List Fact} {q : Join.JRule} {said denied : List Join.Leg}
    (hq : SaidFirst q said denied) (f : Fact) :
    f ∈ Join.derive P q ↔ ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
      (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
        (l.ft, l.args.map (Join.ev τ)) ∉ P) ∧
      (∀ c ∈ q.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (q.head, q.out.map (Join.ev σ)) := by
  obtain ⟨hl, hp, hn, hs⟩ := hq
  have henv : Join.envsOf P q.legs = (Join.envsOf P said).filter fun e => denied.all fun l =>
      (ofType P l.ft).all fun v => (Join.matchArgs e l.args v).isNone := by
    rw [Join.envsOf, hl, List.foldl_append, Join.fold_denied denied _ hn]
    rfl
  constructor
  · intro h
    simp only [Join.derive, List.mem_filterMap] at h
    obtain ⟨e', he', hf⟩ := h
    rw [henv, List.mem_filter] at he'
    obtain ⟨he', hden⟩ := he'
    split at hf
    · rename_i hc
      simp only [Option.map_eq_some_iff] at hf
      obtain ⟨vs, hvs, rfl⟩ := hf
      obtain ⟨_, _, _, hall⟩ := Join.fold_sound said [[]] hp e' he'
      refine ⟨Join.total e', ?_, ?_, Join.cmpsOk_sound hc, by rw [Join.map_ev_total hvs]⟩
      · intro l hl'
        obtain ⟨v, hv, hP⟩ := hall l hl'
        rw [Join.map_ev_total hv]
        exact hP
      · intro l hl' τ hτ hP
        have hag : Join.Agrees τ e' := by
          intro i w hi
          obtain ⟨l', hl'', hil⟩ := Join.fold_bindsIn (D := fun i => ∃ l ∈ said, i ∈ Join.vars l.args) said [[]] hp
            (fun l' hl'' i hi => ⟨l', hl'', hi⟩) (by intro e he i w h; simp at he; subst he; simp at h) e' he' i w hi
          rw [hτ l' hl'' i hil]
          simp [Join.total, hi]
        obtain ⟨e'', hm, -⟩ := Join.matchArgs_complete hag l.args
        have hno := List.all_eq_true.mp (List.all_eq_true.mp hden l hl') _ (mem_ofType.mpr hP)
        rw [hm] at hno
        simp at hno
    · cases hf
  · rintro ⟨σ, hsd, hdn, hcs, rfl⟩
    obtain ⟨e', he', ha', _, hb'⟩ := Join.fold_complete said [[]] hp hsd [] (List.mem_singleton_self _)
      (by intro i w h; simp at h)
    have hden : (denied.all fun l => (ofType P l.ft).all fun v => (Join.matchArgs e' l.args v).isNone) = true := by
      apply List.all_eq_true.mpr
      intro l hl'
      apply List.all_eq_true.mpr
      intro v hv
      cases hm : Join.matchArgs e' l.args v with
      | none => rfl
      | some e'' =>
        exfalso
        obtain ⟨hx, hvs⟩ := Join.matchArgs_sound hm
        refine hdn l hl' (Join.total e'') (fun l' hl'' i hi => ?_) ?_
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb' l' hl'' i hi)
          rw [ha' i w hw]
          simp [Join.total, hx i w hw]
        · rw [Join.map_ev_total hvs]
          exact mem_ofType.mp hv
    have bound : ∀ (a : Join.Arg) (c : Join.Comp), c ∈ q.cmps → (∀ i ∈ Join.vars [a], i ∈ Join.vars [c.a, c.b]) →
        Join.inst e' a = some (Join.ev σ a) := by
      intro a c hc hsub
      apply Join.inst_bound ha' a
      intro i hi
      obtain ⟨l, hlm, hil⟩ := hs.2 c hc i (hsub i hi)
      exact hb' l hlm i hil
    have hok : Join.cmpsOk e' q.cmps = true := by
      apply List.all_eq_true.mpr
      intro c hc
      rw [bound c.a c hc (fun i hi => Join.vars_pair hi), bound c.b c hc (fun i hi => Join.vars_pair' hi)]
      exact hcs c hc
    simp only [Join.derive, List.mem_filterMap]
    refine ⟨e', by rw [henv, List.mem_filter]; exact ⟨he', hden⟩, ?_⟩
    simp only [hok, ↓reduceIte]
    rw [Join.mapM_inst_bound ha' q.out ?_]
    · rfl
    intro i hi
    obtain ⟨l, hlm, hil⟩ := hs.1 i hi
    exact hb' l hlm i hil

/-- Definition 6 for a membership test: the bindings its join leaves over the population beside the literal relations
lits (a value constraint's values): the population's facts of no fact type a literal fact is of, then the literal facts
(withLits), so the relations are the schema's alone. -/
def denialViol (P lits : List Fact) (q : Join.JRule) : List Fact := Join.derive (withLits lits P) q

theorem mem_denialViol {P lits : List Fact} {q : Join.JRule} {said denied : List Join.Leg}
    (hq : SaidFirst q said denied) (f : Fact) :
    f ∈ denialViol P lits q ↔ ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ withLits lits P) ∧
      (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
        (l.ft, l.args.map (Join.ev τ)) ∉ withLits lits P) ∧
      (∀ c ∈ q.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (q.head, q.out.map (Join.ev σ)) :=
  mem_derive_saidFirst hq f

/-- The app's validation is the two families': no key offends its uniqueness and mandatory constraints' counts, its
membership tests' joins answer no binding over the population beside the schema's literal relations, no key of an
external uniqueness offends its count over the rows of its join, and no binding of a join subset's antecedent misses
its consequent. -/
theorem validSpec_families (S : CSchema) (P : List Fact) :
    validSpec S P = (((S.ucs.map ucCount ++ S.mcs.map mcCount).all fun c => (countViol P c).isEmpty) &&
      (S.tests.all fun q => (denialViol P S.lits q).isEmpty) &&
        (S.xucs.all fun x => (countViol (Join.derive P x) (ucCount (x.head, xucKs x))).isEmpty) &&
          S.subs.all fun s => (subViol P s).isEmpty) := by
  simp only [validSpec, List.all_append, List.all_map, Function.comp_def, ucs_count, mcs_count, denialViol]
  congr 2
  apply List.all_congr rfl
  exact fun x => ucs_count _ (x.head, xucKs x)

/-- Over an assignment its said legs leave, a join's consequent and comparisons, whose variables the said legs bind,
read the same in every extension of it. -/
theorem out_ext {P : List Fact} {q : Join.JRule} {said : List Join.Leg}
    (hp : ∀ l ∈ said, l.neg = false) (hs : Join.Safe { q with legs := said })
    {e e' : Join.Env} (he : e ∈ Join.envsOf P said) (hx : Join.Ext e e') :
    (if Join.cmpsOk e' q.cmps then (q.out.mapM (Join.inst e')).map (q.head, ·) else none) =
      (if Join.cmpsOk e q.cmps then (q.out.mapM (Join.inst e)).map (q.head, ·) else none) := by
  obtain ⟨_, _, _, hall⟩ := Join.fold_sound said [[]] hp e he
  have hbound : ∀ l ∈ said, ∀ i ∈ Join.vars l.args, (e.lookup i).isSome := by
    intro l hl i hi
    obtain ⟨v, hv, -⟩ := hall l hl
    exact Join.mapM_inst_isSome hv i hi
  have ha : Join.Agrees (Join.total e) e := fun i w h => by simp [Join.total, h]
  have hout : q.out.mapM (Join.inst e') = q.out.mapM (Join.inst e) := by
    have h1 := Join.mapM_inst_bound ha q.out (fun i hi => by
      obtain ⟨l, hl, hil⟩ := hs.1 i hi
      exact hbound l hl i hil)
    rw [h1, Join.mapM_inst_ext hx h1]
  have hc : ∀ c ∈ q.cmps, ∀ a ∈ [c.a, c.b], Join.inst e' a = Join.inst e a := by
    intro c hcm a ha'
    have hb : ∀ i ∈ Join.vars [a], (e.lookup i).isSome := by
      intro i hi
      have hi2 : i ∈ Join.vars [c.a, c.b] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl
        · exact Join.vars_pair hi
        · exact Join.vars_pair' hi
      obtain ⟨l, hl, hil⟩ := hs.2 c hcm i hi2
      exact hbound l hl i hil
    have h1 := Join.inst_bound ha a hb
    rw [h1, Join.inst_ext hx h1]
  have hcmp : Join.cmpsOk e' q.cmps = Join.cmpsOk e q.cmps := by
    apply Bool.eq_iff_iff.mpr
    simp only [Join.cmpsOk, List.all_eq_true]
    constructor
    · intro h c hcm
      have := h c hcm
      rwa [hc c hcm c.a (by simp), hc c hcm c.b (by simp)] at this
    · intro h c hcm
      have := h c hcm
      rwa [hc c hcm c.a (by simp), hc c hcm c.b (by simp)]
  rw [hcmp, hout]

/-- Polarity is the only parameter between a subset test and the exclusion test of one target: over the same source,
the bindings no fact of the target matches and those some fact of it matches are together the source's. -/
theorem polarity_split {P : List Fact} {q : Join.JRule} {said : List Join.Leg} {t : Join.Leg}
    (hp : ∀ l ∈ said, l.neg = false) (hs : Join.Safe { q with legs := said }) (f : Fact) :
    (f ∈ Join.derive P { q with legs := said ++ [{ t with neg := true }] } ∨
      f ∈ Join.derive P { q with legs := said ++ [{ t with neg := false }] }) ↔
      f ∈ Join.derive P { q with legs := said } := by
  have hE : ∀ t' : Join.Leg, Join.envsOf P (said ++ [t']) = Join.step P (Join.envsOf P said) t' := by
    intro t'; simp only [Join.envsOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hn : Join.step P (Join.envsOf P said) { t with neg := true } =
      (Join.envsOf P said).filter fun e => (ofType P t.ft).all fun v => (Join.matchArgs e t.args v).isNone := rfl
  have hq : ∀ e1, e1 ∈ Join.step P (Join.envsOf P said) { t with neg := false } ↔
      ∃ e ∈ Join.envsOf P said, ∃ v ∈ ofType P t.ft, Join.matchArgs e t.args v = some e1 :=
    fun _ => Join.mem_step_pos rfl
  simp only [Join.derive, hE, hn, hq, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro (⟨e, ⟨he, -⟩, hf⟩ | ⟨e', ⟨e, he, v, -, hm⟩, hf⟩)
    · exact ⟨e, he, hf⟩
    · refine ⟨e, he, ?_⟩
      rw [out_ext hp hs he (Join.matchArgs_sound hm).1] at hf
      exact hf
  · rintro ⟨e, he, hf⟩
    by_cases hall : ((ofType P t.ft).all fun v => (Join.matchArgs e t.args v).isNone) = true
    · exact .inl ⟨e, ⟨he, hall⟩, hf⟩
    · obtain ⟨v, hv, hm⟩ : ∃ v ∈ ofType P t.ft, (Join.matchArgs e t.args v).isNone = false :=
        Classical.byContradiction fun hne => hall (List.all_eq_true.mpr fun v hv => by
          cases h : (Join.matchArgs e t.args v).isNone
          · exact absurd ⟨v, hv, h⟩ hne
          · rfl)
      cases hme : Join.matchArgs e t.args v with
      | none => simp [hme] at hm
      | some e' =>
        refine .inr ⟨e', ⟨e, he, v, hv, hme⟩, ?_⟩
        rw [out_ext hp hs he (Join.matchArgs_sound hme).1]
        exact hf


/-! ## The tests a reader reads -/

/-- A test of a schema whose joins are as a reader reads them lists its said legs first, and they bind each variable
its consequent or a comparison reads: its bindings are Definition 6's violations (mem_denialViol). -/
theorem joinsWF_saidFirst {S : CSchema} (h : JoinsWF S) {q : Join.JRule} (hq : q ∈ S.tests) :
    SaidFirst q (q.legs.filter (!·.neg)) (q.legs.filter (·.neg)) := by
  obtain ⟨hl, hs⟩ := h.2.1 q hq
  refine ⟨hl.symm, fun l hl' => ?_, fun l hl' => ?_, hs⟩
  · simpa using (List.mem_filter.mp hl').2
  · simpa using (List.mem_filter.mp hl').2

/-- A join said first with some said and denied legs lists its said legs first, and they bind each variable its
consequent or a comparison reads: the condition JoinsWF asks of a test. -/
theorem saidFirst_testWF {q : Join.JRule} {s d : List Join.Leg} (h : SaidFirst q s d) :
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } := by
  obtain ⟨hl, hs, hd, hsafe⟩ := h
  have h1 : q.legs.filter (!·.neg) = s := by
    rw [hl, List.filter_append, List.filter_eq_self.mpr fun l hl' => by simp [hs l hl'],
      List.filter_eq_nil_iff.mpr fun l hl' => by simp [hd l hl'], List.append_nil]
  have h2 : q.legs.filter (·.neg) = d := by
    rw [hl, List.filter_append, List.filter_eq_nil_iff.mpr fun l hl' => by simp [hs l hl'],
      List.filter_eq_self.mpr fun l hl' => by simp [hd l hl'], List.nil_append]
  refine ⟨?_, ?_⟩
  · show q.legs.filter (!·.neg) ++ q.legs.filter (·.neg) = q.legs
    rw [h1, h2, hl]
  · rw [h1]
    exact hsafe

/-- A said-first join answers the same bindings whatever the order of its said legs and of its denied legs, so the
facts of a schema population, which name a join's legs in no order, give a test one set of bindings. -/
theorem derive_perm {P : List Fact} {q q' : Join.JRule} {s d s' d' : List Join.Leg}
    (hq : SaidFirst q s d) (hq' : SaidFirst q' s' d') (hs : s.Perm s') (hd : d.Perm d')
    (hh : q.head = q'.head) (ho : q.out = q'.out) (hc : q.cmps = q'.cmps) (f : Fact) :
    f ∈ Join.derive P q ↔ f ∈ Join.derive P q' := by
  rw [mem_derive_saidFirst hq, mem_derive_saidFirst hq', hh, ho, hc]
  constructor
  · rintro ⟨σ, h1, h2, h3, h4⟩
    exact ⟨σ, fun l hl => h1 l (hs.mem_iff.mpr hl),
      fun l hl τ hτ => h2 l (hd.mem_iff.mpr hl) τ (fun l' hl' => hτ l' (hs.mem_iff.mp hl')), h3, h4⟩
  · rintro ⟨σ, h1, h2, h3, h4⟩
    exact ⟨σ, fun l hl => h1 l (hs.mem_iff.mp hl),
      fun l hl τ hτ => h2 l (hd.mem_iff.mp hl) τ (fun l' hl' => hτ l' (hs.mem_iff.mpr hl')), h3, h4⟩

end Core
