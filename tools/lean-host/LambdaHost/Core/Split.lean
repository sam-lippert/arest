import LambdaHost.Core.Default

/-! # A population read in parts

A population stands over what was entered by each of its rules on its own (Stands), so it stands by the rules of some
fact types over its facts of the others (Stands.part), and its facts of fact types that read no other stand by the rules
for those alone (Stands.reads). One population does, so either part can be computed without the rest.

A compile that changes the rules of some fact types H is so a change of facts (changed_exact). The rules it leaves are
the same before and after, and by them both stores stand, with their facts of H as entered. What stands of H afterwards
is the model of H's rules over what they read, which is the same in every store that stands by the rules left, whatever
that store holds of H. -/

namespace Core
open Finiteness

/-- A schema's rules and aggregates for the fact types H says. -/
def CSchema.only (S : CSchema) (H : String → Bool) : CSchema :=
  { S with rules := S.rules.filter (H ·.head), aggs := S.aggs.filter (H ·.head) }

/-- The facts of the fact types H says. -/
def factsFor (H : String → Bool) (P : List Fact) : List Fact := P.filter (H ·.1)

/-- The defaults of the fact types H says. -/
def dfltsFor (H : String → Bool) (D : List Dflt) : List Dflt := D.filter (H ·.ft)

theorem mem_factsFor {H : String → Bool} {P : List Fact} {f : Fact} : f ∈ factsFor H P ↔ f ∈ P ∧ H f.1 = true :=
  List.mem_filter

theorem mem_dfltsFor {H : String → Bool} {D : List Dflt} {d : Dflt} : d ∈ dfltsFor H D ↔ d ∈ D ∧ H d.ft = true :=
  List.mem_filter

theorem mem_only_rules {S : CSchema} {H : String → Bool} {r : Join.JRule} :
    r ∈ (S.only H).rules ↔ r ∈ S.rules ∧ H r.head = true := List.mem_filter

theorem mem_only_aggs {S : CSchema} {H : String → Bool} {a : Agg.ARule} :
    a ∈ (S.only H).aggs ↔ a ∈ S.aggs ∧ H a.head = true := List.mem_filter

theorem ofType_factsFor {H : String → Bool} {P : List Fact} {g : String} (h : H g = true) :
    ofType (factsFor H P) g = ofType P g := by
  simp only [ofType, factsFor, List.filter_filter]
  congr 1
  refine List.filter_congr fun f _ => ?_
  by_cases hg : f.1 = g
  · simp [hg, h]
  · simp [hg]

theorem only_stratified {S : CSchema} (h : Stratified S.lv) (H : String → Bool) : Stratified (S.only H).lv := by
  refine (stratB_iff _).mp (stratB_sub (fun r hr => ?_) ((stratB_iff _).mpr h))
  simp only [CSchema.lv, CSchema.only, List.mem_append, List.mem_filter, List.mem_map] at hr ⊢
  rcases hr with hr | ⟨a, ha, he⟩
  · exact .inl hr.1
  · exact .inr ⟨a, ha.1, he⟩

/-- U says, with each fact type, those its rules and aggregates read. -/
def CSchema.Reads (S : CSchema) (U : String → Bool) : Prop :=
  (∀ r ∈ S.rules, U r.head = true → ∀ l ∈ r.legs, U l.ft = true) ∧
    ∀ a ∈ S.aggs, U a.head = true → ∀ l ∈ a.jr.legs, U l.ft = true

/-- An entered fact holds a fact's place among the fact types H says as it does among all. -/
theorem holds_part {H : String → Bool} {D : List Dflt} {P P' : List Fact} {f : Fact} (hf : H f.1 = true)
    (hP : ∀ g, H g.1 = true → (g ∈ P' ↔ g ∈ P)) : Holds (dfltsFor H D) P' f ↔ Holds D P f := by
  constructor
  · rintro ⟨d, hd, he, K, hK, g, hg, hgd, h⟩
    exact ⟨d, (mem_dfltsFor.mp hd).1, he, K, hK, g, (hP g (by rw [hgd, he]; exact hf)).mp hg, hgd, h⟩
  · rintro ⟨d, hd, he, K, hK, g, hg, hgd, h⟩
    exact ⟨d, mem_dfltsFor.mpr ⟨hd, by rw [he]; exact hf⟩, he, K, hK, g,
      (hP g (by rw [hgd, he]; exact hf)).mpr hg, hgd, h⟩

/-- A population stands by the rules of some fact types over what was entered of them and its facts of the others. -/
theorem Stands.part {S : CSchema} {D : List Dflt} {P M : List Fact} (h : Stands S D P M) (H : String → Bool) :
    Stands (S.only H) (dfltsFor H D) (factsFor H P ++ factsFor (!H ·) M) M := by
  have hP : ∀ g : Fact, H g.1 = true → (g ∈ factsFor H P ++ factsFor (!H ·) M ↔ g ∈ P) := fun g hg => by
    simp [mem_factsFor, hg]
  have hother : ∀ {f : Fact}, f ∈ M → H f.1 = false → f ∈ factsFor H P ++ factsFor (!H ·) M := fun hf hn =>
    List.mem_append_right _ (mem_factsFor.mpr ⟨hf, by simp [hn]⟩)
  refine ⟨fun f hf => ?_, fun r hr f hf => ?_, fun a ha => h.aggs a (mem_only_aggs.mp ha).1, fun f hf => ?_⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact h.base f (mem_factsFor.mp hf).1
    · exact (mem_factsFor.mp hf).1
  · obtain ⟨hr, hH⟩ := mem_only_rules.mp hr
    exact (h.rules r hr f hf).imp id (holds_part (by rw [(derive_shape hf).1]; exact hH) hP).mpr
  · have hd := h.least f hf
    induction hd with
    | @entered f he =>
      cases hH : H f.1
      · exact .entered (hother hf hH)
      · exact .entered ((hP f hH).mpr he)
    | @rule r f Q hr _ hQM hn hfd hh ihQ =>
      have hhd := (derive_shape hfd).1
      cases hH : H f.1
      · exact .entered (hother hf hH)
      · exact .rule Q (mem_only_rules.mpr ⟨hr, hhd ▸ hH⟩) (fun q hq => ihQ q hq (hQM q hq)) hQM hn hfd
          fun hp => hh ((holds_part hH hP).mp hp)
    | @agg a f ha hfd =>
      cases hH : H f.1
      · exact .entered (hother hf hH)
      · exact .agg (mem_only_aggs.mpr ⟨ha, Agg.derive_head hfd ▸ hH⟩) hfd

/-- Of fact types that read no other, a population's facts stand by the rules for those alone. -/
theorem Stands.reads {S : CSchema} {D : List Dflt} {P M : List Fact} (h : Stands S D P M) {U : String → Bool}
    (hU : S.Reads U) : Stands (S.only U) (dfltsFor U D) (factsFor U P) (factsFor U M) := by
  have hP : ∀ g : Fact, U g.1 = true → (g ∈ factsFor U P ↔ g ∈ P) := fun g hg => by simp [mem_factsFor, hg]
  have hr' : ∀ r ∈ S.rules, U r.head = true → ∀ Q, Join.derive (factsFor U Q) r = Join.derive Q r :=
    fun r hr hd Q => Join.derive_congr fun l hl => ofType_factsFor (hU.1 r hr hd l hl)
  have ha' : ∀ a ∈ S.aggs, U a.head = true → a.derive (factsFor U M) = a.derive M :=
    fun a ha hd => Agg.derive_congr (Join.derive_congr fun l hl => ofType_factsFor (hU.2 a ha hd l hl))
  refine ⟨fun f hf => ?_, fun r hr f hf => ?_, fun a ha f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨hf, hd⟩ := mem_factsFor.mp hf
    exact mem_factsFor.mpr ⟨h.base f hf, hd⟩
  · obtain ⟨hr, hd⟩ := mem_only_rules.mp hr
    rw [hr' r hr hd] at hf
    have hfU : U f.1 = true := by rw [(derive_shape hf).1]; exact hd
    exact (h.rules r hr f hf).imp (fun h => mem_factsFor.mpr ⟨h, hfU⟩) (holds_part hfU hP).mpr
  · obtain ⟨ha, hd⟩ := mem_only_aggs.mp ha
    rw [ha' a ha hd] at hf
    exact mem_factsFor.mpr ⟨h.aggs a ha f hf, by rw [Agg.derive_head hf]; exact hd⟩
  · obtain ⟨hfM, hfU⟩ := mem_factsFor.mp hf
    clear hf
    have hd := h.least f hfM
    clear hfM
    induction hd with
    | @entered f he => exact .entered ((hP f hfU).mpr he)
    | @rule r f Q hr _ hQM hn hfd hh ihQ =>
      have hd : U r.head = true := by rw [← (derive_shape hfd).1]; exact hfU
      refine .rule (factsFor U Q) (mem_only_rules.mpr ⟨hr, hd⟩) (fun q hq => ?_) (fun q hq => ?_)
        (fun l hl hneg v hv => ?_) (by rw [hr' r hr hd]; exact hfd) fun hp => hh ((holds_part hfU hP).mp hp)
      · obtain ⟨hq, hqU⟩ := mem_factsFor.mp hq
        exact ihQ q hq hqU
      · obtain ⟨hq, hqU⟩ := mem_factsFor.mp hq
        exact mem_factsFor.mpr ⟨hQM q hq, hqU⟩
      · obtain ⟨hv, hvU⟩ := mem_factsFor.mp hv
        exact mem_factsFor.mpr ⟨hn l hl hneg v hv, hvU⟩
    | @agg a f ha hfd =>
      have hd : U a.head = true := by rw [← Agg.derive_head hfd]; exact hfU
      exact .agg (mem_only_aggs.mpr ⟨ha, hd⟩) (by rw [ha' a ha hd]; exact hfd)

/-- What stands is said by which rules, aggregates and defaults there are and which facts were entered, in any order. -/
theorem Stands.congr {S S' : CSchema} {D D' : List Dflt} {P P' M : List Fact} (h : Stands S D P M)
    (hr : ∀ r, r ∈ S'.rules ↔ r ∈ S.rules) (ha : ∀ a, a ∈ S'.aggs ↔ a ∈ S.aggs) (hd : ∀ d, d ∈ D' ↔ d ∈ D)
    (hP : Same P' P) : Stands S' D' P' M := by
  have hh : ∀ f, Holds D' P' f ↔ Holds D P f := fun f => by simp only [Holds, hd, hP _]
  refine ⟨fun f hf => h.base f ((hP f).mp hf), fun r h' f hf => (h.rules r ((hr r).mp h') f hf).imp id (hh f).mpr,
    fun a h' => h.aggs a ((ha a).mp h'), fun f hf => ?_⟩
  induction h.least f hf with
  | entered h => exact .entered ((hP _).mpr h)
  | rule Q h' _ hQM hn hfd hno ihQ =>
    exact .rule Q ((hr _).mpr h') (fun q hq => ihQ q hq (hQM q hq)) hQM hn hfd fun h => hno ((hh _).mp h)
  | agg h' hfd => exact .agg ((ha _).mpr h') hfd

/-- A store stands as well over more of the facts it holds, where its facts keep the keys. -/
theorem Stands.also {S : CSchema} {D : List Dflt} {P Q M : List Fact} (h : Stands S D P M) (hk : KeysHold D M)
    (hQ : Sub Q M) : Stands S D (P ++ Q) M := by
  have hPQ : Sub (P ++ Q) M := fun f hf => (List.mem_append.mp hf).elim (h.base f) (hQ f)
  refine ⟨hPQ, fun r hr f hf => (h.rules r hr f hf).imp id fun ⟨d, hd, he, K, hK, g, hg, hgd, ha⟩ =>
    ⟨d, hd, he, K, hK, g, List.mem_append_left _ hg, hgd, ha⟩, h.aggs, fun f hf => ?_⟩
  induction h.least f hf with
  | entered h => exact .entered (List.mem_append_left _ h)
  | @rule r f Qs hr _ hQM hn hfd _ ih =>
    by_cases hh : Holds D (P ++ Q) f
    · obtain ⟨d, hd, he, K, hK, g, hg, hgd, ha⟩ := hh
      exact .entered (hk d hd K hK g (hPQ g hg) f hf hgd he.symm ha ▸ hg)
    · exact .rule Qs hr (fun q hq => ih q hq (hQM q hq)) hQM hn hfd hh
  | agg ha hfd => exact .agg ha hfd

/-! ## Some fact types' rules, computed on their own -/

/-- H's rules read H and R, and U holds R with all it reads, and none of H. -/
structure Apart (S : CSchema) (H R U : String → Bool) : Prop where
  legs : ∀ r ∈ S.rules, H r.head = true → ∀ l ∈ r.legs, H l.ft = true ∨ R l.ft = true
  folds : ∀ a ∈ S.aggs, H a.head = true → ∀ l ∈ a.jr.legs, H l.ft = true ∨ R l.ft = true
  below : ∀ g, R g = true → U g = true
  reads : S.Reads U
  none : ∀ g, U g = true → H g = false

theorem fresh_part {S : CSchema} {D : List Dflt} (h : Fresh S D) (H : String → Bool) :
    Fresh (S.only H) (dfltsFor H D) where
  once d hd d' hd' := h.once d (mem_dfltsFor.mp hd).1 d' (mem_dfltsFor.mp hd').1
  apart d hd d' hd' := h.apart d (mem_dfltsFor.mp hd).1 d' (mem_dfltsFor.mp hd').1
  other d hd d' hd' := h.other d (mem_dfltsFor.mp hd).1 d' (mem_dfltsFor.mp hd').1
  free d hd r hr := h.free d (mem_dfltsFor.mp hd).1 r (by
    rcases List.mem_append.mp hr with hr | hr
    · exact rule_lv (mem_only_rules.mp hr).1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      exact stand_lv (mem_only_aggs.mp ha).1)
  arity d hd r hr := h.arity d (mem_dfltsFor.mp hd).1 r (mem_only_rules.mp hr).1
  rules d hd a ha := h.rules d (mem_dfltsFor.mp hd).1 a (mem_only_aggs.mp ha).1

/-- What a population holds of the fact types H is the model of H's rules over what was entered of them and its facts of
those they read. -/
theorem part_model {S : CSchema} {D : List Dflt} {P M : List Fact} {H R U : String → Bool} (hst : Stratified S.lv)
    (hs : ∀ a ∈ S.aggs, a.Sym) (hf : Fresh S D) (h : Stands S D P M) (hM : Entries D M) (hA : Apart S H R U) :
    Same (factsFor H (defaultModel (S.only H) (dfltsFor H D) (factsFor R M ++ factsFor H P))) (factsFor H M) := by
  let W := fun g => H g || R g
  have hRH : ∀ g, R g = true → H g = false := fun g hg => hA.none g (hA.below g hg)
  have hreads : (S.only H).Reads W :=
    ⟨fun r hr _ l hl => by simpa [W] using hA.legs r (mem_only_rules.mp hr).1 (mem_only_rules.mp hr).2 l hl,
     fun a ha _ l hl => by simpa [W] using hA.folds a (mem_only_aggs.mp ha).1 (mem_only_aggs.mp ha).2 l hl⟩
  have h1 := ((h.part H).reads hreads).congr (S' := S.only H) (D' := dfltsFor H D)
    (P' := factsFor R M ++ factsFor H P)
    (fun r => by simp only [mem_only_rules, W]; simp +contextual)
    (fun a => by simp only [mem_only_aggs, W]; simp +contextual)
    (fun d => by simp only [mem_dfltsFor, W]; simp +contextual) fun f => by
      simp only [List.mem_append, mem_factsFor, W, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · rintro (⟨hf, hR⟩ | ⟨hf, hH⟩)
        · exact ⟨.inr ⟨hf, hRH _ hR⟩, .inr hR⟩
        · exact ⟨.inl ⟨hf, hH⟩, .inl hH⟩
      · rintro ⟨⟨hf, hH⟩ | ⟨hf, hH⟩, h⟩
        · exact .inr ⟨hf, hH⟩
        · exact .inl ⟨hf, h.resolve_left (by simp [hH])⟩
  have hE : Entries (dfltsFor H D) (factsFor R M ++ factsFor H P) := fun f hf' d hd => by
    refine hM f ?_ d (mem_dfltsFor.mp hd).1
    rcases List.mem_append.mp hf' with hf' | hf'
    · exact (mem_factsFor.mp hf').1
    · exact h.base f (mem_factsFor.mp hf').1
  have hfH := fresh_part hf H
  have h2 := defaultModel_stands hfH hE (stratified_marked hfH (only_stratified hst H))
  have := stands_unique (only_stratified hst H) (fun a ha => hs a (mem_only_aggs.mp ha).1) h2 h1
  intro f
  simp only [mem_factsFor, this f, W, Bool.or_eq_true]
  exact ⟨fun ⟨⟨h, _⟩, hH⟩ => ⟨h, hH⟩, fun ⟨h, hH⟩ => ⟨⟨h, .inl hH⟩, hH⟩⟩

/-- Stores that stand by the rules but H's hold the same facts of the fact types below H, whatever each holds of H. -/
theorem below_same {S : CSchema} {D : List Dflt} {P M X : List Fact} {H R U : String → Bool} (hst : Stratified S.lv)
    (hs : ∀ a ∈ S.aggs, a.Sym) (h : Stands S D P M) (hA : Apart S H R U)
    (hX : Stands (S.only (!H ·)) (dfltsFor (!H ·) D) (factsFor (!H ·) P ++ factsFor H X) X) :
    Same (factsFor U X) (factsFor U M) := by
  have hUH := hA.none
  have h1 := h.reads hA.reads
  have h2 := (hX.reads (U := U) ⟨fun r hr => hA.reads.1 r (mem_only_rules.mp hr).1,
      fun a ha => hA.reads.2 a (mem_only_aggs.mp ha).1⟩).congr (S' := S.only U) (D' := dfltsFor U D) (P' := factsFor U P)
    (fun r => by
      simp only [mem_only_rules]
      exact ⟨fun ⟨h, hU⟩ => ⟨⟨h, by simp [hUH _ hU]⟩, hU⟩, fun ⟨⟨h, _⟩, hU⟩ => ⟨h, hU⟩⟩)
    (fun a => by
      simp only [mem_only_aggs]
      exact ⟨fun ⟨h, hU⟩ => ⟨⟨h, by simp [hUH _ hU]⟩, hU⟩, fun ⟨⟨h, _⟩, hU⟩ => ⟨h, hU⟩⟩)
    (fun d => by
      simp only [mem_dfltsFor]
      exact ⟨fun ⟨h, hU⟩ => ⟨⟨h, by simp [hUH _ hU]⟩, hU⟩, fun ⟨⟨h, _⟩, hU⟩ => ⟨h, hU⟩⟩) fun f => by
      simp only [mem_factsFor, List.mem_append]
      constructor
      · rintro ⟨h, hU⟩
        exact ⟨.inl ⟨h, by simp [hUH _ hU]⟩, hU⟩
      · rintro ⟨⟨h, _⟩ | ⟨_, hH⟩, hU⟩
        · exact ⟨h, hU⟩
        · rw [hUH _ hU] at hH; cases hH
  exact stands_unique (only_stratified hst U) (fun a ha => hs a (mem_only_aggs.mp ha).1) h2 h1

/-! ## What a schema's rules read -/

/-- The fact types a rule or an aggregate reads. -/
def readsOf (S : CSchema) : List String :=
  (S.rules.flatMap (·.legs.map (·.ft)) ++ S.aggs.flatMap (·.jr.legs.map (·.ft))).eraseDups

/-- The fact types reached from some along the edges. -/
def closeOver (edges : Std.HashMap String (List String)) (from_ : List String) : Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := .ofList from_
  let mut todo := from_
  for _ in [0:edges.size + from_.length + 1] do
    if todo.isEmpty then break
    let mut next := []
    for k in todo do
      for h in edges.getD k [] do
        if !seen.contains h then
          seen := seen.insert h
          next := h :: next
    todo := next
  return seen

def along (es : List (String × String)) : Std.HashMap String (List String) :=
  es.foldl (fun m (a, b) => m.insert a (b :: m.getD a [])) {}

/-- Each fact type a schema's rules read, with those its rules derive from it. -/
def edges (S : CSchema) : List (String × String) :=
  S.rules.flatMap (fun r => r.legs.map fun l => (l.ft, r.head)) ++
    S.aggs.flatMap fun a => a.jr.legs.map fun l => (l.ft, a.head)

/-- Each fact type to those its rules read. -/
def upward (S : CSchema) : Std.HashMap String (List String) := along ((edges S).map fun (a, b) => (b, a))

/-! ## A compile as a change of facts -/

/-- Two compiles have the same rules, aggregates and defaults for each fact type but H's. -/
structure AlikeBut (H : String → Bool) (S S' : CSchema) (D D' : List Dflt) : Prop where
  rules : ∀ r, H r.head = false → (r ∈ S.rules ↔ r ∈ S'.rules)
  aggs : ∀ a, H a.head = false → (a ∈ S.aggs ↔ a ∈ S'.aggs)
  dflts : ∀ d, H d.ft = false → (d ∈ D ↔ d ∈ D')

/-- A store M of the compile before, by S over P, and what the next compile, by S', has stand over P'. By the rules both
have, M stands with its facts of H as entered, and so does the store of the next compile, M'. In every store X that so
stands over P', the model of H's new rules over the facts X holds of those they read, and what was entered of H, holds
M' 's facts of H. So M becomes M' by two changes of facts, of what was entered and of H, to a store of the rules both
compiles have. -/
theorem changed_exact {S S' : CSchema} {D D' : List Dflt} {P P' M : List Fact} {H R U : String → Bool}
    (hst : Stratified S'.lv) (hs : ∀ a ∈ S'.aggs, a.Sym) (hf : Fresh S' D') (hE : Entries D' P')
    (hB : AlikeBut H S S' D D') (hA : Apart S' H R U) (hM : Stands S D P M) :
    let kept := S'.only (!H ·); let dflts := dfltsFor (!H ·) D'; let M' := defaultModel S' D' P'
    Stands kept dflts (factsFor (!H ·) P ++ factsFor H M) M ∧
    Stands kept dflts (factsFor (!H ·) P' ++ factsFor H M') M' ∧
    ∀ X, Stands kept dflts (factsFor (!H ·) P' ++ factsFor H X) X →
      Same (factsFor H (defaultModel (S'.only H) (dfltsFor H D') (factsFor R X ++ factsFor H P'))) (factsFor H M') := by
  intro kept dflts M'
  have hM' : Stands S' D' P' M' := defaultModel_stands hf hE (stratified_marked hf hst)
  have hM'E : Entries D' M' := defaultModel_entries hf hE hst
  have hnn : ∀ N : List Fact, factsFor (fun g => !(!H g)) N = factsFor H N := fun N => by simp [factsFor]
  refine ⟨?_, ?_, fun X hX => ?_⟩
  · have := hM.part (!H ·)
    rw [hnn] at this
    refine this.congr (fun r => ?_) (fun a => ?_) (fun d => ?_) fun _ => Iff.rfl
    · simp only [kept, mem_only_rules, Bool.not_eq_true']
      exact ⟨fun ⟨h, hH⟩ => ⟨(hB.rules r hH).mpr h, hH⟩, fun ⟨h, hH⟩ => ⟨(hB.rules r hH).mp h, hH⟩⟩
    · simp only [kept, mem_only_aggs, Bool.not_eq_true']
      exact ⟨fun ⟨h, hH⟩ => ⟨(hB.aggs a hH).mpr h, hH⟩, fun ⟨h, hH⟩ => ⟨(hB.aggs a hH).mp h, hH⟩⟩
    · simp only [dflts, mem_dfltsFor, Bool.not_eq_true']
      exact ⟨fun ⟨h, hH⟩ => ⟨(hB.dflts d hH).mpr h, hH⟩, fun ⟨h, hH⟩ => ⟨(hB.dflts d hH).mp h, hH⟩⟩
  · have := hM'.part (!H ·)
    rwa [hnn] at this
  · have hU := below_same hst hs hM' hA hX
    have hR : Same (factsFor R X ++ factsFor H P') (factsFor R M' ++ factsFor H P') := fun f => by
      simp only [List.mem_append, mem_factsFor]
      refine or_congr ⟨fun ⟨h, hR⟩ => ⟨?_, hR⟩, fun ⟨h, hR⟩ => ⟨?_, hR⟩⟩ Iff.rfl
      · exact (mem_factsFor.mp ((hU f).mp (mem_factsFor.mpr ⟨h, hA.below _ hR⟩))).1
      · exact (mem_factsFor.mp ((hU f).mpr (mem_factsFor.mpr ⟨h, hA.below _ hR⟩))).1
    have hEn : ∀ N, Same N (factsFor R M' ++ factsFor H P') → Entries (dfltsFor H D') N := fun N hN f hf' d hd => by
      refine hM'E f ?_ d (mem_dfltsFor.mp hd).1
      rcases List.mem_append.mp ((hN f).mp hf') with h | h
      · exact (mem_factsFor.mp h).1
      · exact hM'.base f (mem_factsFor.mp h).1
    have hfH := fresh_part hf H
    have hstH := only_stratified hst H
    have hl := defaultModel_stands hfH (hEn _ hR) (stratified_marked hfH hstH)
    have hr := defaultModel_stands hfH (hEn _ (same_refl _)) (stratified_marked hfH hstH)
    have hsame := stands_unique hstH (fun a ha => hs a (mem_only_aggs.mp ha).1)
      (hl.congr (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (same_symm hR)) hr
    exact same_trans (fun f => by simp only [mem_factsFor, hsame f]) (part_model hst hs hf hM' hM'E hA)

end Core
