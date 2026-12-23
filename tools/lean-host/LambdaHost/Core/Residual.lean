import LambdaHost.Core.Stands

/-! # What is left of a schema once its definitions are known

An app holds its own definition as facts: its object types, its constraints and its machines. Extending the schema is a
step that changes those facts, and between two such steps they stand. A rule that reads both the definition and the
business, such as the one that says which transitions an instance may take, can then be worked out as far as the
definition goes. Its legs over the definition are joined once, and each assignment they leave gives a rule of the other
legs with those values in it (residualRule). So a rule becomes one shorter rule for each way the definition satisfies
it, and no rule left reads the definition. An app that supports evolution keeps the definition and its rules beside what
is left, and a step that extends the schema forms what is left anew.

`K` says which fact types are the definition's. Where no rule of the business denies one of them and no aggregate of the
business reads one (Fit), the business facts of the whole schema's model are the model of what is left, over the
business facts entered (residual_stands, residual_model). Where the definition's rules read the definition alone
(Closed), its part of the model is the same whatever is entered about the business, so it is computed once
(static_same). And a population breaks no constraint exactly where its business part breaks none that is left and its
definition none of its own (valid_residual). -/
namespace Core.Residual
open Finiteness Join

/-! ### A rule with some of its variables given -/

/-- An argument with the values an assignment gives. -/
def subArg (e : Env) : Arg → Arg
  | .var i => match e.lookup i with
    | some v => .val v
    | none => .var i
  | .val c => .val c

def subLeg (e : Env) (l : Leg) : Leg := { l with args := l.args.map (subArg e) }
def subComp (e : Env) (c : Comp) : Comp := { c with a := subArg e c.a, b := subArg e c.b }

/-- A rule with the values an assignment gives. -/
def subRule (e : Env) (r : JRule) : JRule :=
  { r with out := r.out.map (subArg e), legs := r.legs.map (subLeg e), cmps := r.cmps.map (subComp e) }

/-- An assignment is the one given and what another binds besides. -/
def Split (e a b : Env) : Prop := ∀ i, a.lookup i = (e.lookup i).or (b.lookup i)

inductive Alike {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none : Alike R none none
  | some {a : α} {b : β} (h : R a b) : Alike R (some a) (some b)

theorem inst_sub {e a b : Env} (h : Split e a b) (x : Arg) : inst a x = inst b (subArg e x) := by
  cases x with
  | val c => rfl
  | var i =>
    have hi := h i
    cases he : e.lookup i with
    | some w => simp only [he, Option.some_or] at hi; simp only [inst, subArg, he, hi]
    | none => simp only [he, Option.none_or] at hi; simp only [inst, subArg, he, hi]

theorem matchArg_sub {e a b : Env} (h : Split e a b) (x : Arg) (v : String) :
    Alike (Split e) (matchArg a x v) (matchArg b (subArg e x) v) := by
  cases x with
  | val c =>
    simp only [matchArg, subArg]
    split
    · exact .some h
    · exact .none
  | var i =>
    have hi := h i
    cases he : e.lookup i with
    | some w =>
      simp only [he, Option.some_or] at hi
      simp only [matchArg, subArg, he, hi]
      split
      · exact .some h
      · exact .none
    | none =>
      simp only [he, Option.none_or] at hi
      simp only [matchArg, subArg, he, hi]
      cases hb : b.lookup i with
      | some w =>
        simp only []
        split
        · exact .some h
        · exact .none
      | none =>
        refine .some fun j => ?_
        rw [lookup_cons, lookup_cons]
        by_cases hj : j = i
        · subst hj; simp [he]
        · simp only [hj, ↓reduceIte]; exact h j

theorem matchArgs_sub {e : Env} : ∀ (as : List Arg) (vs : List String) {a b : Env}, Split e a b →
    Alike (Split e) (matchArgs a as vs) (matchArgs b (as.map (subArg e)) vs)
  | [], [], _, _, h => .some h
  | [], _ :: _, _, _, _ => .none
  | _ :: _, [], _, _, _ => .none
  | x :: as, v :: vs, a, b, h => by
    simp only [List.map_cons, matchArgs]
    match matchArg a x v, matchArg b (subArg e x) v, matchArg_sub h x v with
    | _, _, .none => exact .none
    | _, _, .some h' => exact matchArgs_sub as vs h'

theorem boundB_sub {e a b : Env} (h : Split e a b) (as : List Arg) : boundB a as = boundB b (as.map (subArg e)) := by
  simp only [boundB, List.all_map]
  congr 1
  funext x
  cases x with
  | val c => rfl
  | var i =>
    have hi := h i
    cases he : e.lookup i with
    | some w => simp only [he, Option.some_or] at hi; simp [subArg, he, hi]
    | none => simp only [he, Option.none_or] at hi; simp [subArg, he, hi]

/-- One leg joined to several assignments is it joined to each. -/
theorem step_one {P : List Fact} {E : List Env} {l : Leg} {x : Env} : x ∈ step P E l ↔ ∃ a ∈ E, x ∈ step P [a] l := by
  unfold step
  split
  · simp only [List.mem_filter, List.mem_singleton]
    constructor
    · rintro ⟨h, hc⟩; exact ⟨x, h, rfl, hc⟩
    · rintro ⟨a, h, rfl, hc⟩; exact ⟨h, hc⟩
  · simp only [List.mem_flatMap, List.mem_singleton]
    constructor
    · rintro ⟨a, h, hx⟩; exact ⟨a, h, a, rfl, hx⟩
    · rintro ⟨a, h, _, rfl, hx⟩; exact ⟨_, h, hx⟩

theorem fold_one {P : List Fact} {x : Env} : ∀ (legs : List Leg) (E : List Env),
    x ∈ legs.foldl (step P) E ↔ ∃ a ∈ E, x ∈ legs.foldl (step P) [a]
  | [], E => by simp
  | l :: ls, E => by
    simp only [List.foldl_cons]
    rw [fold_one ls (step P E l)]
    constructor
    · rintro ⟨b, hb, hx⟩
      obtain ⟨a, ha, hb⟩ := step_one.mp hb
      exact ⟨a, ha, (fold_one ls _).mpr ⟨b, hb, hx⟩⟩
    · rintro ⟨a, ha, hx⟩
      obtain ⟨b, hb, hx⟩ := (fold_one ls _).mp hx
      exact ⟨b, step_one.mpr ⟨a, ha, hb⟩, hx⟩

theorem step_sub {P : List Fact} {e a b : Env} (h : Split e a b) (l : Leg) :
    (∀ a' ∈ step P [a] l, ∃ b' ∈ step P [b] (subLeg e l), Split e a' b') ∧
      ∀ b' ∈ step P [b] (subLeg e l), ∃ a' ∈ step P [a] l, Split e a' b' := by
  have hm := fun v => matchArgs_sub l.args v h
  have hsome : ∀ v, (matchArgs a l.args v).isSome = (matchArgs b (l.args.map (subArg e)) v).isSome := fun v => by
    match matchArgs a l.args v, matchArgs b (l.args.map (subArg e)) v, hm v with
    | _, _, .none => rfl
    | _, _, .some _ => rfl
  have hnone : ∀ v, (matchArgs a l.args v).isNone = (matchArgs b (l.args.map (subArg e)) v).isNone := fun v => by
    match matchArgs a l.args v, matchArgs b (l.args.map (subArg e)) v, hm v with
    | _, _, .none => rfl
    | _, _, .some _ => rfl
  have hb := boundB_sub h l.args
  cases hn : l.neg with
  | true =>
    simp only [step, subLeg, hn, ↓reduceIte, List.mem_filter, List.mem_singleton]
    constructor
    · rintro a' ⟨h1, h2⟩
      rw [h1] at h2 ⊢
      exact ⟨b, ⟨rfl, by simpa only [hnone] using h2⟩, h⟩
    · rintro b' ⟨h1, h2⟩
      rw [h1] at h2 ⊢
      exact ⟨a, ⟨rfl, by simpa only [hnone] using h2⟩, h⟩
  | false =>
    simp only [step, subLeg, hn, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hb, hsome]
    cases boundB b (l.args.map (subArg e)) with
    | true =>
      simp only [↓reduceIte]
      split
      · simp only [List.mem_singleton, forall_eq, exists_eq_left]; exact ⟨h, h⟩
      · simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
      constructor
      · rintro a' ⟨v, hv, he⟩
        have := hm v
        rw [he] at this
        cases hb' : matchArgs b (l.args.map (subArg e)) v with
        | none => rw [hb'] at this; cases this
        | some b' => rw [hb'] at this; cases this with | some h' => exact ⟨b', ⟨v, hv, hb'⟩, h'⟩
      · rintro b' ⟨v, hv, he⟩
        have := hm v
        rw [he] at this
        cases ha' : matchArgs a l.args v with
        | none => rw [ha'] at this; cases this
        | some a' => rw [ha'] at this; cases this with | some h' => exact ⟨a', ⟨v, hv, ha'⟩, h'⟩

theorem fold_sub {P : List Fact} {e : Env} : ∀ (legs : List Leg) {a b : Env}, Split e a b →
    (∀ a' ∈ legs.foldl (step P) [a], ∃ b' ∈ (legs.map (subLeg e)).foldl (step P) [b], Split e a' b') ∧
      ∀ b' ∈ (legs.map (subLeg e)).foldl (step P) [b], ∃ a' ∈ legs.foldl (step P) [a], Split e a' b'
  | [], a, b, h => by
    simp only [List.map_nil, List.foldl_nil, List.mem_singleton, forall_eq, exists_eq_left]
    exact ⟨h, h⟩
  | l :: ls, a, b, h => by
    simp only [List.map_cons, List.foldl_cons]
    constructor
    · intro x hx
      obtain ⟨a1, ha1, hx⟩ := (fold_one ls _).mp hx
      obtain ⟨b1, hb1, h1⟩ := (step_sub h l).1 a1 ha1
      obtain ⟨y, hy, h2⟩ := (fold_sub ls h1).1 x hx
      exact ⟨y, (fold_one _ _).mpr ⟨b1, hb1, hy⟩, h2⟩
    · intro y hy
      obtain ⟨b1, hb1, hy⟩ := (fold_one _ _).mp hy
      obtain ⟨a1, ha1, h1⟩ := (step_sub h l).2 b1 hb1
      obtain ⟨x, hx, h2⟩ := (fold_sub ls h1).2 y hy
      exact ⟨x, (fold_one _ _).mpr ⟨a1, ha1, hx⟩, h2⟩

theorem cmpsOk_sub {e a b : Env} (h : Split e a b) (cs : List Comp) : cmpsOk a cs = cmpsOk b (cs.map (subComp e)) := by
  simp only [cmpsOk, List.all_map]
  congr 1
  funext c
  simp only [Function.comp_apply, subComp, inst_sub h]

theorem out_sub {e a b : Env} (h : Split e a b) : ∀ out : List Arg,
    out.mapM (inst a) = (out.map (subArg e)).mapM (inst b)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.mapM_cons, inst_sub h x, out_sub h xs]

/-- **Some legs joined first.** What a rule derives is what is derived by the rules its first legs leave, one for each
assignment they make, with that assignment's values. -/
theorem derive_first {P : List Fact} {h : String} {out : List Arg} {A B : List Leg} {cs : List Comp} {f : Fact} :
    f ∈ derive P ⟨h, out, A ++ B, cs⟩ ↔ ∃ e ∈ envsOf P A, f ∈ derive P (subRule e ⟨h, out, B, cs⟩) := by
  have start : ∀ e : Env, Split e e [] := fun e i => by simp
  simp only [derive, subRule, envsOf, List.foldl_append, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain ⟨e, he, hx⟩ := (fold_one B _).mp hx
    obtain ⟨y, hy, hs⟩ := (fold_sub B (start e)).1 x hx
    exact ⟨e, he, y, hy, by rw [cmpsOk_sub hs, out_sub hs] at hf; exact hf⟩
  · rintro ⟨e, he, y, hy, hf⟩
    obtain ⟨x, hx, hs⟩ := (fold_sub B (start e)).2 y hy
    exact ⟨x, (fold_one B _).mpr ⟨e, he, hx⟩, by rw [cmpsOk_sub hs, out_sub hs]; exact hf⟩

/-- The order of a rule's said legs changes nothing it derives. -/
theorem derive_reorder {P : List Fact} {r r' : JRule} (hh : r'.head = r.head) (ho : r'.out = r.out)
    (hc : r'.cmps = r.cmps) {s s' d : List Leg} (hl : r.legs = s ++ d) (hl' : r'.legs = s' ++ d)
    (hs : ∀ l ∈ s, l.neg = false) (hd : ∀ l ∈ d, l.neg = true) (hm : ∀ l, l ∈ s ↔ l ∈ s') {f : Fact} (hf : f ∈ derive P r) : f ∈ derive P r' := by
  have safe := safe_of_derive hl hs hd hf
  have hs' : ∀ l ∈ s', l.neg = false := fun l hl => hs l ((hm l).mpr hl)
  have safe' : Safe { r' with legs := s' } := by
    refine ⟨fun i hi => ?_, fun c hc' i hi => ?_⟩
    · obtain ⟨l, hl, hi⟩ := safe.1 i (ho ▸ hi)
      exact ⟨l, (hm l).mp hl, hi⟩
    · obtain ⟨l, hl, hi⟩ := safe.2 c (hc ▸ hc') i hi
      exact ⟨l, (hm l).mp hl, hi⟩
  obtain ⟨σ, h1, h2, h3, rfl⟩ := (mem_derive_saidFirst ⟨hl, hs, hd, safe⟩ f).mp hf
  refine (mem_derive_saidFirst ⟨hl', hs', hd, safe'⟩ _).mpr ⟨σ, fun l hl => h1 l ((hm l).mpr hl), ?_, hc ▸ h3, ?_⟩
  · exact fun l hl τ hτ => h2 l hl τ fun l' hl' => hτ l' ((hm l').mp hl')
  · rw [hh, ho]

/-! ### What the definition leaves of a rule -/

/-- A rule's said legs over the definition. -/
def fixed (K : String → Bool) (r : JRule) : List Leg := (saidOf r).filter fun l => K l.ft

/-- A rule's other legs, the said ones first. -/
def rest (K : String → Bool) (r : JRule) : List Leg := (saidOf r).filter (fun l => !K l.ft) ++ negLegs r

/-- The rules a rule leaves over the definition's facts M: one for each assignment that satisfies its legs over it. -/
def residualRule (K : String → Bool) (M : List Fact) (r : JRule) : List JRule :=
  (envsOf M (fixed K r)).map fun e => subRule e { r with legs := rest K r }

/-- What a rule derives, its legs over the definition joined first. -/
theorem derive_residual {K : String → Bool} {P : List Fact} {r : JRule} (hr : saidFirst r.legs = r.legs) {f : Fact} :
    f ∈ derive P r ↔ ∃ e ∈ envsOf P (fixed K r), f ∈ derive P (subRule e { r with legs := rest K r }) := by
  have hm : ∀ l, l ∈ saidOf r ↔ l ∈ fixed K r ++ (saidOf r).filter fun l => !K l.ft := fun l => by
    simp only [fixed, List.mem_append, List.mem_filter]
    cases K l.ft <;> simp
  have hs : ∀ l ∈ fixed K r ++ (saidOf r).filter fun l => !K l.ft, l.neg = false := fun l hl =>
    saidOf_said l ((hm l).mpr hl)
  have hl' : ({ r with legs := fixed K r ++ rest K r } : JRule).legs =
      (fixed K r ++ (saidOf r).filter fun l => !K l.ft) ++ negLegs r := by simp only [rest, List.append_assoc]
  rw [← derive_first (h := r.head) (out := r.out) (A := fixed K r) (B := rest K r) (cs := r.cmps)]
  exact ⟨derive_reorder (r := r) (r' := { r with legs := fixed K r ++ rest K r }) rfl rfl rfl (legs_split hr) hl'
      saidOf_said negLegs_denied hm,
    derive_reorder (r := { r with legs := fixed K r ++ rest K r }) (r' := r) rfl rfl rfl hl' (legs_split hr) hs
      negLegs_denied fun l => (hm l).symm⟩

/-! ### What the definition leaves of a schema -/

/-- The facts of the business: those of no fact type of the definition. -/
def live (K : String → Bool) (P : List Fact) : List Fact := P.filter fun f => !K f.1

theorem mem_live {K : String → Bool} {P : List Fact} {f : Fact} : f ∈ live K P ↔ f ∈ P ∧ K f.1 = false := by
  simp [live]

theorem ofType_live {K : String → Bool} {P : List Fact} {k : String} (h : K k = false) :
    ofType (live K P) k = ofType P k := by
  simp only [ofType, live, List.filter_filter]
  congr 1
  refine List.filter_congr fun f _ => ?_
  by_cases hf : f.1 = k
  · simp [hf, h]
  · simp [hf]

/-- Every leg reads the definition. -/
def within (K : String → Bool) (legs : List Leg) : Bool := legs.all fun l => K l.ft

/-- What the definition leaves of a schema, over the definition's facts M: its rules, aggregates and constraints without
the definition's own, each rule and each test with the legs over the definition worked in. -/
def residual (K : String → Bool) (M : List Fact) (S : CSchema) : CSchema :=
  { S with
    ucs := S.ucs.filter fun u => !K u.1
    mcs := S.mcs.filter fun m => !K m.2.1
    rules := (S.rules.filter fun r => !K r.head).flatMap (residualRule K M)
    tests := (S.tests.filter fun q => !within K q.legs).flatMap (residualRule K M)
    xucs := S.xucs.filter fun x => !within K x.legs
    aggs := S.aggs.filter fun a => !K a.head
    subs := S.subs.filter fun s => !within K (s.1.legs ++ s.2.legs) }

/-- What the business concludes denies nothing of the definition and counts nothing of it, and each rule's denied legs
come last. -/
structure Fit (K : String → Bool) (S : CSchema) : Prop where
  order : ∀ r ∈ S.rules, saidFirst r.legs = r.legs
  denied : ∀ r ∈ S.rules, K r.head = false → ∀ l ∈ r.legs, l.neg = true → K l.ft = false
  folded : ∀ a ∈ S.aggs, K a.head = false → ∀ l ∈ a.jr.legs, K l.ft = false

/-- The conditions, decided. -/
def fitB (K : String → Bool) (S : CSchema) : Bool :=
  (S.rules.all fun r => saidFirst r.legs == r.legs && (K r.head || r.legs.all fun l => !l.neg || !K l.ft)) &&
    S.aggs.all fun a => K a.head || a.jr.legs.all fun l => !K l.ft

theorem fitB_iff {K : String → Bool} {S : CSchema} (h : fitB K S = true) : Fit K S := by
  simp only [fitB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun r hr => (h.1 r hr).1, fun r hr hk l hl hn => ?_, fun a ha hk l hl => ?_⟩
  · rcases (h.1 r hr).2 with h' | h'
    · rw [hk] at h'; cases h'
    · exact (h' l hl).resolve_left (by simp [hn])
  · rcases h.2 a ha with h' | h'
    · rw [hk] at h'; cases h'
    · exact h' l hl

theorem rest_live {K : String → Bool} {S : CSchema} (fit : Fit K S) {r : JRule} (hr : r ∈ S.rules)
    (hk : K r.head = false) (e : Env) : ∀ l ∈ (subRule e { r with legs := rest K r }).legs, K l.ft = false := by
  intro l hl
  simp only [subRule, List.mem_map] at hl
  obtain ⟨l, hl, rfl⟩ := hl
  simp only [rest, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hl
  rcases hl with ⟨_, h⟩ | hl
  · exact h
  · exact fit.denied r hr hk l (List.mem_filter.mp hl).1 (negLegs_denied l hl)

theorem fixed_said {K : String → Bool} {r : JRule} : ∀ l ∈ fixed K r, l.neg = false ∧ K l.ft = true := fun l hl =>
  ⟨saidOf_said l (List.mem_filter.mp hl).1, by simpa using (List.mem_filter.mp hl).2⟩

/-- **The business part of the model stands for what is left.** M is the model of the whole schema over P, and M₀ holds
its facts of the definition. Then the business facts of M are the model of the rules left, over the business facts
entered. -/
theorem residual_stands {K : String → Bool} {S : CSchema} {D : List Dflt} {P M M₀ : List Fact} (fit : Fit K S)
    (hM : Stands S D P M) (same : ∀ f, K f.1 = true → (f ∈ M ↔ f ∈ M₀)) :
    Stands (residual K M₀ S) D (live K P) (live K M) := by
  have holds : ∀ f, K f.1 = false → (Holds D (live K P) f ↔ Holds D P f) := by
    rintro f hf
    constructor
    · rintro ⟨d, hd, he, J, hJ, g, hg, hgd, ha⟩
      exact ⟨d, hd, he, J, hJ, g, (mem_live.mp hg).1, hgd, ha⟩
    · rintro ⟨d, hd, he, J, hJ, g, hg, hgd, ha⟩
      exact ⟨d, hd, he, J, hJ, g, mem_live.mpr ⟨hg, by rw [hgd, he]; exact hf⟩, hgd, ha⟩
  have envs : ∀ {Q : List Fact} {r : JRule}, Sub Q M → Sub (envsOf Q (fixed K r)) (envsOf M₀ (fixed K r)) := fun hQ =>
    fold_mono_on _ _ _ (fun l hl _ v hv => (same (l.ft, v) (fixed_said l hl).2).mp (hQ _ hv))
      (fun l hl hn => by rw [(fixed_said l hl).1] at hn; cases hn) (Sub.refl _)
  have envs' : ∀ {r : JRule}, Sub (envsOf M₀ (fixed K r)) (envsOf M (fixed K r)) :=
    fold_mono_on _ _ _ (fun l hl _ v hv => (same (l.ft, v) (fixed_said l hl).2).mpr hv)
      (fun l hl hn => by rw [(fixed_said l hl).1] at hn; cases hn) (Sub.refl _)
  have reads : ∀ {Q : List Fact} {r : JRule} (_ : r ∈ S.rules) (_ : K r.head = false) (e : Env),
      derive (live K Q) (subRule e { r with legs := rest K r }) = derive Q (subRule e { r with legs := rest K r }) :=
    fun hr hk e => derive_congr fun l hl => ofType_live (rest_live fit hr hk e l hl)
  have aggs : ∀ {a : Agg.ARule}, a ∈ S.aggs → K a.head = false → a.derive (live K M) = a.derive M := fun ha hk =>
    Agg.derive_congr (derive_congr fun l hl => ofType_live (fit.folded _ ha hk l hl))
  refine ⟨fun f hf => ?_, fun r' hr' f hf => ?_, fun a ha f hf => ?_, fun f hf => ?_⟩
  · exact mem_live.mpr ⟨hM.base f (mem_live.mp hf).1, (mem_live.mp hf).2⟩
  · obtain ⟨r, hr, hr'⟩ := List.mem_flatMap.mp hr'
    obtain ⟨hr, hk⟩ := List.mem_filter.mp hr
    have hk : K r.head = false := by simpa using hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
    rw [reads hr hk] at hf
    have hh : f.1 = r.head := by obtain ⟨he, -⟩ := derive_shape hf; exact he
    have hf := (derive_residual (K := K) (fit.order r hr)).mpr ⟨e, envs' e he, hf⟩
    have hfk : K f.1 = false := hh ▸ hk
    exact (hM.rules r hr f hf).imp (fun h => mem_live.mpr ⟨h, hfk⟩) (holds f hfk).mpr
  · obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
    have hk : K a.head = false := by simpa using hk
    rw [aggs ha hk] at hf
    exact mem_live.mpr ⟨hM.aggs a ha f hf, by rw [Agg.derive_head hf]; exact hk⟩
  · obtain ⟨hm, hk⟩ := mem_live.mp hf
    have h := hM.least f hm
    clear hm hf
    induction h with
    | entered h => exact .entered (mem_live.mpr ⟨h, hk⟩)
    | @rule r f Q hr _ hQM hn hfd hh ihQ =>
      obtain ⟨hhead, -⟩ := derive_shape hfd
      have hrk : K r.head = false := hhead ▸ hk
      obtain ⟨e, he, hfe⟩ := (derive_residual (K := K) (fit.order r hr)).mp hfd
      refine .rule (r := subRule e { r with legs := rest K r }) (live K Q) ?_ ?_ ?_ ?_ ?_ ?_
      · exact List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hrk]⟩,
          List.mem_map.mpr ⟨e, envs hQM e he, rfl⟩⟩
      · exact fun q hq => ihQ q (mem_live.mp hq).1 (mem_live.mp hq).2
      · exact fun q hq => mem_live.mpr ⟨hQM q (mem_live.mp hq).1, (mem_live.mp hq).2⟩
      · intro l hl hneg v hv
        simp only [subRule, List.mem_map] at hl
        obtain ⟨l, hl, rfl⟩ := hl
        have hl : l ∈ r.legs := by
          simp only [rest, List.mem_append, List.mem_filter] at hl
          rcases hl with ⟨h, _⟩ | h
          · exact (List.mem_filter.mp h).1
          · exact (List.mem_filter.mp h).1
        exact mem_live.mpr ⟨hn l hl hneg v (mem_live.mp hv).1, (mem_live.mp hv).2⟩
      · rw [reads hr hrk]; exact hfe
      · exact fun h => hh ((holds f hk).mp h)
    | @agg a f ha hfd =>
      have hak : K a.head = false := by rw [← Agg.derive_head hfd]; exact hk
      exact .agg (List.mem_filter.mpr ⟨ha, by simp [hak]⟩) (by rw [aggs ha hak]; exact hfd)

/-- So the model of what is left, over the business facts entered, is the business part of the whole schema's model. -/
theorem residual_model {K : String → Bool} {S : CSchema} {P M₀ : List Fact} (fit : Fit K S) (hs : Stratified S.lv)
    (hs' : Stratified (residual K M₀ S).lv) (hsym : ∀ a ∈ S.aggs, a.Sym)
    (same : ∀ f, K f.1 = true → (f ∈ modelSpec S P ↔ f ∈ M₀)) (f : Fact) :
    f ∈ modelSpec (residual K M₀ S) (live K P) ↔ f ∈ modelSpec S P ∧ K f.1 = false :=
  (stands_unique hs' (fun a ha => hsym a (List.mem_filter.mp ha).1) (modelSpec_stands hs' _)
    (residual_stands fit (modelSpec_stands hs P) same) f).trans mem_live

/-! ### The definition's own part -/

/-- The definition's rules and aggregates read the definition alone. -/
structure Closed (K : String → Bool) (S : CSchema) : Prop where
  rules : ∀ r ∈ S.rules, K r.head = true → ∀ l ∈ r.legs, K l.ft = true
  aggs : ∀ a ∈ S.aggs, K a.head = true → ∀ l ∈ a.jr.legs, K l.ft = true

def closedB (K : String → Bool) (S : CSchema) : Bool :=
  (S.rules.all fun r => !K r.head || r.legs.all fun l => K l.ft) &&
    S.aggs.all fun a => !K a.head || a.jr.legs.all fun l => K l.ft

theorem closedB_iff {K : String → Bool} {S : CSchema} (h : closedB K S = true) : Closed K S := by
  simp only [closedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun r hr hk l hl => ?_, fun a ha hk l hl => ?_⟩
  · rcases h.1 r hr with h' | h'
    · rw [hk] at h'; cases h'
    · exact h' l hl
  · rcases h.2 a ha with h' | h'
    · rw [hk] at h'; cases h'
    · exact h' l hl

/-- The definition's rules and constraints, by themselves. -/
def definition (K : String → Bool) (S : CSchema) : CSchema :=
  { S with
    ucs := S.ucs.filter fun u => K u.1
    mcs := S.mcs.filter fun m => K m.2.1
    rules := S.rules.filter fun r => K r.head
    tests := S.tests.filter fun q => within K q.legs
    xucs := S.xucs.filter fun x => within K x.legs
    aggs := S.aggs.filter fun a => K a.head
    subs := S.subs.filter fun s => within K (s.1.legs ++ s.2.legs) }

/-- The definition's facts. -/
def known (K : String → Bool) (P : List Fact) : List Fact := live (fun k => !K k) P

theorem mem_known {K : String → Bool} {P : List Fact} {f : Fact} : f ∈ known K P ↔ f ∈ P ∧ K f.1 = true := by
  simp [known, mem_live]

theorem definition_stands {K : String → Bool} {S : CSchema} {D : List Dflt} {P M : List Fact} (closed : Closed K S)
    (hM : Stands S D P M) : Stands (definition K S) D (known K P) (known K M) := by
  have holds : ∀ f, K f.1 = true → (Holds D (known K P) f ↔ Holds D P f) := by
    rintro f hf
    constructor
    · rintro ⟨d, hd, he, J, hJ, g, hg, hgd, ha⟩
      exact ⟨d, hd, he, J, hJ, g, (mem_known.mp hg).1, hgd, ha⟩
    · rintro ⟨d, hd, he, J, hJ, g, hg, hgd, ha⟩
      exact ⟨d, hd, he, J, hJ, g, mem_known.mpr ⟨hg, by rw [hgd, he]; exact hf⟩, hgd, ha⟩
  have own : ∀ {Q : List Fact} {k : String}, K k = true → ofType (known K Q) k = ofType Q k := fun h =>
    ofType_live (by simp [h])
  refine ⟨fun f hf => ?_, fun r hr f hf => ?_, fun a ha f hf => ?_, fun f hf => ?_⟩
  · exact mem_known.mpr ⟨hM.base f (mem_known.mp hf).1, (mem_known.mp hf).2⟩
  · obtain ⟨hr, hk⟩ := List.mem_filter.mp hr
    rw [derive_congr fun l hl => own (closed.rules r hr hk l hl)] at hf
    obtain ⟨hh, -⟩ := derive_shape hf
    have hfk : K f.1 = true := hh ▸ hk
    exact (hM.rules r hr f hf).imp (fun h => mem_known.mpr ⟨h, hfk⟩) (holds f hfk).mpr
  · obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
    rw [Agg.derive_congr (derive_congr fun l hl => own (closed.aggs a ha hk l hl))] at hf
    exact mem_known.mpr ⟨hM.aggs a ha f hf, by rw [Agg.derive_head hf]; exact hk⟩
  · obtain ⟨hm, hk⟩ := mem_known.mp hf
    have h := hM.least f hm
    clear hm hf
    induction h with
    | entered h => exact .entered (mem_known.mpr ⟨h, hk⟩)
    | @rule r f Q hr _ hQM hn hfd hh ihQ =>
      obtain ⟨hhead, -⟩ := derive_shape hfd
      have hrk : K r.head = true := hhead ▸ hk
      refine .rule (known K Q) (List.mem_filter.mpr ⟨hr, hrk⟩)
        (fun q hq => ihQ q (mem_known.mp hq).1 (mem_known.mp hq).2)
        (fun q hq => mem_known.mpr ⟨hQM q (mem_known.mp hq).1, (mem_known.mp hq).2⟩)
        (fun l hl hneg v hv => mem_known.mpr ⟨hn l hl hneg v (mem_known.mp hv).1, (mem_known.mp hv).2⟩) ?_
        fun h => hh ((holds f hk).mp h)
      rw [derive_congr fun l hl => own (closed.rules r hr hrk l hl)]
      exact hfd
    | @agg a f ha hfd =>
      have hak : K a.head = true := by rw [← Agg.derive_head hfd]; exact hk
      refine .agg (List.mem_filter.mpr ⟨ha, hak⟩) ?_
      rw [Agg.derive_congr (derive_congr fun l hl => own (closed.aggs a ha hak l hl))]
      exact hfd

/-- **The definition is computed once.** Two populations that enter the same definition have the same definition's facts
in their models, whatever they say of the business. -/
theorem static_same {K : String → Bool} {S : CSchema} {P P' : List Fact} (closed : Closed K S) (hs : Stratified S.lv)
    (hd : Stratified (definition K S).lv) (hsym : ∀ a ∈ S.aggs, a.Sym) (entered : known K P = known K P') (f : Fact)
    (hf : K f.1 = true) : f ∈ modelSpec S P ↔ f ∈ modelSpec S P' := by
  have h := stands_unique hd (fun a ha => hsym a (List.mem_filter.mp ha).1)
    (definition_stands closed (modelSpec_stands hs P)) (entered ▸ definition_stands closed (modelSpec_stands hs P')) f
  simpa only [mem_known, hf, and_true] using h

/-! ### The constraints -/

/-- Each constraint is the definition's or the business's: a mandatory one reads one side alone, and so do a join whose
rows are compared with each other and a pair of joins of which one is among the other. A test may read both, and
denies nothing of the definition then. The schema's literal relations are not the definition's. -/
structure Judged (K : String → Bool) (S : CSchema) : Prop where
  mcs : ∀ m ∈ S.mcs, ∀ p ∈ m.1, K p.1 = K m.2.1
  order : ∀ q ∈ S.tests, saidFirst q.legs = q.legs
  tests : ∀ q ∈ S.tests, within K q.legs = false → ∀ l ∈ q.legs, l.neg = true → K l.ft = false
  lits : ∀ f ∈ S.lits, K f.1 = false
  xucs : ∀ x ∈ S.xucs, within K x.legs = false → ∀ l ∈ x.legs, K l.ft = false
  subs : ∀ s ∈ S.subs, within K (s.1.legs ++ s.2.legs) = false → ∀ l ∈ s.1.legs ++ s.2.legs, K l.ft = false

/-- The conditions, decided. -/
def judgedB (K : String → Bool) (S : CSchema) : Bool :=
  (S.mcs.all fun m => m.1.all fun p => K p.1 == K m.2.1) &&
    (S.tests.all fun q => saidFirst q.legs == q.legs && (within K q.legs || q.legs.all fun l => !l.neg || !K l.ft)) &&
      (S.lits.all fun f => !K f.1) && (S.xucs.all fun x => within K x.legs || x.legs.all fun l => !K l.ft) &&
        S.subs.all fun s => within K (s.1.legs ++ s.2.legs) || (s.1.legs ++ s.2.legs).all fun l => !K l.ft

theorem judgedB_iff {K : String → Bool} {S : CSchema} (h : judgedB K S = true) : Judged K S := by
  simp only [judgedB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun q hq => (h2 q hq).1, fun q hq hw l hl hn => ?_, h3, fun x hx hw => ?_, fun s hs hw => ?_⟩
  · exact (((h2 q hq).2.resolve_left (by simp [hw])) l hl).resolve_left (by simp [hn])
  · exact (h4 x hx).resolve_left (by simp [hw])
  · exact (h5 s hs).resolve_left (by simp [hw])

theorem ofType_append {A B : List Fact} {k : String} : ofType (A ++ B) k = ofType A k ++ ofType B k := by
  simp [ofType]

theorem ofType_lits {K : String → Bool} {L P : List Fact} {k : String} (h : K k = false) :
    ofType (withLits L (live K P)) k = ofType (withLits L P) k := by
  have : (live K P).filter (fun f => !L.any fun g => g.1 == f.1) =
      live K (P.filter fun f => !L.any fun g => g.1 == f.1) := by
    simp only [live, List.filter_filter, Bool.and_comm]
  simp only [withLits, ofType_append, this, ofType_live h]

theorem ucSpec_live {K : String → Bool} {P : List Fact} {k : String} {ks : List Nat} (h : K k = false) :
    ucSpec (live K P) k ks = ucSpec P k ks := by simp only [ucSpec, ofType_live h]

theorem mcSpec_live {K : String → Bool} {P : List Fact} {plays : List (String × Nat)} {k : String} {j : Nat}
    (h : K k = false) (hp : ∀ p ∈ plays, K p.1 = false) : mcSpec (live K P) plays k j = mcSpec P plays k j := by
  have : (plays.flatMap fun (f, p) => (ofType (live K P) f).filterMap (·[p]?)) =
      plays.flatMap fun (f, p) => (ofType P f).filterMap (·[p]?) := by
    simp only [List.flatMap]
    congr 1
    exact List.map_congr_left fun p hm => by simp only [ofType_live (hp p hm)]
  simp only [mcSpec, ofType_live h, this]

theorem derive_live {K : String → Bool} {P : List Fact} {q : JRule} (h : ∀ l ∈ q.legs, K l.ft = false) :
    derive (live K P) q = derive P q := derive_congr fun l hl => ofType_live (h l hl)

theorem subViol_live {K : String → Bool} {P : List Fact} {s : JRule × JRule}
    (h : ∀ l ∈ s.1.legs ++ s.2.legs, K l.ft = false) :
    subViol (live K P) s = subViol P s := by
  simp only [subViol, derive_live fun l hl => h l (List.mem_append_left _ hl),
    derive_live fun l hl => h l (List.mem_append_right _ hl)]

/-- A test over both sides answers nothing exactly where none of the tests it leaves answers anything. -/
theorem test_residual {K : String → Bool} {S : CSchema} (judged : Judged K S) {M M₀ : List Fact}
    (same : ∀ f, K f.1 = true → (f ∈ M ↔ f ∈ M₀)) {q : JRule} (hq : q ∈ S.tests) (hw : within K q.legs = false) :
    derive (withLits S.lits M) q = [] ↔ ∀ q' ∈ residualRule K M₀ q, derive (withLits S.lits (live K M)) q' = [] := by
  have known : ∀ l ∈ fixed K q, ∀ v, (l.ft, v) ∈ withLits S.lits M ↔ (l.ft, v) ∈ M₀ := fun l hl v => by
    have hk := (fixed_said l hl).2
    have none : ∀ g ∈ S.lits, g.1 ≠ l.ft := fun g hg he => by rw [← he, judged.lits g hg] at hk; cases hk
    rw [mem_withLits, ← same (l.ft, v) hk]
    exact ⟨fun h => h.elim (·.1) fun h => absurd rfl (none _ h), fun h => .inl ⟨h, none⟩⟩
  have deny : ∀ l ∈ fixed K q, l.neg = true → False := fun l hl hn => by rw [(fixed_said l hl).1] at hn; cases hn
  have envs : ∀ e, e ∈ envsOf (withLits S.lits M) (fixed K q) ↔ e ∈ envsOf M₀ (fixed K q) := fun e =>
    ⟨fold_mono_on _ _ _ (fun l hl _ v h => (known l hl v).mp h) (fun l hl hn => (deny l hl hn).elim) (Sub.refl _) e,
      fold_mono_on _ _ _ (fun l hl _ v h => (known l hl v).mpr h) (fun l hl hn => (deny l hl hn).elim) (Sub.refl _) e⟩
  have legs : ∀ e, ∀ l ∈ (subRule e { q with legs := rest K q }).legs, K l.ft = false := by
    intro e l hl
    simp only [subRule, List.mem_map] at hl
    obtain ⟨l, hl, rfl⟩ := hl
    simp only [rest, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hl
    rcases hl with ⟨_, h⟩ | hl
    · exact h
    · exact judged.tests q hq hw l (List.mem_filter.mp hl).1 (negLegs_denied l hl)
  have reads : ∀ e, derive (withLits S.lits (live K M)) (subRule e { q with legs := rest K q }) =
      derive (withLits S.lits M) (subRule e { q with legs := rest K q }) := fun e =>
    derive_congr fun l hl => ofType_lits (legs e l hl)
  simp only [List.eq_nil_iff_forall_not_mem, residualRule, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, reads]
  constructor
  · exact fun h e he f hf => h f ((derive_residual (judged.order q hq)).mpr ⟨e, (envs e).mpr he, hf⟩)
  · intro h f hf
    obtain ⟨e, he, hf⟩ := (derive_residual (K := K) (judged.order q hq)).mp hf
    exact h e ((envs e).mp he) f hf

/-- **A population is valid where both sides are.** The whole schema's model breaks no constraint exactly where its
business part breaks none that is left and its definition breaks none of its own, which is asked once. -/
theorem valid_residual {K : String → Bool} {S : CSchema} (judged : Judged K S) {M M₀ : List Fact}
    (same : ∀ f, K f.1 = true → (f ∈ M ↔ f ∈ M₀)) :
    validSpec S M = true ↔
      validSpec (residual K M₀ S) (live K M) = true ∧ validSpec (definition K S) (known K M) = true := by
  have flip : ∀ {k : String}, K k = true → (fun k => !K k) k = false := fun h => by simp [h]
  have inside : ∀ {legs : List Leg}, within K legs = true → ∀ l ∈ legs, (fun k => !K k) l.ft = false := fun h l hl => by
    simp [List.all_eq_true.mp h l hl]
  have split : ∀ {α : Type} (xs : List α) (b : α → Bool) (p : α → Prop),
      (∀ x ∈ xs, p x) ↔ (∀ x ∈ xs, b x = false → p x) ∧ ∀ x ∈ xs, b x = true → p x := fun xs b p =>
    ⟨fun h => ⟨fun x hx _ => h x hx, fun x hx _ => h x hx⟩, fun h x hx => by
      cases hb : b x with
      | false => exact h.1 x hx hb
      | true => exact h.2 x hx hb⟩
  simp only [validSpec, residual, definition, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, List.mem_filter,
    and_imp, Bool.not_eq_true']
  have h1 := split S.ucs (fun u => K u.1) fun u => ucSpec M u.1 u.2 = []
  have h2 := split S.mcs (fun m => K m.2.1) fun m => mcSpec M m.1 m.2.1 m.2.2 = []
  have h3 := split S.tests (fun q => within K q.legs) fun q => derive (withLits S.lits M) q = []
  have h4 := split S.xucs (fun x => within K x.legs) fun x => ucSpec (derive M x) x.head (xucKs x) = []
  have h5 := split S.subs (fun s => within K (s.1.legs ++ s.2.legs)) fun s => subViol M s = []
  have a1 : (∀ u ∈ S.ucs, K u.1 = false → ucSpec (live K M) u.1 u.2 = []) ↔
      ∀ u ∈ S.ucs, K u.1 = false → ucSpec M u.1 u.2 = [] :=
    forall_congr' fun u => forall_congr' fun _ => forall_congr' fun h => by rw [ucSpec_live h]
  have b1 : (∀ u ∈ S.ucs, K u.1 = true → ucSpec (known K M) u.1 u.2 = []) ↔
      ∀ u ∈ S.ucs, K u.1 = true → ucSpec M u.1 u.2 = [] :=
    forall_congr' fun u => forall_congr' fun _ => forall_congr' fun h => by rw [known, ucSpec_live (flip h)]
  have a2 : (∀ m ∈ S.mcs, K m.2.1 = false → mcSpec (live K M) m.1 m.2.1 m.2.2 = []) ↔
      ∀ m ∈ S.mcs, K m.2.1 = false → mcSpec M m.1 m.2.1 m.2.2 = [] :=
    forall_congr' fun m => forall_congr' fun hm => forall_congr' fun h => by
      rw [mcSpec_live h fun p hp => (judged.mcs m hm p hp).trans h]
  have b2 : (∀ m ∈ S.mcs, K m.2.1 = true → mcSpec (known K M) m.1 m.2.1 m.2.2 = []) ↔
      ∀ m ∈ S.mcs, K m.2.1 = true → mcSpec M m.1 m.2.1 m.2.2 = [] :=
    forall_congr' fun m => forall_congr' fun hm => forall_congr' fun h => by
      rw [known, mcSpec_live (flip h) fun p hp => flip ((judged.mcs m hm p hp).trans h)]
  have a3 : (∀ q' ∈ (S.tests.filter fun q => !within K q.legs).flatMap (residualRule K M₀),
        derive (withLits S.lits (live K M)) q' = []) ↔
      ∀ q ∈ S.tests, within K q.legs = false → derive (withLits S.lits M) q = [] := by
    constructor
    · exact fun h q hq hw => (test_residual judged same hq hw).mpr fun q' hq' =>
        h q' (List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hw]⟩, hq'⟩)
    · intro h q' hq'
      obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.mp hq'
      obtain ⟨hq, hw⟩ := List.mem_filter.mp hq
      have hw : within K q.legs = false := by simpa using hw
      exact (test_residual judged same hq hw).mp (h q hq hw) q' hq'
  have b3 : (∀ q ∈ S.tests, within K q.legs = true → derive (withLits S.lits (known K M)) q = []) ↔
      ∀ q ∈ S.tests, within K q.legs = true → derive (withLits S.lits M) q = [] :=
    forall_congr' fun q => forall_congr' fun _ => forall_congr' fun h => by
      rw [known, derive_congr fun l hl => ofType_lits (inside h l hl)]
  have a4 : (∀ x ∈ S.xucs, within K x.legs = false → ucSpec (derive (live K M) x) x.head (xucKs x) = []) ↔
      ∀ x ∈ S.xucs, within K x.legs = false → ucSpec (derive M x) x.head (xucKs x) = [] :=
    forall_congr' fun x => forall_congr' fun hx => forall_congr' fun h => by rw [derive_live (judged.xucs x hx h)]
  have b4 : (∀ x ∈ S.xucs, within K x.legs = true → ucSpec (derive (known K M) x) x.head (xucKs x) = []) ↔
      ∀ x ∈ S.xucs, within K x.legs = true → ucSpec (derive M x) x.head (xucKs x) = [] :=
    forall_congr' fun x => forall_congr' fun _ => forall_congr' fun h => by rw [known, derive_live (inside h)]
  have a5 : (∀ s ∈ S.subs, within K (s.1.legs ++ s.2.legs) = false → subViol (live K M) s = []) ↔
      ∀ s ∈ S.subs, within K (s.1.legs ++ s.2.legs) = false → subViol M s = [] :=
    forall_congr' fun s => forall_congr' fun hs => forall_congr' fun h => by rw [subViol_live (judged.subs s hs h)]
  have b5 : (∀ s ∈ S.subs, within K (s.1.legs ++ s.2.legs) = true → subViol (known K M) s = []) ↔
      ∀ s ∈ S.subs, within K (s.1.legs ++ s.2.legs) = true → subViol M s = [] :=
    forall_congr' fun s => forall_congr' fun _ => forall_congr' fun h => by rw [known, subViol_live (inside h)]
  rw [h1, h2, h3, h4, h5, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5]
  constructor
  · rintro ⟨⟨⟨⟨⟨x1, y1⟩, x2, y2⟩, x3, y3⟩, x4, y4⟩, x5, y5⟩
    exact ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩
  · rintro ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩
    exact ⟨⟨⟨⟨⟨x1, y1⟩, x2, y2⟩, x3, y3⟩, x4, y4⟩, x5, y5⟩

/-- The definition worked into a schema: what is left of its rules gives the business part of its model, the
definition's part is one for every population that says the same of it, what is left of its constraints with the definition's own
judges as they all do, and each condition is decided over the schema. -/
structure Correct : Prop where
  stands : type_of% @residual_stands
  model : type_of% @residual_model
  once : type_of% @static_same
  valid : type_of% @valid_residual
  fit : type_of% @fitB_iff
  closed : type_of% @closedB_iff
  judged : type_of% @judgedB_iff

theorem correct : Correct :=
  ⟨residual_stands, residual_model, static_same, valid_residual, fitB_iff, closedB_iff, judgedB_iff⟩

end Core.Residual
