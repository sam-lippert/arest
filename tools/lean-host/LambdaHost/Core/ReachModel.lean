import LambdaHost.Core.ReachCheck

/-! # The rules limited to what a change reaches give the model

A rule limited to the values its conclusion is asked for gives what the rule gives of them (derive_demand). A schema so
limited, closed over the facts the plan reads, gives each fact asked for exactly where the schema gives it over the
whole population. -/
namespace Core.Reach
open Finiteness Join

/-! ## One limited rule -/

/-- A leg over one value the said legs bind is a condition on the assignment. -/
theorem mem_derive_cons {P : List Fact} {r : JRule} {said denied : List Leg} (hr : SaidFirst r said denied)
    {k : String} {a : Arg} (ha : ∀ i ∈ vars [a], ∃ l ∈ said, i ∈ vars l.args) (f : Fact) :
    f ∈ derive P { r with legs := { ft := k, args := [a] } :: r.legs } ↔ ∃ σ : Nat → String, (k, [ev σ a]) ∈ P ∧
      (∀ l ∈ said, (l.ft, l.args.map (ev σ)) ∈ P) ∧
      (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ vars l'.args, τ i = σ i) →
        (l.ft, l.args.map (ev τ)) ∉ P) ∧
      (∀ c ∈ r.cmps, Join.holds c.op (ev σ c.a) (ev σ c.b) = true) ∧ f = (r.head, r.out.map (ev σ)) := by
  obtain ⟨hl, hp, hn, ho, hc⟩ := hr
  have first : SaidFirst { r with legs := { ft := k, args := [a] } :: r.legs } ({ ft := k, args := [a] } :: said)
      denied := by
    refine ⟨by simp [hl], ?_, hn, fun i hi => ?_, fun c hm i hi => ?_⟩
    · intro l h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact hp l h
    · obtain ⟨l, hl, h⟩ := ho i hi
      exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
    · obtain ⟨l, hl, h⟩ := hc c hm i hi
      exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
  rw [mem_derive_saidFirst first]
  constructor
  · rintro ⟨σ, hs, hd, hcs, rfl⟩
    refine ⟨σ, hs _ List.mem_cons_self, fun l h => hs l (List.mem_cons_of_mem _ h), fun l h τ hτ => hd l h τ ?_, hcs, rfl⟩
    intro l' hl' i hi
    rcases List.mem_cons.mp hl' with rfl | hl'
    · obtain ⟨m, hm, h⟩ := ha i hi
      exact hτ m hm i h
    · exact hτ l' hl' i hi
  · rintro ⟨σ, hk, hs, hd, hcs, rfl⟩
    refine ⟨σ, fun l h => ?_, fun l h τ hτ => hd l h τ fun l' hl' => hτ l' (List.mem_cons_of_mem _ hl'), hcs, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact hk
    · exact hs l h

/-- The value an assignment gives the argument at a role is the conclusion's there. -/
private theorem ev_at {out : List Arg} {σ : Nat → String} {h : String} (key : Option Nat) :
    ev σ ((key.bind (out[·]?)).getD (.val "")) = valueAt? (h, out.map (ev σ)) key := by
  cases key with
  | none => rfl
  | some j => cases hj : out[j]? <;> simp [valueAt?, hj, ev]

private theorem at_mem {out : List Arg} {key : Option Nat} {i : Nat}
    (h : i ∈ vars [(key.bind (out[·]?)).getD (.val "")]) : i ∈ vars out := by
  cases key with
  | none => simp [vars] at h
  | some j =>
    cases hj : out[j]? with
    | none => simp [hj, vars] at h
    | some a =>
      simp only [Option.bind_some, hj, Option.getD_some] at h
      rw [mem_vars] at h ⊢
      rw [List.mem_singleton] at h
      exact h ▸ List.mem_of_getElem? hj

/-- A rule limited to the values asked for at a role, under any name, gives what the rule gives of them. -/
theorem derive_asked {P : List Fact} {r : JRule} {said denied : List Leg} (hr : SaidFirst r said denied) (h : String)
    (key : Option Nat) (f : Fact) :
    f ∈ derive P (demand h key r.out r) ↔ f ∈ derive P r ∧ (asked h, [valueAt? f key]) ∈ P := by
  rw [demand, mem_derive_cons hr (fun i hi => hr.2.2.2.1 i (at_mem hi)), mem_derive_saidFirst hr]
  constructor
  · rintro ⟨σ, hk, hs, hd, hc, rfl⟩
    exact ⟨⟨σ, hs, hd, hc, rfl⟩, by rwa [ev_at] at hk⟩
  · rintro ⟨⟨σ, hs, hd, hc, rfl⟩, hk⟩
    exact ⟨σ, by rwa [ev_at], hs, hd, hc, rfl⟩

/-- A rule limited to the values its conclusion is asked for gives what the rule gives of them. -/
theorem derive_demand {P : List Fact} {r : JRule} {said denied : List Leg} (hr : SaidFirst r said denied)
    (key : Option Nat) (f : Fact) :
    f ∈ derive P (demand r.head key r.out r) ↔ f ∈ derive P r ∧ (asked r.head, [valueAt? f key]) ∈ P :=
  derive_asked hr r.head key f

/-- What the check asks of an aggregate: its key and its value are among what its join says, and it is not limited by
what it folds to. -/
structure Placed (a : Agg.ARule) (key : Option Nat) : Prop where
  pos : a.pos ≤ a.nkey
  wf : a.WF
  key : key ≠ some a.pos

private theorem place_at {a : Agg.ARule} {k : List String} (hk : a.pos ≤ k.length) (v : String) {j : Nat}
    (hj : j ≠ a.pos) : (a.place k v)[j]? = if j < a.pos then k[j]? else k[j - 1]? := by
  have hl : (k.take a.pos).length = a.pos := by simp [hk]
  rw [Agg.ARule.place]
  split
  · rename_i h
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h]
  · rename_i h
    rw [List.getElem?_append_right (by omega), hl]
    obtain ⟨i, rfl⟩ : ∃ i, j = a.pos + i + 1 := ⟨j - a.pos - 1, by omega⟩
    rw [show a.pos + i + 1 - a.pos = i + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
      show a.pos + i + 1 - 1 = a.pos + i by omega]

/-- An aggregate's fact has the same value at its key role whatever it folds to. -/
theorem place_key {a : Agg.ARule} {key : Option Nat} (h : Placed a key) {k : List String} (hk : a.pos ≤ k.length)
    (v w : String) : valueAt? (a.head, a.place k v) key = valueAt? (a.head, a.place k w) key := by
  cases key with
  | none => rfl
  | some j =>
    have hj : j ≠ a.pos := fun e => h.key (by rw [e])
    simp only [valueAt?, Option.bind_some, place_at hk v hj, place_at hk w hj]

/-- What an aggregate says as a rule under an assignment: its group's fact, folded to the value of a variable of its
own. -/
theorem says_grouped (a : Agg.ARule) (σ : Nat → String) :
    says (grouped a) σ = (a.head, a.place (groupOf a σ) (σ (nextVar a.jr))) := by
  simp [says, grouped, Agg.ARule.place, groupOf, List.map_take, List.map_drop, ev]

private theorem length_group {a : Agg.ARule} {key : Option Nat} (h : Placed a key) (σ : Nat → String) :
    a.pos ≤ (groupOf a σ).length := by
  have := h.pos
  have := h.wf
  simp only [Agg.ARule.WF] at this
  simp only [groupOf, List.length_take, List.length_map]
  omega

/-- An aggregate's join limited to the groups asked for gives the rows the join gives of them. -/
theorem derive_demand_agg {P : List Fact} {a : Agg.ARule} {said denied : List Leg} (ha : SaidFirst a.jr said denied)
    {key : Option Nat} (h : Placed a key) (row : List String) :
    (a.jr.head, row) ∈ derive P (demand a.head key (grouped a).out a.jr) ↔ (a.jr.head, row) ∈ derive P a.jr ∧
      (asked a.head, [valueAt? (a.head, a.place (row.take a.nkey) "") key]) ∈ P := by
  have bound : ∀ i ∈ vars [(key.bind ((grouped a).out[·]?)).getD (.val "")], ∃ l ∈ said, i ∈ vars l.args := by
    intro i hi
    refine ha.2.2.2.1 i ?_
    cases key with
    | none => simp [vars] at hi
    | some j =>
      have hj : j ≠ a.pos := fun e => h.key (by rw [e])
      have hlen : (List.take a.pos (List.take a.nkey a.jr.out)).length = a.pos := by
        have := h.pos; have := h.wf; simp only [Agg.ARule.WF] at this
        simp only [List.length_take]; omega
      have : ∀ x, (grouped a).out[j]? = some x → x ∈ a.jr.out := by
        intro x hx
        simp only [grouped] at hx
        rcases Nat.lt_or_ge j a.pos with hlt | hge
        · rw [List.getElem?_append_left (by omega)] at hx
          exact List.mem_of_mem_take (List.mem_of_mem_take (List.mem_of_getElem? hx))
        · rw [List.getElem?_append_right (by omega), hlen] at hx
          obtain ⟨i, rfl⟩ : ∃ i, j = a.pos + i + 1 := ⟨j - a.pos - 1, by omega⟩
          rw [show a.pos + i + 1 - a.pos = i + 1 by omega, List.getElem?_cons_succ] at hx
          exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_getElem? hx))
      cases hx : (grouped a).out[j]? with
      | none => simp [hx, vars] at hi
      | some x =>
        simp only [Option.bind_some, hx, Option.getD_some] at hi
        rw [mem_vars, List.mem_singleton] at hi
        exact mem_vars.mpr (hi ▸ this x hx)
  have value : ∀ σ : Nat → String, ev σ ((key.bind ((grouped a).out[·]?)).getD (.val "")) =
      valueAt? (a.head, a.place (groupOf a σ) "") key := by
    intro σ
    rw [ev_at (h := a.head), ← place_key h (length_group h σ) (σ (nextVar a.jr)) ""]
    exact congrArg (valueAt? · key) (says_grouped a σ)
  rw [demand, mem_derive_cons ha bound, mem_derive_saidFirst ha]
  constructor
  · rintro ⟨σ, hk, hs, hd, hc, e⟩
    obtain rfl : row = a.jr.out.map (ev σ) := congrArg Prod.snd e
    exact ⟨⟨σ, hs, hd, hc, e⟩, by rwa [value] at hk⟩
  · rintro ⟨⟨σ, hs, hd, hc, e⟩, hk⟩
    obtain rfl : row = a.jr.out.map (ev σ) := congrArg Prod.snd e
    exact ⟨σ, by rwa [value], hs, hd, hc, e⟩

/-! ## The limited schema -/

/-- What the limits need of a schema's rules and aggregates, decided: each lists its said legs first, which bind what
it says and compares; each conclusion has a key, and no name entered facts stand under has; a fact type with a default
is asked for by a role in each of its keys, or whole, so an entered fact is asked for with the default it takes the
place of; and none reads or gives the facts that say what is asked for. -/
def Plan.shapes (p : Plan) (S : CSchema) (D : List Dflt) : Bool :=
  let keys := firsts p.keys
  let names := Std.HashSet.ofList (p.keys.map fun k => asked k.1)
  let join := fun (r : JRule) => Join.saidFirst r.legs == r.legs && Join.safeB { r with legs := saidOf r } &&
    r.legs.all fun l => !names.contains l.ft
  (D.all fun d => !keys.contains d.mark && match keys[d.ft]? with
    | some (some j, _) => d.keys.all (·.contains j)
    | _ => true) && (S.rules.all fun r => join r && !names.contains r.head && keys.contains r.head) &&
    S.aggs.all fun a => join a.jr && !names.contains a.head && decide (a.pos ≤ a.nkey) &&
      decide (a.nkey < a.jr.out.length) && match keys[a.head]? with | some (k, _) => k != some a.pos | none => false

/-- The names of the facts that say what is asked for. -/
def Asking (p : Plan) (k : String) : Prop := ∃ h ∈ p.keys.map (·.1), k = asked h

structure Shaped (p : Plan) (S : CSchema) (D : List Dflt) : Prop where
  marks : ∀ d ∈ D, p.keys.lookup d.mark = none
  within : ∀ d ∈ D, ∀ j t, p.keys.lookup d.ft = some (some j, t) → ∀ K ∈ d.keys, j ∈ K
  rules : ∀ r ∈ S.rules, SaidFirst r (saidOf r) (negLegs r) ∧ (∀ l ∈ r.legs, ¬Asking p l.ft) ∧ ¬Asking p r.head ∧
    ∃ key t, p.keys.lookup r.head = some (key, t)
  aggs : ∀ a ∈ S.aggs, SaidFirst a.jr (saidOf a.jr) (negLegs a.jr) ∧ (∀ l ∈ a.jr.legs, ¬Asking p l.ft) ∧
    ¬Asking p a.head ∧ ∃ key t, p.keys.lookup a.head = some (key, t) ∧ Placed a key

theorem shaped {p : Plan} {S : CSchema} {D : List Dflt} (h : p.shapes S D = true) : Shaped p S D := by
  have names : ∀ k, (Std.HashSet.ofList (p.keys.map fun k => asked k.1)).contains k = false → ¬Asking p k := by
    rintro k h ⟨_, hm, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    rw [Std.HashSet.contains_ofList, ← Bool.not_eq_true] at h
    exact h (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  simp only [Plan.shapes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hm, hr⟩, ha⟩ := h
  have first : ∀ r : JRule, Join.saidFirst r.legs = r.legs → Join.safeB { r with legs := saidOf r } = true →
      SaidFirst r (saidOf r) (negLegs r) := fun r hf hs =>
    ⟨legs_split hf, saidOf_said, negLegs_denied, (Join.safeB_iff _).mp hs⟩
  refine ⟨fun d hd => ?_, fun d hd j t hk K hK => ?_, fun r h => ?_, fun a h => ?_⟩
  rotate_left
  · have := (hm d hd).2
    rw [firsts_get, hk] at this
    exact List.contains_iff_mem.mp (List.all_eq_true.mp this K hK)
  rotate_left 2
  · have := (hm d hd).1
    rwa [Std.HashMap.contains_eq_isSome_getElem?, firsts_get, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at this
  · obtain ⟨⟨⟨⟨hf, hs⟩, hl⟩, hh⟩, hk⟩ := hr r h
    refine ⟨first r hf hs, fun l h => names _ (hl l h), names _ hh, ?_⟩
    rw [Std.HashMap.contains_eq_isSome_getElem?, firsts_get, Option.isSome_iff_exists] at hk
    obtain ⟨⟨key, t⟩, hk⟩ := hk
    exact ⟨key, t, hk⟩
  · obtain ⟨⟨⟨⟨⟨⟨hf, hs⟩, hl⟩, hh⟩, hp⟩, hw⟩, hk⟩ := ha a h
    refine ⟨first _ hf hs, fun l h => names _ (hl l h), names _ hh, ?_⟩
    rw [firsts_get] at hk
    cases he : p.keys.lookup a.head with
    | none => simp [he] at hk
    | some x =>
      obtain ⟨key, t⟩ := x
      exact ⟨key, t, rfl, hp, hw, by simpa [he] using hk⟩

/-- A conclusion asked for. -/
def Wants (p : Plan) (T : Values) (f : Fact) : Prop :=
  ∃ key t, p.keys.lookup f.1 = some (key, t) ∧ T t (valueAt? f key)

theorem wanted {p : Plan} {T : Values} {f : Fact} : Wants p T f → Wanted p T f := fun ⟨key, t, h, hT⟩ =>
  ⟨key, t, by rw [List.lookup_append, h]; rfl, hT⟩

/-- A population that states the values each conclusion is asked for, and no others. -/
def Asks (p : Plan) (T : Values) (s : List Fact) : Prop :=
  ∀ h key t, p.keys.lookup h = some (key, t) → ∀ x, (asked h, [x]) ∈ s ↔ T t x

private theorem limitRule_eq {p : Plan} {r : JRule} {key : Option Nat} {t : Tag}
    (h : p.keys.lookup r.head = some (key, t)) : limitRule (firsts p.keys) r = demand r.head key r.out r := by
  simp [limitRule, firsts_get, h]

private theorem limitAgg_eq {p : Plan} {a : Agg.ARule} {key : Option Nat} {t : Tag}
    (h : p.keys.lookup a.head = some (key, t)) :
    limitAgg (firsts p.keys) a = { a with jr := demand a.head key (grouped a).out a.jr } := by
  simp [limitAgg, firsts_get, h]

theorem limitRule_head (keys : Keys) (r : JRule) : (limitRule keys r).head = r.head := by
  simp only [limitRule]; split <;> rfl

theorem limitAgg_head (keys : Keys) (a : Agg.ARule) : (limitAgg keys a).head = a.head := by
  simp only [limitAgg]; split <;> rfl

private theorem lookup_named {p : Plan} {h : String} {x : Option Nat × Tag} (hk : p.keys.lookup h = some x) :
    Asking p (asked h) := by
  refine ⟨h, List.mem_map.mpr ⟨(h, x), ?_, rfl⟩, rfl⟩
  have : ∀ l : List (String × Option Nat × Tag), l.lookup h = some x → (h, x) ∈ l := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a l ih =>
      obtain ⟨k, y⟩ := a
      rw [List.lookup_cons]
      split
      · rename_i e
        obtain rfl := eq_of_beq e
        intro h
        simp only [Option.some.injEq] at h
        simp [h]
      · exact fun h => List.mem_cons_of_mem _ (ih h)
  exact this _ hk

/-- The limited rules and aggregates of a stratum give what its own give of what is asked for. -/
theorem narrowed {p : Plan} {T : Values} {S : CSchema} {D : List Dflt} (hS : Shaped p S D) {s : Stratum} (hr : ∀ r ∈ s.1, r ∈ S.rules)
    (ha : ∀ a ∈ s.2, a ∈ S.aggs) :
    Narrowed (Asks p T) (Wants p T) s (s.1.map (limitRule (firsts p.keys)), s.2.map (limitAgg (firsts p.keys))) := by
  have rule : ∀ r ∈ s.1, ∀ P, Asks p T P → ∀ f,
      f ∈ derive P (limitRule (firsts p.keys) r) ↔ f ∈ derive P r ∧ Wants p T f := by
    intro r h P asks f
    obtain ⟨hf, _, _, key, t, hk⟩ := hS.rules r (hr r h)
    rw [limitRule_eq hk, derive_demand hf]
    refine and_congr_right fun hd => ?_
    have hh : f.1 = r.head := (derive_fst hd).1
    rw [asks _ _ _ hk]
    constructor
    · exact fun h => ⟨key, t, hh ▸ hk, h⟩
    · rintro ⟨key', t', hk', hT⟩
      rw [hh, hk] at hk'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk')
      exact hT
  have agg : ∀ a ∈ s.2, Narrow (Asks p T) (Wants p T) a (limitAgg (firsts p.keys) a) := by
    intro a h
    obtain ⟨hf, _, _, key, t, hk, hp⟩ := hS.aggs a (ha a h)
    rw [limitAgg_eq hk]
    refine ⟨rfl, rfl, rfl, rfl, fun P asks row => ?_⟩
    rw [mem_rows, mem_rows]
    change (a.jr.head, row) ∈ derive P (demand a.head key (grouped a).out a.jr) ↔ _
    rw [derive_demand_agg hf hp, asks _ _ _ hk]
    refine and_congr_right fun hd => ?_
    have hlen : a.pos ≤ (row.take a.nkey).length := by
      obtain ⟨σ, hs, -⟩ := derived hd
      obtain rfl : row = a.jr.out.map (ev σ) := congrArg Prod.snd hs
      exact length_group hp σ
    constructor
    · exact fun h => ⟨"", key, t, hk, h⟩
    · rintro ⟨v, key', t', hk', hT⟩
      simp only [hk, Option.some.injEq, Prod.mk.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      rwa [place_key hp hlen "" v]
  refine ⟨⟨fun r' h => ?_, fun r' h => ?_, fun r h P asks f hf hu => ?_, fun P Q asks new sub => ?_⟩, fun b h => ?_,
    fun a h _ _ _ => ⟨_, List.mem_map.mpr ⟨a, h, rfl⟩, agg a h⟩⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨r, hr, limitRule_head _ _⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨r, hr, fun P asks f hf => (rule r hr P asks f).mp hf⟩
  · exact ⟨_, List.mem_map.mpr ⟨r, h, rfl⟩, (rule r h P asks f).mpr ⟨hf, hu⟩⟩
  · intro h key t hk x
    rw [← asks h key t hk x]
    refine ⟨fun hq => ?_, sub _⟩
    rcases new _ hq with hq | ⟨r, hr', he⟩
    · exact hq
    · exact absurd (he ▸ lookup_named hk) (hS.rules r (hr r hr')).2.2.1
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨a, ha, agg a ha⟩

/-! ### Its strata -/

/-- Rules reading beside what others read only names none of them gives are stratified where those are. -/
theorem stratified_beside {R R' : List JRule} {N : String → Prop} (hs : Stratified R)
    (h : ∀ r' ∈ R', ∃ r ∈ R, r'.head = r.head ∧ ∀ l ∈ r'.legs, l ∈ r.legs ∨ N l.ft) (free : ∀ r ∈ R, ¬N r.head) :
    Stratified R' := by
  have hc := (stratifiedB_iff _ _ _ (depEdges_closed R)).mp (stratB_sound R ((stratB_iff _).mpr hs))
  have head : ∀ r' ∈ R', ¬N r'.head := fun r' hr' hn => by
    obtain ⟨r, hr, he, _⟩ := h r' hr'
    exact free r hr (he ▸ hn)
  have edge : ∀ {a b : String}, (a, b) ∈ depEdges R' → ¬N b → (a, b) ∈ depEdges R := by
    intro a b he hb
    obtain ⟨r', hr', l, hl, rfl, rfl⟩ := mem_depEdges.mp he
    obtain ⟨r, hr, hh, hlegs⟩ := h r' hr'
    exact mem_depEdges.mpr ⟨r, hr, l, (hlegs l hl).resolve_right hb, hh.symm, rfl⟩
  have path : ∀ {a b : String}, Path (depEdges R') a b → ¬N b → Path (depEdges R) a b := by
    intro a b hp
    induction hp with
    | edge he => exact fun hb => .edge (edge he hb)
    | step _ he ih =>
      intro hb
      refine .step (ih ?_) (edge he hb)
      obtain ⟨r', hr', -, -, e, -⟩ := mem_depEdges.mp he
      exact e ▸ head r' hr'
  refine stratified_of _ fun e he => ?_
  obtain ⟨r', hr', l, hl, hn, h1, h2⟩ := mem_negEdges.mp (show (e.1, e.2) ∈ negEdges R' from he)
  obtain ⟨r, hr, hh, hlegs⟩ := h r' hr'
  have h1' : ¬N e.1 := h1 ▸ head r' hr'
  rcases hlegs l hl with hl | hl
  · obtain ⟨hne, hnp⟩ := hc (e.1, e.2) (mem_negEdges.mpr ⟨r, hr, l, hl, hn, hh.symm.trans h1, h2⟩)
    exact ⟨hne, fun hp => hnp (path hp h1')⟩
  · refine ⟨fun e' => h1' (e' ▸ h2 ▸ hl), fun hp => ?_⟩
    obtain ⟨c, hc⟩ := path_start hp
    obtain ⟨r'', hr'', -, -, he'', -⟩ := mem_depEdges.mp hc
    exact head r'' hr'' (he'' ▸ h2 ▸ hl)

theorem stratified_limit {p : Plan} {S : CSchema} {D : List Dflt} (hS : Shaped p S D) (hs : Stratified S.lv) :
    Stratified (p.limit S).lv := by
  refine stratified_beside (N := Asking p) hs ?_ ?_
  · intro r' h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, _, _, key, t, hk⟩ := hS.rules r hr
      refine ⟨r, rule_lv hr, limitRule_head _ _, fun l hl => ?_⟩
      rw [limitRule_eq hk] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact .inr (lookup_named hk)
      · exact .inl hl
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨_, _, _, key, t, hk, _⟩ := hS.aggs a ha
      refine ⟨a.stand, stand_lv ha, limitAgg_head _ _, fun l hl => ?_⟩
      rw [limitAgg_eq hk] at hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inr (lookup_named hk)
      · exact .inl (List.mem_map.mpr ⟨m, hm, rfl⟩)
  · intro r h
    rcases List.mem_append.mp h with h | h
    · exact (hS.rules r h).2.2.1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact (hS.aggs a ha).2.2.1

/-- A schema's rules and aggregates at the levels of its limited ones. -/
def Plan.levelled (p : Plan) (S : CSchema) : List Stratum :=
  let m := levels (p.limit S).lv
  (List.range (maxL ((ruleHeads (p.limit S).lv).map (lvOf m)) + 1)).map fun k =>
    (S.rules.filter fun r => lvOf m r.head == k, S.aggs.filter fun a => lvOf m a.head == k)

private theorem limit_strata (p : Plan) (S : CSchema) : strataA (p.limit S) = (p.levelled S).map fun s =>
    (s.1.map (limitRule (firsts p.keys)), s.2.map (limitAgg (firsts p.keys))) := by
  simp only [strataA, Plan.levelled, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Plan.limit, List.filter_map, Function.comp_def, limitRule_head, limitAgg_head]

private theorem matched_map {α β : Type} {R : α → β → Prop} {f : α → β} : ∀ (l : List α), (∀ a ∈ l, R a (f a)) →
    Matched R l (l.map f)
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self) (matched_map l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem levelled_mem {p : Plan} {S : CSchema} {s : Stratum} (hs : s ∈ p.levelled S) :
    (∀ r ∈ s.1, r ∈ S.rules) ∧ ∀ a ∈ s.2, a ∈ S.aggs := by
  simp only [Plan.levelled, List.mem_map] at hs
  obtain ⟨k, _, rfl⟩ := hs
  exact ⟨fun r hr => (List.mem_filter.mp hr).1, fun a ha => (List.mem_filter.mp ha).1⟩

theorem levelled_rule {p : Plan} {S : CSchema} {r : JRule} (hr : r ∈ S.rules) : ∃ s ∈ p.levelled S, r ∈ s.1 := by
  have hl : limitRule (firsts p.keys) r ∈ (p.limit S).rules := List.mem_map.mpr ⟨r, hr, rfl⟩
  refine ⟨_, List.mem_map.mpr ⟨lvOf (levels (p.limit S).lv) r.head, List.mem_range.mpr (Nat.lt_succ_of_le (le_maxL
    (List.mem_map.mpr ⟨r.head, head_lv.mpr (.inl ⟨_, hl, limitRule_head _ _⟩), rfl⟩))), rfl⟩, ?_⟩
  exact List.mem_filter.mpr ⟨hr, by simp⟩

theorem levelled_agg {p : Plan} {S : CSchema} {a : Agg.ARule} (ha : a ∈ S.aggs) : ∃ s ∈ p.levelled S, a ∈ s.2 := by
  have hl : limitAgg (firsts p.keys) a ∈ (p.limit S).aggs := List.mem_map.mpr ⟨a, ha, rfl⟩
  refine ⟨_, List.mem_map.mpr ⟨lvOf (levels (p.limit S).lv) a.head, List.mem_range.mpr (Nat.lt_succ_of_le (le_maxL
    (List.mem_map.mpr ⟨a.head, head_lv.mpr (.inr ⟨_, hl, limitAgg_head _ _⟩), rfl⟩))), rfl⟩, ?_⟩
  exact List.mem_filter.mpr ⟨ha, by simp⟩

private theorem limitRule_legs (keys : Keys) (r : JRule) : ∀ l ∈ r.legs, l ∈ (limitRule keys r).legs := by
  intro l hl
  simp only [limitRule]
  split
  · exact List.mem_cons_of_mem _ hl
  · exact hl

private theorem limitAgg_legs (keys : Keys) (a : Agg.ARule) : ∀ l ∈ a.jr.legs, l ∈ (limitAgg keys a).jr.legs := by
  intro l hl
  simp only [limitAgg]
  split
  · exact List.mem_cons_of_mem _ hl
  · exact hl

/-- Strata are in order where the limited ones are. -/
private theorem ok_of_limit (keys : Keys) : ∀ (ps : List Stratum),
    StrataAOK (ps.map fun s => (s.1.map (limitRule keys), s.2.map (limitAgg keys))) → StrataAOK ps
  | [], _ => trivial
  | (Rk, Ak) :: rest, ⟨hread, haread, hden, hok⟩ => by
    have mr : ∀ {R : List JRule} {r}, r ∈ R → limitRule keys r ∈ R.map (limitRule keys) := fun h =>
      List.mem_map.mpr ⟨_, h, rfl⟩
    have ma : ∀ {R : List Agg.ARule} {r}, r ∈ R → limitAgg keys r ∈ R.map (limitAgg keys) := fun h =>
      List.mem_map.mpr ⟨_, h, rfl⟩
    refine ⟨fun l hl p hp => ?_, fun a ha l hl => ?_, fun r hr l hl hn => ?_, ok_of_limit keys rest hok⟩
    · have := hread l (by
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hl
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, mr hr, limitRule_legs keys r l hl⟩)
        · obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp hl
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ma ha, limitAgg_legs keys a l hl⟩))
        _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact ⟨fun r hr => limitRule_head keys r ▸ this.1 _ (mr hr), fun a ha => limitAgg_head keys a ▸ this.2 _ (ma ha)⟩
    · have := haread _ (ma ha) l (limitAgg_legs keys a l hl)
      exact ⟨fun r hr => limitRule_head keys r ▸ this.1 _ (mr hr), fun a ha => limitAgg_head keys a ▸ this.2 _ (ma ha)⟩
    · have := hden _ (mr hr) l (limitRule_legs keys r l hl) hn
      exact ⟨fun r hr => limitRule_head keys r ▸ this.1 _ (mr hr), fun a ha => limitAgg_head keys a ▸ this.2 _ (ma ha)⟩

theorem levelled_ok {p : Plan} {S : CSchema} {D : List Dflt} (hS : Shaped p S D) (hs : Stratified S.lv) : StrataAOK (p.levelled S) :=
  ok_of_limit (firsts p.keys) _ (limit_strata p S ▸ strataA_ok (stratified_limit hS hs))

/-- A schema's strata at its limited rules' levels close to its model. -/
theorem levelled_model {p : Plan} {S : CSchema} {D : List Dflt} (hS : Shaped p S D) (hs : Stratified S.lv) (hsym : ∀ a ∈ S.aggs, a.Sym)
    (P : List Fact) : ∀ f, f ∈ closeStrataA (p.levelled S) P ↔ f ∈ modelSpec S P :=
  stands_unique hs hsym (closeStrataA_stands (levelled_ok hS hs)
    (fun _ => ⟨levelled_rule, fun ⟨_, hp, hr⟩ => (levelled_mem hp).1 _ hr⟩)
    (fun _ => ⟨levelled_agg, fun ⟨_, hp, ha⟩ => (levelled_mem hp).2 _ ha⟩) P) (modelSpec_stands hs P)

/-! ## The names entered facts stand under -/

/-- A fact under its own fact type's name. -/
def plain (D : List Dflt) (f : Fact) : Fact := (unmark D f.1, f.2)

private theorem saidVars_unmarked (D : List Dflt) (legs : List Leg) :
    saidVars (legs.map fun l => { l with ft := unmark D l.ft }) = saidVars legs := by
  simp only [saidVars, List.filter_map, List.flatMap_map, Function.comp_def]

private theorem live_unmarked {D : List Dflt} {A A' : Fact → Prop} (hA : ∀ f, A' f → A (plain D f)) {r : JRule}
    {σ : Nat → String} (h : Live σ r.legs A') : Live σ (unmarked D r).legs A := by
  intro l hl hn
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact hA _ (h m hm hn)

private theorem sees_unmarked {D : List Dflt} {before : List Leg} {σ : Nat → String} {l : Leg} {g : Fact}
    (h : Sees before σ l g) :
    Sees (before.map fun l => { l with ft := unmark D l.ft }) σ { l with ft := unmark D l.ft } (plain D g) where
  ft := congrArg (unmark D) h.ft
  row := h.row
  width := h.width
  val := h.val
  var := fun i v hi hv => h.var i v hi (by rwa [saidVars_unmarked] at hv)

private theorem split_unmarked {D : List Dflt} {r : JRule} {before post : List Leg} {l : Leg}
    (eq : r.legs = before ++ l :: post) : (unmarked D r).legs =
      (before.map fun l => { l with ft := unmark D l.ft }) ++ { l with ft := unmark D l.ft } ::
        post.map fun l => { l with ft := unmark D l.ft } := by
  simp only [unmarked, eq, List.map_append, List.map_cons]

theorem spreads_unmarked {D : List Dflt} {A A' C C' : Fact → Prop} {r : JRule} {K : (Nat → String) → Prop}
    (hA : ∀ f, A' f → A (plain D f)) (hC : ∀ f, C' f → C (plain D f)) (h : Spreads A C (unmarked D r).legs K) :
    Spreads A' C' r.legs K := by
  intro σ live before l post eq g seen ha hc
  exact h σ (live_unmarked hA live) _ _ _ (split_unmarked eq) _ (sees_unmarked seen) (hA g ha) (hC g hc)

theorem supported_unmarked {D : List Dflt} {A A' O O' L : Fact → Prop} {r : JRule} {K : (Nat → String) → Prop}
    (hA : ∀ f, A' f → A (plain D f)) (hO : ∀ f, O' f → O (plain D f)) (h : Supported A O L (unmarked D r).legs K) :
    Supported A' O' (fun f => O' f ∧ L (plain D f)) r.legs K := by
  intro σ live hK before l post eq g seen ho
  exact ⟨ho, h σ (live_unmarked hA live) hK _ _ _ (split_unmarked eq) _ (sees_unmarked seen) (hO g ho)⟩

private theorem unmark_other {D : List Dflt} {k : String} (h : ∀ d ∈ D, k ≠ d.mark) : unmark D k = k := by
  have : D.find? (·.mark == k) = none := List.find?_eq_none.mpr fun d hd => by simpa using (h d hd).symm
  simp [unmark, this]

private theorem unmark_mark {S : CSchema} {D : List Dflt} (hf : Fresh S D) {d : Dflt} (hd : d ∈ D) :
    unmark D d.mark = d.ft := by
  cases h : D.find? (·.mark == d.mark) with
  | none => simpa using List.find?_eq_none.mp h d hd
  | some d' =>
    have he : d'.mark = d.mark := by simpa using List.find?_some h
    rw [hf.apart d' (List.mem_of_find?_eq_some h) d hd he] at h
    simp [unmark, h]

/-! ## An aggregate read as a rule -/

private theorem lt_next {r : JRule} {i : Nat} (h : i ∈ vars r.out ∨ ∃ l ∈ r.legs, i ∈ vars l.args) : i < nextVar r := by
  refine Nat.lt_succ_of_le (le_maxL ?_)
  rcases h with h | ⟨l, hl, h⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, h⟩)

/-- An assignment with the variable a rule does not use set to a value. -/
private def setting' (r : JRule) (σ : Nat → String) (v : String) : Nat → String :=
  fun i => if i = nextVar r then v else σ i

private theorem ev_set {r : JRule} {σ : Nat → String} {v : String} {as : List Arg}
    (h : ∀ i ∈ vars as, i < nextVar r) : as.map (ev (setting' r σ v)) = as.map (ev σ) := by
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | val c => rfl
  | var i =>
    have := h i (mem_vars.mpr ha)
    simp [ev, setting', Nat.ne_of_lt this]

private theorem live_set {r : JRule} {σ : Nat → String} {v : String} {A : Fact → Prop} (h : Live σ r.legs A) :
    Live (setting' r σ v) r.legs A := by
  intro l hl hn
  have := h l hl hn
  rwa [rowOf, ← ev_set (v := v) (fun i hi => lt_next (.inr ⟨l, hl, hi⟩))] at this

private theorem sees_set {r : JRule} {σ : Nat → String} {v : String} {before post : List Leg} {l : Leg} {g : Fact}
    (eq : r.legs = before ++ l :: post) (h : Sees before σ l g) : Sees before (setting' r σ v) l g where
  ft := h.ft
  row := fun hn => (h.row hn).trans (ev_set fun i hi => lt_next (.inr ⟨l, by simp [eq], hi⟩)).symm
  width := h.width
  val := h.val
  var := fun i w hi hw => by
    rw [h.var i w hi hw]
    have : w < nextVar r := lt_next (.inr ⟨l, by simp [eq], mem_vars.mpr (List.mem_of_getElem? hi)⟩)
    simp [setting', Nat.ne_of_lt this]

private theorem says_set (a : Agg.ARule) (σ : Nat → String) (v : String) :
    says (grouped a) (setting' a.jr σ v) = (a.head, a.place (groupOf a σ) v) := by
  have same : groupOf a (setting' a.jr σ v) = groupOf a σ := by
    rw [groupOf, groupOf, ev_set (r := a.jr) (fun i hi => lt_next (.inl hi))]
  rw [says_grouped, same]
  simp [setting']

/-- An aggregate's fact is what the aggregate says as a rule under an assignment that every said leg's row is held of. -/
theorem aggregated {a : Agg.ARule} {P : List Fact} {f : Fact} (h : f ∈ a.derive P) :
    ∃ σ : Nat → String, f = says (grouped a) σ ∧ Live σ (grouped a).legs (· ∈ P) := by
  obtain ⟨σ, v, rfl, live⟩ := aggregate_live h
  exact ⟨setting' a.jr σ v, (says_set a σ v).symm, live_set live⟩

theorem spreads_grouped {a : Agg.ARule} {A C : Fact → Prop}
    (h : Spreads A C (grouped a).legs fun σ => C (says (grouped a) σ)) :
    Spreads A C a.jr.legs fun σ => ∀ v, C (a.head, a.place (groupOf a σ) v) := by
  intro σ live before l post eq g seen ha hc v
  rw [← says_set]
  exact h _ (live_set live) before l post eq g (sees_set eq seen) ha hc

theorem supported_grouped {a : Agg.ARule} {A O L U : Fact → Prop}
    (h : Supported A O L (grouped a).legs fun σ => U (says (grouped a) σ)) :
    Supported A O L a.jr.legs fun σ => ∃ v, U (a.head, a.place (groupOf a σ) v) := by
  rintro σ live ⟨v, hv⟩ before l post eq g seen ho
  exact h (setting' a.jr σ v) (live_set live) (by change U _; rwa [says_set]) before l post eq g (sees_set eq seen) ho

/-! ## The model -/

/-- What the check says of a plan. -/
structure Checked (p : Plan) (e : Schema) (rules : List JRule) : Prop where
  supported : ∀ r ∈ rules, supported p.index e r r.legs.toArray = true
  spreads : ∀ r ∈ rules, ∀ i < r.legs.length, spreads p.index e r r.legs.toArray i = true
  own : ∀ k ∈ p.changes, ownRows p.index e k = true
  keyed : ∀ k key t, (k, key, t) ∈ p.keys ++ p.checks → keyed p.index e k key t = true

theorem checked {p : Plan} {e : Schema} {rules : List JRule} {ucs among : List (String × List Nat)}
    (h : p.ok e rules ucs among = true) : Checked p e rules ∧ (∀ k span, (k, span) ∈ ucs → alike p.index e k span = true) ∧
      ∀ h span, (h, span) ∈ among → ∀ key t, (p.keys ++ p.checks).lookup h = some (key, t) →
        ∀ j, key = some j → j ∈ span := by
  simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hr, ho⟩, hk⟩, hu⟩, hw⟩ := h
  refine ⟨⟨fun r h => (hr r h).1, fun r h i hi => (hr r h).2 i (by simpa using hi), ho,
    fun k key t h => hk (k, key, t) h⟩, fun k span h => hu (k, span) h, ?_⟩
  rintro h span hm key t hl j rfl
  have := hw (h, span) hm
  simp only [Plan.index, firsts_get, hl, Option.all_some] at this
  exact List.contains_iff_mem.mp this

private theorem lookup_mem' {β : Type} {k : String} {v : β} : ∀ {l : List (String × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk
      obtain rfl := eq_of_beq hk
      simp only [Option.some.injEq] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

section
variable {p : Plan} {e : Schema} {rules : List JRule} {T : Values} {O E : Fact → Prop}

/-- A stored fact asked for is read. -/
theorem wanted_read (ok : Checked p e rules) (stored : ∀ f, O f → e.tables.contains f.1 = true) {f : Fact}
    (h : Wanted p T f) (ho : O f) : Read p T O f := by
  obtain ⟨key, t, hk, hT⟩ := h
  have := ok.keyed _ _ _ (lookup_mem' hk)
  simp only [keyed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', stored f ho, Bool.true_eq_false, false_or] at this
  obtain ⟨es, he⟩ := read_node.mp this.2
  exact ⟨ho, _, es, he, rfl, _, hT, fun j hj => by rw [← hj]⟩

/-- A stored fact the change covers is read. -/
theorem covered_read (ok : Checked p e rules) (stored : ∀ f, O f → e.tables.contains f.1 = true) {f : Fact}
    (h : Covered p T f) (ho : O f) : Read p T O f := by
  have := ok.own _ h.1
  simp only [ownRows, stored f ho, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    List.isEmpty_iff] at this
  obtain ⟨x, hx, hc, hn⟩ := this
  obtain ⟨es, he⟩ := read_node.mp hn
  obtain ⟨vs, hvs, hx⟩ := mem_view.mp hx
  exact ⟨ho, _, es, he, rfl, _, h.2 vs hvs x hx fun i c h => by simp [hc] at h, fun j hj => by
    rw [show x.pos = some j from hj]⟩

/-- A covered conclusion is asked for where it has a key. -/
theorem covered_wanted (ok : Checked p e rules) {f : Fact} (h : Covered p T f) {key : Option Nat} {t : Tag}
    (hk : (p.keys ++ p.checks).lookup f.1 = some (key, t)) : Wanted p T f := by
  have := ok.keyed _ _ _ (lookup_mem' hk)
  simp only [keyed, Bool.and_eq_true, List.contains_iff_mem] at this
  obtain ⟨es, hes, he⟩ := mem_view.mp this.1
  exact ⟨key, t, hk, h.2 es hes _ he fun i c h => by simp at h⟩

/-- A covered fact is asked for where its fact type has a key. -/
theorem covered_wants (ok : Checked p e rules) {f : Fact} (h : Covered p T f) {key : Option Nat} {t : Tag}
    (hk : p.keys.lookup f.1 = some (key, t)) : Wants p T f := by
  have := ok.keyed _ _ _ (List.mem_append_left _ (lookup_mem' hk))
  simp only [keyed, Bool.and_eq_true, List.contains_iff_mem] at this
  obtain ⟨es, hes, he⟩ := mem_view.mp this.1
  exact ⟨key, t, hk, h.2 es hes _ he fun i c h => by simp at h⟩

end

/-- A fact loaded: one read, or, under a name entered facts stand under, one asked for. -/
def Loads (p : Plan) (T : Values) (O : Fact → Prop) (D : List Dflt) (f : Fact) : Prop :=
  if isMark D f.1 then Wants p T (plain D f) else Read p T O f

private theorem keyArgs_get {K : List Nat} {base : Nat} : ∀ (as : List Arg) (q i : Nat), K.contains (q + i) = true →
    (keyArgs K base q as)[i]? = as[i]?
  | [], _, _, _ => by simp [keyArgs]
  | a :: as, q, 0, h => by simp only [Nat.add_zero] at h; simp only [keyArgs, h, ↓reduceIte, List.getElem?_cons_zero]
  | a :: as, q, i + 1, h => by
    simp only [keyArgs, List.getElem?_cons_succ]
    exact keyArgs_get as (q + 1) i (by rw [← h]; congr 1; omega)

private theorem keyArgs_len {K : List Nat} {base : Nat} : ∀ (as : List Arg) (q : Nat),
    (keyArgs K base q as).length = as.length
  | [], _ => rfl
  | a :: as, q => by simp [keyArgs, keyArgs_len as]

/-- An entered fact a rule yields to is asked for where the rule's conclusion is. -/
private theorem hold_wants {S : CSchema} {D : List Dflt} (hf : Fresh S D) {p : Plan} {T : Values}
    (hS : Shaped p (marked S D) D) {r : JRule} (hr : r ∈ S.rules) {d : Dflt} (hd : D.find? (·.ft == r.head) = some d)
    {K : List Nat} (hK : K ∈ d.keys) {σ : Nat → String} {before post : List Leg}
    (eq : (yield D r).legs = before ++ holdLeg d r K :: post) {g : Fact} (seen : Sees before σ (holdLeg d r K) g)
    (hw : Wants p T (says r σ)) : Wants p T (plain D g) := by
  have hdD := List.mem_of_find?_eq_some hd
  have hft : d.ft = r.head := by simpa using List.find?_some hd
  have hpl : plain D g = (r.head, g.2) := by
    rw [plain, seen.ft]
    exact Prod.ext ((unmark_mark hf hdD).trans hft) rfl
  obtain ⟨key, t, hk, hT⟩ := hw
  refine ⟨key, t, by rw [hpl]; exact hk, ?_⟩
  suffices h : valueAt? (plain D g) key = valueAt? (says r σ) key by rwa [h]
  cases key with
  | none => rfl
  | some j =>
    have hj : j ∈ K := hS.within d hdD j t (hft ▸ hk) K hK
    have hc : K.contains (0 + j) = true := by simpa using hj
    -- the rule's own legs come before the one it yields by
    have hlegs : (yield D r).legs = r.legs ++ d.keys.map (holdLeg d r) := by simp only [yield, hd]
    have own : ∀ l ∈ r.legs, l ∈ before := by
      rw [hlegs, List.append_eq_append_iff] at eq
      rcases eq with ⟨as, h1, h2⟩ | ⟨cs, h1, h2⟩
      · exact fun l hl => h1 ▸ List.mem_append_left _ hl
      · cases cs with
        | nil => exact fun l hl => by simpa [h1] using hl
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at h2
          have hm : holdLeg d r K ∈ r.legs := by rw [h1, h2.1]; simp
          exact absurd rfl ((hf.free d hdD r (rule_lv hr)).2 _ hm)
    have hr' : yield D r ∈ (marked S D).rules := mem_marked.mpr (.inl ⟨r, hr, rfl⟩)
    have safe := (hS.rules _ hr').1.2.2.2.1
    have out : (yield D r).out = r.out := by simp only [yield, hd]
    have hg := @keyArgs_get K (nextVar r) r.out 0 j hc
    have value : g.2[j]? = (r.out.map (ev σ))[j]? := by
      rw [List.getElem?_map]
      cases ho : r.out[j]? with
      | none =>
        have h1 : r.out.length ≤ j := List.getElem?_eq_none_iff.mp ho
        have h2 := seen.width
        simp only [holdLeg, keyArgs_len] at h2
        exact List.getElem?_eq_none_iff.mpr (by omega)
      | some a =>
        rw [ho] at hg
        cases a with
        | val c => exact seen.val j c hg
        | var v =>
          refine seen.var j v hg ?_
          obtain ⟨l, hl, hv⟩ := safe v (by
            change v ∈ vars (yield D r).out
            rw [out]; exact mem_vars.mpr (List.mem_of_getElem? ho))
          have hn : l.neg = false := saidOf_said l hl
          have hl : l ∈ (yield D r).legs := (List.mem_filter.mp hl).1
          rw [hlegs] at hl
          rcases List.mem_append.mp hl with hl | hl
          · exact mem_saidVars.mpr ⟨l, own l hl, hn, hv⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
            cases hn
    simp only [valueAt?, hpl, says, Option.bind_some, value]

/-- **Only what is asked for is run.** A limited rule whose conclusion nothing asks for derives nothing: so closing the
rules and aggregates of the conclusions asked for closes them all, folds answer alike, and the rounds the emitted
program runs are the ones charged (Core.repairModelV_steps). -/
theorem limit_selected {p : Plan} {S : CSchema} {D : List Dflt} (hS : Shaped p S D) {X : List Fact} {H : List String}
    (names : ∀ h ∈ H, ¬Asking p h) (chosen : ∀ h v, (asked h, v) ∈ X → h ∈ H) :
    Signed.Idle (p.limit S).rules H X ∧
      closeStrataA (repairStrata H (strataA (p.limit S))) X = modelSpec (p.limit S) X ∧
      answersA (repairStrata H (strataA (p.limit S))) X = answersSpec (p.limit S) X := by
  have rule : ∀ r ∈ (p.limit S).rules, r.head ∈ H ∨ Signed.Bare H X r := by
    intro r hr
    obtain ⟨r, own, rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, _, _, key, t, hk⟩ := hS.rules r own
    rw [limitRule_eq hk]
    refine (Classical.em (r.head ∈ H)).imp_right fun hn => ⟨_, List.mem_cons_self, rfl, ?_, fun v hv => hn (chosen _ v hv)⟩
    exact fun hm => names _ hm (lookup_named hk)
  have agg : ∀ a ∈ (p.limit S).aggs, a.head ∈ H ∨ Signed.Bare H X a.jr := by
    intro a ha
    obtain ⟨a, own, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, _, key, t, hk, _⟩ := hS.aggs a own
    rw [limitAgg_eq hk]
    refine (Classical.em (a.head ∈ H)).imp_right fun hn => ⟨_, List.mem_cons_self, rfl, ?_, fun v hv => hn (chosen _ v hv)⟩
    exact fun hm => names _ hm (lookup_named hk)
  refine ⟨fun r hr => (rule r hr).imp_right .inr, Signed.strata_selected H _ X fun q hq => ?_⟩
  obtain ⟨hr, ha⟩ := mem_strataA hq
  exact ⟨fun r h => rule r (hr r h), fun a h => agg a (ha a h)⟩

/-- The slice of a population the limited rules start from: the values asked for; of the facts entered, those asked for,
covered or loaded; and of the model before the change, the facts loaded that are neither asked for nor covered. -/
structure Sliced (p : Plan) (T : Values) (O : Fact → Prop) (S : CSchema) (D : List Dflt) (P Q X : List Fact) : Prop where
  asks : Asks p T X
  sound : ∀ f ∈ X, f ∈ Q ∨ (f ∈ modelSpec S P ∧ ¬Wants p T f ∧ f.1 ∈ ruleHeads S.lv) ∨ Asking p f.1
  complete : ∀ f ∈ Q, Wants p T f ∨ Covered p T (plain D f) ∨ f ∈ modelSpec S P ∧ Loads p T O D f → f ∈ X
  stay : ∀ f ∈ modelSpec S P, Loads p T O D f → ¬Wants p T f → ¬Covered p T (plain D f) → f ∈ X

/-- **The limited rules give the model.** Where the tags hold what the plan says of a change, the limited schema, closed
over the slice the plan loads, gives only facts of the model after the change, and gives each of those that is asked
for, that the change covers or that the plan loaded. -/
theorem limited_model {S : CSchema} {D : List Dflt} (hf : Fresh S D) (hs : Stratified S.lv) (hsym : ∀ a ∈ S.aggs, a.Sym)
    {p : Plan} {e : Schema} {arity : List (String × Nat)} {ucs among : List (String × List Nat)}
    (ok : p.ok e (followed S D arity) ucs among = true)
    (shape : p.shapes (marked S D) D = true) {T : Values} {O E : Fact → Prop} (closed : Closed p T O E)
    (tabled : ∀ f, O f → e.tables.contains f.1 = true) {P Q X : List Fact}
    (stored : ∀ f ∈ modelSpec (marked S D) P, O (plain D f))
    (same : ∀ f, ¬Covered p T (plain D f) → (f ∈ P ↔ f ∈ Q)) (slice : Sliced p T O (marked S D) D P Q X) :
    (∀ f ∈ modelSpec (p.limit (marked S D)) X, f ∈ modelSpec (marked S D) Q ∨ Asking p f.1) ∧
      ∀ f ∈ modelSpec (marked S D) Q, Wants p T f ∨ Covered p T (plain D f) ∨
        f ∈ modelSpec (marked S D) P ∧ Loads p T O D f → f ∈ modelSpec (p.limit (marked S D)) X := by
  have ok := (checked ok).1
  have hS := shaped shape
  have hs' := stratified_marked hf hs
  have model := fun P => levelled_model hS hs' (show ∀ a ∈ (marked S D).aggs, a.Sym from hsym) P
  generalize hps : p.levelled (marked S D) = ps at model
  have mem : ∀ s ∈ ps, (∀ r ∈ s.1, r ∈ (marked S D).rules) ∧ ∀ a ∈ s.2, a ∈ (marked S D).aggs := fun s h =>
    levelled_mem (hps ▸ h)
  let O' : Fact → Prop := fun f => f ∈ closeStrataA ps P
  let C' : Fact → Prop := fun f => Covered p T (plain D f)
  let A' : Fact → Prop := fun f => O' f ∨ C' f
  let A : Fact → Prop := fun f => O f ∨ Covered p T f
  have within : Within p T e A O := ⟨tabled, fun f h => h.imp_right .inl⟩
  have hO : ∀ f, O' f → O (plain D f) := fun f h => stored f ((model P f).mp h)
  have hA : ∀ f, A' f → A (plain D f) := fun f h => h.imp (hO f) id
  have headPlain : ∀ r ∈ (marked S D).lv, ∀ v, plain D (r.head, v) = (r.head, v) := fun r hr v => by
    rw [plain, unmark_other fun d hd => marked_head hf hr hd]
  have wantsPlain : ∀ f, Wants p T f → plain D f = f := by
    rintro ⟨k, v⟩ ⟨key, t, hk, _⟩
    rw [plain, unmark_other fun d hd he => by rw [he, hS.marks d hd] at hk; cases hk]
  have aggLegs : ∀ a ∈ S.aggs, unmarked D (grouped a) = grouped a := fun a ha => by
    have : (grouped a).legs.map (fun l => { l with ft := unmark D l.ft }) = (grouped a).legs := by
      refine (List.map_congr_left fun l hl => ?_).trans (List.map_id _)
      have hno : ∀ d ∈ D, l.ft ≠ d.mark := fun d hd =>
        (hf.free d hd _ (stand_lv ha)).2 { l with neg := true } (List.mem_map.mpr ⟨l, hl, rfl⟩)
      rw [unmark_other hno]
      rfl
    rw [unmarked, this]
  have followedRule : ∀ r ∈ S.rules, yielding D r ∈ followed S D arity := fun r hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have followedAgg : ∀ a ∈ S.aggs, grouped a ∈ followed S D arity := fun a ha =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have spread : AllSpread A' C' ps := by
    refine fun s h => ⟨fun r hr => ?_, fun a ha => ⟨hsym a ((mem s h).2 a ha), ?_⟩⟩
    · have hr := (mem s h).1 r hr
      have key : ∀ σ, plain D (says r σ) = says r σ := fun σ => headPlain r (rule_lv hr) _
      rcases mem_marked.mp hr with ⟨r, hr', rfl⟩ | ⟨d, hd, rfl⟩
      · have := spreads_unmarked (A' := A') (C' := C') hA (fun _ h => h)
          (spreads_sound closed within (ok.spreads _ (followedRule r hr')))
        intro σ live before l post eq g seen ha hc
        change Covered p T (plain D _)
        rw [key]
        exact this σ live before l post eq g seen ha hc
      · intro σ _ before l post eq g seen _ hc
        have hl : l ∈ (standRule d).legs := by simp [eq]
        simp only [standRule, List.mem_singleton] at hl
        subst hl
        have : plain D g = says (standRule d) σ := by
          rw [← key, plain, plain]
          refine Prod.ext ?_ (seen.row rfl)
          rw [seen.ft, unmark_mark hf hd]
          exact (unmark_other fun d' hd' he => hf.other d' hd' d hd he.symm).symm
        change Covered p T (plain D _)
        rw [key, ← this]
        exact hc
    · have ha := (mem s h).2 a ha
      have := spreads_grouped (spreads_sound closed within (ok.spreads _ (followedAgg a ha)))
      intro σ live before l post eq g seen hA' hc v
      change Covered p T (plain D _)
      rw [show plain D (a.head, _) = _ from headPlain a.stand (stand_lv ha) _]
      have := spreads_unmarked (r := grouped a) (A' := A') (C' := C')
        (K := fun σ => ∀ v, Covered p T (a.head, a.place (groupOf a σ) v)) hA (fun _ h => h)
        (by rw [aggLegs a ha]; exact this)
      exact this σ live before l post eq g seen hA' hc v
  have unmarked' : ∀ {f : Fact}, (∀ d ∈ D, f.1 ≠ d.mark) → Read p T O (plain D f) → Loads p T O D f := by
    intro f h hr
    have hm : isMark D f.1 = false := by
      rw [← Bool.not_eq_true, isMark_iff]
      rintro ⟨d, hd, he⟩
      exact h d hd he.symm
    simp only [Loads, hm, Bool.false_eq_true, ↓reduceIte]
    rwa [plain, unmark_other h] at hr
  have marked' : ∀ {f : Fact} {d : Dflt}, d ∈ D → f.1 = d.mark → Wants p T (plain D f) → Loads p T O D f := by
    intro f d hd he hw
    have hm : isMark D f.1 = true := isMark_iff.mpr ⟨d, hd, he.symm⟩
    simp only [Loads, hm, ↓reduceIte]
    exact hw
  have support : AllSupported A' O' (Wants p T) (fun f => O' f ∧ Loads p T O D f) ps := by
    refine fun s h => ⟨fun r hr => ?_, fun a ha => ?_⟩
    · have hr := (mem s h).1 r hr
      rcases mem_marked.mp hr with ⟨r, hr', rfl⟩ | ⟨d, hd, rfl⟩
      · have := supported_unmarked (A' := A') (O' := O') hA hO
          (supported_sound closed within (ok.supported _ (followedRule r hr')))
        intro σ live hu before l post eq g seen ho
        have hu' := hu
        have hu : Wants p T (says r σ) := by
          have : says (yield D r) σ = says r σ := by simp only [says, yield]; split <;> rfl
          exact this ▸ hu
        refine ⟨ho, ?_⟩
        have hl : l ∈ (yield D r).legs := by simp [eq]
        cases hd : D.find? (·.ft == r.head) with
        | none =>
          rw [show (yield D r).legs = r.legs by simp only [yield, hd]] at hl
          exact unmarked' (fun d hd' => seen.ft ▸ (hf.free d hd' r (rule_lv hr')).2 l hl)
            (this σ live (wanted hu') before l post eq g seen ho).2
        | some d =>
          rw [show (yield D r).legs = r.legs ++ d.keys.map (holdLeg d r) by simp only [yield, hd]] at hl
          rcases List.mem_append.mp hl with hl | hl
          · exact unmarked' (fun d hd' => seen.ft ▸ (hf.free d hd' r (rule_lv hr')).2 l hl)
              (this σ live (wanted hu') before l post eq g seen ho).2
          · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hl
            exact marked' (List.mem_of_find?_eq_some hd) seen.ft (hold_wants hf hS hr' hd hK eq seen hu)
      · intro σ _ hu before l post eq g seen ho
        have hl : l ∈ (standRule d).legs := by simp [eq]
        simp only [standRule, List.mem_singleton] at hl
        subst hl
        have : plain D g = says (standRule d) σ := by
          refine Prod.ext ?_ (seen.row rfl)
          rw [plain, seen.ft, unmark_mark hf hd]
          rfl
        exact ⟨ho, marked' hd seen.ft (this ▸ hu)⟩
    · have ha := (mem s h).2 a ha
      have := supported_grouped (U := Wanted p T) (supported_sound closed within (ok.supported _ (followedAgg a ha)))
      intro σ live hu before l post eq g seen ho
      have hl : l ∈ a.jr.legs := by simp [eq]
      refine ⟨ho, unmarked' (fun d hd => ?_) (supported_unmarked (r := grouped a) (A' := A') (O' := O') hA hO
        (by rw [aggLegs a ha]; exact this) σ live (hu.imp fun _ h => wanted h) before l post eq g seen ho).2⟩
      rw [seen.ft]
      exact (hf.free d hd _ (stand_lv ha)).2 { l with neg := true } (List.mem_map.mpr ⟨l, hl, rfl⟩)
  have heads : ∀ k, Heads ps k ↔ k ∈ ruleHeads (marked S D).lv := by
    intro k
    rw [head_lv]
    constructor
    · rintro ⟨s, h, ⟨r, hr, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · exact .inl ⟨r, (mem s h).1 r hr, rfl⟩
      · exact .inr ⟨a, (mem s h).2 a ha, rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨a, ha, rfl⟩)
      · obtain ⟨s, h, hr⟩ := levelled_rule (p := p) hr
        exact ⟨s, hps ▸ h, .inl ⟨r, hr, rfl⟩⟩
      · obtain ⟨s, h, ha⟩ := levelled_agg (p := p) ha
        exact ⟨s, hps ▸ h, .inr ⟨a, ha, rfl⟩⟩
  have headKey : ∀ k, Heads ps k → (¬Asking p k ∧ (∀ v, plain D (k, v) = (k, v)) ∧ ∃ key t, p.keys.lookup k = some (key, t)) := by
    rintro k ⟨s, h, ⟨r, hr, rfl⟩ | ⟨a, ha, rfl⟩⟩
    · have hr := (mem s h).1 r hr
      obtain ⟨_, _, hn, hk⟩ := hS.rules r hr
      exact ⟨hn, headPlain r (rule_lv hr), hk⟩
    · have ha := (mem s h).2 a ha
      obtain ⟨_, _, hn, key, t, hk, _⟩ := hS.aggs a ha
      exact ⟨hn, headPlain a.stand (stand_lv ha), key, t, hk⟩
  have hok : StrataAOK ps := hps ▸ levelled_ok hS hs'
  have asked : Asked (Asks p T) O' C' (Wants p T) (fun f => O' f ∧ Loads p T O D f) ps := {
    own := fun f hu ho => ⟨ho, by
      have hp := wantsPlain f hu
      refine unmarked' (fun d hd he => ?_) (hp.symm ▸ wanted_read ok tabled (wanted hu) (hp ▸ hO f ho))
      obtain ⟨key, t, hk, _⟩ := hu
      rw [he, hS.marks d hd] at hk
      cases hk⟩
    old := fun f h => h.1
    covers := by
      rintro ⟨k, v⟩ hc hh
      obtain ⟨_, hp, key, t, hk⟩ := headKey _ hh
      exact covered_wants ok (hp v ▸ hc) hk
    silent := by
      intro s h a ha σ v w
      have ha := (mem s h).2 a ha
      obtain ⟨_, _, _, key, t, hk, hp⟩ := hS.aggs a ha
      rintro ⟨key', t', hk', hT⟩
      simp only [hk, Option.some.injEq, Prod.mk.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      exact ⟨key, t, hk, by rwa [place_key hp (length_group hp σ) w v]⟩
    kept := by
      intro s t asks new sub h key tag hk x
      rw [← asks h key tag hk x]
      refine ⟨fun ht => (new _ ht).resolve_right fun hh => (headKey _ hh).1 (lookup_named hk), sub _⟩ }
  have within' := model_within ps P Q hok (O := O') (C := C') (fun f h => h) spread same
  have result := model_asked (Asks := Asks p T) (N := fun f => Asking p f.1) (fun f h => h) ps
    (ps.map fun s => (s.1.map (limitRule (firsts p.keys)), s.2.map (limitAgg (firsts p.keys)))) P Q X
    (matched_map ps fun s h => narrowed hS (mem s h).1 (mem s h).2) hok (fun f => Iff.rfl) (fun f h => .inl h) within' same
    spread support asked
    (fun s h => ⟨fun r hr l hl f hn he => (hS.rules r ((mem s h).1 r hr)).2.1 l hl (he ▸ hn),
      fun a ha l hl f hn he => (hS.aggs a ((mem s h).2 a ha)).2.1 l hl (he ▸ hn)⟩)
    slice.asks
    { sound := fun f h => (slice.sound f h).imp_right fun h => h.imp_left fun ⟨h1, h2, h3⟩ =>
        ⟨(model P f).mpr h1, h2, (heads _).mpr h3⟩
      complete := fun f h hn => slice.complete f h (hn.imp_right fun h => h.imp_right fun ⟨h1, h2⟩ => ⟨(model P f).mp h1, h2⟩)
      stay := fun f ⟨h1, h2⟩ => slice.stay f ((model P f).mp h1) h2 }
  rw [← hps, ← limit_strata] at result
  refine ⟨fun f h => (result.1 f h).imp_left ((model Q f).mp <| hps ▸ ·), fun f h hn => ?_⟩
  refine result.2 f (hps ▸ (model Q f).mpr h) (hn.imp_right fun h => h.imp_right fun ⟨h1, h2⟩ => ⟨(model P f).mpr h1, h2⟩)

/-! ## The constraints -/

section
variable {p : Plan} {e : Schema} {rules : List JRule} {T : Values} {O E : Fact → Prop}

/-- What a slice of a population holds: of the fact types a join reads only facts of it, and each it holds that is
covered, literal or read. -/
structure Part (p : Plan) (T : Values) (e : Schema) (O : Fact → Prop) (r : JRule) (N Z : List Fact) : Prop where
  sound : ∀ f ∈ Z, ∀ l ∈ r.legs, f.1 = l.ft → f ∈ N
  complete : ∀ f ∈ N, Covered p T f ∨ e.literal.contains f.1 = true ∨ Read p T O f → f ∈ Z

/-- **A constraint's join over a slice.** Over a slice of a population whose facts are stored, covered or literal, a
join gives each row asked for exactly where it does over the population. -/
theorem row_same (closed : Closed p T O E) (ok : Checked p e rules) {A : Fact → Prop} (within : Within p T e A O)
    {r : JRule} (hr : r ∈ rules) {N Z : List Fact} (hN : ∀ f ∈ N, A f) (part : Part p T e O r N Z) {f : Fact}
    (hf : Wanted p T f) : f ∈ derive Z r ↔ f ∈ derive N r := by
  have support := supported_sound closed within (ok.supported r hr)
  have held : ∀ g ∈ N, (O g → Read p T O g) → g ∈ Z := fun g hg h =>
    part.complete g hg ((within.all g (hN g hg)).elim (fun o => .inr (.inr (h o))) fun h => h.imp_right .inl)
  constructor
  · intro h
    obtain ⟨σ, rfl, live, replay⟩ := derived h
    have liveN : Live σ r.legs (· ∈ N) := fun l hl hn => part.sound _ (live l hl hn) l hl rfl
    exact replay N liveN fun before l post eq _ g seen hg =>
      held g hg (support σ (fun l hl hn => hN _ (liveN l hl hn)) hf before l post eq g seen)
  · intro h
    obtain ⟨σ, rfl, live, replay⟩ := derived h
    have liveA : Live σ r.legs A := fun l hl hn => hN _ (live l hl hn)
    refine replay Z (fun l hl hn => ?_) (fun before l post eq _ g seen hg => part.sound g hg l (by simp [eq]) seen.ft)
    obtain ⟨before, post, eq⟩ := List.append_of_mem hl
    exact held _ (live l hl hn) (support σ liveA hf before l post eq _ (sees_rowOf before σ hn))

/-- A join gives an uncovered row before a change exactly where it does after it. -/
theorem row_kept (closed : Closed p T O E) (ok : Checked p e rules) {A : Fact → Prop} (within : Within p T e A O)
    {r : JRule} (hr : r ∈ rules) {M N : List Fact} (hM : ∀ f ∈ M, A f) (hN : ∀ f ∈ N, A f)
    (same : ∀ f, ¬Covered p T f → (f ∈ M ↔ f ∈ N)) {f : Fact} (hf : ¬Covered p T f) :
    f ∈ derive M r ↔ f ∈ derive N r := by
  have spread := spreads_sound closed within (ok.spreads r hr)
  constructor
  · exact fun h => derive_uncovered spread hM hN (fun _ _ _ g hg _ hc => (same g hc).mp hg)
      (fun _ _ _ g hg _ hc => (same g hc).mpr hg) h fun σ he => he ▸ hf
  · exact fun h => derive_uncovered spread hN hM (fun _ _ _ g hg _ hc => (same g hc).mpr hg)
      (fun _ _ _ g hg _ hc => (same g hc).mp hg) h fun σ he => he ▸ hf

/-- **The verdict.** What a constraint's join gives after a change and did not before is the same over the slices as
over the populations. -/
theorem verdict (closed : Closed p T O E) (ok : Checked p e rules) {A : Fact → Prop} (within : Within p T e A O)
    {r : JRule} (hr : r ∈ rules) {M N Y Z : List Fact} (hM : ∀ f ∈ M, A f) (hN : ∀ f ∈ N, A f)
    (same : ∀ f, ¬Covered p T f → (f ∈ M ↔ f ∈ N)) (before : Part p T e O r M Y) (after : Part p T e O r N Z)
    (alike : ∀ f, ¬Covered p T f → ∀ l ∈ r.legs, f.1 = l.ft → (f ∈ Y ↔ f ∈ Z)) (f : Fact) :
    f ∈ derive Z r ∧ f ∉ derive Y r ↔ f ∈ derive N r ∧ f ∉ derive M r := by
  by_cases hc : Covered p T f
  · by_cases hh : f.1 = r.head
    · have := ok.supported r hr
      simp only [supported] at this
      split at this
      · cases this
      · rename_i key t hk
        have hw : Wanted p T f := covered_wanted ok hc (key := key) (t := t)
          (by rw [hh]; simpa [Plan.index, firsts_get] using hk)
        rw [row_same closed ok within hr hM before hw, row_same closed ok within hr hN after hw]
    · exact ⟨fun h => absurd (derive_fst h.1).1 hh, fun h => absurd (derive_fst h.1).1 hh⟩
  · have hY : ∀ g ∈ Y, (∃ l ∈ r.legs, g.1 = l.ft) → A g := fun g hg ⟨l, hl, he⟩ => hM g (before.sound g hg l hl he)
    have hZ : ∀ g ∈ Z, (∃ l ∈ r.legs, g.1 = l.ft) → A g := fun g hg ⟨l, hl, he⟩ => hN g (after.sound g hg l hl he)
    have spread := spreads_sound closed within (ok.spreads r hr)
    have go : ∀ {Y Z : List Fact}, (∀ g ∈ Y, (∃ l ∈ r.legs, g.1 = l.ft) → A g) →
        (∀ g ∈ Z, (∃ l ∈ r.legs, g.1 = l.ft) → A g) →
        (∀ f, ¬Covered p T f → ∀ l ∈ r.legs, f.1 = l.ft → (f ∈ Y ↔ f ∈ Z)) → f ∈ derive Y r → f ∈ derive Z r := by
      intro Y Z hY hZ alike h
      obtain ⟨σ, rfl, live, replay⟩ := derived h
      have liveA : Live σ r.legs A := fun l hl hn => hY _ (live l hl hn) ⟨l, hl, rfl⟩
      refine replay Z (fun l hl hn => ?_) (fun before l post eq _ g seen hg => ?_)
      · obtain ⟨before, post, eq⟩ := List.append_of_mem hl
        exact (alike _ (fun h => hc (spread σ liveA before l post eq _ (sees_rowOf before σ hn)
          (liveA l hl hn) h)) l hl rfl).mp (live l hl hn)
      · have hl : l ∈ r.legs := by simp [eq]
        exact (alike g (fun h => hc (spread σ liveA before l post eq g seen (hZ g hg ⟨l, hl, seen.ft⟩) h)) l hl
          seen.ft).mpr hg
    rw [row_kept closed ok within hr hM hN same hc]
    exact ⟨fun h => absurd (go hZ hY (fun f h l hl he => (alike f h l hl he).symm) h.1) h.2, fun h => absurd h.1 h.2⟩

/-- A stored fact alike a covered one at the roles a uniqueness constraint spans is read. -/
theorem alike_read (stored : ∀ f, O f → e.tables.contains f.1 = true) {k : String} {span : List Nat}
    (h : alike p.index e k span = true) {f g : Fact} (hf : Covered p T f) (hk : f.1 = k) (hg : O g) (hk' : g.1 = k)
    (same : ∀ j ∈ span, valueAt? g (some j) = valueAt? f (some j)) : Read p T O g := by
  have ht := stored g hg
  rw [hk'] at ht
  have hc : p.index.changes.contains k = true := changes_iff.mpr (hk ▸ hf.1)
  simp only [alike, ht, hc, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨x, hx, ⟨hcs, hp⟩, hn⟩ := h
  obtain ⟨es, he⟩ := read_node.mp hn
  obtain ⟨vs, hvs, hx⟩ := mem_view.mp hx
  refine ⟨hg, _, es, he, hk', _, hf.2 vs (hk ▸ hvs) x hx fun i c h => by simp [hcs] at h, fun j hj => ?_⟩
  change x.pos = some j at hj
  rw [hj] at hp ⊢
  exact same j (List.contains_iff_mem.mp (by simpa using hp))

/-- Rows alike at the roles a constraint compares them by are asked for together. -/
theorem wanted_alike {h : String} {among : List Nat}
    (hw : ∀ key t, (p.keys ++ p.checks).lookup h = some (key, t) → ∀ j, key = some j → j ∈ among) {f g : Fact}
    (hf : f.1 = h) (hg : g.1 = h) (same : ∀ j ∈ among, valueAt? g (some j) = valueAt? f (some j))
    (wanted : Wanted p T f) : Wanted p T g := by
  obtain ⟨key, t, hk, hT⟩ := wanted
  refine ⟨key, t, by rw [hg, ← hf]; exact hk, ?_⟩
  cases key with
  | none => exact hT
  | some j => rw [same j (hw _ _ (hf ▸ hk) j rfl)]; exact hT

/-- A plan checked over some rules is checked over fewer. -/
theorem ok_fewer {rules more : List JRule} {ucs among : List (String × List Nat)}
    (h : p.ok e (rules ++ more) ucs among = true) : p.ok e rules ucs among = true := by
  simp only [Plan.ok, List.all_append, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-! ### A uniqueness constraint that only warns

The store can hold facts that break it. So what breaks it is found as a pair of facts alike at its roles, a row of a
join, and the verdict on that join is the verdict on the constraint. -/

theorem alikeRule_safe (h k : String) (n : Nat) (span : List Nat) : Safe (alikeRule h k n span) := by
  refine ⟨fun i hi => ?_, by simp [alikeRule]⟩
  simp only [alikeRule, vars, List.filterMap_append, List.mem_append] at hi ⊢
  rcases hi with hi | hi
  · exact ⟨_, List.mem_cons_self, hi⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hi⟩

/-- Its rows are the pairs of facts alike at the roles. -/
theorem mem_alikeRule {h k : String} {n : Nat} {span : List Nat} {P : List Fact} {x y : List String}
    (hx : x.length = n) (hy : y.length = n) (same : ∀ i ∈ span, x[i]? = y[i]?) :
    (h, x ++ y) ∈ derive P (alikeRule h k n span) ↔ (k, x) ∈ P ∧ (k, y) ∈ P := by
  rw [mem_derive (by intro l hl; simp only [alikeRule, List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> rfl)
    (alikeRule_safe h k n span)]
  simp only [alikeRule, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_append,
    List.map_map, false_implies, implies_true, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨σ, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [hx])
    exact ⟨e1 ▸ h1, e2 ▸ h2⟩
  · rintro ⟨h1, h2⟩
    let σ : Nat → String := fun i => if i < n then x.getD i "" else y.getD (i - n) ""
    have e1 : (List.range n).map (ev σ ∘ Arg.var) = x := by
      refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
      have : i < n := by simpa using hi
      simp [ev, σ, this, hx]
    have e2 : (List.range n).map (ev σ ∘ fun i => Arg.var (if span.contains i then i else n + i)) = y := by
      refine List.ext_getElem (by simp [hy]) fun i hi hi' => ?_
      have hn : i < n := by simpa using hi
      by_cases hs : i ∈ span
      · have := same i hs
        rw [List.getElem?_eq_getElem (hx ▸ hn), List.getElem?_eq_getElem hi', Option.some.injEq] at this
        simp [ev, σ, hs, hn, hx, this]
      · simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.contains_eq_mem, hs, decide_false,
          Bool.false_eq_true, ↓reduceIte, ev, σ, Nat.not_lt.2 (Nat.le_add_right n i), Nat.add_sub_cancel_left]
        simp [hi']
    exact ⟨σ, ⟨e1.symm ▸ h1, e2.symm ▸ h2⟩, by rw [e1, e2]⟩

/-- The pairs of facts alike at a constraint's roles that stand together after a change and did not before are the same
over the slices as over the populations. -/
theorem pairs_same (closed : Closed p T O E) (ok : Checked p e rules) {A : Fact → Prop} (within : Within p T e A O)
    {h k : String} {n : Nat} {span : List Nat} (hr : alikeRule h k n span ∈ rules) {M N Y Z : List Fact}
    (hM : ∀ f ∈ M, A f) (hN : ∀ f ∈ N, A f) (same : ∀ f, ¬Covered p T f → (f ∈ M ↔ f ∈ N))
    (before : Part p T e O (alikeRule h k n span) M Y) (after : Part p T e O (alikeRule h k n span) N Z)
    (alike : ∀ f, ¬Covered p T f → ∀ l ∈ (alikeRule h k n span).legs, f.1 = l.ft → (f ∈ Y ↔ f ∈ Z))
    {x y : List String} (hx : x.length = n) (hy : y.length = n) (hs : ∀ i ∈ span, x[i]? = y[i]?) :
    ((k, x) ∈ Z ∧ (k, y) ∈ Z) ∧ ¬((k, x) ∈ Y ∧ (k, y) ∈ Y) ↔
      ((k, x) ∈ N ∧ (k, y) ∈ N) ∧ ¬((k, x) ∈ M ∧ (k, y) ∈ M) := by
  have v := verdict closed ok within hr hM hN same before after alike (h, x ++ y)
  simpa only [mem_alikeRule hx hy hs] using v

end

end Core.Reach
