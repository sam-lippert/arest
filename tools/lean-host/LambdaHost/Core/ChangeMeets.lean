import LambdaHost.Core.ChangeLoop
import LambdaHost.Core.SourceItems

/-! # The definitions a compile writes answer what the proof of a change asks of them -/
namespace Core.Change
open Mu Algebra JoinForm

/-! ## Which definitions a fact calls -/

/-- The fact types with a definition for each value of their second role, each with its values. -/
def Source.ix (D : Source) : Std.HashMap String (List String) := .ofList D.apart

/-- The name of a fact's definitions, without the word of their family. -/
def cellOf (ix : Std.HashMap String (List String)) (f : Fact) : String :=
  match ix[f.1]? with
  | none => f.1
  | some _ => f.1 ++ " " ++ f.2[1]?.getD ""

/-- A fact of a fact type with a definition for each value of its second role holds one of those values. -/
def Placed (ix : Std.HashMap String (List String)) (f : Fact) : Prop :=
  ∀ vs, ix[f.1]? = some vs → 1 < f.2.length ∧ f.2[1]?.getD "" ∈ vs

theorem ix_apart {D : Source} {k : String} : k ∈ D.apart.map (·.1) ↔ ∃ vs, D.ix[k]? = some vs := by
  rw [← Option.isSome_iff_exists, Std.HashMap.isSome_getElem?_eq_contains, Source.ix, Std.HashMap.contains_ofList, List.contains_iff_mem]

theorem cellName_eq (D : Source) (p : String) (f : Fact) : cellName (D.apart.map (·.1)) p f = p ++ cellOf D.ix f := by
  unfold cellName cellOf
  cases h : D.ix[f.1]? with
  | none =>
    rw [ite_eq_right fun c => by obtain ⟨vs, e⟩ := ix_apart.mp c; rw [h] at e; cases e]
    simp [String.intercalate_cons_cons, String.intercalate_singleton]
  | some vs =>
    rw [ite_eq_left (ix_apart.mpr ⟨vs, h⟩)]
    simp [String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc]

/-- The fact that a leg says under an assignment calls one of the definitions that the leg's part is written to. -/
theorem cellOf_leg {ix : Std.HashMap String (List String)} {l : Join.Leg} {args : List Join.Arg} {σ : Nat → String}
    (vals : ∀ c, l.args[1]? = some (.val c) → args[1]? = some (.val c)) (h : Placed ix (l.ft, args.map (Join.ev σ))) :
    cellOf ix (l.ft, args.map (Join.ev σ)) ∈ cellsOf ix l := by
  unfold cellOf cellsOf
  cases e : ix[l.ft]? with
  | none => simp
  | some vs =>
    obtain ⟨_, h⟩ := h vs e
    simp only at h ⊢
    split
    · rename_i c hc
      have := vals c hc
      simp [this, Join.ev]
    · exact List.mem_map.mpr ⟨_, h, rfl⟩

/-! ## What the definitions a fact calls say together -/

theorem mem_names {cell : Fact → String} {N : List Fact} {n : String} : n ∈ ddS ((groupsO cell N).map (·.1)) ↔ ∃ f ∈ N, cell f = n := by
  rw [mem_ddS]
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    have ne := runsL_ne _ N r hr
    cases r with
    | nil => exact absurd rfl ne.1
    | cons f fs => exact ⟨f, ne.2 f List.mem_cons_self, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have mem : f ∈ (((groupsO cell N).filter (·.1 == cell f)).map (·.2)).flatten := by
      rw [groups_under, under]; exact List.mem_filter.mpr ⟨hf, by simp⟩
    obtain ⟨_, h, _⟩ := List.mem_flatten.mp mem
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    obtain ⟨hg, e⟩ := List.mem_filter.mp hg
    exact List.mem_map.mpr ⟨g, hg, by simpa using e⟩

/-- What the definitions that facts name say, each of its own facts: each says what its parts do. -/
def spoken {α : Type} (cell : Fact → String) (p : String) (parts : List (String × α)) (r : α → List Fact → List Fact) (N : List Fact) : List Fact :=
  (ddS ((groupsO cell N).map (·.1))).flatMap fun n => (parts.filter (p ++ ·.1 == n)).flatMap fun a => r a.2 (under cell N n)

/-- **Parts that say of facts what they say of each are asked by each fact's own definitions as they are by all.** -/
theorem mem_spoken {α : Type} {cell : Fact → String} {p : String} {parts : List (String × α)} {r : α → List Fact → List Fact} {N : List Fact}
    {W : α → Fact → Fact → Prop} (each : ∀ a ∈ parts, ∀ N', (∀ f ∈ N', f ∈ N) → ∀ x, x ∈ r a.2 N' ↔ ∃ f ∈ N', W a.2 f x) {x : Fact} :
    x ∈ spoken cell p parts r N ↔ ∃ f ∈ N, ∃ a ∈ parts, p ++ a.1 = cell f ∧ W a.2 f x := by
  simp only [spoken, List.mem_flatMap, mem_names]
  constructor
  · rintro ⟨_, ⟨g, _, rfl⟩, a, ha, hx⟩
    obtain ⟨ha, e⟩ := List.mem_filter.mp ha
    obtain ⟨f, hf, w⟩ := (each a ha _ (fun f hf => (List.mem_filter.mp hf).1) x).mp hx
    obtain ⟨hf, e'⟩ := List.mem_filter.mp hf
    exact ⟨f, hf, a, ha, by rw [show p ++ a.1 = cell g by simpa using e, show cell f = cell g by simpa using e'], w⟩
  · rintro ⟨f, hf, a, ha, e, w⟩
    exact ⟨cell f, ⟨f, hf, rfl⟩, a, List.mem_filter.mpr ⟨ha, by simpa using e⟩,
      (each a ha _ (fun f hf => (List.mem_filter.mp hf).1) x).mpr ⟨f, List.mem_filter.mpr ⟨hf, by simp⟩, w⟩⟩

/-! ## What waits for a fact, and what for the lack of one -/

/-- What a part says of facts, where a join says what it concludes of them. -/
def Part.says (join : List Fact → Join.JRule → List Fact) (gives : Form → List Fact → List Fact) (N : List Fact) : Part → List Fact
  | .joins q _ => join N q
  | .groups a head => let F := (ofRows a).derive (join N (seedR a.jr head))
    N.filter fun f => !decide (f ∈ N.filter fun f => !decide (f ∈ F))
  | .given f => gives f N
  | _ => []

variable {D : Source}

theorem levelIn_ge (lv : Std.HashMap String Nat) (k : String) : 2 ≤ levelIn lv k := by unfold levelIn; omega

/-- The rules that a stage from the fourth on waits for: of a level, its rules, or the groups of its folds. -/
theorem staged_rules {m : Nat} (hm : 2 ≤ m) {r : Join.JRule} {only : Option Form} :
    (m + m + 1, r, only) ∈ D.staged ↔ only = none ∧ r ∈ D.rulesAt m := by
  simp only [Source.staged, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_flatMap, Source.rulesAt, List.mem_filter, Source.level,
    beq_iff_eq]
  constructor
  · rintro ((⟨r', h, e, rfl, rfl⟩ | ⟨p, h, e, _, _⟩) | ⟨⟨st, cs⟩, hst, x, _, h⟩)
    · exact ⟨rfl, h, by omega⟩
    · omega
    · rcases List.mem_cons.mp hst with e | hst
      · cases e
        rcases h with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> omega
      · obtain e := List.mem_singleton.mp hst
        cases e
        rcases h with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> omega
  · rintro ⟨rfl, h, e⟩
    exact .inl (.inl ⟨r, h, by omega, rfl, rfl⟩)

theorem staged_groups {m : Nat} (hm : 2 ≤ m) {r : Join.JRule} {only : Option Form} :
    (m + m, r, only) ∈ D.staged ↔ only = none ∧ r ∈ (D.foldsAt m).map fun p => groupRule p.1 p.2 := by
  simp only [Source.staged, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_flatMap, Source.foldsAt, List.mem_filter, Source.level,
    beq_iff_eq]
  constructor
  · rintro ((⟨r', h, e, _, _⟩ | ⟨p, h, e, rfl, rfl⟩) | ⟨⟨st, cs⟩, hst, x, _, h⟩)
    · omega
    · exact ⟨rfl, p, ⟨h, by omega⟩, rfl⟩
    · rcases List.mem_cons.mp hst with e | hst
      · cases e
        rcases h with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> omega
      · obtain e := List.mem_singleton.mp hst
        cases e
        rcases h with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> omega
  · rintro ⟨rfl, p, ⟨h, e⟩, rfl⟩
    exact .inl (.inr ⟨p, h, by omega, rfl, rfl⟩)

/-- The parts of a list that are of a stage, each with the name of its definition. -/
def ofStage (s : Nat) (ps : List (String × Nat × Part)) : List (String × Part) := (ps.filter (·.2.1 == s)).map fun p => (p.1, p.2.2)

theorem mem_ofStage {s : Nat} {ps : List (String × Nat × Part)} {c : String} {a : Part} : (c, a) ∈ ofStage s ps ↔ (c, s, a) ∈ ps := by
  simp only [ofStage, List.mem_map, List.mem_filter, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c', s', a'⟩, ⟨h, rfl⟩, rfl, rfl⟩; exact h
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl, rfl⟩

/-- What waits for a fact at a stage from the fourth on: a join from each said leg of a rule of the stage. -/
theorem said_parts {s : Nat} (hs : 4 ≤ s) {c : String} {a : Part} :
    (c, a) ∈ ofStage s (D.saids D.ix) ↔ ∃ r only, (s, r, only) ∈ D.staged ∧ Join.Safe { r with legs := saidOf r } ∧
      ∃ l ∈ saidOf r, D.setting.lits.contains l.ft = false ∧ c ∈ cellsOf D.ix l ∧ a = .joins (fromLeg r l) only := by
  rw [mem_ofStage]
  simp only [Source.saids, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨⟨st, w, o⟩, h, ⟨g, x⟩, _, ⟨f, p⟩, _, h3⟩ | ⟨⟨n, r, only⟩, h, h2⟩)
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h3
      rcases List.mem_cons.mp h with e' | h
      · cases e'; cases e; omega
      · cases List.mem_singleton.mp h; cases e; omega
    · simp only at h2
      split at h2
      · rename_i safe
        obtain ⟨l, hl, h2⟩ := List.mem_flatMap.mp h2
        split at h2
        · exact absurd h2 List.not_mem_nil
        · rename_i nl
          obtain ⟨c', hc, e⟩ := List.mem_map.mp h2
          cases e
          exact ⟨r, only, h, (Join.safeB_iff _).mp safe, l, hl, by simpa using nl, hc, rfl⟩
      · exact absurd h2 List.not_mem_nil
  · rintro ⟨r, only, h, safe, l, hl, nl, hc, rfl⟩
    refine .inr ⟨(s, r, only), h, ?_⟩
    simp only
    rw [ite_eq_left ((Join.safeB_iff _).mpr safe)]
    exact List.mem_flatMap.mpr ⟨l, hl, by rw [nl]; exact List.mem_map.mpr ⟨c, hc, rfl⟩⟩

/-- A denied leg as the first leg of its rule's join: what is its own is renamed. -/
def fromStop (r : Join.JRule) (l : Join.Leg) : Join.JRule := seedR r ⟨l.ft, l.args.map (apart r (past r)), false⟩

theorem updates_stage {n : Nat} {x : Join.Leg × Join.JRule} (h : (n, x) ∈ D.updates) : n = 0 ∨ n = 2 := by
  simp only [Source.updates, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨st, cs⟩, hst, _, _, _, _, _, _, e⟩ := h
  cases e
  rcases List.mem_cons.mp hst with e | hst
  · cases e; exact .inl rfl
  · cases List.mem_singleton.mp hst; exact .inr rfl

/-- What waits for the lack of a fact at a stage from the fourth on: a join from each denied leg of a rule of the stage. -/
theorem denied_parts {s : Nat} (hs : 4 ≤ s) {c : String} {a : Part} :
    (c, a) ∈ ofStage s (D.denieds D.ix) ↔ ∃ r only, (s, r, only) ∈ D.staged ∧ Join.Safe { r with legs := saidOf r } ∧
      ∃ l ∈ negLegs r, D.setting.lits.contains l.ft = false ∧ c ∈ cellsOf D.ix l ∧ a = .joins (fromStop r l) only := by
  rw [mem_ofStage]
  simp only [Source.denieds, List.mem_append, List.mem_flatMap]
  have zip : ∀ {r : Join.JRule}, Join.safeB { r with legs := saidOf r } = true →
      (negLegs r).zip (fromDenied r) = (negLegs r).map fun l => (l, fromStop r l) := fun {r} h => by
    rw [fromDenied, ite_eq_left h, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]
    rfl
  constructor
  · rintro ((⟨⟨st, w, o⟩, h, ⟨g, x⟩, _, ⟨f, p, k, j⟩, _, h3⟩ | ⟨⟨n, r, only⟩, h, h2⟩) | ⟨⟨n, l, q⟩, h, h2⟩)
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h3
      rcases List.mem_cons.mp h with e' | h
      · cases e'; cases e; omega
      · cases List.mem_singleton.mp h; cases e; omega
    · simp only at h2
      split at h2
      · rename_i safe
        rw [zip safe] at h2
        obtain ⟨⟨l, q⟩, hl, h2⟩ := List.mem_flatMap.mp h2
        obtain ⟨l', hl', e⟩ := List.mem_map.mp hl
        cases e
        split at h2
        · exact absurd h2 List.not_mem_nil
        · rename_i nl
          obtain ⟨c', hc, e⟩ := List.mem_map.mp h2
          cases e
          exact ⟨r, only, h, (Join.safeB_iff _).mp safe, _, hl', by simpa using nl, hc, rfl⟩
      · exact absurd h2 List.not_mem_nil
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h2
      cases e
      have := updates_stage h
      omega
  · rintro ⟨r, only, h, safe, l, hl, nl, hc, rfl⟩
    refine .inl (.inr ⟨(s, r, only), h, ?_⟩)
    have safe := (Join.safeB_iff _).mpr safe
    simp only
    rw [ite_eq_left safe, zip safe]
    exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, by simp only [nl]; exact List.mem_map.mpr ⟨c, hc, rfl⟩⟩

/-! ## What they conclude -/

section
variable {join : List Fact → Join.JRule → List Fact} {gives : Form → List Fact → List Fact} {Q : List Fact} {H : Fact → Prop}
  (joins : ∀ N q f, f ∈ join N q ↔ f ∈ Join.deriveFrom Q N q) (ov : Lists D.setting.lits.contains D.S.lits Q H)
  {R : List Join.JRule} {s : Nat} (hs : 4 ≤ s) (stage : ∀ r only, (s, r, only) ∈ D.staged ↔ only = none ∧ r ∈ R)
include joins ov hs stage

/-- **Asked of facts that stand, the definitions say what the rules of the stage conclude of them.** -/
theorem mem_from {N : List Fact} (hN : ∀ x ∈ N, x ∈ Q) (at' : ∀ x ∈ N, Placed D.ix x) {p : String} {x : Fact} :
    x ∈ spoken (fun f => p ++ cellOf D.ix f) p (ofStage s (D.saids D.ix)) (fun a N => a.says join gives N) N ↔
      ∃ g, FiresIn (instsBy D.setting.lits.contains D.S.lits R) H g ∧ (∃ b ∈ g.body, b ∈ N) ∧ g.head = x := by
  rw [← mem_drawn ov hN, mem_spoken (W := fun a f x => ∃ q only, a = .joins q only ∧ x ∈ Join.deriveFrom Q [f] q)]
  · constructor
    · rintro ⟨f, hf, ⟨c, a⟩, ha, _, q, only, rfl, hx⟩
      obtain ⟨r, only, h, safe, l, hl, nl, _, e⟩ := (said_parts hs).mp ha
      cases e
      obtain ⟨σ, a, b, e⟩ := (mem_saidLeg safe hl (fun y hy => by cases List.mem_singleton.mp hy; exact hN f hf)).mp hx
      exact ⟨r, ((stage _ _).mp h).2, safe, l, hl, nl, (mem_saidLeg safe hl hN).mpr ⟨σ, a, List.mem_singleton.mp b ▸ hf, e⟩⟩
    · rintro ⟨r, hr, safe, l, hl, nl, hx⟩
      obtain ⟨σ, a, b, e⟩ := (mem_saidLeg safe hl hN).mp hx
      refine ⟨_, b, (cellOf D.ix (l.ft, l.args.map (Join.ev σ)), .joins (fromLeg r l) none),
        (said_parts hs).mpr ⟨r, none, (stage _ _).mpr ⟨rfl, hr⟩, safe, l, hl, nl, cellOf_leg (fun _ h => h) (at' _ b), rfl⟩, rfl, _, _, rfl, ?_⟩
      exact (mem_saidLeg safe hl (fun y hy => by cases List.mem_singleton.mp hy; exact hN _ b)).mpr ⟨σ, a, List.mem_singleton.mpr rfl, e⟩
  · rintro ⟨c, a⟩ ha N' sub y
    obtain ⟨r, only, h, safe, l, hl, _, _, rfl⟩ := (said_parts hs).mp ha
    show y ∈ join N' (fromLeg r l) ↔ _
    rw [joins, mem_saidLeg safe hl fun x hx => hN x (sub x hx)]
    constructor
    · rintro ⟨σ, a, b, e⟩
      exact ⟨_, b, _, _, rfl, (mem_saidLeg safe hl (fun y hy => by cases List.mem_singleton.mp hy; exact hN _ (sub _ b))).mpr ⟨σ, a, List.mem_singleton.mpr rfl, e⟩⟩
    · rintro ⟨f, hf, q, only, e', hx⟩
      cases e'
      obtain ⟨σ, a, b, e⟩ := (mem_saidLeg safe hl (fun y hy => by cases List.mem_singleton.mp hy; exact hN _ (sub _ hf))).mp hx
      exact ⟨σ, a, List.mem_singleton.mp b ▸ hf, e⟩

/-- **Asked of any facts, they say where these stand in the way of what the rules of the stage conclude without them.** -/
theorem mem_against {N : List Fact} (at' : ∀ x ∈ N, Placed D.ix x) {p : String} {x : Fact} :
    x ∈ spoken (fun f => p ++ cellOf D.ix f) p (ofStage s (D.denieds D.ix)) (fun a N => a.says join gives N) N ↔
      ∃ g, FiresIn (instsBy D.setting.lits.contains D.S.lits R) H g ∧ (∃ f ∈ N, g.stops f) ∧ g.head = x := by
  rw [← mem_opposed ov, mem_spoken (W := fun a f x => ∃ q only, a = .joins q only ∧ x ∈ Join.deriveFrom Q [f] q)]
  · constructor
    · rintro ⟨f, hf, ⟨c, a⟩, ha, _, q, only, rfl, hx⟩
      obtain ⟨r, only, h, safe, l, hl, nl, _, e⟩ := (denied_parts hs).mp ha
      cases e
      obtain ⟨σ, a, ⟨τ, t, b⟩, e⟩ := (mem_deniedLeg safe hl).mp hx
      exact ⟨r, ((stage _ _).mp h).2, safe, l, hl, nl, (mem_deniedLeg safe hl).mpr ⟨σ, a, ⟨τ, t, List.mem_singleton.mp b ▸ hf⟩, e⟩⟩
    · rintro ⟨r, hr, safe, l, hl, nl, hx⟩
      obtain ⟨σ, a, ⟨τ, t, b⟩, e⟩ := (mem_deniedLeg safe hl).mp hx
      refine ⟨_, b, (cellOf D.ix (l.ft, l.args.map (Join.ev τ)), .joins (fromStop r l) none),
        (denied_parts hs).mpr ⟨r, none, (stage _ _).mpr ⟨rfl, hr⟩, safe, l, hl, nl, cellOf_leg (fun _ h => h) (at' _ b), rfl⟩, rfl, _, _, rfl, ?_⟩
      exact (mem_deniedLeg safe hl).mpr ⟨σ, a, ⟨τ, t, List.mem_singleton.mpr rfl⟩, e⟩
  · rintro ⟨c, a⟩ ha N' sub y
    obtain ⟨r, only, h, safe, l, hl, _, _, rfl⟩ := (denied_parts hs).mp ha
    show y ∈ join N' (fromStop r l) ↔ _
    rw [joins, fromStop, mem_deniedLeg safe hl]
    constructor
    · rintro ⟨σ, a, ⟨τ, t, b⟩, e⟩
      exact ⟨_, b, _, _, rfl, (mem_deniedLeg safe hl).mpr ⟨σ, a, ⟨τ, t, List.mem_singleton.mpr rfl⟩, e⟩⟩
    · rintro ⟨f, hf, q, only, e', hx⟩
      cases e'
      obtain ⟨σ, a, ⟨τ, t, b⟩, e⟩ := (mem_deniedLeg safe hl).mp hx
      exact ⟨σ, a, ⟨τ, t, List.mem_singleton.mp b ▸ hf⟩, e⟩

end

end Core.Change
