import LambdaHost.Core.DefaultAsk
import LambdaHost.Core.RepairCorrect

/-! # Which fact types of an app have a default

A fact type has a default where a rule derives it and the store takes its facts as input: what is entered stands in
the place of what the rules give (dfltsOf). Its keys are the uniqueness constraints over fewer than all of its roles,
so an entered value takes the place of another at a key, and the facts of a list stand beside one another.

One that depends on itself has no default to follow, since what the rules give would then rest on what was entered in
its place, and it is left as the rules and the input give it. The conditions the proofs need are decided over the
schema and its places (defaultedB, dfltsOf_ok). -/
namespace Core
open Finiteness

/-- The rules with every leg denied of a rule whose head is among H. They are stratified where the rules are and no
fact type of H depends on itself. -/
def denying (R : List Join.JRule) (H : List String) : List Join.JRule :=
  R.map fun r => if H.contains r.head then { r with legs := r.legs.map fun l => { l with neg := true } } else r

theorem denying_nil (R : List Join.JRule) : denying R [] = R := by simp [denying]

/-- A rule and its leg, as the denying rules have them. -/
theorem denying_leg {R : List Join.JRule} {H : List String} {r : Join.JRule} (hr : r ∈ R) {l : Join.Leg}
    (hl : l ∈ r.legs) : ∃ r' ∈ denying R H, r'.head = r.head ∧ ∃ l' ∈ r'.legs, l'.ft = l.ft ∧
      (l.neg = true → l'.neg = true) ∧ (r.head ∈ H → l'.neg = true) := by
  refine ⟨_, List.mem_map_of_mem hr, ?_⟩
  by_cases hh : H.contains r.head = true
  · simp only [hh, ↓reduceIte, true_and]
    exact ⟨{ l with neg := true }, List.mem_map_of_mem hl, rfl, fun _ => rfl, fun _ => rfl⟩
  · simp only [hh, Bool.false_eq_true, ↓reduceIte, true_and]
    exact ⟨l, hl, rfl, id, fun hm => absurd (List.contains_iff_mem.mpr hm) hh⟩

/-- Where the denying rules are stratified, one ranking serves the schema and puts each fact type with a default above
everything its rules read. -/
theorem ranks_of_denying {S : CSchema} {D : List Dflt} (hs : Stratified (denying S.lv (D.map (·.ft)))) :
    Ranked S (rankOf (denying S.lv (D.map (·.ft)))) ∧ ReadsBelow S D (rankOf (denying S.lv (D.map (·.ft)))) := by
  have leg : ∀ r ∈ S.lv, ∀ l ∈ r.legs, ∃ n : Bool, (l.neg = true → n = true) ∧
      (r.head ∈ D.map (·.ft) → n = true) ∧ rankOf (denying S.lv (D.map (·.ft))) l.ft + (if n then 1 else 0) ≤
        rankOf (denying S.lv (D.map (·.ft))) r.head := fun r hr l hl => by
    obtain ⟨r', hr', hh, l', hl', hf, h1, h2⟩ := denying_leg (H := D.map (·.ft)) hr hl
    exact ⟨l'.neg, h1, h2, hh ▸ hf ▸ rankOf_leg hs hr' hl'⟩
  refine ⟨⟨fun r h l hl => ?_, fun r h l hl hn => ?_, fun a h l hl => ?_⟩, fun r h d hd he l hl => ?_⟩
  · obtain ⟨n, -, -, h⟩ := leg r (rule_lv h) l hl
    exact Nat.le_trans (Nat.le_add_right _ _) h
  · obtain ⟨n, hn', -, h⟩ := leg r (rule_lv h) l hl
    rw [hn' hn] at h
    exact h
  · obtain ⟨n, hn', -, h⟩ := leg a.stand (stand_lv h) { l with neg := true } (List.mem_map.mpr ⟨l, hl, rfl⟩)
    rw [hn' rfl] at h
    exact h
  · obtain ⟨n, -, hn', h⟩ := leg r (rule_lv h) l hl
    rw [hn' (he ▸ List.mem_map_of_mem hd)] at h
    exact h

/-- What the proofs of the defaults ask of a schema, its places and its fact types with a default: the names the forms
use are apart from each other and from every fact type's, a rule and a place give each of a default's roles a value,
each of its keys is a uniqueness constraint of the schema's, no aggregate derives one, and none depends on itself. -/
structure Defaulted (S : CSchema) (P : List (String × Nat)) (D : List Dflt) : Prop where
  fresh : Fresh S D
  askable : Askable S D
  heads : ∀ r ∈ S.lv, ∀ d ∈ D, r.head ≠ d.given ∧ r.head ≠ d.alike
  places : ∀ p ∈ P, ∀ d ∈ D, p.1 ≠ d.mark ∧ p.1 ≠ d.given ∧ p.1 ≠ d.alike ∧ (p.1 = d.ft → p.2 = d.n)
  keyed : ∀ d ∈ D, (d.ft, d.n) ∈ P ∧ ∀ K ∈ d.keys, (d.ft, K) ∈ S.ucs ∧ ∀ i ∈ K, i < d.n
  ranks : Stratified (denying S.lv (D.map (·.ft)))
  size : D.length < 2 ^ 62

/-- Defaulted, decided. -/
def defaultedB (S : CSchema) (P : List (String × Nat)) (D : List Dflt) : Bool :=
  let fts := D.map (·.ft)
  let own := D.map (·.mark) ++ (D.map Dflt.given ++ D.map Dflt.alike)
  let R := S.lv
  decide (fts ++ own).Nodup && decide (D.length < 2 ^ 62) &&
    (D.all fun d => decide ((d.ft, d.n) ∈ P) &&
      d.keys.all fun K => decide ((d.ft, K) ∈ S.ucs) && K.all fun i => decide (i < d.n)) &&
    (R.all (fun r => !own.contains r.head && r.legs.all fun l => !own.contains l.ft) &&
      S.rules.all (fun r => D.all fun d => decide (r.head = d.ft → r.out.length = d.n)) &&
      S.aggs.all (fun a => !fts.contains a.head) &&
      P.all (fun p => !own.contains p.1 && D.all fun d => decide (p.1 = d.ft → p.2 = d.n)) && stratB (denying R fts))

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

theorem defaultedB_sound {S : CSchema} {P : List (String × Nat)} {D : List Dflt} (h : defaultedB S P D = true) :
    Defaulted S P D := by
  simp only [defaultedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, List.mem_map, not_or, not_exists, not_and] at h
  obtain ⟨⟨⟨hn, hz⟩, hk⟩, ⟨⟨⟨hR, hr⟩, ha⟩, hP⟩, hs⟩ := h
  obtain ⟨n1, hn, a1⟩ := List.nodup_append.mp hn
  obtain ⟨n2, hn, a2⟩ := List.nodup_append.mp hn
  obtain ⟨n3, n4, a3⟩ := List.nodup_append.mp hn
  have m := fun {f : Dflt → String} {d : Dflt} (hd : d ∈ D) => List.mem_map_of_mem (f := f) hd
  exact {
    fresh := {
      once := inj_of_nodup n1
      apart := inj_of_nodup n2
      other := fun d hd d' hd' he => a1 _ (m hd') _ (List.mem_append_left _ (m hd)) he.symm
      free := fun d hd r hr' => ⟨fun he => (hR r hr').1.1 d hd he.symm,
        fun l hl he => ((hR r hr').2 l hl).1 d hd he.symm⟩
      arity := fun d hd r hr' he => hr r hr' d hd he
      rules := fun d hd a ha' he => ha a ha' d hd he.symm }
    askable := {
      givens := inj_of_nodup n3
      alikes := inj_of_nodup n4
      apart := fun d hd d' hd' => ⟨a3 _ (m hd) _ (m hd'),
        fun he => a2 _ (m hd') _ (List.mem_append_left _ (m hd)) he.symm,
        fun he => a2 _ (m hd') _ (List.mem_append_right _ (m hd)) he.symm⟩
      other := fun d hd d' hd' => ⟨a1 _ (m hd') _ (List.mem_append_right _ (List.mem_append_left _ (m hd))),
        a1 _ (m hd') _ (List.mem_append_right _ (List.mem_append_right _ (m hd)))⟩
      free := fun d hd r hr' l hl => ⟨fun he => ((hR r (rule_lv hr')).2 l hl).2.1 d hd he.symm,
        fun he => ((hR r (rule_lv hr')).2 l hl).2.2 d hd he.symm⟩ }
    heads := fun r hr' d hd => ⟨fun he => (hR r hr').1.2.1 d hd he.symm, fun he => (hR r hr').1.2.2 d hd he.symm⟩
    places := fun p hp d hd => ⟨fun he => (hP p hp).1.1 d hd he.symm, fun he => (hP p hp).1.2.1 d hd he.symm,
      fun he => (hP p hp).1.2.2 d hd he.symm, (hP p hp).2 d hd⟩
    keyed := hk
    ranks := (stratB_iff _).mp hs
    size := hz }

/-- The fact types a rule derives and a place takes as input, less the ones an aggregate derives and those to skip: each
with whether it depends on itself, following a rule from every fact type it reads. -/
def enterable (S : CSchema) (P : List (String × Nat)) (skip : List String) : List (String × Nat × Bool) :=
  let graph := impactSchema S
  let rs := graph.rules.toArray
  let ix := saidIndex rs
  (S.rules.map (·.head)).eraseDups.filterMap fun k =>
    if skip.contains k || S.aggs.any (·.head == k) then none else (P.lookup k).map fun n =>
      let reached := chOfWith graph rs ix k
      (k, n, graph.rules.any fun r => r.head == k && r.legs.any fun l => reached.contains l.ft)

/-- The fact types of an app with a default, where the conditions hold: each enterable one that does not depend on
itself, its keys the uniqueness constraints over fewer than all of its roles. -/
def dfltsOf (S : CSchema) (P : List (String × Nat)) (skip : List String) : List Dflt :=
  let D := (enterable S P skip).filterMap fun (k, n, itself) => if itself then none else
    some { ft := k, mark := "entered " ++ k, n, keys := (S.ucs.filter fun u => u.1 == k && u.2.length < n).map (·.2) }
  if defaultedB S P D then D else []

theorem dfltsOf_ok {S : CSchema} (hs : Stratified S.lv) (P : List (String × Nat)) (skip : List String) :
    Defaulted S P (dfltsOf S P skip) := by
  simp only [dfltsOf]
  split
  · exact defaultedB_sound ‹_›
  · exact {
      fresh := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
      askable := ⟨nofun, nofun, nofun, nofun, nofun⟩
      heads := fun _ _ => nofun
      places := fun _ _ => nofun
      keyed := nofun
      ranks := by rw [List.map_nil, denying_nil]; exact hs
      size := Nat.two_pow_pos 62 }

/-- Facts that each fit a place are entries: none is under a name the forms use. -/
theorem Defaulted.entries {S : CSchema} {P : List (String × Nat)} {D : List Dflt} (h : Defaulted S P D)
    {E : List Fact} (hE : ∀ f ∈ E, (f.1, f.2.length) ∈ P) : Entries D E ∧ Unasked D E :=
  ⟨fun f hf d hd => ⟨(h.places _ (hE f hf) d hd).1, (h.places _ (hE f hf) d hd).2.2.2⟩,
    fun f hf d hd => ⟨(h.places _ (hE f hf) d hd).2.1, (h.places _ (hE f hf) d hd).2.2.1⟩⟩

/-- And so are the facts of their model. -/
theorem Defaulted.model {S : CSchema} {P : List (String × Nat)} {D : List Dflt} (h : Defaulted S P D)
    (hs : Stratified S.lv) {E : List Fact} (hE : ∀ f ∈ E, (f.1, f.2.length) ∈ P) :
    Entries D (defaultModel S D E) ∧ Unasked D (defaultModel S D E) := by
  obtain ⟨he, hu⟩ := h.entries hE
  refine ⟨defaultModel_entries h.fresh he hs, fun f hf d hd => ?_⟩
  cases (defaultModel_stands h.fresh he (stratified_marked h.fresh hs)).least f hf with
  | entered hf => exact hu f hf d hd
  | rule _ hr _ _ _ hfd _ => rw [(derive_shape hfd).1]; exact h.heads _ (rule_lv hr) d hd
  | agg ha hfd => rw [Agg.derive_head hfd]; exact h.heads _ (stand_lv ha) d hd

end Core
