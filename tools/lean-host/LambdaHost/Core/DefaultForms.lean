import LambdaHost.Core.Defaults
import LambdaHost.Core.RepairRounds

/-! # The model with defaults, as lambda's evaluator runs it

The model of a schema with defaults is closed as any model is, by the strata of the schema that marks what is entered:
the input is marked, the strata closed, and the marks dropped (defaultModelV, defaultModelV_den). What was entered is
asked of a store by the rules that tell it, closed over the store for the fact types asked of alone, with the program
that repairs a model after a change (askedV): it answers a mark for each stored fact of those fact types that is not
its default (askedV_den, mem_askedSpec). -/
namespace Core
open Finiteness Mu Algebra

/-! ### Facts by the name of their fact type, found by key -/

/-- Rows each under its first value, as theta:keyed indexes them, formed once when the program is written. -/
def keyedIx (rows : List Obj) : Obj := (keyedP (.q [.n 1, .q rows])).getD (.q [])

/-- A row found by a name: fewer than 2^62 rows are indexed, and a name's rows come in their order. -/
theorem keyedIx_find {α : Type} (L : List α) (key : α → String) (rest : α → List Obj) (hn : L.length < 2 ^ 62)
    (k : String) :
    prim "theta:at_key" (.q [.a k, keyedIx (L.map fun d => .q (.a (key d) :: rest d))]) =
        some (.q ((L.filter fun d => key d == k).map fun d => .q (.a (key d) :: rest d))) ∧
      prim "theta:has_key" (.q [.a k, keyedIx (L.map fun d => .q (.a (key d) :: rest d))]) =
        some (tv (L.any fun d => key d == k)) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (L.map fun d => .q (.a (key d) :: rest d))
    (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using hn)
  have he : keyedIx (L.map fun d => .q (.a (key d) :: rest d)) = ix := by rw [keyedIx, hix]; rfl
  rw [he, JoinForm.prim_atKey, JoinForm.prim_hasKey, (hk (.a k)).1, (hk (.a k)).2, List.filter_map, List.any_map]
  exact ⟨rfl, rfl⟩

/-- Over a fact: whether its fact type is among the names an index holds. -/
def ofF (ix : Obj) : Form := .comp (.prim "theta:has_key") (.pair (.sel 1) (.const ix))

/-- Over a fact: the fact under the name an index gives its fact type. -/
def renameF (ix : Obj) : Form :=
  .comp (.prim "apndl") (.pair (.comp (.sel 2) (.comp (.sel 1)
    (.comp (.prim "theta:at_key") (.pair (.sel 1) (.const ix))))) (.prim "tl"))

/-- Names each paired with another, as an index. -/
def namesIx (T : List (String × String)) : Obj := keyedIx (T.map fun p => .q [.a p.1, .a p.2])

/-- A fact under the name a table gives its fact type, and as it is where the table gives none. -/
def under (T : List (String × String)) (f : Fact) : Fact := (((T.find? (·.1 == f.1)).map (·.2)).getD f.1, f.2)

theorem ofF_correct {T : List (String × String)} (hn : T.length < 2 ^ 62) (f : Fact) :
    evF (ofF (namesIx T)) f.obj = some (tv (T.any (·.1 == f.1))) := by
  have h := (keyedIx_find T (·.1) (fun p => [.a p.2]) hn f.1).2
  simp only [ofF, namesIx, evF_comp, evF_pair, Fact.obj, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some, evF_const, evF_prim]
  exact h

theorem renameF_correct {T : List (String × String)} (hn : T.length < 2 ^ 62) (f : Fact)
    (hf : T.any (·.1 == f.1) = true) : evF (renameF (namesIx T)) f.obj = some (under T f).obj := by
  have h := (keyedIx_find T (·.1) (fun p => [.a p.2]) hn f.1).1
  obtain ⟨p, hp⟩ : ∃ p, T.find? (·.1 == f.1) = some p := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact List.any_eq_true.mp hf
  obtain ⟨rest, hr⟩ : ∃ rest, T.filter (·.1 == f.1) = p :: rest := by
    rw [← List.head?_filter] at hp
    cases h' : T.filter (·.1 == f.1) with
    | nil => rw [h'] at hp; cases hp
    | cons q rest => rw [h'] at hp; exact ⟨rest, by rw [Option.some.inj hp]⟩
  rw [hr] at h
  simp only [renameF, namesIx, evF_comp, evF_pair, Fact.obj, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some, evF_const, evF_prim, prim_tl]
  rw [h]
  simp only [Option.bind_some, evF_sel, List.map_cons, Nat.sub_self, List.getElem?_cons_zero, Nat.add_one_sub_one,
    List.getElem?_cons_succ, evF_prim, prim_apndl, under, hp, Option.map_some, Option.getD_some]

/-- A form over each fact of a population. -/
theorem evF_alpha_pop {g : Form} {h : Fact → Fact} {P : List Fact} (hg : ∀ f ∈ P, evF g f.obj = some (h f).obj) :
    evF (.alpha g) (popObj P) = some (popObj (P.map h)) := by
  rw [popObj, evF_alpha, mapM_map_some _ _ (fun f => (h f).obj) P hg, Option.map_some, popObj, List.map_map]
  rfl

/-- The facts of a population a test answers T of. -/
theorem evF_filter_pop {p : Form} {b : Fact → Bool} {P : List Fact} (hp : ∀ f, evF p f.obj = some (tv (b f))) :
    evF (.filter p) (popObj P) = some (popObj (P.filter b)) := by
  rw [popObj, evF_filter]
  · rw [List.filter_map, popObj]
    congr 3
    exact List.filter_congr fun f _ => by simp [hp, holds_tv]
  · intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [hp]
    rfl

/-! ### Entered facts and their marks -/

/-- Each fact type with a default beside the name its entered facts close under, and the other way round. -/
def markTbl (D : List Dflt) : List (String × String) := D.map fun d => (d.ft, d.mark)
def standTbl (D : List Dflt) : List (String × String) := D.map fun d => (d.mark, d.ft)

/-- Over facts: each fact of a fact type with a default under the name it closes under, the others as they are. -/
def markF (D : List Dflt) : Form :=
  let ix := namesIx (markTbl D)
  .alpha (.cond (ofF ix) (renameF ix) (.prim "id"))

/-- Over facts: the marks alone of the ones of a fact type with a default. -/
def entersF (D : List Dflt) : Form :=
  let ix := namesIx (markTbl D)
  .comp (.alpha (renameF ix)) (.filter (ofF ix))

/-- Over facts: those of no fact type with a default. -/
def othersF (D : List Dflt) : Form := .filter (.comp (.prim "not") (ofF (namesIx (markTbl D))))

/-- Over facts: those that are no mark. -/
def plainF (D : List Dflt) : Form := .filter (.comp (.prim "not") (ofF (namesIx (standTbl D))))

/-- Over facts: the marks. -/
def marksF (D : List Dflt) : Form := .filter (ofF (namesIx (standTbl D)))

/-- Over facts: the facts the marks stand for. -/
def standF (D : List Dflt) : Form := .comp (.alpha (renameF (namesIx (standTbl D)))) (marksF D)

/-- The fact a mark stands for. -/
def stand (D : List Dflt) (f : Fact) : Fact := under (standTbl D) f

def hasDefault (D : List Dflt) (k : String) : Bool := D.any (·.ft == k)

theorem under_mark (D : List Dflt) (f : Fact) : under (markTbl D) f = mark D f := by
  simp only [under, markTbl, List.find?_map, mark, Function.comp_def]
  cases D.find? (·.ft == f.1) <;> rfl

section
variable {D : List Dflt} (hn : D.length < 2 ^ 62)
include hn

private theorem marks_fit : (markTbl D).length < 2 ^ 62 := by simpa [markTbl] using hn
private theorem stands_fit : (standTbl D).length < 2 ^ 62 := by simpa [standTbl] using hn

private theorem of_default (f : Fact) : evF (ofF (namesIx (markTbl D))) f.obj = some (tv (hasDefault D f.1)) := by
  rw [ofF_correct (marks_fit hn), markTbl, List.any_map]; rfl

private theorem of_mark (f : Fact) : evF (ofF (namesIx (standTbl D))) f.obj = some (tv (isMark D f.1)) := by
  rw [ofF_correct (stands_fit hn), standTbl, List.any_map]; rfl

theorem markF_correct (P : List Fact) : evF (markF D) (popObj P) = some (popObj (P.map (mark D))) :=
  evF_alpha_pop fun f _ => by
    rw [Compare.evF_cond_tv (of_default hn f)]
    split
    · rename_i h
      rw [renameF_correct (marks_fit hn) f (by rw [markTbl, List.any_map]; exact h), under_mark]
    · rename_i h
      have hf : D.find? (·.ft == f.1) = none := by
        rw [← Option.not_isSome_iff_eq_none, List.find?_isSome]
        exact fun hs => h (List.any_eq_true.mpr hs)
      rw [evF_prim, prim_id, mark, hf]

theorem entersF_correct (P : List Fact) :
    evF (entersF D) (popObj P) = some (popObj ((P.filter fun f => hasDefault D f.1).map (mark D))) := by
  rw [entersF, evF_comp, evF_filter_pop (of_default hn), Option.bind_some]
  refine evF_alpha_pop fun f hf => ?_
  rw [renameF_correct (marks_fit hn) f (by rw [markTbl, List.any_map]; exact (List.mem_filter.mp hf).2), under_mark]

theorem othersF_correct (P : List Fact) :
    evF (othersF D) (popObj P) = some (popObj (P.filter fun f => !hasDefault D f.1)) :=
  evF_filter_pop fun f => by rw [evF_comp, of_default hn, Option.bind_some, evF_prim, prim_not]

theorem plainF_correct (P : List Fact) :
    evF (plainF D) (popObj P) = some (popObj (P.filter fun f => !isMark D f.1)) :=
  evF_filter_pop fun f => by rw [evF_comp, of_mark hn, Option.bind_some, evF_prim, prim_not]

theorem marksF_correct (P : List Fact) :
    evF (marksF D) (popObj P) = some (popObj (P.filter fun f => isMark D f.1)) := evF_filter_pop (of_mark hn)

theorem standF_correct (P : List Fact) :
    evF (standF D) (popObj P) = some (popObj ((P.filter fun f => isMark D f.1).map (stand D))) := by
  rw [standF, evF_comp, marksF_correct hn, Option.bind_some]
  exact evF_alpha_pop fun f hf => renameF_correct (stands_fit hn) f
    (by rw [standTbl, List.any_map]; exact (List.mem_filter.mp hf).2)

end

theorem markF_noDedup (D : List Dflt) : (markF D).usesDedup = false := rfl
theorem entersF_noDedup (D : List Dflt) : (entersF D).usesDedup = false := rfl
theorem othersF_noDedup (D : List Dflt) : (othersF D).usesDedup = false := rfl
theorem plainF_noDedup (D : List Dflt) : (plainF D).usesDedup = false := rfl
theorem standF_noDedup (D : List Dflt) : (standF D).usesDedup = false := rfl

/-! ### The model -/

/-- The model of entered facts where a rule of a fact type with a default gives its value only where none is entered:
the marked schema's strata, closed over the marked facts, and the marks dropped. -/
def defaultModelV (S : CSchema) (D : List Dflt) : V :=
  if D.isEmpty then closeStrataAV (strataA S) else
    form "COMP" [(plainF D).toV, closeStrataAV (strataA (marked S D)), (markF D).toV]

/-- Whether each aggregate's fold answers on each group the model reads. -/
def defaultAnswers (S : CSchema) (D : List Dflt) (P : List Fact) : Bool :=
  answersSpec (marked S D) (P.map (mark D))

/-- **Lambda's evaluator answers the model with defaults**, wherever each aggregate's fold answers. -/
theorem defaultModelV_den {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hdd : DedupSpec defs reg) {S : CSchema} (hS : WF S) {D : List Dflt}
    (hn : D.length < 2 ^ 62) (P : List Fact) (hA : defaultAnswers S D P = true) :
    Den defs reg (defaultModelV S D) (popObj P).toV = some (popObj (defaultModel S D P)).toV := by
  have hw : ∀ p ∈ strataA (marked S D), ∀ a ∈ p.2, a.WF := fun p hp a ha => (hS.2 a ((mem_strataA hp).2 a ha)).1
  rw [defaultModelV]
  split
  · rename_i h
    obtain rfl := List.isEmpty_iff.mp h
    rw [defaultAnswers, marked_nil, marks_nil] at hA
    rw [defaultModel_nil]
    exact closeStrataAV_den hd hdd (strataA S) P (marked_nil S ▸ hw) hA
  · have hb := hd.base
    rw [Den_comp defs reg hb.comp, compL, compL, compL, compL]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [bridge_pure hd _ (markF_noDedup D) _ _ (markF_correct hn P), Option.bind_some,
      closeStrataAV_den hd hdd _ _ hw hA, Option.bind_some]
    exact bridge_pure hd _ (plainF_noDedup D) _ _ (plainF_correct hn _)

/-- What building the model with defaults takes: what marking the entered facts and dropping the marks count, and the
strata between them. -/
def modelCost (ps : String → Obj → Nat) (S : CSchema) (D : List Dflt) (P : List Fact) : Nat :=
  if D.isEmpty then strataCost ps (strataA S) P else
    1 + kc ps (markF D) (popObj P) + strataCost ps (strataA (marked S D)) (P.map (mark D)) +
      kc ps (plainF D) (popObj (modelSpec (marked S D) (P.map (mark D))))

/-- The mu builds the model with defaults, wherever each aggregate's fold answers, in at most modelCost steps. -/
theorem defaultModelV_steps {defs : Defs} {reg : Reg} {ps : String → Obj → Nat} (hd : BaseDefs defs)
    (hps : PrimSteps defs reg ps) (hds : DedupSteps defs reg ps) {S : CSchema} (hS : WF S) {D : List Dflt} (hn : D.length < 2 ^ 62) (P : List Fact)
    (hA : defaultAnswers S D P = true) :
    ∃ K, Steps.Steps defs reg (defaultModelV S D) (popObj P).toV (popObj (defaultModel S D P)).toV K ∧
      K ≤ modelCost ps S D P := by
  have hw : ∀ p ∈ strataA (marked S D), ∀ a ∈ p.2, a.WF := fun p hp a ha => (hS.2 a ((mem_strataA hp).2 a ha)).1
  rw [defaultModelV, modelCost]
  split
  · rename_i h
    obtain rfl := List.isEmpty_iff.mp h
    rw [defaultAnswers, marked_nil, marks_nil] at hA
    rw [defaultModel_nil]
    exact closeStrataAV_steps hd hps hds (strataA S) P (marked_nil S ▸ hw) hA
  · obtain ⟨a, ha, hla⟩ := steps_form hd hps (markF_noDedup D) (markF_correct hn P)
    obtain ⟨b, hb, hlb⟩ := closeStrataAV_steps hd hps hds _ _ hw hA
    obtain ⟨c, hc, hlc⟩ := steps_form hd hps (plainF_noDedup D) (plainF_correct hn _)
    exact ⟨_, steps_comp3 hd.base.comp ha hb hc, by simp only [modelSpec]; omega⟩

/-! ### What was entered

The rules that tell what was entered (asks) run as the program that repairs a model after a change does: over a store
and the fact types asked of, only the producers of the names those use run, so a question of a few fact types reads no
others' rules. -/

/-- The names the asking rules use of a fact type with a default. -/
def Dflt.asked (d : Dflt) : List String := [d.given, d.alike, d.mark]

/-- The fact types with a default among T. -/
def askedOf (D : List Dflt) (T : List String) : List Dflt := D.filter fun d => T.contains d.ft

/-- The names asked for, of the fact types T. -/
def askNames (D : List Dflt) (T : List String) : List String :=
  T.flatMap fun t => (D.filter (·.ft == t)).flatMap Dflt.asked

/-- Over fact types: the names asked for, each fact type's found by key. -/
def askNamesF (D : List Dflt) : Form :=
  let ix := keyedIx (D.map fun d => .q (.a d.ft :: d.asked.map .a))
  .comp (.prim "concat") (.alpha (.comp (.prim "concat") (.comp (.alpha (.prim "tl"))
    (.comp (.prim "theta:at_key") (.pair (.prim "id") (.const ix))))))

theorem askNamesF_correct {D : List Dflt} (hn : D.length < 2 ^ 62) (T : List String) :
    evF (askNamesF D) (atoms T) = some (atoms (askNames D T)) := by
  have one : ∀ t : String, evF (.comp (.prim "concat") (.comp (.alpha (.prim "tl")) (.comp (.prim "theta:at_key")
      (.pair (.prim "id") (.const (keyedIx (D.map fun d => .q (.a d.ft :: d.asked.map .a)))))))) (.a t) =
        some (.q (((D.filter (·.ft == t)).flatMap Dflt.asked).map .a)) := fun t => by
    simp only [evF_comp, evF_pair, evF_prim, prim_id, evF_const, Option.bind_some,
      (keyedIx_find D (·.ft) (fun d => d.asked.map .a) hn t).1]
    rw [evF_alpha, mapM_map_some _ _ (fun d : Dflt => Obj.q (d.asked.map .a)) _ fun d _ => by rw [evF_prim, prim_tl],
      Option.map_some, Option.bind_some, evF_prim, prim_concat_map, List.map_flatMap]
  rw [askNamesF, evF_comp, atoms, evF_alpha,
    mapM_map_some _ _ (fun t => Obj.q (((D.filter (·.ft == t)).flatMap Dflt.asked).map .a)) _ fun t _ => one t,
    Option.map_some, Option.bind_some, evF_prim, prim_concat_map, askNames, atoms, List.map_flatMap]

/-- Over a population and the fact types asked of: what was entered of them, each of its facts of one that has a
default and is not its default. -/
def askedV (S : CSchema) (D : List Dflt) : V :=
  form "COMP" [(standF D).toV, repairModelV (asks S D), (Form.pair (.sel 1) (.comp (askNamesF D) (.sel 2))).toV]

/-- What askedV answers: the facts whose marks the asking rules find. -/
def askedSpec (S : CSchema) (D : List Dflt) (T : List String) (M : List Fact) : List Fact :=
  ((closeStrataA (repairStrata (askNames D T) (strataA (asks S D))) M).filter fun f => isMark D f.1).map (stand D)

/-- Where lambda/base's definitions answer the core's primitives, the evaluator takes some number of steps for each. -/
theorem primSteps_some {defs : Defs} (reg : Reg) (hd : CoreDefs defs) (hdd : DedupSpec defs reg) :
    ∃ ps, PrimSteps defs reg ps ∧ DedupSteps defs reg ps := by
  have h : ∀ p x, ∃ n, p ≠ "dedup" → ∀ v, prim p x = some v →
      ∃ k, Steps.Steps defs reg (primV p) x.toV v.toV k ∧ k ≤ n := fun p x => by
    by_cases hp : p = "dedup"
    · exact ⟨0, fun h => absurd hp h⟩
    · cases hv : prim p x with
      | none => exact ⟨0, fun _ v h => by cases h⟩
      | some v =>
        obtain ⟨k, hk⟩ := Steps.Steps.den_iff.mpr
          (bridge_pure (reg := reg) hd (.prim p) (by simp [Form.usesDedup, hp]) x v hv)
        exact ⟨k, fun _ v' h => by cases h; exact ⟨k, hk, Nat.le_refl k⟩⟩
  have hs : ∀ x, ∃ n, ∀ xs, x = Obj.q xs → xs.length < 2 ^ 62 →
      ∃ k, Steps.Steps defs reg (.s "theta:dedup") (Obj.q xs).toV (Obj.q (dedupL xs)).toV k ∧ k ≤ n := fun x => by
    by_cases hx : ∃ xs, x = Obj.q xs ∧ xs.length < 2 ^ 62
    · obtain ⟨xs, rfl, hl⟩ := hx
      obtain ⟨k, hk⟩ := Steps.Steps.den_iff.mpr (hdd xs (by omega))
      exact ⟨k, fun ys e _ => by cases e; exact ⟨k, hk, Nat.le_refl k⟩⟩
    · exact ⟨0, fun xs e hl => absurd ⟨xs, e, hl⟩ hx⟩
  refine ⟨fun p x => if p = "dedup" then (hs x).choose else (h p x).choose, fun p hp x v hv => ?_, fun xs hl => ?_⟩
  · simp only [hp, ↓reduceIte]
    exact (h p x).choose_spec hp v hv
  · simp only [↓reduceIte]
    exact (hs (.q xs)).choose_spec xs rfl hl

theorem mem_askNames {D : List Dflt} {T : List String} {x : String} :
    x ∈ askNames D T ↔ ∃ d ∈ askedOf D T, x = d.given ∨ x = d.alike ∨ x = d.mark := by
  simp only [askNames, askedOf, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.contains_iff_mem, Dflt.asked,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨t, ht, d, ⟨hd, rfl⟩, hx⟩; exact ⟨d, ⟨hd, ht⟩, hx⟩
  · rintro ⟨d, ⟨hd, ht⟩, hx⟩; exact ⟨d.ft, ht, d, ⟨hd, rfl⟩, hx⟩

section
variable {S : CSchema} {D : List Dflt}

theorem askedOf_sub (T : List String) : ∀ d ∈ askedOf D T, d ∈ D := fun _ hd => (List.mem_filter.mp hd).1

theorem Fresh.sub {D' : List Dflt} (hf : Fresh S D) (hs : ∀ d ∈ D', d ∈ D) : Fresh S D' where
  once d hd d' hd' := hf.once d (hs d hd) d' (hs d' hd')
  apart d hd d' hd' := hf.apart d (hs d hd) d' (hs d' hd')
  other d hd d' hd' := hf.other d (hs d hd) d' (hs d' hd')
  free d hd := hf.free d (hs d hd)
  arity d hd := hf.arity d (hs d hd)
  rules d hd := hf.rules d (hs d hd)

theorem Askable.sub {D' : List Dflt} (ha : Askable S D) (hs : ∀ d ∈ D', d ∈ D) : Askable S D' where
  givens d hd d' hd' := ha.givens d (hs d hd) d' (hs d' hd')
  alikes d hd d' hd' := ha.alikes d (hs d hd) d' (hs d' hd')
  apart d hd d' hd' := ha.apart d (hs d hd) d' (hs d' hd')
  other d hd d' hd' := ha.other d (hs d hd) d' (hs d' hd')
  free d hd := ha.free d (hs d hd)

/-- The asking rules, each of a fact type with a default. -/
theorem mem_asks_iff (hf : Fresh S D) {r' : Join.JRule} : r' ∈ (asks S D).rules ↔
    (∃ r ∈ S.rules, ∃ d ∈ D, d.ft = r.head ∧ { r with head := d.given } = r') ∨
      ∃ d ∈ D, ungivenRule d = r' ∨ ∃ K ∈ d.keys, alikeRule d = r' ∨ otherRule d K = r' := by
  simp only [asks, List.mem_append, List.mem_filterMap, List.mem_flatMap, tellRules, List.mem_cons, List.not_mem_nil,
    or_false]
  refine or_congr (exists_congr fun r => and_congr_right fun _ => ?_)
    (exists_congr fun d => and_congr_right fun _ => or_congr eq_comm
      (exists_congr fun K => and_congr_right fun _ => or_congr eq_comm eq_comm))
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd, rfl⟩
  · rintro ⟨d, hd, he, rfl⟩
    have hfind : D.find? (·.ft == r.head) = some d := by
      cases hq : D.find? (·.ft == r.head) with
      | none => exact absurd he (by simpa using List.find?_eq_none.mp hq d hd)
      | some d' =>
        have h1 : d'.ft = r.head := by simpa using List.find?_some hq
        rw [hf.once d' (List.mem_of_find?_eq_some hq) d hd (h1.trans he.symm)]
    simp only [givenRule, hfind, Option.map_some]

/-- The rules that ask of the fact types T are the asking rules whose heads are asked for. -/
theorem mem_asks_askedOf (hf : Fresh S D) (ha : Askable S D) {T : List String} {r' : Join.JRule} :
    r' ∈ (asks S (askedOf D T)).rules ↔ r' ∈ (asks S D).rules ∧ r'.head ∈ askNames D T := by
  rw [mem_asks_iff (hf.sub (askedOf_sub T)), mem_asks_iff hf, mem_askNames]
  constructor
  · rintro (⟨r, hr, d, hd, he, rfl⟩ | ⟨d, hd, h⟩)
    · exact ⟨Or.inl ⟨r, hr, d, askedOf_sub T d hd, he, rfl⟩, d, hd, Or.inl rfl⟩
    · refine ⟨Or.inr ⟨d, askedOf_sub T d hd, h⟩, d, hd, ?_⟩
      rcases h with rfl | ⟨K, -, rfl | rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · -- a name asked for is one fact type's, so its rule's is among them
    rintro ⟨⟨r, hr, d, hd, he, rfl⟩ | ⟨d, hd, h⟩, d', hd', hx⟩
    · have hD := askedOf_sub T d' hd'
      rcases hx with hx | hx | hx
      · obtain rfl := ha.givens d hd d' hD hx
        exact Or.inl ⟨r, hr, d, hd', he, rfl⟩
      · exact absurd hx (ha.apart d hd d' hD).1
      · exact absurd hx (ha.apart d hd d' hD).2.1
    · have hD := askedOf_sub T d' hd'
      have hm : r'.head = d.mark ∨ r'.head = d.alike := by
        rcases h with rfl | ⟨K, -, rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      suffices hs : d = d' from Or.inr ⟨d, hs ▸ hd', h⟩
      rcases hm with hm | hm <;> rw [hm] at hx <;> rcases hx with hx | hx | hx
      · exact absurd hx.symm (ha.apart d' hD d hd).2.1
      · exact absurd hx.symm (ha.apart d' hD d hd).2.2
      · exact hf.apart d hd d' hD hx
      · exact absurd hx.symm (ha.apart d' hD d hd).1
      · exact ha.alikes d hd d' hD hx
      · exact absurd hx (ha.apart d hd d' hD).2.2

/-- The names asked for are closed under what reads them: a rule that reads one derives another of the same fact
type. -/
theorem askNames_closed (hf : Fresh S D) (ha : Askable S D) (T : List String) :
    ImpactClosed (asks S D) (askNames D T) := by
  intro r' hr' t ht hm
  rw [CSchema.lv_nil rfl] at hr'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
  obtain ⟨d', hd', hx⟩ := mem_askNames.mp hm
  have hD := askedOf_sub T d' hd'
  have own : ∀ d ∈ D, l.ft ≠ d.ft := fun d hd he => by
    rcases hx with hx | hx | hx
    · exact (ha.other d' hD d hd).1 (he.symm.trans hx)
    · exact (ha.other d' hD d hd).2 (he.symm.trans hx)
    · exact hf.other d' hD d hd (hx.symm.trans he)
  -- a name read is its own fact type's
  have same : ∀ d ∈ D, l.ft = d.given ∨ l.ft = d.alike → d = d' := fun d hd h => by
    rcases h with h | h <;> rw [h] at hx <;> rcases hx with hx | hx | hx
    · exact ha.givens d hd d' hD hx
    · exact absurd hx (ha.apart d hd d' hD).1
    · exact absurd hx (ha.apart d hd d' hD).2.1
    · exact absurd hx.symm (ha.apart d' hD d hd).1
    · exact ha.alikes d hd d' hD hx
    · exact absurd hx (ha.apart d hd d' hD).2.2
  rw [mem_askNames]
  rcases mem_asks hr' with ⟨r, hr, d, -, -, rfl⟩ | ⟨d, hd, rfl | rfl | ⟨K, -, rfl⟩⟩
  · rcases hx with hx | hx | hx
    · exact absurd hx (ha.free d' hD r hr l hl).1
    · exact absurd hx (ha.free d' hD r hr l hl).2
    · exact absurd hx ((hf.free d' hD r (rule_lv hr)).2 l hl)
  · simp only [ungivenRule, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact absurd rfl (own d hd)
    · exact ⟨d', hd', Or.inr (Or.inr (by rw [← same d hd (Or.inl rfl)]; rfl))⟩
  · simp only [alikeRule, List.mem_singleton] at hl
    subst hl
    exact ⟨d', hd', Or.inr (Or.inl (by rw [← same d hd (Or.inl rfl)]; rfl))⟩
  · simp only [otherRule, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact absurd rfl (own d hd)
    · exact ⟨d', hd', Or.inr (Or.inr (by rw [← same d hd (Or.inl rfl)]; rfl))⟩
    · exact ⟨d', hd', Or.inr (Or.inr (by rw [← same d hd (Or.inr rfl)]; rfl))⟩

/-- **Lambda's evaluator answers what was entered** over a population and fact types: askedSpec. -/
theorem askedV_den {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hdd : DedupSpec defs reg) (hf : Fresh S D) (ha : Askable S D)
    (hn : D.length < 2 ^ 62) (T : List String) (M : List Fact) :
    Den defs reg (askedV S D) (Obj.q [popObj M, atoms T]).toV = some (popObj (askedSpec S D T M)).toV := by
  have hb := hd.base
  obtain ⟨ps, hps, hds⟩ := primSteps_some reg hd hdd
  have hin : evF (.pair (.sel 1) (.comp (askNamesF D) (.sel 2))) (.q [popObj M, atoms T]) =
      some (.q [popObj M, atoms (askNames D T)]) := by
    simp only [evF_pair, evF_comp, evF_sel, Nat.sub_self, List.getElem?_cons_zero, Nat.add_one_sub_one,
      List.getElem?_cons_succ, Option.bind_some, askNamesF_correct hn]
  have hA : answersA (repairStrata (askNames D T) (strataA (asks S D))) M = true := by
    have : ∀ (qs : List RepairStratum) (s : List Fact), (∀ p ∈ qs, p.2 = []) → answersA qs s = true := fun qs => by
      induction qs with
      | nil => exact fun _ _ => rfl
      | cons p qs ih =>
        intro s h
        obtain ⟨R, A⟩ := p
        obtain rfl : A = [] := h _ List.mem_cons_self
        simp only [answersA, List.all_nil, Bool.true_and]
        exact ih _ fun p hp => h p (List.mem_cons_of_mem _ hp)
    refine this _ _ fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [repairAggs, List.filter_eq_nil_iff]
    exact fun a ha' => absurd ((mem_strataA hq).2 a ha') List.not_mem_nil
  obtain ⟨k, hk, -⟩ := repairModelV_steps hd.toBaseDefs hps hds (asks S D) (askNames D T) M ((askNames_closed hf ha T).idle M)
    (fun a ha' => absurd ha' List.not_mem_nil) hA
  rw [askedV, Den_comp defs reg hb.comp, compL, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ rfl _ _ hin, Option.bind_some, Steps.Steps.den_iff.mp ⟨k, hk⟩, Option.bind_some]
  exact bridge_pure hd _ (standF_noDedup D) _ _ (standF_correct hn _)

end

/-- A repaired model's strata are in order where the model's are: they hold fewer rules and aggregates. -/
theorem repairStrata_ok (H : List String) : ∀ {ps : List RepairStratum}, StrataAOK ps → StrataAOK (repairStrata H ps)
  | [], _ => trivial
  | (Rk, Ak) :: rest, ⟨hread, haread, hneg, hok⟩ => by
    have hR : ∀ {R : List Join.JRule} {r}, r ∈ repairRules H R → r ∈ R := fun h => (List.mem_filter.mp h).1
    have hA : ∀ {A : List Agg.ARule} {a}, a ∈ repairAggs H A → a ∈ A := fun h => (List.mem_filter.mp h).1
    refine ⟨fun l hl p hp => ?_, fun a ha l hl => ?_, fun r hr l hl hn => ?_, repairStrata_ok H hok⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have := hread l (by
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hl
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hR hr, hl⟩)
        · obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp hl
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, hA ha, hl⟩)) q hq
      exact ⟨fun r hr => this.1 r (hR hr), fun a ha => this.2 a (hA ha)⟩
    · have := haread a (hA ha) l hl
      exact ⟨fun r hr => this.1 r (hR hr), fun a' ha' => this.2 a' (hA ha')⟩
    · have := hneg r (hR hr) l hl hn
      exact ⟨fun r' hr' => this.1 r' (hR hr'), fun a ha => this.2 a (hA ha)⟩

/-- Strata in order that hold a schema's rules and its aggregates, and no others, close a population to the one that
stands over it. -/
theorem closeStrataA_stands {S : CSchema} {ps : List RepairStratum} (hok : StrataAOK ps)
    (hr : ∀ r, r ∈ S.rules ↔ ∃ p ∈ ps, r ∈ p.1) (ha : ∀ a, a ∈ S.aggs ↔ ∃ p ∈ ps, a ∈ p.2) (P : List Fact) :
    Stands S [] P (closeStrataA ps P) := by
  obtain ⟨h1, h2⟩ := closeStrataA_model ps P hok
  refine ⟨sub_closeStrataA ps P, fun r h f hf => ?_, fun a h => ?_, closeStrataA_founded ps P hok
    (fun p hp => ⟨fun r h => (hr r).mpr ⟨p, hp, h⟩, fun a h => (ha a).mpr ⟨p, hp, h⟩⟩) _ rfl fun _ h => .entered h⟩
  · obtain ⟨p, hp, h⟩ := (hr r).mp h
    exact Or.inl (h1 p hp r h f hf)
  · obtain ⟨p, hp, h⟩ := (ha a).mp h
    exact h2 p hp a h

section
variable {S : CSchema} {D : List Dflt} {M : List Fact}

/-- What the asking program closes to stands over the store, by the rules that ask of the fact types T alone. -/
theorem asked_stands (hf : Fresh S D) (ha : Askable S D) (T : List String) (M : List Fact) :
    Stands (asks S (askedOf D T)) [] M (closeStrataA (repairStrata (askNames D T) (strataA (asks S D))) M) := by
  refine closeStrataA_stands (repairStrata_ok _ (strataA_ok (stratified_asks hf ha))) (fun r => ?_) (fun a => ?_) M
  · rw [mem_asks_askedOf hf ha]
    constructor
    · rintro ⟨hr, hh⟩
      obtain ⟨p, hp, hr⟩ := rule_mem_strataA hr
      exact ⟨_, List.mem_map_of_mem hp, List.mem_filter.mpr ⟨hr, List.contains_iff_mem.mpr hh⟩⟩
    · rintro ⟨p, hp, hr⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hr, hh⟩ := List.mem_filter.mp hr
      exact ⟨(mem_strataA hq).1 r hr, List.contains_iff_mem.mp hh⟩
  · refine ⟨fun h => absurd h List.not_mem_nil, ?_⟩
    rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact absurd ((mem_strataA hq).2 a (List.mem_filter.mp h).1) List.not_mem_nil

/-- Whether a fact is its fact type's default is the same asked of its fact type among others. -/
theorem isDefault_askedOf (hf : Fresh S D) {T : List String} {d : Dflt} (hd : d ∈ askedOf D T) (v : List String) :
    isDefault S (askedOf D T) M (d.ft, v) = isDefault S D M (d.ft, v) := by
  rw [Bool.eq_iff_iff, isDefault_iff, isDefault_iff]
  constructor
  · rintro ⟨d', hd', h⟩; exact ⟨d', askedOf_sub T d' hd', h⟩
  · rintro ⟨d', hd', he, h⟩
    obtain rfl := hf.once d' hd' d (askedOf_sub T d hd) he
    exact ⟨d', hd, he, h⟩

/-- A mark of a fact type with a default stands for the fact of that fact type. -/
theorem stand_mark (hf : Fresh S D) {d : Dflt} (hd : d ∈ D) (v : List String) : stand D (d.mark, v) = (d.ft, v) := by
  simp only [stand, under, standTbl, List.find?_map, Function.comp_def]
  cases hq : D.find? fun x => x.mark == d.mark with
  | none => exact absurd (BEq.rfl (a := d.mark)) (List.find?_eq_none.mp hq d hd)
  | some d' =>
    have : d'.mark = d.mark := by simpa using List.find?_some hq
    rw [hf.apart d' (List.mem_of_find?_eq_some hq) d hd this]
    rfl

/-- **What is asked is answered**: over a store and fact types, askedV answers the store's facts of those of them with a
default, less each that is its fact type's default. -/
theorem mem_askedSpec (hf : Fresh S D) (ha : Askable S D) (hE : Entries D M) (hu : Unasked D M) {T : List String}
    {f : Fact} : f ∈ askedSpec S D T M ↔
      f ∈ M ∧ f.1 ∈ T ∧ hasDefault D f.1 = true ∧ isDefault S D M f = false := by
  have hs := askedOf_sub (D := D) T
  have hf' := hf.sub hs
  have ha' := ha.sub hs
  have hE' : Entries (askedOf D T) M := fun f h d hd => hE f h d (hs d hd)
  have hu' : Unasked (askedOf D T) M := fun f h d hd => hu f h d (hs d hd)
  have same := stands_unique (stratified_asks hf' ha') (fun a h => absurd h List.not_mem_nil)
    (asked_stands hf ha T M) (asks_stands hf' ha' M)
  have marks : ∀ d ∈ askedOf D T, ∀ v, (d.mark, v) ∈ closeStrataA (repairStrata (askNames D T) (strataA (asks S D))) M ↔
      (d.ft, v) ∈ M ∧ isDefault S D M (d.ft, v) = false := fun d hd v => by
    rw [same, asks_marks hf' ha' hu' hE' hd v, isDefault_askedOf hf hd]
  simp only [askedSpec, List.mem_map, List.mem_filter, isMark_iff]
  constructor
  · rintro ⟨⟨k, v⟩, ⟨h, d, hd, rfl⟩, rfl⟩
    rw [stand_mark hf hd]
    by_cases hT : d ∈ askedOf D T
    · obtain ⟨h1, h2⟩ := (marks d hT v).mp h
      exact ⟨h1, List.contains_iff_mem.mp (List.mem_filter.mp hT).2, List.any_eq_true.mpr ⟨d, hd, by simp⟩, h2⟩
    · -- a mark of a fact type not asked of is derived by no rule and stands in no store
      refine absurd ((stands_iff (asked_stands hf ha T M) _).mp h) ?_
      rintro (h | ⟨r', hr', h⟩ | ⟨a, ha', -⟩)
      · exact (hE _ h d hd).1 rfl
      · have hh : d.mark = r'.head := (derive_shape h).1
        obtain ⟨-, hn⟩ := (mem_asks_askedOf hf ha).mp hr'
        obtain ⟨d', hd', hx⟩ := mem_askNames.mp hn
        rw [← hh] at hx
        rcases hx with hx | hx | hx
        · exact (ha.apart d' (hs d' hd') d hd).2.1 hx.symm
        · exact (ha.apart d' (hs d' hd') d hd).2.2 hx.symm
        · exact hT (hf.apart d hd d' (hs d' hd') hx ▸ hd')
      · exact absurd ha' List.not_mem_nil
  · rintro ⟨hM, hT, hD, hn⟩
    obtain ⟨d, hd, he⟩ := List.any_eq_true.mp hD
    obtain ⟨k, v⟩ := f
    obtain rfl : d.ft = k := by simpa using he
    exact ⟨(d.mark, v), ⟨(marks d (List.mem_filter.mpr ⟨hd, List.contains_iff_mem.mpr hT⟩) v).mpr ⟨hM, hn⟩, d, hd, rfl⟩,
      stand_mark hf hd v⟩

end

end Core
