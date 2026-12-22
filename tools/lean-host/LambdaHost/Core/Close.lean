import LambdaHost.Core.Fixpoint
import LambdaHost.Core.Strata
import LambdaHost.Core.Bridge
import LambdaHost.Core.DedupSort
import LambdaHost.Core.Emit
/-
CLOSING: ROUNDS WHILE A ROUND ADDS A FACT. A closing round (growSpec) adds to the population the facts the rules derive
over it that it does not hold, each once however many ways the rules derive it (newSpec), and closing (closeN) runs such
rounds until one adds nothing. As forms: the derived facts the population lacks (freshF): every rule's join, over the
facts of the fact types it reads, since a rule derives only by those facts (derive_slices), and each fact it derives
kept where the population's facts of the fact type it derives lack it, since a rule derives only facts of its own fact
type (derive_fst), the population keyed by fact type once for all the rules (lacksRF); lambda's WHILE over
those facts one at a time (keepV), which puts each in front of the facts it keeps where it is not among them, by member
(keepF), so a round's facts come in the reverse of the order the rules first derive them; and the population with what
that keeps appended (addV). Closing carries the population paired with the derived facts it lacks (withFreshF): a round
grows the population by those facts and pairs the grown population with the derived facts it lacks (roundV), asking only
the rules one of whose legs reads the fact type of a fact it grew by (touchF), the fact types of those facts found once
for all the rules (typesF), since a rule that reads none of them
reads over the grown population the facts it read before the round, and the round holds what it derived then
(quiet_derive), so what the rules asked find is exactly what the grown population lacks (freshQ_eq). Closing's rounds
are lambda's WHILE over whether a derived fact is pending (pendingF) and the round (roundsV), and closing answers the
population they leave (closeV): no primitive beyond lambda's, and no dedup, so the bridge needs no bound on what it is
applied to. As the forms are written, closing joins every rule once before its first round, and a round joins only the
rules that read a fact type of a fact the round before it added; no theorem counts the joins, since Den answers a value
and Core.Cost counts the core's forms, not lambda's WHILE.

Each round that adds a fact adds a candidate the population lacked (derived_bounded: a derived fact is a candidate of
Core.Fixpoint), so as many rounds as there are candidates close the population (close_fuel); the mu's WHILE answers
closing wherever closing closes (closeV_den), so with close_fuel it answers on every population, and a host stops at the
first round that adds nothing. A round adds only candidates the population lacks, each once, so the closed population
holds the population's facts and at most one more for each candidate it lacks (closeSpec_length). What closing holds is
the population and is left as it is by a round, and it is below every set above the population that a round leaves as it
is and that holds, of each fact type a rule denies, only the population's facts (close_least), as Lemma 1's iterate is
(Core.Fixpoint.iterSpec_least); where no rule derives a fact type a rule denies (Join.DeniedFixed) it is such a set
itself, so the least one. A closing round holds the facts a round does (grow_step), and a rule derives only by which
facts a population holds (derive_same), so closing holds exactly the facts the iterate holds from Lemma 1's bound on,
whatever the rules deny (close_iter); and whether a population validates depends only on which facts it holds
(validSpec_same), so closing commits exactly where the iterate does. The iterate holds a derived fact once for each way
each round derives it, and a join derives a fact once for each copy of each fact it joins, so under a rule that reads
what it derives that count multiplies round after round.

createWV is create with closing in place of a number of rounds: the population and the input joined, their entered
facts kept, those of a fact type no rule or aggregate derives (enteredF), closed stratum by stratum, and the commit
(commitF) over what that gives and the population as it was. An aggregate stands in the strata as a rule that denies
each leg of its join (CSchema.lv), so it lies above every fact type it folds and reads them only once the strata below
it are closed (strataA, StrataAOK). Each stratum first adds its aggregates' facts over what the strata below it closed,
the population and each aggregate's form (Agg.aggF, Backus's insert over a fold the mu's primitives answer) over the
facts of the fact types its join reads, the population sliced by fact type once for them all, concatenated (aggStepF),
then closes its rules by WHILE (stratAV; one stratum's closeV alone where the rules are one and no aggregate
is declared). What the strata closed in order hold (modelSpec) holds the entered facts, is left as it is by a round of
the rules, and holds each aggregate's facts over it (modelSpec_model); with no aggregate it is the rules' stratified
least model (modelSpec_nil). A fact type a rule or an aggregate derives is derived anew, but the one a machine's step
writes, whose stored facts are entered (stepHeads): its facts are its rules' rows and its aggregates' groups over the
entered ones, and storing them decides only when they are derived (Halpin), so closing derives them anew and keeps none
a write's denial or a retraction falsifies. A semi-derived one, declared asserted too, is derived anew as well, so what
was entered of it is not kept. Where the rules are one stratum and no aggregate is declared, the population
is the closure of its entered facts, as create commits it, and the input holds no fact of a fact type a rule derives or
denies, closing the entered facts holds the facts closing the population and the input does (close_entered). Its
validation asks each uniqueness constraint's verdict, which applies dedup to the facts of the fact type the constraint
spans and to their keys, and each external uniqueness's, which applies it to its join's rows and their keys
(commit_fits), so under the mu it answers createWSpec wherever theta:dedup answers as the core's dedup does, each such
fact type holds fewer than 2^63 - 1 facts of the model and each such join fewer rows than that over it (VerdictsFit),
and each aggregate's fold answers on each of its groups (answersSpec; createW_mu). With no aggregate every fold answers,
and each such fact type holds fewer than 2^63 - 1 facts wherever the population and the input, with one fact for each of
Lemma 1's candidates over them, number fewer than 2^63 - 1 (verdictsFit_strat). A host runs it with no round count to
choose. It is the app's create (Core.App).
-/
namespace Core
open Finiteness Mu Algebra

/-! ### The closing round, as specified -/

/-- What the rules derive over s. -/
def derivedSpec (R : List Join.JRule) (s : List Fact) : List Fact := R.flatMap (Join.derive s)

/-- The derived facts s lacks, as the rules derive them: a fact once for each way a rule derives it. -/
def freshSpec (R : List Join.JRule) (s : List Fact) : List Fact := (derivedSpec R s).filter fun f => !decide (f ∈ s)

/-- acc, with each fact of ds it lacks put in front of it once, as the fact is first met. -/
def nubSpec : List Fact → List Fact → List Fact
  | acc, [] => acc
  | acc, d :: ds => nubSpec (if d ∈ acc then acc else d :: acc) ds

/-- The derived facts s lacks, each once, however many ways the rules derive it, in the reverse of the order the rules
first derive them (nubSpec puts each in front as it is first met). -/
def newSpec (R : List Join.JRule) (s : List Fact) : List Fact := nubSpec [] (freshSpec R s)

/-- A closing round: s, then the derived facts it lacks, each once (newSpec). -/
def growSpec (R : List Join.JRule) (s : List Fact) : List Fact := s ++ newSpec R s

/-- Closing rounds while one adds a fact, at most k of them. -/
def closeN (R : List Join.JRule) : Nat → List Fact → List Fact
  | 0, s => s
  | k + 1, s => if (newSpec R s).isEmpty then s else closeN R k (growSpec R s)

/-- nubSpec keeps what it starts with and every fact it is given, and holds nothing else. -/
theorem mem_nubSpec : ∀ (acc ds : List Fact) (x : Fact), x ∈ nubSpec acc ds ↔ x ∈ acc ∨ x ∈ ds
  | _, [], _ => by simp [nubSpec]
  | acc, d :: ds, x => by
    rw [nubSpec, mem_nubSpec]
    by_cases h : d ∈ acc
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · rintro (hx | rfl | hx)
        · exact Or.inl hx
        · exact Or.inl h
        · exact Or.inr hx
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((rfl | hx) | hx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · rintro (hx | rfl | hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hx

/-- nubSpec puts a fact in front only where it is not already kept, so where what it starts with holds no fact twice,
neither does what it answers. -/
theorem nodup_nubSpec : ∀ (acc ds : List Fact), acc.Nodup → (nubSpec acc ds).Nodup
  | _, [], h => h
  | acc, d :: ds, h => by
    rw [nubSpec]
    apply nodup_nubSpec
    by_cases hd : d ∈ acc
    · simp only [hd, ↓reduceIte]; exact h
    · simp only [hd, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hd, h⟩

/-- A fact is among a round's new facts exactly where the rules derive it over s and s lacks it. -/
theorem mem_newSpec {R : List Join.JRule} {s : List Fact} {x : Fact} :
    x ∈ newSpec R s ↔ x ∈ derivedSpec R s ∧ x ∉ s := by
  simp [newSpec, mem_nubSpec, freshSpec]

/-- A round's new facts are each held once. -/
theorem nodup_newSpec (R : List Join.JRule) (s : List Fact) : (newSpec R s).Nodup :=
  nodup_nubSpec [] _ List.nodup_nil

/-- A round adds a fact exactly where the rules derive a fact s lacks: what closing tests (freshF) and what it stops on
(newSpec) agree. -/
theorem newSpec_isEmpty (R : List Join.JRule) (s : List Fact) :
    (newSpec R s).isEmpty = (freshSpec R s).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, newSpec, mem_nubSpec, List.not_mem_nil, false_or]

/-! ### A round asks only the rules that read what it grew by -/

/-- Two functions that agree on a list's members flat-map it alike. -/
theorem flatMap_congr_mem {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      flatMap_congr_mem f g xs (fun y hy => h y (by simp [hy]))]

/-- A list filtered holds a member exactly where the test holds of one of its members. -/
theorem not_isEmpty_filter {α : Type} (l : List α) (p : α → Bool) : (!(l.filter p).isEmpty) = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp, ih]

/-- The fact types a rule's legs read, said and denied. -/
def legTypes (r : Join.JRule) : List String := r.legs.map (·.ft)

/-- Whether one of the facts is of a fact type the rule reads. -/
def touches (r : Join.JRule) (ds : List Fact) : Bool := ds.any fun d => (legTypes r).contains d.1

/-- What the rules derive over s, each rule asked only where one of ds is of a fact type it reads, kept where s lacks
it. -/
def freshQSpec (R : List Join.JRule) (s ds : List Fact) : List Fact :=
  (R.flatMap fun r => if touches r ds then Join.derive s r else []).filter fun f => !decide (f ∈ s)

/-- A round's grown population holds every fact the rules derive over the population before it. -/
theorem derived_sub_grow {R : List Join.JRule} {s : List Fact} {f : Fact} (h : f ∈ derivedSpec R s) :
    f ∈ growSpec R s := by
  rw [growSpec, List.mem_append]
  by_cases hs : f ∈ s
  · exact Or.inl hs
  · exact Or.inr (mem_newSpec.mpr ⟨h, hs⟩)

/-- Where none of the facts a round adds is of a fact type a rule reads, the rule derives over the grown population
only facts it holds: it reads there the facts it read before the round (Join.derive_congr), and what it derived then
the round holds. -/
theorem quiet_derive {R : List Join.JRule} {s : List Fact} {r : Join.JRule} (hr : r ∈ R)
    (ht : touches r (freshSpec R s) = false) : ∀ f ∈ Join.derive (growSpec R s) r, f ∈ growSpec R s := by
  have hof : ∀ l ∈ r.legs, ofType (growSpec R s) l.ft = ofType s l.ft := by
    intro l hl
    rw [growSpec, show ofType (s ++ newSpec R s) l.ft = ofType s l.ft ++ ofType (newSpec R s) l.ft by
      simp [ofType, List.filter_append]]
    have hn : ofType (newSpec R s) l.ft = [] := by
      simp only [ofType, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
      intro d hd hdl
      have hd' : d ∈ freshSpec R s := by
        rw [freshSpec, List.mem_filter]
        exact ⟨(mem_newSpec.mp hd).1, by simpa using (mem_newSpec.mp hd).2⟩
      have : touches r (freshSpec R s) = true := by
        simp only [touches, List.any_eq_true]
        exact ⟨d, hd', by simp [legTypes, List.contains_iff_mem, hdl]; exact ⟨l, hl, rfl⟩⟩
      rw [ht] at this
      exact Bool.false_ne_true this
    rw [hn, List.append_nil]
  intro f hf
  rw [Join.derive_congr hof] at hf
  exact derived_sub_grow (by simp only [derivedSpec, List.mem_flatMap]; exact ⟨r, hr, hf⟩)

/-- Asking only the rules that read a fact type of a fact the round adds finds exactly the derived facts the grown
population lacks: each rule asked finds what it finds over the grown population, and each other finds only facts the
grown population holds (quiet_derive). -/
theorem freshQ_eq (R : List Join.JRule) (s : List Fact) :
    freshQSpec R (growSpec R s) (freshSpec R s) = freshSpec R (growSpec R s) := by
  rw [freshQSpec, List.filter_flatMap, show freshSpec R (growSpec R s) = R.flatMap (fun r =>
    (Join.derive (growSpec R s) r).filter fun f => !decide (f ∈ growSpec R s)) by
      rw [freshSpec, derivedSpec, List.filter_flatMap]]
  apply flatMap_congr_mem
  intro r hr
  cases ht : touches r (freshSpec R s)
  · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil]
    symm
    rw [List.filter_eq_nil_iff]
    intro f hf
    simpa using quiet_derive hr ht f hf
  · rfl

/-! ### A rule joined over the facts of the fact types it reads -/

/-- A list of names, each kept once, where it is first met. -/
def uniqS : List String → List String
  | [] => []
  | a :: l => a :: (uniqS l).filter (· != a)

theorem mem_uniqS {x : String} : ∀ {l : List String}, x ∈ uniqS l ↔ x ∈ l
  | [] => by simp [uniqS]
  | a :: l => by
    simp only [uniqS, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
    rw [mem_uniqS]
    by_cases h : x = a <;> simp [h]

theorem nodup_uniqS : ∀ l : List String, (uniqS l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [uniqS, List.nodup_cons]
    exact ⟨by simp, (nodup_uniqS l).filter _⟩

/-- The fact types the rules read or derive, each once. -/
def allTypes (R : List Join.JRule) : List String := uniqS (R.flatMap fun r => r.head :: legTypes r)

/-- The facts of one fact type. -/
def sliceOf (P : List Fact) (t : String) : List Fact := P.filter (·.1 == t)

/-- Over the facts of distinct fact types, each type's facts are its facts in the population. -/
theorem ofType_slices (P : List Fact) {us : List String} (hu : us.Nodup) {ft : String} (hf : ft ∈ us) :
    ofType (us.flatMap (sliceOf P)) ft = ofType P ft := by
  have key : ∀ us : List String, us.Nodup → ft ∈ us →
      (us.flatMap (sliceOf P)).filter (·.1 == ft) = sliceOf P ft := by
    intro us
    induction us with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro hn hm
      rw [List.flatMap_cons, List.filter_append]
      have hn' := List.nodup_cons.mp hn
      by_cases ha : a = ft
      · subst ha
        have h1 : (sliceOf P a).filter (·.1 == a) = sliceOf P a := by
          rw [sliceOf, List.filter_filter]; congr 1; funext f; simp
        have h2 : (l.flatMap (sliceOf P)).filter (·.1 == a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro f hf'
          simp only [List.mem_flatMap, sliceOf, List.mem_filter, beq_iff_eq] at hf'
          obtain ⟨t, ht, _, hft⟩ := hf'
          simp only [beq_iff_eq]
          intro hfa
          have hat : a = t := hfa.symm.trans hft
          exact hn'.1 (by rw [hat]; exact ht)
        rw [h1, h2, List.append_nil]
      · have h1 : (sliceOf P a).filter (·.1 == ft) = [] := by
          rw [List.filter_eq_nil_iff]
          intro f hf'
          simp only [sliceOf, List.mem_filter, beq_iff_eq] at hf'
          simp only [beq_iff_eq]
          intro hft
          exact ha (hf'.2 ▸ hft)
        rw [h1, List.nil_append]
        exact ih hn'.2 (by
          rcases List.mem_cons.mp hm with h | h
          · exact absurd h.symm ha
          · exact h)
  rw [ofType, key us hu hf, ofType, sliceOf]

/-- A rule over the facts of the fact types it reads derives what it derives over the population. -/
theorem derive_slices (P : List Fact) (r : Join.JRule) :
    Join.derive ((uniqS (legTypes r)).flatMap (sliceOf P)) r = Join.derive P r :=
  Join.derive_congr fun l hl => ofType_slices P (nodup_uniqS _)
    (mem_uniqS.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))

/-- What a join derives is of its fact type and as long as its consequent. -/
theorem derive_fst {P : List Fact} {r : Join.JRule} {f : Fact} (h : f ∈ Join.derive P r) :
    f.1 = r.head ∧ f.2.length = r.out.length := by
  simp only [Join.derive, List.mem_filterMap] at h
  obtain ⟨e, _, he⟩ := h
  split at he
  · simp only [Option.map_eq_some_iff] at he
    obtain ⟨vs, hvs, rfl⟩ := he
    refine ⟨rfl, ?_⟩
    show vs.length = r.out.length
    rw [← Join.map_ev_total hvs, List.length_map]
  · cases he

/-! ### The closing round, as forms -/

/-- Over the population: the facts of one fact type. -/
def typeF (ft : String) : Form := .filter (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft))))

/-- Over a fact: its fact type and itself, what theta:keyed keys the population by. -/
def ftEntF : Form := .pair (.sel 1) (.prim "id")

/-- Over the population: whether it holds fewer facts than theta:keyed numbers. -/
def fitsPopF : Form := Compare.gtF (.const (.n (2 ^ 62))) (.prim "length")

/-- Over the population keyed by fact type: the facts of one fact type, found by halving (theta:at_key), in their
order. -/
def typeKF (ft : String) : Form :=
  .comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.const (.a ft)) (.prim "id")))

/-- Over the population: the facts of each of the fact types, in order. The population is keyed once by fact type
(theta:keyed), and each type's facts are found in it by halving (typeKF), rather than the population scanned once for
each type; past what theta:keyed numbers, each type's facts are filtered from it (typeF). -/
def slicesF (Ts : List String) : Form :=
  .cond fitsPopF
    (.comp (listF (Ts.map typeKF)) (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.alpha ftEntF))))
    (listF (Ts.map typeF))

/-- Over the facts of each of the fact types Ts: those of the fact types a rule reads, each type's once. -/
def subPopF (Ts : List String) (r : Join.JRule) : Form :=
  .comp (.prim "concat") (listF ((uniqS (legTypes r)).map fun t => .sel (Ts.idxOf t + 1)))

/-- Over ⟨xs, ys⟩: the members of xs that ys lacks, in their order, each paired with ys and kept where it is no
member of it: a scan of ys for each. -/
def lacksF : Form :=
  .comp (.comp (.alpha (.sel 1)) (.filter (.comp (.prim "not") (.prim "member")))) (.prim "distr")

/-- Over the facts of each of the fact types Ts: what a rule derives over the facts of the fact types it reads
(subPopF) that the facts of the fact type it derives lack (lacksF), each fact it derives tested against those facts
alone, since a rule derives only facts of its own fact type (derive_fst). -/
def lacksRF (Ts : List String) (r : Join.JRule) : Form :=
  .comp lacksF (.pair (.comp (JoinForm.compileJR r) (subPopF Ts r)) (.sel (Ts.idxOf r.head + 1)))

/-- The derived facts a population lacks: every rule's (lacksRF), over the population keyed once by fact type for all
the rules (slicesF), not scanned once for each leg nor for each fact derived; Ts are the fact types the rules read or
derive, found once for all the rules. -/
def freshSF (Ts : List String) (R : List Join.JRule) : Form :=
  .comp (catF (R.map (lacksRF Ts))) (slicesF Ts)

/-- The derived facts the population lacks (freshSF), over the fact types the rules read or derive (allTypes). -/
def freshF (R : List Join.JRule) : Form := freshSF (allTypes R) R

/-- Over a pair, whether its second holds a member: a fact pending to be kept, in keepV, and a derived fact the
population lacks, in closing. -/
def pendingF : Form := .comp (.prim "not") (.comp (.prim "null") (.sel 2))

/-- Over ⟨kept, pending⟩: the first pending fact put in front of the kept ones where they lack it, and the rest
pending. -/
def keepF : Form :=
  .pair (.cond (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))) (.sel 1)
      (.comp (.prim "apndl") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))))
    (.comp (.prim "tl") (.sel 2))

/-- Each pending fact kept once: lambda's WHILE over keepF while a fact is pending. -/
def keepV : V := form "WHILE" [pendingF.toV, keepF.toV]

/-- Over ⟨s, pending⟩: s, then the pending facts, each once (keepV, from nothing kept). -/
def addV : V :=
  form "COMP" [(Form.prim "concat").toV,
    form "CONS" [(Form.sel 1).toV, form "COMP" [(Form.sel 1).toV, keepV, (Form.pair (.const (.q [])) (.sel 2)).toV]]]

/-- A population paired with the derived facts it lacks. -/
def withFreshF (R : List Join.JRule) : Form := .pair (.prim "id") (freshF R)

/-- Over facts: their fact types, in their order. -/
def typesF : Form := .alpha (.sel 1)

/-- Over ⟨X, the fact types of the facts a round added (typesF)⟩: whether a fact type one of the rule's legs reads is
among them, each of the rule's fact types tested against them by member, so a round reads the facts it added once for
all the rules, not once for each. -/
def touchF (r : Join.JRule) : Form :=
  .comp (.prim "not") (.comp (.prim "null") (.comp (.filter (.prim "member"))
    (.comp (.prim "distr") (.pair (.const (.q ((legTypes r).map .a))) (.sel 2)))))

/-- The derived facts the grown population lacks, each rule asked only where the round added a fact of a fact type it
reads (touchF, over the fact types of the facts it added, typesF), and the facts a rule derives kept where the grown
population's facts of the fact type it derives lack them (lacksRF), the grown population keyed once by fact type
(slicesF) for all the rules the round asks. -/
def freshQSF (Ts : List String) (R : List Join.JRule) : Form :=
  .comp (catF (R.map fun r => .cond (touchF r) (.comp (lacksRF Ts r) (.sel 1)) (.const (.q []))))
    (.pair (.comp (slicesF Ts) (.sel 1)) (.comp typesF (.sel 2)))

/-- The derived facts the grown population lacks, as the rules asked derive them (freshQSF), over the fact types the
rules read or derive (allTypes), found once for all the rules. -/
def freshQF (R : List Join.JRule) : Form := freshQSF (allTypes R) R

/-- A closing round, over s paired with the derived facts s lacks: s grown by those facts, each once, paired with the
derived facts the grown population lacks, which the round finds asking only the rules that read a fact type of a fact
it grew by (freshQF). -/
def roundV (R : List Join.JRule) : V :=
  form "COMP" [(Form.pair (.sel 1) (freshQF R)).toV, form "CONS" [addV, (Form.sel 2).toV]]

theorem typeF_correct (P : List Fact) (ft : String) : evF (typeF ft) (popObj P) = some (popObj (sliceOf P ft)) := by
  have hv : ∀ f : Fact, evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) f.obj = some (tv (f.1 == ft)) := by
    intro f
    rw [evF_comp, evF_pair]
    simp only [Fact.obj, evF_sel, evF_const, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
    rw [evF_prim, prim_eq]
    rfl
  rw [typeF, popObj, evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [hv]; rfl), List.filter_map]
  have hc : ((fun y => holds (evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) y)) ∘ Fact.obj) =
      fun f : Fact => f.1 == ft := by funext f; rw [Function.comp_apply, hv, holds_tv]
  rw [hc]; rfl

/-- A fact as its fact type and itself, as theta:keyed is given it. -/
def ftEnt (f : Fact) : Obj := .q [.a f.1, f.obj]

theorem evF_ftEntF (f : Fact) : evF ftEntF f.obj = some (ftEnt f) := by
  simp only [ftEntF, ftEnt, evF_pair, evF_prim, prim_id, Fact.obj, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some]

/-- The keyed facts a fact type finds are its facts, in their order. -/
theorem ftEnt_filter (P : List Fact) (t : String) :
    (P.map ftEnt).filter (fun e => Obj.beq (Keyed.headO e) (.a t)) = (sliceOf P t).map ftEnt := by
  rw [List.filter_map, sliceOf]
  congr 1

/-- Over the population keyed by fact type, where theta:at_key finds the facts whose fact type it is given, the facts
of one fact type. -/
theorem evF_typeKF (P : List Fact) (ix : Obj)
    (hk : ∀ k, atKeyP (.q [k, ix]) = some (.q ((P.map ftEnt).filter fun e => Obj.beq (Keyed.headO e) k)))
    (t : String) : evF (typeKF t) ix = some (popObj (sliceOf P t)) := by
  simp only [typeKF, evF_comp, evF_pair, evF_const, evF_prim, prim_id, Option.bind_some, JoinForm.prim_atKey, hk,
    ftEnt_filter, evF_alpha]
  rw [JoinForm.mapM_map', mapM_some (evF (.sel 2) ∘ ftEnt) Fact.obj _ (fun f _ => rfl)]
  rfl

theorem slicesF_correct (P : List Fact) (Ts : List String) :
    evF (slicesF Ts) (popObj P) = some (.q (Ts.map fun t => popObj (sliceOf P t))) := by
  have hlen : ∀ xs : List Obj, prim "length" (.q xs) = some (.n xs.length) := fun _ => rfl
  have hfit : evF fitsPopF (popObj P) = some (tv (decide (P.length < 2 ^ 62))) := by
    simp [fitsPopF, Compare.gtF, evF_comp, evF_pair, evF_const, evF_prim, popObj, hlen, prim_gt_n]
  rw [slicesF, Compare.evF_cond_tv hfit]
  by_cases hn : P.length < 2 ^ 62
  · simp only [decide_eq_true hn, ↓reduceIte]
    obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (P.map ftEnt)
      (fun e he => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, _, rfl⟩) (by simpa using hn)
    have hent : evF (.alpha ftEntF) (popObj P) = some (.q (P.map ftEnt)) := by
      rw [popObj, evF_alpha, JoinForm.mapM_map', mapM_some (evF ftEntF ∘ Fact.obj) ftEnt P (fun f _ => evF_ftEntF f)]
      rfl
    simp only [evF_comp, evF_pair, evF_const, Option.bind_some, hent, evF_prim, Agg.prim_keyedP, hix]
    rw [evF_listF, List.mapM_map,
      show (fun f => evF f ix) ∘ typeKF = fun t => evF (typeKF t) ix from rfl,
      mapM_some _ (fun t => popObj (sliceOf P t)) Ts (fun t _ => evF_typeKF P ix (fun k => (hk k).1) t)]
    rfl
  · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
    rw [evF_listF, List.mapM_map,
      show (fun f => evF f (popObj P)) ∘ typeF = fun t => evF (typeF t) (popObj P) from rfl,
      mapM_some _ (fun t => popObj (sliceOf P t)) Ts (fun t ht => typeF_correct P t)]
    rfl

theorem sel_idxOf {α : Type} (Ts : List String) (g : String → α) {t : String} (ht : t ∈ Ts) :
    (Ts.map g)[Ts.idxOf t]? = some (g t) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ht), List.getElem_idxOf]
  rfl

theorem subPopF_correct (P : List Fact) (Ts : List String) (r : Join.JRule) (h : ∀ t ∈ legTypes r, t ∈ Ts) :
    evF (subPopF Ts r) (.q (Ts.map fun t => popObj (sliceOf P t))) =
      some (popObj ((uniqS (legTypes r)).flatMap (sliceOf P))) := by
  rw [subPopF, evF_comp, evF_listF, List.mapM_map]
  have hs : ∀ t ∈ uniqS (legTypes r), ((fun f => evF f (.q (Ts.map fun t => popObj (sliceOf P t)))) ∘
      fun t => Form.sel (Ts.idxOf t + 1)) t = some (popObj (sliceOf P t)) := by
    intro t ht
    simp only [Function.comp_apply]
    rw [evF_sel, Nat.add_sub_cancel, sel_idxOf Ts (fun t => popObj (sliceOf P t)) (h t (mem_uniqS.mp ht))]
  rw [mapM_some _ (fun t => popObj (sliceOf P t)) _ hs, Option.map_some, Option.bind_some]
  have hq : (uniqS (legTypes r)).map (fun t => popObj (sliceOf P t)) =
      ((uniqS (legTypes r)).map fun t => (sliceOf P t).map Fact.obj).map Obj.q := by
    simp [popObj, List.map_map, Function.comp_def]
  rw [hq, evF_prim, prim_concat]
  simp [popObj, List.map_flatMap, List.flatMap_map, Function.comp_def, List.flatMap_def]

section lacks
variable {α : Type} [DecidableEq α] (emb : α → Obj) (he : ∀ a b, Obj.beq (emb a) (emb b) = decide (a = b))
include he

omit he in
/-- Over members each paired with what a test asks of it, where the test answers whether S lacks the member: the
members S lacks, in their order. -/
theorem lacks_pairs (D S : List α) (y : Obj) (q : Form)
    (hq : ∀ d : α, evF q (.q [emb d, y]) = some (tv !(decide (d ∈ S)))) :
    evF (.comp (.alpha (.sel 1)) (.filter q)) (.q (D.map fun d => .q [emb d, y])) =
      some (.q ((D.filter fun a => !decide (a ∈ S)).map emb)) := by
  rw [evF_comp, evF_filter _ _ (by
    intro z hz
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz
    rw [hq]; rfl)]
  simp only [Option.bind_some]
  rw [List.filter_map, evF_alpha, List.mapM_map, mapM_some _ emb _ (fun f _ => by simp [evF_sel])]
  have hfl : D.filter ((fun z => holds (evF q z)) ∘ fun d => Obj.q [emb d, y]) = D.filter fun a => !decide (a ∈ S) := by
    congr 1; funext f; simp [hq, holds_tv]
  rw [hfl]; rfl

/-- lacksF answers the members of D that S lacks, in their order, over any embedding whose equality is equality. -/
theorem lacksF_emb (D S : List α) :
    evF lacksF (.q [.q (D.map emb), .q (S.map emb)]) = some (.q ((D.filter fun a => !decide (a ∈ S)).map emb)) := by
  rw [lacksF, evF_comp, evF_prim, prim_distr, Option.bind_some, List.map_map]
  exact lacks_pairs emb D S (.q (S.map emb)) _ (fun d => by
    rw [evF_comp, evF_prim, prim_member, any_beq_emb emb he d S, Option.bind_some, evF_prim, prim_not])

/-- lacksF, over a test of the caller's own that answers whether S lacks a member. -/
theorem lacksF_emb_of (D S : List α) (p : α → Bool) (hp : ∀ a, p a = !decide (a ∈ S)) :
    evF lacksF (.q [.q (D.map emb), .q (S.map emb)]) = some (.q ((D.filter p).map emb)) := by
  rw [List.filter_congr fun a _ => hp a, lacksF_emb emb he D S]

end lacks

theorem lacksF_correct (D s : List Fact) :
    evF lacksF (.q [popObj D, popObj s]) = some (popObj (D.filter fun f => !decide (f ∈ s))) := by
  simp only [popObj]
  exact lacksF_emb_of Fact.obj obj_beq_eq D s (fun f => !decide (f ∈ s))
    (fun _ => congrArg (!·) (decide_eq_decide.mpr Iff.rfl))

/-- What a rule derives that the population lacks is what the population's facts of the rule's own fact type lack,
since it derives only facts of that type (derive_fst). -/
theorem lacksRF_correct (s : List Fact) (Ts : List String) (r : Join.JRule) (h : ∀ t ∈ r.head :: legTypes r, t ∈ Ts) :
    evF (lacksRF Ts r) (.q (Ts.map fun t => popObj (sliceOf s t))) =
      some (popObj ((Join.derive s r).filter fun f => !decide (f ∈ s))) := by
  have hd : evF (.comp (JoinForm.compileJR r) (subPopF Ts r)) (.q (Ts.map fun t => popObj (sliceOf s t))) =
      some (popObj (Join.derive s r)) := by
    rw [evF_comp, subPopF_correct s Ts r (fun t ht => h t (List.mem_cons_of_mem _ ht)), Option.bind_some,
      JoinForm.compileJR_correct, derive_slices]
    rfl
  have hh : evF (.sel (Ts.idxOf r.head + 1)) (.q (Ts.map fun t => popObj (sliceOf s t))) =
      some (popObj (sliceOf s r.head)) := by
    rw [evF_sel, Nat.add_sub_cancel, sel_idxOf Ts (fun t => popObj (sliceOf s t)) (h _ (by simp))]
  rw [lacksRF, evF_comp, evF_pair, hd, hh]
  simp only [Option.bind_some]
  rw [lacksF_correct]
  congr 2
  apply List.filter_congr
  intro f hf
  simp [sliceOf, List.mem_filter, (derive_fst hf).1]

theorem freshF_correct (R : List Join.JRule) (s : List Fact) :
    evF (freshF R) (popObj s) = some (popObj (freshSpec R s)) := by
  have hT : ∀ r ∈ R, ∀ t ∈ r.head :: legTypes r, t ∈ allTypes R := fun r hr t ht =>
    mem_uniqS.mpr (List.mem_flatMap.mpr ⟨r, hr, ht⟩)
  have hc := cat_obj (.q ((allTypes R).map fun t => popObj (sliceOf s t)))
    (R.map fun r => (lacksRF (allTypes R) r, ((Join.derive s r).filter fun f => !decide (f ∈ s)).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfv
      exact lacksRF_correct s (allTypes R) r (hT r hr))
  rw [List.map_map] at hc
  have hfst : (Prod.fst ∘ fun r : Join.JRule => (lacksRF (allTypes R) r,
      ((Join.derive s r).filter fun f => !decide (f ∈ s)).map Fact.obj)) = lacksRF (allTypes R) := rfl
  rw [hfst] at hc
  rw [freshF, freshSF, evF_comp, slicesF_correct, Option.bind_some, hc]
  simp [popObj, freshSpec, derivedSpec, List.filter_flatMap, List.map_flatMap, List.flatMap_map]

theorem typesF_correct (ds : List Fact) :
    evF typesF (popObj ds) = some (.q (ds.map fun d => .a d.1)) := by
  rw [typesF, show popObj ds = Obj.q (ds.map Fact.obj) from rfl, evF_alpha, List.mapM_map,
    mapM_some (evF (.sel 1) ∘ Fact.obj) (fun d : Fact => Obj.a d.1) ds (fun d _ => rfl)]
  rfl

theorem touchF_correct (r : Join.JRule) (X : Obj) (ds : List Fact) :
    evF (touchF r) (.q [X, .q (ds.map fun d => .a d.1)]) = some (tv (touches r ds)) := by
  have hm : ∀ t : String, evF (.prim "member") (.q [.a t, .q (ds.map fun d => .a d.1)]) =
      some (tv ((ds.map (·.1)).contains t)) := by
    intro t
    rw [evF_prim, prim_member, show ds.map (fun d => Obj.a d.1) = (ds.map (·.1)).map Obj.a by simp,
      any_beq_emb Obj.a (fun a b => beq_atoms_eq a b) t (ds.map (·.1))]
    simp
  rw [touchF, evF_comp, evF_comp, evF_comp, evF_comp, evF_pair, evF_const,
    show evF (.sel 2) (.q [X, .q (ds.map fun d => .a d.1)]) = some (.q (ds.map fun d => .a d.1)) from rfl]
  simp only [Option.bind_some]
  rw [evF_prim, prim_distr, Option.bind_some, List.map_map,
    evF_filter _ _ (by intro y hy; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy; simp [hm])]
  simp only [Option.bind_some]
  rw [evF_prim, prim_null, Option.bind_some, evF_prim, prim_not, List.filter_map, List.isEmpty_map,
    not_isEmpty_filter]
  congr 2
  unfold touches
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Function.comp_def, hm, holds_tv, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨t, ht, d, hd, rfl⟩
    exact ⟨d, hd, ht⟩
  · rintro ⟨d, hd, ht⟩
    exact ⟨d.1, ht, d, hd, rfl⟩

theorem freshQF_correct (R : List Join.JRule) (s ds : List Fact) :
    evF (freshQF R) (.q [popObj s, popObj ds]) = some (popObj (freshQSpec R s ds)) := by
  have hT : ∀ r ∈ R, ∀ t ∈ r.head :: legTypes r, t ∈ allTypes R := fun r hr t ht =>
    mem_uniqS.mpr (List.mem_flatMap.mpr ⟨r, hr, ht⟩)
  have hp : evF (.pair (.comp (slicesF (allTypes R)) (.sel 1)) (.comp typesF (.sel 2))) (.q [popObj s, popObj ds]) =
      some (.q [.q ((allTypes R).map fun t => popObj (sliceOf s t)), .q (ds.map fun d => .a d.1)]) := by
    rw [evF_pair, evF_comp, show evF (.sel 1) (.q [popObj s, popObj ds]) = some (popObj s) from rfl, Option.bind_some,
      slicesF_correct, evF_comp, show evF (.sel 2) (.q [popObj s, popObj ds]) = some (popObj ds) from rfl]
    simp only [Option.bind_some, typesF_correct]
  have hc := cat_obj (.q [.q ((allTypes R).map fun t => popObj (sliceOf s t)), .q (ds.map fun d => .a d.1)])
    (R.map fun r => (Form.cond (touchF r) (.comp (lacksRF (allTypes R) r) (.sel 1)) (.const (.q [])),
      ((if touches r ds then Join.derive s r else []).filter fun f => !decide (f ∈ s)).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfv
      cases ht : touches r ds
      · rw [evF_cond_F _ _ _ _ (by rw [touchF_correct, ht]; rfl), evF_const]
        simp
      · rw [evF_cond_T _ _ _ _ (by rw [touchF_correct, ht]; rfl), evF_comp,
          show evF (.sel 1) (.q [.q ((allTypes R).map fun t => popObj (sliceOf s t)), .q (ds.map fun d => .a d.1)]) =
            some (.q ((allTypes R).map fun t => popObj (sliceOf s t))) from rfl, Option.bind_some,
          lacksRF_correct s (allTypes R) r (hT r hr)]
        simp [popObj])
  rw [List.map_map] at hc
  have hfst : (Prod.fst ∘ fun r : Join.JRule => (Form.cond (touchF r) (.comp (lacksRF (allTypes R) r) (.sel 1))
      (.const (.q [])), ((if touches r ds then Join.derive s r else []).filter fun f => !decide (f ∈ s)).map
      Fact.obj)) = fun r => Form.cond (touchF r) (.comp (lacksRF (allTypes R) r) (.sel 1)) (.const (.q [])) := rfl
  rw [hfst] at hc
  rw [freshQF, freshQSF, evF_comp, hp, Option.bind_some, hc]
  simp [popObj, freshQSpec, List.filter_flatMap, List.map_flatMap, List.flatMap_map]

theorem pendingF_correct (acc ds : List Fact) :
    evF pendingF (.q [popObj acc, popObj ds]) = some (tv !ds.isEmpty) := by
  rw [pendingF, evF_comp, evF_comp, show evF (.sel 2) (.q [popObj acc, popObj ds]) = some (popObj ds) from rfl,
    Option.bind_some, show popObj ds = Obj.q (ds.map Fact.obj) from rfl, evF_prim, prim_null, Option.bind_some,
    evF_prim, prim_not, List.isEmpty_map]

theorem keepF_correct (acc : List Fact) (d : Fact) (ds : List Fact) :
    evF keepF (.q [popObj acc, popObj (d :: ds)]) =
      some (.q [popObj (if d ∈ acc then acc else d :: acc), popObj ds]) := by
  have h1 : evF (.sel 1) (.q [popObj acc, popObj (d :: ds)]) = some (popObj acc) := rfl
  have hd : evF (.comp (.sel 1) (.sel 2)) (.q [popObj acc, popObj (d :: ds)]) = some d.obj := rfl
  have hp : evF (.pair (.comp (.sel 1) (.sel 2)) (.sel 1)) (.q [popObj acc, popObj (d :: ds)]) =
      some (.q [d.obj, Obj.q (acc.map Fact.obj)]) := by
    rw [evF_pair, hd, h1]; rfl
  have hm : evF (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1)))
      (.q [popObj acc, popObj (d :: ds)]) = some (tv (decide (d ∈ acc))) := by
    rw [evF_comp, hp, Option.bind_some, evF_prim, prim_member, any_beq_emb Fact.obj obj_beq_eq d acc]
    congr
  have ht : evF (.comp (.prim "tl") (.sel 2)) (.q [popObj acc, popObj (d :: ds)]) = some (popObj ds) := by
    rw [evF_comp, show evF (.sel 2) (.q [popObj acc, popObj (d :: ds)]) = some (popObj (d :: ds)) from rfl,
      Option.bind_some, show popObj (d :: ds) = Obj.q (d.obj :: ds.map Fact.obj) from rfl, evF_prim, prim_tl]
    rfl
  by_cases h : d ∈ acc
  · have hmT : evF (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1)))
        (.q [popObj acc, popObj (d :: ds)]) = some T := by rw [hm]; simp [h, tv]
    rw [keepF, evF_pair, evF_cond_T _ _ _ _ hmT, ht, h1]
    simp [h]
  · have hmF : evF (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1)))
        (.q [popObj acc, popObj (d :: ds)]) = some F := by rw [hm]; simp [h, tv]
    rw [keepF, evF_pair, evF_cond_F _ _ _ _ hmF, ht, evF_comp, hp, Option.bind_some, evF_prim, prim_apndl]
    simp [h, popObj]

theorem withFreshF_correct (R : List Join.JRule) (s : List Fact) :
    evF (withFreshF R) (popObj s) = some (.q [popObj s, popObj (freshSpec R s)]) := by
  rw [withFreshF, evF_pair, evF_prim, prim_id, freshF_correct R s]
  rfl

theorem lacksF_noDedup : lacksF.usesDedup = false := rfl

theorem slicesF_noDedup (Ts : List String) : (slicesF Ts).usesDedup = false := by
  have hk : (listF (Ts.map typeKF)).usesDedup = false := JoinForm.listF_noDedup _ (by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rfl)
  have hl : (listF (Ts.map typeF)).usesDedup = false := JoinForm.listF_noDedup _ (by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    rfl)
  simp [slicesF, fitsPopF, ftEntF, Compare.gtF, Form.usesDedup, hk, hl]

theorem subPopF_noDedup (Ts : List String) (r : Join.JRule) : (subPopF Ts r).usesDedup = false := by
  rw [subPopF, Form.usesDedup, JoinForm.listF_noDedup _ (by
    intro g hg
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    rfl)]
  rfl

theorem lacksRF_noDedup (Ts : List String) (r : Join.JRule) : (lacksRF Ts r).usesDedup = false := by
  simp [lacksRF, Form.usesDedup, JoinForm.compileJR_noDedup, subPopF_noDedup, lacksF_noDedup]

theorem freshF_noDedup (R : List Join.JRule) : (freshF R).usesDedup = false := by
  have hc : (catF (R.map (lacksRF (allTypes R)))).usesDedup = false :=
    catF_noDedup _ (by
      intro f hf
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
      exact lacksRF_noDedup _ r)
  simp [freshF, freshSF, Form.usesDedup, hc, slicesF_noDedup]

theorem withFreshF_noDedup (R : List Join.JRule) : (withFreshF R).usesDedup = false := by
  simp [withFreshF, Form.usesDedup, freshF_noDedup]

/-! ### Closing under the mu -/

theorem touchF_noDedup (r : Join.JRule) : (touchF r).usesDedup = false := by
  simp [touchF, Form.usesDedup]

theorem freshQF_noDedup (R : List Join.JRule) : (Form.pair (.sel 1) (freshQF R)).usesDedup = false := by
  have hc : (catF (R.map fun r => Form.cond (touchF r) (.comp (lacksRF (allTypes R) r) (.sel 1))
      (.const (.q [])))).usesDedup = false :=
    catF_noDedup _ (by
      intro f hf
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
      simp [Form.usesDedup, touchF_noDedup, lacksRF_noDedup])
  simp [freshQF, freshQSF, typesF, Form.usesDedup, hc, slicesF_noDedup]

/-- Closing's rounds: lambda's WHILE over whether a derived fact is pending (pendingF) and the round (roundV). -/
def roundsV (R : List Join.JRule) : V := form "WHILE" [pendingF.toV, roundV R]

/-- Closing: the population paired with the derived facts it lacks, its rounds, then the population. -/
def closeV (R : List Join.JRule) : V :=
  form "COMP" [(Form.sel 1).toV, roundsV R, (withFreshF R).toV]

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- The mu's WHILE keeps each pending fact once, in front of the kept ones, as nubSpec does. -/
theorem keepV_den : ∀ (ds acc : List Fact),
    Den defs reg keepV (Obj.q [popObj acc, popObj ds]).toV = some (Obj.q [popObj (nubSpec acc ds), popObj []]).toV
  | [], acc => by
    rw [keepV, Den_while defs reg hd.while_, bridge_pure hd _ rfl _ _ (pendingF_correct acc []),
      Option.bind_some, isT_toV, holds_tv]
    simp [nubSpec]
  | d :: ds, acc => by
    rw [keepV, Den_while defs reg hd.while_, bridge_pure hd _ rfl _ _ (pendingF_correct acc (d :: ds)),
      Option.bind_some, isT_toV, holds_tv]
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
    rw [bridge_pure hd _ rfl _ _ (keepF_correct acc d ds), Option.bind_some, nubSpec]
    exact keepV_den ds _

/-- The mu answers s with the pending facts appended, each once. -/
theorem addV_den (s ds : List Fact) :
    Den defs reg addV (Obj.q [popObj s, popObj ds]).toV = some (popObj (s ++ nubSpec [] ds)).toV := by
  have hb := hd.base
  rw [addV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [Den_comp defs reg hb.comp, compL, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd (.pair (.const (.q [])) (.sel 2)) rfl _ (.q [popObj [], popObj ds]) (by
      rw [evF_pair, evF_const, evF_sel]; rfl), Option.bind_some, keepV_den hd, Option.bind_some,
    bridge_pure hd (.sel 1) rfl (.q [popObj (nubSpec [] ds), popObj []]) (popObj (nubSpec [] ds))
      (by rw [evF_sel]; rfl),
    bridge_pure hd (.sel 1) rfl (.q [popObj s, popObj ds]) (popObj s) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.map_some, Option.pure_def]
  have hq : V.q #[(popObj s).toV, (popObj (nubSpec [] ds)).toV] =
      (Obj.q [popObj s, popObj (nubSpec [] ds)]).toV := by
    simp [Obj.toV, Obj.toVL]
  rw [hq, bridge_pure hd (.prim "concat") rfl _ (popObj (s ++ nubSpec [] ds)) (by
    rw [evF_prim, show popObj s = Obj.q (s.map Fact.obj) from rfl,
      show popObj (nubSpec [] ds) = Obj.q ((nubSpec [] ds).map Fact.obj) from rfl,
      prim_concat2, ← List.map_append]
    rfl)]

/-- The mu answers a closing round over a population and the derived facts it lacks: the grown population and the
derived facts it lacks. -/
theorem roundV_den (R : List Join.JRule) (s : List Fact) :
    Den defs reg (roundV R) (Obj.q [popObj s, popObj (freshSpec R s)]).toV =
      some (Obj.q [popObj (growSpec R s), popObj (freshSpec R (growSpec R s))]).toV := by
  have hb := hd.base
  rw [roundV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons2 hd.toBaseDefs, addV_den hd, Option.bind_some,
    bridge_pure hd (.sel 2) rfl (.q [popObj s, popObj (freshSpec R s)]) (popObj (freshSpec R s))
      (by rw [evF_sel]; rfl)]
  simp only [Option.map_some]
  have hq : V.q #[(popObj (s ++ nubSpec [] (freshSpec R s))).toV, (popObj (freshSpec R s)).toV] =
      (Obj.q [popObj (growSpec R s), popObj (freshSpec R s)]).toV := by
    simp [Obj.toV, Obj.toVL, growSpec, newSpec]
  rw [hq, Option.bind_some, bridge_pure hd _ (freshQF_noDedup R) _
    (.q [popObj (growSpec R s), popObj (freshSpec R (growSpec R s))]) (by
      rw [evF_pair, show evF (.sel 1) (.q [popObj (growSpec R s), popObj (freshSpec R s)]) =
        some (popObj (growSpec R s)) from rfl, freshQF_correct, freshQ_eq]
      rfl)]

/-- Where k closing rounds close s, closing's rounds, run by the mu over s paired with the derived facts s lacks, answer
the population k rounds leave, paired with the derived facts it lacks, which are none. -/
theorem roundsV_den (R : List Join.JRule) :
    ∀ k s, (newSpec R (closeN R k s)).isEmpty = true →
      Den defs reg (roundsV R) (Obj.q [popObj s, popObj (freshSpec R s)]).toV =
        some (Obj.q [popObj (closeN R k s), popObj (freshSpec R (closeN R k s))]).toV
  | 0, s, h => by
    rw [roundsV, Den_while defs reg hd.while_, bridge_pure hd _ rfl _ _ (pendingF_correct s (freshSpec R s)),
      Option.bind_some, isT_toV, holds_tv]
    simp only [closeN] at h ⊢
    rw [newSpec_isEmpty] at h
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | k + 1, s, h => by
    rw [roundsV, Den_while defs reg hd.while_, bridge_pure hd _ rfl _ _ (pendingF_correct s (freshSpec R s)),
      Option.bind_some, isT_toV, holds_tv]
    by_cases he : (newSpec R s).isEmpty = true
    · simp only [closeN, he, ↓reduceIte] at h ⊢
      rw [newSpec_isEmpty] at he
      simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have hc : closeN R (k + 1) s = closeN R k (growSpec R s) := by simp [closeN, he]
      rw [hc] at h ⊢
      rw [newSpec_isEmpty] at he
      simp only [Bool.not_eq_true] at he
      simp only [he, Bool.not_false, ↓reduceIte]
      rw [roundV_den hd R s, Option.bind_some]
      exact roundsV_den R k (growSpec R s) h

/-- Where k closing rounds close s, the mu answers closing as they do. -/
theorem closeV_den (R : List Join.JRule) (k : Nat) (s : List Fact)
    (h : (newSpec R (closeN R k s)).isEmpty = true) :
    Den defs reg (closeV R) (popObj s).toV = some (popObj (closeN R k s)).toV := by
  have hb := hd.base
  rw [closeV, Den_comp defs reg hb.comp, compL, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ (withFreshF_noDedup R) _ _ (withFreshF_correct R s), Option.bind_some,
    roundsV_den hd R k s h, Option.bind_some,
    bridge_pure hd (.sel 1) rfl _ (popObj (closeN R k s)) (by rw [evF_sel]; rfl)]

end mu

/-! ### Enough rounds -/

theorem derived_bounded (R : List Join.JRule) (P s : List Fact) (h : Sub s (cand R P)) {x : Fact}
    (hx : x ∈ derivedSpec R s) : x ∈ cand R P := by
  obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp hx
  have hv : ∀ y ∈ x.2, y ∈ cvals R P := by
    intro y hy
    rcases Join.derive_vals hd y hy with ⟨g, hg, hyg⟩ | hy
    · exact vals_cand R P (mem_vals.mpr ⟨g, h g hg, hyg⟩)
    · simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨r, hr, by simp only [outVals, List.mem_filterMap]; exact ⟨_, hy, rfl⟩⟩
  obtain ⟨h1, h2⟩ := derive_shape hd
  obtain ⟨ft, vs⟩ := x
  simp only at h1 h2 hv
  subst h1
  exact List.mem_eraseDups.mpr (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨vs, mem_tuples.mpr ⟨h2, hv⟩, rfl⟩⟩))

/-- The candidates s does not hold. -/
def unheld (R : List Join.JRule) (P s : List Fact) : Nat := (cand R P).countP fun f => !decide (f ∈ s)

theorem countP_lt {α : Type} (p q : α → Bool) : ∀ (L : List α), (∀ x ∈ L, p x = true → q x = true) →
    ∀ x ∈ L, q x = true → p x = false → L.countP p < L.countP q
  | [], _, _, hx, _, _ => by cases hx
  | y :: L, hpq, x, hx, hq, hp => by
    rw [List.countP_cons, List.countP_cons]
    have hm := List.countP_mono_left (l := L) (p := p) (q := q) (fun z hz => hpq z (List.mem_cons_of_mem _ hz))
    have hy := hpq y List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hp, hq]; omega
    · have := countP_lt p q L (fun z hz => hpq z (List.mem_cons_of_mem _ hz)) x hx hq hp
      cases hpy : p y <;> cases hqy : q y <;> simp_all <;> omega

theorem sub_growSpec (R : List Join.JRule) (s : List Fact) : Sub s (growSpec R s) := fun _ hx =>
  List.mem_append_left _ hx

/-- As many closing rounds as s leaves candidates unheld close it. -/
theorem close_fuel (R : List Join.JRule) (P : List Fact) :
    ∀ k s, Sub s (cand R P) → unheld R P s ≤ k → (newSpec R (closeN R k s)).isEmpty = true
  | k, s, hs, hk => by
    by_cases he : (newSpec R s).isEmpty = true
    · cases k <;> simp [closeN, he]
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using he)
      obtain ⟨hxd, hxs⟩ := mem_newSpec.mp hx
      have hxc := derived_bounded R P s hs hxd
      have hg : Sub (growSpec R s) (cand R P) := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y hy
        · exact derived_bounded R P s hs (mem_newSpec.mp hy).1
      have hlt : unheld R P (growSpec R s) < unheld R P s :=
        countP_lt _ _ _ (fun z _ hz => by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hz ⊢
          exact fun h => hz (sub_growSpec R s z h)) x hxc
          (by simpa using hxs) (by simp [growSpec, hx])
      match k with
      | 0 => omega
      | k + 1 =>
        simp only [closeN, he, ↓reduceIte, Bool.false_eq_true]
        exact close_fuel R P k (growSpec R s) hg (by omega)

/-- Closing the population: as many rounds as it has candidates, which close it (close_closed). -/
def closeSpec (R : List Join.JRule) (P : List Fact) : List Fact := closeN R (rounds R P) P

theorem close_closed (R : List Join.JRule) (P : List Fact) :
    (newSpec R (closeSpec R P)).isEmpty = true :=
  close_fuel R P _ P (sub_cand R P) (List.countP_le_length)

/-! The compiler closes over a bound on the rounds counted without listing the candidates (`@[csimp]`
closeSpec_eq_closeSpecFast): the population's facts and, for each rule, as many lists of values as its consequent may
hold, where rounds lists each candidate, as many as the values a candidate may hold to the power of each consequent's
arguments; closing for more rounds than closing takes changes nothing (closeN_more). -/

/-- A bound on rounds R P, counted: the population's facts and, for each rule, the lists of values its consequent may
hold. -/
def roundsUB (R : List Join.JRule) (P : List Fact) : Nat :=
  let c := (cvals R P).length
  P.length + (R.map fun r => c ^ r.out.length).sum

theorem length_tuples (vs : List String) : ∀ n, (tuples vs n).length = vs.length ^ n
  | 0 => rfl
  | n + 1 => by
    rw [tuples, List.length_flatMap]
    simp only [List.length_map, length_tuples vs n]
    rw [sum_map_const, Nat.pow_succ, Nat.mul_comm]

theorem length_eraseDups_le {α : Type} [BEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    have hf := List.length_filter_le (fun b => !b == a) as
    have ih := length_eraseDups_le n (as.filter fun b => !b == a) (by simp at h; omega)
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    omega

theorem rounds_le_roundsUB (R : List Join.JRule) (P : List Fact) : rounds R P ≤ roundsUB R P := by
  refine Nat.le_trans (length_eraseDups_le _ _ (Nat.le_refl _)) ?_
  simp [List.length_flatMap, length_tuples, roundsUB]

/-- Closing for more rounds than closing takes changes nothing. -/
theorem closeN_more (R : List Join.JRule) : ∀ (k j : Nat) (s : List Fact),
    (newSpec R (closeN R k s)).isEmpty = true → closeN R (k + j) s = closeN R k s
  | 0, j, s, h => by
    rw [Nat.zero_add]
    cases j with
    | zero => rfl
    | succ j => simp only [closeN] at h ⊢; simp [h]
  | k + 1, j, s, h => by
    rw [Nat.add_right_comm]
    simp only [closeN] at h ⊢
    by_cases he : (newSpec R s).isEmpty = true
    · simp only [he, ↓reduceIte]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact closeN_more R k j _ h

/-- closeSpec, closing for roundsUB rounds. -/
def closeSpecFast (R : List Join.JRule) (P : List Fact) : List Fact := closeN R (roundsUB R P) P

@[csimp] theorem closeSpec_eq_closeSpecFast : @closeSpec = @closeSpecFast := by
  funext R P
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (rounds_le_roundsUB R P)
  simp only [closeSpecFast, hj]
  exact (closeN_more R _ j P (close_closed R P)).symm

/-- Closing adds to P only candidates P lacks, each once: what it adds holds no fact twice and no fact P holds, and is
among the candidates. -/
theorem closeN_adds (R : List Join.JRule) (P : List Fact) : ∀ (k : Nat) (A : List Fact),
    A.Nodup → (∀ x ∈ A, x ∉ P) → Sub (P ++ A) (cand R P) →
      ∃ B, closeN R k (P ++ A) = P ++ B ∧ B.Nodup ∧ (∀ x ∈ B, x ∉ P) ∧ Sub (P ++ B) (cand R P)
  | 0, A, hA, hd, hs => ⟨A, rfl, hA, hd, hs⟩
  | k + 1, A, hA, hd, hs => by
    unfold closeN
    split
    · exact ⟨A, rfl, hA, hd, hs⟩
    · rw [growSpec, List.append_assoc]
      apply closeN_adds R P k
      · refine List.nodup_append.mpr ⟨hA, nodup_newSpec R _, ?_⟩
        intro x hx y hy hxy
        subst hxy
        exact (mem_newSpec.mp hy).2 (List.mem_append_right _ hx)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hd x hx
        · exact fun hp => (mem_newSpec.mp hx).2 (List.mem_append_left _ hp)
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y (List.mem_append_left _ hy)
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y (List.mem_append_right _ hy)
        · exact derived_bounded R P (P ++ A) hs (mem_newSpec.mp hy).1

/-- The closed population holds the population's facts and at most one more for each of Lemma 1's candidates the
population lacks: each fact closing adds is such a candidate, added once. -/
theorem closeSpec_length (R : List Join.JRule) (P : List Fact) :
    (closeSpec R P).length ≤ P.length + ((cand R P).filter fun f => f ∉ P).length := by
  obtain ⟨B, hB, hn, hd, hs⟩ :=
    closeN_adds R P (rounds R P) [] List.nodup_nil (by simp) (by simpa using sub_cand R P)
  have hc : closeSpec R P = P ++ B := by simpa [closeSpec] using hB
  rw [hc, List.length_append]
  exact Nat.add_le_add_left (hn.length_le_of_subset fun x hx =>
    List.mem_filter.mpr ⟨hs x (List.mem_append_right _ hx), by simpa using hd x hx⟩) _

/-- The closed population holds at most the population's facts and one more for each of Lemma 1's candidates, as
many as `rounds` counts. -/
theorem closeSpec_length_rounds (R : List Join.JRule) (P : List Fact) :
    (closeSpec R P).length ≤ P.length + rounds R P :=
  Nat.le_trans (closeSpec_length R P) (Nat.add_le_add_left (List.length_filter_le _ _) _)

/-- The closed population fits every verdict where the population's facts and Lemma 1's candidates over it number
fewer than 2^63 - 1 together and each external uniqueness's join answers fewer rows than that over it. -/
theorem verdictsFit_close (S : CSchema) (P : List Fact)
    (h : P.length + rounds S.rules P < 2 ^ 63 - 1)
    (hx : ∀ x ∈ S.xucs, (Join.derive (closeSpec S.rules P) x).length < 2 ^ 63 - 1) :
    VerdictsFit S (closeSpec S.rules P) :=
  verdictsFit_of_length S _ (Nat.lt_of_le_of_lt (closeSpec_length_rounds S.rules P) h) hx

/-! ### The least model -/

theorem sub_closeN (R : List Join.JRule) : ∀ k s, Sub s (closeN R k s)
  | 0, _ => fun _ h => h
  | k + 1, s => by
    unfold closeN
    split
    · exact fun _ h => h
    · exact fun x h => sub_closeN R k _ x (sub_growSpec R s x h)

/-- Closing only adds facts after the population's. -/
theorem closeN_prefix (R : List Join.JRule) : ∀ (k : Nat) (s : List Fact), ∃ B, closeN R k s = s ++ B
  | 0, s => ⟨[], by simp [closeN]⟩
  | k + 1, s => by
    unfold closeN
    split
    · exact ⟨[], by simp⟩
    · obtain ⟨B, hB⟩ := closeN_prefix R k (growSpec R s)
      exact ⟨newSpec R s ++ B, by rw [hB, growSpec, List.append_assoc]⟩

theorem step_closed {R : List Join.JRule} {C : List Fact} (h : (newSpec R C).isEmpty = true) :
    Sub (stepSpec R C) C := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hx
  · by_cases hn : x ∈ C
    · exact hn
    · have : x ∈ newSpec R C := mem_newSpec.mpr ⟨hx, hn⟩
      rw [List.isEmpty_iff.mp h] at this; cases this

theorem closeN_least (R : List Join.JRule) (P Q : List Fact) (hd : Join.DeniedIn R P Q)
    (hQ : Sub (stepSpec R Q) Q) : ∀ k s, Sub P s → Sub s Q → Sub (closeN R k s) Q
  | 0, _, _, hsQ => hsQ
  | k + 1, s, hPs, hsQ => by
    unfold closeN
    split
    · exact hsQ
    · apply closeN_least R P Q hd hQ k
      · exact fun x h => sub_growSpec R s x (hPs x h)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hsQ x hx
        · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
          exact hQ x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr,
            Join.derive_mono_denied hsQ (fun l hl hn v hv => hPs _ (hd r hr l hl hn v hv)) x hdr⟩))

/-- Every fact closing holds is the start's or a rule's consequent. -/
theorem closeN_heads (R : List Join.JRule) : ∀ k s, ∀ x ∈ closeN R k s, x ∈ s ∨ ∃ r ∈ R, x.1 = r.head
  | 0, _, _, hx => Or.inl hx
  | k + 1, s, x, hx => by
    unfold closeN at hx
    split at hx
    · exact Or.inl hx
    · rcases closeN_heads R k _ x hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl hx
        · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
          exact Or.inr ⟨r, hr, (derive_shape hdr).1⟩
      · exact Or.inr hx

theorem closeN_denied (R : List Join.JRule) (hok : Join.DeniedFixed R) (k : Nat) (P : List Fact) :
    Join.DeniedIn R P (closeN R k P) := by
  intro r hr l hl hn v hv
  rcases closeN_heads R k P _ hv with h | ⟨r', hr', he⟩
  · exact h
  · exact absurd he.symm (hok r hr l hl hn r' hr')

theorem closeN_binOn {B : List String} (R : List Join.JRule) (hR : RulesOn B R) :
    ∀ k s, BinOn B s → BinOn B (closeN R k s)
  | 0, _, h => h
  | k + 1, s, h => by
    unfold closeN
    split
    · exact h
    · apply closeN_binOn R hR k
      intro f hf hb
      rcases List.mem_append.mp hf with hf | hf
      · exact h f hf hb
      · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hf).1
        rw [(derive_shape hdr).2]
        exact hR r hr ((derive_shape hdr).1 ▸ hb)

theorem closeN_posOn {B : List (String × Nat)} (R : List Join.JRule) (hR : RulesPos B R) :
    ∀ k s, PosOn B s → PosOn B (closeN R k s)
  | 0, _, h => h
  | k + 1, s, h => by
    unfold closeN
    split
    · exact h
    · apply closeN_posOn R hR k
      intro f hf p hb
      rcases List.mem_append.mp hf with hf | hf
      · exact h f hf p hb
      · obtain ⟨r, hr, hdr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hf).1
        rw [(derive_shape hdr).2]
        exact hR r hr p ((derive_shape hdr).1 ▸ hb)

/-- Closing holds the population, a round adds nothing to it, and it is below every set above the population that a
round leaves as it is and that holds, of each fact type a rule denies, only the population's facts; where no rule
derives a fact type a rule denies, it is such a set itself, and so the rules' least model above the population. -/
theorem close_least (R : List Join.JRule) (P : List Fact) :
    Sub P (closeSpec R P) ∧ Sub (stepSpec R (closeSpec R P)) (closeSpec R P) ∧
      (∀ Q, Sub P Q → Join.DeniedIn R P Q → Sub (stepSpec R Q) Q → Sub (closeSpec R P) Q) ∧
      (Join.DeniedFixed R → Join.DeniedIn R P (closeSpec R P)) :=
  ⟨sub_closeN R _ P, step_closed (close_closed R P),
    fun Q hPQ hd hQ => closeN_least R P Q hd hQ _ P (fun _ h => h) hPQ,
    fun hok => closeN_denied R hok _ P⟩

/-! ### Closing and the iterate hold the same facts -/

/-- Two populations holding the same facts, in whatever order and however often. -/
def Same (A B : List Fact) : Prop := ∀ x, x ∈ A ↔ x ∈ B

theorem same_refl (A : List Fact) : Same A A := fun _ => Iff.rfl

theorem same_trans {A B C : List Fact} (h1 : Same A B) (h2 : Same B C) : Same A C := fun x => (h1 x).trans (h2 x)

theorem same_symm {A B : List Fact} (h : Same A B) : Same B A := fun x => (h x).symm

/-- A rule derives over a population only by which facts it holds. -/
theorem derive_same {P Q : List Fact} (h : Same P Q) (r : Join.JRule) : Same (Join.derive P r) (Join.derive Q r) :=
  fun x => ⟨fun hx => Join.derive_mono_denied (fun y hy => (h y).mp hy) (fun _ _ _ v hv => (h _).mpr hv) x hx,
    fun hx => Join.derive_mono_denied (fun y hy => (h y).mpr hy) (fun _ _ _ v hv => (h _).mp hv) x hx⟩

theorem stepSpec_same (R : List Join.JRule) {P Q : List Fact} (h : Same P Q) : Same (stepSpec R P) (stepSpec R Q) := by
  intro x
  simp only [stepSpec, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hx | ⟨r, hr, hx⟩)
    · exact Or.inl ((h x).mp hx)
    · exact Or.inr ⟨r, hr, (derive_same h r x).mp hx⟩
  · rintro (hx | ⟨r, hr, hx⟩)
    · exact Or.inl ((h x).mpr hx)
    · exact Or.inr ⟨r, hr, (derive_same h r x).mpr hx⟩

/-- A closing round holds what a round does. -/
theorem grow_step (R : List Join.JRule) (s : List Fact) : Same (growSpec R s) (stepSpec R s) := by
  intro x
  simp only [growSpec, stepSpec, List.mem_append, mem_newSpec, derivedSpec]
  by_cases hx : x ∈ s <;> simp [hx]

theorem iterSpec_same (R : List Join.JRule) {P Q : List Fact} (h : Same P Q) :
    ∀ k, Same (iterSpec R k P) (iterSpec R k Q)
  | 0 => h
  | k + 1 => stepSpec_same R (iterSpec_same R h k)

theorem iterSpec_succ' (R : List Join.JRule) (s : List Fact) : ∀ k, iterSpec R (k + 1) s = iterSpec R k (stepSpec R s)
  | 0 => rfl
  | k + 1 => by
    show stepSpec R (iterSpec R (k + 1) s) = stepSpec R (iterSpec R k (stepSpec R s))
    rw [iterSpec_succ' R s k]

theorem iterSpec_add (R : List Join.JRule) (s : List Fact) (m : Nat) :
    ∀ j, iterSpec R (m + j) s = iterSpec R j (iterSpec R m s)
  | 0 => rfl
  | j + 1 => by
    show stepSpec R (iterSpec R (m + j) s) = stepSpec R (iterSpec R j (iterSpec R m s))
    rw [iterSpec_add R s m j]

theorem step_same_of_closed {R : List Join.JRule} {s : List Fact} (h : (newSpec R s).isEmpty = true) :
    Same (stepSpec R s) s := fun x => ⟨fun hx => step_closed h x hx, fun hx => sub_stepSpec R s x hx⟩

theorem iter_closed {R : List Join.JRule} {s : List Fact} (h : Same (stepSpec R s) s) : ∀ k, Same (iterSpec R k s) s
  | 0 => same_refl s
  | k + 1 => same_trans (stepSpec_same R (iter_closed h k)) h

/-- k closing rounds hold what k rounds do. -/
theorem closeN_iter (R : List Join.JRule) : ∀ k s, Same (closeN R k s) (iterSpec R k s)
  | 0, s => same_refl s
  | k + 1, s => by
    unfold closeN
    split
    · rename_i he
      rw [iterSpec_succ']
      exact same_symm (same_trans (iterSpec_same R (step_same_of_closed he) k)
        (iter_closed (step_same_of_closed he) k))
    · rw [iterSpec_succ']
      exact same_trans (closeN_iter R k _) (iterSpec_same R (grow_step R s) k)

/-- From Lemma 1's bound on, closing and the iterate hold the same facts, whatever the rules deny. -/
theorem close_iter (R : List Join.JRule) (P : List Fact) (n : Nat) (hn : rounds R P ≤ n) :
    Same (closeSpec R P) (iterSpec R n P) := by
  have h1 := closeN_iter R (rounds R P) P
  have hcl : Same (stepSpec R (iterSpec R (rounds R P) P)) (iterSpec R (rounds R P) P) :=
    same_trans (stepSpec_same R (same_symm h1)) (same_trans (step_same_of_closed (close_closed R P)) h1)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [iterSpec_add]
  exact same_trans h1 (same_symm (iter_closed hcl j))

theorem mem_ofType' {P : List Fact} {ft : String} {x : List String} : x ∈ ofType P ft ↔ (ft, x) ∈ P := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨f, ⟨hf, rfl⟩, rfl⟩; exact hf
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem ucSpec_nil (P : List Fact) (ft : String) (ks : List Nat) :
    (ucSpec P ft ks).isEmpty = true ↔ ∀ x, (ft, x) ∈ P → ∀ y, (ft, y) ∈ P →
      (x != y && ks.all fun k => (x[k]?).isSome && x[k]? == y[k]?) = false := by
  simp only [ucSpec, List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_flatMap, List.mem_map, mem_ofType']
  constructor
  · intro h x hx y hy
    simpa using h (x, y) ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    simpa using h x hx y hy

theorem mcSpec_nil (P : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat) :
    (mcSpec P plays ft k).isEmpty = true ↔ ∀ fp ∈ plays, ∀ r, (fp.1, r) ∈ P → ∀ x, r[fp.2]? = some x →
      ∃ m, (ft, m) ∈ P ∧ m[k]? = some x := by
  simp only [mcSpec, List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_flatMap, List.mem_filterMap, mem_ofType',
    Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem]
  constructor
  · intro h fp hfp r hr x hx
    exact h x ⟨fp, hfp, r, hr, hx⟩
  · rintro h x ⟨fp, hfp, r, hr, hx⟩
    exact h fp hfp r hr x hx

/-- Whether a population validates depends only on which facts it holds. -/
theorem validSpec_same (S : CSchema) {A B : List Fact} (h : Same A B) : validSpec S A = validSpec S B := by
  have hu : ∀ u ∈ S.ucs, (ucSpec A u.1 u.2).isEmpty = (ucSpec B u.1 u.2).isEmpty := by
    intro u _
    apply Bool.eq_iff_iff.mpr
    rw [ucSpec_nil, ucSpec_nil]
    exact ⟨fun hA x hx y hy => hA x ((h (u.1, x)).mpr hx) y ((h (u.1, y)).mpr hy),
      fun hB x hx y hy => hB x ((h (u.1, x)).mp hx) y ((h (u.1, y)).mp hy)⟩
  have hm : ∀ m ∈ S.mcs, (mcSpec A m.1 m.2.1 m.2.2).isEmpty = (mcSpec B m.1 m.2.1 m.2.2).isEmpty := by
    intro m _
    apply Bool.eq_iff_iff.mpr
    rw [mcSpec_nil, mcSpec_nil]
    constructor
    · intro hA fp hfp r hr x hx
      obtain ⟨w, hw, hwx⟩ := hA fp hfp r ((h _).mpr hr) x hx
      exact ⟨w, (h _).mp hw, hwx⟩
    · intro hB fp hfp r hr x hx
      obtain ⟨w, hw, hwx⟩ := hB fp hfp r ((h _).mp hr) x hx
      exact ⟨w, (h _).mpr hw, hwx⟩
  have e1 : (S.ucs.all fun u => (ucSpec A u.1 u.2).isEmpty) = S.ucs.all fun u => (ucSpec B u.1 u.2).isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun h' u hu' => (hu u hu') ▸ h' u hu',
      fun h' u hu' => (hu u hu').symm ▸ h' u hu'⟩)
  have e2 : (S.mcs.all fun m => (mcSpec A m.1 m.2.1 m.2.2).isEmpty) =
      S.mcs.all fun m => (mcSpec B m.1 m.2.1 m.2.2).isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun h' m hm' => (hm m hm') ▸ h' m hm',
      fun h' m hm' => (hm m hm').symm ▸ h' m hm'⟩)
  have ht : ∀ q ∈ S.tests,
      (Join.derive (withLits S.lits A) q).isEmpty = (Join.derive (withLits S.lits B) q).isEmpty := by
    intro q _
    have hs := derive_same (P := withLits S.lits A) (Q := withLits S.lits B)
      (fun x => by simp only [mem_withLits, h x]) q
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    exact ⟨fun hA x hx => hA x ((hs x).mpr hx), fun hB x hx => hB x ((hs x).mp hx)⟩
  have e3 : (S.tests.all fun q => (Join.derive (withLits S.lits A) q).isEmpty) =
      S.tests.all fun q => (Join.derive (withLits S.lits B) q).isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun h' q hq => (ht q hq) ▸ h' q hq,
      fun h' q hq => (ht q hq).symm ▸ h' q hq⟩)
  have hx : ∀ x ∈ S.xucs, (ucSpec (Join.derive A x) x.head (xucKs x)).isEmpty =
      (ucSpec (Join.derive B x) x.head (xucKs x)).isEmpty := by
    intro x _
    have hs := derive_same (P := A) (Q := B) h x
    apply Bool.eq_iff_iff.mpr
    rw [ucSpec_nil, ucSpec_nil]
    exact ⟨fun hA r hr r' hr' => hA r ((hs (x.head, r)).mpr hr) r' ((hs (x.head, r')).mpr hr'),
      fun hB r hr r' hr' => hB r ((hs (x.head, r)).mp hr) r' ((hs (x.head, r')).mp hr')⟩
  have e4 : (S.xucs.all fun x => (ucSpec (Join.derive A x) x.head (xucKs x)).isEmpty) =
      S.xucs.all fun x => (ucSpec (Join.derive B x) x.head (xucKs x)).isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun h' x hx' => (hx x hx') ▸ h' x hx',
      fun h' x hx' => (hx x hx').symm ▸ h' x hx'⟩)
  have hs : ∀ s ∈ S.subs, (subViol A s).isEmpty = (subViol B s).isEmpty := by
    intro s _
    have h1 := derive_same (P := A) (Q := B) h s.1
    have h2 := derive_same (P := A) (Q := B) h s.2
    apply Bool.eq_iff_iff.mpr
    rw [subViol_nil, subViol_nil]
    exact ⟨fun hA f hf => (h2 f).mp (hA f ((h1 f).mpr hf)), fun hB f hf => (h2 f).mpr (hB f ((h1 f).mp hf))⟩
  have e5 : (S.subs.all fun s => (subViol A s).isEmpty) = S.subs.all fun s => (subViol B s).isEmpty :=
    Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true]; exact ⟨fun h' s hs' => (hs s hs') ▸ h' s hs',
      fun h' s hs' => (hs s hs').symm ▸ h' s hs'⟩)
  simp only [validSpec, e1, e2, e3, e4, e5]

/-- Closing stops at its first closed population: any two numbers of rounds that close s give the same population. -/
theorem closeN_closed_eq (R : List Join.JRule) : ∀ k m s, (newSpec R (closeN R k s)).isEmpty = true →
    (newSpec R (closeN R m s)).isEmpty = true → closeN R k s = closeN R m s
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, s, hk, _ => by simp only [closeN] at hk ⊢; simp [hk]
  | k + 1, 0, s, _, hm => by simp only [closeN] at hm ⊢; simp [hm]
  | k + 1, m + 1, s, hk, hm => by
    unfold closeN at hk hm ⊢
    split
    · rfl
    · rename_i he
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hk hm ⊢
      exact closeN_closed_eq R k m _ hk hm

/-- Closing is any number of rounds that closes the population: so it may be computed with any such number, the
candidates uncounted. -/
theorem closeSpec_eq (R : List Join.JRule) (P : List Fact) (k : Nat)
    (hk : (newSpec R (closeN R k P)).isEmpty = true) : closeSpec R P = closeN R k P :=
  closeN_closed_eq R _ k P (close_closed R P) hk

/-! ### Strata, closed in order

A stratified schema's rules close stratum by stratum (Core.Strata), each stratum from what the strata below it left,
which it reads as it is: what it adds is facts of the fact types its own rules derive (closeSpec_appends), and no rule
of a lower stratum reads those. So the strata closed in order (stratSpec) are above the population, a model of every
rule (closeStrata_model), and below every model above the population that holds, of each fact type a rule denies, no
fact they lack (stratSpec_least): Lemma 1's stratified least model. They add each fact once, and only Lemma 1's
candidates over the population and the rules (stratSpec_adds). Where no rule derives a fact type a rule denies, the
rules are one stratum and the strata closed in order are closing (stratSpec_fixed). -/

/-- The strata closed in order, each from what the ones before it left. -/
def closeStrata : List (List Join.JRule) → List Fact → List Fact
  | [], P => P
  | Rk :: rest, P => closeStrata rest (closeSpec Rk P)

/-- The rules' strata closed in order. -/
def stratSpec (R : List Join.JRule) (P : List Fact) : List Fact := closeStrata (strata R) P

theorem stratSpec_fixed {R : List Join.JRule} (h : Join.DeniedFixed R) (P : List Fact) :
    stratSpec R P = closeSpec R P := by
  simp only [stratSpec, strata_fixed h, closeStrata]

theorem ofType_append (P Q : List Fact) (ft : String) : ofType (P ++ Q) ft = ofType P ft ++ ofType Q ft := by
  simp [ofType, List.filter_append]

/-- Closing appends to the population only facts it lacks, each of a fact type a rule derives. -/
theorem closeSpec_appends (R : List Join.JRule) (s : List Fact) :
    ∃ B, closeSpec R s = s ++ B ∧ ∀ x ∈ B, x ∉ s ∧ ∃ r ∈ R, x.1 = r.head := by
  obtain ⟨B, hB, _, hd, _⟩ :=
    closeN_adds R s (rounds R s) [] List.nodup_nil (by simp) (by simpa using sub_cand R s)
  have hc : closeSpec R s = s ++ B := by simpa [closeSpec] using hB
  refine ⟨B, hc, fun x hx => ⟨hd x hx, ?_⟩⟩
  have hm : x ∈ closeN R (rounds R s) s := by
    rw [show closeN R (rounds R s) s = closeSpec R s from rfl, hc]; exact List.mem_append_right _ hx
  rcases closeN_heads R _ s x hm with h | h
  · exact absurd h (hd x hx)
  · exact h

/-- Closing leaves the facts of a fact type no rule derives as they were, in order. -/
theorem ofType_closeSpec (R : List Join.JRule) (s : List Fact) {g : String} (hg : ∀ r ∈ R, r.head ≠ g) :
    ofType (closeSpec R s) g = ofType s g := by
  obtain ⟨B, hc, hB⟩ := closeSpec_appends R s
  have hn : ofType B g = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    obtain ⟨_, r, hr, he⟩ := hB _ (mem_ofType.mp hv)
    exact hg r hr he.symm
  rw [hc, ofType_append, hn, List.append_nil]

theorem sub_closeStrata : ∀ (Rs : List (List Join.JRule)) (s : List Fact), Sub s (closeStrata Rs s)
  | [], _ => fun _ h => h
  | Rk :: rest, s => fun x h => sub_closeStrata rest _ x ((close_least Rk s).1 x h)

/-- The strata closed in order leave the facts of a fact type no stratum's rule derives as they were, in order. -/
theorem ofType_closeStrata : ∀ (Rs : List (List Join.JRule)) (s : List Fact) {g : String},
    (∀ Rk ∈ Rs, ∀ r ∈ Rk, r.head ≠ g) → ofType (closeStrata Rs s) g = ofType s g
  | [], _, _, _ => rfl
  | Rk :: rest, s, g, hg => by
    show ofType (closeStrata rest (closeSpec Rk s)) g = _
    rw [ofType_closeStrata rest _ fun Rj hj => hg Rj (List.mem_cons_of_mem _ hj),
      ofType_closeSpec Rk s (hg Rk List.mem_cons_self)]

theorem closeStrata_heads : ∀ (Rs : List (List Join.JRule)) (s : List Fact),
    ∀ x ∈ closeStrata Rs s, x ∈ s ∨ ∃ Rk ∈ Rs, ∃ r ∈ Rk, x.1 = r.head
  | [], _, _, hx => Or.inl hx
  | Rk :: rest, s, x, hx => by
    rcases closeStrata_heads rest _ x hx with hx | ⟨Rj, hj, r, hr, he⟩
    · rcases closeN_heads Rk _ s x hx with hx | ⟨r, hr, he⟩
      · exact Or.inl hx
      · exact Or.inr ⟨Rk, List.mem_cons_self, r, hr, he⟩
    · exact Or.inr ⟨Rj, List.mem_cons_of_mem _ hj, r, hr, he⟩

theorem closeStrata_binOn {B : List String} : ∀ (Rs : List (List Join.JRule)), (∀ Rk ∈ Rs, RulesOn B Rk) →
    ∀ s, BinOn B s → BinOn B (closeStrata Rs s)
  | [], _, _, h => h
  | Rk :: rest, hR, s, h =>
    closeStrata_binOn rest (fun Rj hj => hR Rj (List.mem_cons_of_mem _ hj)) _
      (closeN_binOn Rk (hR Rk List.mem_cons_self) _ s h)

theorem closeStrata_posOn {B : List (String × Nat)} : ∀ (Rs : List (List Join.JRule)), (∀ Rk ∈ Rs, RulesPos B Rk) →
    ∀ s, PosOn B s → PosOn B (closeStrata Rs s)
  | [], _, _, h => h
  | Rk :: rest, hR, s, h =>
    closeStrata_posOn rest (fun Rj hj => hR Rj (List.mem_cons_of_mem _ hj)) _
      (closeN_posOn Rk (hR Rk List.mem_cons_self) _ s h)

/-- Some of the rules, over a population among all the rules' candidates over P, have no candidate outside those. -/
theorem cand_sub {R Rk : List Join.JRule} {P s : List Fact} (hR : ∀ r ∈ Rk, r ∈ R) (hs : Sub s (cand R P)) :
    Sub (cand Rk s) (cand R P) := by
  intro x hx
  simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with hx | ⟨r, hr, vs, hvs, rfl⟩
  · exact hs x hx
  · simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨r, hR r hr, vs, ?_, rfl⟩
    obtain ⟨hl, hv⟩ := mem_tuples.mp hvs
    refine mem_tuples.mpr ⟨hl, fun y hy => ?_⟩
    have hy := hv y hy
    simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hy
    rcases hy with hy | ⟨r', hr', hy⟩
    · obtain ⟨g, hg, hyg⟩ := mem_vals.mp hy
      exact vals_cand R P (mem_vals.mpr ⟨g, hs g hg, hyg⟩)
    · simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨r', hR r' hr', hy⟩

/-- The strata of some of the rules, closed in order from P and facts among the rules' candidates over P, add to P
only candidates P lacks, each once. -/
theorem closeStrata_adds (R : List Join.JRule) (P : List Fact) : ∀ (Rs : List (List Join.JRule)) (A : List Fact),
    (∀ Rk ∈ Rs, ∀ r ∈ Rk, r ∈ R) → A.Nodup → (∀ x ∈ A, x ∉ P) → Sub (P ++ A) (cand R P) →
      ∃ B, closeStrata Rs (P ++ A) = P ++ B ∧ B.Nodup ∧ (∀ x ∈ B, x ∉ P) ∧ Sub (P ++ B) (cand R P)
  | [], A, _, hA, hd, hs => ⟨A, rfl, hA, hd, hs⟩
  | Rk :: rest, A, hR, hA, hd, hs => by
    obtain ⟨B', hB', hn, hd', hs'⟩ := closeN_adds Rk (P ++ A) (rounds Rk (P ++ A)) [] List.nodup_nil (by simp)
      (by simpa using sub_cand Rk (P ++ A))
    have hc : closeSpec Rk (P ++ A) = P ++ (A ++ B') := by
      have : closeSpec Rk (P ++ A) = (P ++ A) ++ B' := by simpa [closeSpec] using hB'
      rw [this, List.append_assoc]
    show ∃ B, closeStrata rest (closeSpec Rk (P ++ A)) = P ++ B ∧ _
    rw [hc]
    refine closeStrata_adds R P rest (A ++ B') (fun Rj hj => hR Rj (List.mem_cons_of_mem _ hj)) ?_ ?_ ?_
    · refine List.nodup_append.mpr ⟨hA, hn, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact hd' x hy (List.mem_append_right _ hx)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx
      · exact fun hp => hd' x hx (List.mem_append_left _ hp)
    · rw [← hc]
      have : Sub (closeSpec Rk (P ++ A)) (cand Rk (P ++ A)) := by
        have h2 : closeSpec Rk (P ++ A) = (P ++ A) ++ B' := by simpa [closeSpec] using hB'
        rw [h2]; simpa using hs'
      exact Sub.trans this (cand_sub (hR Rk List.mem_cons_self) hs)

/-- The strata closed in order add to P only Lemma 1's candidates over P and the rules that P lacks, each once. -/
theorem stratSpec_adds (R : List Join.JRule) (P : List Fact) :
    ∃ B, stratSpec R P = P ++ B ∧ B.Nodup ∧ (∀ x ∈ B, x ∉ P) ∧ Sub (P ++ B) (cand R P) := by
  obtain ⟨B, hB, h1, h2, h3⟩ := closeStrata_adds R P (strata R) []
    (fun Rk hk r hr => mem_strata.mpr ⟨Rk, hk, hr⟩) List.nodup_nil (by simp) (by simpa using sub_cand R P)
  exact ⟨B, by simpa [stratSpec] using hB, h1, h2, h3⟩

theorem stratSpec_cand (R : List Join.JRule) (P : List Fact) : Sub (stratSpec R P) (cand R P) := by
  obtain ⟨B, hB, _, _, hs⟩ := stratSpec_adds R P
  rw [hB]; exact hs

/-- The stratified model holds the population's facts and at most one more for each of Lemma 1's candidates the
population lacks. -/
theorem stratSpec_length (R : List Join.JRule) (P : List Fact) :
    (stratSpec R P).length ≤ P.length + ((cand R P).filter fun f => f ∉ P).length := by
  obtain ⟨B, hB, hn, hd, hs⟩ := stratSpec_adds R P
  rw [hB, List.length_append]
  exact Nat.add_le_add_left (hn.length_le_of_subset fun x hx =>
    List.mem_filter.mpr ⟨hs x (List.mem_append_right _ hx), by simpa using hd x hx⟩) _

theorem stratSpec_length_rounds (R : List Join.JRule) (P : List Fact) :
    (stratSpec R P).length ≤ P.length + rounds R P :=
  Nat.le_trans (stratSpec_length R P) (Nat.add_le_add_left (List.length_filter_le _ _) _)

/-- The stratified model fits every verdict where the population's facts and Lemma 1's candidates over it number fewer
than 2^63 - 1 together and each external uniqueness's join answers fewer rows than that over it. -/
theorem verdictsFit_strat (S : CSchema) (P : List Fact)
    (h : P.length + rounds S.rules P < 2 ^ 63 - 1)
    (hx : ∀ x ∈ S.xucs, (Join.derive (stratSpec S.rules P) x).length < 2 ^ 63 - 1) :
    VerdictsFit S (stratSpec S.rules P) :=
  verdictsFit_of_length S _ (Nat.lt_of_le_of_lt (stratSpec_length_rounds S.rules P) h) hx

theorem sub_stratSpec (R : List Join.JRule) (P : List Fact) : Sub P (stratSpec R P) := sub_closeStrata _ P

theorem stratSpec_heads (R : List Join.JRule) (P : List Fact) :
    ∀ x ∈ stratSpec R P, x ∈ P ∨ ∃ r ∈ R, x.1 = r.head := by
  intro x hx
  rcases closeStrata_heads _ P x hx with hx | ⟨Rk, hk, r, hr, he⟩
  · exact Or.inl hx
  · exact Or.inr ⟨r, mem_strata.mpr ⟨Rk, hk, hr⟩, he⟩

/-- The stratified model leaves the facts of a fact type no rule derives as they were, in order. -/
theorem ofType_stratSpec (R : List Join.JRule) (P : List Fact) {g : String} (hg : ∀ r ∈ R, r.head ≠ g) :
    ofType (stratSpec R P) g = ofType P g :=
  ofType_closeStrata _ P fun _ hk r hr => hg r (mem_strata.mpr ⟨_, hk, hr⟩)

theorem stratSpec_binOn {B : List String} (R : List Join.JRule) (hR : RulesOn B R) (P : List Fact)
    (h : BinOn B P) : BinOn B (stratSpec R P) :=
  closeStrata_binOn _ (fun _ hk r hr => hR r (mem_strata.mpr ⟨_, hk, hr⟩)) P h

theorem stratSpec_posOn {B : List (String × Nat)} (R : List Join.JRule) (hR : RulesPos B R) (P : List Fact)
    (h : PosOn B P) : PosOn B (stratSpec R P) :=
  closeStrata_posOn _ (fun _ hk r hr => hR r (mem_strata.mpr ⟨_, hk, hr⟩)) P h

/-- Strata in order closed from s are a model of each stratum's rules: a stratum's rules read what it left, which the
strata above it leave as it is. -/
theorem closeStrata_model : ∀ (Rs : List (List Join.JRule)) (s : List Fact), StrataOK Rs →
    ∀ Rk ∈ Rs, ∀ r ∈ Rk, Sub (Join.derive (closeStrata Rs s) r) (closeStrata Rs s)
  | [], _, _, _, hk, _, _ => by cases hk
  | Rk :: rest, s, ⟨hread, _, hok⟩, Rj, hj, r, hr => by
    show Sub (Join.derive (closeStrata rest (closeSpec Rk s)) r) (closeStrata rest (closeSpec Rk s))
    rcases List.mem_cons.mp hj with rfl | hj
    · have hc : Join.derive (closeStrata rest (closeSpec Rj s)) r = Join.derive (closeSpec Rj s) r :=
        Join.derive_congr fun l hl => ofType_closeStrata rest _ fun Ri hi r' hr' => hread r hr l hl Ri hi r' hr'
      rw [hc]
      intro x hx
      exact sub_closeStrata rest _ x ((close_least Rj s).2.1 x (mem_stepSpec.mpr (Or.inr ⟨r, hr, hx⟩)))
    · exact closeStrata_model rest _ hok Rj hj r hr

/-- Strata in order closed from s lie below every set above s that each stratum's round leaves as it is and that
holds, of each fact type a stratum's rule denies, no fact they lack: each stratum reads its denied facts from what the
strata below it left, which is what the strata closed in order hold of them. -/
theorem closeStrata_least : ∀ (Rs : List (List Join.JRule)) (s Q : List Fact), StrataOK Rs → Sub s Q →
    (∀ Rk ∈ Rs, ∀ r ∈ Rk, ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ closeStrata Rs s) →
    (∀ Rk ∈ Rs, Sub (stepSpec Rk Q) Q) → Sub (closeStrata Rs s) Q
  | [], _, _, _, hsQ, _, _ => hsQ
  | Rk :: rest, s, Q, ⟨hread, hfix, hok⟩, hsQ, hd, hQ => by
    show Sub (closeStrata rest (closeSpec Rk s)) Q
    refine closeStrata_least rest _ Q hok ?_ (fun Rj hj => hd Rj (List.mem_cons_of_mem _ hj))
      (fun Rj hj => hQ Rj (List.mem_cons_of_mem _ hj))
    refine (close_least Rk s).2.2.1 Q hsQ ?_ (hQ Rk List.mem_cons_self)
    intro r hr l hl hn v hv
    have h1 : v ∈ ofType (closeStrata rest (closeSpec Rk s)) l.ft :=
      mem_ofType.mpr (hd Rk List.mem_cons_self r hr l hl hn v hv)
    rw [ofType_closeStrata rest _ fun Ri hi r' hr' => hread r hr l hl Ri hi r' hr',
      ofType_closeSpec Rk s fun r' hr' => hfix r hr l hl hn r' hr'] at h1
    exact mem_ofType.mp h1

/-- Lemma 1, stratified: the strata of stratified rules closed in order from P hold P, are a model of the rules, and
lie below every model above P that holds, of each fact type a rule denies, no fact they lack: the least such, since
they are one themselves. -/
theorem stratSpec_least {R : List Join.JRule} (hs : Stratified R) (P : List Fact) :
    Sub P (stratSpec R P) ∧ Sub (stepSpec R (stratSpec R P)) (stratSpec R P) ∧
      ∀ Q, Sub P Q → Join.DeniedIn R (stratSpec R P) Q → Sub (stepSpec R Q) Q → Sub (stratSpec R P) Q := by
  have hok := strata_ok hs
  refine ⟨sub_stratSpec R P, fun x hx => ?_, fun Q hPQ hd hQ => ?_⟩
  · rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hdr⟩
    · exact hx
    · obtain ⟨Rk, hk, hrk⟩ := mem_strata.mp hr
      exact closeStrata_model _ P hok Rk hk r hrk x hdr
  · refine closeStrata_least _ P Q hok hPQ (fun Rk hk r hr => hd r (mem_strata.mpr ⟨Rk, hk, hr⟩)) ?_
    intro Rk hk x hx
    rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hdr⟩
    · exact hx
    · exact hQ x (mem_stepSpec.mpr (Or.inr ⟨r, mem_strata.mpr ⟨Rk, hk, hr⟩, hdr⟩))

/-! ### Create, closing -/

/-- The commit over ⟨derived population, population⟩: the first and T where it validates, else the second and F. -/
def commitF (S : CSchema) : Form :=
  .cond (.comp (validF S) (.sel 1)) (.pair (.sel 1) (.const T)) (.pair (.sel 2) (.const F))

/-- The population and the input as one population. -/
def joinF : Form := .comp (.prim "concat") (.pair (.sel 1) (.sel 2))

/-- The fact types a machine's step writes: State Machine is currently in Status (instances.md), derived from the event
stream by the step's fold, which no join states, and stored where the step moves a machine, beside the Event and the
Transition it caused. The rule over it seeds the leaf initial of a machine no Event moved, so a closure keeps what the
step stored beside what the rule derives, as lambda's does (derive:step_heads). -/
def stepHeads : List String := ["StateMachineIsCurrentlyInStatus"]

/-- The fact types the rules R derive anew: each a rule derives, but one a machine's step writes. -/
def fullHeads (R : List Join.JRule) : List String := (ruleHeads R).filter fun h => !stepHeads.contains h

/-- The entered facts of a population: those of a fact type no rule derives, and those of one a machine's step writes
(stepHeads). Every other fact type a rule derives is derived anew from them, its facts exactly its rules' rows over the
entered ones: storing them decides when its derivation runs, never what it answers (Halpin), so a fact a write's denial
or a retraction falsifies is not kept. A fact type declared asserted and derived, as a semi-derived one is, is derived
anew as well, so what was entered of it is not among them: keeping it needs a record of which of its stored facts were
entered, which a population does not carry. -/
def entered (R : List Join.JRule) (P : List Fact) : List Fact := P.filter fun f => !(fullHeads R).contains f.1

/-- The entered facts, as a form over a population. -/
def enteredF (R : List Join.JRule) : Form :=
  .filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1) (.const (.q ((fullHeads R).map .a))))))

/-- The entered facts of the population and the input as one population. -/
def inF (R : List Join.JRule) : Form := .comp (enteredF R) joinF

/-- The strata's closings composed in order: one stratum's closing alone where there is one. -/
def closeStrataV : List (List Join.JRule) → V
  | [] => .s "id"
  | [Rk] => closeV Rk
  | Rk :: Rj :: rest => form "COMP" [closeStrataV (Rj :: rest), closeV Rk]

/-! ### Aggregates in the strata

An aggregate stands among the levels as a rule whose every leg is denied (Agg.ARule.stand, CSchema.lv), so its head
stands above every fact type it reads, and a rule or aggregate that reads its head stands with it or above. Each stratum
first adds its aggregates' facts, each read from what the strata below it closed (aggStep), and then closes its rules
(closeStrataA), so an aggregate folds groups no later stratum changes (strataA_ok). Where the schema has no aggregate,
these are its rules' strata closed in order (modelSpec_nil), and the forms are theirs (closeStrataAV_nil). -/

/-- The strata of a schema's rules and aggregates, at the levels CSchema.lv gives them: at each level from 0 to the
highest, the rules and the aggregates that derive a fact type of that level, in their order. -/
def strataA (S : CSchema) : List (List Join.JRule × List Agg.ARule) :=
  let m := levels S.lv
  (List.range (maxL ((ruleHeads S.lv).map (lvOf m)) + 1)).map fun k =>
    (S.rules.filter fun r => lvOf m r.head == k, S.aggs.filter fun a => lvOf m a.head == k)

/-- strataA, with each rule's and each aggregate's level read once. -/
def strataAFast (S : CSchema) : List (List Join.JRule × List Agg.ARule) :=
  let m := levels S.lv
  let rl := S.rules.map fun r => (r, lvOf m r.head)
  let al := S.aggs.map fun a => (a, lvOf m a.head)
  (List.range (maxL ((ruleHeads S.lv).map (lvOf m)) + 1)).map fun k =>
    ((rl.filter fun p => p.2 == k).map (·.1), (al.filter fun p => p.2 == k).map (·.1))

@[csimp] theorem strataA_eq_strataAFast : @strataA = @strataAFast := by
  funext S
  simp only [strataA, strataAFast, List.filter_map, List.map_map, Function.comp_def, List.map_id']

/-- A population with the facts its aggregates derive over it. -/
def aggStep (A : List Agg.ARule) (P : List Fact) : List Fact := P ++ A.flatMap (·.derive P)

/-- The strata closed in order, each adding its aggregates' facts over what the strata before it left, and then closing
its rules. -/
def closeStrataA : List (List Join.JRule × List Agg.ARule) → List Fact → List Fact
  | [], P => P
  | (Rk, Ak) :: rest, P => closeStrataA rest (closeSpec Rk (aggStep Ak P))

/-- Whether each aggregate's fold answers on each group of the population its stratum reads. -/
def answersA : List (List Join.JRule × List Agg.ARule) → List Fact → Bool
  | [], _ => true
  | (Rk, Ak) :: rest, P => Ak.all (·.answers P) && answersA rest (closeSpec Rk (aggStep Ak P))

/-- The schema's model over a population: its strata, with their aggregates, closed in order. -/
def modelSpec (S : CSchema) (P : List Fact) : List Fact := closeStrataA (strataA S) P

/-- Whether each of the schema's aggregates answers on each group of the population its stratum reads, from P. -/
def answersSpec (S : CSchema) (P : List Fact) : Bool := answersA (strataA S) P

/-- The fact types an aggregate stratum's aggregates read, each once. -/
def aggTypes (A : List Agg.ARule) : List String := uniqS (A.flatMap fun a => legTypes a.jr)

/-- An aggregate stratum's step as a form: the population and each aggregate's facts over it, concatenated. The
population is sliced once by the fact types the aggregates read (slicesF), and each aggregate reads the facts of the
fact types its join reads (subPopF), rather than each scanning the population once for each of its legs. -/
def aggStepF (A : List Agg.ARule) : Form :=
  .comp (.prim "concat") (.comp (listF (.sel 1 :: A.map fun a => .comp (Agg.aggF a)
    (.comp (subPopF (aggTypes A) a.jr) (.sel 2)))) (.pair (.prim "id") (slicesF (aggTypes A))))

/-- A stratum as lambda: its aggregates' step, where it has an aggregate, and then its rules closed by WHILE. -/
def stratAV (p : List Join.JRule × List Agg.ARule) : V :=
  if p.2.isEmpty then closeV p.1 else form "COMP" [closeV p.1, (aggStepF p.2).toV]

/-- The strata composed in order: one stratum alone where there is one. -/
def closeStrataAV : List (List Join.JRule × List Agg.ARule) → V
  | [] => .s "id"
  | [p] => stratAV p
  | p :: q :: rest => form "COMP" [closeStrataAV (q :: rest), stratAV p]

/-- create over ⟨population, input⟩, closing: the entered facts of the population with the input, closed stratum by
stratum, each stratum's aggregates first and then its rules by lambda's WHILE, then the commit. -/
def createWV (S : CSchema) : V :=
  form "COMP" [(commitF S).toV,
    form "CONS" [form "COMP" [closeStrataAV (strataA S), (inF S.lv).toV], (Form.sel 1).toV]]

/-- A value as lambda's notation writes it: an atom A, a number N, a sequence S, the empty sequence PHI. -/
partial def vLambda : V → String
  | .s s => s!"A({quote s})"
  | .n k => s!"N({k})"
  | .q xs => if xs.isEmpty then "PHI()" else "S(" ++ ", ".intercalate (xs.toList.map vLambda) ++ ")"

/-- createWV as lambda: written from the value itself, so the text is the object createW_mu is about. -/
def createWLambda (S : CSchema) : String := vLambda (createWV S)

/-- What it answers: the stratified model of the entered facts of the population and the input, and T, where it
validates, else the population as it was and F. -/
def createWSpec (S : CSchema) (P I : List Fact) : Obj :=
  let C := modelSpec S (entered S.lv (P ++ I))
  if validSpec S C then .q [popObj C, T] else .q [popObj P, F]

theorem strataA_nil {S : CSchema} (h : S.aggs = []) : strataA S = (strata S.rules).map fun Rk => (Rk, []) := by
  simp only [strataA, strata, topLv, CSchema.lv_nil h, h, List.filter_nil, List.map_map]
  rfl

theorem aggStep_nil (P : List Fact) : aggStep [] P = P := by simp [aggStep]

theorem closeStrataA_nil : ∀ (Rs : List (List Join.JRule)) (P : List Fact),
    closeStrataA (Rs.map fun Rk => (Rk, [])) P = closeStrata Rs P
  | [], _ => rfl
  | Rk :: rest, P => by
    show closeStrataA _ (closeSpec Rk (aggStep [] P)) = closeStrata rest (closeSpec Rk P)
    rw [aggStep_nil]
    exact closeStrataA_nil rest _

theorem answersA_nil : ∀ (Rs : List (List Join.JRule)) (P : List Fact), answersA (Rs.map fun Rk => (Rk, [])) P = true
  | [], _ => rfl
  | Rk :: rest, P => by
    show ([] : List Agg.ARule).all _ && answersA _ _ = true
    exact answersA_nil rest _

/-- With no aggregate, the model is the rules' strata closed in order. -/
theorem modelSpec_nil {S : CSchema} (h : S.aggs = []) (P : List Fact) : modelSpec S P = stratSpec S.rules P := by
  rw [modelSpec, strataA_nil h, closeStrataA_nil]
  rfl

theorem answersSpec_nil {S : CSchema} (h : S.aggs = []) (P : List Fact) : answersSpec S P = true := by
  rw [answersSpec, strataA_nil h, answersA_nil]

/-- With no aggregate, the strata as lambda are the rules' strata as lambda. -/
theorem closeStrataAV_nil : ∀ Rs : List (List Join.JRule), closeStrataAV (Rs.map fun Rk => (Rk, [])) = closeStrataV Rs
  | [] => rfl
  | [Rk] => by simp [closeStrataAV, stratAV, closeStrataV]
  | Rk :: Rj :: rest => by
    have h := closeStrataAV_nil (Rj :: rest)
    simp only [List.map_cons] at h ⊢
    rw [closeStrataAV, h, closeStrataV]
    simp [stratAV]

/-- With no aggregate, create as lambda is the rules' strata closed in order: the same text. -/
theorem createWV_nil {S : CSchema} (h : S.aggs = []) :
    createWV S = form "COMP" [(commitF S).toV,
      form "CONS" [form "COMP" [closeStrataV (strata S.rules), (inF S.rules).toV], (Form.sel 1).toV]] := by
  rw [createWV, strataA_nil h, closeStrataAV_nil, CSchema.lv_nil h]

theorem mem_strataA {S : CSchema} {p : List Join.JRule × List Agg.ARule} (hp : p ∈ strataA S) :
    (∀ r ∈ p.1, r ∈ S.rules) ∧ ∀ a ∈ p.2, a ∈ S.aggs := by
  simp only [strataA, List.mem_map] at hp
  obtain ⟨k, _, rfl⟩ := hp
  exact ⟨fun r hr => (List.mem_filter.mp hr).1, fun a ha => (List.mem_filter.mp ha).1⟩

theorem rule_lv {S : CSchema} {r : Join.JRule} (hr : r ∈ S.rules) : r ∈ S.lv := List.mem_append_left _ hr

theorem stand_lv {S : CSchema} {a : Agg.ARule} (ha : a ∈ S.aggs) : a.stand ∈ S.lv :=
  List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem head_lv {S : CSchema} {g : String} :
    g ∈ ruleHeads S.lv ↔ (∃ r ∈ S.rules, r.head = g) ∨ ∃ a ∈ S.aggs, a.head = g := by
  simp only [ruleHeads, CSchema.lv, List.map_append, List.mem_append, List.mem_map, List.map_map, Function.comp_def]
  rfl

/-- Every rule and every aggregate stands in a stratum. -/
theorem rule_mem_strataA {S : CSchema} {r : Join.JRule} (hr : r ∈ S.rules) : ∃ p ∈ strataA S, r ∈ p.1 := by
  refine ⟨_, List.mem_map.mpr ⟨lvOf (levels S.lv) r.head, List.mem_range.mpr (Nat.lt_succ_of_le (le_maxL
    (List.mem_map.mpr ⟨r.head, head_lv.mpr (Or.inl ⟨r, hr, rfl⟩), rfl⟩))), rfl⟩, ?_⟩
  exact List.mem_filter.mpr ⟨hr, by simp⟩

theorem agg_mem_strataA {S : CSchema} {a : Agg.ARule} (ha : a ∈ S.aggs) : ∃ p ∈ strataA S, a ∈ p.2 := by
  refine ⟨_, List.mem_map.mpr ⟨lvOf (levels S.lv) a.head, List.mem_range.mpr (Nat.lt_succ_of_le (le_maxL
    (List.mem_map.mpr ⟨a.head, head_lv.mpr (Or.inr ⟨a, ha, rfl⟩), rfl⟩))), rfl⟩, ?_⟩
  exact List.mem_filter.mpr ⟨ha, by simp⟩

/-- The strata with their aggregates, closed in order, append to the population only facts of a fact type a rule or
an aggregate of theirs derives. -/
theorem closeStrataA_appends : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (s : List Fact),
    ∃ B, closeStrataA ps s = s ++ B ∧ ∀ x ∈ B, ∃ p ∈ ps, (∃ r ∈ p.1, x.1 = r.head) ∨ ∃ a ∈ p.2, x.1 = a.head
  | [], s => ⟨[], by simp [closeStrataA], by simp⟩
  | (Rk, Ak) :: rest, s => by
    obtain ⟨B1, hc, hB1⟩ := closeSpec_appends Rk (aggStep Ak s)
    obtain ⟨B2, hc2, hB2⟩ := closeStrataA_appends rest (closeSpec Rk (aggStep Ak s))
    refine ⟨Ak.flatMap (·.derive s) ++ B1 ++ B2, ?_, ?_⟩
    · show closeStrataA rest (closeSpec Rk (aggStep Ak s)) = _
      rw [hc2, hc, aggStep]
      simp only [List.append_assoc]
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
        exact ⟨(Rk, Ak), List.mem_cons_self, Or.inr ⟨a, ha, Agg.derive_head hx⟩⟩
      · obtain ⟨_, r, hr, he⟩ := hB1 x hx
        exact ⟨(Rk, Ak), List.mem_cons_self, Or.inl ⟨r, hr, he⟩⟩
      · obtain ⟨p, hp, h⟩ := hB2 x hx
        exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

/-- The model appends to the population only facts of a fact type a rule or an aggregate derives. -/
theorem modelSpec_appends (S : CSchema) (s : List Fact) :
    ∃ B, modelSpec S s = s ++ B ∧ ∀ x ∈ B, ∃ r ∈ S.lv, x.1 = r.head := by
  obtain ⟨B, hc, hB⟩ := closeStrataA_appends (strataA S) s
  refine ⟨B, hc, fun x hx => ?_⟩
  obtain ⟨p, hp, (⟨r, hr, he⟩ | ⟨a, ha, he⟩)⟩ := hB x hx
  · exact ⟨r, rule_lv ((mem_strataA hp).1 r hr), he⟩
  · exact ⟨a.stand, stand_lv ((mem_strataA hp).2 a ha), he⟩

theorem sub_modelSpec (S : CSchema) (s : List Fact) : Sub s (modelSpec S s) := by
  obtain ⟨B, hc, _⟩ := modelSpec_appends S s
  rw [hc]
  exact fun x hx => List.mem_append_left _ hx

/-- The model holds, of a fact type no rule or aggregate derives, the population's facts, in order. -/
theorem ofType_modelSpec (S : CSchema) (s : List Fact) {g : String} (hg : ∀ r ∈ S.lv, r.head ≠ g) :
    ofType (modelSpec S s) g = ofType s g := by
  obtain ⟨B, hc, hB⟩ := modelSpec_appends S s
  have hn : ofType B g = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    obtain ⟨r, hr, he⟩ := hB _ (mem_ofType.mp hv)
    exact hg r hr he.symm
  rw [hc, ofType_append, hn, List.append_nil]

theorem aggStep_binOn {B : List String} {A : List Agg.ARule} (hA : AggsOn B A) {P : List Fact} (h : BinOn B P) :
    BinOn B (aggStep A P) := by
  intro f hf hb
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf hb
  · obtain ⟨a, ha, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨he, hl⟩ := Agg.derive_arity a P (hA a ha).1 f hf
    rw [hl, (hA a ha).2 (he ▸ hb)]

theorem closeStrataA_binOn {B : List String} : ∀ (ps : List (List Join.JRule × List Agg.ARule)),
    (∀ p ∈ ps, RulesOn B p.1 ∧ AggsOn B p.2) → ∀ s, BinOn B s → BinOn B (closeStrataA ps s)
  | [], _, _, h => h
  | (Rk, _) :: rest, hp, _, h =>
    closeStrataA_binOn rest (fun p hq => hp p (List.mem_cons_of_mem _ hq)) _
      (closeN_binOn Rk (hp _ List.mem_cons_self).1 _ _ (aggStep_binOn (hp _ List.mem_cons_self).2 h))

/-- Where every rule and aggregate that derives facts of a fact type of B derives pairs, the model of a population
whose facts of those fact types are pairs holds only pairs of them. -/
theorem modelSpec_binOn {B : List String} {S : CSchema} (hR : RulesOn B S.rules) (hA : AggsOn B S.aggs) (s : List Fact)
    (h : BinOn B s) : BinOn B (modelSpec S s) :=
  closeStrataA_binOn _ (fun _ hp => ⟨fun r hr => hR r ((mem_strataA hp).1 r hr),
    fun a ha => hA a ((mem_strataA hp).2 a ha)⟩) s h

theorem aggStep_posOn {B : List (String × Nat)} {A : List Agg.ARule} (hA : AggsPos B A) {P : List Fact}
    (h : PosOn B P) : PosOn B (aggStep A P) := by
  intro f hf p hb
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf p hb
  · obtain ⟨a, ha, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨he, hl⟩ := Agg.derive_arity a P (hA a ha).1 f hf
    rw [hl]
    exact (hA a ha).2 p (he ▸ hb)

theorem closeStrataA_posOn {B : List (String × Nat)} : ∀ (ps : List (List Join.JRule × List Agg.ARule)),
    (∀ p ∈ ps, RulesPos B p.1 ∧ AggsPos B p.2) → ∀ s, PosOn B s → PosOn B (closeStrataA ps s)
  | [], _, _, h => h
  | (Rk, _) :: rest, hp, _, h =>
    closeStrataA_posOn rest (fun p hq => hp p (List.mem_cons_of_mem _ hq)) _
      (closeN_posOn Rk (hp _ List.mem_cons_self).1 _ _ (aggStep_posOn (hp _ List.mem_cons_self).2 h))

/-- Where every rule and aggregate that derives facts of a fact type with a position in B derives a value there, the
model of a population whose facts hold a value at each such position holds one at each. -/
theorem modelSpec_posOn {B : List (String × Nat)} {S : CSchema} (hR : RulesPos B S.rules) (hA : AggsPos B S.aggs)
    (s : List Fact) (h : PosOn B s) : PosOn B (modelSpec S s) :=
  closeStrataA_posOn _ (fun _ hp => ⟨fun r hr => hR r ((mem_strataA hp).1 r hr),
    fun a ha => hA a ((mem_strataA hp).2 a ha)⟩) s h

/-- Strata in order, with their aggregates: no rule or aggregate of a stratum reads a fact type a later stratum's rule
or aggregate derives; no aggregate reads one its own stratum's rules or aggregates derive, so it folds what the strata
below it closed, which no later stratum changes; and no rule denies one its own stratum's rules or aggregates derive. -/
def StrataAOK : List (List Join.JRule × List Agg.ARule) → Prop
  | [] => True
  | (Rk, Ak) :: rest =>
    (∀ l ∈ Rk.flatMap (·.legs) ++ Ak.flatMap (·.jr.legs), ∀ p ∈ rest,
      (∀ r ∈ p.1, r.head ≠ l.ft) ∧ ∀ a ∈ p.2, a.head ≠ l.ft) ∧
    (∀ a ∈ Ak, ∀ l ∈ a.jr.legs, (∀ r ∈ Rk, r.head ≠ l.ft) ∧ ∀ a' ∈ Ak, a'.head ≠ l.ft) ∧
    (∀ r ∈ Rk, ∀ l ∈ r.legs, l.neg = true → (∀ r' ∈ Rk, r'.head ≠ l.ft) ∧ ∀ a ∈ Ak, a.head ≠ l.ft) ∧
    StrataAOK rest

theorem strataA_ok_map {S : CSchema} (hs : Stratified S.lv) : ∀ ks : List Nat, ks.Pairwise (· < ·) →
    StrataAOK (ks.map fun k => (S.rules.filter fun r => lvOf (levels S.lv) r.head == k,
      S.aggs.filter fun a => lvOf (levels S.lv) a.head == k))
  | [], _ => trivial
  | k :: ks, hp => by
    obtain ⟨hlt, hp⟩ := List.pairwise_cons.mp hp
    have hrh : ∀ r ∈ S.rules, r.head ∈ ruleHeads S.lv := fun r hr => head_lv.mpr (Or.inl ⟨r, hr, rfl⟩)
    have hah : ∀ a ∈ S.aggs, a.head ∈ ruleHeads S.lv := fun a ha => head_lv.mpr (Or.inr ⟨a, ha, rfl⟩)
    -- what a rule's leg asks of its level, and an aggregate's
    have hrl : ∀ r ∈ S.rules, ∀ l ∈ r.legs, l.ft ∈ ruleHeads S.lv →
        lvOf (levels S.lv) l.ft + (if l.neg then 1 else 0) ≤ lvOf (levels S.lv) r.head := fun r hr l hl hm => by
      have := hs r (rule_lv hr) l hl
      rwa [legLv_of_mem hm] at this
    have hal : ∀ a ∈ S.aggs, ∀ l ∈ a.jr.legs, l.ft ∈ ruleHeads S.lv →
        lvOf (levels S.lv) l.ft + 1 ≤ lvOf (levels S.lv) a.head := fun a ha l hl hm => by
      have := hs a.stand (stand_lv ha) { l with neg := true } (List.mem_map.mpr ⟨l, hl, rfl⟩)
      rw [legLv_of_mem (l := { l with neg := true }) hm] at this
      simpa [Agg.ARule.stand] using this
    -- a fact type read at level k derives from no level above k, nor from k where the leg is denied or an aggregate's
    have hread : ∀ l ∈ (S.rules.filter fun r => lvOf (levels S.lv) r.head == k).flatMap (·.legs) ++
        (S.aggs.filter fun a => lvOf (levels S.lv) a.head == k).flatMap (·.jr.legs),
        l.ft ∈ ruleHeads S.lv → lvOf (levels S.lv) l.ft ≤ k := by
      intro l hl hm
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hl
        obtain ⟨hr, hk⟩ := List.mem_filter.mp hr
        simp only [beq_iff_eq] at hk
        have := hrl r hr l hl hm
        omega
      · obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp hl
        obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
        simp only [beq_iff_eq] at hk
        have := hal a ha l hl hm
        omega
    refine ⟨?_, ?_, ?_, strataA_ok_map hs ks hp⟩
    · intro l hl p hp'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
      have hkj := hlt j hj
      refine ⟨fun r hr he => ?_, fun a ha he => ?_⟩
      · obtain ⟨hr, hrj⟩ := List.mem_filter.mp hr
        simp only [beq_iff_eq] at hrj
        have := hread l hl (he ▸ hrh r hr)
        rw [← he] at this
        omega
      · obtain ⟨ha, haj⟩ := List.mem_filter.mp ha
        simp only [beq_iff_eq] at haj
        have := hread l hl (he ▸ hah a ha)
        rw [← he] at this
        omega
    · intro a ha l hl
      obtain ⟨ha, hak⟩ := List.mem_filter.mp ha
      simp only [beq_iff_eq] at hak
      refine ⟨fun r hr he => ?_, fun a' ha' he => ?_⟩
      · obtain ⟨hr, hrk⟩ := List.mem_filter.mp hr
        simp only [beq_iff_eq] at hrk
        have := hal a ha l hl (he ▸ hrh r hr)
        rw [← he] at this
        omega
      · obtain ⟨ha', hak'⟩ := List.mem_filter.mp ha'
        simp only [beq_iff_eq] at hak'
        have := hal a ha l hl (he ▸ hah a' ha')
        rw [← he] at this
        omega
    · intro r hr l hl hn
      obtain ⟨hr, hrk⟩ := List.mem_filter.mp hr
      simp only [beq_iff_eq] at hrk
      refine ⟨fun r' hr' he => ?_, fun a ha he => ?_⟩
      · obtain ⟨hr', hrk'⟩ := List.mem_filter.mp hr'
        simp only [beq_iff_eq] at hrk'
        have := hrl r hr l hl (he ▸ hrh r' hr')
        rw [← he, hn] at this
        simp only [↓reduceIte] at this
        omega
      · obtain ⟨ha, hak⟩ := List.mem_filter.mp ha
        simp only [beq_iff_eq] at hak
        have := hrl r hr l hl (he ▸ hah a ha)
        rw [← he, hn] at this
        simp only [↓reduceIte] at this
        omega

theorem sub_closeStrataA : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (s : List Fact), Sub s (closeStrataA ps s)
  | [], _ => fun _ h => h
  | (Rk, _) :: rest, _ => fun x h =>
    sub_closeStrataA rest _ x ((close_least Rk _).1 x (List.mem_append_left _ h))

/-- The strata closed in order leave the facts of a fact type no stratum's rule or aggregate derives as they were. -/
theorem ofType_closeStrataA : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (s : List Fact) {g : String},
    (∀ p ∈ ps, (∀ r ∈ p.1, r.head ≠ g) ∧ ∀ a ∈ p.2, a.head ≠ g) → ofType (closeStrataA ps s) g = ofType s g := by
  intro ps s g hg
  obtain ⟨B, hc, hB⟩ := closeStrataA_appends ps s
  have hn : ofType B g = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    obtain ⟨p, hp, (⟨r, hr, he⟩ | ⟨a, ha, he⟩)⟩ := hB _ (mem_ofType.mp hv)
    · exact (hg p hp).1 r hr he.symm
    · exact (hg p hp).2 a ha he.symm
  rw [hc, ofType_append, hn, List.append_nil]

/-- Strata in order, with their aggregates, closed from s are a model of each stratum's rules and hold each of its
aggregates' facts: a stratum's rules and aggregates read only what no later stratum changes. -/
theorem closeStrataA_model : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (s : List Fact), StrataAOK ps →
    (∀ p ∈ ps, ∀ r ∈ p.1, Sub (Join.derive (closeStrataA ps s) r) (closeStrataA ps s)) ∧
      ∀ p ∈ ps, ∀ a ∈ p.2, Sub (a.derive (closeStrataA ps s)) (closeStrataA ps s)
  | [], _, _ => ⟨fun _ hp => (by simp at hp), fun _ hp => (by simp at hp)⟩
  | (Rk, Ak) :: rest, s, ⟨hread, haread, _, hok⟩ => by
    have ih := closeStrataA_model rest (closeSpec Rk (aggStep Ak s)) hok
    have hlater : ∀ l ∈ Rk.flatMap (·.legs) ++ Ak.flatMap (·.jr.legs),
        ofType (closeStrataA rest (closeSpec Rk (aggStep Ak s))) l.ft = ofType (closeSpec Rk (aggStep Ak s)) l.ft :=
      fun l hl => ofType_closeStrataA rest _ fun p hp => hread l hl p hp
    refine ⟨fun p hp r hr => ?_, fun p hp a ha => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · show Sub (Join.derive (closeStrataA rest (closeSpec Rk (aggStep Ak s))) r) _
        rw [Join.derive_congr fun l hl => hlater l
          (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩))]
        intro x hx
        exact sub_closeStrataA rest _ x ((close_least Rk _).2.1 x (mem_stepSpec.mpr (Or.inr ⟨r, hr, hx⟩)))
      · exact ih.1 p hp r hr
    · rcases List.mem_cons.mp hp with rfl | hp
      · show Sub (a.derive (closeStrataA rest (closeSpec Rk (aggStep Ak s)))) _
        have hsame : ∀ l ∈ a.jr.legs,
            ofType (closeStrataA rest (closeSpec Rk (aggStep Ak s))) l.ft = ofType s l.ft := by
          intro l hl
          rw [hlater l (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hl⟩)),
            ofType_closeSpec Rk _ fun r hr => (haread a ha l hl).1 r hr, aggStep, ofType_append]
          have hn : ofType (Ak.flatMap (·.derive s)) l.ft = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
            obtain ⟨a', ha', hv⟩ := List.mem_flatMap.mp (mem_ofType.mp hv)
            exact (haread a ha l hl).2 a' ha' (Agg.derive_head hv).symm
          rw [hn, List.append_nil]
        rw [Agg.derive_congr (Join.derive_congr hsame)]
        intro x hx
        exact sub_closeStrataA rest _ x ((close_least Rk _).1 x
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hx⟩)))
      · exact ih.2 p hp a ha

/-- The strata of a schema whose rules and aggregates are stratified, as CSchema.lv sees them, are in order: each
aggregate folds groups the strata below it closed. -/
theorem strataA_ok {S : CSchema} (hs : Stratified S.lv) : StrataAOK (strataA S) :=
  strataA_ok_map hs _ List.pairwise_lt_range

/-- The model of a schema whose rules and aggregates are stratified holds the population, a round of the rules adds
nothing to it, and it holds every aggregate's facts over it. -/
theorem modelSpec_model {S : CSchema} (hs : Stratified S.lv) (P : List Fact) :
    Sub P (modelSpec S P) ∧ Sub (stepSpec S.rules (modelSpec S P)) (modelSpec S P) ∧
      ∀ a ∈ S.aggs, Sub (a.derive (modelSpec S P)) (modelSpec S P) := by
  have hm := closeStrataA_model (strataA S) P (strataA_ok hs)
  refine ⟨sub_modelSpec S P, fun x hx => ?_, fun a ha => ?_⟩
  · rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hx⟩
    · exact hx
    · obtain ⟨p, hp, hrp⟩ := rule_mem_strataA hr
      exact hm.1 p hp r hrp x hx
  · obtain ⟨p, hp, hap⟩ := agg_mem_strataA ha
    exact hm.2 p hp a hap

/-- createWSpec, where no rule derives a fact type a rule denies, computed with k rounds where they close the entered
facts of the population and the input. -/
theorem createWSpec_eq (S : CSchema) (ha : S.aggs = []) (hf : Join.DeniedFixed S.rules) (P I : List Fact) (k : Nat)
    (hk : (newSpec S.rules (closeN S.rules k (entered S.rules (P ++ I)))).isEmpty = true) :
    createWSpec S P I = let C := closeN S.rules k (entered S.rules (P ++ I))
      if validSpec S C then .q [popObj C, T] else .q [popObj P, F] := by
  simp only [createWSpec, modelSpec_nil ha, CSchema.lv_nil ha, stratSpec_fixed hf,
    closeSpec_eq S.rules (entered S.rules (P ++ I)) k hk]

theorem commit_correct (S : CSchema) (C P : List Fact) (h : PosOn S.mcPos C) :
    evF (commitF S) (.q [popObj C, popObj P]) =
      some (if validSpec S C then .q [popObj C, T] else .q [popObj P, F]) := by
  rw [commitF]
  by_cases hv : validSpec S C = true
  · rw [evF_cond_T]
    · simp [evF_pair, evF_sel, evF_const, hv]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S _ h, hv]
      rfl
  · rw [evF_cond_F]
    · simp [evF_pair, evF_sel, evF_const, hv]
    · rw [evF_comp, evF_sel]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
      rw [valid_correct S _ h]
      simp [hv, tv, F]

theorem joinF_correct (P I : List Fact) : evF joinF (.q [popObj P, popObj I]) = some (popObj (P ++ I)) := by
  rw [joinF, evF_comp, evF_pair]
  simp only [evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
  have h1 : ([popObj P, popObj I])[1]? = some (popObj I) := rfl
  rw [h1, Option.bind_some, popObj, popObj, Option.bind_some, evF_prim, prim_concat2, ← List.map_append, ← popObj]

theorem enteredF_correct (R : List Join.JRule) (P : List Fact) :
    evF (enteredF R) (popObj P) = some (popObj (entered R P)) := by
  have hm : ∀ x : Fact, evF (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1)
      (.const (.q ((fullHeads R).map .a)))))) x.obj = some (tv !(fullHeads R).contains x.1) := by
    intro x
    rw [evF_comp, evF_comp, evF_pair, Fact.obj, evF_sel]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, evF_const]
    rw [evF_prim, member_atoms, Option.bind_some, evF_prim, prim_not]
  rw [popObj, enteredF, evF_filter]
  · rw [List.filter_map, entered, popObj]
    congr 3
    apply List.filter_congr
    intro x _
    simp [hm, holds_tv]
  · intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    rw [hm]
    rfl

theorem inF_correct (R : List Join.JRule) (P I : List Fact) :
    evF (inF R) (.q [popObj P, popObj I]) = some (popObj (entered R (P ++ I))) := by
  rw [inF, evF_comp, joinF_correct, Option.bind_some, enteredF_correct]

theorem entered_sub (R : List Join.JRule) (P : List Fact) : Sub (entered R P) P := fun _ hx =>
  (List.mem_filter.mp hx).1

theorem mem_entered {R : List Join.JRule} {P : List Fact} {x : Fact} :
    x ∈ entered R P ↔ x ∈ P ∧ (x.1 ∈ stepHeads ∨ ∀ r ∈ R, r.head ≠ x.1) := by
  unfold entered fullHeads
  rw [List.mem_filter]
  apply and_congr_right
  intro _
  by_cases hs : x.1 ∈ stepHeads
  · simp [hs]
  · simp [hs, ruleHeads]

theorem binOn_entered {B : List String} (R : List Join.JRule) {P : List Fact} (h : BinOn B P) :
    BinOn B (entered R P) := fun f hf hb => h f (entered_sub R P f hf) hb

theorem posOn_entered {B : List (String × Nat)} (R : List Join.JRule) {P : List Fact} (h : PosOn B P) :
    PosOn B (entered R P) := posOn_sub (entered_sub R P) h

/-- The entered facts hold every fact of a fact type no rule derives, or of one a machine's step writes, in the
population's order. -/
theorem ofType_entered (R : List Join.JRule) (P : List Fact) (ft : String)
    (h : ft ∈ stepHeads ∨ ∀ r ∈ R, r.head ≠ ft) : ofType (entered R P) ft = ofType P ft := by
  simp only [ofType, entered, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases hx : x.1 = ft
  · have hn : ft ∉ fullHeads R := fun hm => by
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      rcases h with hs | h
      · simp [hs] at hm2
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp hm1
        exact h r hr he
    simp [hx, hn]
  · simp [hx]

theorem entered_append (R : List Join.JRule) (P I : List Fact) :
    entered R (P ++ I) = entered R P ++ entered R I := by
  simp only [entered, List.filter_append]

/-- More rules keep the entered facts where none of them derives the fact type of an entered fact. -/
theorem entered_rules_append (R R' : List Join.JRule) (P : List Fact)
    (h : ∀ r ∈ R', ∀ f ∈ entered R P, r.head ≠ f.1) : entered (R ++ R') P = entered R P := by
  unfold entered
  apply List.filter_congr
  intro f hf
  have ha : (fullHeads (R ++ R')).contains f.1 = ((fullHeads R).contains f.1 || (fullHeads R').contains f.1) := by
    simp only [fullHeads, ruleHeads, List.map_append, List.filter_append, List.contains_append]
  rw [ha]
  cases hc : (fullHeads R).contains f.1
  · have hfe : f ∈ entered R P := List.mem_filter.mpr ⟨hf, by rw [hc]; rfl⟩
    cases hc' : (fullHeads R').contains f.1
    · rfl
    · obtain ⟨r, hr, he⟩ := List.mem_map.mp (List.mem_filter.mp (List.contains_iff_mem.mp hc')).1
      exact absurd he (h r hr f hfe)
  · rfl

/-- Closing the entered facts of a population and an input holds the facts closing the two does, where the population
is the closure of its own entered facts, as a store create committed is, no rule derives a fact type a rule denies, and
the input holds no fact of a fact type a rule derives or one a rule denies: such a write only adds, so it falsifies no
derived fact the store holds, and closing what is stored with it is closing anew. -/
theorem close_entered {R : List Join.JRule} {P I : List Fact} (hok : Join.DeniedFixed R)
    (hP : Sub P (closeSpec R (entered R P))) (hIh : ∀ x ∈ I, ∀ r ∈ R, r.head ≠ x.1)
    (hId : ∀ x ∈ I, ∀ r ∈ R, ∀ l ∈ r.legs, l.neg = true → l.ft ≠ x.1) :
    Same (closeSpec R (entered R (P ++ I))) (closeSpec R (P ++ I)) := by
  have hE := close_least R (entered R (P ++ I))
  have hC := close_least R (P ++ I)
  have hdE : Join.DeniedIn R (entered R (P ++ I)) (closeSpec R (entered R (P ++ I))) := closeN_denied R hok _ _
  have hdC : Join.DeniedIn R (P ++ I) (closeSpec R (P ++ I)) := closeN_denied R hok _ _
  have hnh : ∀ r ∈ R, ∀ l ∈ r.legs, l.neg = true → ∀ r' ∈ R, r'.head ≠ l.ft := fun r hr l hl hn r' hr' =>
    hok r hr l hl hn r' hr'
  intro x
  constructor
  · intro hx
    refine hE.2.2.1 _ (fun y hy => sub_closeN R _ _ y (entered_sub R _ y hy)) ?_ hC.2.1 x hx
    intro r hr l hl hn v hv
    exact mem_entered.mpr ⟨hdC r hr l hl hn v hv, Or.inr (hnh r hr l hl hn)⟩
  · intro hx
    have hPD : Sub (closeSpec R (entered R P)) (closeSpec R (entered R (P ++ I))) := by
      refine (close_least R (entered R P)).2.2.1 _ ?_ ?_ hE.2.1
      · intro y hy
        obtain ⟨hyP, hyh⟩ := mem_entered.mp hy
        exact hE.1 y (mem_entered.mpr ⟨List.mem_append_left _ hyP, hyh⟩)
      · intro r hr l hl hn v hv
        obtain ⟨hvPI, hvh⟩ := mem_entered.mp (hdE r hr l hl hn v hv)
        rcases List.mem_append.mp hvPI with hvP | hvI
        · exact mem_entered.mpr ⟨hvP, hvh⟩
        · exact absurd rfl (hId _ hvI r hr l hl hn)
    refine hC.2.2.1 _ ?_ ?_ hE.2.1 x hx
    · intro y hy
      rcases List.mem_append.mp hy with hyP | hyI
      · exact hPD y (hP y hyP)
      · exact hE.1 y (mem_entered.mpr ⟨List.mem_append_right _ hyI, Or.inr (hIh y hyI)⟩)
    · intro r hr l hl hn v hv
      exact entered_sub R _ _ (hdE r hr l hl hn v hv)

/-- The commit applies dedup only in validation, over the population it is given to commit. -/
theorem commit_fits (S : CSchema) (C P : List Fact) (hR : VerdictsFit S C) :
    Fits (commitF S) (.q [popObj C, popObj P]) := by
  refine ⟨⟨trivial, fun u hu => ?_⟩, fun _ => fits_pure _ rfl _, fun _ => fits_pure _ rfl _⟩
  rw [evF_sel] at hu
  cases hu
  exact valid_fits S C hR

theorem aggKeyF_noDedup (n : Nat) : (Agg.keyF n).usesDedup = false :=
  JoinForm.listF_noDedup _ fun f hf => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    rfl

theorem placeF_noDedup (a : Agg.ARule) : (Agg.placeF a).usesDedup = false :=
  JoinForm.listF_noDedup _ fun f hf => by
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hf
    rcases hf with ⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩ <;> rfl

theorem fold_noDedup (a : Agg.ARule) : a.fold.usesDedup = false := by
  unfold Agg.ARule.fold
  cases a.op <;> rfl

/-- An aggregate applies no dedup: its rows are kept once by member, and its folds are the mu's own. -/
theorem aggF_noDedup (a : Agg.ARule) : (Agg.aggF a).usesDedup = false := by
  simp [Agg.aggF, Agg.factF, Agg.factKF, Agg.aRowsF, Agg.distF, Agg.keepF, Agg.valsF, Agg.valsKF, Agg.keyedRowsF,
    Agg.keyRowF, Agg.fitsF, Compare.gtF, Form.usesDedup, JoinForm.compileJR_noDedup, aggKeyF_noDedup, placeF_noDedup,
    fold_noDedup]

theorem aggStepF_noDedup (A : List Agg.ARule) : (aggStepF A).usesDedup = false := by
  have hl : (listF (.sel 1 :: A.map fun a => Form.comp (Agg.aggF a)
      (.comp (subPopF (aggTypes A) a.jr) (.sel 2)))).usesDedup = false :=
    JoinForm.listF_noDedup _ fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · rfl
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
        simp [Form.usesDedup, aggF_noDedup, subPopF_noDedup]
  simp [aggStepF, Form.usesDedup, hl, slicesF_noDedup]

/-- An aggregate reads a population only through what its join derives over it: over two populations its join
derives the same facts over, it derives the same facts, and its fold answers alike. -/
theorem agg_congr {a : Agg.ARule} {P Q : List Fact} (h : Join.derive Q a.jr = Join.derive P a.jr) :
    a.derive Q = a.derive P ∧ a.answers Q = a.answers P := by
  have hr : a.rows Q = a.rows P := by simp only [Agg.ARule.rows, h]
  have hk : a.keys Q = a.keys P := by simp only [Agg.ARule.keys, hr]
  have hf : a.fact? Q = a.fact? P := by
    funext k
    simp only [Agg.ARule.fact?, Agg.ARule.vals, hr]
  exact ⟨by rw [Agg.ARule.derive, Agg.ARule.derive, hk, hf], by rw [Agg.ARule.answers, Agg.ARule.answers, hk, hf]⟩

/-- An aggregate stratum's step answers the population with each aggregate's facts over it, where each is well formed
and its fold answers on each of its groups: each aggregate over the facts of the fact types its join reads derives
what it derives over the population (derive_slices, agg_congr). -/
theorem aggStepF_correct (A : List Agg.ARule) (P : List Fact) (hw : ∀ a ∈ A, a.WF) (ha : A.all (·.answers P) = true) :
    evF (aggStepF A) (popObj P) = some (popObj (aggStep A P)) := by
  have hx : evF (.pair (.prim "id") (slicesF (aggTypes A))) (popObj P) =
      some (.q [popObj P, .q ((aggTypes A).map fun t => popObj (sliceOf P t))]) := by
    rw [evF_pair, evF_prim, prim_id, Option.bind_some, slicesF_correct, Option.bind_some]
  have hm : ∀ B : List Agg.ARule, (∀ a ∈ B, a ∈ A) → (∀ a ∈ B, a.WF) → B.all (·.answers P) = true →
      (B.map fun a => Form.comp (Agg.aggF a) (.comp (subPopF (aggTypes A) a.jr) (.sel 2))).mapM
        (fun f => evF f (.q [popObj P, .q ((aggTypes A).map fun t => popObj (sliceOf P t))])) =
        some (B.map fun a => .q ((a.derive P).map Fact.obj)) := by
    intro B hB hw ha
    induction B with
    | nil => rfl
    | cons a B ih =>
      simp only [List.all_cons, Bool.and_eq_true] at ha
      have hin : ∀ t ∈ legTypes a.jr, t ∈ aggTypes A := fun t ht =>
        mem_uniqS.mpr (List.mem_flatMap.mpr ⟨a, hB a List.mem_cons_self, ht⟩)
      obtain ⟨hd, hans⟩ := agg_congr (derive_slices P a.jr)
      have hans' : a.answers ((uniqS (legTypes a.jr)).flatMap (sliceOf P)) = true := by rw [hans]; exact ha.1
      have h2 : evF (.sel 2) (.q [popObj P, .q ((aggTypes A).map fun t => popObj (sliceOf P t))]) =
          some (.q ((aggTypes A).map fun t => popObj (sliceOf P t))) := by rw [evF_sel]; rfl
      have hone : evF (Form.comp (Agg.aggF a) (.comp (subPopF (aggTypes A) a.jr) (.sel 2)))
          (.q [popObj P, .q ((aggTypes A).map fun t => popObj (sliceOf P t))]) =
          some (.q ((a.derive P).map Fact.obj)) := by
        rw [evF_comp, evF_comp, h2, Option.bind_some, subPopF_correct P (aggTypes A) a.jr hin, Option.bind_some,
          Agg.aggF_correct a _ (hw a List.mem_cons_self) hans', hd]
      simp only [List.map_cons, List.mapM_cons, hone, ih (fun b hb => hB b (List.mem_cons_of_mem _ hb))
        (fun b hb => hw b (List.mem_cons_of_mem _ hb)) ha.2]
      rfl
  have hc := prim_concat ((P.map Fact.obj) :: A.map fun a => (a.derive P).map Fact.obj)
  simp only [List.map_cons, List.map_map, Function.comp_def] at hc
  rw [aggStepF, evF_comp, evF_comp, hx, Option.bind_some, evF_listF]
  simp only [List.mapM_cons, hm A (fun _ h => h) hw ha, evF_sel, Nat.sub_self, List.getElem?_cons_zero]
  simp only [popObj, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, aggStep,
    List.map_append, List.map_flatMap]
  rw [evF_prim, hc, List.flatten_cons, List.flatMap_def]

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- The mu runs a stratum as its aggregates' step and then its rules' closing, wherever its aggregates are well formed
and their folds answer. -/
theorem stratAV_den (p : List Join.JRule × List Agg.ARule) (s : List Fact) (hw : ∀ a ∈ p.2, a.WF)
    (ha : p.2.all (·.answers s) = true) :
    Den defs reg (stratAV p) (popObj s).toV = some (popObj (closeSpec p.1 (aggStep p.2 s))).toV := by
  obtain ⟨Rk, Ak⟩ := p
  cases Ak with
  | nil =>
    simp only [stratAV, List.isEmpty_nil, ↓reduceIte, aggStep_nil]
    exact closeV_den hd Rk _ s (close_closed Rk s)
  | cons a A =>
    have hb := hd.base
    simp only [stratAV, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [Den_comp defs reg hb.comp, compL, compL, compL]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [bridge_pure hd _ (aggStepF_noDedup _) _ _ (aggStepF_correct _ s hw ha), Option.bind_some]
    exact closeV_den hd Rk _ _ (close_closed Rk _)

/-- The mu closes the strata with their aggregates in order as closeStrataA does, wherever each aggregate is well
formed and its fold answers on each group of what its stratum reads. -/
theorem closeStrataAV_den : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (s : List Fact),
    (∀ p ∈ ps, ∀ a ∈ p.2, a.WF) → answersA ps s = true →
    Den defs reg (closeStrataAV ps) (popObj s).toV = some (popObj (closeStrataA ps s)).toV
  | [], s, _, _ => Den_id' hd.toBaseDefs (popObj s)
  | [(Rk, Ak)], s, hw, ha => by
    simp only [answersA, Bool.and_eq_true] at ha
    exact stratAV_den hd (Rk, Ak) s (hw _ List.mem_cons_self) ha.1
  | (Rk, Ak) :: q :: rest, s, hw, ha => by
    have hb := hd.base
    rw [answersA, Bool.and_eq_true] at ha
    rw [closeStrataAV, Den_comp defs reg hb.comp, compL, compL, compL]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [stratAV_den hd (Rk, Ak) s (hw _ List.mem_cons_self) ha.1, Option.bind_some]
    exact closeStrataAV_den (q :: rest) _ (fun p hp => hw p (List.mem_cons_of_mem _ hp)) ha.2

/-- The mu closes the strata in order as closeStrata does. -/
theorem closeStrataV_den : ∀ (Rs : List (List Join.JRule)) (s : List Fact),
    Den defs reg (closeStrataV Rs) (popObj s).toV = some (popObj (closeStrata Rs s)).toV
  | [], s => Den_id' hd.toBaseDefs (popObj s)
  | [Rk], s => closeV_den hd Rk _ s (close_closed Rk s)
  | Rk :: Rj :: rest, s => by
    have hb := hd.base
    rw [closeStrataV, Den_comp defs reg hb.comp, compL, compL, compL]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [closeV_den hd Rk _ s (close_closed Rk s), Option.bind_some]
    exact closeStrataV_den (Rj :: rest) (closeSpec Rk s)

/-- Theorem 1, closing, under the mu: lambda's evaluator, running create with WHILE in place of a fixed number of
rounds in each stratum, commits the stratified model where it validates and leaves the population as it was
otherwise, wherever theta:dedup answers as the core's dedup does, each fact type a uniqueness constraint spans holds
fewer than 2^63 - 1 facts of the model and each external uniqueness's join fewer rows than that over it (VerdictsFit;
verdictsFit_strat), and each aggregate's fold answers on each of its groups (answersSpec), as a fold with no aggregate
always does (answersSpec_nil). -/
theorem createW_mu (hdd : DedupSpec defs reg) (S : CSchema) (hS : WF S) (P I : List Fact)
    (h : PosOn S.mcPos (P ++ I)) (hR : VerdictsFit S (modelSpec S (entered S.lv (P ++ I))))
    (hA : answersSpec S (entered S.lv (P ++ I)) = true) :
    Den defs reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (createWSpec S P I).toV := by
  have hb := hd.base
  have hC := closeStrataAV_den (reg := reg) hd (strataA S) (entered S.lv (P ++ I))
    (fun p hp a ha => (hS.2 a ((mem_strataA hp).2 a ha)).1) hA
  rw [createWV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ rfl _ _ (inF_correct S.lv P I)]
  simp only [Option.pure_def, Option.bind_some]
  rw [hC, bridge_pure hd (.sel 1) rfl _ (popObj P) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.map_some]
  have hq : V.q #[(popObj (modelSpec S (entered S.lv (P ++ I)))).toV, (popObj P).toV] =
      (Obj.q [popObj (modelSpec S (entered S.lv (P ++ I))), popObj P]).toV := by simp [Obj.toV, Obj.toVL]
  rw [show closeStrataA (strataA S) (entered S.lv (P ++ I)) = modelSpec S (entered S.lv (P ++ I)) from rfl, hq,
    bridge hd (commitF S) (fun _ => hdd) _ _ (commit_fits S _ P hR)
      (commit_correct S (modelSpec S (entered S.lv (P ++ I))) P
        (modelSpec_posOn hS.1 hS.2 _ (posOn_entered S.lv h)))]
  rfl

end mu

end Core
