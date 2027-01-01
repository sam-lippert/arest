import LambdaHost.Core.Counts
import LambdaHost.Core.Nested
/-!
A COUNT OF NOTHING IS 0. `Person1 has Child Count iff Child Count is the count of Person2 where Person1 is a parent of
Person2` says a number of each person: "Given any person, the nrChildren function returns a count" (Halpin 2001, section
2.2), and a count is a function over a population, which may be empty: "If the argument bag is empty, count returns 0 and
the other functions return null" (section 11.10). A join finds only what is there, so the rule alone gives a number to
those who have something to count. This gives the others theirs: whoever there is, of whom there is nothing to count, has 0
(Tally.zero). The two rules together give each exactly its number (mem_every).

Who there is, is each instance of the object type that the count is for, and each combination of them where it is for more
than one thing. What is filed of an entity type are its instances (Join.memberLeg). The instances of an object type that
objectifies a fact type are its facts, as its links have them (Core.Nested). A value type has no instances filed:
its population is what occurs at some role of it (populations).

A sentence may say of whom it counts, by a condition before the count: `Request has Recall Count iff that Request is
answered and Recall Count is the count of Recall where ...` gives a number, 0 too, to each that is answered and to no other
(conditioned).

Where the store may lack facts of what is counted, because another system holds them or an object type is declared
open-world, a count is of the facts that are known, and there are at least as many (known_at_least): 0 says that none is
known. So the rule that gives 0 concludes nothing from the absence of a fact but that, and stands beside such a type where
another rule that denies may not (Tally.isZero). An answer that rests on such a number says so (openFacts).

A sum, a greatest and a least of nothing have no value, so their rules are as they are said.
-/
namespace Core.Zeros
open Verbalization (BReading Words Atom Term Fold)

/-- A count that a sentence says: the consequent, the role of it that holds the number, and the clauses that say what is
counted. -/
structure Tally where
  head : Atom
  number : Nat
  clauses : List (Bool × Atom)
deriving DecidableEq, Repr

/-- Whether a fact type is one that the reader counts in to test a bound, of which an empty population has no fact
(Core.Counts, Core.Sequences). -/
def bounding (c : Atom) (v : Words) : Bool :=
  v == Counts.noun && (c.r.tail == ["times"] || c.r.head == Counts.noun)

/-- The count that a sentence says, where it says one. -/
def tallyOf : Verbalization.Obj → Option Tally
  | .agg _ c v .count _ as =>
    if bounding c v.1 then none else
    (c.ts.zipIdx.find? fun (t, i) => roleWords c.r i == v.1 && t.sub == v.2 && t.val.isNone).map fun (_, i) => ⟨c, i, as⟩
  | _ => none

/-- The roles that say what a count is for. -/
def Tally.keys (t : Tally) : List Nat := (Counts.rolesOf t.head.r).filter (· != t.number)

/-- Those of them that no value holds, each with its term. -/
def Tally.free (t : Tally) : List (Nat × Term) :=
  t.keys.filterMap fun i => (t.head.ts[i]?).bind fun u => if u.val.isSome then none else some (i, u)

/-- A reading of what a count is for, in some words and the count's own. -/
def Tally.reading (t : Tally) (ws : Words) : BReading :=
  match t.free.map fun p => Join.nounAt t.head.r p.1 with
  | n :: ns => ⟨n, ns.map fun n => (["with"], [], n), ws ++ Counts.within t.head.r.words⟩
  | [] => ⟨[], [], ws ++ Counts.within t.head.r.words⟩

/-- Of whom a count is made: `Request is counted for in request has recall count`. -/
def Tally.scope (t : Tally) : BReading := t.reading ["is", "counted", "for", "in"]

/-- Of whom there is something to count, where more than one clause says it. -/
def Tally.something (t : Tally) : BReading := t.reading ["has", "something", "counted", "in"]

/-- What a count is for, as a clause refers to it. -/
def Tally.those (t : Tally) : List Term := t.free.map fun p => { q := .that, sub := p.2.sub }

/-- The reading that says that a value occurs at some role: `Time Window occurs in some fact`. -/
def occurring (n : Words) : BReading := ⟨n, [], ["occurs", "in", "some", "fact"]⟩

/-- The reading that says what there is of an object type, where no instances are filed of it: that a value occurs, or the
first link of an objectification. -/
def seenBy (value : Words → Bool) (objs : List Verbalization.Obj) : Words → Option BReading :=
  let links := objs.filterMap fun | .objectifies n r => some (n, Nested.involves n r 0) | _ => none
  fun n => if value n then some (occurring n) else links.lookup n

/-- That what a count is for is there: an instance of its object type, or as another reading says it. -/
def Tally.there (seen : Words → Option BReading) (t : Tally) : List (Bool × Atom) := t.free.map fun p =>
  let n := Join.nounAt t.head.r p.1
  let it : Term := { q := .that, sub := p.2.sub }
  let r := (seen n).getD ⟨n, [(["is"], [], Join.instanceNoun)], []⟩
  (false, ⟨r, it :: r.mids.map fun _ => { q := .some }⟩)

/-- A clause over whatever it is so of, what the count is for apart. -/
def Tally.any (t : Tally) (a : Atom) : Atom :=
  { a with ts := a.ts.zipIdx.map fun (u, i) =>
      if u.val.isSome then u
      else if t.free.any fun p => Join.nounAt t.head.r p.1 == Join.nounAt a.r i && p.2.sub == u.sub then { u with q := .that }
      else { u with q := .some } }

/-- The clauses that say of whom a count is made, and those that say what is counted. -/
def Tally.parts (seen : Words → Option BReading) (t : Tally) : List (Bool × Atom) × List (Bool × Atom) :=
  match t.clauses with
  | (false, a) :: rest => if a.r == t.scope then ([(false, a)], rest) else (t.there seen, t.clauses)
  | _ => (t.there seen, t.clauses)

/-- The rule that gives 0 to whoever there is nothing to count of. Where one clause says what is counted, in a reading
that is declared, the rule denies it; and else a fact type of its own, that says of whom there is something. -/
def Tally.zero (known : BReading → Bool) (seen : Words → Option BReading) (t : Tally) : List Verbalization.Obj :=
  if t.free.isEmpty then [] else
  let (who, what) := t.parts seen
  let zero := fun (a : Atom) => Verbalization.Obj.drule false
    { t.head with ts := t.head.ts.set t.number { val := some "0" } } (who ++ [(true, a)])
  let own := [.factType t.something true,
    .drule true ⟨t.something, t.free.map fun p => { sub := p.2.sub }⟩ what, zero ⟨t.something, t.those⟩]
  match what with
  | [(false, a)] => if known a.r then [zero (t.any a)] else own
  | _ => own

/-- The value types that counts are made for, where nothing says for which values. -/
def valued (seen : Words → Option BReading) (ts : List Tally) : List Words :=
  (ts.flatMap fun t => (t.there seen).filterMap fun a =>
    if a.2.r == occurring a.2.r.head && (t.parts seen).1 == t.there seen then some a.2.r.head else none).eraseDups

/-- The readings that a rule concludes, and those it asks. -/
def reads : Verbalization.Obj → Option (List BReading × List BReading)
  | .rule _ c as => some ([c], as.map (·.2))
  | .drule _ c as => some ([c.r], as.map (·.2.r))
  | .jrule _ cs as => some (cs.map (·.r), as.map (·.2.r))
  | .agg _ c _ _ _ as => some ([c.r], as.map (·.2.r))
  | _ => none

/-- The fact types that rest on some others: each that a rule concludes from one of them, through as many rules as there
are. -/
def above (rules : List (List String × List String)) : Nat → Std.HashSet String → Std.HashSet String
  | 0, s => s
  | n + 1, s =>
    let more := rules.foldl (init := s) fun s (cs, as) => if as.any s.contains then cs.foldl (·.insert ·) s else s
    if more.size == s.size then s else above rules n more

/-- The fact types of which the store may lack facts: each that an object type of these plays, and each that is concluded
from one. One that rules alone derive is as open as what they read. -/
def openFacts (key : BReading → Option String) (types : List Words) (objs : List Verbalization.Obj) :
    Std.HashSet String :=
  if types.isEmpty then {} else
  let rules := (objs.filterMap reads).map fun (cs, as) => (cs.filterMap key, as.filterMap key)
  let said := objs.filterMap fun | .factType r false | .readings r _ false => some r | _ => none
  above rules rules.length (.ofList ((said.filter fun r => (Join.nounsOf r).any types.contains).filterMap key))

/-- Whether a sentence's rule is the one that gives 0 beside its count. -/
def Tally.isZero (t : Tally) : Verbalization.Obj → Bool
  | .drule false h _ => h.r == t.head.r && (h.ts[t.number]?.bind (·.val)) == some "0"
  | _ => false

/-- How many things are known to be so are at most as many as are so, whatever else is: the truth holds each fact that the
store holds. -/
theorem known_at_least {P W : List (String × String)} (nd : P.Nodup) (h : ∀ f ∈ P, f ∈ W) (x : String) :
    (P.filter (·.1 == x)).length ≤ (W.filter (·.1 == x)).length :=
  List.Nodup.length_le_of_subset (nd.filter _) fun f hf => by
    rw [List.mem_filter] at hf ⊢
    exact ⟨h f hf.1, hf.2⟩

/-- The population of each value type that one of these counts is made for: what occurs at a role of it. A fact type that
rests on such a count is no place to find whom the count is made for. -/
def populations (key : BReading → Option String) (seen : Words → Option BReading) (ts : List Tally)
    (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  let ns := valued seen ts
  if ns.isEmpty then [] else
  let rules := (objs.filterMap reads).map fun (cs, as) => (cs.filterMap key, as.filterMap key)
  let own := Std.HashSet.ofList ((ts.filter fun t => (t.parts seen).1.any fun a => ns.contains a.2.r.head).filterMap
    fun t => key t.head.r)
  let closed := above rules rules.length own
  let facts := (objs.filterMap fun | .factType r _ | .readings r _ _ => some r | _ => none).eraseDups.filter fun r =>
    (key r).any (!closed.contains ·)
  ns.flatMap fun n => .factType (occurring n) true :: facts.flatMap fun r =>
    (Counts.rolesOf r).filterMap fun j => if Join.nounAt r j != n then none else
      some (.drule false ⟨occurring n, [{ sub := some 1 }]⟩ [(false, ⟨r, (Counts.rolesOf r).map fun i =>
        if i = j then { q := .that, sub := some 1 } else { q := .some, sub := some (i + 2) }⟩)])

/-! ### A condition before the count -/

/-- A count made of those alone of whom some clauses hold. -/
def conditioned (scope : List (Bool × Atom)) : Verbalization.Obj → Option (List Verbalization.Obj)
  | .agg i c v f x as =>
    (c.ts.zipIdx.find? fun (t, j) => roleWords c.r j == v.1 && t.sub == v.2 && t.val.isNone).bind fun (_, j) =>
      let t : Tally := ⟨c, j, as⟩
      if t.free.isEmpty || scope.isEmpty then none else
      some [.factType t.scope true, .drule true ⟨t.scope, t.free.map fun p => { sub := p.2.sub }⟩ scope,
        .agg i c v f x ((false, ⟨t.scope, t.those⟩) :: as)]
  | _ => none

/-! ### Each has its number -/

open Counts (valuesAt times countRule)

/-- The argument of a role of the fact type that is counted: what the count is for, or whatever stands there. -/
def whose (js : List Nat) (i : Nat) : Join.Arg := .var (if js.idxOf i < js.length then js.idxOf i else js.length + i)

/-- The rule that gives 0 compiles to this join: those of whom the legs who say that they are there, and no fact of k, of
n values, has them at the roles js. -/
def zeroRule (c k : String) (n : Nat) (js : List Nat) (who : List Join.Leg) : Join.JRule :=
  { head := c, out := (List.range js.length).map .var ++ [.val "0"]
    legs := who ++ [{ ft := k, neg := true, args := (List.range n).map (whose js) }] }

section
variable {P : List Fact} {k c : String} {n : Nat} {js : List Nat} {j : Nat} {who : List Join.Leg}

/-- Nothing is counted of some values exactly where no fact has them. -/
theorem times_zero {ks : List String} : times P k js j ks = 0 ↔ ∀ v, (k, v) ∈ P → valuesAt js v ≠ ks := by
  rw [times, List.length_eq_zero_iff]
  constructor
  · intro h v hv e
    have : v.getD j "" ∈ ddS (((ofType P k).filter fun v => decide (valuesAt js v = ks)).map (·.getD j "")) := by
      simp only [mem_ddS, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_ofType]
      exact ⟨v, ⟨hv, e⟩, rfl⟩
    rw [h] at this
    exact absurd this List.not_mem_nil
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    simp only [mem_ddS, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_ofType] at hx
    obtain ⟨v, ⟨hv, e⟩, -⟩ := hx
    exact h v hv e

/-- **The rule gives 0 to those who are there and of whom there is nothing to count, and to nobody else.** -/
theorem mem_zero (har : ∀ v, (k, v) ∈ P → v.length = n) (hjs : ∀ i ∈ js, i < n) (hd : js.Nodup)
    (said : ∀ l ∈ who, l.neg = false) (hw : ∀ i, i < js.length → ∃ l ∈ who, i ∈ Join.vars l.args)
    (hv : ∀ l ∈ who, ∀ i ∈ Join.vars l.args, i < js.length) (f : Fact) :
    f ∈ Join.derive P (zeroRule c k n js who) ↔
      ∃ ks : List String, ks.length = js.length ∧ (∀ l ∈ who, (l.ft, l.args.map (Join.ev (ks.getD · ""))) ∈ P) ∧
        times P k js j ks = 0 ∧ f = (c, ks ++ ["0"]) := by
  have gets : ∀ (ks : List String) (i : Nat) (h : i < ks.length), ks.getD i "" = ks[i] := fun ks i h => by
    simp [List.getD_eq_getElem?_getD, h]
  have hq : SaidFirst (zeroRule c k n js who) who [{ ft := k, neg := true, args := (List.range n).map (whose js) }] := by
    refine ⟨rfl, said, by simp, fun i hi => ?_, by simp [zeroRule]⟩
    refine hw i ?_
    simp only [zeroRule, Join.vars, List.filterMap_append, List.mem_append, List.mem_filterMap, List.mem_map,
      List.mem_range, List.mem_singleton] at hi
    rcases hi with ⟨_, ⟨a, ha, rfl⟩, h⟩ | ⟨_, rfl, h⟩
    · exact (Option.some.inj h) ▸ ha
    · cases h
  have given : ∀ (σ τ : Nat → String), (∀ i, i < js.length → σ i = τ i) → ∀ l ∈ who,
      l.args.map (Join.ev σ) = l.args.map (Join.ev τ) := by
    intro σ τ h l hl
    refine List.map_congr_left fun a ha => ?_
    cases a with
    | val _ => rfl
    | var i => exact h i (hv l hl i (by simp only [Join.vars, List.mem_filterMap]; exact ⟨_, ha, rfl⟩))
  have head : ∀ σ : Nat → String, (zeroRule c k n js who).out.map (Join.ev σ) = (List.range js.length).map σ ++ ["0"] := by
    intro σ
    simp [zeroRule, Join.ev, Function.comp_def]
  rw [mem_derive_saidFirst hq]
  simp only [List.mem_singleton, forall_eq, head]
  constructor
  · rintro ⟨σ, hs, hn, -, rfl⟩
    have back : ∀ i, i < js.length → ((List.range js.length).map σ).getD i "" = σ i := fun i hi => by
      rw [gets _ i (by simpa using hi)]; simp
    refine ⟨(List.range js.length).map σ, by simp, fun l hl => ?_, ?_, rfl⟩
    · rw [given _ σ back l hl]; exact hs l hl
    · rw [times_zero]
      intro v hm he
      refine hn (fun x => if x < js.length then σ x else v.getD (x - js.length) "") (fun l hl i hi => ?_) ?_
      · simp only [hv l hl i hi, ite_true]
      · have : ((List.range n).map (whose js)).map
            (Join.ev fun x => if x < js.length then σ x else v.getD (x - js.length) "") = v := by
          apply List.ext_getElem (by simp [har v hm])
          intro i h1 h2
          simp only [List.getElem_map, List.getElem_range, whose, Join.ev]
          by_cases h : js.idxOf i < js.length
          · simp only [h, ite_true]
            rw [← back _ h, ← he, gets _ _ (by simpa [valuesAt] using h)]
            simp only [valuesAt, List.getElem_map, List.getElem_idxOf]
            exact gets v i h2
          · simp only [h, ite_false, Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact gets v i h2
        rw [this]; exact hm
  · rintro ⟨ks, hl, hs, ht, rfl⟩
    refine ⟨(ks.getD · ""), hs, fun τ hτ hm => ?_, by simp [zeroRule], ?_⟩
    · refine times_zero.mp ht _ hm ?_
      apply List.ext_getElem (by simp [valuesAt, hl])
      intro i h1 h2
      have hi : i < js.length := by simpa [valuesAt] using h1
      obtain ⟨l, hl', hin⟩ := hw i hi
      have hb : js[i] < n := hjs _ (List.getElem_mem hi)
      simp only [valuesAt, List.getElem_map]
      rw [gets _ _ (by simpa using hb)]
      simp only [List.getElem_map, List.getElem_range, whose, Join.ev, hd.idxOf_getElem, hi, ite_true]
      rw [hτ l hl' i hin]
      exact gets _ _ h2
    · congr 2
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD, h1]

/-- **The two rules of a count give each combination that is there, or of which there is something to count, exactly the
number of objects it occurs with, 0 where that is none.** -/
theorem mem_every (num : ∀ i, prim "ntoa" (.n i) = some (.a (toString i))) (har : ∀ v, (k, v) ∈ P → v.length = n)
    (hjs : ∀ i ∈ js, i < n) (hj : j < n) (hd : js.Nodup) (said : ∀ l ∈ who, l.neg = false)
    (hw : ∀ i, i < js.length → ∃ l ∈ who, i ∈ Join.vars l.args)
    (hv : ∀ l ∈ who, ∀ i ∈ Join.vars l.args, i < js.length) (f : Fact) :
    f ∈ (countRule c k n js j).derive P ++ Join.derive P (zeroRule c k n js who) ↔
      ∃ ks : List String, ((∃ v, (k, v) ∈ P ∧ valuesAt js v = ks) ∨
          ks.length = js.length ∧ ∀ l ∈ who, (l.ft, l.args.map (Join.ev (ks.getD · ""))) ∈ P) ∧
        f = (c, ks ++ [toString (times P k js j ks)]) := by
  rw [List.mem_append, Counts.mem_counted num har hjs hj, mem_zero (j := j) har hjs hd said hw hv]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨ks, hl, hs, ht, rfl⟩)
    · exact ⟨_, .inl ⟨v, hv, rfl⟩, rfl⟩
    · exact ⟨ks, .inr ⟨hl, hs⟩, by rw [ht]; rfl⟩
  · rintro ⟨ks, h, rfl⟩
    by_cases ho : ∃ v, (k, v) ∈ P ∧ valuesAt js v = ks
    · obtain ⟨v, hv, rfl⟩ := ho
      exact .inl ⟨v, hv, rfl⟩
    · rcases h with h | ⟨hl, hs⟩
      · exact absurd h ho
      · have ht : times P k js j ks = 0 := times_zero.mpr fun v hv he => ho ⟨v, hv, he⟩
        exact .inr ⟨ks, hl, hs, ht, by rw [ht]; rfl⟩
end

end Core.Zeros
