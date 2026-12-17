import LambdaHost.Core.Derive
import LambdaHost.Finiteness
/-
A RULE'S "AND" IS A JOIN LEG. A FORML 2 rule says its consequent if, or iff, its antecedents: read as a constraint,
what the antecedents' legs reach together, projected onto the consequent's roles, is among the consequent's facts (if:
a subset constraint), or is exactly them (iff: an equality constraint); read as a rule, it is what derives the
consequent (Finiteness, "One sentence, two enforcements"). Each antecedent is a leg over its fact type; a role term
said again (the same noun and subscript, introduced by "some" and taken up by "that") is a join column; a quoted value
selects; a denied antecedent ("it is not true that") is a minus; an antecedent whose role terms are each said before
it is a semi-join, keeping once each assignment some fact of it matches; a comparison between two roles is a test the
assignment's values pass.

JRule is that join: legs of arguments, each a variable or a value, and the consequent's arguments. Its meaning is the
conjunctive query's: a fact is derived exactly when some assignment of values to the variables makes every leg a fact
of the population, passes every comparison, and the fact is the consequent's arguments under it (mem_derive, for a
rule whose legs are said and whose consequent's and comparisons' variables each occur in a leg). Evaluation (derive)
joins leg by leg, extending partial assignments, which is what a host runs; mem_derive is what it means.

So a rule whose legs are said is monotone in the population (derive_mono), and a rule with a denied leg is monotone
where the facts of the type it denies stay as they are (derive_mono_denied); the rules of a schema whose legs are said,
kept among the candidates, are an Operator of Lemma 1 (joinOp): its least model is the derived population, and a population is closed under the rules
exactly when the subset constraints have no violation (closed_iff_no_violations). The two-leg chain "A r C if A p B and
B q C" is one such join (chain_derive). Core.Join compiles a parsed rule into a JRule; Core.JoinForm, a JRule into
forms.
-/
namespace Core

theorem mem_ofType {P : List Fact} {ft : String} {x : List String} : x ∈ ofType P ft ↔ (ft, x) ∈ P := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨f, y⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(ft, x), ⟨h, rfl⟩, rfl⟩

end Core
namespace Core.Join
open Finiteness

/-- A leg's or a consequent's argument: a variable, or a value. -/
inductive Arg where
  | var (i : Nat)
  | val (v : String)
deriving DecidableEq, Repr

/-- An antecedent: a fact type, its arguments, and whether it is denied. -/
structure Leg where
  ft : String
  args : List Arg
  neg : Bool := false
deriving DecidableEq, Repr

/-- A comparison's operator. -/
inductive Op where
  | lt | le | gt | ge
deriving DecidableEq, Repr

/-- A comparison between two arguments: "Timestamp1 < Timestamp2", "Span Size is at most 3". -/
structure Comp where
  op : Op
  a : Arg
  b : Arg
deriving DecidableEq, Repr

/-- A rule as a join: the consequent's fact type and arguments, the legs, and the comparisons its values satisfy. -/
structure JRule where
  head : String
  out : List Arg
  legs : List Leg
  cmps : List Comp := []
deriving DecidableEq, Repr

/-- A partial assignment of values to variables. -/
abbrev Env := List (Nat × String)

/-- An argument against a value: a variable bound elsewhere must agree; an unbound one is bound; a value must be it. -/
def matchArg (e : Env) : Arg → String → Option Env
  | .var i, v =>
    match e.lookup i with
    | some w => if w = v then some e else none
    | none => some ((i, v) :: e)
  | .val c, v => if c = v then some e else none

/-- A leg's arguments against a fact's values, position by position. -/
def matchArgs : Env → List Arg → List String → Option Env
  | e, [], [] => some e
  | e, a :: as, v :: vs => (matchArg e a v).bind fun e' => matchArgs e' as vs
  | _, _, _ => none

/-- Whether an assignment binds every variable among a leg's arguments. -/
def boundB (e : Env) (as : List Arg) : Bool :=
  as.all fun a => match a with
    | .var i => (e.lookup i).isSome
    | .val _ => true

/-- One leg joined in: each assignment extended by each fact the leg matches, where the leg binds a variable the
assignment does not; where it binds none, a fact it matches extends the assignment by nothing, so the assignment is
kept once where some fact matches (a semi-join); a denied leg keeps the assignments no fact of its type matches (a
minus). -/
def step (P : List Fact) (envs : List Env) (l : Leg) : List Env :=
  if l.neg then envs.filter fun e => (ofType P l.ft).all fun v => (matchArgs e l.args v).isNone
  else envs.flatMap fun e =>
    if boundB e l.args then (if (ofType P l.ft).any fun v => (matchArgs e l.args v).isSome then [e] else [])
    else (ofType P l.ft).filterMap (matchArgs e l.args)

/-- The assignments every leg's join leaves. -/
def envsOf (P : List Fact) (legs : List Leg) : List Env := legs.foldl (step P) [[]]

/-- An argument's value under an assignment. -/
def inst (e : Env) : Arg → Option String
  | .var i => e.lookup i
  | .val c => some c

/-- A digit's value. -/
def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- The value digits spell, most significant first. -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun n c => n * 10 + digitVal c) 0

/-- A leading minus sign, and the characters after it. -/
def signSplit (cs : List Char) : Bool × List Char :=
  if cs.head? == some '-' then (true, cs.drop 1) else (false, cs)

/-- What follows a numeral's integer digits: nothing, or a point and one or more digits. -/
def fracOf : List Char → Option (List Char)
  | [] => some []
  | '.' :: f => if !f.isEmpty && f.all Char.isDigit then some f else none
  | _ => none

/-- A decimal numeral's sign, integer digits and fraction digits: an optional minus, one or more digits, and an
optional point with one or more digits, eighteen digits in all at most. The bound is the comparison's: eighteen digits
keep every number it makes, an integer part or a fraction padded to the other's length, below 10^18, within lambda's
64-bit numbers. A longer numeral is compared as text, even one lambda's reader holds as an integer. -/
def numParts (s : String) : Option (Bool × List Char × List Char) :=
  let sd := signSplit s.toList
  let i := sd.2.takeWhile Char.isDigit
  (fracOf (sd.2.dropWhile Char.isDigit)).bind fun f =>
    if i.isEmpty || 18 < i.length + f.length then none else some (sd.1, i, f)

/-- A decimal numeral's value as an integer and a power of ten: "2.50" is (250, 2). -/
def decimal? (s : String) : Option (Int × Nat) :=
  (numParts s).map fun p =>
    (if p.1 then -(digitsVal (p.2.1 ++ p.2.2) : Int) else digitsVal (p.2.1 ++ p.2.2), p.2.2.length)

/-- How two values compare: as numbers where both are decimal numerals of at most eighteen digits (numParts), else as
text (an ISO date or timestamp orders as its text does). -/
def compareVal (x y : String) : Ordering :=
  match decimal? x, decimal? y with
  | some (m, a), some (n, b) => compare (m * 10 ^ b) (n * 10 ^ a)
  | _, _ => compare x y

/-- Whether two values stand in an operator's relation. -/
def holds (op : Op) (x y : String) : Bool :=
  match op, compareVal x y with
  | .lt, .lt | .le, .lt | .le, .eq | .gt, .gt | .ge, .gt | .ge, .eq => true
  | _, _ => false

/-- Whether an assignment satisfies the comparisons: each argument has a value and the values stand in the relation. -/
def cmpsOk (e : Env) (cs : List Comp) : Bool :=
  cs.all fun c => match inst e c.a, inst e c.b with
    | some x, some y => holds c.op x y
    | _, _ => false

/-- What the rule derives over P: the consequent's arguments under each assignment the legs leave that satisfies the
comparisons. -/
def derive (P : List Fact) (r : JRule) : List Fact :=
  (envsOf P r.legs).filterMap fun e => if cmpsOk e r.cmps then (r.out.mapM (inst e)).map (r.head, ·) else none

/-! ### What a rule means -/

/-- An argument's value under a total assignment. -/
def ev (σ : Nat → String) : Arg → String
  | .var i => σ i
  | .val c => c

/-- The variables among arguments. -/
def vars (as : List Arg) : List Nat := as.filterMap fun a => match a with | .var i => some i | .val _ => none

/-- Every leg is said, none denied. -/
def Positive (r : JRule) : Prop := ∀ l ∈ r.legs, l.neg = false

/-- Every variable of the consequent and of a comparison occurs in a leg. -/
def Safe (r : JRule) : Prop :=
  (∀ i ∈ vars r.out, ∃ l ∈ r.legs, i ∈ vars l.args) ∧
    ∀ c ∈ r.cmps, ∀ i ∈ vars [c.a, c.b], ∃ l ∈ r.legs, i ∈ vars l.args

def positiveB (r : JRule) : Bool := r.legs.all fun l => !l.neg
def safeB (r : JRule) : Bool :=
  (vars r.out).all (fun i => r.legs.any fun l => (vars l.args).contains i) &&
    r.cmps.all fun c => (vars [c.a, c.b]).all fun i => r.legs.any fun l => (vars l.args).contains i

theorem positiveB_iff (r : JRule) : positiveB r = true ↔ Positive r := by
  simp [positiveB, Positive, List.all_eq_true]

theorem safeB_iff (r : JRule) : safeB r = true ↔ Safe r := by
  simp [safeB, Safe, List.all_eq_true, List.any_eq_true]

/-- A join's legs, the said ones first and then the denied ones, each in the order given: the order a schema
population's joins are read in (Core.Root: readJoins), in which a denied leg reads what the said legs bind. -/
def saidFirst (legs : List Leg) : List Leg := legs.filter (!·.neg) ++ legs.filter (·.neg)

/-- Legs all said are in their said-first order. -/
theorem saidFirst_said {legs : List Leg} (h : ∀ l ∈ legs, l.neg = false) : saidFirst legs = legs := by
  have h1 : legs.filter (!·.neg) = legs := List.filter_eq_self.mpr fun l hl => by simp [h l hl]
  have h2 : legs.filter (·.neg) = [] := List.filter_eq_nil_iff.mpr fun l hl => by simp [h l hl]
  simp only [saidFirst, h1, h2, List.append_nil]

/-- Legs in their said-first order are in it once more. -/
theorem saidFirst_saidFirst (legs : List Leg) : saidFirst (saidFirst legs) = saidFirst legs := by
  have hf : legs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp
  simp [saidFirst, List.filter_append, List.filter_filter, hf]

/-- e' keeps every binding of e. -/
def Ext (e e' : Env) : Prop := ∀ i w, e.lookup i = some w → e'.lookup i = some w

/-- e's bindings are σ's values. -/
def Agrees (σ : Nat → String) (e : Env) : Prop := ∀ i w, e.lookup i = some w → σ i = w

theorem Ext.refl (e : Env) : Ext e e := fun _ _ h => h
theorem Ext.trans {a b c : Env} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := fun i w h => h2 i w (h1 i w h)

theorem lookup_cons (i j : Nat) (v : String) (e : Env) :
    List.lookup j ((i, v) :: e) = if j = i then some v else e.lookup j := by
  by_cases h : j = i
  · subst h; simp [List.lookup]
  · have hb : (j == i) = false := by simp [h]
    simp [List.lookup, hb, h]

theorem ext_cons {e : Env} {i : Nat} {v : String} (h : e.lookup i = none) : Ext e ((i, v) :: e) := by
  intro j w hj
  rw [lookup_cons]
  by_cases hji : j = i
  · subst hji; rw [h] at hj; cases hj
  · simp [hji, hj]

theorem inst_ext {e e' : Env} (h : Ext e e') {a : Arg} {v : String} (ha : inst e a = some v) : inst e' a = some v := by
  cases a with
  | var i => exact h i v ha
  | val c => exact ha

theorem mapM_inst_ext {e e' : Env} (h : Ext e e') :
    ∀ {as : List Arg} {vs : List String}, as.mapM (inst e) = some vs → as.mapM (inst e') = some vs
  | [], vs, ha => ha
  | a :: as, vs, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at ha ⊢
    cases h1 : inst e a with
    | none => rw [h1] at ha; simp at ha
    | some v =>
      cases h2 : as.mapM (inst e) with
      | none => rw [h1, h2] at ha; simp at ha
      | some ws =>
        rw [h1, h2] at ha
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at ha
        rw [inst_ext h h1, mapM_inst_ext h h2]
        simpa using ha

theorem matchArg_sound {e e' : Env} {a : Arg} {v : String} (h : matchArg e a v = some e') :
    Ext e e' ∧ inst e' a = some v := by
  cases a with
  | var i =>
    simp only [matchArg] at h
    split at h
    · rename_i w hw
      split at h
      · rename_i hwv; cases h; subst hwv; exact ⟨Ext.refl e, hw⟩
      · cases h
    · rename_i hn
      cases h
      exact ⟨ext_cons hn, by simp [inst, lookup_cons]⟩
  | val c =>
    simp only [matchArg] at h
    split at h
    · rename_i hc; cases h; subst hc; exact ⟨Ext.refl e, rfl⟩
    · cases h

theorem matchArgs_sound : ∀ {e e' : Env} {as : List Arg} {vs : List String}, matchArgs e as vs = some e' →
    Ext e e' ∧ as.mapM (inst e') = some vs
  | e, e', [], [], h => by simp [matchArgs] at h; subst h; exact ⟨Ext.refl e, rfl⟩
  | e, e', a :: as, v :: vs, h => by
    simp only [matchArgs, Option.bind_eq_bind] at h
    cases h1 : matchArg e a v with
    | none => rw [h1] at h; simp at h
    | some e1 =>
      rw [h1, Option.bind_some] at h
      have ⟨hx1, hv⟩ := matchArg_sound h1
      have ⟨hx2, hvs⟩ := matchArgs_sound h
      refine ⟨hx1.trans hx2, ?_⟩
      simp [List.mapM_cons, inst_ext hx2 hv, hvs]
  | _, _, [], _ :: _, h => by simp [matchArgs] at h
  | _, _, _ :: _, [], h => by simp [matchArgs] at h

/-- The total assignment an assignment gives, unbound variables at the empty value. -/
def total (e : Env) (i : Nat) : String := (e.lookup i).getD ""

theorem map_ev_total {e : Env} : ∀ {as : List Arg} {vs : List String}, as.mapM (inst e) = some vs →
    as.map (ev (total e)) = vs
  | [], vs, h => by simp at h; simp [h]
  | a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases h1 : inst e a with
    | none => rw [h1] at h; simp at h
    | some v =>
      cases h2 : as.mapM (inst e) with
      | none => rw [h1, h2] at h; simp at h
      | some ws =>
        rw [h1, h2] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        have : ev (total e) a = v := by
          cases a with
          | var i => simp [ev, total, show e.lookup i = some v from h1]
          | val c => simp [inst] at h1; simp [ev, h1]
        simp [this, map_ev_total h2]

/-- Arguments whose variables an assignment binds match a fact without extending it. -/
theorem matchArgs_self : ∀ {e : Env} {as : List Arg} {vs : List String} {e' : Env}, boundB e as = true →
    matchArgs e as vs = some e' → e' = e
  | _, [], [], _, _, h => by simp [matchArgs] at h; exact h.symm
  | _, [], _ :: _, _, _, h => by simp [matchArgs] at h
  | _, _ :: _, [], _, _, h => by simp [matchArgs] at h
  | e, a :: as, v :: vs, e', hb, h => by
    simp only [boundB, List.all_cons, Bool.and_eq_true] at hb
    have he1 : matchArg e a v = some e ∨ matchArg e a v = none := by
      cases a with
      | var i =>
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb.1
        by_cases hwv : w = v <;> simp [matchArg, hw, hwv]
      | val c => by_cases hc : c = v <;> simp [matchArg, hc]
    simp only [matchArgs] at h
    rcases he1 with he1 | he1 <;> rw [he1] at h
    · exact matchArgs_self hb.2 h
    · simp at h

theorem mem_step_pos {P : List Fact} {envs : List Env} {l : Leg} (hl : l.neg = false) {e1 : Env} :
    e1 ∈ step P envs l ↔ ∃ e ∈ envs, ∃ v ∈ ofType P l.ft, matchArgs e l.args v = some e1 := by
  simp only [step, hl, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  by_cases hb : boundB e l.args = true
  · simp only [hb, ↓reduceIte]
    constructor
    · intro h
      split at h
      · rename_i ha
        obtain ⟨v, hv, hs⟩ := List.any_eq_true.mp ha
        obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hs
        have h1 : e1 = e := List.mem_singleton.mp h
        have h2 : e' = e := matchArgs_self hb he'
        subst h1 h2
        exact ⟨v, hv, he'⟩
      · simp at h
    · rintro ⟨v, hv, hm⟩
      have he := matchArgs_self hb hm
      subst he
      rw [if_pos (List.any_eq_true.mpr ⟨v, hv, by simp [hm]⟩)]
      exact List.mem_singleton_self _
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]

/-- Every assignment the legs leave extends one it started from, and makes each leg a fact of P. -/
theorem fold_sound {P : List Fact} : ∀ (legs : List Leg) (envs : List Env), (∀ l ∈ legs, l.neg = false) →
    ∀ e' ∈ legs.foldl (step P) envs, ∃ e ∈ envs, Ext e e' ∧
      ∀ l ∈ legs, ∃ v, l.args.mapM (inst e') = some v ∧ (l.ft, v) ∈ P
  | [], envs, _, e', h => ⟨e', h, Ext.refl e', by simp⟩
  | l :: ls, envs, hp, e', h => by
    have hl := hp l List.mem_cons_self
    obtain ⟨e1, he1, hx, hall⟩ := fold_sound ls (step P envs l) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) e' h
    obtain ⟨e, he, v, hv, hm⟩ := (mem_step_pos hl).mp he1
    have ⟨hx0, hvs⟩ := matchArgs_sound hm
    refine ⟨e, he, hx0.trans hx, ?_⟩
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact ⟨v, mapM_inst_ext hx hvs, mem_ofType.mp hv⟩
    · exact hall x hx'

theorem matchArg_complete {σ : Nat → String} {e : Env} (h : Agrees σ e) (a : Arg) :
    ∃ e', matchArg e a (ev σ a) = some e' ∧ Agrees σ e' ∧ Ext e e' ∧ ∀ i, a = .var i → (e'.lookup i).isSome := by
  cases a with
  | var i =>
    cases hl : e.lookup i with
    | some w =>
      have hw := h i w hl
      refine ⟨e, by simp [matchArg, hl, ev, hw], h, Ext.refl e, ?_⟩
      intro j hj; cases hj; simp [hl]
    | none =>
      refine ⟨(i, σ i) :: e, by simp [matchArg, hl, ev], ?_, ext_cons hl, ?_⟩
      · intro j w hj
        rw [lookup_cons] at hj
        by_cases hji : j = i
        · subst hji; simp at hj; exact hj
        · simp [hji] at hj; exact h j w hj
      · intro j hj; cases hj; simp [lookup_cons]
  | val c => exact ⟨e, by simp [matchArg, ev], h, Ext.refl e, by intro j hj; cases hj⟩

theorem matchArgs_complete {σ : Nat → String} : ∀ {e : Env}, Agrees σ e → ∀ (as : List Arg),
    ∃ e', matchArgs e as (as.map (ev σ)) = some e' ∧ Agrees σ e' ∧ Ext e e' ∧ ∀ i ∈ vars as, (e'.lookup i).isSome
  | e, h, [] => ⟨e, rfl, h, Ext.refl e, by simp [vars]⟩
  | e, h, a :: as => by
    obtain ⟨e1, h1, ha1, hx1, hb1⟩ := matchArg_complete h a
    obtain ⟨e2, h2, ha2, hx2, hb2⟩ := matchArgs_complete ha1 as
    refine ⟨e2, by simp [matchArgs, h1, h2], ha2, hx1.trans hx2, ?_⟩
    intro i hi
    simp only [vars, List.filterMap_cons] at hi
    cases a with
    | var j =>
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb1 i rfl)
        simp [hx2 i w hw]
      · exact hb2 i hi
    | val c => exact hb2 i hi

/-- From an assignment that agrees with σ, the legs leave one that agrees with σ and binds every leg's variables. -/
theorem fold_complete {P : List Fact} {σ : Nat → String} : ∀ (legs : List Leg) (envs : List Env),
    (∀ l ∈ legs, l.neg = false) → (∀ l ∈ legs, (l.ft, l.args.map (ev σ)) ∈ P) →
    ∀ e ∈ envs, Agrees σ e → ∃ e' ∈ legs.foldl (step P) envs, Agrees σ e' ∧ Ext e e' ∧
      ∀ l ∈ legs, ∀ i ∈ vars l.args, (e'.lookup i).isSome
  | [], envs, _, _, e, he, ha => ⟨e, he, ha, Ext.refl e, by simp⟩
  | l :: ls, envs, hp, hh, e, he, ha => by
    have hl := hp l List.mem_cons_self
    obtain ⟨e1, hm, ha1, hx1, hb1⟩ := matchArgs_complete ha l.args
    have he1 : e1 ∈ step P envs l :=
      (mem_step_pos hl).mpr ⟨e, he, _, mem_ofType.mpr (hh l List.mem_cons_self), hm⟩
    obtain ⟨e2, he2, ha2, hx2, hb2⟩ := fold_complete ls (step P envs l)
      (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (fun x hx => hh x (List.mem_cons_of_mem _ hx)) e1 he1 ha1
    refine ⟨e2, he2, ha2, hx1.trans hx2, ?_⟩
    intro x hx i hi
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb1 i hi)
      simp [hx2 i w hw]
    · exact hb2 x hx i hi

theorem mapM_inst_bound {σ : Nat → String} {e : Env} (ha : Agrees σ e) :
    ∀ (as : List Arg), (∀ i ∈ vars as, (e.lookup i).isSome) → as.mapM (inst e) = some (as.map (ev σ))
  | [], _ => rfl
  | a :: as, hb => by
    have hrest := mapM_inst_bound ha as (fun i hi => hb i (by
      simp only [vars, List.filterMap_cons]; cases a <;> simp_all [vars]))
    cases a with
    | var i =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb i (by simp [vars]))
      simp [List.mapM_cons, inst, hw, hrest, ev, ha i w hw]
    | val c => simp [List.mapM_cons, inst, hrest, ev]

/-- What a rule means: over P it derives exactly the consequent's arguments under each assignment that makes every leg
a fact of P (the conjunctive query its sentence says), for a rule whose legs are said and whose consequent's
variables each occur in a leg. -/
theorem ev_total_of_inst {e : Env} {a : Arg} {x : String} (h : inst e a = some x) : ev (total e) a = x := by
  cases a with
  | var i => simp [ev, total, show e.lookup i = some x from h]
  | val c => simp [inst] at h; simp [ev, h]

theorem inst_bound {σ : Nat → String} {e : Env} (ha : Agrees σ e) (a : Arg) (hb : ∀ i ∈ vars [a], (e.lookup i).isSome) :
    inst e a = some (ev σ a) := by
  have := mapM_inst_bound ha [a] hb
  simp only [List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil] at this
  cases h : inst e a with
  | none => rw [h] at this; simp at this
  | some x => rw [h] at this; simp at this; rw [this]

theorem cmpsOk_sound {e : Env} {cs : List Comp} (h : cmpsOk e cs = true) :
    ∀ c ∈ cs, holds c.op (ev (total e) c.a) (ev (total e) c.b) = true := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  revert this
  cases ha : inst e c.a with
  | none => simp
  | some x =>
    cases hb : inst e c.b with
    | none => simp
    | some y => simp only; intro hh; rw [ev_total_of_inst ha, ev_total_of_inst hb]; exact hh

theorem vars_pair {a b : Arg} {i : Nat} : i ∈ vars [a] → i ∈ vars [a, b] := by
  cases a <;> cases b <;> simp [vars] <;> omega

theorem vars_pair' {a b : Arg} {i : Nat} : i ∈ vars [b] → i ∈ vars [a, b] := by
  cases a <;> cases b <;> simp [vars] <;> omega

/-- What a rule means: over P it derives exactly the consequent's arguments under each assignment that makes every leg
a fact of P and satisfies every comparison (the conjunctive query its sentence says), for a rule whose legs are said
and whose consequent's and comparisons' variables each occur in a leg. -/
theorem mem_derive {P : List Fact} {r : JRule} (hp : Positive r) (hs : Safe r) (f : Fact) :
    f ∈ derive P r ↔ ∃ σ : Nat → String, (∀ l ∈ r.legs, (l.ft, l.args.map (ev σ)) ∈ P) ∧
      (∀ c ∈ r.cmps, holds c.op (ev σ c.a) (ev σ c.b) = true) ∧ f = (r.head, r.out.map (ev σ)) := by
  constructor
  · intro h
    simp only [derive, List.mem_filterMap] at h
    obtain ⟨e', he', hf⟩ := h
    split at hf
    · rename_i hc
      simp only [Option.map_eq_some_iff] at hf
      obtain ⟨vs, hvs, rfl⟩ := hf
      obtain ⟨e0, _, _, hall⟩ := fold_sound r.legs [[]] hp e' he'
      refine ⟨total e', ?_, cmpsOk_sound hc, by rw [map_ev_total hvs]⟩
      intro l hl
      obtain ⟨v, hv, hP⟩ := hall l hl
      rw [map_ev_total hv]; exact hP
    · cases hf
  · rintro ⟨σ, hl, hcs, rfl⟩
    obtain ⟨e', he', ha', _, hb'⟩ := fold_complete r.legs [[]] hp hl [] (List.mem_singleton_self _)
      (by intro i w h; simp at h)
    have bound : ∀ (a : Arg) (c : Comp), c ∈ r.cmps → (∀ i ∈ vars [a], i ∈ vars [c.a, c.b]) →
        inst e' a = some (ev σ a) := by
      intro a c hc hsub
      apply inst_bound ha' a
      intro i hi
      obtain ⟨l, hlm, hil⟩ := hs.2 c hc i (hsub i hi)
      exact hb' l hlm i hil
    have hok : cmpsOk e' r.cmps = true := by
      apply List.all_eq_true.mpr
      intro c hc
      rw [bound c.a c hc (fun i hi => vars_pair hi), bound c.b c hc (fun i hi => vars_pair' hi)]
      exact hcs c hc
    simp only [derive, List.mem_filterMap]
    refine ⟨e', he', ?_⟩
    rw [if_pos hok, mapM_inst_bound ha' r.out ?_]
    · rfl
    intro i hi
    obtain ⟨l, hlm, hil⟩ := hs.1 i hi
    exact hb' l hlm i hil

/-- More facts derive no fewer. -/
theorem derive_mono {P Q : List Fact} {r : JRule} (hp : Positive r) (hs : Safe r) (h : Sub P Q) :
    Sub (derive P r) (derive Q r) := by
  intro f hf
  obtain ⟨σ, hl, hc, rfl⟩ := (mem_derive hp hs f).mp hf
  exact (mem_derive hp hs _).mpr ⟨σ, fun l hm => h _ (hl l hm), hc, rfl⟩

/-! ### A denied leg over a fact type no rule derives

A denied leg derives fewer facts from more of its fact type, so a rule with one is not monotone in the population. It
is monotone in the rest: more facts derive no fewer where, of each fact type the rule denies, the larger population
holds no more (derive_mono_denied). And whatever its legs, a derived fact's values are values of the population's
facts or values its consequent names (derive_vals), so the rules stay among the candidates. -/

/-- Every denied leg's fact type is one no rule derives, so its population is fixed while the rules run. -/
def DeniedFixed (R : List JRule) : Prop := ∀ r ∈ R, ∀ l ∈ r.legs, l.neg = true → ∀ r' ∈ R, r'.head ≠ l.ft

/-- DeniedFixed, decided. -/
def deniedFixedB (R : List JRule) : Bool :=
  R.all fun r => r.legs.all fun l => !l.neg || R.all fun r' => r'.head != l.ft

theorem deniedFixedB_iff (R : List JRule) : deniedFixedB R = true ↔ DeniedFixed R := by
  simp only [deniedFixedB, DeniedFixed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
  constructor
  · intro h r hr l hl hn r' hr'
    rcases h r hr l hl with h | h
    · rw [hn] at h; cases h
    · exact h r' hr'
  · intro h r hr l hl
    cases hn : l.neg with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h r hr l hl hn)

/-- Of each fact type a rule denies, Q holds only facts P holds. -/
def DeniedIn (R : List JRule) (P Q : List Fact) : Prop :=
  ∀ r ∈ R, ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ P

theorem step_mono {P Q : List Fact} {l : Leg} {E E' : List Env} (hPQ : Sub P Q)
    (hn : l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ P) (hE : Sub E E') :
    Sub (step P E l) (step Q E' l) := by
  intro e he
  cases hneg : l.neg with
  | true =>
    simp only [step, hneg, ↓reduceIte, List.mem_filter, List.all_eq_true] at he ⊢
    exact ⟨hE e he.1, fun v hv => he.2 v (mem_ofType.mpr (hn hneg v (mem_ofType.mp hv)))⟩
  | false =>
    obtain ⟨e0, he0, v, hv, hm⟩ := (mem_step_pos hneg).mp he
    exact (mem_step_pos hneg).mpr ⟨e0, hE e0 he0, v, mem_ofType.mpr (hPQ _ (mem_ofType.mp hv)), hm⟩

theorem fold_mono {P Q : List Fact} (hPQ : Sub P Q) : ∀ (legs : List Leg) (E E' : List Env),
    (∀ l ∈ legs, l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ P) → Sub E E' →
    Sub (legs.foldl (step P) E) (legs.foldl (step Q) E')
  | [], _, _, _, hE => hE
  | l :: ls, E, E', hn, hE => by
    simp only [List.foldl_cons]
    exact fold_mono hPQ ls _ _ (fun l' hl' => hn l' (List.mem_cons_of_mem _ hl'))
      (step_mono hPQ (hn l (by simp)) hE)

/-- More facts derive no fewer, where of each fact type the rule denies the larger holds no more. -/
theorem derive_mono_denied {P Q : List Fact} {r : JRule} (hPQ : Sub P Q)
    (hn : ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ P) :
    Sub (derive P r) (derive Q r) := by
  intro f hf
  simp only [derive, envsOf, List.mem_filterMap] at hf ⊢
  obtain ⟨e, he, hf⟩ := hf
  exact ⟨e, fold_mono hPQ r.legs _ _ hn (Sub.refl _) e he, hf⟩

theorem step_mono_on {P Q : List Fact} {l : Leg} {E E' : List Env}
    (hs : l.neg = false → ∀ v, (l.ft, v) ∈ P → (l.ft, v) ∈ Q)
    (hn : l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ P) (hE : Sub E E') :
    Sub (step P E l) (step Q E' l) := by
  intro e he
  cases hneg : l.neg with
  | true =>
    simp only [step, hneg, ↓reduceIte, List.mem_filter, List.all_eq_true] at he ⊢
    exact ⟨hE e he.1, fun v hv => he.2 v (mem_ofType.mpr (hn hneg v (mem_ofType.mp hv)))⟩
  | false =>
    obtain ⟨e0, he0, v, hv, hm⟩ := (mem_step_pos hneg).mp he
    exact (mem_step_pos hneg).mpr ⟨e0, hE e0 he0, v, mem_ofType.mpr (hs hneg _ (mem_ofType.mp hv)), hm⟩

theorem fold_mono_on {P Q : List Fact} : ∀ (legs : List Leg) (E E' : List Env),
    (∀ l ∈ legs, l.neg = false → ∀ v, (l.ft, v) ∈ P → (l.ft, v) ∈ Q) →
    (∀ l ∈ legs, l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ P) → Sub E E' →
    Sub (legs.foldl (step P) E) (legs.foldl (step Q) E')
  | [], _, _, _, _, hE => hE
  | l :: ls, E, E', hs, hn, hE => by
    simp only [List.foldl_cons]
    exact fold_mono_on ls _ _ (fun l' hl' => hs l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hn l' (List.mem_cons_of_mem _ hl')) (step_mono_on (hs l (by simp)) (hn l (by simp)) hE)

/-- A join reads a population only through the facts of its legs' fact types: two populations that hold the same facts
of each, in the same order, derive the same facts in the same order. -/
theorem derive_congr {P Q : List Fact} {r : JRule} (h : ∀ l ∈ r.legs, ofType P l.ft = ofType Q l.ft) :
    derive P r = derive Q r := by
  have hf : ∀ (legs : List Leg) (E : List Env), (∀ l ∈ legs, ofType P l.ft = ofType Q l.ft) →
      legs.foldl (step P) E = legs.foldl (step Q) E := by
    intro legs
    induction legs with
    | nil => intro _ _; rfl
    | cons l ls ih =>
      intro E h
      simp only [List.foldl_cons]
      have hl : step P E l = step Q E l := by simp only [step, h l (by simp)]
      rw [hl]
      exact ih _ fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
  simp only [derive, envsOf, hf r.legs [[]] h]

/-- A join reads only the facts of its legs' fact types: where, of each fact type it says, the one population holds no
fact the other lacks, and of each it denies the other holds none the one lacks, the other derives no fewer. -/
theorem derive_mono_on {P Q : List Fact} {r : JRule}
    (hs : ∀ l ∈ r.legs, l.neg = false → ∀ v, (l.ft, v) ∈ P → (l.ft, v) ∈ Q)
    (hn : ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ P) :
    Sub (derive P r) (derive Q r) := by
  intro f hf
  simp only [derive, envsOf, List.mem_filterMap] at hf ⊢
  obtain ⟨e, he, hf⟩ := hf
  exact ⟨e, fold_mono_on r.legs _ _ hs hn (Sub.refl _) e he, hf⟩

/-- Two populations that hold the same facts of each fact type a join reads derive the same facts by it. -/
theorem derive_on {P Q : List Fact} {r : JRule} (h : ∀ l ∈ r.legs, ∀ v, (l.ft, v) ∈ P ↔ (l.ft, v) ∈ Q) :
    Sub (derive P r) (derive Q r) ∧ Sub (derive Q r) (derive P r) :=
  ⟨derive_mono_on (fun l hl _ v hv => (h l hl v).mp hv) (fun l hl _ v hv => (h l hl v).mpr hv),
    derive_mono_on (fun l hl _ v hv => (h l hl v).mpr hv) (fun l hl _ v hv => (h l hl v).mp hv)⟩

/-- Each value an assignment binds is a value of some fact of P. -/
def Bound (P : List Fact) (e : Env) : Prop := ∀ i w, e.lookup i = some w → ∃ g ∈ P, w ∈ g.2

theorem matchArg_bound {P : List Fact} {e e' : Env} {a : Arg} {v : String} {g : Fact} (hg : g ∈ P) (hv : v ∈ g.2)
    (hb : Bound P e) (h : matchArg e a v = some e') : Bound P e' := by
  cases a with
  | var i =>
    simp only [matchArg] at h
    split at h
    · split at h
      · cases h; exact hb
      · cases h
    · cases h
      intro j w hj
      simp only [List.lookup] at hj
      split at hj
      · cases hj; exact ⟨g, hg, hv⟩
      · exact hb j w hj
  | val c =>
    simp only [matchArg] at h
    split at h
    · cases h; exact hb
    · cases h

theorem matchArgs_bound {P : List Fact} {g : Fact} (hg : g ∈ P) : ∀ {e e' : Env} {as : List Arg} {vs : List String},
    (∀ v ∈ vs, v ∈ g.2) → Bound P e → matchArgs e as vs = some e' → Bound P e'
  | e, e', [], [], _, hb, h => by simp only [matchArgs, Option.some.injEq] at h; subst h; exact hb
  | e, e', a :: as, v :: vs, hvs, hb, h => by
    simp only [matchArgs] at h
    cases h1 : matchArg e a v with
    | none => rw [h1] at h; simp at h
    | some e1 =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      exact matchArgs_bound hg (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        (matchArg_bound hg (hvs v (by simp)) hb h1) h
  | _, _, [], _ :: _, _, _, h => by simp [matchArgs] at h
  | _, _, _ :: _, [], _, _, h => by simp [matchArgs] at h

theorem fold_bound {P : List Fact} : ∀ (legs : List Leg) (E : List Env), (∀ e ∈ E, Bound P e) →
    ∀ e ∈ legs.foldl (step P) E, Bound P e
  | [], _, h => h
  | l :: ls, E, h => by
    simp only [List.foldl_cons]
    apply fold_bound ls
    intro e he
    cases hneg : l.neg with
    | true =>
      simp only [step, hneg, ↓reduceIte, List.mem_filter] at he
      exact h e he.1
    | false =>
      obtain ⟨e0, he0, v, hv, hm⟩ := (mem_step_pos hneg).mp he
      exact matchArgs_bound (mem_ofType.mp hv) (fun w hw => hw) (h e0 he0) hm

theorem mapM_inst_mem {e : Env} : ∀ {as : List Arg} {vs : List String}, as.mapM (inst e) = some vs →
    ∀ x ∈ vs, ∃ a ∈ as, inst e a = some x
  | [], vs, h, x, hx => by simp at h; subst h; simp at hx
  | a :: as, vs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases h1 : inst e a with
    | none => rw [h1] at h; simp at h
    | some v =>
      cases h2 : as.mapM (inst e) with
      | none => rw [h1, h2] at h; simp at h
      | some ws =>
        rw [h1, h2] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨a, by simp, h1⟩
        · obtain ⟨b, hb, hbx⟩ := mapM_inst_mem h2 x hx
          exact ⟨b, List.mem_cons_of_mem _ hb, hbx⟩

/-- A derived fact's values are values of facts of P, or values the consequent names. -/
theorem derive_vals {P : List Fact} {r : JRule} {f : Fact} (hf : f ∈ derive P r) :
    ∀ x ∈ f.2, (∃ g ∈ P, x ∈ g.2) ∨ .val x ∈ r.out := by
  simp only [derive, envsOf, List.mem_filterMap] at hf
  obtain ⟨e, he, hf⟩ := hf
  have hb := fold_bound r.legs [[]] (by intro e he i w hw; simp at he; subst he; simp at hw) e he
  split at hf
  · cases hm : r.out.mapM (inst e) with
    | none => rw [hm] at hf; simp at hf
    | some vs =>
      rw [hm] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      intro x hx
      obtain ⟨a, ha, hax⟩ := mapM_inst_mem hm x hx
      cases a with
      | var i => exact Or.inl (hb i x hax)
      | val c => simp only [inst, Option.some.injEq] at hax; subst hax; exact Or.inr ha
  · cases hf

/-! ### The rules of a schema as Lemma 1's operator -/

/-- What the rules derive over P, among the candidates U. -/
def joinRule (U : List Fact) (rs : List JRule) (P : List Fact) : List Fact :=
  (rs.flatMap (derive P)).filter fun f => decide (f ∈ U)

/-- Rules that Lemma 1 takes: every leg said, every consequent variable in a leg. -/
def Ok (rs : List JRule) : Prop := ∀ r ∈ rs, Positive r ∧ Safe r

theorem joinRule_mono (U : List Fact) {rs : List JRule} (hok : Ok rs) :
    ∀ P Q, Sub P Q → Sub (joinRule U rs P) (joinRule U rs Q) := by
  intro P Q h f hf
  simp only [joinRule, List.mem_filter, List.mem_flatMap] at hf ⊢
  obtain ⟨⟨r, hr, hd⟩, hu⟩ := hf
  exact ⟨⟨r, hr, derive_mono (hok r hr).1 (hok r hr).2 h f hd⟩, hu⟩

theorem joinRule_bounded (U : List Fact) (rs : List JRule) : ∀ P, Sub (joinRule U rs P) U := by
  intro P f hf
  simp only [joinRule, List.mem_filter, decide_eq_true_eq] at hf
  exact hf.2

/-- The rules as Lemma 1's operator over the candidates. -/
def joinOp (U : List Fact) (rs : List JRule) (hok : Ok rs) : Operator U :=
  ofRule U (joinRule U rs) (joinRule_mono U hok) (joinRule_bounded U rs)

/-- The derived population: Lemma 1's least model of the rules above P. -/
def model (U : List Fact) (rs : List JRule) (hok : Ok rs) (P : List Fact) : List Fact := lfp (joinOp U rs hok) P

/-- A population is closed under the rules exactly when their subset constraints have no violation: the sentence
read as a rule and read as a constraint. -/
theorem closed_iff_no_violations (U : List Fact) (rs : List JRule) (hok : Ok rs) (P : List Fact) :
    Fixed (joinOp U rs hok) P ↔ subsetViolations (joinRule U rs) P = [] :=
  fixed_iff_no_violations U _ _ _ P

/-- Lemma 1 for the rules: the model holds P, is closed, stays among the candidates, and lies below every closed set
above P. -/
theorem model_spec (U : List Fact) (rs : List JRule) (hok : Ok rs) (P : List Fact) (hP : Sub P U) :
    Fixed (joinOp U rs hok) (model U rs hok P) ∧ Sub P (model U rs hok P) ∧ Sub (model U rs hok P) U ∧
      ∀ Q, Sub P Q → Fixed (joinOp U rs hok) Q → Sub (model U rs hok P) Q :=
  lfp_spec _ P hP

/-- An iff's other direction, the equality constraint's: the consequent's facts the legs do not reach. -/
def eqViolations (P : List Fact) (r : JRule) : List Fact :=
  (ofType P r.head).filterMap fun v => if (r.head, v) ∈ derive P r then none else some (r.head, v)

theorem eqViolations_nil {P : List Fact} {r : JRule} :
    eqViolations P r = [] ↔ ∀ v, (r.head, v) ∈ P → (r.head, v) ∈ derive P r := by
  simp only [eqViolations, List.filterMap_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Classical.not_not]
  exact ⟨fun h v hv => h v (mem_ofType.mpr hv), fun h v hv => h v (mem_ofType.mp hv)⟩

/-! ### The two-leg chain is a join -/

/-- A r C if A p B and B q C, as a join. -/
def chainJ (p q r : String) : JRule :=
  { head := r, out := [.var 0, .var 2], legs := [⟨p, [.var 0, .var 1], false⟩, ⟨q, [.var 1, .var 2], false⟩] }

theorem mem_joinSpec {P : List Fact} {p q : String} (hp : Binary P p) (hq : Binary P q) (a c : String) :
    (a, c) ∈ joinSpec P p q ↔ ∃ b, (p, [a, b]) ∈ P ∧ (q, [b, c]) ∈ P := by
  simp only [joinSpec, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    match x, y, hp x hx, hq y hy with
    | [a', b], [b', c'], _, _ =>
      simp only at hxy
      split at hxy
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        have : b = b' := by simpa using hb
        subst this
        exact ⟨b, mem_ofType.mp hx, mem_ofType.mp hy⟩
      · cases hxy
  · rintro ⟨b, h1, h2⟩
    exact ⟨[a, b], mem_ofType.mpr h1, [b, c], mem_ofType.mpr h2, by simp⟩

theorem chain_derive {P : List Fact} {p q r : String} (hp : Binary P p) (hq : Binary P q) (f : Fact) :
    f ∈ derive P (chainJ p q r) ↔ f ∈ (joinSpec P p q).map fun ac => (r, [ac.1, ac.2]) := by
  rw [mem_derive (by simp [Positive, chainJ]) (by
    refine ⟨?_, by simp [chainJ]⟩
    intro i hi
    simp [chainJ, vars] at hi
    rcases hi with rfl | rfl
    · exact ⟨⟨p, [.var 0, .var 1], false⟩, by simp [chainJ], by simp [vars]⟩
    · exact ⟨⟨q, [.var 1, .var 2], false⟩, by simp [chainJ], by simp [vars]⟩)]
  have hnc : (chainJ p q r).cmps = [] := rfl
  simp only [hnc, List.not_mem_nil, false_implies, implies_true, true_and]
  simp only [List.mem_map]
  constructor
  · rintro ⟨σ, hl, rfl⟩
    have h1 := hl _ (by simp [chainJ] : (⟨p, [.var 0, .var 1], false⟩ : Leg) ∈ (chainJ p q r).legs)
    have h2 := hl _ (by simp [chainJ] : (⟨q, [.var 1, .var 2], false⟩ : Leg) ∈ (chainJ p q r).legs)
    exact ⟨(σ 0, σ 2), (mem_joinSpec hp hq _ _).mpr ⟨σ 1, by simpa [ev] using h1, by simpa [ev] using h2⟩,
      by simp [chainJ, ev]⟩
  · rintro ⟨⟨a, c⟩, hac, rfl⟩
    obtain ⟨b, h1, h2⟩ := (mem_joinSpec hp hq a c).mp hac
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, ?_, by simp [chainJ, ev]⟩
    intro l hl
    simp [chainJ] at hl
    rcases hl with rfl | rfl <;> simpa [ev]

end Core.Join
