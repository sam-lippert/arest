import LambdaHost.Core.Fixpoint
import LambdaHost.Core.Readings
/-
A RULE'S "AND" IS A JOIN LEG. A FORML 2 rule (Verbalization.Obj.drule) says its consequent if, or iff, its antecedents:
read as a constraint, what the antecedents' legs reach together, projected onto the consequent's roles, is among the
consequent's facts (if: a subset constraint), or is exactly them (iff: an equality constraint); read as a rule, it is
what derives the consequent (Finiteness, "One sentence, two enforcements"). Each antecedent is a leg over its fact
type; a role term said again (the same noun and subscript, introduced by "some" and taken up by "that") is a join
column; a quoted value selects; a denied antecedent ("it is not true that") is a minus.

JRule is that join: legs of arguments, each a variable or a value, and the consequent's arguments. Its meaning is the
conjunctive query's: a fact is derived exactly when some assignment of values to the variables makes every leg a fact
of the population and the fact is the consequent's arguments under it (mem_derive, for a rule whose legs are said and
whose consequent's variables each occur in a leg). Evaluation (derive) joins leg by leg, extending partial
assignments, which is what a host runs; mem_derive is what it means.

So a rule is monotone in the population (derive_mono), and the rules of a schema, kept among the candidates, are an
Operator of Lemma 1 (joinOp): its least model is the derived population, and a population is closed under the rules
exactly when the subset constraints have no violation (closed_iff_no_violations). The two-leg chain the core compiled
before (A r C if A p B and B q C, Create.derivedOf) is one such join (chain_derive).

jruleOf compiles a parsed rule: its atoms' readings name the fact types (Readings.ftKey, or an alternate reading's
primary with its roles placed), each term's noun and subscript name its variable, and a quoted value is a value. An
atom that says one instance is another ("that Patient is some Person") joins the two terms as one variable
and is a leg over the more specific noun's population: an instance is an instance of its type and of every supertype,
and every instance is an Object Type Instance, so where the two nouns are related by subtyping, or one is Object Type
Instance, being both is being in the more specific one. An object type's population is the leg's fact type, a fact
for each instance (typeKey). An antecedent in a reading no fact type declares, saying a comparison between two roles
("Timestamp1 < Timestamp2", "is at most", "exceeds"), is a comparison the assignment's values must satisfy, and a
denied one is the complement; values compare as numbers where both are decimal numerals, else as text.
-/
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

/-- One leg joined in: each assignment extended by each fact the leg matches; a denied leg keeps the assignments no
fact of its type matches (a minus). -/
def step (P : List Fact) (envs : List Env) (l : Leg) : List Env :=
  if l.neg then envs.filter fun e => (ofType P l.ft).all fun v => (matchArgs e l.args v).isNone
  else envs.flatMap fun e => (ofType P l.ft).filterMap (matchArgs e l.args)

/-- The assignments every leg's join leaves. -/
def envsOf (P : List Fact) (legs : List Leg) : List Env := legs.foldl (step P) [[]]

/-- An argument's value under an assignment. -/
def inst (e : Env) : Arg → Option String
  | .var i => e.lookup i
  | .val c => some c

/-- A decimal numeral's value as an integer and a power of ten: "2.50" is (250, 2). -/
def decimal? (s : String) : Option (Int × Nat) :=
  let cs := s.toList
  let (neg, ds) := if cs.head? == some '-' then (true, cs.drop 1) else (false, cs)
  let i := ds.takeWhile Char.isDigit
  let f := match ds.drop i.length with
    | [] => some []
    | '.' :: f => if !f.isEmpty && f.all Char.isDigit then some f else none
    | _ => none
  match f with
  | some f =>
    if i.isEmpty then none
    else
      let m : Int := (String.ofList (i ++ f)).toNat!
      some (if neg then -m else m, f.length)
  | none => none

/-- How two values compare: as numbers where both are decimal numerals, else as text (an ISO date or timestamp orders
as its text does). -/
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

theorem mem_step_pos {P : List Fact} {envs : List Env} {l : Leg} (hl : l.neg = false) {e1 : Env} :
    e1 ∈ step P envs l ↔ ∃ e ∈ envs, ∃ v ∈ ofType P l.ft, matchArgs e l.args v = some e1 := by
  simp [step, hl, List.mem_flatMap, List.mem_filterMap]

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
    f ∈ derive P (chainJ p q r) ↔ f ∈ derivedOf P (p, q, r) := by
  rw [mem_derive (by simp [Positive, chainJ]) (by
    refine ⟨?_, by simp [chainJ]⟩
    intro i hi
    simp [chainJ, vars] at hi
    rcases hi with rfl | rfl
    · exact ⟨⟨p, [.var 0, .var 1], false⟩, by simp [chainJ], by simp [vars]⟩
    · exact ⟨⟨q, [.var 1, .var 2], false⟩, by simp [chainJ], by simp [vars]⟩)]
  have hnc : (chainJ p q r).cmps = [] := rfl
  simp only [hnc, List.not_mem_nil, false_implies, implies_true, true_and]
  simp only [derivedOf, List.mem_map]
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

/-! ### Alternate readings

A fact type declared "A R B / B S A" says the same roles in each reading, in another order. A fact said in an alternate
names the fact of the primary's order: p takes each of the alternate's positions to the primary's (its noun's role,
where a noun repeats the last not yet taken, as an inverse reading of a ring reverses), and q is its inverse. Both are
checked when they are built (permB, and each position's noun the same in both readings), and then saying a fact in
the alternate and placing it in the primary's order are inverses (alt_fact): the values said in the alternate name
exactly one fact of the fact type, and saying that fact in the alternate gives those values back. -/

/-- The values in the primary's order of values said in the alternate's: the j-th is the one said at q's j-th. -/
def toPrim {β : Type} [Inhabited β] (q : List Nat) (vs : List β) : List β := q.map fun k => vs[k]?.getD default

/-- A fact's values said in the alternate's order: the k-th is the fact's at p's k-th. -/
def toAlt {β : Type} [Inhabited β] (p : List Nat) (f : List β) : List β := p.map fun j => f[j]?.getD default

/-- p and q are inverse permutations of n positions. -/
def permB (n : Nat) (p q : List Nat) : Bool :=
  p.length == n && q.length == n &&
    (List.range n).all (fun k => match p[k]? with | some j => q[j]? == some k | none => false) &&
    (List.range n).all (fun j => match q[j]? with | some k => p[k]? == some j | none => false)

theorem permB_spec {n : Nat} {p q : List Nat} (h : permB n p q = true) :
    p.length = n ∧ q.length = n ∧ (∀ k (hk : k < p.length), q[p[k]]? = some k) ∧
      (∀ j (hj : j < q.length), p[q[j]]? = some j) := by
  simp only [permB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hp, hq⟩, h1⟩, h2⟩ := h
  refine ⟨hp, hq, ?_, ?_⟩
  · intro k hk
    have := h1 k (hp ▸ hk)
    rw [List.getElem?_eq_getElem hk] at this
    simpa using this
  · intro j hj
    have := h2 j (hq ▸ hj)
    rw [List.getElem?_eq_getElem hj] at this
    simpa using this

theorem lt_of_getElem?_some {β : Type} {l : List β} {i : Nat} {x : β} (h : l[i]? = some x) : i < l.length := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · exact hi
  · rw [List.getElem?_eq_none hi] at h; cases h

/-- Placing the values in the primary's order and saying them in the alternate's gives them back. -/
theorem toAlt_toPrim {β : Type} [Inhabited β] {n : Nat} {p q : List Nat} (h : permB n p q = true) {vs : List β}
    (hv : vs.length = n) : toAlt p (toPrim q vs) = vs := by
  obtain ⟨hp, hq, h1, _⟩ := permB_spec h
  apply List.ext_getElem (by simp [toAlt, hp, hv])
  intro k hk _
  have hk : k < p.length := by simpa [toAlt] using hk
  simp only [toAlt, List.getElem_map]
  have hqk := h1 k hk
  have hj : p[k] < q.length := lt_of_getElem?_some hqk
  rw [List.getElem?_eq_getElem hj] at hqk
  simp only [Option.some.injEq] at hqk
  simp [toPrim, List.getElem?_eq_getElem hj, hqk, List.getElem?_eq_getElem (show k < vs.length by omega)]

/-- Saying a fact in the alternate's order and placing it in the primary's gives the fact back. -/
theorem toPrim_toAlt {β : Type} [Inhabited β] {n : Nat} {p q : List Nat} (h : permB n p q = true) {f : List β}
    (hf : f.length = n) : toPrim q (toAlt p f) = f := by
  obtain ⟨hp, hq, _, h2⟩ := permB_spec h
  apply List.ext_getElem (by simp [toPrim, hq, hf])
  intro j hj _
  have hj : j < q.length := by simpa [toPrim] using hj
  simp only [toPrim, List.getElem_map]
  have hpj := h2 j hj
  have hk : q[j] < p.length := lt_of_getElem?_some hpj
  rw [List.getElem?_eq_getElem hk] at hpj
  simp only [Option.some.injEq] at hpj
  simp [toAlt, List.getElem?_eq_getElem hk, hpj, List.getElem?_eq_getElem (show j < f.length by omega)]

/-- An alternate reading names the primary's facts: the values said in it name exactly one fact of the fact type's
arity, the one placed in the primary's order, and saying that fact in the alternate gives the values back. -/
theorem alt_fact {β : Type} [Inhabited β] {n : Nat} {p q : List Nat} (h : permB n p q = true) {vs : List β}
    (hv : vs.length = n) :
    toAlt p (toPrim q vs) = vs ∧ (toPrim q vs).length = n ∧ ∀ f : List β, f.length = n → toAlt p f = vs → f = toPrim q vs := by
  obtain ⟨_, hq, _, _⟩ := permB_spec h
  refine ⟨toAlt_toPrim h hv, by simp [toPrim, hq], ?_⟩
  intro f hf e
  rw [← e, toPrim_toAlt h hf]

/-- The nouns of a reading's roles, in its order. -/
def nounsOf (r : Verbalization.BReading) : List Verbalization.Words := r.head :: r.mids.map (·.2.2)

/-- For each of the alternate's nouns in turn, the primary's role with that noun not yet taken, the last where it
repeats. -/
def assign (prim : List Verbalization.Words) : List Verbalization.Words → List Nat → Option (List Nat)
  | [], acc => some acc.reverse
  | w :: ws, acc =>
    match ((List.range prim.length).filter fun j => prim[j]? == some w && !acc.contains j).getLast? with
    | some j => assign prim ws (j :: acc)
    | none => none

/-- The alternate's positions in the primary's order, and the inverse, where the two readings' nouns match. -/
def permOf (prim alt : Verbalization.BReading) : Option (List Nat × List Nat) :=
  let n := (nounsOf prim).length
  match assign (nounsOf prim) (nounsOf alt) [] with
  | none => none
  | some p =>
    let q := (List.range n).map p.idxOf
    if permB n p q && (List.range n).all (fun k => (nounsOf alt)[k]? == (p[k]?.bind fun j => (nounsOf prim)[j]?))
    then some (p, q) else none

/-- A reading's fact type, with the placement when it is an alternate. -/
def resolve (objs : List Verbalization.Obj) (r : Verbalization.BReading) :
    Option (String × Option (List Nat × List Nat)) :=
  match ftKey objs r with
  | some k => some (k, none)
  | none =>
    (objs.flatMap fun o => match o with
      | .readings prim as _ => as.map (prim, ·)
      | _ => []).findSome? fun pa =>
        if pa.2 = r then (ftKey objs pa.1).bind fun k => (permOf pa.1 pa.2).map fun pq => (k, some pq) else none

instance : Inhabited Arg := ⟨.var 0⟩

/-- Arguments in their fact type's order: an alternate's placed in the primary's. -/
def placed (pq : Option (List Nat × List Nat)) (args : List Arg) : List Arg :=
  match pq with
  | none => args
  | some (_, q) => toPrim q args

/-! ### A parsed rule as a join -/

open Verbalization in
/-- The noun of an atom's role: the reading's head for the first, each middle's noun after. -/
def nounAt (r : BReading) : Nat → Words
  | 0 => r.head
  | k + 1 => (r.mids[k]?.map (·.2.2)).getD []

open Verbalization in
/-- A term's variable: its noun and subscript. -/
def keyOf (a : Atom) (j : Nat) (t : Term) : Words × Option Nat := (nounAt a.r j, t.sub)

/-- The declared subtype pairs, (subtype, supertype). -/
def subPairs (objs : List Verbalization.Obj) : List (Verbalization.Words × Verbalization.Words) :=
  objs.filterMap fun o => match o with
    | .subtype a b => some (a, b)
    | _ => none

/-- Whether a is b or one of its subtypes, through at most n declared subtype links. -/
def isSubOf (ps : List (Verbalization.Words × Verbalization.Words)) : Nat → Verbalization.Words → Verbalization.Words → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || ps.any fun p => p.1 == a && isSubOf ps n p.2 b

/-- The object type every instance is one of. -/
def instanceNoun : Verbalization.Words := ["Object", "Type", "Instance"]

open Verbalization in
/-- An atom that says an instance is an instance ("that Patient is some Person"): its two nouns' more specific
one, where one is the other or a subtype of it, or the other is the object type every instance is one of. -/
def subAtom (objs : List Verbalization.Obj) (a : Atom) : Option (Words × Words) :=
  match a.r with
  | ⟨h, [(["is"], [], n)], []⟩ =>
    let ps := subPairs objs
    if isSubOf ps ps.length h n || n == instanceNoun then some (h, h)
    else if isSubOf ps ps.length n h || h == instanceNoun then some (h, n)
    else none
  | _ => none

/-- An object type's population, as a fact type: a unary fact for each of its instances. -/
def typeKey (n : Verbalization.Words) : String := "OT " ++ " ".intercalate n

/-- A key taken to the one it is said to be, through at most n links. -/
def follow {κ : Type} [BEq κ] (al : List (κ × κ)) : Nat → κ → κ
  | 0, k => k
  | n + 1, k => match al.lookup k with
    | some k' => follow al n k'
    | none => k

open Verbalization in
/-- The links a rule's subtype atoms say: the second term is the first's instance. -/
def links (objs : List Verbalization.Obj) (atoms : List Atom) : List ((Words × Option Nat) × (Words × Option Nat)) :=
  atoms.filterMap fun a => match subAtom objs a, a.ts with
    | some _, [t0, t1] => if t0.val.isNone && t1.val.isNone then some (keyOf a 1 t1, keyOf a 0 t0) else none
    | _, _ => none

open Verbalization in
/-- A term's variable: its noun and subscript, taken through the subtype links to the instance it is. -/
def varKey (al : List ((Words × Option Nat) × (Words × Option Nat))) (a : Atom) (j : Nat) (t : Term) :
    Words × Option Nat :=
  follow al al.length (keyOf a j t)

open Verbalization in
/-- The variables of a rule's atoms, in the order they are first said. -/
def keysOf (al : List ((Words × Option Nat) × (Words × Option Nat))) (atoms : List Atom) :
    List (Words × Option Nat) :=
  (atoms.flatMap fun a => (a.ts.zipIdx).filterMap fun tj =>
    if tj.1.val.isSome then none else some (varKey al a tj.2 tj.1)).eraseDups

open Verbalization in
/-- An atom's arguments: a value where the term has one, else the term's variable. -/
def argsOf (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat)) (a : Atom) :
    List Arg :=
  (a.ts.zipIdx).map fun tj => match tj.1.val with
    | some v => .val v
    | none => .var (ks.idxOf (varKey al a tj.2 tj.1))

open Verbalization in
/-- An atom's fact type and arguments: a subtype atom is its instance's membership in the second noun's population;
another is its reading's fact type, an alternate's arguments placed in the primary's order. -/
def atomLeg (objs : List Verbalization.Obj) (al : List ((Words × Option Nat) × (Words × Option Nat)))
    (ks : List (Words × Option Nat)) (a : Atom) : Option (String × List Arg) :=
  match subAtom objs a with
  | some (_, n) => some (typeKey n, (argsOf al ks a).take 1)
  | none => (resolve objs a.r).map fun kp => (kp.1, placed kp.2 (argsOf al ks a))

/-- The comparison a verb says between two roles. -/
def cmpVerb : List String → Option Op
  | ["<"] | ["is", "less", "than"] | ["is", "before"] | ["is", "earlier", "than"] => some .lt
  | ["<="] | ["is", "at", "most"] | ["is", "less", "than", "or", "equal", "to"] | ["is", "no", "later", "than"] =>
    some .le
  | [">"] | ["is", "greater", "than"] | ["exceeds"] | ["is", "after"] | ["is", "later", "than"] => some .gt
  | [">="] | ["is", "at", "least"] | ["is", "greater", "than", "or", "equal", "to"] | ["is", "no", "earlier", "than"] =>
    some .ge
  | _ => none

/-- The comparison that holds exactly where an operator's does not. -/
def Op.not : Op → Op
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt

open Verbalization in
/-- An atom that compares two values, where its reading is no declared fact type: "Timestamp1 < Timestamp2". -/
def cmpAtom (objs : List Verbalization.Obj) (a : Atom) : Option Op :=
  match a.r with
  | ⟨_, [(v, [], _)], []⟩ =>
    if (resolve objs a.r).isNone && (subAtom objs a).isNone && a.ts.length == 2 then cmpVerb v else none
  | _ => none

theorem holds_not (op : Op) (x y : String) : holds op.not x y = !holds op x y := by
  cases op <;> cases h : compareVal x y <;> simp [Op.not, holds, h]

open Verbalization in
/-- A parsed rule as a join, with whether it is an iff: each atom's reading must be a declared fact type, a subtype's
"is", or, for an antecedent, a comparison (a denied one its complement). -/
def jruleOf (objs : List Verbalization.Obj) : Verbalization.Obj → Option (Bool × JRule)
  | .drule iff c as =>
    let atoms := c :: as.map (·.2)
    let al := links objs atoms
    let ks := keysOf al atoms
    let cmps := as.filterMap fun na => (cmpAtom objs na.2).map fun op =>
      let args := argsOf al ks na.2
      ({ op := if na.1 then op.not else op, a := args.headD (.var 0), b := (args.drop 1).headD (.var 0) } : Comp)
    let rest := as.filter fun na => (cmpAtom objs na.2).isNone
    match atomLeg objs al ks c, rest.mapM (fun na => (atomLeg objs al ks na.2).map fun fa =>
      ({ ft := fa.1, args := fa.2, neg := na.1 } : Leg)) with
    | some h, some legs => some (iff, { head := h.1, out := h.2, legs := legs, cmps := cmps })
    | _, _ => none
  | _ => none

end Core.Join
