import LambdaHost.Core.Rmap
import LambdaHost.Core.AST
import LambdaHost.Core.Controls
import LambdaHost.Forecast
/-!
CSDP, HALPIN'S CONCEPTUAL SCHEMA DESIGN PROCEDURE: ITS CHECKS, DECIDED OVER THE READINGS AND THE FACTS THEY SAY.

Halpin (2001, Sections 3.3 to 7.1) designs a schema in seven steps, each closing with a check: (1) transform familiar
examples into elementary facts, and apply quality checks; (2) draw the fact types, and apply a population check; (3)
check for entity types that should be combined, and note any arithmetic derivations; (4) add uniqueness constraints, and
check the arity of fact types; (5) add mandatory role constraints, and check for logical derivations; (6) add value, set
comparison and subtyping constraints; (7) add other constraints and perform final checks. The procedure writes readings,
and the examples it starts from are facts said in them (Obj.fact): the checks stated here are decided over both.

Step 1. Each example is read as a fact of the fact type its reading names, its values in the order of the reading the
  fact type is declared in where it is said in an alternate (instanceOf, factsOf). A subtype can play an inherited
  role. A fact without a unique applicable reading or with the wrong number of values is unread (unreadOf). The facts read are typed
  on the readings' fact types (factsOf_typed): each is an atomic fact of a declared fact type, with a value for each of
  its roles.
Step 2. The population check: the facts the examples say, closed under the schema's rules and aggregates, satisfy its
  constraints, which AREST says as the examples being consistent with the readings (consistentWith, popCheck). The app
  answers it: booted with FILE empty and given the examples, its first step's output is create's verdict, T exactly
  where the check passes (csdp_step).
Steps 3 and 5. The derivations noted, arithmetic at step 3 and logical at step 5, are rules of the readings, and the
  examples of a derived fact type are checked against them: each follows from the examples, as AREST says it, where it
  is in the least model of the facts they enter, those of the fact types no rule derives (followsFrom; follows_entered).
  Where the examples are consistent with the readings, they all follow exactly where the app, run on them, keeps every
  one (kept_iff_follows): an example the rules do not derive from the others is dropped, so the example or a rule is
  wrong.
Step 4. The arity check, Halpin's n-1 rule (Section 4.5): each uniqueness constraint spans at least n-1 of the n roles
  of its fact type (arityB), and only roles it has (keysInB). Halpin sketches why: a key shorter than that leaves two
  roles outside it, and the fact table is the join of the key paired with one of them and the key paired with the rest,
  since two rows that agree on the key are one. split_of_key proves it of every population that satisfies the
  uniqueness, and n_minus_one gives the two smaller role sets, so a fact type that fails the check is not elementary: it
  splits over every population the schema admits (split_of_arity).
The signature declares a role at each position the mandatory constraints read (coversB), the rules derive facts of
  each fact type's arity (rulesTypedB), and so do the aggregates (aggsArityB): each decided, each the hypothesis the
  app's step needs of the signature (Core.AST).

AREST's additions to the procedure:
  Inference, said as "is consistent with" and "follows from" (steps 2, 3 and 5 above). LambdaHost.Explain states the
    same two relations over Incremental's least model, where abduction and induction posit facts and rules; here they
    are stated over the core's, the model create commits.
  Objectification as Halpin's 2020 note restricts it: a fact type is objectified only where its uniqueness spans all of
    its roles (spanningB). The note's reason is atomicity. A fact type attached to the objectification of a fact type
    keyed on fewer roles, populated as NORMA populates it, each of its facts naming the objectified fact by all of its
    values, is in effect one role longer and keyed on the objectified fact type's key: in the note's example,
    `Birth occurred in Year` over `Person was born in Country` is a ternary keyed on Person alone, which violates the
    n-1 rule. Flattened, its facts satisfy that key (flat_unique), which leaves two of its n+1 roles outside it
    (short_of_missing), so it splits (objectify_split); where the key spans all n roles, one role is left outside and it
    passes (objectify_spanning).
  Process modeling, a substep: a state machine, as its facts define it through the fact types a machine description
    names (processOf; Core.Controls' Machine, read here through `Transition is defined in State Machine Definition`,
    `Transition is from Status` and `Transition is to Status`), does not loop, as the metamodel holds alethically: no
    Status is reached again (metamodel/state.md). Forecast.acyclicB decides it (process_acyclic), and every run of a
    machine that passes has fewer transitions than the machine has statuses (process_ends), so a process ends and its
    forecast is the least fixed point Forecast computes.

Not stated: steps 6 and 7 past the population check, which their constraints join; of steps 3 and 5, whether two entity
types should be combined and whether a fact type is derivable, which are the modeler's judgments, the check being that
the examples agree with the derivations the modeler notes; the n-1 rule is sufficient for a split, not necessary, as a
fact type with an embedded functional dependency splits as well (Halpin's Figure 4.50), so passing the check does not
make a fact type elementary. The checks are stated of any fact type, so of each one an objectification sentence
objectifies (Verbalization.Obj.objectifies), which the core names by the type that objectifies it (nameOf).
-/
namespace Core
open Verbalization (BReading Words)

/-! ## Step 1: the examples as elementary facts -/

/-- Only the players can specialize a reading. Every predicate word and bound
adjective stays in place, including words after the final role. -/
def specializesReading (ps : List (Words × Words)) (r d : BReading) : Bool :=
  r.tail == d.tail && r.mids.map (fun m => (m.1, m.2.1)) == d.mids.map (fun m => (m.1, m.2.1)) &&
    ((Join.nounsOf r).zip (Join.nounsOf d)).all fun (n, player) => Join.isSubOf ps ps.length n player

/-- Prefer an exact declaration. Otherwise require one reading at least as
specific as every applicable reading. Incomparable parents cannot win by
being enumerated first. Multiple roles can be specialized together. -/
private def populationReading (ps : List (Words × Words)) (choices : List BReading) (r : BReading) :
    Option BReading :=
  if choices.contains r then some r else
    let candidates := (choices.filter (specializesReading ps r)).eraseDups
    match candidates.filter (fun d => candidates.all (specializesReading ps d)) with
    | [d] => some d
    | _ => none

/-- The reader of the facts the readings say, formed once for all of them: the declared readings named, their
alternatives, the subtype pairs, and the readings a fact may be said in (each declared reading and each alternative)
with a set of them, so whether a fact's reading is one of them is asked of the set rather than of each in turn. -/
structure Reader where
  ds : Named
  as : List (BReading × BReading)
  ps : List (Words × Words)
  choices : List BReading
  set : Std.HashSet BReading
  formed : ∀ r, set.contains r = choices.contains r

/-- The reader over the declared readings named, their alternatives, and the subtype pairs. -/
def Reader.of (ds : Named) (as : List (BReading × BReading)) (ps : List (Words × Words)) : Reader :=
  let cs := ds.list.map Prod.fst ++ as.map Prod.snd
  ⟨ds, as, ps, cs, Std.HashSet.ofList cs, fun _ => Std.HashSet.contains_ofList⟩

/-- populationReading asked of a reader: a reading among its choices is found in its set. -/
private def populationReadingR (R : Reader) (r : BReading) : Option BReading :=
  if R.set.contains r then some r else populationReading R.ps R.choices r

private theorem populationReadingR_eq (R : Reader) (r : BReading) :
    populationReadingR R r = populationReading R.ps R.choices r := by
  unfold populationReadingR populationReading
  rw [R.formed r]
  cases R.choices.contains r <;> rfl

private def readInstance (pop : BReading → Option BReading)
    (resolve : BReading → Option (String × Option (List Nat × List Nat))) :
    Verbalization.Obj → Option (Fact × List Words)
  | .fact r vs =>
    (pop r).bind fun d =>
      if vs.length = (Join.nounsOf r).length ∧ vs.length = (Join.nounsOf d).length then
        (resolve d).map fun (k, pq) => match pq with
          | none => ((k, vs), Join.nounsOf r)
          | some (_, q) => ((k, Join.toPrim q vs), Join.toPrim q (Join.nounsOf r))
      else none
  | _ => none

/-- The fact in primary order and the players the speaker named, in that same
order. An inherited role still supplies evidence of the more specific type. -/
def instanceOfIn (R : Reader) : Verbalization.Obj → Option (Fact × List Words) :=
  readInstance (populationReadingR R) (resolveIn R.ds R.as)

/-- What a function answers for some readings, worked out once each. -/
private def Answers {β : Type} (f : BReading → β) := Std.HashMap BReading ((r : BReading) × {b : β // b = f r})

private def Answers.of {β : Type} (f : BReading → β) (rs : List BReading) : Answers f :=
  rs.foldl (fun h r => if h.contains r then h else h.insert r ⟨r, f r, rfl⟩) (∅ : Std.HashMap BReading _)

private def Answers.get {β : Type} {f : BReading → β} (h : Answers f) (r : BReading) : β :=
  match Std.HashMap.get? h r with
  | some ⟨s, b⟩ => if s = r then b.1 else f r
  | none => f r

private theorem Answers.get_eq {β : Type} {f : BReading → β} (h : Answers f) : h.get = f := by
  funext r
  unfold Answers.get
  split
  next s b _ =>
    split
    next h => exact h ▸ b.2
    next => rfl
  next => rfl

/-- What a reader answers for the readings that some facts are said in, which are few beside the facts. -/
structure Reader.Asked (R : Reader) where
  private mk ::
  private pops : Answers (populationReadingR R)
  private keys : Answers (resolveIn R.ds R.as)

def Reader.asked (R : Reader) (os : List Verbalization.Obj) : R.Asked :=
  let pops := Answers.of (populationReadingR R) (os.filterMap fun | .fact r _ => some r | _ => none)
  ⟨pops, Answers.of _ (os.filterMap fun | .fact r _ => pops.get r | _ => none)⟩

/-- instanceOfIn by a reader's answers. -/
def Reader.Asked.instanceOf {R : Reader} (A : R.Asked) : Verbalization.Obj → Option (Fact × List Words) :=
  readInstance A.pops.get A.keys.get

theorem Reader.Asked.instanceOf_eq {R : Reader} (A : R.Asked) : A.instanceOf = instanceOfIn R := by
  simp only [Reader.Asked.instanceOf, instanceOfIn, Answers.get_eq]

def instanceOf (objs : List Verbalization.Obj) (o : Verbalization.Obj) : Option Fact :=
  (readInstance (populationReading (subtypePairs objs) (declared objs ++ (altsOf objs).map Prod.snd))
    (Join.resolve objs) o).map Prod.fst

/-- Exact declarations take precedence over a possible specialization.
The public instance reader uses the resolved relation and its inverse
placement for *all* tuples of the stated arity. -/
theorem instanceOf_exact {objs : List Verbalization.Obj} {r : BReading} {k : String}
    {pq : Option (List Nat × List Nat)} {vs : List String}
    (hd : r ∈ declared objs ++ (altsOf objs).map Prod.snd)
    (hr : Join.resolve objs r = some (k, pq)) (hv : vs.length = (Join.nounsOf r).length) :
    instanceOf objs (.fact r vs) = some (k, placedV pq vs) := by
  cases pq <;> simp [instanceOf, readInstance, populationReading, hd, hr, hv, placedV]

theorem instanceOfIn_eq (objs : List Verbalization.Obj) (o : Verbalization.Obj) :
    (instanceOfIn (Reader.of (namedOf objs) (altsOf objs) (subtypePairs objs)) o).map Prod.fst = instanceOf objs o := by
  have h : resolveIn (Reader.of (namedOf objs) (altsOf objs) (subtypePairs objs)).ds
      (Reader.of (namedOf objs) (altsOf objs) (subtypePairs objs)).as = Join.resolve objs :=
    (funext (resolve_eq objs)).symm
  have hp : populationReadingR (Reader.of (namedOf objs) (altsOf objs) (subtypePairs objs)) =
      populationReading (subtypePairs objs) (declared objs ++ (altsOf objs).map Prod.snd) := by
    funext r
    rw [populationReadingR_eq]
    simp [Reader.of, namedOf, named, Function.comp_def]
  unfold instanceOfIn instanceOf
  rw [hp, h]

/-- The facts the readings say, read. -/
def factsOf (objs : List Verbalization.Obj) : List Fact := objs.filterMap (instanceOf objs)

/-- The facts the readings say that are not read: said in a reading that names no fact type, or with a number of values
the reading does not have. -/
def unreadOf (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  objs.filter fun o => match o with
    | .fact _ _ => (instanceOf objs o).isNone
    | _ => false

/-- Each fact the readings say is read or listed unread. -/
theorem read_or_unread {objs : List Verbalization.Obj} {r : BReading} {vs : List String}
    (h : Verbalization.Obj.fact r vs ∈ objs) :
    (∃ f, instanceOf objs (.fact r vs) = some f ∧ f ∈ factsOf objs) ∨ Verbalization.Obj.fact r vs ∈ unreadOf objs := by
  cases hi : instanceOf objs (.fact r vs) with
  | some f => exact .inl ⟨f, rfl, List.mem_filterMap.mpr ⟨_, h, hi⟩⟩
  | none => exact .inr (List.mem_filter.mpr ⟨h, by simp [hi]⟩)

theorem instanceOf_some {objs : List Verbalization.Obj} {o : Verbalization.Obj} {f : Fact}
    (h : instanceOf objs o = some f) : ∃ r vs d k pq, o = .fact r vs ∧ vs.length = (Join.nounsOf r).length ∧
      (d = r ∨ specializesReading (subtypePairs objs) r d) ∧ vs.length = (Join.nounsOf d).length ∧
      Join.resolve objs d = some (k, pq) ∧ f = (k, match pq with
        | none => vs
        | some pq => Join.toPrim pq.2 vs) := by
  cases o <;> simp only [instanceOf, readInstance, Option.map_none, reduceCtorEq] at h
  rename_i r vs
  obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d, hd, hr⟩ := Option.bind_eq_some_iff.mp hx
  split at hr
  · rename_i hl
    obtain ⟨⟨k, pq⟩, hk, rfl⟩ := Option.map_eq_some_iff.mp hr
    refine ⟨r, vs, d, k, pq, rfl, hl.1, ?_, hl.2, hk, ?_⟩
    · unfold populationReading at hd
      split at hd
      · exact .inl (Option.some.inj hd).symm
      · dsimp only at hd
        split at hd
        · rename_i candidate he
          obtain rfl := Option.some.inj hd
          have hm := List.mem_singleton_self candidate
          rw [← he] at hm
          exact .inr (List.mem_filter.mp (List.mem_eraseDups.mp (List.mem_filter.mp hm).1)).2
        · cases hd
    · cases pq <;> rfl
  · cases hr

theorem mem_declared_of_ftKey {objs : List Verbalization.Obj} {r : BReading} {k : String}
    (h : ftKey objs r = some k) : r ∈ declared objs := by
  unfold ftKey at h
  obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.mp h
  exact List.isSome_idxOf?.mp (by rw [hi]; rfl)

/-- The signature declares the fact type a declared reading names with that reading's nouns. -/
theorem sigOf_ftKey {objs : List Verbalization.Obj} {r : BReading} {k : String} (h : ftKey objs r = some k) :
    sigOf (signatureOf objs) k = some ⟨k, Join.nounsOf r⟩ := by
  rw [sigOf_signatureOf, readingOf_of (mem_declared_of_ftKey h) h]
  rfl

/-- **Step 1.** The facts the readings say are typed on the readings' fact types: each has a value for each role of the
fact type its reading names. -/
theorem factsOf_typed (objs : List Verbalization.Obj) : TypedOn (signatureOf objs) (factsOf objs) := by
  intro f hf ft hs
  obtain ⟨o, -, ho⟩ := List.mem_filterMap.mp hf
  obtain ⟨r, vs, d, k, pq, rfl, _, _, hl, hr, rfl⟩ := instanceOf_some ho
  cases pq with
  | none =>
    rw [sigOf_ftKey (resolve_decl hr)] at hs
    cases hs
    exact hl
  | some pq =>
    obtain ⟨p, q⟩ := pq
    obtain ⟨prim, hk, hpq⟩ := resolve_alt hr
    rw [sigOf_ftKey hk] at hs
    cases hs
    simp [FactType.arity, Join.toPrim, (permOf_length hpq).2.1, (permOf_length hpq).2.2]

/-! ## Step 4: the arity check -/

/-- Two rows agree on the roles ps. -/
def Agree (ps : List Nat) (x y : List String) : Prop := ∀ i ∈ ps, x[i]? = y[i]?

/-- The uniqueness on the roles K holds of the rows R: two that agree on K are one. -/
def UniqueOn (K : List Nat) (R : List (List String)) : Prop := ∀ x ∈ R, ∀ y ∈ R, Agree K x y → x = y

/-- The join of the projections of R on the roles A and on the roles B holds r: a row of R agrees with r on A, and a
row of R agrees with it on B. -/
def InJoin (R : List (List String)) (A B : List Nat) (r : List String) : Prop :=
  (∃ a ∈ R, Agree A a r) ∧ ∃ b ∈ R, Agree B b r

/-- R, rows of n values, splits on the roles A and B: the join of its projections on them is R. -/
def SplitsOn (n : Nat) (R : List (List String)) (A B : List Nat) : Prop :=
  ∀ r : List String, r.length = n → (InJoin R A B r ↔ r ∈ R)

/-- Halpin's splitting by a key (2001, Section 4.5): rows of n values on which the uniqueness on K holds split on any
two role sets that each hold K and together hold every role, since two rows that agree on K are one. -/
theorem split_of_key {n : Nat} {R : List (List String)} {K A B : List Nat} (hR : ∀ x ∈ R, x.length = n)
    (hu : UniqueOn K R) (hA : ∀ i ∈ K, i ∈ A) (hB : ∀ i ∈ K, i ∈ B) (hc : ∀ i < n, i ∈ A ∨ i ∈ B) :
    SplitsOn n R A B := by
  intro r hr
  constructor
  · rintro ⟨⟨a, ha, hAa⟩, ⟨b, hb, hBb⟩⟩
    have hab : a = b := hu a ha b hb fun i hi => (hAa i (hA i hi)).trans (hBb i (hB i hi)).symm
    subst hab
    have he : a = r := List.ext_getElem? fun i => by
      by_cases hi : i < n
      · rcases hc i hi with h | h
        · exact hAa i h
        · exact hBb i h
      · rw [List.getElem?_eq_none (by rw [hR a ha]; omega), List.getElem?_eq_none (by omega)]
    exact he ▸ ha
  · intro hm
    exact ⟨⟨r, hm, fun _ _ => rfl⟩, ⟨r, hm, fun _ _ => rfl⟩⟩

/-- A key on K is shorter than n-1 of n roles: two roles or more are outside it. -/
def shortKey (n : Nat) (K : List Nat) : Bool := 2 ≤ ((List.range n).filter fun i => !K.contains i).length

theorem two_outside {n : Nat} {K : List Nat} (h : shortKey n K = true) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ i ∉ K ∧ j ∉ K := by
  unfold shortKey at h
  generalize hL : (List.range n).filter (fun i => !K.contains i) = L at h
  have hnd : L.Nodup := hL ▸ List.nodup_range.filter _
  have hm : ∀ x ∈ L, x < n ∧ x ∉ K := fun x hx => by
    rw [← hL] at hx
    simpa using hx
  match L, h, hnd, hm with
  | i :: j :: _, _, hnd, hm =>
    have hij : i ≠ j := by
      intro e
      subst e
      simp at hnd
    obtain ⟨hi, hiK⟩ := hm i (by simp)
    obtain ⟨hj, hjK⟩ := hm j (by simp)
    exact ⟨i, j, hi, hj, hij, hiK, hjK⟩

/-- **Halpin's n-1 rule** (2001, Section 4.5). A uniqueness on K, roles of a fact type of n roles fewer than n-1 of
them, splits the fact type: there are two role sets, neither every role, such that every population of the fact type on
which the uniqueness holds is the join of its projections on them. So such a fact type is not elementary. -/
theorem n_minus_one {n : Nat} {K : List Nat} (hK : ∀ i ∈ K, i < n) (h : shortKey n K = true) :
    ∃ A B : List Nat, (∃ j < n, j ∉ A) ∧ (∃ i < n, i ∉ B) ∧
      ∀ R : List (List String), (∀ x ∈ R, x.length = n) → UniqueOn K R → SplitsOn n R A B := by
  obtain ⟨i, j, hi, hj, hij, hiK, hjK⟩ := two_outside h
  refine ⟨K ++ [i], (List.range n).filter (· ≠ i), ⟨j, hj, ?_⟩, ⟨i, hi, by simp⟩,
    fun R hR hu => split_of_key hR hu (fun x hx => List.mem_append_left _ hx) (fun x hx => ?_) (fun x hx => ?_)⟩
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hjK, fun e => hij e.symm⟩
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hK x hx, fun e => hiK (e ▸ hx)⟩
  · by_cases e : x = i
    · left
      simp [e]
    · right
      simp [hx, e]

/-- Each uniqueness the schema holds on a fact type the signature declares spans roles the fact type has. -/
def keysInB (fts : List FactType) (S : CSchema) : Bool :=
  S.ucs.all fun u => match sigOf fts u.1 with
    | some ft => u.2.all (· < ft.arity)
    | none => true

/-- The arity check (CSDP step 4): each uniqueness the schema holds on a fact type the signature declares spans at least
n-1 of its n roles. -/
def arityB (fts : List FactType) (S : CSchema) : Bool :=
  S.ucs.all fun u => match sigOf fts u.1 with
    | some ft => !shortKey ft.arity u.2
    | none => true

/-- Over a population that validates, the facts of a fact type with n values each satisfy each uniqueness the schema
holds on it of roles below n. -/
theorem uniqueOn_of_valid {S : CSchema} {P : List Fact} {u : String × List Nat} (hv : validSpec S P = true)
    (hu : u ∈ S.ucs) {n : Nat} (hn : ∀ x ∈ ofType P u.1, x.length = n) (hK : ∀ i ∈ u.2, i < n) :
    UniqueOn u.2 (ofType P u.1) := by
  have h := (ucSpec_nil P u.1 u.2).mp (uc_of_valid_ks hv hu)
  intro x hx y hy ha
  apply Classical.byContradiction
  intro hne
  have e : (x != y && u.2.all fun k => (x[k]?).isSome && x[k]? == y[k]?) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq]
    exact ⟨hne, fun k hk => ⟨by rw [List.getElem?_eq_getElem (by rw [hn x hx]; exact hK k hk)]; rfl, ha k hk⟩⟩
  rw [h x (mem_ofType'.mp hx) y (mem_ofType'.mp hy)] at e
  cases e

/-- **The arity check decides Halpin's n-1 rule.** Where it fails, some uniqueness the schema holds spans fewer than n-1
roles of its fact type, and every typed population that validates, as every population the app commits does, splits
that fact type's facts on two smaller role sets: the fact type is not elementary. -/
theorem split_of_arity {fts : List FactType} {S : CSchema} (hk : keysInB fts S = true) (ha : arityB fts S = false) :
    ∃ u ∈ S.ucs, ∃ ft, sigOf fts u.1 = some ft ∧ ∃ A B : List Nat, (∃ j < ft.arity, j ∉ A) ∧
      (∃ i < ft.arity, i ∉ B) ∧ ∀ P, TypedOn fts P → validSpec S P = true → SplitsOn ft.arity (ofType P u.1) A B := by
  unfold arityB at ha
  obtain ⟨u, hu, hf⟩ := List.all_eq_false.mp ha
  split at hf
  · rename_i ft hs
    have hshort : shortKey ft.arity u.2 = true := by simpa using hf
    have hK : ∀ i ∈ u.2, i < ft.arity := by
      have := List.all_eq_true.mp hk u hu
      rw [hs] at this
      simpa using this
    obtain ⟨A, B, hA, hB, hsplit⟩ := n_minus_one hK hshort
    refine ⟨u, hu, ft, hs, A, B, hA, hB, fun P hP hv => ?_⟩
    have hn : ∀ x ∈ ofType P u.1, x.length = ft.arity := fun x hx => hP _ (mem_ofType'.mp hx) ft hs
    exact hsplit _ hn (uniqueOn_of_valid hv hu hn hK)
  · simp at hf

/-! ## The relational map's tables under the checks

Halpin's Rmap of a schema whose fact types are elementary is fully normalized (2001, Section 12.x: "Any valid ORM
schema, where each base fact type is elementary, will result in a 5NF relational schema if mapped according to our Rmap
procedure"). Of the store the map makes (Core.Rmap), each column of a row depends on its key (cell_row). What follows
reads the schema's uniqueness constraints, the dependencies it declares, on the tables: each is a key of the table its
fact type maps to (uc_key), so every dependency the schema declares has a key on its left; and under the arity check a
separate table has one column outside its key at most (ownKey_long), so no column outside it depends on another. -/

/-- **Each uniqueness is a key of its table.** Over a population that validates, as every population the app commits
does, two rows of the store the map makes that hold facts of one fact type agreeing on the roles of a uniqueness the
schema holds on it are one row, where the uniqueness spans roles the fact type has (keysInB). -/
theorem uc_key {objs : List Verbalization.Obj} {g : Grouping} {M : List Fact} (hv : validSpec (schemaOf objs) M = true)
    (hk : keysInB (signatureOf objs) (schemaOf objs) = true) {u : String × List Nat} (hu : u ∈ (schemaOf objs).ucs)
    {x y : (Table × List String) × List Fact} (hx : x ∈ cellsOf objs g M) (hy : y ∈ cellsOf objs g M)
    {f f' : Fact} (hf : f ∈ x.2) (hf' : f' ∈ y.2) (h1 : f.1 = u.1) (h2 : f'.1 = u.1) (ha : Agree u.2 f.2 f'.2) :
    x = y := by
  obtain ⟨hfM, hfc⟩ := of_cell hx hf
  obtain ⟨hfM', -⟩ := of_cell hy hf'
  obtain ⟨prim, -, hkp, hl⟩ := cellOf_some hfc
  have hs : sigOf (signatureOf objs) u.1 = some ⟨u.1, Join.nounsOf prim⟩ := by
    rw [← h1]
    exact sigOf_ftKey hkp
  have hK : ∀ i ∈ u.2, i < (Join.nounsOf prim).length := by
    have := List.all_eq_true.mp hk u hu
    rw [hs] at this
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp this i hi)
  have hm : (u.1, f.2) ∈ M := by
    rw [← h1]
    exact hfM
  have hm' : (u.1, f'.2) ∈ M := by
    rw [← h2]
    exact hfM'
  have hn := (ucSpec_nil M u.1 u.2).mp (uc_of_valid_ks hv hu) f.2 hm f'.2 hm'
  have he : f.2 = f'.2 := by
    apply Classical.byContradiction
    intro hne
    have e : (f.2 != f'.2 && u.2.all fun k => (f.2[k]?).isSome && f.2[k]? == f'.2[k]?) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq]
      exact ⟨hne, fun k hk => ⟨by rw [List.getElem?_eq_getElem (by rw [hl]; exact hK k hk)]; rfl, ha k hk⟩⟩
    rw [hn] at e
    cases e
  have hff : f = f' := Prod.ext (h1.trans h2.symm) he
  subst hff
  exact one_cell hx hy hf hf'

/-- **Under the arity check, a separate table has one column outside its key at most.** The key of a fact type's
separate table (ownKey) is the roles of a uniqueness the schema holds on it, which the check holds to n-1 of its n roles
at least. -/
theorem ownKey_long {fts : List FactType} {S : CSchema} (ha : arityB fts S = true) {k : String} {ft : FactType}
    (hs : sigOf fts k = some ft) {ks : List Nat} (ho : ownKey S.ucs k ft.arity = some ks) :
    ((List.range ft.arity).filter fun i => !ks.contains i).length ≤ 1 := by
  have hm := (ownKey_spec ho).1
  have := List.all_eq_true.mp ha _ hm
  simp only [hs, Bool.not_eq_true', shortKey, decide_eq_false_iff_not, Nat.not_le] at this
  omega

/-! ## The signature the app's step needs -/

/-- Whether the signature declares, for each position of B, its fact type with a role there. -/
def coversB (fts : List FactType) (B : List (String × Nat)) : Bool :=
  B.all fun bp => match sigOf fts bp.1 with
    | some ft => decide (bp.2 < ft.arity)
    | none => false

theorem coversB_iff (fts : List FactType) (B : List (String × Nat)) : coversB fts B = true ↔ Covers fts B := by
  unfold coversB Covers
  rw [List.all_eq_true]
  refine forall_congr' fun bp => imp_congr_right fun _ => ?_
  cases sigOf fts bp.1 with
  | none => simp
  | some ft => simp

/-- Whether each rule derives facts of its fact type's arity, where the signature declares it. -/
def rulesTypedB (fts : List FactType) (R : List Join.JRule) : Bool :=
  R.all fun r => match sigOf fts r.head with
    | some ft => r.out.length == ft.arity
    | none => true

theorem rulesTypedB_iff (fts : List FactType) (R : List Join.JRule) : rulesTypedB fts R = true ↔ RulesTyped fts R := by
  unfold rulesTypedB RulesTyped
  rw [List.all_eq_true]
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  cases sigOf fts r.head with
  | none => simp
  | some ft => simp

/-- Whether each aggregate derives facts of its fact type's arity, a value for each role of its key and one for its
fold, where the signature declares it. -/
def aggsArityB (fts : List FactType) (A : List Agg.ARule) : Bool :=
  A.all fun a => match sigOf fts a.head with
    | some ft => a.nkey + 1 == ft.arity
    | none => true

/-- Aggregates each well formed that pass the arity check are typed. -/
theorem aggsTyped_of {fts : List FactType} {A : List Agg.ARule} (hw : ∀ a ∈ A, a.WF) (h : aggsArityB fts A = true) :
    AggsTyped fts A := by
  intro a ha
  refine ⟨hw a ha, fun ft hs => ?_⟩
  have := List.all_eq_true.mp h a ha
  rw [hs] at this
  simpa using this

/-! ## Step 2: the population check -/

/-- The facts B are consistent with the schema S, as AREST says it: the facts B enters, closed under the schema's rules
and aggregates, satisfy its constraints. -/
def consistentWith (S : CSchema) (B : List Fact) : Bool := validSpec S (modelSpec S (entered S.lv B))

/-- The population check (CSDP step 2): the facts the readings say are consistent with them. -/
def popCheck (objs : List Verbalization.Obj) : Bool := consistentWith (schemaOf objs) (factsOf objs)

/-- **The app runs the population check.** Booted from the readings with FILE empty (AST.app_boot), FACTTYPES holding
the readings' fact types, the app's first step on the facts the readings say answers create's verdict, T exactly where
the population check passes, where the signature declares a role at each position the readings' mandatory constraints
read and the examples meet Theorem 1's hypotheses; the next state holds what create commits, typed where the rules and
aggregates pass their arity checks, and runs the app again. -/
theorem csdp_step (reg : Algebra.Reg) (objs : List Verbalization.Obj)
    (hc : coversB (signatureOf objs) (schemaOf objs).mcPos = true)
    (hR : VerdictsFit (schemaOf objs) (modelSpec (schemaOf objs) (entered (schemaOf objs).lv ([] ++ factsOf objs))))
    (hA : answersSpec (schemaOf objs) (entered (schemaOf objs).lv ([] ++ factsOf objs)) = true) :
    AST.step reg (.q (AST.appCells (schemaOf objs) (signatureOf objs) []).toArray) (popObj (factsOf objs)).toV =
      ((AST.verdictOf (schemaOf objs) [] (factsOf objs)).toV,
        .q (AST.store "FILE" (popObj (AST.committedOf (schemaOf objs) [] (factsOf objs))).toV
          (AST.appCells (schemaOf objs) (signatureOf objs) [])).toArray) ∧
      AST.verdictOf (schemaOf objs) [] (factsOf objs) = (if popCheck objs then T else F) ∧
      AST.Runs (schemaOf objs) (signatureOf objs)
        (AST.store "FILE" (popObj (AST.committedOf (schemaOf objs) [] (factsOf objs))).toV
          (AST.appCells (schemaOf objs) (signatureOf objs) [])) ∧
      (rulesTypedB (signatureOf objs) (schemaOf objs).rules = true →
        aggsArityB (signatureOf objs) (schemaOf objs).aggs = true →
          TypedOn (signatureOf objs) (AST.committedOf (schemaOf objs) [] (factsOf objs))) := by
  have hl := AST.appCells_runs (schemaOf objs) (signatureOf objs) []
  have hP0 : TypedOn (signatureOf objs) [] := fun _ h => by cases h
  refine ⟨AST.app_step reg (schemaOf_WF objs) hl (AST.appCells_file _ _ _) ((coversB_iff _ _).mp hc) hP0
    (factsOf_typed objs) hR hA, by simp only [AST.verdictOf, popCheck, consistentWith, List.nil_append]; congr,
    hl.store _, fun hr ha => ?_⟩
  exact AST.committedOf_typed ((rulesTypedB_iff _ _).mp hr)
    (aggsTyped_of (fun a h => ((schemaOf_WF objs).2 a h).1) ha) hP0 (factsOf_typed objs)

/-! ## Steps 3 and 5: the derivations noted -/

/-- The facts O follow from the facts B under the schema S, as AREST says it: each is in the least model of the facts B
enters. -/
def followsFrom (S : CSchema) (B O : List Fact) : Bool := O.all fun f => decide (f ∈ modelSpec S (entered S.lv B))

/-- A fact of a fact type no rule derives follows from any facts that hold it. -/
theorem follows_entered {S : CSchema} {B : List Fact} {f : Fact} (hf : f ∈ B) (hd : ∀ r ∈ S.lv, r.head ≠ f.1) :
    f ∈ modelSpec S (entered S.lv B) :=
  sub_modelSpec S _ f (mem_entered.mpr ⟨hf, Or.inr hd⟩)

/-- **The derivations noted, checked against the examples.** Where the examples are consistent with the readings, they
all follow from the facts they enter exactly where the app, run on them, commits every one: an example of a derived
fact type that the rules do not derive from the others is dropped. -/
theorem kept_iff_follows {S : CSchema} {B : List Fact} (hc : consistentWith S B = true) :
    Finiteness.Sub B (AST.committedOf S [] B) ↔ followsFrom S B B = true := by
  unfold consistentWith at hc
  simp only [AST.committedOf, List.nil_append, hc, ite_true, followsFrom, List.all_eq_true, decide_eq_true_eq,
    Finiteness.Sub]

/-! ## AREST's additions: objectification as Halpin's 2020 note restricts it -/

/-- The facts of a fact type attached to an objectification as NORMA populates it, flattened: each names the
objectified fact by all of its values, then gives its own value. -/
def flatObj (G : List (List String × String)) : List (List String) := G.map fun p => p.1 ++ [p.2]

theorem flat_length {n : Nat} {R : List (List String)} {G : List (List String × String)}
    (hR : ∀ x ∈ R, x.length = n) (hG : ∀ p ∈ G, p.1 ∈ R) : ∀ x ∈ flatObj G, x.length = n + 1 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  simp [hR _ (hG p hp)]

/-- Flattened, the facts of a fact type attached to an objectification satisfy the objectified fact type's key, where
the attached fact type holds only objectified facts and is functional on them. -/
theorem flat_unique {n : Nat} {K : List Nat} {R : List (List String)} {G : List (List String × String)}
    (hR : ∀ x ∈ R, x.length = n) (hK : ∀ i ∈ K, i < n) (hu : UniqueOn K R) (hG : ∀ p ∈ G, p.1 ∈ R)
    (hf : ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2 = q.2) : UniqueOn K (flatObj G) := by
  intro x hx y hy ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  have e : p.1 = q.1 := hu _ (hG p hp) _ (hG q hq) fun i hi => by
    have h1 := ha i hi
    rwa [List.getElem?_append_left (by rw [hR _ (hG p hp)]; exact hK i hi),
      List.getElem?_append_left (by rw [hR _ (hG q hq)]; exact hK i hi)] at h1
  rw [e, hf p hp q hq e]

/-- A key of roles below n that misses one of them leaves two of n+1 roles outside it. -/
theorem short_of_missing {n : Nat} {K : List Nat} (hK : ∀ i ∈ K, i < n) {j : Nat} (hj : j < n) (hjK : j ∉ K) :
    shortKey (n + 1) K = true := by
  have hn : n ∉ K := fun h => Nat.lt_irrefl n (hK n h)
  have hpos : 0 < ((List.range n).filter fun i => !K.contains i).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simpa using hjK⟩)
  have hc : K.contains n = false := by simpa using hn
  unfold shortKey
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil, hc, Bool.not_false, ite_true, List.length_singleton,
    decide_eq_true_eq]
  omega

/-- A key holding every role below n leaves one of n+1 roles outside it at most. -/
theorem short_of_spanning {n : Nat} {K : List Nat} (hK : ∀ i < n, i ∈ K) : shortKey (n + 1) K = false := by
  have h0 : ((List.range n).filter fun i => !K.contains i) = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by simpa using hK i (List.mem_range.mp hi)
  unfold shortKey
  rw [List.range_succ, List.filter_append, List.length_append, h0]
  simp only [List.length_nil, Nat.zero_add, decide_eq_false_iff_not, Nat.not_le]
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simp)

/-- Halpin's 2020 restriction, decided: each uniqueness the schema holds on the fact type k spans all of its roles. -/
def spanningB (fts : List FactType) (S : CSchema) (k : String) : Bool :=
  match sigOf fts k with
  | some ft => S.ucs.all fun u => u.1 != k || (List.range ft.arity).all fun i => u.2.contains i
  | none => false

/-- **An objectification without a spanning uniqueness is not atomic** (Halpin 2020). Where a uniqueness the schema
holds on k misses one of its n roles, every fact type attached to k's objectification, functional on it and populated as
NORMA populates it, splits over every typed population that validates: flattened, it has n+1 roles and is keyed on fewer
than n of them, so by the n-1 rule it is not elementary. -/
theorem objectify_split {fts : List FactType} {S : CSchema} {k : String} {ft : FactType}
    (hk : keysInB fts S = true) (hs : sigOf fts k = some ft) (h : spanningB fts S k = false) :
    ∃ u ∈ S.ucs, u.1 = k ∧ ∃ A B : List Nat, (∃ j < ft.arity + 1, j ∉ A) ∧ (∃ i < ft.arity + 1, i ∉ B) ∧
      ∀ P, TypedOn fts P → validSpec S P = true → ∀ G : List (List String × String),
        (∀ p ∈ G, p.1 ∈ ofType P k) → (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2 = q.2) →
          SplitsOn (ft.arity + 1) (flatObj G) A B := by
  unfold spanningB at h
  rw [hs] at h
  obtain ⟨u, hu, hf⟩ := List.all_eq_false.mp h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range, not_or, Classical.not_not] at hf
  obtain ⟨hk1, hnot⟩ := hf
  obtain ⟨j, hj, hjK⟩ : ∃ j, j < ft.arity ∧ ¬ u.2.contains j = true := Classical.byContradiction fun hc =>
    hnot fun j hj => Classical.byContradiction fun hjc => hc ⟨j, hj, hjc⟩
  have hK : ∀ i ∈ u.2, i < ft.arity := by
    have := List.all_eq_true.mp hk u hu
    rw [hk1, hs] at this
    simpa using this
  have hjK' : j ∉ u.2 := fun hm => hjK (List.contains_iff_mem.mpr hm)
  obtain ⟨A, B, hA, hB, hsplit⟩ := n_minus_one (fun i hi => Nat.lt_succ_of_lt (hK i hi))
    (short_of_missing hK hj hjK')
  refine ⟨u, hu, hk1, A, B, hA, hB, fun P hP hv G hG hf => ?_⟩
  have hn : ∀ x ∈ ofType P u.1, x.length = ft.arity := fun x hx => hP _ (mem_ofType'.mp hx) ft (hk1 ▸ hs)
  rw [hk1] at hn
  have hu' := uniqueOn_of_valid hv hu (hk1 ▸ hn) hK
  rw [hk1] at hu'
  exact hsplit _ (flat_length hn hG) (flat_unique hn hK hu' hG hf)

/-- Where each uniqueness on k spans its roles, a fact type attached to k's objectification, flattened, passes the arity
check: its key, the objectified fact type's, leaves one of its roles outside. -/
theorem objectify_spanning {fts : List FactType} {S : CSchema} {k : String} {ft : FactType}
    (hs : sigOf fts k = some ft) (h : spanningB fts S k = true) :
    ∀ u ∈ S.ucs, u.1 = k → shortKey (ft.arity + 1) u.2 = false := by
  intro u hu hk1
  unfold spanningB at h
  rw [hs] at h
  have := List.all_eq_true.mp h u hu
  simp only [hk1, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.mem_range] at this
  exact short_of_spanning fun i hi => List.contains_iff_mem.mp (this i hi)

/-! ## AREST's additions: process modeling -/

/-- Keep the Transition identity for obligations such as checking a distinct
workload for each of two transitions with the same source and target. -/
def namedTransitions (M : Machine) (P : List Fact) : List (String × Forecast.Trans String) :=
  let ts := (ofType P M.defined).filterMap fun x => if x.getD 1 "" = M.smd then some (x.getD 0 "") else none
  ts.flatMap fun t =>
    ((ofType P M.«from»).filter (·.getD 0 "" == t)).flatMap fun a =>
      ((ofType P M.to).filter (·.getD 0 "" == t)).map fun b => (t, ⟨a.getD 1 "", b.getD 1 "", 0, 0⟩)

/-- The process graph projects away transition names. Its estimates are
unused here. Timing proofs supply a separate weight from checked runs. -/
def processOf (M : Machine) (P : List Fact) : Forecast.Machine String :=
  let trans := (namedTransitions M P).map Prod.snd
  { statuses := (trans.flatMap fun t => [t.src, t.dst]).eraseDups, trans := trans }

theorem processOf_closed (M : Machine) (P : List Fact) : Forecast.Closed (processOf M P) := by
  intro t ht
  constructor <;> simp only [processOf] <;> rw [List.mem_eraseDups] <;> exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩

/-- The process check decides that the machine does not loop: no Status is reached again. -/
theorem process_acyclic (M : Machine) (P : List Fact) :
    Forecast.acyclicB (processOf M P) = true ↔ Forecast.Acyclic (processOf M P) :=
  ⟨fun h => ((Forecast.acyclicB_iff _).mp h).2, fun h => (Forecast.acyclicB_iff _).mpr ⟨processOf_closed M P, h⟩⟩

/-- **A process ends.** Where the process check passes, every run of the machine has fewer transitions than the machine
has statuses. -/
theorem process_ends {M : Machine} {P : List Fact} (h : Forecast.acyclicB (processOf M P) = true) {s : String}
    {ts : List (Forecast.Trans String)} (hp : Forecast.IsPath (processOf M P) s ts) (hne : ts ≠ []) :
    ts.length < (processOf M P).statuses.length :=
  Forecast.path_length_lt (processOf_closed M P) ((process_acyclic M P).mp h) hp hne

end Core
