import LambdaHost.Core.Rebuild
import LambdaHost.Core.Csdp
import LambdaHost.Core.AtomReadings
import LambdaHost.SemanticRoundTrip

/-!
An English fact is true if a row of the population has the required
values in the order *specified by that reading*. The executable reader
instead places the supplied values in primary order, then queries a
relation. These two interpretations must agree for arbitrary populations.

The list of declarations comes from the FORML objects. A second list
is obtained solely from the model reconstructed from stored relations.
A matching sentence alone would miss a reversed ring or a wrong key.
-/
namespace Core.ReadingMeaning
open Verbalization (BReading Words Segmenter Tok verbalize)
open Bootstrap (Model)

abbrev Placement := Option (List Nat × List Nat)

structure Entry where
  key : String
  players : List Words
  phrase : BReading
  placement : Placement
  deriving DecidableEq, Repr

namespace Entry
def width (e : Entry) := (Join.nounsOf e.phrase).length

/-- Source order, from each spoken position to its primary role. -/
def inWords (e : Entry) (row : List String) :=
  match e.placement with
  | none => row
  | some (p, _) => Join.toAlt p row

def ordered (e : Entry) : Bool :=
  match e.placement with
  | none => true
  | some (p,q) => Join.permB e.width p q

def words (e : Entry) (vs : List String) : List Tok := verbalize (.fact e.phrase vs)

def admitted (e : Entry) (s : List Tok) : Prop :=
  ∃ vs : List String, vs.length = e.width ∧ s = e.words vs

def covers (e : Entry) (f : Fact) : Prop := f.1 = e.key ∧ f.2.length = e.width

/-- A witness is an actual row, in primary order. No use of the parser,
resolution, or the inverse placement used by the compiler. -/
def source (e : Entry) (s : List Tok) (P : List Fact) : Prop :=
  ∃ row, (e.key, row) ∈ P ∧ row.length = e.width ∧ e.words (e.inWords row) = s

def target (f : Fact) (P : List Fact) : Prop := f.2 ∈ ofType P f.1

def read (e : Entry) (S : Segmenter) (s : List Tok) : Option Fact := do
  let (r, vs) ← AtomReadings.read S s
  guard (r == e.phrase)
  return (e.key, placedV e.placement vs)

def say (e : Entry) (f : Fact) := e.words (e.inWords f.2)

theorem inverse (e : Entry) (h : e.ordered) (xs : List String) (hx : xs.length = e.width) :
    (e.inWords xs).length = e.width ∧ (placedV e.placement xs).length = e.width ∧
    placedV e.placement (e.inWords xs) = xs ∧ e.inWords (placedV e.placement xs) = xs := by
  unfold ordered at h
  unfold inWords placedV
  cases hp : e.placement with
  | none => simp [hx]
  | some pq =>
    obtain ⟨p,q⟩ := pq
    rw [hp] at h
    change Join.permB e.width p q = true at h
    obtain ⟨lp,lq,_⟩ := Join.permB_spec h
    exact ⟨by simp [Join.toAlt, lp], by simp [Join.toPrim, lq],
      Join.toPrim_toAlt h hx, Join.toAlt_toPrim h hx⟩

theorem parsed (e : Entry) (S : Segmenter) (h : Verbalization.wfB S e.phrase)
    {vs : List String} (hv : vs.length = e.width) :
    e.read S (e.words vs) = some (e.key, placedV e.placement vs) := by
  have hw : Verbalization.wf S (.fact e.phrase vs) := by
    simpa [Verbalization.wf, h, width, Join.nounsOf] using hv
  have ha := (AtomReadings.read_iff S (e.words vs) (e.phrase,vs)).mpr
    (Verbalization.parse_verbalize S _ hw)
  simp [read, ha, guard]

/-- Each admitted sentence is equivalent on every population to the
compiled query. The converse reconstructs every well-typed fact. -/
theorem correspondence (e : Entry) (S : Segmenter) (hw : Verbalization.wfB S e.phrase) (hp : e.ordered) :
    Verbalization.SemanticRoundTrip (e.read S) e.say e.admitted e.covers e.source target := by
  constructor
  · rintro _ ⟨vs,hv,rfl⟩
    obtain ⟨_,len,_,back⟩ := e.inverse hp vs hv
    refine ⟨_, e.parsed S hw hv, ⟨rfl,len⟩, ?_⟩
    funext P
    apply propext
    simp only [source, target, mem_ofType]
    constructor
    · rintro ⟨row, inP, arity, same⟩
      have eq := congrArg (e.read S) same
      obtain ⟨l,_,inv,_⟩ := e.inverse hp row arity
      rw [e.parsed S hw l, e.parsed S hw hv, inv] at eq
      rw [← (Prod.mk.inj (Option.some.inj eq)).2]
      exact inP
    · intro inP
      exact ⟨_,inP,len,congrArg e.words back⟩
  · rintro ⟨k,row⟩ ⟨hk,hr⟩
    change k = e.key at hk
    subst k
    obtain ⟨l,_,inv,_⟩ := e.inverse hp row hr
    refine ⟨⟨_,l,rfl⟩, ?_⟩
    exact (e.parsed S hw l).trans (by rw [inv])

/-- Agreement with the app's instance parser, including alternate order.
A reflected subtype link has its own role pair and is not an additional
population table. This check is for declared fact types only. -/
def resolves (ds : Named) (alts : List (BReading × BReading)) (e : Entry) : Bool :=
  (ds.first[e.phrase]?.isSome || alts.any (·.2 == e.phrase)) &&
    resolveIn ds alts e.phrase == some (e.key,e.placement)

/-- What the index of the declared readings holds, or an alternate says, is among the readings listed. -/
theorem listed {ds : Named} {alts : List (BReading × BReading)} {r : BReading}
    (h : (ds.first[r]?.isSome || alts.any (·.2 == r)) = true) :
    r ∈ ds.list.map Prod.fst ++ alts.map Prod.snd := by
  rw [Bool.or_eq_true] at h
  rw [List.mem_append]
  rcases h with h | h
  · refine Or.inl ?_
    have hf : ds.first = firstFrom ds.list 0 := ds.formed.2.1
    rw [hf, firstFrom_get, Option.isSome_map, List.findIdx?_isSome, List.any_eq_true] at h
    obtain ⟨x, hx, he⟩ := h
    exact List.mem_map.mpr ⟨x, hx, by simpa using he⟩
  · refine Or.inr ?_
    rw [List.any_eq_true] at h
    obtain ⟨x, hx, he⟩ := h
    exact List.mem_map.mpr ⟨x, hx, by simpa using he⟩

theorem instance_agrees (e : Entry) (S : Segmenter) (objs : List Verbalization.Obj)
    (hr : resolves (namedOf objs) (altsOf objs) e) (hw : Verbalization.wfB S e.phrase)
    {vs : List String} (hv : vs.length = e.width) :
    e.read S (e.words vs) = instanceOf objs (.fact e.phrase vs) := by
  rw [e.parsed S hw hv]
  simp only [resolves, Bool.and_eq_true, beq_iff_eq, ← resolve_eq] at hr
  have hl := listed hr.1
  apply Eq.symm
  apply instanceOf_exact _ hr.2 hv
  simpa [namedOf, named, Function.comp_def] using hl

end Entry

/-- The complete vocabulary of a declaration in source order. The keys
include objectifications, e.g. "Constraint spans Role" has key ConstraintSpan.
An unresolved alternate invalidates the whole inventory. -/
def declarations (objs : List Verbalization.Obj) : Option (List Entry) := do
  let ds := namedOf objs
  let alts := altsOf objs
  let entries ← (declared objs).eraseDups.mapM fun r => do
    let k ← ftKeyIn ds r
    let nouns := Join.nounsOf r
    let rs := ((alts.filter (·.1 == r)).map Prod.snd).eraseDups
    let others ← rs.mapM fun a => do
      let pq ← Join.permOf r a
      return Entry.mk k nouns a (some pq)
    return Entry.mk k nouns r none :: others
  return entries.flatten

/-- declarations, the repeats erased and the alternates found by an index. -/
def declarationsFast (objs : List Verbalization.Obj) : Option (List Entry) := do
  let ds := namedOf objs
  let others := byKey (·.1) (altsOf objs)
  let entries ← (eraseDupsH (declared objs)).mapM fun r => do
    let k ← ftKeyIn ds r
    let nouns := Join.nounsOf r
    let rs := ((others.getD r []).map Prod.snd).eraseDups
    let others ← rs.mapM fun a => do
      let pq ← Join.permOf r a
      return Entry.mk k nouns a (some pq)
    return Entry.mk k nouns r none :: others
  return entries.flatten

@[csimp] theorem declarations_eq_declarationsFast : @declarations = @declarationsFast := by
  funext objs
  simp only [declarations, declarationsFast, byKey_get, eraseDupsH_eq]

/-- A direct subtype link reflects as a fact type, with two roles. It
describes inclusion. It is excluded from ordinary application tables. -/
def subtypes (objs : List Verbalization.Obj) : List Entry :=
  (subtypePairs objs).eraseDups.map fun (a,b) =>
    ⟨Bootstrap.subName (" ".intercalate a) (" ".intercalate b), [a,b],
      ⟨a,[(["is","a","subtype","of"], [], b)],[]⟩,none⟩

/-- Obtain the other side only from the reopened model. Positions,
including the order of equal players, come from role identities. -/
def fromSpeech (speech : List Verbalization.FactType) : List Entry :=
  speech.flatMap fun f =>
    f.readings.mapIdx fun i t =>
      let primary := List.range f.players.length
      let pq := if i == 0 && t.order == primary then none
        else some (t.order, primary.map t.order.idxOf)
      ⟨f.name, f.players, Verbalization.bind (Verbalization.render f t), pq⟩

def stored (m : Model) : List Entry := fromSpeech m.speech

/-- A schema must account for every member on each side. A missing
declaration is a failure even when the surviving vocabulary is empty. -/
def aligned (objs : List Verbalization.Obj) (m : Model) : Bool :=
  match declarations objs with
  | none => false
  | some es =>
    let ds := namedOf objs
    let alts := altsOf objs
    let all := es ++ subtypes objs
    all == stored m && es.all (Entry.resolves ds alts) && all.all Entry.ordered

/-- The grammar obligation belongs to the segmenter selected by the caller. -/
def checked (S : Segmenter) (objs : List Verbalization.Obj) (m : Model) : Bool :=
  aligned objs m && (stored m).all (fun e => Verbalization.wfB S e.phrase)

structure Agreement (S : Segmenter) (objs : List Verbalization.Obj) (m : Model) : Prop where
  exactInventory : ∃ es, declarations objs = some es ∧ es ++ subtypes objs = stored m
  meanings : ∀ e ∈ stored m,
    Verbalization.SemanticRoundTrip (e.read S) e.say e.admitted e.covers e.source Entry.target
  executable : ∀ es, declarations objs = some es → ∀ e ∈ es, ∀ vs : List String,
    vs.length = e.width → e.read S (e.words vs) = instanceOf objs (.fact e.phrase vs)

theorem agreement (S : Segmenter) (objs : List Verbalization.Obj) (m : Model)
    (h : checked S objs m) : Agreement S objs m := by
  simp only [checked, aligned, Bool.and_eq_true, List.all_eq_true] at h
  cases hd : declarations objs with
  | none => simp [hd] at h
  | some es =>
    simp only [hd, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨same,res⟩,perm⟩,wf⟩ := h
    refine ⟨⟨es,hd,same⟩, ?_, ?_⟩
    · intro e he
      exact e.correspondence S (wf e he) (perm e (same.symm ▸ he))
    · intro xs hx
      cases Option.some.inj (hd.symm.trans hx)
      intro e he vs len
      exact e.instance_agrees S objs (res e he) (wf e (same ▸ List.mem_append_left _ he)) len

/-- A client can inspect an application row through either spelling of
its predicate and still observe the same fact, in every population. -/
theorem truth (S : Segmenter) (objs : List Verbalization.Obj) (m : Model)
    (h : checked S objs m) (es : List Entry) (hd : declarations objs = some es)
    (e : Entry) (he : e ∈ es) (vs : List String) (hv : vs.length = e.width) (P : List Fact) :
    e.source (e.words vs) P ↔ ∃ f, instanceOf objs (.fact e.phrase vs) = some f ∧ f ∈ P := by
  have a := agreement S objs m h
  obtain ⟨_,hx,eq⟩ := a.exactInventory
  cases Option.some.inj (hd.symm.trans hx)
  have hs := a.meanings e (eq ▸ List.mem_append_left _ he)
  obtain ⟨f,hr,_,same⟩ := hs.forward _ ⟨vs,hv,rfl⟩
  rw [← a.executable es hd e he vs hv, hr, same]
  simp [Entry.target, mem_ofType]

def Correct : Prop :=
  (∀ S objs m, checked S objs m → Agreement S objs m) ∧
  (∀ S objs m, checked S objs m → ∀ es, declarations objs = some es → ∀ e ∈ es,
    ∀ vs : List String, vs.length = e.width → ∀ P : List Fact,
    e.source (e.words vs) P ↔ ∃ f, instanceOf objs (.fact e.phrase vs) = some f ∧ f ∈ P)

theorem correct : Correct := ⟨agreement,truth⟩

end Core.ReadingMeaning

