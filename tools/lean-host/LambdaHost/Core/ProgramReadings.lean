import LambdaHost.Core.Bootstrap
import LambdaHost.Core.DomainKeys
import LambdaHost.Core.Vocabulary

/-!
A document consists of ordinary elementary FORML sentences. The roles in
a sentence are identified by its words and their placement, including
when the same noun occurs twice. There is no parallel list of relation
names, schema, rule order or variable bindings supplied to the reader.
-/
namespace Core.ProgramReadings
open ReadingMeaning (Entry)
open Verbalization (BReading Segmenter Tok)
open AtomReadings (Sentence)

abbrev Book := List Entry

def resolve (es : Book) (r : BReading) := es.find? (·.phrase == r)

def read (S : Segmenter) (es : Book) (s : Sentence) : Option Fact := do
  let (r, vs) ← AtomReadings.read S s
  let e ← resolve es r
  guard (e.ordered && vs.length == e.width)
  return (e.key, placedV e.placement vs)

/-- Select a canonical reading by relation. The inverse reader has only
the sentence. A shadowed or ill-positioned reading cannot be published. -/
def say (S : Segmenter) (es : Book) (f : Fact) : Option Sentence := do
  let e ← es.find? (fun e => e.key == f.1 && e.placement.isNone)
  guard (Verbalization.wfB S e.phrase && e.ordered && f.2.length == e.width && resolve es e.phrase == some e)
  return e.say f

theorem read_entry {S : Segmenter} {es : Book} {e : Entry}
    (hw : Verbalization.wfB S e.phrase) (ho : e.ordered) (hr : resolve es e.phrase = some e)
    {s : Sentence} (hs : e.admitted s) :
    read S es s = e.read S s := by
  obtain ⟨vs,hv,rfl⟩ := hs
  have ok : Verbalization.wf S (.fact e.phrase vs) := by
    simpa [Verbalization.wf, hw, Entry.width, Join.nounsOf] using hv
  have ra := (AtomReadings.read_iff S (e.words vs) (e.phrase,vs)).mpr
    (Verbalization.parse_verbalize S _ ok)
  simp [read, Entry.read, ra, hr, ho, hv, guard]

/-- Admitted alternate sentences have the same truth conditions as
membership of the row in primary order, even in unrelated populations. -/
theorem meaning {S : Segmenter} {es : Book} {e : Entry}
    (hw : Verbalization.wfB S e.phrase) (ho : e.ordered) (hr : resolve es e.phrase = some e)
    {s : Sentence} (hs : e.admitted s) :
    ∃ f, read S es s = some f ∧ e.covers f ∧ e.source s = Entry.target f := by
  obtain ⟨f,hf,hc,ht⟩ := (e.correspondence S hw ho).forward s hs
  exact ⟨f,(read_entry hw ho hr hs).trans hf,hc,ht⟩

theorem recover {S : Segmenter} {es : Book} {f : Fact} {s : Sentence}
    (h : say S es f = some s) : read S es s = some f := by
  unfold say at h
  obtain ⟨e, he, rest⟩ := Option.bind_eq_some_iff.mp h
  have hk := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  simp only [guard, Bool.and_eq_true, beq_iff_eq] at rest
  split at rest
  next ok =>
    obtain ⟨⟨⟨hw,ho⟩,len⟩,hr⟩ := ok
    have eq : e.say f = s := Option.some.inj rest
    subst s
    obtain ⟨adm,back⟩ := (e.correspondence S hw ho).backward f ⟨hk.1.symm,len⟩
    exact (read_entry hw ho hr adm).trans back
  next => cases rest

def writeAll (S : Segmenter) (es : Book) (p : List Fact) := p.mapM (say S es)
def readAll (S : Segmenter) (es : Book) (ss : List Sentence) := ss.mapM (read S es)

theorem recoverAll {S : Segmenter} {es : Book} {p : List Fact} {ss : List Sentence}
    (h : writeAll S es p = some ss) : readAll S es ss = some p := by
  unfold writeAll at h
  unfold readAll
  induction p generalizing ss with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨s,hs,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
    have same : s :: ys = ss := Option.some.inj eq
    rw [← same, List.mapM_cons, recover hs, ih hy]
    rfl

/-- Reconstruction preserves all eight executable components. The
order of storage can change. Positions and occurrence numbers are facts. -/
theorem replay {S : Segmenter} {es : Book} {p q : List Fact} {ss : List Sentence}
    (h : writeAll S es p = some ss) (hq : readAll S es ss = some q)
    {rows : List Fact} (hp : rows.Perm q) :
    Bootstrap.replay (Bootstrap.declarations rows) = Bootstrap.replay (Bootstrap.declarations p) := by
  have eq := Option.some.inj (hq.symm.trans (recoverAll h))
  subst q
  exact Bootstrap.replay_perm (hp.filter _)

def segmenter (es : Book) := Verbalization.vocabulary (es.flatMap (·.players)).eraseDups

/-- The only built-in signatures needed to read the dictionary. The same
signatures must be declared by the document. Other relations, including
objectifications, are resolved by the dictionary recovered below. -/
def dictionaryKeys := [hasRole, playedBy, hasReading, isPrimary, atPos,
  Bootstrap.ftOrder, Bootstrap.textOf, Bootstrap.uses]

def initial : Option Book := do
  let es ← (DomainKeys.structureKeys.filter (dictionaryKeys.contains ·.1)).mapM fun (k, ns, text) => do
    let ps := ns.map (·.splitOn " ")
    let r ← Verbalization.readingOfV ps (text.splitOn " ")
    return Entry.mk k ps (Verbalization.bind r) none
  guard ((es.map (·.key)).isPerm dictionaryKeys)
  return es

/-- Discover alternates for the position relation from the declared
texts. Its players are distinct. The full reconstruction checks this
placement against the explicitly numbered roles, including its own. -/
private def positions (es : Book) (p : List Fact) : Book := Id.run do
  let some e := es.find? (·.key == atPos) | return []
  let mut more := []
  for row in ofType p hasReading do
    let [k,r] := row | continue
    if k != atPos || [r] ∈ ofType p isPrimary then continue
    for pair in ofType p Bootstrap.textOf do
      let [id,text] := pair | continue
      if id != r then continue
      let some alt := Verbalization.readingOfV e.players (text.splitOn " ") | continue
      let a := Verbalization.bind alt
      let some pq := Join.permOf e.phrase a | continue
      more := {e with phrase := a, placement := some pq} :: more
  return more

def dictionary (ss : List Sentence) : Except String Book := do
  let some base := initial | throw "incomplete vocabulary for the dictionary"
  let S := segmenter base
  let rows := ss.filterMap (read S base)
  let more := positions base rows
  let alt := if more.isEmpty then [] else ss.filterMap (read S more)
  let es := ReadingMeaning.fromSpeech (← Bootstrap.recoverSpeech (rows ++ alt))
  unless (base ++ more).all es.contains do throw "the dictionary contradicts its own readings"
  unless (es.map (·.phrase)).eraseDups.length == es.length do throw "ambiguous predicate reading"
  return es

/-- Read every sentence again under the reconstructed vocabulary. A
success also checks that the reader chosen from the document agrees with
the vocabulary of the executable program. -/
def reopenWith (published : List String) (ss : List Sentence) : Except String (List Fact × Bootstrap.Model × CSchema) := do
  let es ← dictionary ss
  let S := segmenter es
  let some p := readAll S es ss | throw "unresolved fact or misplaced role in the program"
  let (m,cs) ← Bootstrap.replay (Bootstrap.declarations p)
  unless es == ReadingMeaning.stored m do throw "program vocabulary changed on replay"
  let extra := p.filter fun f => !Bootstrap.exported.contains f.1 && !published.contains f.1
  let expected := m.implications.flatMap (·.provenance m.modes)
  unless extra.isPerm expected do throw "unexpected statements or inconsistent derivation provenance"
  return (p,m,cs)


/-- A bare program admits only its own derivation provenance. -/
def reopen := reopenWith []

/-- The dictionary is recovered independently from the sentences. Once
its readings agree and provenance is complete, the whole document is
sufficient for replay. No model or schema is an argument to reopen. -/
theorem reopenWith_written {published : List String} {es : Book} {p : List Fact} {ss : List Sentence}
    {m : Bootstrap.Model} {cs : CSchema}
    (hw : writeAll (segmenter es) es p = some ss)
    (hd : dictionary ss = .ok es)
    (hp : Bootstrap.replay (Bootstrap.declarations p) = .ok (m,cs))
    (hm : es = ReadingMeaning.stored m)
    (hx : (p.filter fun f => !Bootstrap.exported.contains f.1 && !published.contains f.1).isPerm
      (m.implications.flatMap (·.provenance m.modes))) :
    reopenWith published ss = .ok (p,m,cs) := by
  subst es
  simp at hx
  simp [reopenWith, hd, recoverAll hw, hp, hx, Except.bind, bind, pure, Except.pure]

theorem reopen_written {es : Book} {p : List Fact} {ss : List Sentence}
    {m : Bootstrap.Model} {cs : CSchema}
    (hw : writeAll (segmenter es) es p = some ss)
    (hd : dictionary ss = .ok es)
    (hp : Bootstrap.replay (Bootstrap.declarations p) = .ok (m,cs))
    (hm : es = ReadingMeaning.stored m)
    (hx : (p.filter fun f => !Bootstrap.exported.contains f.1).isPerm
      (m.implications.flatMap (·.provenance m.modes))) :
    reopen ss = .ok (p,m,cs) := by
  apply reopenWith_written hw hd hp hm
  simpa using hx

/-- A supplied population cannot widen the set of permitted values by
asserting extra rows of the literal relation. The role is chosen from
the reviewed reading, including any inherited player. The conditions
on names keep literal keys distinct from one another and from facts. -/
theorem rejects_exactly {objs : List Verbalization.Obj} {n : Verbalization.Words}
    {vs : List String} {k : String} {j ar : Nat}
    (ok : enumerationsOK objs)
    (said : Verbalization.Obj.values n vs ∈ objs)
    (role : (k,j,ar) ∈ playedAr objs n)
    (apart : ∀ a ws, Verbalization.Obj.values a ws ∈ objs → valKey a ≠ k)
    (unique : ∀ a ws, Verbalization.Obj.values a ws ∈ objs → valKey n = valKey a → n = a)
    (P : List Fact) (f : Fact) :
    f ∈ denialViol P (schemaOf objs).lits (valTest (valKey n) k j ar) ↔
      ∃ (row : List String) (v : String), row.length = ar ∧ row[j]? = some v ∧
        (k,row) ∈ P ∧ v ∉ vs ∧ f = (k,row) := by
  have h := List.all_eq_true.mp ok (n,vs) (mem_valsOf.mpr said)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  have ha : agreed (valsOf objs) n vs := h.2
  have existsValue : vs ≠ [] := h.1.2
  let L := litsOfV (valsOf objs)
  have allowed : ∀ v, (valKey n,[v]) ∈ L ↔ v ∈ vs := by
    intro v
    unfold L
    rw [mem_litsOfV]
    constructor
    · rintro ⟨a,ws,w,hs,_,hw,eq⟩
      have names := unique a ws hs (Prod.mk.inj eq).1
      subst a
      have same : v = w := (List.cons.inj (Prod.mk.inj eq).2).1
      subst w
      exact (agreed_iff.mp ha _ hs v).mp hw
    · exact fun hv => ⟨n,vs,v,said,ha,hv,rfl⟩
  have clean : ∀ g ∈ L, g.1 ≠ k := by
    intro g hg
    obtain ⟨a,ws,_,hs,_,_,rfl⟩ := mem_litsOfV.mp hg
    exact apart a ws hs
  have members : ∀ row, (k,row) ∈ withLits L P ↔ (k,row) ∈ P := by
    intro row
    rw [mem_withLits]
    exact ⟨fun h => h.elim And.left (fun hx => False.elim (clean _ hx rfl)),
      fun h => .inl ⟨h,clean⟩⟩
  have literals : ∀ v, (valKey n,[v]) ∈ withLits L P ↔ v ∈ vs := by
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs existsValue
    intro v
    rw [mem_withLits, allowed]
    exact ⟨fun h => h.elim (fun hx => False.elim (hx.2 _ ((allowed w).mpr hw) rfl)) id, Or.inr⟩
  rw [mem_valTest (playedAr_lt role)]
  change (∃ (row : List String) (v : String), row.length = ar ∧ row[j]? = some v ∧
    (k,row) ∈ withLits L P ∧ (valKey n,[v]) ∉ withLits L P ∧ f = (k,row)) ↔ _
  simp only [members, literals]

structure Correct : Prop where
  values : ∀ {objs n vs k j ar}, enumerationsOK objs → Verbalization.Obj.values n vs ∈ objs →
    (k,j,ar) ∈ playedAr objs n →
    (∀ a ws, Verbalization.Obj.values a ws ∈ objs → valKey a ≠ k) →
    (∀ a ws, Verbalization.Obj.values a ws ∈ objs → valKey n = valKey a → n = a) →
    ∀ P f, f ∈ denialViol P (schemaOf objs).lits (valTest (valKey n) k j ar) ↔
      ∃ (row : List String) (v : String), row.length = ar ∧ row[j]? = some v ∧
        (k,row) ∈ P ∧ v ∉ vs ∧ f = (k,row)
  enumerated : ∀ {objs}, enumerationsOK objs → valsAgreed (valsOf objs) = valsOf objs
  document : ∀ {es p ss m cs}, writeAll (segmenter es) es p = some ss → dictionary ss = .ok es →
    Bootstrap.replay (Bootstrap.declarations p) = .ok (m,cs) → es = ReadingMeaning.stored m →
    (p.filter fun f => !Bootstrap.exported.contains f.1).isPerm (m.implications.flatMap (·.provenance m.modes)) →
    reopen ss = .ok (p,m,cs)
  truth : ∀ {S es e}, Verbalization.wfB S (Entry.phrase e) → e.ordered → resolve es e.phrase = some e →
    ∀ {s}, e.admitted s → ∃ f, read S es s = some f ∧ e.covers f ∧ e.source s = Entry.target f
  exactRows : ∀ {S es p ss}, writeAll S es p = some ss → readAll S es ss = some p
  executable : ∀ {S es p q ss}, writeAll S es p = some ss → readAll S es ss = some q →
    ∀ {rows : List Fact}, rows.Perm q →
      Bootstrap.replay (Bootstrap.declarations rows) = Bootstrap.replay (Bootstrap.declarations p)

theorem correct : Correct := ⟨rejects_exactly, valsAgreed_of_enumerationsOK, reopen_written, meaning, recoverAll, replay⟩


end Core.ProgramReadings
