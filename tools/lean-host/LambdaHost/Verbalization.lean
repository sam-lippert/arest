/-
The paper's Proposition 1 (Canonicalization of admitted readings), with the round trip proved rather than cited.

Part A is the algebra of the proposition, for any parse, compile and verbalize: the round trip (re-parsing what a
compiled object verbalizes to compiles back to that object) is the one property it needs, and from it
nf = verbalize ∘ compile ∘ parse is idempotent and nf(r) ∼ r for the kernel equivalence of compile ∘ parse. This
is the step the paper's proof takes from NORMA.

Part B is a model of the admitted families and the proof of that round trip for it: object-type declarations (an
entity type and its reference mode, a value type, a subtype), elementary fact-type readings of any arity, asserted or
derived, and the constraints that set a quantifier (at most one, exactly one, some) before the second role of a
binary reading. A sentence is a list of tokens: a keyword phrase is one token, as the reader's lexer makes it, and
the lexical condition of Definition 4 (a declared name holds no formal item) is what lets the lexer do so. The family
is chosen by the keywords alone; a reading's nouns and predicate text are told apart by a segmentation, and the proof
holds for any segmentation with two properties: a well-formed reading's words split back into it, and a noun followed by
text splits back into that noun and that text.

Part C gives two segmentations with those properties proved. C1 tells noun words from predicate words by a
classifier. C2 is the precursor's (GraphDL's toPredicate over nounListToRegex): the vocabulary's declared noun names
matched longest first on word boundaries, the rest predicate text. Its condition is local and checkable: at each role
the longest declared noun matching there is that role's noun, and inside predicate text no declared noun matches.

Not covered, and so still the paper's claim alone: the lexer (that the lexical condition makes keyword phrases
tokens), the hyphen that binds an adjective to a noun, objectification, derivation readings, state-machine readings,
the other constraint kinds (frequency, ring, value comparison, subset, equality, exclusion, value, cardinality) and
their modality. A sentence whose compiled object drops a clause (a prohibition whose last clause compares two values,
which compiles to a population restriction holding nothing of the comparison) is outside every family here: its
round trip fails in the compile, not the verbalizer, and Part A says that is where it must be settled.
-/
namespace Verbalization

/-! ## Part A: what Proposition 1 needs of the round trip -/

section Canonical
variable {Sent Syn Obj : Type} (parse : Sent → Option Syn) (compile : Syn → Obj) (verbalize : Obj → Sent)

/-- nf = verbalize ∘ compile ∘ parse, defined where parse is. -/
def nf (r : Sent) : Option Sent := (parse r).map fun s => verbalize (compile s)

/-- The kernel equivalence of compile ∘ parse: two sentences are equivalent when they compile to one object. -/
def Equiv (r r' : Sent) : Prop := (parse r).map compile = (parse r').map compile

/-- The round trip over what parsing yields: what a parsed sentence compiles to, verbalized and parsed again,
compiles to it again. -/
def RoundTrip : Prop :=
  ∀ r s, parse r = some s → (parse (verbalize (compile s))).map compile = some (compile s)

variable {parse compile verbalize}

/-- nf(r) ∼ r. -/
theorem nf_equiv (rt : RoundTrip parse compile verbalize) {r r' : Sent}
    (h : nf parse compile verbalize r = some r') : Equiv parse compile r' r := by
  unfold nf at h
  cases hp : parse r with
  | none => simp [hp] at h
  | some s =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    unfold Equiv
    rw [rt r s hp, hp]
    rfl

/-- nf ∘ nf = nf. -/
theorem nf_idem (rt : RoundTrip parse compile verbalize) {r r' : Sent}
    (h : nf parse compile verbalize r = some r') : nf parse compile verbalize r' = some r' := by
  unfold nf at h ⊢
  cases hp : parse r with
  | none => simp [hp] at h
  | some s =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    have hr := rt r s hp
    cases hq : parse (verbalize (compile s)) with
    | none => simp [hq] at hr
    | some s' =>
      simp only [hq, Option.map_some, Option.some.injEq] at hr
      simp [hr]

end Canonical

/-! ## Part B: the admitted families, and their round trip -/

inductive Quant where
  | atMostOne
  | exactlyOne
  | some
deriving DecidableEq, Repr

/-- The formal items: each keyword phrase is one token. -/
inductive Kw where
  | each
  | quant (q : Quant)
  | isAnEntityType
  | isAValueType
  | isASubtypeOf
  | derived
deriving DecidableEq, Repr

inductive Tok where
  | kw (k : Kw)
  | word (w : String)
  | ref (mode : String)
deriving DecidableEq, Repr

abbrev Words := List String

/-- An elementary fact-type reading: a noun, then each further role as its predicate text and its noun, then the
predicate text after the last role (empty for most binaries, the whole predicate of a unary). -/
structure Reading where
  head : Words
  mids : List (Words × Words)
  tail : Words
deriving DecidableEq, Repr

def Reading.words (r : Reading) : Words := r.head ++ (r.mids.flatMap fun m => m.1 ++ m.2) ++ r.tail

inductive Obj where
  | entityType (n : Words) (refMode : String)
  | valueType (n : Words)
  | subtype (sub sup : Words)
  | factType (r : Reading) (derived : Bool)
  /-- Each a pred q b tail: the quantifier q before the second role of the binary reading a pred b tail. -/
  | quantified (q : Quant) (a pred b tail : Words)
deriving DecidableEq, Repr

def ws (w : Words) : List Tok := w.map Tok.word

/-- The primary reading of each object. -/
def verbalize : Obj → List Tok
  | .entityType n m => ws n ++ [.ref m, .kw .isAnEntityType]
  | .valueType n => ws n ++ [.kw .isAValueType]
  | .subtype a b => ws a ++ .kw .isASubtypeOf :: ws b
  | .factType r d => ws r.words ++ (if d then [.kw .derived] else [])
  | .quantified q a p b t => .kw .each :: (ws (a ++ p) ++ .kw (.quant q) :: ws (b ++ t))

/-! ### The pieces every segmentation shares -/

/-- The longest prefix whose elements satisfy p, and what follows it. -/
def span (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => if p x then let r := span p xs; (x :: r.1, r.2) else ([], x :: xs)

/-- The tokens before the first keyword, and that keyword and what follows it. -/
def breakKw : List Tok → List Tok × Option (Kw × List Tok)
  | [] => ([], none)
  | .kw k :: rest => ([], some (k, rest))
  | t :: rest => let r := breakKw rest; (t :: r.1, r.2)

/-- The words of tokens that are all words. -/
def words? : List Tok → Option Words
  | [] => some []
  | .word w :: rest => (words? rest).map (w :: ·)
  | _ => none

/-- The noun of an entity type and its reference mode: words, then the mode. -/
def entityPre : List Tok → Option (Words × String)
  | [.ref m] => some ([], m)
  | .word w :: rest => (entityPre rest).map fun p => (w :: p.1, p.2)
  | _ => none

/-- The words that follow a reading's first noun: each further role's text and noun, then the tail. -/
def restOf (ms : List (Words × Words)) (tl : Words) : Words := (ms.flatMap fun m => m.1 ++ m.2) ++ tl

theorem words_eq (r : Reading) : r.words = r.head ++ restOf r.mids r.tail := by
  simp [Reading.words, restOf, List.append_assoc]

theorem breakKw_ws (w : Words) (rest : List Tok) (k : Kw) :
    breakKw (ws w ++ .kw k :: rest) = (ws w, some (k, rest)) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, breakKw] at ih ⊢; simp [ih]

theorem breakKw_ws_nil (w : Words) : breakKw (ws w) = (ws w, none) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, breakKw] at ih ⊢; simp [ih]

theorem breakKw_ws_ref (w : Words) (m : String) (k : Kw) :
    breakKw (ws w ++ [.ref m, .kw k]) = (ws w ++ [.ref m], some (k, [])) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, breakKw] at ih ⊢; simp [ih]

theorem words_ws (w : Words) : words? (ws w) = some w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, words?] at ih ⊢; simp [ih]

theorem entityPre_ws (w : Words) (m : String) : entityPre (ws w ++ [.ref m]) = some (w, m) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ws, entityPre] at ih ⊢; simp [ih]

theorem pos_of_ne_nil {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem drop_append_length (a p : List α) : (a ++ p).drop a.length = p := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ### The families, over any segmentation of a reading

A segmentation says how a reading's words come apart into its nouns and its predicate text. The families need two
properties of it: a well-formed reading's words split back into that reading, and a noun followed by text splits
back into that noun and that text. -/

structure Segmenter where
  /-- The noun a word list opens with, and what follows it. -/
  nounSplit : Words → Words × Words
  /-- The reading of a word list. -/
  readingOf : Words → Option Reading
  nounOK : Words → Bool
  pairOK : Words → Words → Bool
  readingOK : Reading → Bool
  pair_split : ∀ a p, pairOK a p = true → nounSplit (a ++ p) = (a, p)
  reading_split : ∀ r, readingOK r = true → readingOf r.words = some r

section Families
variable (S : Segmenter)

/-- A quantified constraint, after its "Each": the reading's words around its one quantifier. -/
def parseQuant (rest : List Tok) : Option Obj :=
  match breakKw rest with
  | (pre, some (.quant q, post)) => do
    let w1 ← words? pre
    let w2 ← words? post
    let (a, p) := S.nounSplit w1
    let (b, t) := S.nounSplit w2
    pure (.quantified q a p b t)
  | _ => none

/-- A declaration or a reading: chosen by the first keyword, or by there being none. -/
def parseDecl (ts : List Tok) : Option Obj :=
  match breakKw ts with
  | (pre, some (.isASubtypeOf, post)) => do
    let a ← words? pre
    let b ← words? post
    pure (.subtype a b)
  | (pre, some (.isAValueType, [])) => (words? pre).map .valueType
  | (pre, some (.isAnEntityType, [])) => (entityPre pre).map fun p => .entityType p.1 p.2
  | (pre, some (.derived, [])) => ((words? pre).bind S.readingOf).map (.factType · true)
  | (pre, none) => ((words? pre).bind S.readingOf).map (.factType · false)
  | _ => none

/-- The family is chosen by the keywords: a sentence that opens with "Each" is a quantified constraint. -/
def parseRaw : List Tok → Option Obj
  | .kw .each :: rest => parseQuant S rest
  | ts => parseDecl S ts

/-- The well-formed objects, as the segmentation judges their nouns and readings. -/
def wf : Obj → Bool
  | .entityType n _ => S.nounOK n
  | .valueType n => S.nounOK n
  | .subtype a b => S.nounOK a && S.nounOK b
  | .factType r _ => S.readingOK r
  | .quantified _ a p b t => S.pairOK a p && !p.isEmpty && S.pairOK b t

/-- parse: the parser's object where it is well formed. -/
def parse (ts : List Tok) : Option Obj :=
  match parseRaw S ts with
  | some o => if wf S o then some o else none
  | none => none

theorem parseRaw_decl {ts : List Tok} (h : ∀ rest, ts ≠ .kw .each :: rest) : parseRaw S ts = parseDecl S ts := by
  unfold parseRaw
  split
  · rename_i rest; exact absurd rfl (h rest)
  · rfl

theorem ws_append_ne_each (w : Words) (rest' : List Tok) (h : ∀ r, rest' ≠ .kw .each :: r) :
    ∀ r, ws w ++ rest' ≠ .kw .each :: r := by
  intro r e
  cases w with
  | nil => exact h r (by simpa [ws] using e)
  | cons x xs => simp [ws] at e

/-- The round trip: a well-formed object's primary reading parses back to it. -/
theorem parse_verbalize (o : Obj) (h : wf S o = true) : parse S (verbalize o) = some o := by
  have hraw : parseRaw S (verbalize o) = some o := by
    cases o with
    | entityType n m =>
      simp only [verbalize]
      rw [parseRaw_decl S (ws_append_ne_each n _ (by intro r e; simp at e)), parseDecl, breakKw_ws_ref]
      simp [entityPre_ws]
    | valueType n =>
      simp only [verbalize]
      rw [parseRaw_decl S (ws_append_ne_each n _ (by intro r e; simp at e)), parseDecl, breakKw_ws]
      simp [words_ws]
    | subtype a b =>
      simp only [verbalize]
      rw [parseRaw_decl S (ws_append_ne_each a _ (by intro r e; simp at e)), parseDecl, breakKw_ws]
      simp [words_ws]
    | factType r d =>
      simp only [wf] at h
      cases d with
      | true =>
        simp only [verbalize, ite_true]
        rw [parseRaw_decl S (ws_append_ne_each _ _ (by intro r e; simp at e)), parseDecl, breakKw_ws]
        simp [words_ws, S.reading_split r h]
      | false =>
        simp only [verbalize, Bool.false_eq_true, ite_false, List.append_nil]
        rw [parseRaw_decl S (by simpa using ws_append_ne_each r.words [] (by intro r e; simp at e)), parseDecl,
          breakKw_ws_nil]
        simp [words_ws, S.reading_split r h]
    | quantified q a p b t =>
      simp only [wf, Bool.and_eq_true] at h
      obtain ⟨⟨hap, _⟩, hbt⟩ := h
      simp only [verbalize, parseRaw, parseQuant, breakKw_ws]
      simp [words_ws, S.pair_split a p hap, S.pair_split b t hbt]
  simp [parse, hraw, h]

/-! ### Proposition 1 for the admitted families -/

/-- The admitted sentences R: the primary readings of the well-formed objects. -/
def Admitted (r : List Tok) : Prop := ∃ o, wf S o = true ∧ verbalize o = r

theorem parse_defined {r : List Tok} (h : Admitted S r) : (parse S r).isSome := by
  obtain ⟨o, hw, rfl⟩ := h
  simp [parse_verbalize S o hw]

theorem wf_of_parse {r : List Tok} {o : Obj} (h : parse S r = some o) : wf S o = true := by
  unfold parse at h
  split at h
  · split at h
    · simp at h; subst h; assumption
    · simp at h
  · simp at h

/-- The round trip over what parsing yields, as Part A states it (compile is the identity here). -/
theorem roundTrip : RoundTrip (parse S) id verbalize := by
  intro r s hp
  simp [parse_verbalize S s (wf_of_parse S hp)]

/-- Proposition 1 for the admitted families, without NORMA: parse is defined on every admitted sentence and is a
function, and nf = verbalize ∘ parse is idempotent with nf(r) ∼ r. -/
theorem canonicalization {r r' : List Tok} (h : Admitted S r) :
    (parse S r).isSome ∧
    (nf (parse S) id verbalize r = some r' →
      nf (parse S) id verbalize r' = some r' ∧ Equiv (parse S) id r' r) :=
  ⟨parse_defined S h, fun hn => ⟨nf_idem (roundTrip S) hn, nf_equiv (roundTrip S) hn⟩⟩

/-- On an admitted sentence nf is the identity: the primary reading is its own normal form. -/
theorem nf_admitted {r : List Tok} (h : Admitted S r) : nf (parse S) id verbalize r = some r := by
  obtain ⟨o, hw, rfl⟩ := h
  simp [nf, parse_verbalize S o hw]

/-- Distinct well-formed objects have distinct primary readings. -/
theorem verbalize_injective {o o' : Obj} (h : wf S o = true) (h' : wf S o' = true)
    (e : verbalize o = verbalize o') : o = o' := by
  have := parse_verbalize S o h
  rw [e, parse_verbalize S o' h'] at this
  exact (Option.some.inj this).symm

end Families

/-! ## Part C: two segmentations

C1 tells a noun's words from the predicate's by a classifier (a capitalized word, say). C2 is the precursor's: the
reader splits a reading by the vocabulary's declared noun names, the longest first, on word boundaries, and what lies
between them is predicate text (GraphDL's toPredicate over nounListToRegex). Its condition is local and checkable: at
each role the longest declared noun that matches there is that role's noun, and inside predicate text no declared
noun matches. -/

/-! ### C1: a classifier of noun words -/

section Classifier
variable (isNoun : String → Bool)

def noun (n : Words) : Bool := !n.isEmpty && n.all isNoun
def tailText (t : Words) : Bool := t.all (fun x => !isNoun x)
def text (t : Words) : Bool := !t.isEmpty && tailText isNoun t

def segs : Nat → Words → List (Words × Words) × Words
  | 0, w => ([], w)
  | f + 1, w =>
    let (t, rest) := span (fun x => !isNoun x) w
    match rest with
    | [] => ([], t)
    | y :: ys =>
      let (n, rest') := span isNoun (y :: ys)
      let r := segs f rest'
      ((t, n) :: r.1, r.2)

def parseReadingC (w : Words) : Option Reading :=
  let (h, rest) := span isNoun w
  let r := segs isNoun w.length rest
  some ⟨h, r.1, r.2⟩

def wfReadingC (r : Reading) : Bool :=
  noun isNoun r.head && r.mids.all (fun m => text isNoun m.1 && noun isNoun m.2) && tailText isNoun r.tail

theorem span_append (p : α → Bool) (xs ys : List α) (hx : ∀ x ∈ xs, p x = true)
    (hy : ∀ y ys', ys = y :: ys' → p y = false) : span p (xs ++ ys) = (xs, ys) := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' => simp [span, hy y ys' rfl]
  | cons x xs ih =>
    have h1 : p x = true := hx x (by simp)
    have h2 : ∀ z ∈ xs, p z = true := fun z hz => hx z (by simp [hz])
    simp [span, h1, ih h2]

theorem all_true_of_noun {n : Words} (h : noun isNoun n = true) : ∀ x ∈ n, isNoun x = true := by
  simp [noun, List.all_eq_true] at h; exact h.2

theorem ne_nil_of_noun {n : Words} (h : noun isNoun n = true) : n ≠ [] := by
  simp [noun] at h; intro e; simp [e] at h

theorem not_noun_of_tail {t : Words} (h : tailText isNoun t = true) : ∀ x ∈ t, isNoun x = false := by
  simp [tailText, List.all_eq_true] at h; exact h

theorem not_noun_of_text {t : Words} (h : text isNoun t = true) : ∀ x ∈ t, isNoun x = false := by
  simp [text, Bool.and_eq_true] at h; exact not_noun_of_tail isNoun h.2

theorem ne_nil_of_text {t : Words} (h : text isNoun t = true) : t ≠ [] := by
  simp [text] at h; intro e; simp [e] at h

theorem startsText_rest (ms : List (Words × Words)) (tl : Words)
    (hm : ms.all (fun m => text isNoun m.1 && noun isNoun m.2) = true) (ht : tailText isNoun tl = true) :
    ∀ y ys, restOf ms tl = y :: ys → isNoun y = false := by
  intro y ys e
  cases ms with
  | nil => exact not_noun_of_tail isNoun ht y (by simp [restOf] at e; simp [e])
  | cons m ms' =>
    obtain ⟨t, n⟩ := m
    simp only [List.all_cons, Bool.and_eq_true] at hm
    have htx := hm.1.1
    cases t with
    | nil => exact absurd rfl (ne_nil_of_text isNoun htx)
    | cons t0 ts =>
      simp only [restOf, List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq] at e
      rw [← e.1]
      exact not_noun_of_text isNoun htx t0 (by simp)

theorem segs_rest (ms : List (Words × Words)) (tl : Words) (f : Nat) (hf : ms.length + 1 ≤ f)
    (hm : ms.all (fun m => text isNoun m.1 && noun isNoun m.2) = true) (ht : tailText isNoun tl = true) :
    segs isNoun f (restOf ms tl) = (ms, tl) := by
  induction ms generalizing f with
  | nil =>
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hs : span (fun x => !isNoun x) tl = (tl, []) := by
      have := span_append (fun x => !isNoun x) tl [] (fun x hx => by simp [not_noun_of_tail isNoun ht x hx])
        (fun _ _ h => by cases h)
      simpa using this
    simp [segs, restOf, hs]
  | cons m ms ih =>
    obtain ⟨t, n⟩ := m
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.all_cons, Bool.and_eq_true] at hm
    obtain ⟨⟨htx, hn⟩, hms⟩ := hm
    have hR := startsText_rest isNoun ms tl hms ht
    cases n with
    | nil => exact absurd rfl (ne_nil_of_noun isNoun hn)
    | cons n0 ns =>
      have hs1 : span (fun x => !isNoun x) (t ++ (n0 :: ns ++ restOf ms tl)) = (t, n0 :: ns ++ restOf ms tl) :=
        span_append _ _ _ (fun x hx => by simp [not_noun_of_text isNoun htx x hx])
          (fun y _ h => by
            simp only [List.cons_append, List.cons.injEq] at h
            rw [← h.1]; simp [all_true_of_noun isNoun hn n0 (by simp)])
      have hs2 : span isNoun (n0 :: ns ++ restOf ms tl) = (n0 :: ns, restOf ms tl) :=
        span_append _ _ _ (fun x hx => all_true_of_noun isNoun hn x hx) hR
      have hih := ih f' (by simp at hf; omega) hms
      have e : restOf ((t, n0 :: ns) :: ms) tl = t ++ (n0 :: ns ++ restOf ms tl) := by
        simp [restOf, List.append_assoc]
      rw [e]
      unfold segs
      rw [hs1]
      simp only [List.cons_append] at hs2 ⊢
      simp only [hs2, hih]

theorem length_le_restOf (ms : List (Words × Words)) (tl : Words) (hm : ∀ m ∈ ms, m.1 ≠ []) :
    ms.length ≤ (restOf ms tl).length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have h1 := pos_of_ne_nil (hm m (by simp))
    have := ih (fun m' hm' => hm m' (by simp [hm']))
    simp only [restOf, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    omega

def classifier : Segmenter where
  nounSplit := span isNoun
  readingOf := parseReadingC isNoun
  nounOK := noun isNoun
  pairOK a p := noun isNoun a && tailText isNoun p
  readingOK := wfReadingC isNoun
  pair_split a p h := by
    simp only [Bool.and_eq_true] at h
    exact span_append _ _ _ (fun x hx => all_true_of_noun isNoun h.1 x hx)
      (fun y ys e => by rw [e] at h; exact not_noun_of_tail isNoun h.2 y (by simp))
  reading_split r h := by
    obtain ⟨hd, ms, tl⟩ := r
    simp only [wfReadingC, Bool.and_eq_true] at h
    obtain ⟨⟨hh, hm⟩, ht⟩ := h
    have hs : span isNoun (hd ++ restOf ms tl) = (hd, restOf ms tl) :=
      span_append _ _ _ (fun x hx => all_true_of_noun isNoun hh x hx) (startsText_rest isNoun ms tl hm ht)
    have hlen : ms.length + 1 ≤ (hd ++ restOf ms tl).length := by
      have h1 := length_le_restOf ms tl (fun m hm' => by
        simp only [List.all_eq_true, Bool.and_eq_true] at hm
        exact ne_nil_of_text isNoun (hm m hm').1)
      have h2 := pos_of_ne_nil (ne_nil_of_noun isNoun hh)
      simp only [List.length_append]
      omega
    rw [words_eq]
    simp only [parseReadingC]
    rw [hs]
    simp only [segs_rest isNoun ms tl _ hlen hm ht]

end Classifier

/-! ### C2: the precursor's longest-first match of declared nouns -/

section Vocabulary
variable (V : List Words)

/-- The longest declared noun that a word list opens with (nounListToRegex sorts the names longest first). -/
def longest (w : Words) : Option Words :=
  V.foldl (fun best n =>
    if !n.isEmpty && n.isPrefixOf w then
      match best with
      | some b => if b.length < n.length then some n else some b
      | none => some n
    else best) none

/-- Predicate text: no declared noun matches at any of its words, given what follows it. -/
def noMatchIn : Words → Words → Bool
  | [], _ => true
  | x :: t, s => longest V (x :: t ++ s) == none && noMatchIn t s

/-- The roles after a reading's first noun are clean: each text is non-empty and matches no noun, each role's
longest match is its own noun, and the tail matches no noun. -/
def cleanFrom : List (Words × Words) → Words → Bool
  | [], tl => noMatchIn V tl []
  | (t, n) :: ms, tl =>
    !t.isEmpty && noMatchIn V t (n ++ restOf ms tl) && longest V (n ++ restOf ms tl) == some n && cleanFrom ms tl

/-- What precedes the first word a declared noun matches at, and the rest. -/
def textSpan : Words → Words × Words
  | [] => ([], [])
  | x :: xs =>
    match longest V (x :: xs) with
    | some _ => ([], x :: xs)
    | none => let r := textSpan xs; (x :: r.1, r.2)

def segsV : Nat → Words → List (Words × Words) × Words
  | 0, w => ([], w)
  | f + 1, w =>
    let (t, rest) := textSpan V w
    match longest V rest with
    | none => ([], t ++ rest)
    | some n =>
      let r := segsV f (rest.drop n.length)
      ((t, n) :: r.1, r.2)

def nounSplitV (w : Words) : Words × Words :=
  match longest V w with
  | some n => (n, w.drop n.length)
  | none => ([], w)

def readingOfV (w : Words) : Option Reading :=
  match longest V w with
  | none => none
  | some h =>
    let r := segsV V w.length (w.drop h.length)
    some ⟨h, r.1, r.2⟩

theorem foldl_keep (w : Words) (l : List Words) (h : ∀ n ∈ l, (!n.isEmpty && n.isPrefixOf w) = false)
    (best : Option Words) :
    l.foldl (fun best n =>
      if !n.isEmpty && n.isPrefixOf w then
        match best with
        | some b => if b.length < n.length then some n else some b
        | none => some n
      else best) best = best := by
  induction l generalizing best with
  | nil => rfl
  | cons n l ih =>
    simp only [List.foldl_cons, h n (by simp), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun m hm => h m (by simp [hm])) best

theorem longest_nil : longest V [] = none := by
  unfold longest
  apply foldl_keep
  intro n _
  cases n with
  | nil => simp
  | cons _ _ => simp [List.isPrefixOf]

theorem foldl_ne_nil (w : Words) (l : List Words) (best : Option Words) (hb : ∀ b, best = some b → b ≠ []) :
    ∀ n, l.foldl (fun best n =>
      if !n.isEmpty && n.isPrefixOf w then
        match best with
        | some b => if b.length < n.length then some n else some b
        | none => some n
      else best) best = some n → n ≠ [] := by
  induction l generalizing best with
  | nil => exact hb
  | cons m l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro b e
    by_cases hc : (!m.isEmpty && m.isPrefixOf w) = true
    · simp only [hc, ↓reduceIte] at e
      have hm : m ≠ [] := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        intro z; simp [z] at hc
      cases best with
      | none => simp at e; rw [← e]; exact hm
      | some b0 =>
        simp only at e
        split at e
        · simp at e; rw [← e]; exact hm
        · simp at e; rw [← e]; exact hb b0 rfl
    · have hc' : (!m.isEmpty && m.isPrefixOf w) = false := by
        cases hb' : (!m.isEmpty && m.isPrefixOf w) with
        | false => rfl
        | true => exact absurd hb' hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at e; exact hb b e

theorem longest_ne_nil {w n : Words} (h : longest V w = some n) : n ≠ [] :=
  foldl_ne_nil w V none (by intro b e; cases e) n h

theorem textSpan_clean (t s : Words) (ht : noMatchIn V t s = true) (hs : s = [] ∨ ∃ n, longest V s = some n) :
    textSpan V (t ++ s) = (t, s) := by
  induction t with
  | nil =>
    rcases hs with rfl | ⟨n, hn⟩
    · rfl
    · cases s with
      | nil => rfl
      | cons x xs => simp [textSpan, hn]
  | cons x t ih =>
    simp only [noMatchIn, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.cons_append, textSpan]
    rw [show longest V (x :: (t ++ s)) = none from by simpa using ht.1]
    simp [ih ht.2]

theorem segsV_clean (ms : List (Words × Words)) (tl : Words) (f : Nat) (hf : ms.length + 1 ≤ f)
    (hc : cleanFrom V ms tl = true) : segsV V f (restOf ms tl) = (ms, tl) := by
  induction ms generalizing f with
  | nil =>
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [cleanFrom] at hc
    have h1 : textSpan V (tl ++ []) = (tl, []) := textSpan_clean V tl [] hc (Or.inl rfl)
    simp only [List.append_nil] at h1
    simp [segsV, restOf, h1, longest_nil]
  | cons m ms ih =>
    obtain ⟨t, n⟩ := m
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [cleanFrom, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨_, htx⟩, hn⟩, hms⟩ := hc
    have h1 : textSpan V (t ++ (n ++ restOf ms tl)) = (t, n ++ restOf ms tl) :=
      textSpan_clean V t _ htx (Or.inr ⟨n, hn⟩)
    have e : restOf ((t, n) :: ms) tl = t ++ (n ++ restOf ms tl) := by simp [restOf, List.append_assoc]
    rw [e]
    unfold segsV
    rw [h1]
    simp only [hn, drop_append_length, ih f' (by simp at hf; omega) hms]

theorem length_le_clean (ms : List (Words × Words)) (tl : Words) (hc : cleanFrom V ms tl = true) :
    ms.length ≤ (restOf ms tl).length := by
  apply length_le_restOf
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨t, n⟩ := m
    simp only [cleanFrom, Bool.and_eq_true, Bool.not_eq_true'] at hc
    intro m' hm'
    simp only [List.mem_cons] at hm'
    rcases hm' with rfl | hm'
    · intro z
      have zt : t = [] := z
      have := hc.1.1.1
      rw [zt] at this
      simp at this
    · exact ih hc.2 m' hm'

def vocabulary : Segmenter where
  nounSplit := nounSplitV V
  readingOf := readingOfV V
  nounOK n := V.contains n
  pairOK a p := longest V (a ++ p) == some a
  readingOK r := longest V r.words == some r.head && cleanFrom V r.mids r.tail
  pair_split a p h := by
    simp only [beq_iff_eq] at h
    simp [nounSplitV, h]
  reading_split r h := by
    obtain ⟨hd, ms, tl⟩ := r
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hh, hc⟩ := h
    rw [words_eq] at hh ⊢
    have hlen : ms.length + 1 ≤ (hd ++ restOf ms tl).length := by
      have h1 := length_le_clean V ms tl hc
      have h2 := pos_of_ne_nil (longest_ne_nil V hh)
      simp only [List.length_append]
      omega
    simp only [readingOfV, hh, drop_append_length, segsV_clean V ms tl _ hlen hc]

end Vocabulary

/-! ## Examples: sentences about suite runs on hosts at commits, through the precursor's segmentation

The vocabulary declares both Suite and Suite Run, so a reading that opens with Suite Run is told from one that opens
with Suite only by the longest match. -/

section Examples

def hv : List Words := [["Suite"], ["Suite", "Run"], ["Lambda", "Host"], ["Commit"], ["Quantity"]]

/-- Suite Run is of Suite. -/
def isOf : Obj := .factType ⟨["Suite", "Run"], [(["is", "of"], ["Suite"])], []⟩ false
/-- Suite Run answered Quantity as expected. -/
def answered : Obj := .factType ⟨["Suite", "Run"], [(["answered"], ["Quantity"])], ["as", "expected"]⟩ false
/-- Commit is verified. * -/
def verified : Obj := .factType ⟨["Commit"], [], ["is", "verified"]⟩ true
/-- Lambda Host holds Suite at Commit. * -/
def holdsAt : Obj :=
  .factType ⟨["Lambda", "Host"], [(["holds"], ["Suite"]), (["at"], ["Commit"])], []⟩ true
/-- Each Suite Run is of exactly one Suite. -/
def exactlyOne : Obj := .quantified .exactlyOne ["Suite", "Run"] ["is", "of"] ["Suite"] []
/-- Suite Run(.id) is an entity type. -/
def suiteRun : Obj := .entityType ["Suite", "Run"] "id"

example : wf (vocabulary hv) isOf = true := by decide
example : parse (vocabulary hv) (verbalize isOf) = some isOf := by decide
example : parse (vocabulary hv) (verbalize answered) = some answered := by decide
example : parse (vocabulary hv) (verbalize verified) = some verified := by decide
example : parse (vocabulary hv) (verbalize holdsAt) = some holdsAt := by decide
example : parse (vocabulary hv) (verbalize exactlyOne) = some exactlyOne := by decide
example : parse (vocabulary hv) (verbalize suiteRun) = some suiteRun := by decide

/-- Where the condition fails: with a noun Suite Run declared, the reading "Suite runs at Commit" is fine, but a
reading whose text after Suite opens with the word Run, "Suite Run count is Quantity" read as Suite + "Run count
is", is not well formed, since the longest match at its first role is Suite Run, not Suite; the parser reads it as
Suite Run + "count is", a different reading, which is why the round trip needs the condition. -/
def runCount : Obj := .factType ⟨["Suite"], [(["Run", "count", "is"], ["Quantity"])], []⟩ false

example : wf (vocabulary hv) runCount = false := by decide
example : parse (vocabulary hv) (verbalize runCount) =
    some (.factType ⟨["Suite", "Run"], [(["count", "is"], ["Quantity"])], []⟩ false) := by decide

end Examples

end Verbalization
