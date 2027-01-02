import LambdaHost.Core.Join
/-
A COMPARISON WITH A LITERAL. FORML compares a role with a constant by saying the constant alone: "Age >= 18". The
constant is a value of the noun compared, as the Role Calculus has a constant for an argument, so the clause says what
`Age >= Age 18` does, which is an atom: a noun, a verb that says a comparison (Join.cmpVerb) and the noun again, with
the value. This module reads the short wording as that atom.

A clause that is an atom as it is said is read so. Another, which ends with a verb that says a comparison and a literal
after one noun, is written in full (clauseInFull): the noun is said again before the literal. The lexer makes the words
"at least 5" one keyword, a quantifier, so a clause that ends with "is" and that keyword says the verb "is at least" and
the literal 5 (cutLiteral). In a relative clause the noun compared is the one the clause before it ends with, so
`some Age that is at least 18` is in full `some Age that is at least Age 18` (relInFull), which is two atoms
(clauseInFull_that). A sentence's clauses are what its keywords put apart (eachClause), and for facts said together the
word "and", or the word "then" for a rule said antecedents first, which are words of a reading elsewhere (clauseWord).

In the short wording a rule's sentence, written in full, is the rule's primary wording (rule_inFull), so it parses to
the rule (parse_inFull).
-/
namespace Core
open Verbalization (Words Tok Kw Term Atom Segmenter ws words? wordsOf atomToks danteToks qToks afterToks sepBy
  atomTok connTok parseAtom atomOK relSegs relSegsAux relAtoms relAfter lastNoun)

/-- The verbs that say a comparison. -/
def cmpVerbs : List Words :=
  [["<"], ["is", "less", "than"], ["is", "before"], ["is", "earlier", "than"],
    ["is", "fewer", "than"],
    ["<="], ["is", "at", "most"], ["is", "less", "than", "or", "equal", "to"], ["is", "no", "later", "than"],
    ["is", "no", "more", "than"],
    [">"], ["is", "greater", "than"], ["is", "more", "than"], ["exceeds"], ["is", "after"], ["is", "later", "than"],
    [">="], ["is", "at", "least"], ["is", "greater", "than", "or", "equal", "to"], ["is", "no", "earlier", "than"],
    ["is", "no", "less", "than"],
    ["="], ["is", "equal", "to"], ["<>"], ["is", "not", "equal", "to"], ["is", "the", "same", "as"],
    ["is", "different", "from"], ["is", "of", "data", "type"], ["is", "not", "of", "data", "type"]]

theorem mem_cmpVerbs {v : Words} (h : (Join.cmpVerb v).isSome = true) : v ∈ cmpVerbs := by
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp h
  have hm := Join.cmpVerb_some.mp hop
  exact List.mem_map_of_mem (f := Prod.fst) hm

/-- No verb that says a comparison ends with another. -/
theorem cmpVerbs_tail : ∀ p ∈ cmpVerbs, ∀ q ∈ cmpVerbs, p.isSuffixOf q = true → p = q := by decide

/-- Words before a verb that says a comparison do not make another with it. -/
theorem cmpVerb_append {p v : Words} (hp : p ≠ []) (hv : (Join.cmpVerb v).isSome = true) :
    (Join.cmpVerb (p ++ v)).isSome = false := by
  cases h : (Join.cmpVerb (p ++ v)).isSome with
  | false => rfl
  | true =>
    have e := cmpVerbs_tail v (mem_cmpVerbs hv) (p ++ v) (mem_cmpVerbs h)
      (List.isSuffixOf_iff_suffix.mpr (List.suffix_append p v))
    have hl := congrArg List.length e
    have := Verbalization.pos_of_ne_nil hp
    simp only [List.length_append] at hl
    omega

/-- A clause's tokens before the literal it ends with, and that literal: a value, or the number of an "at least" or an
"at most", which the lexer makes one keyword with it. -/
def cutLiteral (c : List Tok) : Option (List Tok × String) :=
  match c.getLast? with
  | some (.lit x) => some (c.dropLast, x)
  | some (.kw (.quant (.atLeast n))) => some (c.dropLast ++ ws ["at", "least"], toString n)
  | some (.kw (.quant (.atMost n))) => some (c.dropLast ++ ws ["at", "most"], toString n)
  | _ => none

/-- Tokens cut before the verb that says a comparison they end with. -/
def cutVerb : List Tok → Option (List Tok × Words)
  | [] => none
  | t :: rest =>
    match (words? (t :: rest)).filter fun w => (Join.cmpVerb w).isSome with
    | some v => some ([], v)
    | none => (cutVerb rest).map fun p => (t :: p.1, p.2)

/-- Whether an atom compares two values of one noun: a noun, a verb that says a comparison, and the noun again. -/
def comparesOne (a : Atom) : Bool :=
  match a.r with
  | ⟨h, [(v, [], n)], []⟩ => h == n && (Join.cmpVerb v).isSome
  | _ => false

/-- A clause that compares a noun with a literal, in full: the noun said again before the literal. Any other clause, and
one that is an atom as it is said, as it is. -/
def shortInFull (S : Segmenter) (c : List Tok) : List Tok :=
  if (parseAtom S c).isSome then c else
    match cutLiteral c with
    | none => c
    | some (p, x) =>
      match cutVerb p with
      | none => c
      | some (s, v) =>
        let full := s ++ (ws v ++ (ws (wordsOf s) ++ [.lit x]))
        if (parseAtom S full).any comparesOne then full else c

/-- A clause whose last relative clause compares the noun before its "that" with a literal, in full. Any other clause as
it is. -/
def relInFull (S : Segmenter) (c : List Tok) : List Tok :=
  let s1 := (relSegs c).getLast?.getD []
  match ((relAtoms S (c.take (c.length - (s1.length + 1)))).bind (·.getLast?)).bind lastNoun with
  | some nt => c.take (c.length - s1.length) ++ (shortInFull S (.kw .that :: nt ++ s1)).drop (nt.length + 1)
  | none => c

/-- A clause with its comparison with a literal in full, in a relative clause or not. One that is an atom as it is said
is as it is. -/
def clauseInFull (S : Segmenter) (c : List Tok) : List Tok :=
  if (parseAtom S c).isSome then c
  else if (relSegs c).length = 1 then shortInFull S c else relInFull S c

/-- The word that puts a sentence's clauses apart where no keyword does: "and" between facts said together, "then"
before the consequent of a rule said antecedents first. A rule said consequent first has none: its connectives are
keywords. -/
def clauseWord (ts : List Tok) : Option String :=
  if ts.any connTok then none else if ts.contains (.kw .ifSome) then some "then" else some "and"

/-- Whether a token ends a clause: a keyword no atom says, or the word w. -/
def endsClause (w : Option String) (t : Tok) : Bool := !atomTok t || w.any fun w => t == .word w

/-- Tokens with each clause between those e holds of read by f, the clause so far kept reversed in acc. -/
def eachClause (f : List Tok → List Tok) (e : Tok → Bool) : List Tok → List Tok → List Tok
  | acc, [] => f acc.reverse
  | acc, t :: rest => if e t then f acc.reverse ++ t :: eachClause f e [] rest else eachClause f e (t :: acc) rest

/-- A sentence with each comparison with a literal in it in full. -/
def inFull (S : Segmenter) (ts : List Tok) : List Tok := eachClause (clauseInFull S) (endsClause (clauseWord ts)) [] ts

/-- Whether an object says its atoms as clauses: a rule, an aggregate, a join subset, facts said together, or one of
these under a modality. -/
def saysClauses : Verbalization.Obj → Bool
  | .drule .. | .jrule .. | .agg .. | .impossible .. => true
  | .deontic _ o => saysClauses o
  | _ => false

/-- A sentence that compares a noun with a literal, read in full: a rule, or facts said together, as the parser reads it
or with its relative clauses (Verbalization.relative). -/
def withLiterals (S : Segmenter) (ts : List Tok) : Option Verbalization.Obj :=
  let full := inFull S ts
  if full == ts then none
  else ((Verbalization.parse S full).orElse fun _ => Verbalization.relative S full).filter saysClauses

/-- Whether a token is a sign that compares. -/
def isSign : Tok → Bool
  | .word w => ["<", "<=", ">", ">=", "=", "<>"].contains w
  | _ => false

/-- Whether a token is a word of a predicate: one that opens with a small letter. -/
def ofPredicate : Tok → Bool
  | .word w => (w.toList.head?.map Char.isLower).getD false
  | _ => false

/-- Tokens with a "that" before each sign that compares what a predicate ends with: `City has Population >= 1000000` as
`City has Population that >= 1000000`. A clause that only compares is as it is said. `said` is whether the clause so far
says a predicate, and `noun` whether it ends with a noun. -/
def signed : Bool → Bool → List Tok → List Tok
  | _, _, [] => []
  | said, noun, t :: rest =>
    if said && noun && isSign t then .kw .that :: t :: signed false false rest
    else t :: signed (if (t == .word "and" || t == .word "then") && (rest.head?.any fun u => u matches .kw _) then false
      else atomTok t && (said || ofPredicate t)) (relAfter t) rest

/-- Tokens without a sign are as they are said. -/
theorem signed_none : ∀ (said noun : Bool) {ts : List Tok}, (∀ t ∈ ts, isSign t = false) → signed said noun ts = ts
  | _, _, [], _ => rfl
  | said, noun, t :: rest, h => by
    unfold signed
    rw [ite_eq_right (by simp [h t List.mem_cons_self]),
      signed_none _ _ fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- A sentence that compares what a predicate ends with by a sign after it, `City has Population >= 1000000`, as the one
that says "that" before the sign (signed). -/
def withSigns (S : Segmenter) (ts : List Tok) : Option Verbalization.Obj :=
  let full := signed false false ts
  if full == ts then none else (withLiterals S full).orElse fun _ => Verbalization.relative S full

/-- A sentence that compares a noun with a literal, or what a predicate ends with by a sign. -/
def compared (S : Segmenter) (ts : List Tok) : Option Verbalization.Obj :=
  (withLiterals S ts).orElse fun _ => withSigns S ts

/-! ### The short wording is the same atom -/

/-- The atom that compares the noun h, said as the term t says it, with the value x by the verb v. -/
def comparison (t : Term) (h v : Words) (x : String) : Atom := ⟨⟨h, [(v, [], h)], []⟩, [t, { val := some x }]⟩

/-- What says a comparison with a literal after the noun: the verb and the literal; and, of a number, "is" and the
quantifier the lexer reads "at least" or "at most" and the number as. -/
def SaidEnd (v : Words) (x : String) (s : List Tok) : Prop :=
  s = ws v ++ [.lit x] ∨
  ∃ n : Nat, x = toString n ∧
    (v = ["is", "at", "least"] ∧ s = [.word "is", .kw (.quant (.atLeast n))] ∨
      v = ["is", "at", "most"] ∧ s = [.word "is", .kw (.quant (.atMost n))])

/-- The clauses that say a comparison with a literal in short: the noun as the term says it, and what says the
comparison after it. -/
def SaidShort (t : Term) (h v : Words) (x : String) (c : List Tok) : Prop :=
  ∃ s, SaidEnd v x s ∧ c = qToks t.q ++ (ws h ++ afterToks t) ++ s

theorem atomToks_comparison (t : Term) (h v : Words) (x : String) :
    atomToks (comparison t h v x) = qToks t.q ++ (ws h ++ afterToks t) ++ (ws v ++ (ws h ++ [.lit x])) := by
  simp [comparison, atomToks, Verbalization.midToks, Verbalization.hyph, qToks, afterToks, ws, List.append_assoc]

theorem cutLiteral_lit (p : List Tok) (x : String) : cutLiteral (p ++ [.lit x]) = some (p, x) := by
  simp [cutLiteral]

theorem cutLiteral_atLeast (p : List Tok) (n : Nat) :
    cutLiteral (p ++ [.kw (.quant (.atLeast n))]) = some (p ++ ws ["at", "least"], toString n) := by
  simp [cutLiteral]

theorem cutLiteral_atMost (p : List Tok) (n : Nat) :
    cutLiteral (p ++ [.kw (.quant (.atMost n))]) = some (p ++ ws ["at", "most"], toString n) := by
  simp [cutLiteral]

theorem cutLiteral_short {t : Term} {h v : Words} {x : String} {c : List Tok} (hs : SaidShort t h v x c) :
    cutLiteral c = some (qToks t.q ++ (ws h ++ afterToks t) ++ ws v, x) := by
  obtain ⟨s, rfl | ⟨n, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl⟩ := hs
  · rw [← List.append_assoc, cutLiteral_lit]
  · rw [show ∀ p : List Tok, p ++ [.word "is", .kw (.quant (.atLeast n))] =
      (p ++ [.word "is"]) ++ [.kw (.quant (.atLeast n))] from fun p => by simp, cutLiteral_atLeast]
    simp [ws]
  · rw [show ∀ p : List Tok, p ++ [.word "is", .kw (.quant (.atMost n))] =
      (p ++ [.word "is"]) ++ [.kw (.quant (.atMost n))] from fun p => by simp, cutLiteral_atMost]
    simp [ws]

theorem words?_append : ∀ (p : List Tok) (v w : Words), words? (p ++ ws v) = some w →
    ∃ u, w = u ++ v ∧ u.length = p.length
  | [], v, w, h => ⟨[], by rw [List.nil_append, Verbalization.words_ws] at h; simpa using h.symm, rfl⟩
  | .word y :: p, v, w, h => by
    simp only [List.cons_append, words?, Option.map_eq_some_iff] at h
    obtain ⟨w', hw', rfl⟩ := h
    obtain ⟨u, rfl, hl⟩ := words?_append p v w' hw'
    exact ⟨y :: u, rfl, by simp [hl]⟩
  | .lit _ :: _, _, _, h | .kw _ :: _, _, _, h | .ref _ :: _, _, _, h | .sub _ :: _, _, _, h => by
    simp [words?] at h

/-- Tokens that end with a verb that says a comparison are cut before that verb. -/
theorem cutVerb_append {v : Words} (hv : (Join.cmpVerb v).isSome = true) :
    ∀ p : List Tok, cutVerb (p ++ ws v) = some (p, v)
  | [] => by
    cases v with
    | nil => exact absurd hv (by decide)
    | cons w vs =>
      have hw : words? (ws (w :: vs)) = some (w :: vs) := Verbalization.words_ws _
      simp only [List.nil_append, ws, List.map_cons, cutVerb]
      rw [show words? (Tok.word w :: List.map Tok.word vs) = some (w :: vs) from hw]
      simp [Option.filter, hv]
  | t :: p => by
    simp only [List.cons_append, cutVerb]
    have hn : (words? (t :: (p ++ ws v))).filter (fun w => (Join.cmpVerb w).isSome) = none := by
      cases hw : words? (t :: (p ++ ws v)) with
      | none => rfl
      | some w =>
        obtain ⟨u, rfl, hl⟩ := words?_append (t :: p) v w (by simpa using hw)
        have hu : u ≠ [] := by rintro rfl; simp at hl
        simp [Option.filter, cmpVerb_append hu hv]
    rw [hn, cutVerb_append hv p]
    rfl

/-- The words of a role's noun and what is said of it are the noun. -/
theorem wordsOf_subject (t : Term) (h : Words) : wordsOf (qToks t.q ++ (ws h ++ afterToks t)) = h := by
  have hq : wordsOf (qToks t.q) = [] := by cases t.q <;> rfl
  have ha : wordsOf (afterToks t) = [] := by
    unfold afterToks
    cases t.sub <;> cases t.val <;> rfl
  have hw : wordsOf (ws h) = h := by
    induction h with
    | nil => rfl
    | cons w ws' ih => simpa [wordsOf, ws] using ih
  have happ : ∀ a b : List Tok, wordsOf (a ++ b) = wordsOf a ++ wordsOf b := fun a b => by simp [wordsOf]
  rw [happ, happ, hq, ha, hw]
  simp

/-- What says the comparison after the noun says no "that". -/
theorem noThat_end {v : Words} {x : String} {s : List Tok} (hs : SaidEnd v x s) : ∀ u ∈ s, u ≠ .kw .that := by
  rcases hs with rfl | ⟨n, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> intro u hu <;>
    simp only [List.mem_append, ws, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hu
  · rcases hu with ⟨w, _, rfl⟩ | rfl <;> simp
  all_goals rcases hu with rfl | rfl <;> simp

/-- A "that" at the start of tokens that say no other is not relative. -/
theorem relSegs_lone {c : List Tok} (u : Tok) (h : ∀ t ∈ c, t ≠ .kw .that) : relSegs (u :: c) = [u :: c] := by
  unfold relSegs
  simp only [relSegsAux, List.head?_nil, Option.map_none, Option.getD_none, Bool.and_false, Bool.false_eq_true,
    ite_false]
  rw [Verbalization.relSegsAux_noThat c _ h]
  simp

theorem relSegs_noThat {c : List Tok} (h : ∀ t ∈ c, t ≠ .kw .that) : relSegs c = [c] := by
  unfold relSegs
  rw [Verbalization.relSegsAux_noThat c _ h]
  simp

/-- A clause that says a comparison with a literal in short says no relative clause. -/
theorem relSegs_short {t : Term} {h v : Words} {x : String} {c : List Tok} (hs : SaidShort t h v x c) :
    relSegs c = [c] := by
  obtain ⟨s, he, rfl⟩ := hs
  have hr : ∀ u ∈ (ws h ++ afterToks t) ++ s, u ≠ .kw .that := by
    intro u hu
    simp only [List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · simp only [ws, List.mem_map] at hu
      obtain ⟨w, -, rfl⟩ := hu
      simp
    · revert hu
      unfold afterToks
      cases t.sub <;> cases t.val <;> simp <;> (try rintro rfl) <;> (try rintro (rfl | rfl)) <;> simp
    · exact noThat_end he u hu
  rw [List.append_assoc]
  have hq : qToks t.q = [] ∨ ∃ u, qToks t.q = [u] := by cases t.q <;> simp [qToks]
  rcases hq with hq | ⟨u, hq⟩
  · rw [hq, List.nil_append]
    exact relSegs_noThat hr
  · rw [hq, List.singleton_append]
    exact relSegs_lone u hr

theorem shortInFull_short {S : Segmenter} {t : Term} {h v : Words} {x : String} {c : List Tok}
    (hs : SaidShort t h v x c) (hv : (Join.cmpVerb v).isSome = true) (hok : atomOK S (comparison t h v x) = true)
    (hn : parseAtom S c = none) : shortInFull S c = atomToks (comparison t h v x) := by
  have hp := Verbalization.parseAtom_atomToks S _ hok
  rw [atomToks_comparison] at hp
  have ho : comparesOne (comparison t h v x) = true := by simp [comparesOne, comparison, hv]
  simp only [shortInFull, hn, Option.isSome_none, Bool.false_eq_true, ite_false, cutLiteral_short hs,
    cutVerb_append hv, wordsOf_subject, hp, Option.any_some, ho, ite_true, atomToks_comparison]

/-- A clause that compares a noun with a literal in short, where it is no atom as it is said, is in full the atom that
compares the noun with the literal as a value of the noun. -/
theorem clauseInFull_short {S : Segmenter} {t : Term} {h v : Words} {x : String} {c : List Tok}
    (hs : SaidShort t h v x c) (hv : (Join.cmpVerb v).isSome = true) (hok : atomOK S (comparison t h v x) = true)
    (hn : parseAtom S c = none) : clauseInFull S c = atomToks (comparison t h v x) := by
  simp only [clauseInFull, hn, Option.isSome_none, Bool.false_eq_true, ite_false, relSegs_short hs,
    List.length_singleton, ite_true, shortInFull_short hs hv hok hn]

/-- A relative clause that compares the noun before its "that" with a literal in short is in full the relative clause
that compares the noun with a value of it, and the clause is two atoms: the one before the "that", and the comparison
of its last noun with the literal. -/
theorem clauseInFull_that {S : Segmenter} {s0 s1 nt : List Tok} {a : Atom} {t : Term} {h v : Words} {x : String}
    (h0 : relSegs s0 = [s0]) (ha : parseAtom S s0 = some a) (hn : lastNoun a = some nt)
    (hl : (s0.getLast?.map relAfter).getD false = true)
    (hq : qToks t.q ++ (ws h ++ afterToks t) = .kw .that :: nt) (hs : SaidEnd v x s1)
    (hv : (Join.cmpVerb v).isSome = true) (hok : atomOK S (comparison t h v x) = true)
    (hc : parseAtom S (s0 ++ .kw .that :: s1) = none) (hp : parseAtom S (.kw .that :: nt ++ s1) = none) :
    clauseInFull S (s0 ++ .kw .that :: s1) = s0 ++ .kw .that :: (ws v ++ (ws h ++ [.lit x])) ∧
    relAtoms S (clauseInFull S (s0 ++ .kw .that :: s1)) = some [a, comparison t h v x] := by
  have hsh : SaidShort t h v x (.kw .that :: nt ++ s1) := ⟨s1, hs, by rw [hq]⟩
  have hsegs : relSegs (s0 ++ .kw .that :: s1) = [s0, s1] := by
    rw [Verbalization.relSegs_that s0 s1 h0 hl, relSegs_noThat (noThat_end hs)]
  have hat : relAtoms S s0 = some [a] := by rw [Verbalization.relAtoms_plain S h0, ha]; rfl
  have hfull : atomToks (comparison t h v x) = .kw .that :: nt ++ (ws v ++ (ws h ++ [.lit x])) := by
    rw [atomToks_comparison, hq]
  have e1 : (s0 ++ .kw .that :: s1).take ((s0 ++ .kw .that :: s1).length - (s1.length + 1)) = s0 := by
    rw [show (s0 ++ .kw .that :: s1).length - (s1.length + 1) = s0.length from by simp]
    simp
  have e2 : (s0 ++ .kw .that :: s1).take ((s0 ++ .kw .that :: s1).length - s1.length) = s0 ++ [.kw .that] := by
    have hle : (s0 ++ .kw .that :: s1).length - s1.length = (s0 ++ [Tok.kw .that]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hle, show s0 ++ .kw .that :: s1 = (s0 ++ [.kw .that]) ++ s1 from by simp, List.take_left]
  have e3 : (Tok.kw .that :: nt ++ (ws v ++ (ws h ++ [Tok.lit x]))).drop (nt.length + 1) =
      ws v ++ (ws h ++ [Tok.lit x]) := by simp
  have hin : clauseInFull S (s0 ++ .kw .that :: s1) = s0 ++ .kw .that :: (ws v ++ (ws h ++ [.lit x])) := by
    unfold clauseInFull
    rw [ite_eq_right (by simp [hc]), ite_eq_right (by simp [hsegs])]
    unfold relInFull
    simp only [hsegs, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, e1, hat, Option.bind_some, hn,
      e2, shortInFull_short hsh hv hok hp, hfull, e3]
    simp
  refine ⟨hin, ?_⟩
  have hhead : (ws v ++ (ws h ++ [Tok.lit x])).head? ≠ some (.kw .that) := by
    cases v with
    | nil => exact absurd hv (by decide)
    | cons w vs => simp [ws]
  have hone : relSegs (.kw .that :: nt ++ (ws v ++ (ws h ++ [.lit x]))) =
      [.kw .that :: nt ++ (ws v ++ (ws h ++ [.lit x]))] := by
    refine relSegs_lone (c := nt ++ (ws v ++ (ws h ++ [.lit x]))) _ fun u hu => ?_
    simp only [List.mem_append, ws, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | rfl
    · exact Verbalization.lastNoun_noThat hn u hu
    all_goals simp
  rw [hin, Verbalization.relAtoms_that S h0 ha hn hl hhead, Verbalization.relAtoms_plain S hone, ← hfull,
    Verbalization.parseAtom_atomToks S _ hok]
  rfl

/-- A clause that is an atom as it is said is itself in full. -/
theorem clauseInFull_atom {S : Segmenter} {a : Atom} (hok : atomOK S a = true) :
    clauseInFull S (atomToks a) = atomToks a := by
  simp [clauseInFull, Verbalization.parseAtom_atomToks S a hok]

theorem clauseInFull_nil (S : Segmenter) : clauseInFull S [] = [] := by
  unfold clauseInFull
  split
  · rfl
  · rw [ite_eq_left (by rfl)]
    unfold shortInFull
    split <;> rfl

/-! ### A rule in the short wording is that rule -/

theorem eachClause_cut (f : List Tok → List Tok) (e : Tok → Bool) {t : Tok} (ht : e t = true) (rest : List Tok) :
    ∀ (c acc : List Tok), (∀ u ∈ c, e u = false) →
      eachClause f e acc (c ++ t :: rest) = f (acc.reverse ++ c) ++ t :: eachClause f e [] rest
  | [], acc, _ => by simp [eachClause, ht]
  | u :: c, acc, h => by
    rw [List.cons_append, eachClause, ite_eq_right (by simp [h u (by simp)]),
      eachClause_cut f e ht rest c (u :: acc) fun x hx => h x (by simp [hx])]
    simp

theorem eachClause_end (f : List Tok → List Tok) (e : Tok → Bool) :
    ∀ (c acc : List Tok), (∀ u ∈ c, e u = false) → eachClause f e acc c = f (acc.reverse ++ c)
  | [], acc, _ => by simp [eachClause]
  | u :: c, acc, h => by
    rw [eachClause, ite_eq_right (by simp [h u (by simp)]),
      eachClause_end f e c (u :: acc) fun x hx => h x (by simp [hx])]
    simp

/-- The clauses that say an antecedent: its primary wording, or, where it compares a noun with a literal, denied or
not, the short wording, where that is no atom as it is said. -/
def SaidAnte (S : Segmenter) (a : Bool × Atom) (c : List Tok) : Prop :=
  c = danteToks a ∨ ∃ t h v x s, a.2 = comparison t h v x ∧ (Join.cmpVerb v).isSome = true ∧ SaidShort t h v x s ∧
    parseAtom S s = none ∧ c = (if a.1 && !Verbalization.noFirst a.2 then [.kw .notTrue] else []) ++ s

/-- Clauses that say the antecedents, one for each in their order. -/
inductive SaidAntes (S : Segmenter) : List (Bool × Atom) → List (List Tok) → Prop where
  | nil : SaidAntes S [] []
  | cons {a : Bool × Atom} {c : List Tok} {as : List (Bool × Atom)} {cs : List (List Tok)} :
    SaidAnte S a c → SaidAntes S as cs → SaidAntes S (a :: as) (c :: cs)

theorem atomTok_short {t : Term} {h v : Words} {x : String} {c : List Tok} (hs : SaidShort t h v x c) :
    ∀ u ∈ c, atomTok u = true := by
  have hq : ∀ u ∈ qToks t.q, atomTok u = true := by cases t.q <;> simp [qToks, atomTok]
  have ha : ∀ u ∈ afterToks t, atomTok u = true := by
    unfold afterToks
    cases t.sub <;> cases t.val <;> simp [atomTok]
  have hw : ∀ (w : Words), ∀ u ∈ ws w, atomTok u = true := by
    intro w u hu
    simp only [ws, List.mem_map] at hu
    obtain ⟨y, -, rfl⟩ := hu
    rfl
  intro u hu
  obtain ⟨s, rfl | ⟨n, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, rfl⟩ := hs <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  · rcases hu with (hu | hu | hu) | hu | rfl
    · exact hq u hu
    · exact hw _ u hu
    · exact ha u hu
    · exact hw _ u hu
    · rfl
  all_goals
    rcases hu with (hu | hu | hu) | rfl | rfl
    · exact hq u hu
    · exact hw _ u hu
    · exact ha u hu
    · rfl
    · rfl

/-- A clause, with "it is not true that" before it or not, read alone. -/
theorem eachClause_ante {S : Segmenter} {a : Bool × Atom} {c : List Tok} (hc : SaidAnte S a c)
    (hok : atomOK S a.2 = true) (k : Tok) (hk : endsClause none k = true) :
    (∀ rest, eachClause (clauseInFull S) (endsClause none) [] (c ++ k :: rest) =
      danteToks a ++ k :: eachClause (clauseInFull S) (endsClause none) [] rest) ∧
    eachClause (clauseInFull S) (endsClause none) [] c = danteToks a := by
  -- the clause's tokens after its denial, and what they are in full
  obtain ⟨s, hs, hf, hin⟩ : ∃ s, (∀ u ∈ s, endsClause none u = false) ∧ clauseInFull S s = atomToks a.2 ∧
      c = (if a.1 && !Verbalization.noFirst a.2 then [.kw .notTrue] else []) ++ s := by
    rcases hc with rfl | ⟨t, h, v, x, s, he, hv, hsh, hn, rfl⟩
    · exact ⟨atomToks a.2, fun u hu => by simp [endsClause, Verbalization.atomToks_all a.2 u hu],
        clauseInFull_atom hok, rfl⟩
    · exact ⟨s, fun u hu => by simp [endsClause, atomTok_short hsh u hu],
        by rw [he] at hok ⊢; exact clauseInFull_short hsh hv hok hn, rfl⟩
  have h0 := clauseInFull_nil S
  have hnt : endsClause none (.kw .notTrue) = true := by decide
  subst hin
  unfold danteToks
  split
  · refine ⟨fun rest => ?_, ?_⟩
    · rw [show ([Tok.kw .notTrue] ++ s) ++ k :: rest = .kw .notTrue :: (s ++ k :: rest) from by simp, eachClause,
        ite_eq_left hnt, eachClause_cut _ _ hk rest s [] hs]
      simp [h0, hf]
    · rw [show [Tok.kw .notTrue] ++ s = .kw .notTrue :: s from rfl, eachClause, ite_eq_left hnt,
        eachClause_end _ _ s [] hs]
      simp [h0, hf]
  · refine ⟨fun rest => ?_, ?_⟩
    · rw [List.nil_append, eachClause_cut _ _ hk rest s [] hs]
      simp [hf]
    · rw [List.nil_append, eachClause_end _ _ s [] hs]
      simp [hf]

theorem eachClause_antes {S : Segmenter} {as : List (Bool × Atom)} {cs : List (List Tok)} (h : SaidAntes S as cs) :
    (∀ a ∈ as, atomOK S a.2 = true) →
      eachClause (clauseInFull S) (endsClause none) [] (sepBy (.kw .andKw) cs) =
        sepBy (.kw .andKw) (as.map danteToks) := by
  have hk : endsClause none (.kw .andKw) = true := rfl
  induction h with
  | nil => exact fun _ => clauseInFull_nil S
  | @cons a c as cs h hs ih =>
    intro hok
    have ha := eachClause_ante h (hok a List.mem_cons_self) _ hk
    have ih := ih fun x hx => hok x (List.mem_cons_of_mem _ hx)
    cases hs with
    | nil =>
      simp only [sepBy, List.map_cons, List.map_nil, List.flatMap_nil, List.append_nil]
      exact ha.2
    | @cons b d as cs h' hs' =>
      have e1 : sepBy (.kw .andKw) (c :: d :: cs) = c ++ .kw .andKw :: sepBy (.kw .andKw) (d :: cs) := by
        simp only [sepBy, List.flatMap_cons, List.cons_append]
      have e2 : sepBy (.kw .andKw) ((a :: b :: as).map danteToks) =
          danteToks a ++ .kw .andKw :: sepBy (.kw .andKw) ((b :: as).map danteToks) := by
        simp only [sepBy, List.map_cons, List.flatMap_cons, List.cons_append]
      rw [e1, e2, ha.1, ih]

/-- A rule bound to its variables, its consequent said first, with any of its antecedents that compare a noun with a
literal said in short, is in full the rule's primary wording. -/
theorem rule_inFull {S : Segmenter} {i : Bool} {c : Atom} {as : List (Bool × Atom)} {cs : List (List Tok)}
    (hs : SaidAntes S as cs) (hw : Verbalization.wf S (.drule i c as) = true) :
    inFull S (atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) cs) =
      Verbalization.verbalize (.drule i c as) := by
  have hw' := hw
  simp only [Verbalization.wf, Bool.and_eq_true, List.all_eq_true] at hw'
  obtain ⟨⟨⟨⟨⟨hc, -⟩, hall⟩, -⟩, -⟩, -⟩ := hw'
  have hk : endsClause none (.kw (if i then .iff else .ifKw)) = true := by cases i <;> decide
  have hcw : clauseWord (atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) cs) = none := by
    unfold clauseWord
    rw [ite_eq_left]
    simp only [List.any_append, List.any_cons, Bool.or_eq_true]
    exact Or.inr (Or.inl (by cases i <;> rfl))
  unfold inFull
  rw [hcw, eachClause_cut _ _ hk _ (atomToks c) [] fun u hu => by simp [endsClause, Verbalization.atomToks_all c u hu],
    eachClause_antes hs hall]
  simp [clauseInFull_atom hc, Verbalization.verbalize]

/-- That rule's sentence in full parses to the rule, as its primary wording does. -/
theorem parse_inFull {S : Segmenter} {i : Bool} {c : Atom} {as : List (Bool × Atom)} {cs : List (List Tok)}
    (hs : SaidAntes S as cs) (hw : Verbalization.wf S (.drule i c as) = true) :
    Verbalization.parse S (inFull S (atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) cs)) =
      some (.drule i c as) := by
  rw [rule_inFull hs hw, Verbalization.parse_verbalize S _ hw]

/-- A rule one of whose antecedents is said in short, so that its sentence is not its primary wording, is read as the
rule. -/
theorem withLiterals_rule {S : Segmenter} {i : Bool} {c : Atom} {as : List (Bool × Atom)} {cs : List (List Tok)}
    (hs : SaidAntes S as cs) (hw : Verbalization.wf S (.drule i c as) = true)
    (hne : atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) cs ≠
      Verbalization.verbalize (.drule i c as)) :
    withLiterals S (atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) cs) = some (.drule i c as) := by
  unfold withLiterals
  simp only [parse_inFull hs hw]
  rw [ite_eq_right fun h => hne (by rw [← rule_inFull hs hw]; exact (eq_of_beq h).symm)]
  rfl

/-- What a sentence that compares a noun with a literal is read as is well formed, and says its atoms as clauses. -/
theorem wf_of_withLiterals {S : Segmenter} {ts : List Tok} {o : Verbalization.Obj} (h : withLiterals S ts = some o) :
    Verbalization.wf S o = true ∧ saysClauses o = true := by
  unfold withLiterals at h
  simp only at h
  split at h
  · cases h
  · obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
    refine ⟨?_, h2⟩
    cases hp : Verbalization.parse S (inFull S ts) with
    | some o' =>
      rw [hp] at h1
      simp only [Option.orElse_some, Option.some.injEq] at h1
      subst h1
      exact Verbalization.wf_of_parse S hp
    | none =>
      rw [hp] at h1
      simp only [Option.orElse_none] at h1
      exact Verbalization.wf_of_relative S h1

/-- What a sentence that compares by a sign is read as is well formed. -/
theorem wf_of_compared {S : Segmenter} {ts : List Tok} {o : Verbalization.Obj} (h : compared S ts = some o) :
    Verbalization.wf S o = true := by
  have either : ∀ {a b : Option Verbalization.Obj}, (a.orElse fun _ => b) = some o → a = some o ∨ b = some o := by
    intro a b h
    cases a
    · exact Or.inr h
    · exact Or.inl h
  rcases either h with h | h
  · exact (wf_of_withLiterals h).1
  · unfold withSigns at h
    simp only at h
    split at h
    · cases h
    · rcases either h with h | h
      · exact (wf_of_withLiterals h).1
      · exact Verbalization.wf_of_relative S h

end Core
