import LambdaHost.Core.TextTests
import LambdaHost.Core.Naturals
/-
A SENTENCE THAT SAYS A FACT, READ BACK. Such a sentence is a reading's words with each value in single quotes, where a quote in
a value is written twice: Plan 'Starter' costs Monthly Price '29'. lambda/base's said:read takes it apart in one pass over the
pieces between its quotes, from the last to the first. What it finds is what the sentence was written from (read_sentence), and
it finds words and values in no text but such a sentence (sentence_read).
-/

namespace Core.Sentences
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 both three four five single const when one two third nth Den_gt_i)
open Core.Numerals (ch chs Den_chs)
open Core.Texts (wv veq_text andThen Den_sieve Den_sifted)
open Core.Theta (parts)

/-! ## Writing a sentence -/

/-- A value as a sentence holds it between its quotes: a quote in it is written twice. -/
def quoted (v : List Char) : List Char := v.flatMap fun c => if c = '\'' then ['\'', '\''] else [c]

/-- The sentence that opens with the words w and then gives values, each with the words that follow it. -/
def sentence : List Char → List (List Char × List Char) → List Char
  | w, [] => w
  | w, (v, u) :: r => w ++ '\'' :: (quoted v ++ '\'' :: sentence u r)

/-- Words hold no quote, and some stand before each value: two values with nothing between them would be one. -/
def Well : List Char → List (List Char × List Char) → Prop
  | w, [] => '\'' ∉ w
  | w, (_, u) :: r => '\'' ∉ w ∧ w ≠ [] ∧ Well u r

/-! ## Reading it -/

/-- What the piece before those that were read is: words, a value, or the part of a value before a quote in it. -/
inductive Mark
  | words | value | quote
  deriving DecidableEq

def Mark.name : Mark → String
  | .words => "words"
  | .value => "value"
  | .quote => "quote"

structure Read where
  mark : Mark
  words : List (List Char)
  values : List (List Char)

/-- One piece more, before those that were read. -/
def step (p : List Char) (r : Read) : Read :=
  match r.mark with
  | .value => ⟨.words, r.words, p :: r.values⟩
  | .quote => ⟨.words, r.words, (p ++ '\'' :: r.values.headD []) :: r.values.tail⟩
  | .words => if p = [] ∧ r.values ≠ [] then ⟨.quote, r.words, r.values⟩ else ⟨.value, p :: r.words, r.values⟩

def over (ps : List (List Char)) : Read := ps.foldr step ⟨.words, [], []⟩

def read (t : List Char) : Read := over (parts '\'' t)

theorem parts_plain {c : Char} {p : List Char} (h : c ∉ p) : parts c p = [p] := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have := ih fun m => h (by simp [m])
    have hx : x ≠ c := fun e => h (by simp [e])
    simp only [parts, this, ite_eq_right hx]

theorem parts_at {c : Char} {p : List Char} (h : c ∉ p) (l : List Char) : parts c (p ++ c :: l) = p :: parts c l := by
  induction p with
  | nil => simp [parts]
  | cons x p ih =>
    have := ih fun m => h (by simp [m])
    have hx : x ≠ c := fun e => h (by simp [e])
    rw [List.cons_append]
    simp only [parts, this, ite_eq_right hx]

/-- A value's pieces give the value back, its quotes in it. -/
theorem read_quoted (v l : List Char) (ws vs : List (List Char)) (h : read l = ⟨.value, ws, vs⟩) :
    read (quoted v ++ '\'' :: l) = ⟨.words, ws, v :: vs⟩ := by
  induction v with
  | nil => simp only [quoted, List.flatMap_nil, List.nil_append, read, parts, ite_true, over, List.foldr_cons]; rw [show List.foldr step _ _ = read l from rfl, h]; rfl
  | cons c v ih =>
    by_cases hc : c = '\''
    · subst hc
      have e : quoted ('\'' :: v) ++ '\'' :: l = '\'' :: '\'' :: (quoted v ++ '\'' :: l) := rfl
      have e2 : read ('\'' :: '\'' :: (quoted v ++ '\'' :: l)) = step [] (step [] (read (quoted v ++ '\'' :: l))) := rfl
      rw [e, e2, ih]
      rfl
    · have e : quoted (c :: v) ++ '\'' :: l = c :: (quoted v ++ '\'' :: l) := by simp [quoted, hc]
      rw [e]
      generalize quoted v ++ '\'' :: l = m at ih
      unfold read at ih ⊢
      simp only [parts, ite_eq_right hc]
      cases hp : parts '\'' m with
      | nil => exact absurd hp (Theta.parts_some _ _)
      | cons p ps =>
        rw [hp] at ih
        simp only [over, List.foldr_cons] at ih ⊢
        generalize List.foldr step ⟨.words, [], []⟩ ps = r at ih
        obtain ⟨m, ws', vs'⟩ := r
        cases m with
        | words => simp only [step] at ih; split at ih <;> simp at ih
        | value => simp only [step, Read.mk.injEq, List.cons.injEq, true_and] at ih ⊢; exact ⟨ih.1, by rw [ih.2.1], ih.2.2⟩
        | quote => simp only [step, Read.mk.injEq, List.cons.injEq, true_and] at ih ⊢; exact ⟨ih.1, by rw [← ih.2.1]; rfl, ih.2.2⟩

/-- **What a sentence is read as is what it was written from**: its words and its values, whatever the values hold. -/
theorem read_sentence : ∀ (w : List Char) (r : List (List Char × List Char)), Well w r →
    read (sentence w r) = ⟨.value, w :: r.map (·.2), r.map (·.1)⟩
  | w, [], h => by simp [sentence, read, parts_plain h, over, step]
  | w, (v, u) :: r, ⟨hw, some_, h⟩ => by
    have q := read_quoted v _ _ _ (read_sentence u r h)
    simp only [sentence]
    unfold read at q ⊢
    rw [parts_at hw]
    simp only [over, List.foldr_cons] at q ⊢
    rw [q]
    simp [step, some_]

theorem quoted_plain {p : List Char} (h : '\'' ∉ p) : quoted p = p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hx : x ≠ '\'' := fun e => h (by simp [e])
    have := ih fun m => h (by simp [m])
    simp only [quoted, List.flatMap_cons, ite_eq_right hx] at this ⊢
    rw [this]; rfl

theorem quoted_split (p v : List Char) (h : '\'' ∉ p) : quoted (p ++ '\'' :: v) = p ++ '\'' :: '\'' :: quoted v := by
  have := quoted_plain h
  simp only [quoted, List.flatMap_append, List.flatMap_cons] at this ⊢
  rw [this]; rfl

/-- What was read of some pieces, and what they are then, joined: a sentence, or the end of one from a value's first character or from its closing quote's first. -/
def Found (r : Read) (l : List Char) : Prop :=
  ∃ u k, Well u k ∧ r.words = u :: k.map (·.2) ∧
    match r.mark with
    | .value => l = sentence u k ∧ r.values = k.map (·.1)
    | .words => ∃ v, l = quoted v ++ '\'' :: sentence u k ∧ r.values = v :: k.map (·.1)
    | .quote => ∃ v, l = '\'' :: (quoted v ++ '\'' :: sentence u k) ∧ r.values = v :: k.map (·.1)

theorem found : ∀ ps : List (List Char), (∀ p ∈ ps, '\'' ∉ p) → ps ≠ [] → Found (over ps) (['\''].intercalate ps)
  | [], _, h => absurd rfl h
  | [p], free, _ => ⟨p, [], free p (by simp), by simp [over, step], by simp [over, step, sentence]⟩
  | p :: q :: ps, free, _ => by
    obtain ⟨u, k, well, words, rest⟩ := found (q :: ps) (fun x hx => free x (by simp [hx])) (by simp)
    have hp := free p (by simp)
    have e : ['\''].intercalate (p :: q :: ps) = p ++ '\'' :: ['\''].intercalate (q :: ps) := by rw [List.intercalate_cons_cons]; simp
    rw [e, show over (p :: q :: ps) = step p (over (q :: ps)) from rfl]
    generalize over (q :: ps) = r at words rest
    generalize ['\''].intercalate (q :: ps) = l at rest
    obtain ⟨m, ws, vs⟩ := r
    simp only at words
    cases m with
    | value =>
      obtain ⟨rfl, rfl⟩ := rest
      exact ⟨u, k, well, by simpa [step] using words, p, by rw [quoted_plain hp], rfl⟩
    | quote =>
      obtain ⟨v, rfl, hv⟩ := rest
      simp only at hv
      subst hv
      exact ⟨u, k, well, by simpa [step] using words, p ++ '\'' :: v, by rw [quoted_split _ _ hp]; simp, rfl⟩
    | words =>
      obtain ⟨v, rfl, hv⟩ := rest
      simp only at hv
      subst hv
      by_cases h : p = []
      · subst h
        exact ⟨u, k, well, by simpa [step] using words, v, rfl, rfl⟩
      · refine ⟨p, (v, u) :: k, ⟨hp, h, well⟩, by simp [step, h, words], ?_⟩
        simp [step, h, sentence]

/-- **Words and values are found in no text but a sentence that is written from them.** -/
theorem sentence_read (t : List Char) (h : (read t).mark = .value) :
    ∃ w r, Well w r ∧ t = sentence w r ∧ read t = ⟨.value, w :: r.map (·.2), r.map (·.1)⟩ := by
  obtain ⟨u, k, well, words, rest⟩ := found (parts '\'' t) (Theta.parts_free _ _) (Theta.parts_some _ _)
  rw [Theta.parts_join] at rest
  rw [show over (parts '\'' t) = read t from rfl] at words rest
  generalize read t = r at h words rest
  obtain ⟨m, ws, vs⟩ := r
  cases h
  exact ⟨u, k, well, rest.1, by rw [Read.mk.injEq]; exact ⟨rfl, words, rest.2⟩⟩

/-! ## lambda/base reads it so -/

structure SaidDefs (defs : Defs) : Prop extends Texts.TextDefs defs where
  one_more : defs["said:step"]? = some L.«said:step»
  reads : defs["said:read"]? = some L.«said:read»
  spaces : defs["said:spaced"]? = some L.«said:spaced»
  wording : defs["said:wording"]? = some L.«said:wording»
  bare : defs["said:bare"]? = some L.«said:bare»
  unasked : defs["said:unasked"]? = some L.«said:unasked»
  marks : defs["said:marks"]? = some L.«said:marks»
  at_ : defs["said:at"]? = some L.«said:at»
  value : defs["said:value"]? = some L.«said:value»
  open_ : defs["said:open"]? = some L.«said:open»
  count : defs["said:count"]? = some L.«said:count»
  answers : defs["said:answers"]? = some L.«said:answers»
  ntoa : defs["ntoa"]? = some L.«ntoa»

def Read.toV (r : Read) : V := .q #[.s r.mark.name, wv r.words, wv r.values]

section
variable {defs : Defs} {reg : Reg} (hd : SaidDefs defs)
include hd

theorem Den_isMark (m : Mark) (w : String) {f x : V} (h : Den defs reg f x = some (.s m.name)) :
    Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", f, .q #[.s "CONST", .s w]]]) x = some (Mu.tv (decide (m.name = w))) := by
  have hD := hd.toDecDefs
  refine run2 hD (both hD h (const hD _ _)) ((Den_eq_v hd.toDedupDefs _ _).trans ?_)
  rw [show veq (.s m.name) (.s w) = decide (m.name = w) from by rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]; exact ⟨fun h => V.s.inj h, fun h => by rw [h]⟩]

theorem Den_null_wv {f x : V} {ws : List (List Char)} (h : Den defs reg f x = some (wv ws)) :
    Den defs reg (.q #[.s "COMP", .s "null", f]) x = some (Mu.tv ws.isEmpty) := by
  have := run2 hd.toDecDefs h (Den_null_v hd.toDedupDefs (ws.map fun w => V.s (String.ofList w)))
  rwa [List.isEmpty_map] at this

omit hd in
theorem wv_cons (w : List Char) (ws : List (List Char)) : wv (w :: ws) = .q (V.s (String.ofList w) :: ws.map fun w => V.s (String.ofList w)).toArray := rfl

theorem Den_step (p : List Char) (r : Read) (h : r.mark = .quote → r.values ≠ []) :
    Den defs reg (.s "said:step") (.q #[.s (String.ofList p), r.toV]) = some (step p r).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.one_more]
  obtain ⟨m, ws, vs⟩ := r
  have s1 := one (defs := defs) (reg := reg) (.s (String.ofList p)) [Read.toV ⟨m, ws, vs⟩]
  have s2 := two (defs := defs) (reg := reg) (.s (String.ofList p)) (Read.toV ⟨m, ws, vs⟩) []
  have m1 := run2 hD s2 (one (reg := reg) (.s m.name) [wv ws, wv vs])
  have m2 := run2 hD s2 (two (reg := reg) (.s m.name) (wv ws) [wv vs])
  have m3 := run2 hD s2 (third (reg := reg) (.s m.name) (wv ws) (wv vs) [])
  have put := fun (w : List Char) (l : List (List Char)) => Den_apndl_v hd.toDedupDefs (reg := reg) (.s (String.ofList w)) (l.map fun w => V.s (String.ofList w))
  refine when hD _ (Den_isMark hd m "value" m1) (fun e => ?_) fun e => ?_
  · obtain rfl : m = .value := by cases m <;> first | rfl | exact absurd e (by decide)
    exact three hD (const hD _ _) m2 (run2 hD (both hD s1 m3) (put p vs))
  refine when hD _ (Den_isMark hd m "quote" m1) (fun e' => ?_) fun e' => ?_
  · obtain rfl : m = .quote := by cases m <;> first | rfl | exact absurd e' (by decide)
    obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil (h rfl)
    have hv := run3 hD s2 (third (reg := reg) (.s Mark.quote.name) (wv ws) (wv (v :: vs)) []) (one (reg := reg) (V.s (String.ofList v)) _)
    have tv := run3 hD s2 (third (reg := reg) (.s Mark.quote.name) (wv ws) (wv (v :: vs)) []) (Den_tl_v hd.toDedupDefs (reg := reg) (V.s (String.ofList v)) _)
    have im := Den_implode hd.toDedupDefs (reg := reg) "" [.s (String.ofList p), .s "'", .s (String.ofList v)] (by simp [isAtomV])
    have j : "".intercalate ([V.s (String.ofList p), .s "'", .s (String.ofList v)].map txt) = String.ofList (p ++ '\'' :: v) := by
      apply String.toList_injective
      simp [txt]
    rw [j] at im
    exact three hD (const hD _ _) m2 (run2 hD (both hD (run2 hD (both hD (const hD _ _) (three hD s1 (const hD _ _) hv)) im) tv) (put _ vs))
  obtain rfl : m = .words := by cases m <;> first | rfl | exact absurd e (by decide) | exact absurd e' (by decide)
  have t1 : Den defs reg (lam% S(A("COMP"), A("eq"), S(A("CONS"), N(1), K(A(""))))) (.q #[.s (String.ofList p), Read.toV ⟨.words, ws, vs⟩]) = some (Mu.tv (decide (p = []))) := by
    refine run2 hD (both hD s1 (const hD _ _)) ((Den_eq_v hd.toDedupDefs _ _).trans ?_)
    rw [show (V.s "") = .s (String.ofList []) from rfl, veq_text]
  have t2 : Den defs reg (lam% S(A("COMP"), A("not"), S(A("COMP"), A("null"), N(3), N(2)))) (.q #[.s (String.ofList p), Read.toV ⟨.words, ws, vs⟩]) = some (Mu.tv !vs.isEmpty) := by
    have n := run3 hD s2 (third (reg := reg) (.s Mark.words.name) (wv ws) (wv vs) []) (Den_null_v hd.toDedupDefs (vs.map fun w => V.s (String.ofList w)))
    rw [List.isEmpty_map] at n
    exact run2 hD n (Den_not_v hd.toDedupDefs _)
  refine when hD _ (andThen hd.toTextDefs t1 fun _ => t2) (fun e => ?_) fun e => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq] at e
    have n : vs ≠ [] := by rintro rfl; exact absurd e.2 (by decide)
    have := three hD (const hD (reg := reg) (.s "quote") _) m2 m3
    rw [show step p ⟨.words, ws, vs⟩ = ⟨.quote, ws, vs⟩ by simp [step, e.1, n]]; exact this
  · have n : ¬ (p = [] ∧ vs ≠ []) := fun ⟨a, b⟩ => by rw [a] at e; cases vs <;> simp at b e
    have := three hD (const hD (reg := reg) (.s "value") _) (run2 hD (both hD s1 m2) (put p ws)) m3
    rw [show step p ⟨.words, ws, vs⟩ = ⟨.value, p :: ws, vs⟩ by simp [step, n]]; exact this

omit hd in
/-- Before a quote in a value stands a value. -/
theorem over_held (ps : List (List Char)) : (over ps).mark = .quote → (over ps).values ≠ [] := by
  cases ps with
  | nil => intro h; cases h
  | cons p ps =>
    show (step p (over ps)).mark = .quote → (step p (over ps)).values ≠ []
    generalize over ps = r
    obtain ⟨m, ws, vs⟩ := r
    cases m with
    | words => simp only [step]; split <;> rename_i h <;> intro e <;> first | exact h.2 | cases e
    | value => intro e; cases e
    | quote => intro e; cases e

theorem Den_over (ps : List (List Char)) :
    insL (Den defs reg) (.s "said:step") (ps.map (fun p => V.s (String.ofList p)) ++ [(⟨.words, [], []⟩ : Read).toV]) = some (over ps).toV := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.cons_append]
    refine (Core.Decimals.insL_on (by simp) ih).trans ?_
    exact Den_step hd p _ (over_held ps)

/-- **said:read takes a sentence apart as read does.** -/
theorem Den_read (t : String) : Den defs reg (.s "said:read") (.s t) = some (read t.toList).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.reads]
  have pc := run2 hD (both hD (const hD (reg := reg) (.s "'") (.s t)) (eId hd.base _)) (Theta.Den_pieces hd.cut (reg := reg) '\'' t)
  refine run3 hD (both hD pc (const hD (⟨.words, [], []⟩ : Read).toV _)) (Den_apndr' hd.toDedupDefs _ _) ?_
  exact (Den_insert defs reg hd.insert _ _).trans (Den_over hd _)

/-! ## What the functions of a rule answer -/

/-- A text's words with one space between each two. -/
def spaced (t : List Char) : List Char := [' '].intercalate ((parts ' ' t).filter fun p => !p.isEmpty)

/-- The word that asks for a value. -/
def asking (p : List Char) : Bool := decide (p = "what".toList) || decide (p = "What".toList)

/-- A word without the hyphen that binds it to the word after it (first- Name). -/
def bare (p : List Char) : List Char := if p.getLast? = some '-' then p.dropLast else p

/-- A text's words with one space between each two and no hyphen that binds, but for each that asks for a value. -/
def unasked (t : List Char) : List Char := [' '].intercalate (((parts ' ' t).map bare).filter fun p => !(decide (p = "".toList) || asking p))

/-- A text without the full stop or the question mark that it ends with. -/
def unstopped (t : List Char) : List Char := if t.getLast? = some '.' ∨ t.getLast? = some '?' then t.dropLast else t

/-- The reading that a sentence says its fact by, or asks for one: its words without the values, without `what`, without a hyphen that binds and without the mark at its end. -/
def wording (t : List Char) : Option (List Char) :=
  if (read t).mark = .value then some (unasked (unstopped (spaced ([' '].intercalate (read t).words)))) else none

/-- The places at which some words ask for a value. -/
def asks (w : List Char) : List (Option (List Char)) := ((parts ' ' w).filter asking).map fun _ => none

/-- What is said at each place by some words and the values between them. -/
def marksOf (ws vs : List (List Char)) : List (Option (List Char)) :=
  (ws.zip (vs.map some ++ [none])).flatMap fun p => asks p.1 ++ p.2.toList.map some

/-- What a sentence says at each place, in their order: the value that it gives, or that it asks for one. -/
def marks (t : List Char) : List (Option (List Char)) := if (read t).mark = .value then marksOf (read t).words (read t).values else []

/-- A place as lambda/base has it. -/
def mk : Option (List Char) → V
  | none => .q #[]
  | some v => .q #[.s (String.ofList v)]

/-- A text that is there or not, as a function of a rule answers it: nothing where there is none. -/
def told : Option (List Char) → V
  | some w => .s (String.ofList w)
  | none => .q #[]

/-- Whether what one sentence says at a place answers what another says there. -/
def fits (p : Option (List Char) × Option (List Char)) : Bool := if p.2.isNone then !p.1.isNone else decide (p.1 = p.2)

/-- Whether the sentence a answers the sentence q: q asks, and a says the same in the same words, with a value at each place that q asks for. -/
def answers (a q : List Char) : Bool :=
  decide (wording a = wording q) && (decide ((marks a).length = (marks q).length) && ((marks q).any Option.isNone && ((marks a).zip (marks q)).all fits))

omit hd in
theorem texts_joined (s : String) (ps : List (List Char)) :
    s.intercalate ((ps.map fun p => V.s (String.ofList p)).map txt) = String.ofList (s.toList.intercalate ps) := by
  apply String.toList_injective
  rw [String.toList_intercalate, String.toList_ofList, List.map_map, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id ps]
  exact List.map_congr_left fun p _ => by simp [txt]

theorem Den_joined {f x : V} {ps : List (List Char)} (s : String) (h : Den defs reg f x = some (wv ps)) :
    Den defs reg (.q #[.s "COMP", .s "implode", .q #[.s "CONS", .q #[.s "CONST", .s s], f]]) x = some (.s (String.ofList (s.toList.intercalate ps))) := by
  have hD := hd.toDecDefs
  refine run2 hD (both hD (const hD _ _) h) ((Den_implode hd.toDedupDefs s _ (by simp [isAtomV])).trans ?_)
  rw [texts_joined]

theorem Den_spaced (t : List Char) : Den defs reg (.s "said:spaced") (.s (String.ofList t)) = some (.s (String.ofList (spaced t))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.spaces]
  have pc := Theta.Den_pieces hd.cut (reg := reg) ' ' (String.ofList t)
  rw [String.toList_ofList] at pc
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("")))), K(PHI()), S(A("CONS"), A("id"))))
    (fun p => V.s (String.ofList p)) (fun p => V.q (if !p.isEmpty then [V.s (String.ofList p)] else []).toArray) (parts ' ' t) fun p _ => by
      have q := run2 hD (both hD (eId hd.base _) (const hD (reg := reg) (.s "") (.s (String.ofList p)))) (Den_eq_v hd.toDedupDefs _ _)
      rw [show (V.s "") = .s (String.ofList []) from rfl, veq_text] at q
      refine when hD _ q (fun e => ?_) fun e => ?_
      · have e := of_decide_eq_true e
        subst e; exact const hD _ _
      · have e := of_decide_eq_false e
        rw [ite_eq_left (by cases p <;> simp at e ⊢)]
        exact single hD (eId hd.base _)
  exact Den_joined hd " " (run4 hD (both hD (const hD _ _) (eId hd.base _)) pc al (Den_sifted hd.toTextDefs (reg := reg) (fun p => V.s (String.ofList p)) (fun p => !p.isEmpty) (parts ' ' t)))

theorem Den_same (w : String) {f x : V} {p : List Char} (h : Den defs reg f x = some (.s (String.ofList p))) :
    Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", f, .q #[.s "CONST", .s w]]]) x = some (Mu.tv (decide (p = w.toList))) := by
  refine run2 hd.toDecDefs (both hd.toDecDefs h (const hd.toDecDefs _ _)) ((Den_eq_v hd.toDedupDefs _ _).trans ?_)
  rw [show veq (.s (String.ofList p)) (.s w) = decide (p = w.toList) from by
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
    exact ⟨fun h => by rw [← V.s.inj h, String.toList_ofList], fun h => by rw [h, String.ofList_toList]⟩]

theorem Den_asking (p : List Char) :
    Den defs reg (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("what")))), K(A("T")), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("What"))))))
      (.s (String.ofList p)) = some (Mu.tv (asking p)) :=
  Texts.orElse hd.toTextDefs (Den_same hd "what" (eId hd.base _)) fun _ => Den_same hd "What" (eId hd.base _)

/-- Whether a text ends with the character d. -/
theorem Den_last (d c : Char) (k : List Char) :
    Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .s "1r", .s "chars"], .q #[.s "CONST", ch d]]]) (.s (String.ofList (c :: k))) =
      some (Mu.tv (decide ((c :: k).getLast? = some d))) := by
  have hD := hd.toDecDefs
  have cs := Den_chs hd.toNumDefs (reg := reg) (String.ofList (c :: k))
  rw [String.toList_ofList] at cs
  have l1 := run2 hD cs (Den_1r hd.toDedupDefs (reg := reg) (ch c) (k.map ch))
  rw [show (ch c :: k.map ch).getLast (by simp) = ch ((c :: k).getLast (by simp)) from List.getLast_map (f := ch) (l := c :: k) (by simp)] at l1
  refine run2 hD (both hD l1 (const hD (ch d) _)) ((Den_eq_v hd.toDedupDefs _ _).trans ?_)
  rw [List.getLast?_eq_some_getLast (by simp)]
  congr 2
  rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq, Option.some.injEq]
  exact ⟨fun h => by have := congrArg String.toList (V.s.inj h); simpa using this, fun h => by rw [h]⟩

/-- A text without its last character. -/
theorem Den_less (c : Char) (k : List Char) :
    Den defs reg (lam% S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), S(A("COMP"), A("tlr"), A("chars"))))) (.s (String.ofList (c :: k))) = some (.s (String.ofList (c :: k).dropLast)) := by
  have hD := hd.toDecDefs
  have cs := Den_chs hd.toNumDefs (reg := reg) (String.ofList (c :: k))
  rw [String.toList_ofList] at cs
  have tl := Den_tlr_v hd.toDedupDefs (reg := reg) (ch c) (k.map ch)
  rw [← List.map_cons, ← List.map_dropLast] at tl
  exact run2 hD (both hD (const hD _ _) (run2 hD cs tl)) (Letters.Den_joined hd.toCaseDefs _)

theorem Den_bare (p : List Char) : Den defs reg (.s "said:bare") (.s (String.ofList p)) = some (.s (String.ofList (bare p))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.bare]
  have q := run2 hD (Den_same hd "" (reg := reg) (eId hd.base (.s (String.ofList p)))) (Den_not_v hd.toDedupDefs _)
  cases p with
  | nil =>
    refine when hD false (when hD false (by rw [q]; rfl) (fun e => absurd e (by decide)) fun _ => const hD _ _) (fun e => absurd e (by decide)) fun _ => ?_
    rw [eId hd.base]; rfl
  | cons c k =>
    refine when hD _ (andThen hd.toTextDefs q fun _ => Den_last hd '-' c k) (fun e => ?_) fun e => ?_
    · have e : (c :: k).getLast? = some '-' := by simpa using e
      rw [bare, ite_eq_left e]; exact Den_less hd c k
    · have e : ¬ (c :: k).getLast? = some '-' := by simpa using e
      rw [eId hd.base, bare, ite_eq_right e]

theorem Den_unasked (t : List Char) : Den defs reg (.s "said:unasked") (.s (String.ofList t)) = some (.s (String.ofList (unasked t))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.unasked]
  have pc := Theta.Den_pieces hd.cut (reg := reg) ' ' (String.ofList t)
  rw [String.toList_ofList] at pc
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("COND"), S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("")))), K(A("T")),
      S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("what")))), K(A("T")), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("What")))))), K(PHI()), S(A("CONS"), A("id"))))
    (fun p => V.s (String.ofList p)) (fun p => V.q (if !(decide (p = "".toList) || asking p) then [V.s (String.ofList p)] else []).toArray) ((parts ' ' t).map bare) fun p _ => by
      refine when hD _ (Texts.orElse hd.toTextDefs (Den_same hd "" (eId hd.base _)) fun _ => Den_asking hd p) (fun e => ?_) fun e => ?_
      · rw [e]; exact const hD _ _
      · rw [e]; exact single hD (eId hd.base _)
  have b := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "said:bare") (fun p => V.s (String.ofList p)) (fun p => V.s (String.ofList (bare p))) (parts ' ' t) fun p _ => Den_bare hd p
  rw [show ((parts ' ' t).map fun p => V.s (String.ofList (bare p))) = ((parts ' ' t).map bare).map fun p => V.s (String.ofList p) by rw [List.map_map]; rfl] at b
  exact Den_joined hd " " (run5 hD (both hD (const hD _ _) (eId hd.base _)) pc b al
    (Den_sifted hd.toTextDefs (reg := reg) (fun p => V.s (String.ofList p)) (fun p => !(decide (p = "".toList) || asking p)) ((parts ' ' t).map bare)))

theorem Den_unstopped (l : List Char) :
    Den defs reg (lam% S(A("COND"), S(A("COND"), S(A("COMP"), A("not"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A(""))))),
        S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("1r"), A("chars")), K(A(".")))), K(A("T")), S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("1r"), A("chars")), K(A("?"))))), K(A("F"))),
        S(A("COMP"), A("implode"), S(A("CONS"), K(A("")), S(A("COMP"), A("tlr"), A("chars")))), A("id"))) (.s (String.ofList l)) = some (.s (String.ofList (unstopped l))) := by
  have hD := hd.toDecDefs
  have q := run2 hD (Den_same hd "" (reg := reg) (eId hd.base (.s (String.ofList l)))) (Den_not_v hd.toDedupDefs _)
  cases l with
  | nil =>
    refine when hD false (when hD false (by rw [q]; rfl) (fun e => absurd e (by decide)) fun _ => const hD _ _) (fun e => absurd e (by decide)) fun _ => ?_
    rw [eId hd.base]; rfl
  | cons c k =>
    refine when hD _ (andThen hd.toTextDefs q fun _ => Texts.orElse hd.toTextDefs (Den_last hd '.' c k) fun _ => Den_last hd '?' c k) (fun e => ?_) fun e => ?_
    · have e : (c :: k).getLast? = some '.' ∨ (c :: k).getLast? = some '?' := by simpa using e
      rw [show unstopped (c :: k) = (c :: k).dropLast by rw [unstopped, ite_eq_left e]]
      exact Den_less hd c k
    · have e : ¬ ((c :: k).getLast? = some '.' ∨ (c :: k).getLast? = some '?') := by simpa using e
      rw [eId hd.base, unstopped, ite_eq_right e]

/-- **said:wording: the words of a sentence without its values, one space between each two, without `what`, without a hyphen that binds and without the mark at its end.** -/
theorem Den_wording (t : String) :
    Den defs reg (.s "said:wording") (.s t) = some (told (wording t.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.wording]
  have rd := Den_read hd (reg := reg) t
  generalize hr : read t.toList = r at rd
  obtain ⟨m, ws, vs⟩ := r
  refine run2 hD rd (when hD _ (Den_isMark hd m "value" (one (reg := reg) (.s m.name) [wv ws, wv vs])) (fun e => ?_) fun e => ?_)
  · obtain rfl : m = .value := by cases m <;> first | rfl | exact absurd e (by decide)
    have im : Den defs reg (.s "implode") (.q #[.s " ", wv ws]) = some (.s (String.ofList ([' '].intercalate ws))) :=
      (Den_implode hd.toDedupDefs " " _ (by simp [isAtomV])).trans (by rw [texts_joined]; rfl)
    have w : wording t.toList = some (unasked (unstopped (spaced ([' '].intercalate ws)))) := by simp [wording, hr]
    rw [w]
    exact run5 hD (both hD (const hD _ _) (two (reg := reg) (.s Mark.value.name) (wv ws) [wv vs])) im (Den_spaced hd _) (Den_unstopped hd _) (Den_unasked hd _)
  · have n : m ≠ .value := by rintro rfl; exact absurd e (by decide)
    have w : wording t.toList = none := by simp [wording, hr, n]
    rw [w]; exact const hD _ _

theorem Den_asks (w : List Char) (o : V) :
    Den defs reg (lam% S(A("COMP"), A("theta:flatten"), S(A("ALPHA"), S(A("COND"), S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("what")))), K(A("T")),
      S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("What"))))), K(S(PHI())), K(PHI()))), A("text:pieces"), S(A("CONS"), K(A(" ")), N(1)))) (.q #[.s (String.ofList w), o]) =
      some (.q ((asks w).map mk).toArray) := by
  have hD := hd.toDecDefs
  have pc := Theta.Den_pieces hd.cut (reg := reg) ' ' (String.ofList w)
  rw [String.toList_ofList] at pc
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("COND"), S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("what")))), K(A("T")),
      S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("What"))))), K(S(PHI())), K(PHI())))
    (fun p => V.s (String.ofList p)) (fun p => V.q (if asking p then [V.q #[]] else []).toArray) (parts ' ' w) fun p _ => by
      refine when hD _ (Den_asking hd p) (fun e => ?_) fun e => ?_
      · rw [e]; exact const hD _ _
      · rw [e]; exact const hD _ _
  have e : (asks w).map mk = ((parts ' ' w).filter asking).map fun _ => V.q #[] := by rw [asks, List.map_map]; rfl
  rw [e]
  exact run4 hD (both hD (const hD _ _) (one (reg := reg) _ [o])) pc al (Den_sifted hd.toTextDefs (reg := reg) (fun _ => V.q #[]) asking (parts ' ' w))

/-- **said:marks: what a sentence says at each place.** -/
theorem Den_marks (t : String) : Den defs reg (.s "said:marks") (.s t) = some (.q ((marks t.toList).map mk).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.marks]
  have rd := Den_read hd (reg := reg) t
  have long : (read t.toList).mark = .value → (read t.toList).words.length = (read t.toList).values.length + 1 := fun h => by
    obtain ⟨w, r, _, _, e⟩ := sentence_read _ h
    rw [e]; simp
  generalize hr : read t.toList = r at rd long
  obtain ⟨m, ws, vs⟩ := r
  refine run2 hD rd (when hD _ (Den_isMark hd m "value" (one (reg := reg) (.s m.name) [wv ws, wv vs])) (fun e => ?_) fun e => ?_)
  · obtain rfl : m = .value := by cases m <;> first | rfl | exact absurd e (by decide)
    have len : ws.length = vs.length + 1 := long rfl
    rw [show marks t.toList = marksOf ws vs by simp [marks, hr]]
    have each := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("CONS"), S(A("CONS"), A("id")))) (fun v => V.s (String.ofList v)) (fun v => V.q #[.q #[.s (String.ofList v)]]) vs
      fun v _ => single hD (single hD (eId hd.base _))
    have after := run2 hD (both hD (run2 hD (third (reg := reg) (.s Mark.value.name) (wv ws) (wv vs) []) each) (const hD (V.q #[]) _)) (Den_apndr' hd.toDedupDefs _ _)
    have en : (vs.map fun v => V.q #[.q #[.s (String.ofList v)]]) ++ [V.q #[]] =
        (vs.map some ++ [none]).map fun o : Option (List Char) => V.q (o.toList.map fun v => V.q #[.s (String.ofList v)]).toArray := by
      rw [List.map_append, List.map_map]; rfl
    rw [en] at after
    have rows := Den_trans2 hd.toDedupDefs (reg := reg) (ws.map fun w => V.s (String.ofList w))
      ((vs.map some ++ [none]).map fun o : Option (List Char) => V.q (o.toList.map fun v => V.q #[.s (String.ofList v)]).toArray) (by simp [len])
    rw [List.zip_map, List.map_map] at rows
    have al := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("COMP"), A("theta:flatten"), S(A("CONS"), S(A("COMP"), A("theta:flatten"), S(A("ALPHA"), S(A("COND"), S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("what")))), K(A("T")),
        S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(A("What"))))), K(S(PHI())), K(PHI()))), A("text:pieces"), S(A("CONS"), K(A(" ")), N(1))), N(2))))
      (fun p : List Char × Option (List Char) => V.q #[.s (String.ofList p.1), V.q (p.2.toList.map fun v => V.q #[.s (String.ofList v)]).toArray])
      (fun p => V.q ((asks p.1 ++ p.2.toList.map some).map mk).toArray) (ws.zip (vs.map some ++ [none])) fun p _ => by
        have fl := Den_flatten hd.toBaseDefs (reg := reg) [(asks p.1).map mk, p.2.toList.map fun v => V.q #[.s (String.ofList v)]]
        refine run2 hD (both hD (Den_asks hd p.1 _) (two (reg := reg) _ _ [])) (fl.trans ?_)
        rw [List.map_append, List.map_map]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        rfl
    have fl := Den_flatten hd.toBaseDefs (reg := reg) ((ws.zip (vs.map some ++ [none])).map fun p => (asks p.1 ++ p.2.toList.map some).map mk)
    rw [List.map_map] at fl
    have e : ((ws.zip (vs.map some ++ [none])).map fun p => (asks p.1 ++ p.2.toList.map some).map mk).flatten = (marksOf ws vs).map mk := by
      rw [marksOf, List.map_flatMap]; rfl
    rw [e] at fl
    exact run4 hD (both hD (two (reg := reg) (.s Mark.value.name) (wv ws) [wv vs]) after) rows al fl
  · have n : m ≠ .value := by rintro rfl; exact absurd e (by decide)
    rw [show marks t.toList = [] by simp [marks, hr, n]]; exact const hD _ _

theorem Den_ntoa (k : Nat) : Den defs reg (.s "ntoa") (.n k) = some (.s (toString k)) := by
  rw [Den_def defs reg hd.ntoa, show L.«ntoa» = .q #[.s "COND", .s "system:isnum", .s "system:numtext",
    form "COMP" [.n 1, form "CONST" [.q #[]]]] from rfl, eIf hd.base, Den_isnum_n hd.toDedupDefs]
  exact Numerals.Den_numtext hd.toNumDefs k

/-- **said:count: how many places it has.** -/
theorem Den_count (t : String) : Den defs reg (.s "said:count") (.s t) = some (.s (toString (marks t.toList).length)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.count]
  have n := Den_length_v hd.toDedupDefs (reg := reg) ((marks t.toList).map mk)
  rw [List.length_map] at n
  exact run3 hD (Den_marks hd t) n (Den_ntoa hd _)

omit hd in
/-- Of some things numbered from n + 1 on, those whose number is written so. -/
def numbered {α : Type} (at_ : String) : Nat → List α → List α
  | _, [] => []
  | n, v :: vs => if toString (n + 1) = at_ then v :: numbered at_ (n + 1) vs else numbered at_ (n + 1) vs

theorem Den_at (at_ : String) (t : String) (few : (marks t.toList).length < 2 ^ 63 - 1) :
    Den defs reg (.s "said:at") (.q #[.s at_, .s t]) = some (.q ((numbered at_ 0 (marks t.toList)).map mk).toArray) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.at_]
  have vs := Den_marks hd (reg := reg) t
  generalize marks t.toList = l at vs few
  have len := Den_length_v hd.toDedupDefs (reg := reg) (l.map mk)
  rw [List.length_map] at len
  have rows := Den_trans2 hd.toDedupDefs (reg := reg) (nums 1 l.length) (l.map mk) (by simp [nums_length])
  have pairs := run4 hD (two (reg := reg) (.s at_) (.s t) []) vs (both hD (run2 hD len (Den_iota hd.toDedupDefs _ few)) (eId hd.base _)) rows
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), N(1), S(A("COMP"), A("ntoa"), N(1), N(2)))), S(A("COMP"), A("tl"), N(2)), K(PHI())))
    (fun p : Nat × Option (List Char) => V.q #[.s at_, .q #[.n p.1, mk p.2]])
    (fun p => V.q (if toString p.1 = at_ then [mk p.2] else []).toArray) ((List.range' 1 l.length).zip l) fun p _ => by
      have s1 := one (reg := reg) (defs := defs) (.s at_) [.q #[.n p.1, mk p.2]]
      have s2 := two (reg := reg) (defs := defs) (.s at_) (.q #[.n p.1, mk p.2]) []
      have q := run2 hD (both hD s1 (run3 hD s2 (one (reg := reg) (.n p.1) [mk p.2]) (Den_ntoa hd p.1))) (Den_eq_v hd.toDedupDefs _ _)
      rw [show veq (.s at_) (.s (toString p.1)) = decide (toString p.1 = at_) from by rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]; exact ⟨fun h => (V.s.inj h).symm, fun h => by rw [h]⟩] at q
      refine when hD _ q (fun e => ?_) fun e => ?_
      · rw [ite_eq_left (of_decide_eq_true e)]; exact run2 hD s2 (Den_tl_v hd.toDedupDefs (.n p.1) [mk p.2])
      · rw [ite_eq_right (of_decide_eq_false e)]; exact const hD _ _
  have fl := Den_flatten hd.toBaseDefs (reg := reg) (((List.range' 1 l.length).zip l).map fun p => if toString p.1 = at_ then [mk p.2] else [])
  rw [List.map_map] at fl
  have found : ∀ (n : Nat) (l : List (Option (List Char))), (((List.range' (n + 1) l.length).zip l).map fun p => if toString p.1 = at_ then [mk p.2] else []).flatten =
      (numbered at_ n l).map mk := by
    intro n l
    induction l generalizing n with
    | nil => rfl
    | cons v l ih =>
      rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons, List.flatten_cons, ih (n + 1), numbered]
      split <;> rfl
  rw [found 0 l] at fl
  have ds := Den_distl_v hd.toDedupDefs (reg := reg) (.s at_) (((nums 1 l.length).zip (l.map mk)).map fun p => V.q #[p.1, p.2])
  have e : ((((nums 1 l.length).zip (l.map mk)).map fun p => V.q #[p.1, p.2]).map fun y => V.q #[.s at_, y]) =
      ((List.range' 1 l.length).zip l).map fun p => V.q #[.s at_, .q #[.n p.1, mk p.2]] := by
    rw [show nums 1 l.length = (List.range' 1 l.length).map fun i => V.n ((i : Nat) : Int) by
      rw [nums, List.range'_eq_map_range, List.map_map]; rfl, List.zip_map, List.map_map, List.map_map]
    rfl
  rw [e] at ds
  exact run4 hD (both hD (one (reg := reg) (.s at_) [.s t]) pairs) ds al fl

omit hd in
theorem numeral_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h' : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    have := congrArg String.toList h
    rwa [show toString a = Nat.repr a from rfl, show toString b = Nat.repr b from rfl, Nat.toList_repr, Nat.toList_repr] at this
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h'
  simpa only [Nat.ofDigitChars_toDigits (by decide : 1 < 10) (Nat.le_refl 10)] using this

omit hd in
theorem numbered_at {α : Type} (k : Nat) : ∀ (n : Nat) (vs : List α), numbered (toString (n + k + 1)) n vs = (vs[k]?).toList
  | n, [] => by simp [numbered]
  | n, v :: vs => by
    have none_after : ∀ (m j : Nat) (vs : List α), j < m + 1 → numbered (toString j) m vs = [] := fun m j vs => by
      induction vs generalizing m with
      | nil => intro _; rfl
      | cons w vs ih => intro h; rw [numbered, ite_eq_right fun e => by have := numeral_inj e; omega]; exact ih (m + 1) (by omega)
    cases k with
    | zero => rw [numbered, ite_eq_left rfl, none_after _ _ _ (by omega)]; rfl
    | succ k =>
      rw [numbered, ite_eq_right fun e => by have := numeral_inj e; omega]
      have := numbered_at k (n + 1) vs
      rw [show n + 1 + k + 1 = n + (k + 1) + 1 from by omega] at this
      simpa using this

theorem Den_place (k : Nat) (t : String) (few : (marks t.toList).length < 2 ^ 63 - 1) :
    Den defs reg (.s "said:at") (.q #[.s (toString (k + 1)), .s t]) = some (.q (((marks t.toList)[k]?).toList.map mk).toArray) := by
  have := numbered_at k 0 (marks t.toList)
  rw [Nat.zero_add] at this
  rw [Den_at hd _ _ few, this]

/-- **said:value: the value that a sentence gives at a place, which counts from 1; nothing where it asks for one or has fewer places.** -/
theorem Den_value (k : Nat) (t : String) (few : (marks t.toList).length < 2 ^ 63 - 1) :
    Den defs reg (.s "said:value") (.q #[.s (toString (k + 1)), .s t]) =
      some (told ((marks t.toList)[k]?).join) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.value]
  have pl := Den_place hd (reg := reg) k t few
  have none_ := when hD (f := .s "id") (g := .n 1) true (Den_null_v hd.toDedupDefs (reg := reg) []) (fun _ => eId hd.base _) fun h => absurd h (by decide)
  cases h : (marks t.toList)[k]? with
  | none => rw [h] at pl; exact run3 hD pl (Den_flatten hd.toBaseDefs (reg := reg) []) none_
  | some o =>
    rw [h] at pl
    cases o with
    | none => exact run3 hD pl (Den_flatten hd.toBaseDefs (reg := reg) [[]]) none_
    | some v =>
      exact run3 hD pl (Den_flatten hd.toBaseDefs (reg := reg) [[V.s (String.ofList v)]])
        (when hD false (Den_null_v hd.toDedupDefs [V.s (String.ofList v)]) (fun h => absurd h (by decide)) fun _ => one (reg := reg) _ _)

/-- **said:open: whether a sentence asks for a value at a place.** -/
theorem Den_open (k : Nat) (t : String) (few : (marks t.toList).length < 2 ^ 63 - 1) :
    Den defs reg (.s "said:open") (.q #[.s (toString (k + 1)), .s t]) = some (Mu.tv (decide ((marks t.toList)[k]? = some none))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.open_]
  have pl := Den_place hd (reg := reg) k t few
  cases h : (marks t.toList)[k]? with
  | none =>
    rw [h] at pl
    exact run2 hD pl (when hD true (Den_null_v hd.toDedupDefs []) (fun _ => const hD _ _) fun h => absurd h (by decide))
  | some o =>
    rw [h] at pl
    refine run2 hD pl (when hD false (Den_null_v hd.toDedupDefs [mk o]) (fun h => absurd h (by decide)) fun _ => ?_)
    cases o with
    | none => exact run2 hD (one (reg := reg) (mk none) []) (Den_null_v hd.toDedupDefs [])
    | some v => exact run2 hD (one (reg := reg) (mk (some v)) []) (Den_null_v hd.toDedupDefs [V.s (String.ofList v)])

theorem Den_vacant (o : Option (List Char)) : Den defs reg (.s "null") (mk o) = some (Mu.tv o.isNone) := by
  cases o with
  | none => exact Den_null_v hd.toDedupDefs []
  | some v => exact Den_null_v hd.toDedupDefs [V.s (String.ofList v)]

omit hd in
theorem mk_inj {a b : Option (List Char)} : mk a = mk b ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp [mk] at h ⊢
    have := congrArg String.toList h
    simpa using this
  · rintro rfl; rfl

omit hd in
theorem told_inj {a b : Option (List Char)} : told a = told b ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp [told] at h ⊢
    have := congrArg String.toList h
    simpa using this
  · rintro rfl; rfl

/-- **said:answers: whether one sentence answers another.** -/
theorem Den_answers (a q : String) : Den defs reg (.s "said:answers") (.q #[.s a, .s q]) = some (Mu.tv (answers a.toList q.toList)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.answers]
  let wd : String → V := fun t => told (wording t.toList)
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("CONS"), A("said:wording"), A("said:marks"))) (fun t : String => V.s t)
    (fun t => V.q #[wd t, .q ((marks t.toList).map mk).toArray]) [a, q] fun t _ => both hD (Den_wording hd t) (Den_marks hd t)
  have i1 := one (reg := reg) (defs := defs) (V.q #[wd a, .q ((marks a.toList).map mk).toArray]) [V.q #[wd q, .q ((marks q.toList).map mk).toArray]]
  have i2 := two (reg := reg) (defs := defs) (V.q #[wd a, .q ((marks a.toList).map mk).toArray]) (V.q #[wd q, .q ((marks q.toList).map mk).toArray]) []
  refine run2 hD al (andThen hd.toTextDefs (a := decide (wording a.toList = wording q.toList)) ?_ fun _ => ?_)
  · refine run2 hD (both hD (run2 hD i1 (one (reg := reg) _ _)) (run2 hD i2 (one (reg := reg) _ _))) ((Den_eq_v hd.toDedupDefs _ _).trans ?_)
    rw [show veq (wd a) (wd q) = decide (wording a.toList = wording q.toList) from by
      rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
      exact told_inj]
  refine run2 hD (both hD (run2 hD i1 (two (reg := reg) _ _ [])) (run2 hD i2 (two (reg := reg) _ _ []))) ?_
  have p1 := one (reg := reg) (defs := defs) (V.q ((marks a.toList).map mk).toArray) [V.q ((marks q.toList).map mk).toArray]
  have p2 := two (reg := reg) (defs := defs) (V.q ((marks a.toList).map mk).toArray) (V.q ((marks q.toList).map mk).toArray) []
  refine andThen hd.toTextDefs (a := decide ((marks a.toList).length = (marks q.toList).length)) ?_ fun h => ?_
  · refine run2 hD (both hD (run2 hD p1 (Den_length_v hd.toDedupDefs _)) (run2 hD p2 (Den_length_v hd.toDedupDefs _))) ((Den_eq_v hd.toDedupDefs _ _).trans ?_)
    rw [List.length_map, List.length_map]
    congr 2
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
    exact ⟨fun h => by have := V.n.inj h; omega, fun h => by rw [h]⟩
  refine andThen hd.toTextDefs ?_ fun _ => ?_
  · have vac := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "null") mk (fun o => Mu.tv o.isNone) (marks q.toList) fun o _ => Den_vacant hd o
    have ors := Texts.Den_ors hd.toTextDefs (reg := reg) ((marks q.toList).map Option.isNone)
    rw [List.map_map, List.any_map] at ors
    exact run3 hD p2 vac ors
  · have rows := Den_trans2 hd.toDedupDefs (reg := reg) ((marks a.toList).map mk) ((marks q.toList).map mk) (by simpa using h)
    rw [List.zip_map, List.map_map] at rows
    have each := Theta.Den_each hd.toBaseDefs (reg := reg) (lam% S(A("COND"), S(A("COMP"), A("null"), N(2)), S(A("COMP"), A("not"), S(A("COMP"), A("null"), N(1))), A("eq")))
      (fun p : Option (List Char) × Option (List Char) => V.q #[mk p.1, mk p.2]) (fun p => Mu.tv (fits p)) ((marks a.toList).zip (marks q.toList)) fun p _ => by
        refine when hD _ (run2 hD (two (reg := reg) (mk p.1) (mk p.2) []) (Den_vacant hd p.2)) (fun e => ?_) fun e => ?_
        · rw [fits, ite_eq_left e]; exact run2 hD (run2 hD (one (reg := reg) (mk p.1) [mk p.2]) (Den_vacant hd p.1)) (Den_not_v hd.toDedupDefs _)
        · rw [fits, e, ite_eq_right (by decide)]
          refine (Den_eq_v hd.toDedupDefs _ _).trans ?_
          rw [show veq (mk p.1) (mk p.2) = decide (p.1 = p.2) from by rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq, mk_inj]]
    have ands := Theta.Den_ands hd.toDedupDefs hd.and_all (reg := reg) (((marks a.toList).zip (marks q.toList)).map fits)
    rw [List.map_map, List.all_map] at ands
    exact run3 hD rows each ands

end

/-! ## A sentence written from a fact is read as that fact -/

/-- **What a sentence says at each place**: the places that its first words ask for, and then each value followed by the places that the words after it ask for. -/
theorem marks_sentence (w : List Char) (r : List (List Char × List Char)) (h : Well w r) :
    marks (sentence w r) = asks w ++ r.flatMap fun p => some p.1 :: asks p.2 := by
  simp only [marks, read_sentence w r h, ite_true]
  clear h
  induction r generalizing w with
  | nil => simp [marksOf]
  | cons p r ih =>
    have := ih p.2
    simp only [marksOf] at this ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, List.cons_append, List.zip_cons_cons, List.flatMap_cons, this]
    simp

/-- **The reading and the values of a sentence that asks for nothing are those it was written from**, whatever a value holds: a quote, a full stop, a word of the reading, `what`. -/
theorem says (w : List Char) (r : List (List Char × List Char)) (h : Well w r) (plain : ∀ u ∈ w :: r.map (·.2), asks u = []) :
    wording (sentence w r) = some (unasked (unstopped (spaced ([' '].intercalate (w :: r.map (·.2)))))) ∧ marks (sentence w r) = r.map fun p => some p.1 := by
  constructor
  · simp [wording, read_sentence w r h]
  · rw [marks_sentence w r h, plain w (by simp), List.nil_append]
    have : ∀ p ∈ r, asks p.2 = [] := fun p m => plain p.2 (by simp only [List.mem_cons, List.mem_map]; exact .inr ⟨p, m, rfl⟩)
    clear plain h
    induction r with
    | nil => rfl
    | cons p r ih => rw [List.flatMap_cons, List.map_cons, this p (by simp), ih fun q m => this q (by simp [m])]; rfl

theorem parts_over (c : Char) (l : List Char) : ∀ p : List Char, parts c (p ++ c :: l) = parts c p ++ parts c l
  | [] => by simp [parts]
  | x :: p => by
    have ih := parts_over c l p
    rw [List.cons_append]
    by_cases h : x = c
    · subst h; simp [parts, ih]
    · simp only [parts, ite_eq_right h, ih]
      cases hp : parts c p with
      | nil => exact absurd hp (Theta.parts_some _ _)
      | cons y ys => rfl

/-- **`what` before a word asks for one place more, there, and leaves the reading as it is.** -/
theorem what_asks (a b : List Char) :
    asks (a ++ ' ' :: ("what".toList ++ ' ' :: b)) = asks a ++ none :: asks b ∧ unasked (a ++ ' ' :: ("what".toList ++ ' ' :: b)) = unasked (a ++ ' ' :: b) := by
  have e : parts ' ' (a ++ ' ' :: ("what".toList ++ ' ' :: b)) = parts ' ' a ++ "what".toList :: parts ' ' b := by
    rw [parts_over, parts_at (by decide)]
  constructor
  · rw [asks, e, List.filter_append, List.filter_cons_of_pos (by decide), List.map_append]; rfl
  · rw [unasked, unasked, e, parts_over, List.map_append, List.map_cons, List.map_append, List.filter_append, List.filter_append,
      List.filter_cons_of_neg (by decide)]

end Core.Sentences
