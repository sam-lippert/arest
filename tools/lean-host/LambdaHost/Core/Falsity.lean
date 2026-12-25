import LambdaHost.Verbalization
/-
WHAT IS KNOWN TO BE FALSE. ORM's falsity is a fact of its own: a fact type may be declared to negate another, over the
same players in the same order (NORMA's negation of a fact type; AREST.tex, Definitions 2 and 3), and a population holds
no instance of both. "It is known to be false that F" says a fact of the one that negates F, and "it is not known to be
false that F" that there is none, which is F or not known at all. "It is not true that F" says less than either: only
that F is not a fact.

The reader takes a clause said so over the fact type declared to negate its own (known). The clause keeps its players,
what binds them and what they are named by, and only the words between them are the other reading's: with F for both
readings the clause is what it was (said_same). A clause whose fact type nothing negates is refused, since what is
known to be false of it has nowhere to stand.
-/
namespace Core.Falsity
open Verbalization

/-- The word that stands for "it is known to be false that" until the clause after it is read. No sentence says it. -/
def mark : String := "\x00"

/-- A fact type and the one that negates it: their players, and the words before, between and after them in each. -/
structure Pair where
  players : List Words
  fact : List Words
  negation : List Words
  deriving Repr, DecidableEq

/-- A token that binds a player: "that", "some", "each", "no" or a quantifier. -/
def binds : Tok → Bool
  | .kw .that | .kw .someKw | .kw .each | .kw .no | .kw (.quant _) => true
  | _ => false

/-- A token that says which instance a player is: its number, or its value. -/
def names : Tok → Bool
  | .sub _ | .lit _ | .ref _ => true
  | _ => false

/-- The tokens after these words, where they open with them. -/
def after : Words → List Tok → Option (List Tok)
  | [], ts => some ts
  | w :: ws, .word v :: ts => if w = v then after ws ts else none
  | _ :: _, _ => none

/-- A clause over players and the words around them, said with other words around the same players, and the tokens after
the clause. -/
def said : List Words → List Words → List Words → List Tok → Option (List Tok × List Tok)
  | ns, y :: ys, x :: xs, ts => do
    let r ← after y ts
    match ns with
    | [] => if ys = [] ∧ xs = [] then some (x.map .word, r) else none
    | n :: ns =>
      let r' ← after n (r.dropWhile binds)
      let (out, rest) ← said ns ys xs (r'.dropWhile names)
      some (x.map .word ++ r.takeWhile binds ++ n.map .word ++ r'.takeWhile names ++ out, rest)
  | _, _, _, _ => none

theorem after_eq : ∀ {ws : Words} {ts r : List Tok}, after ws ts = some r → ts = ws.map .word ++ r
  | [], ts, r, h => by simpa [after] using h
  | w :: ws, [], r, h => by simp [after] at h
  | w :: ws, .word v :: ts, r, h => by
    simp only [after] at h
    split at h
    · rename_i e; subst e; simp [after_eq h]
    · cases h
  | w :: ws, .kw _ :: ts, r, h => by simp [after] at h
  | w :: ws, .sub _ :: ts, r, h => by simp [after] at h
  | w :: ws, .lit _ :: ts, r, h => by simp [after] at h
  | w :: ws, .ref _ :: ts, r, h => by simp [after] at h

/-- Said with its own words, a clause is what it was: a clause's players, what binds them and what names them stay. -/
theorem said_same : ∀ {ns ys : List Words} {ts out rest : List Tok}, said ns ys ys ts = some (out, rest) →
    ts = out ++ rest
  | [], [], ts, out, rest, h => by simp [said] at h
  | [], y :: ys, ts, out, rest, h => by
    simp only [said, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact after_eq hr
    · cases h
  | n :: ns, [], ts, out, rest, h => by simp [said] at h
  | n :: ns, y :: ys, ts, out, rest, h => by
    simp only [said, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, r', hr', ⟨o, q⟩, ho, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := after_eq hr
    have h2 := after_eq hr'
    have h3 := said_same ho
    have e1 := List.takeWhile_append_dropWhile (p := binds) (l := r)
    have e2 := List.takeWhile_append_dropWhile (p := names) (l := r')
    calc ts = y.map Tok.word ++ r := h1
      _ = y.map Tok.word ++ (r.takeWhile binds ++ r.dropWhile binds) := by rw [e1]
      _ = y.map Tok.word ++ (r.takeWhile binds ++ (n.map Tok.word ++ r')) := by rw [h2]
      _ = y.map Tok.word ++ (r.takeWhile binds ++ (n.map Tok.word ++ (r'.takeWhile names ++ r'.dropWhile names))) := by
        rw [e2]
      _ = _ := by rw [h3]; simp only [List.append_assoc]

/-- Whether a clause ends before these tokens: at the sentence's end, or at a keyword. -/
def ends : List Tok → Bool
  | [] | .kw _ :: _ => true
  | _ => false

/-- A sentence's tokens with each clause after the mark said over the fact type that negates its own; the tokens of the
first clause whose fact type nothing negates, where there is one. -/
def known (ps : List Pair) : Nat → List Tok → Except (List Tok) (List Tok)
  | 0, ts => .ok ts
  | _, [] => .ok []
  | n + 1, t :: ts =>
    if t = .word mark then
      match ps.findSome? fun p => (said p.players p.fact p.negation ts).filter fun x => ends x.2 with
      | some (out, rest) => (out ++ ·) <$> known ps n rest
      | none => .error ts
    else (t :: ·) <$> known ps n ts

/-- A reading's players and the words around them, the nouns of the vocabulary taken longest first. -/
def parts (nouns : List Words) : Nat → Words → List Words × List Words
  | 0, ws => ([], [ws])
  | _, [] => ([], [[]])
  | n + 1, w :: ws =>
    match (nouns.filter fun v => !v.isEmpty && v.isPrefixOf (w :: ws)).foldl
        (fun b v => if b.length < v.length then v else b) [] with
    | [] =>
      match parts nouns n ws with
      | (ps, t :: ts) => (ps, (w :: t) :: ts)
      | (ps, []) => (ps, [[w]])
    | v => let (ps, ts) := parts nouns n ((w :: ws).drop v.length); (v :: ps, [] :: ts)

/-- Two readings as a fact type and the one that negates it, where they have the same players in the same order. -/
def pair (nouns : List Words) (fact negation : Words) : Option Pair :=
  let (ps, f) := parts nouns fact.length fact
  let (qs, g) := parts nouns negation.length negation
  if ps = qs && !ps.isEmpty then some ⟨ps, f, g⟩ else none

/-- That a population holds no instance of both: `It is impossible that some A p some B and that A q that B`, each
player numbered where another has its noun. -/
def exclusion (p : Pair) : String :=
  let twice (n : Words) := (p.players.filter (· == n)).length > 1
  let clause (how : String) (ts : List Words) := " ".intercalate ((ts.zip ((p.players.zipIdx.map some) ++ [none])).flatMap
    fun (t, n) => t ++ match n with
      | some (n, i) => how :: n.dropLast ++ [n.getLastD "" ++ if twice n then toString (i + 1) else ""]
      | none => [])
  s!"It is impossible that {clause "some" p.fact} and {clause "that" p.negation}"

private def weighs : Pair := ⟨[["Depot"], ["Kilogram", "Count"]], [[], ["has"], []], [[], ["lacks"], []]⟩

example : pair [["Depot"], ["Count"], ["Kilogram", "Count"]] ["Depot", "has", "Kilogram", "Count"]
    ["Depot", "lacks", "Kilogram", "Count"] = some weighs := by decide

example : exclusion weighs =
    "It is impossible that some Depot has some Kilogram Count and that Depot lacks that Kilogram Count" := by
  native_decide

/-- `if it is not known to be false that that Depot has some Kilogram Count and ..`, as the tokenizer gives it. -/
example : known [weighs] 9 [.kw .ifKw, .kw .notTrue, .word mark, .kw .that, .word "Depot", .word "has", .kw .someKw,
    .word "Kilogram", .word "Count", .kw .andKw] = .ok [.kw .ifKw, .kw .notTrue, .kw .that, .word "Depot",
    .word "lacks", .kw .someKw, .word "Kilogram", .word "Count", .kw .andKw] := by rfl

end Core.Falsity
