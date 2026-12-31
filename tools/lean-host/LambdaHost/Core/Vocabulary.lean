import Std.Data.HashMap
import LambdaHost.Verbalization
/-
THE VOCABULARY BY FIRST WORDS. The reader's segmentation asks at each word of a sentence for the longest declared noun
that opens there (Verbalization.longest), which goes through every noun of the vocabulary. A noun that opens there has
the word that stands there as its first, so those of that first word, in their order, answer the same (longestIn_eq). The
vocabulary compiled is the one that finds them so (vocabulary_eq), and is what every proof says of the other.
-/

namespace Verbalization

/-- The nouns of a vocabulary by their first word, those of one word in their order. -/
def heads (V : List Words) : Std.HashMap String (List Words) :=
  V.foldr (fun n m => match n with
    | [] => m
    | x :: t => m.insert x ((x :: t) :: m.getD x [])) {}

theorem heads_get (x : String) : ∀ V : List Words, (heads V).getD x [] = V.filter fun n => n.head? == some x
  | [] => by simp [heads]
  | [] :: V => by
    rw [List.filter_cons]
    exact heads_get x V
  | (y :: t) :: V => by
    show ((heads V).insert y ((y :: t) :: (heads V).getD y [])).getD x [] = _
    rw [Std.HashMap.getD_insert, List.filter_cons, List.head?_cons]
    by_cases h : y = x
    · subst h
      simp [heads_get y V]
    · have h' : (some y == some x) = false := by simp [h]
      simp [h, h', heads_get x V]

/-- The longest noun that a word list opens with, among those of its first word. -/
def longestIn (H : Std.HashMap String (List Words)) : Words → Option Words
  | [] => none
  | x :: t => longest (H.getD x []) (x :: t)

theorem longest_filter (x : String) (t : Words) (V : List Words) :
    longest (V.filter fun n => n.head? == some x) (x :: t) = longest V (x :: t) := by
  unfold longest
  generalize (none : Option Words) = best
  induction V generalizing best with
  | nil => rfl
  | cons n V ih =>
    rw [List.filter_cons]
    by_cases h : (n.head? == some x) = true
    · rw [ite_eq_left h, List.foldl_cons, List.foldl_cons]
      exact ih _
    · rw [ite_eq_right h, List.foldl_cons, ih]
      have : (!n.isEmpty && n.isPrefixOf (x :: t)) = false := by
        cases n with
        | nil => rfl
        | cons y u =>
          have ne : (y == x) = false := by simpa using h
          show (true && (y == x && u.isPrefixOf t)) = false
          rw [ne]
          rfl
      congr 1
      simp only [this, Bool.false_eq_true, ↓reduceIte]

theorem longestIn_eq (V : List Words) : longestIn (heads V) = longest V := by
  funext w
  cases w with
  | nil => exact (longest_nil V).symm
  | cons x t => rw [longestIn, heads_get, longest_filter]

section By
variable (L : Words → Option Words)

/-! The parts of the vocabulary's segmentation, over what answers the longest noun. -/

def noMatchBy : Words → Words → Bool
  | [], _ => true
  | x :: t, s => L (x :: t ++ s) == none && noMatchBy t s

def cleanBy : List (Words × Words) → Words → Bool
  | [], tl => noMatchBy L tl []
  | (t, n) :: ms, tl =>
    !t.isEmpty && noMatchBy L t (n ++ restOf ms tl) && L (n ++ restOf ms tl) == some n && cleanBy ms tl

def textBy : Words → Words × Words
  | [] => ([], [])
  | x :: xs =>
    match L (x :: xs) with
    | some _ => ([], x :: xs)
    | none => let r := textBy xs; (x :: r.1, r.2)

def segsBy : Nat → Words → List (Words × Words) × Words
  | 0, w => ([], w)
  | f + 1, w =>
    let (t, rest) := textBy L w
    match L rest with
    | none => ([], t ++ rest)
    | some n =>
      let r := segsBy f (rest.drop n.length)
      ((t, n) :: r.1, r.2)

def nounBy (w : Words) : Words × Words :=
  match L w with
  | some n => (n, w.drop n.length)
  | none => ([], w)

def readingBy (w : Words) : Option Reading :=
  match L w with
  | none => none
  | some h =>
    let r := segsBy L w.length (w.drop h.length)
    some ⟨h, r.1, r.2⟩

end By

theorem noMatchBy_eq (V : List Words) : ∀ t s, noMatchBy (longest V) t s = noMatchIn V t s
  | [], _ => rfl
  | x :: t, s => by rw [noMatchBy, noMatchIn, noMatchBy_eq V t s]

theorem cleanBy_eq (V : List Words) : ∀ ms tl, cleanBy (longest V) ms tl = cleanFrom V ms tl
  | [], tl => noMatchBy_eq V tl []
  | (t, n) :: ms, tl => by rw [cleanBy, cleanFrom, noMatchBy_eq, cleanBy_eq V ms tl]

theorem textBy_eq (V : List Words) : ∀ w, textBy (longest V) w = textSpan V w
  | [] => rfl
  | x :: xs => by rw [textBy, textSpan, textBy_eq V xs]; rfl

theorem segsBy_eq (V : List Words) : ∀ f w, segsBy (longest V) f w = segsV V f w
  | 0, _ => rfl
  | f + 1, w => by simp only [segsBy, segsV, textBy_eq, segsBy_eq V f]; rfl

theorem readingBy_eq (V : List Words) (w : Words) : readingBy (longest V) w = readingOfV V w := by
  simp only [readingBy, readingOfV, segsBy_eq]
  rfl

/-- vocabulary, its nouns found by their first words. -/
def vocabularyBy (V : List Words) : Segmenter :=
  let H := heads V
  let N := Std.HashSet.ofList V
  { nounSplit := nounBy (longestIn H)
    textSplit := textBy (longestIn H)
    readingOf := readingBy (longestIn H)
    nounOK := fun n => N.contains n
    pairOK := fun a p => longestIn H (a ++ p) == some a
    textOK := fun t r => noMatchBy (longestIn H) t r && (longestIn H r).isSome
    readingOK := fun r => longestIn H r.words == some r.head && cleanBy (longestIn H) r.mids r.tail
    pair_split := by
      show ∀ a p, (longestIn (heads V) (a ++ p) == some a) = true → nounBy (longestIn (heads V)) (a ++ p) = (a, p)
      rw [longestIn_eq]
      exact (vocabulary V).pair_split
    text_split := by
      show ∀ t r, (noMatchBy (longestIn (heads V)) t r && (longestIn (heads V) r).isSome) = true →
        textBy (longestIn (heads V)) (t ++ r) = (t, r)
      rw [longestIn_eq]
      intro t r h
      rw [textBy_eq]
      rw [noMatchBy_eq] at h
      exact (vocabulary V).text_split t r h
    pair_text := by
      show ∀ a p, (longestIn (heads V) (a ++ p) == some a) = true →
        textBy (longestIn (heads V)) (a ++ p) = ([], a ++ p)
      rw [longestIn_eq]
      intro a p h
      rw [textBy_eq]
      exact (vocabulary V).pair_text a p h
    reading_split := by
      show ∀ r, (longestIn (heads V) r.words == some r.head && cleanBy (longestIn (heads V)) r.mids r.tail) = true →
        readingBy (longestIn (heads V)) r.words = some r
      rw [longestIn_eq]
      intro r h
      rw [readingBy_eq]
      rw [cleanBy_eq] at h
      exact (vocabulary V).reading_split r h }

@[csimp] theorem vocabulary_eq : @vocabulary = @vocabularyBy := by
  funext V
  have h1 : textBy (longest V) = textSpan V := funext (textBy_eq V)
  have h2 : readingBy (longest V) = readingOfV V := funext (readingBy_eq V)
  have h3 : noMatchBy (longest V) = noMatchIn V := funext fun t => funext (noMatchBy_eq V t)
  have h4 : cleanBy (longest V) = cleanFrom V := funext fun t => funext (cleanBy_eq V t)
  have h5 : (fun n => (Std.HashSet.ofList V).contains n) = fun n => V.contains n := by
    funext n
    simp
  unfold vocabulary vocabularyBy
  simp only [longestIn_eq, h1, h2, h3, h4, h5]
  rfl

end Verbalization
