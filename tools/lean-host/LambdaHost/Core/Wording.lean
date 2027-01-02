import LambdaHost.Core.ConstraintMeaning
/-!
ONE CONSTRAINT IN OTHER WORDS. NORMA says a constraint in more than one way, and so do Halpin and Curland: `Student
passed Course only if Student enrolled in Course` is `Student enrolled in Course if Student passed Course`. The metamodel
says each way as a Verbalization Pattern with its Pattern Form, and which other form it is read as
(metamodel/verbalization.md): `P only if Q.` is read as `Q if P.`.

A sentence fits a form where words of its own stand for the form's letters: a letter from A to D for an object type, one
from R to T for the text of a predicate, X for a predicate and all that follows it, and another from P to W for any
words (Part). What the sentence says is what the other form says with the same words (asRead_spec), under the modality it
is said under (readAs).

`It is impossible that the same Order was placed by more than one Customer` is read as an object of its own, whose roles
are said "the same" and "more than one": it is the uniqueness over the roles said "the same", at any number of roles and
in any order (once, once_unique).
-/
namespace Core.Wording
open Verbalization (Words BReading Atom Term)

/-- An item of a sentence as it is written: a word, a punctuation mark, a quoted value or a reference mode. -/
inductive Item where
  | w (s : String)
  | p (c : Char)
  | lit (s : String)
  | ref (s : String)
deriving DecidableEq, Inhabited, Repr

/-- A part of a pattern form: an item said as it is, or a letter, with what may stand for it. -/
inductive Part where
  | said (i : Item)
  /-- an object type, and the number its variable is said with: A, A1, A2 -/
  | noun (a : String) (k : String)
  /-- the text of a predicate -/
  | text (r : String)
  /-- any words, a list of clauses among them where the letter is U, and none of an object the predicate is said of where
  it is X -/
  | any (p : String)
deriving DecidableEq, Repr

/-- The part an item of a form is. -/
def partOf : Item → Part
  | .w s =>
    match s.toList with
    | c :: ds =>
      if ds.all Char.isDigit then
        if 'A' ≤ c ∧ c ≤ 'D' then .noun (String.singleton c) (String.ofList ds)
        else if ds = [] ∧ 'R' ≤ c ∧ c ≤ 'T' then .text s
        else if ds = [] ∧ 'P' ≤ c ∧ c ≤ 'X' then .any s
        else .said (.w s)
      else .said (.w s)
    | [] => .said (.w s)
  | i => .said i

/-- What stands for each letter. -/
abbrev Meant := List (String × List Item)

/-- A word without the number it ends in, and that number: `Person1` is Person and 1. -/
def unnumbered (s : String) : String × String :=
  let ds := s.toList.reverse.takeWhile Char.isDigit
  let stem := s.toList.take (s.length - ds.length)
  if (stem.getLast?.map Char.isAlpha).getD false then (String.ofList stem, String.ofList ds.reverse) else (s, "")

/-- The words that say which instances of an object type a clause is about, and are no part of its name. -/
def determiners : List String :=
  ["a", "an", "any", "at", "derived", "each", "exactly", "least", "more", "most", "no", "one", "same", "some", "than",
    "that", "the"]

/-- Items that name an object type: its noun, an adjective said before it or none, and the number after it. -/
def named (noun : Words → Bool) (is : List Item) : Option (List Item × String) :=
  let words := is.filterMap fun | .w s => some s | _ => none
  if words.length != is.length then none else
  match words.reverse with
  | [] => none
  | last :: before =>
    let (stem, k) := unnumbered last
    let said := fun (l : String) => (List.range words.length).any fun i =>
      noun ((before.reverse ++ [l]).drop i) &&
        (words.take i).all fun w => !((w.toList.head?.map Char.isUpper).getD false) && !determiners.contains w
    if said last then some (is, "")
    else if k != "" && said stem then some ((before.reverse ++ [stem]).map .w, k)
    else none

/-- Whether items open with an object they are said of: a word that says which one, or an object type's noun. -/
def opensWithOne (noun : Words → Bool) (is : List Item) : Bool :=
  let words := (is.takeWhile (· matches .w _)).filterMap fun | .w s => some s | _ => none
  (words.head?.map fun s => determiners.contains s.toLower).getD false ||
    (List.range words.length).any fun k => noun (words.take (k + 1)) ||
      noun (words.take k ++ [(unnumbered (words.getD k "")).1])

/-- Two items are the same but for a capital that opens a sentence, and `an` is `a`. -/
def same : Item → Item → Bool
  | .w s, .w t => s.toLower == t.toLower || (["a", "an"].contains s.toLower && ["a", "an"].contains t.toLower)
  | i, j => i == j

/-- An object type's name with a number after it. -/
def numbered (k : String) (is : List Item) : List Item :=
  match is.reverse with
  | .w s :: before => (.w (s ++ k) :: before).reverse
  | _ => is

/-- What a part stands for, once it does. A letter with a number of its own, where only the letter without it stands for
something, is that object type with the number: one of two instances, which the sentence did not name apart. -/
def meant (θ : Meant) : Part → List Item
  | .said i => [i]
  | .noun a k =>
    match θ.lookup (a ++ k) with
    | some is => is
    | none => ((θ.lookup a).map (numbered k)).getD [.w (a ++ k)]
  | .text r => (θ.lookup r).getD [.w r]
  | .any p => (θ.lookup p).getD [.w p]

/-- A form with what its letters stand for. -/
def said (θ : Meant) (form : List Part) : List Item := form.flatMap (meant θ)

/-- What the letters stand for where a letter stands for these items, or none where it can't. A letter with a number
names the same object type as the letter without it, and two numbers two instances. -/
def standsFor (noun : Words → Bool) (θ : Meant) (p : Part) (is : List Item) : Option Meant :=
  let keep := fun (l : String) => match θ.lookup l with
    | some js => if is.length == js.length && (is.zip js).all fun (i, j) => same i j then some θ else none
    | none => some ((l, is) :: θ)
  match p with
  | .said i => if is == [i] then some θ else none
  | .noun a "" => if (named noun is).isSome then keep a else none
  | .noun a k => do
    let (n, _) ← named noun is
    if ((θ.lookup a).map (· == n)).getD true && !(θ.any fun (l, js) => l != a ++ k && l != a && l.startsWith a && js == is)
    then
      let θ ← keep (a ++ k)
      some (if (θ.lookup a).isSome then θ else (a, n) :: θ)
    else none
  | .text r => if is.all fun | .w _ => true | _ => false then keep r else none
  | .any l =>
    if (l == "U" || is.all fun | .p ';' => false | _ => true) && !(l == "X" && opensWithOne noun is) then keep l else none

/-- Whether a form can go on where a sentence does: with the item it says next. -/
def goesOn : List Part → List Item → Bool
  | [], js => js.isEmpty
  | .said i :: _, j :: _ => same i j
  | _ :: _, [] => false
  | _, _ => true

/-- Every way the letters of a form stand for the items of a sentence. -/
def ways (noun : Words → Bool) : List Part → List Item → Meant → List Meant
  | [], [], θ => [θ]
  | [], _ :: _, _ => []
  | .said i :: ps, j :: js, θ => if same i j then ways noun ps js θ else []
  | .said _ :: _, [], _ => []
  | p :: ps, is, θ => (List.range is.length).flatMap fun k =>
    if goesOn ps (is.drop (k + 1)) then
      match standsFor noun θ p (is.take (k + 1)) with
      | some θ => ways noun ps (is.drop (k + 1)) θ
      | none => []
    else []

/-- Whether a sentence says the items a form says, in their order. -/
def mayFit : List Part → List Item → Bool
  | [], _ => true
  | .said i :: ps, js => match js.dropWhile (!same i ·) with
    | _ :: rest => mayFit ps rest
    | [] => false
  | _ :: ps, js => mayFit ps js

/-- The ways a sentence fits a form: with what stands for its letters, the form is the sentence. -/
def fits (noun : Words → Bool) (form : List Part) (s : List Item) : List Meant :=
  if mayFit form s then
    (ways noun form s []).filter fun θ => (said θ form).length == s.length &&
      ((said θ form).zip s).all fun (i, j) => same i j
  else []

/-- A form, and the forms it is read as; and the derivation mark that a sentence must be said with to be in it, where the
form is. -/
structure Reads where
  form : List Part
  as : List (List Part)
  mark : String := ""
deriving Repr

/-- What a sentence says by one form it may fit: what the forms that one is read as say with the same words, each by a
reader of sentences, where every way it fits says that. -/
def readBy {α : Type} [BEq α] (noun : Words → Bool) (read : List Item → Option (List α)) (s : List Item) (w : Reads) :
    Option (List α) :=
  match (fits noun w.form s).filterMap fun θ => (w.as.mapM fun f => read (said θ f)).map List.flatten with
  | os :: rest => if rest.all (· == os) then some os else none
  | [] => none

/-- What a sentence in other words says: what the first form that gives it says (readBy). -/
def asRead {α : Type} [BEq α] (noun : Words → Bool) (rows : List Reads) (read : List Item → Option (List α))
    (s : List Item) : Option (List α) := rows.findSome? (readBy noun read s)

/-- A sentence that fits a form is the form with what stands for its letters. -/
theorem fits_said {noun : Words → Bool} {form : List Part} {s : List Item} {θ : Meant} (h : θ ∈ fits noun form s) :
    (said θ form).length = s.length ∧ ∀ p ∈ (said θ form).zip s, same p.1 p.2 = true := by
  unfold fits at h
  split at h
  · have h := (List.mem_filter.mp h).2
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    exact h
  · cases h

/-- What a sentence in other words is read as: for a form it fits, what the forms that one is read as say with the same
words, and every other way to fit that form says the same. -/
theorem asRead_spec {α : Type} [BEq α] [LawfulBEq α] {noun : Words → Bool} {rows : List Reads}
    {read : List Item → Option (List α)} {s : List Item} {os : List α} (h : asRead noun rows read s = some os) :
    ∃ w ∈ rows, (∃ θ ∈ fits noun w.form s, (w.as.mapM fun f => read (said θ f)).map List.flatten = some os) ∧
      ∀ θ ∈ fits noun w.form s, ∀ os', (w.as.mapM fun f => read (said θ f)).map List.flatten = some os' → os' = os := by
  obtain ⟨w, hw, h⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨w, hw, ?_⟩
  unfold readBy at h
  have mem : ∀ o, o ∈ (fits noun w.form s).filterMap (fun θ => (w.as.mapM fun f => read (said θ f)).map List.flatten) ↔
      ∃ θ ∈ fits noun w.form s, (w.as.mapM fun f => read (said θ f)).map List.flatten = some o :=
    fun o => List.mem_filterMap
  revert h mem
  generalize (fits noun w.form s).filterMap (fun θ => (w.as.mapM fun f => read (said θ f)).map List.flatten) = l
  intro h mem
  match l, h, mem with
  | [], h, _ => cases h
  | o :: rest, h, mem =>
    dsimp only at h
    split at h
    · rename_i ha
      obtain rfl := Option.some.inj h
      refine ⟨(mem o).mp List.mem_cons_self, fun θ hθ os' ho => ?_⟩
      rcases List.mem_cons.mp ((mem os').mpr ⟨θ, hθ, ho⟩) with rfl | hr
      · rfl
      · exact beq_iff_eq.mp (List.all_eq_true.mp ha _ hr)
    · cases h

/-! ### Under a modality

A form is stated for a constraint that nothing breaks. An obligation says `it is obligatory that` before it, and a form
that says `it is impossible that` says `it is forbidden that` in its place. -/

def obligatory : List Item := ["it", "is", "obligatory", "that"].map .w
def impossible : List Item := ["it", "is", "impossible", "that"].map .w
def forbidden : List Item := ["it", "is", "forbidden", "that"].map .w

/-- What follows items at the start of others, where they are said there. -/
def after : List Item → List Item → Option (List Item)
  | [], js => some js
  | i :: is, j :: js => if same i j then after is js else none
  | _ :: _, [] => none

/-- Items with b in place of each a said among them. -/
def replaced (a b : List Item) : Nat → List Item → List Item
  | 0, js => js
  | _, [] => []
  | n + 1, j :: js => match after a (j :: js) with
    | some rest => b ++ replaced a b n rest
    | none => j :: replaced a b n js

/-- Whether items say others somewhere among them. -/
def says (a : List Item) : List Item → Bool
  | [] => a.isEmpty
  | j :: js => (after a (j :: js)).isSome || says a js

/-- A sentence as an obligation. -/
def obliged (s : List Item) : List Item :=
  if says impossible s then replaced impossible forbidden s.length s else obligatory ++ s

/-- What a sentence in other words says, under a modality or not. -/
def readAs {α : Type} [BEq α] (noun : Words → Bool) (rows : List Reads) (read : List Item → Option (List α))
    (s : List Item) : Option (List α) :=
  match after obligatory s with
  | some s => asRead noun rows (fun t => read (obliged t)) s
  | none =>
    if says forbidden s then asRead noun rows (fun t => read (obliged t)) (replaced forbidden impossible s.length s)
    else asRead noun rows read s

/-! ### The same objects, and more than one -/

/-- A role said "the same", "some", or "that" after the objects a sentence is over. -/
def shared (t : Term) : Bool := (t.q == .theSame || t.q == .that || t.q == .some) && t.val.isNone

/-- An atom with its i-th role said "at most one" and each other "that". -/
def atMostAt (i : Nat) (a : Atom) : Atom :=
  ⟨a.r, a.ts.mapIdx fun j _ => { q := if j = i then .quant .atMostOne else .that }⟩

/-- That the same objects are in facts with more than one other, as a sentence says it never happens: with at most one,
said after `For each` of the shared ones. None where the clause says any other thing of a role. -/
def once : Verbalization.Obj → Option Verbalization.Obj
  | .impossible d [a] =>
    match a.ts.findIdx? fun t => t.q == .moreThanOne && t.val.isNone with
    | some i =>
      if (a.ts.eraseIdx i).all shared && a.ts.length == a.r.mids.length + 1 then
        match ((Join.nounsOf a.r).eraseIdx i).reverse with
        | x :: xs =>
          let o := .forEach xs.reverse x (atMostAt i a)
          some (if d then .deontic .obligatory o else o)
        | [] => none
      else none
    | none => none
  | _ => none

theorem once_some {a : Atom} {o : Verbalization.Obj} (h : once (.impossible false [a]) = some o) :
    ∃ i xs x, i < a.ts.length ∧ a.ts.length = a.r.mids.length + 1 ∧ 2 ≤ a.ts.length ∧
      (a.ts[i]?.map (·.q) = some .moreThanOne) ∧ (∀ t ∈ a.ts.eraseIdx i, shared t = true) ∧
      o = .forEach xs x (atMostAt i a) := by
  simp only [once] at h
  split at h
  · rename_i i hi
    obtain ⟨hlt, hq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    split at h
    · rename_i hs
      rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hs
      split at h
      · rename_i x xs hx
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        refine ⟨i, xs.reverse, x, hlt, hs.2, ?_, ?_, hs.1, h.symm⟩
        · have hn : (Join.nounsOf a.r).length = a.r.mids.length + 1 := by simp [Join.nounsOf]
          have := congrArg List.length hx
          rw [List.length_reverse, List.length_eraseIdx_of_lt (by omega), List.length_cons] at this
          omega
        · rw [List.getElem?_eq_getElem hlt]
          rw [Bool.and_eq_true, beq_iff_eq] at hq
          simp [hq.1]
      · cases h
    · cases h
  · cases h

private theorem filter_one {n i : Nat} (h : i < n) (p : Nat → Bool) (hp : ∀ j, j < n → (p j = true ↔ j = i)) :
    (List.range n).filter p = [i] := by
  have e : (List.range n).filter p = (List.range n).filter (· == i) :=
    List.filter_congr fun j hj => by
      rw [Bool.eq_iff_iff, hp j (List.mem_range.mp hj), beq_iff_eq]
  rw [e, List.filter_beq, List.nodup_range.count]
  simp [h]

/-- What such a sentence gives, where its clause names a fact type in its own order of roles: the uniqueness over all
its roles but the one said "more than one". -/
theorem once_gives {objs : List Verbalization.Obj} {a : Atom} {o : Verbalization.Obj} {k : String}
    (h : once (.impossible false [a]) = some o) (hr : Join.resolve objs a.r = some (k, none)) :
    ∃ i, a.ts[i]?.map (·.q) = some .moreThanOne ∧ ucOf objs o = [(k, butOne a.ts.length i)] := by
  obtain ⟨i, xs, x, hlt, hlen, h2, hq, -, rfl⟩ := once_some h
  refine ⟨i, hq, ?_⟩
  have hts : (atMostAt i a).ts.length = a.ts.length := by simp [atMostAt]
  have hat : ∀ j, j < a.ts.length → (atMostAt i a).ts[j]?.map (·.q) =
      some (if j = i then .quant .atMostOne else .that) := by
    intro j hj
    simp only [atMostAt, List.getElem?_mapIdx, List.getElem?_eq_getElem hj, Option.map_some]
  simp only [ucOf]
  by_cases hb : a.ts.length = 2
  · obtain ⟨m, hm⟩ : ∃ m, a.r.mids = [m] := List.length_eq_one_iff.mp (by omega)
    obtain ⟨t0, t1, ht⟩ : ∃ t0 t1, a.ts = [t0, t1] := by
      match a.ts, hb with
      | [t0, t1], _ => exact ⟨t0, t1, rfl⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp [spanOf, atMostAt, ht, hm, uniqB, uniqQ, roleAt, hr, butOne, List.range_succ]
  · have hs : spanOf (atMostAt i a) = none := by
      unfold spanOf
      split
      · rename_i t0 t1 h0 _
        rw [h0] at hts
        simp at hts
        omega
      · rfl
    have hf : freeOf (atMostAt i a) = some (i, .quant .atMostOne) := by
      unfold freeOf
      rw [ite_eq_left (show 2 ≤ (atMostAt i a).r.mids.length by simp only [atMostAt]; omega), hts,
        filter_one hlt _ fun j hj => by
          rw [hat j hj]
          by_cases e : j = i <;> simp [e]]
      have := hat i hlt
      simp only [ite_true] at this
      simpa using this
    rw [hs, hf]
    simp [uniqB, uniqQ, roleAt, atMostAt, hr, hlen]

/-- That no two facts that agree at the roles js differ is the uniqueness over them (ConstraintMeaning.unique). -/
theorem once_unique (P : List Fact) (k : String) (js : List Nat) :
    (¬ ∃ a b, (k, a) ∈ P ∧ (k, b) ∈ P ∧ (∀ i ∈ js, ∃ v, a[i]? = some v ∧ b[i]? = some v) ∧ a ≠ b) ↔
      ConstraintMeaning.unique P k js :=
  ⟨fun h a b ha hb hs => Classical.byContradiction fun hn => h ⟨a, b, ha, hb, hs, hn⟩,
    fun h ⟨a, b, ha, hb, hs, hn⟩ => hn (h a b ha hb hs)⟩

/-! ### Which of its subtypes something is -/

/-- What a clause says of the object it is over where it says no other: `that Pet is some Cat` and `that Pet is a Cat`
say the same, and so do `that Account is open` and that. -/
def saidOf (a : Atom) : Option Words :=
  match a.r, a.ts with
  | ⟨_, [(["is"], [], n)], []⟩, [_, t] =>
    if (t.q == .some || t.q == .quant .some) && t.sub.isNone && t.val.isNone then some ("is" :: "a" :: n) else none
  | ⟨_, [], t⟩, [_] => some t
  | _, _ => none

/-- A choice whose clauses say which subtypes of its noun its object is, each said "some": the choice over what they say
(saidOf). `Each Pet is some Cat or is some Dog` says that at least one of them holds. -/
def kinds : Verbalization.Obj → Option Verbalization.Obj
  | .deontic d o => (kinds o).map (.deontic d ·)
  | .choiceOf h [] x as => if as.all (·.r.head == x) then (as.mapM saidOf).map (.choice h x ·) else none
  | .disj _ x as =>
    if as.all (·.r.head == x) && 2 ≤ as.length && as.any (·.ts.length == 2) then
      (as.mapM saidOf).map (.choice .atLeastOne x ·)
    else none
  | _ => none

/-- What a sentence about mutually exclusive subtypes says of each instance of their supertype: that it is at most one
of them. -/
def exclusion : Verbalization.Obj → Option Verbalization.Obj
  | .exclusiveSubtypes subs sup => some (.choice .atMostOne sup (subs.map fun s => "is" :: "a" :: s))
  | _ => none

/-- A sentence's object as the constraint it is: a uniqueness said of the same objects (once), and a choice of subtypes
said "some" (kinds). -/
def plain (o : Verbalization.Obj) : Verbalization.Obj := (once o).getD ((kinds o).getD o)

end Core.Wording
