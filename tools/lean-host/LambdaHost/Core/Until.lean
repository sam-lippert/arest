import LambdaHost.Core.Bounds
import LambdaHost.Core.Delta
/-!
WHAT MAY BECOME OF A VALUE WHEN IT CHANGES. A static constraint is asked of each state alone. A dynamic one is asked of
a state and the one before it: no salary goes down, and a child becomes an adult and not the other way round. Balsters
and Halpin say such a rule of the update of a single-valued role by its old and its new value, and give it its meaning
as a static rule over a log of the changes ("Formal Semantics of Dynamic Rules in ORM", 2008, section 3):

    For each Employee, new salary >= old salary.

The part of that log which this needs is the last change: what it took away. So the rule is read as a prohibition of two
facts of one thing, that some Employee has some Salary, and has a Salary that is not equal to it and less (asks). The
first fact is the old one and the second is the new one. In one state no two such facts are found, since the role is
single-valued (static_none): the rule says nothing of a state. It is asked of a change instead, with the first fact among
those the change takes away and the second among those that hold after it, and finds nothing exactly where each new value
stands so to the one it takes the place of (mem_asked). A fact that is only added has no old value and one that is only
taken away has no new one, so neither breaks the rule.
-/
namespace Core.Until
open Verbalization (Words BReading Term)
open Wording (Item)
open Counts (after)

/-- The values at the role i of a fact type of two roles and at the other one. -/
def pair {α : Type} (i : Nat) (x y : α) : List α := if i = 0 then [x, y] else [y, x]

/-- What an update of the role beside i of the fact type k is asked: that the new value, variable 2, does not stand so to
the old one, was, of the thing that is variable 0. -/
def updateTest (name k : String) (i : Nat) (was : Join.Arg) (out : List Join.Arg) (cs : List Join.Comp) : Join.JRule :=
  { head := name, out, legs := [{ ft := k, args := pair i (.var 0) was }, { ft := k, args := pair i (.var 0) (.var 2) }]
    cmps := cs }

/-- The leg of a rule that is asked of what a change takes away, and the rule from it. -/
def asked (q : Join.JRule) : Option (Join.Leg × Join.JRule) := (saidOf q).head?.map fun l => (l, fromLeg q l)

/-- Whether a rule is of two facts of one fact type that agree at a role by which a uniqueness constraint identifies
them. -/
def single (ucs : List (String × List Nat)) (q : Join.JRule) : Bool :=
  match q.legs with
  | [a, b] => a.ft == b.ft && [0, 1].any fun i => a.args[i]? == b.args[i]? && a.args[i]?.isSome && ucs.contains (a.ft, [i])
  | _ => false

private theorem ev_pair (σ : Nat → String) (i : Nat) (x y : Join.Arg) :
    (pair i x y).map (Join.ev σ) = pair i (Join.ev σ x) (Join.ev σ y) := by
  unfold pair; split <;> rfl

private theorem compareVal_self (x : String) : Join.compareVal x x = .eq := by
  unfold Join.compareVal
  split
  · rename_i h h'
    rw [h] at h'
    cases h'
    exact Std.ReflCmp.compare_self
  · exact Std.ReflCmp.compare_self

/-- **In a state whose role is single-valued the rule finds nothing.** -/
theorem static_none {P : List Fact} {name k : String} {i : Nat} {was : Join.Arg} {cs : List Join.Comp}
    {out : List Join.Arg} (one : ∀ a x y, (k, pair i a x) ∈ P → (k, pair i a y) ∈ P → x = y)
    (new : (⟨.ne, .var 2, was⟩ : Join.Comp) ∈ cs) (f : Fact) : f ∉ Join.derive P (updateTest name k i was out cs) := by
  intro hf
  have safe := safe_of_derive (said := (updateTest name k i was out cs).legs) (denied := []) (by simp)
    (by simp [updateTest]) (by simp) hf
  obtain ⟨σ, hl, -, hc, -⟩ := (mem_derive_saidFirst (said := (updateTest name k i was out cs).legs) (denied := [])
    ⟨by simp, by simp [updateTest], by simp, safe⟩ f).mp hf
  have h1 := hl _ (List.mem_cons_self ..)
  have h2 := hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [ev_pair] at h1 h2
  have h3 := hc _ new
  rw [one _ _ _ h1 h2] at h3
  simp [Join.holds, Join.ev, compareVal_self] at h3

/-- **Asked of a change, it finds each old value with the new one that takes its place and stands so to it**: D the facts
taken away, and Q those that hold after it. -/
theorem mem_asked {Q D : List Fact} {name k : String} {i : Nat} {was : Join.Arg} {cs : List Join.Comp}
    {out : List Join.Arg} (safe : Join.Safe (updateTest name k i was out cs)) {l : Join.Leg} {r : Join.JRule}
    (h : asked (updateTest name k i was out cs) = some (l, r)) (f : Fact) :
    f ∈ Join.deriveFrom Q D r ↔ ∃ σ : Nat → String, (k, pair i (σ 0) (Join.ev σ was)) ∈ D ∧
      (k, pair i (σ 0) (σ 2)) ∈ Q ∧ (∀ c ∈ cs, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (name, out.map (Join.ev σ)) := by
  have said_ : saidOf (updateTest name k i was out cs) = (updateTest name k i was out cs).legs := by
    simp [saidOf, updateTest]
  have none_ : negLegs (updateTest name k i was out cs) = [] := by simp [negLegs, updateTest]
  cases h
  have hs : Join.Safe { updateTest name k i was out cs with legs := saidOf (updateTest name k i was out cs) } := by
    rw [said_]; exact safe
  have first := fromLeg_saidFirst (r := updateTest name k i was out cs)
    (l := { ft := k, args := pair i (.var 0) was }) (by rw [said_]; exact List.mem_cons_self ..) hs
  rw [said_, none_] at first
  simp only [updateTest, List.erase_cons_head, List.perm_singleton.mp (joinOrder_perm _ _ _)] at first
  obtain ⟨hlg, hp, hn, -⟩ := id first
  constructor
  · intro hf
    obtain ⟨σ, h1, h2, -, h3, he⟩ := deriveFrom_sound hlg hp hn hf
    refine ⟨σ, ?_, ?_, h3, he⟩
    · rw [ev_pair] at h1; exact h1
    · have h2 := h2 _ (List.mem_cons_self ..)
      rw [ev_pair] at h2; exact h2
  · rintro ⟨σ, h1, h2, h3, rfl⟩
    refine deriveFrom_complete first (σ := σ) ?_ ?_ (by simp) h3
    · rw [ev_pair]; exact h1
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      rw [ev_pair]; exact h2

/-! ### As the two authors say them -/

/-- A name as it is said in one word: `ageStatus` of Age Status. -/
def oneWord (ws : Words) : String := (String.join ws).toLower

/-- What an update is asked, as a sentence: the thing at the role i of the fact type r has the old value at its other
role, one that is said (was) or any, and a new one that is not equal to it. These comparisons hold of the new one, or
where it is said so of the old one, each with a value or, where none is said, with the old one. -/
def asks (duty : Bool) (r : BReading) (i : Nat) (was : Option String) (cs : List (Bool × Join.Op × Option String)) :
    Verbalization.Obj :=
  let n := Join.nounAt r (1 - i)
  let new : Term := { q := .that, sub := some 2 }
  let old : Term := match was with
    | some v => { val := some v }
    | none => { q := .that, sub := some 1 }
  let says := fun (op : Join.Op) (s t : Term) => (⟨⟨n, [(Bounds.says op, [], n)], []⟩, [s, t]⟩ : Verbalization.Atom)
  .impossible duty (⟨r, pair i { q := .some } { old with q := .some }⟩ ::
    ⟨r, pair i { q := .that } { q := .some, sub := some 2 }⟩ :: says .ne new old ::
    cs.map fun (ofOld, op, v) => says op (if ofOld then old else new) (match v with | some v => { val := some v } | none => old))

/-- Whether a sentence is said of the old and the new value of a role. -/
def spoken (is : List Item) : Bool :=
  let is := (after ["it", "is", "obligatory", "that"] is).getD is
  (after ["for", "each"] is).any fun rest =>
    let rest := (rest.dropWhile (· != .p ',')).drop 1
    (after ["new"] rest).isSome || (after ["in", "case", "old"] rest).isSome

/-- What stands before a comparison among words, its operator, and what follows it. -/
def compared (ws : Words) : Option (Words × Join.Op × Words) :=
  (List.range ws.length).findSome? fun i => ((List.range 7).reverse).findSome? fun n =>
    if n != 0 && i + n ≤ ws.length then (Join.cmpVerb ((ws.drop i).take n)).map fun op => (ws.take i, op, ws.drop (i + n))
    else none

/-- Values in brackets, a comma between each two, and what follows them. A bracket and a comma may stand in a word, as
the lexer cuts no word at them. -/
def bracketed (is : List Item) : Option (List String × List Item) :=
  let opens : Item → Bool := (· == .w "(")
  let closes : Item → Bool := (· == .w ")")
  match is with
  | b :: is => if !opens b then none else
    let inside := is.takeWhile (!closes ·)
    let vs := inside.filterMap fun | .lit v => some v | _ => none
    if vs.isEmpty || !inside.all (fun | .lit _ => true | i => i == .p ',') then none else
    match is.drop inside.length with
    | _ :: rest => some (vs, rest)
    | [] => none
  | [] => none

/-- The values after `=`, or after `in` in brackets, and what follows them. -/
def oneOf : List Item → Option (List String × List Item)
  | .w "=" :: .lit v :: rest => some ([v], rest)
  | .w "in" :: rest => bracketed rest
  | _ => none

/-- The cases of a role called name: each old value with the new ones it may give way to, up to `end cases`. -/
def cases (name : String) : Nat → List Item → Option (List (String × List String))
  | _, [.w "end", .w "cases"] => some []
  | n + 1, .lit v :: .p ':' :: .w "new" :: rest => do
    let before := rest.takeWhile fun i => i != .w "=" && i != .w "in"
    if oneWord (before.filterMap fun | .w s => some s | _ => none) != name then none else
    let (vs, rest) ← oneOf (rest.drop before.length)
    return (v, vs) :: (← cases name n rest)
  | _, _ => none

/-- A dynamic rule of a single-valued role, `For each A, new r >= old r` or `For each A, in case old r = 'a': new r = 'b'
end cases`, whose cases are all the changes there may be, or an obligation of one, as the sentences it is read as: of the fact type of two roles, one of them played by
A, whose other player r names in one word. -/
def said (type : List Item → Option Words) (plays : Words → List (BReading × Nat)) (is : List Item) :
    Option (List Verbalization.Obj) := do
  let duty := after ["it", "is", "obligatory", "that"] is
  let rest ← after ["for", "each"] (duty.getD is)
  let who := rest.takeWhile (· != .p ',')
  let n ← type who
  let rest := rest.drop (who.length + 1)
  let role := fun (name : String) => match (plays n).filter fun (r, i) =>
      r.mids.length = 1 && oneWord (Join.nounAt r (1 - i)) == name with
    | [x] => some x
    | _ => none
  match after ["new"] rest with
  | some rest =>
    let ws ← rest.mapM fun | .w s => some s | _ => none
    let (new, op, old) ← compared ws
    if old.head? != some "old" || oneWord old.tail != oneWord new then none else
    let (r, i) ← role (oneWord new)
    return [asks duty.isSome r i none [(false, op.not, none)]]
  | none =>
    let rest ← after ["in", "case", "old"] rest
    let before := rest.takeWhile (· != .w "=")
    let name := oneWord (before.filterMap fun | .w s => some s | _ => none)
    let (r, i) ← role name
    let cs ← cases name rest.length (rest.drop (before.length + 1))
    if cs.isEmpty then none else
    -- the cases are all the changes there may be, so a value that has none stays
    return cs.map (fun (v, vs) => asks duty.isSome r i (some v) (vs.map fun w => (false, .ne, some w))) ++
      [asks duty.isSome r i none (cs.map fun (v, _) => (true, .ne, some v))]

/-- A comparison of two single-valued roles of one object type, `For each Project, existing endDate >= startDate`, or an
obligation of one, as the sentence it is read as: that no instance has two values that do not stand so to each other.
"Existing" says that it holds of the facts there are, where "new" and "old" say what may become of one. -/
def existing (type : List Item → Option Words) (plays : Words → List (BReading × Nat)) (is : List Item) :
    Option (List Verbalization.Obj) := do
  let duty := after ["it", "is", "obligatory", "that"] is
  let rest ← after ["for", "each"] (duty.getD is)
  let who := rest.takeWhile (· != .p ',')
  let n ← type who
  let rest ← after ["existing"] (rest.drop (who.length + 1))
  let ws ← rest.mapM fun | .w s => some s | _ => none
  let (one, op, other) ← compared ws
  let role := fun (ws : Words) => match (plays n).filter fun (r, i) =>
      r.mids.length = 1 && oneWord (Join.nounAt r (1 - i)) == oneWord ws with
    | [x] => some x
    | _ => none
  let (r, i) ← role one
  let (s, j) ← role (if other.head? == some "existing" then other.tail else other)
  let (a, b) := (Join.nounAt r (1 - i), Join.nounAt s (1 - j))
  let sub := fun (k : Nat) => if a == b then some k else none
  return [.impossible duty.isSome [⟨r, pair i { q := .some } { q := .some, sub := sub 1 }⟩,
    ⟨s, pair j { q := .that } { q := .some, sub := sub 2 }⟩,
    ⟨⟨a, [(Bounds.says op.not, [], b)], []⟩, [{ q := .that, sub := sub 1 }, { q := .that, sub := sub 2 }]⟩]]

section
private def starts : BReading := ⟨["Project"], [(["has"], [], ["Start", "Date"])], []⟩
private def ends : BReading := ⟨["Project"], [(["has"], [], ["End", "Date"])], []⟩
private def salary : BReading := ⟨["Employee"], [(["has"], [], ["Salary"])], []⟩
private def status : BReading := ⟨["Citizen"], [(["has"], [], ["Age", "Status"])], []⟩
private def nouns : List Item → Option Words
  | [.w s] => some [s]
  | _ => none
private def plays (n : Words) : List (BReading × Nat) := [(salary, 0), (status, 0)].filter fun x => x.1.head == n
private def items (s : String) : List Item := (s.splitOn " ").map fun w =>
  if w == "," then .p ',' else if w == ":" then .p ':' else
  if w.startsWith "'" then .lit ((w.drop 1).dropEnd 1).toString else .w w

#guard ((said nouns plays (items "For each Employee , new salary >= old salary")).map (·.map Verbalization.verbalize)) ==
  some [Verbalization.verbalize (asks false salary 0 none [(false, .lt, none)])]
#guard ((said nouns plays (items
  "For each Citizen , in case old ageStatus = 'child' : new ageStatus in ( 'adult' , 'old' ) end cases")).map (·.length)) == some 2
#guard (said nouns plays (items "For each Employee , new age >= old age")).isNone
#guard (said nouns plays (items "For each Employee , new salary >= old age")).isNone
#guard ((existing nouns (fun _ => [(starts, 0), (ends, 0)]) (items "For each Project , existing endDate >= startDate")).map
    (·.map fun o => Join.sentenceText (Verbalization.verbalize o))) ==
  some ["It is impossible that some Project has some End Date and that Project has some Start Date and that End Date is less than that Start Date."]
#guard !spoken (items "For each Project , existing endDate >= startDate")
#guard spoken (items "It is obligatory that for each Employee , new salary >= old salary")
#guard !spoken (items "For each Employee , that Employee has some Salary")
end

end Core.Until
