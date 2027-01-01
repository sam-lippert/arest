import LambdaHost.Core.Join
import LambdaHost.Core.Fn
import LambdaHost.Algebra
/-!
A FACT THAT IS A THING. `Teaching objectifies "Academic teaches Subject"` makes each such fact a Teaching, named by the
values of its roles joined with a dot, 715.CS100, and relates it to the player of each role by a link fact type
(AREST, Foundation; Halpin, "Objectification and Atomicity"):

  Teaching involves Academic / Academic is involved in Teaching. *
  Each Teaching involves exactly one Academic.
  * Teaching involves Academic iff that Academic teaches some Subject and that Teaching names that Academic and that
    Subject.

The constraint says both what a Teaching is and that its name is its own: whatever else is said of a Teaching has to be
said of one that involves an Academic, which is one of the facts, and two facts of one name would involve two. The
sentences are added to those of the readings (linkObjs), so that a link is a derived fact type like another: checked,
asked for and shown in the same way.

"names" is no fact type. It would say of a Teaching what each link says alone, with a key of one role out of three, and
by the note's own rule that is no elementary fact. It is a function of the values, which the rule applies (namesFn).
-/
namespace Core.Nested
open Mu Algebra Verbalization Compare

/-! ## The name of a fact -/

/-- Between each two of the forms fs, the constant dot. -/
def dotted : List Form → List Form
  | [] => []
  | [f] => [f]
  | f :: g :: fs => f :: .const (.a ".") :: dotted (g :: fs)

/-- The name of a fact of n values: the values joined with a dot. -/
def nameForm (n : Nat) : Form := .comp (.prim "text:join") (listF (dotted ((List.range n).map fun i => .sel (i + 1))))

/-- Between each two of the texts, a dot. -/
def dots : List String → List String
  | [] => []
  | [s] => [s]
  | s :: t :: ss => s :: "." :: dots (t :: ss)

theorem join_dots : ∀ ss : List String, String.join (dots ss) = ".".intercalate ss
  | [] => rfl
  | [s] => rfl
  | s :: t :: ss => by
    have := join_dots (t :: ss)
    apply String.toList_injective
    have h := congrArg String.toList this
    simp only [dots, String.toList_join, String.toList_intercalate, List.map_cons] at h ⊢
    simp [h, List.intercalate, List.intersperse]

theorem intercalate_nil {α : Type} : ∀ l : List (List α), List.intercalate [] l = l.flatten
  | [] => rfl
  | [a] => by simp [List.intercalate, List.intersperse]
  | a :: b :: l => by
    have := intercalate_nil (b :: l)
    simp only [List.intercalate] at this ⊢
    simp [List.intersperse, this]

theorem mapM_texts (g : V → Except String String) (hg : ∀ s, g (V.s s) = pure s) :
    ∀ l : List String, List.mapM (g ∘ V.s) l = pure l
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, hg, mapM_texts g hg l]

theorem toVL_texts : ∀ ts : List String, Obj.toVL (ts.map .a) = ts.map V.s
  | [] => rfl
  | t :: ts => by simp [Obj.toVL, Obj.toV, toVL_texts ts]

/-- A sequence of texts as the mu's value. -/
theorem toV_texts (ts : List String) : (Obj.q (ts.map .a)).toV = .q (ts.map V.s).toArray := by
  rw [Obj.toV, toVL_texts]

set_option maxRecDepth 8000 in
theorem core_free : ∀ k ∈ ["implode", "COMP", "COND", "ALPHA", "apply", "id", "tl", "distr"], coreTable[k]? = none := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

set_option maxRecDepth 8000 in
theorem core_cons : coreTable["CONS"]? = some consBody := by
  simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl

set_option maxRecDepth 8000 in
theorem core_const : coreTable["CONST"]? = some constBody := by
  simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl

set_option maxRecDepth 8000 in
theorem core_join : coreTable["text:join"]? = some L.«text:join» := by
  simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl

section
variable (reg : Reg)

/-- Construction at a fuel (Algebra.Den_cons). -/
theorem den_cons (n : Nat) (fs : List V) (x : V) :
    den coreTable reg (n + 5) (form "CONS" fs) x =
      (fs.mapM fun f => den coreTable reg n f x).map fun l => V.q l.toArray := by
  rw [den_meta _ _ (contains_of_some core_cons), den_def _ _ core_cons]
  show den coreTable reg (n + 3) (form "COMP" [form "ALPHA" [.s "apply"], .s "tl", .s "distr"]) _ = _
  rw [den_comp _ _ (core_free _ (by simp))]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [den_prim _ _ (core_free _ (by simp)) (by decide)]
  simp [primOr, Mu.prim, seq, pair, form]
  rw [den_prim _ _ (core_free _ (by simp)) (by decide)]
  simp [primOr, Mu.prim, seq]
  rw [den_alpha _ _ (core_free _ (by simp))]
  rw [List.take_of_length_le (by simp), mapM_map, mapM_congr fs fun f _ => den_apply _ _ (core_free _ (by simp)) f x]

/-- A constant at a fuel (Algebra.Den_const). -/
theorem den_const (n : Nat) (c x : V) : den coreTable reg (n + 4) (form "CONST" [c]) x = some c := by
  rw [den_meta _ _ (contains_of_some core_const), den_def _ _ core_const]
  show den coreTable reg (n + 2) (form "COMP" [.n 2, .n 1]) _ = _
  rw [den_comp _ _ (core_free _ (by simp))]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [den_sel]
  simp [select]
  rw [den_sel]
  simp [select]

end

/-- text:join answers its texts joined, as the mu runs its definition. -/
theorem given_join (ts : List String) :
    givenPrim "text:join" (.q (ts.map .a)) = some (.a (String.join ts)) := by
  have run : den coreTable (fun _ => none) givenFuel (.s "text:join") (.q (ts.map V.s).toArray) =
      some (.s (String.join ts)) := by
    refine den_le (n := 11) _ _ (by decide) ?_
    rw [den_def _ _ core_join, show L.«text:join» = form "COMP" [.s "implode", form "CONS" [form "CONST" [.s ""], .s "id"]] from rfl,
      den_comp _ _ (core_free _ (by simp))]
    simp only [compL, Option.bind_eq_bind, Option.bind_some]
    rw [den_cons]
    simp only [List.mapM_cons, List.mapM_nil, den_const _ 0]
    rw [den_prim _ _ (core_free "id" (by simp)) (by decide)]
    have hid : (primOr (fun _ => none) "id" (V.q (ts.map V.s).toArray)).toOption = some (V.q (ts.map V.s).toArray) := rfl
    simp only [hid, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rw [den_prim _ _ (core_free "implode" (by simp)) (by decide)]
    simp [primOr, Mu.prim, pair, seq, Array.mapM_eq_mapM_toList]
    rw [mapM_texts _ (fun _ => rfl)]
    show some (V.s ("".intercalate ts)) = _
    rw [show "".intercalate ts = String.join ts from by
      apply String.toList_injective
      rw [String.toList_intercalate, String.toList_join]; exact intercalate_nil _]
  rw [givenPrim, toV_texts, show givenV "text:join" = .s "text:join" from rfl, run]
  rfl

theorem mapM_dotted (x : Obj) : ∀ (fs : List Form) (ss : List String),
    fs.map (evF · x) = ss.map (fun s => some (.a s)) → (dotted fs).mapM (evF · x) = some ((dots ss).map .a)
  | [], ss, h => by
    cases ss with
    | nil => rfl
    | cons _ _ => simp at h
  | [f], [], h => by simp at h
  | [f], [s], h => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    simp [dotted, dots, h]
  | [f], _ :: _ :: _, h => by simp at h
  | f :: g :: fs, [], h => by simp at h
  | f :: g :: fs, [_], h => by simp at h
  | f :: g :: fs, s :: t :: ss, h => by
    have h1 : evF f x = some (.a s) := by simpa using (List.cons.inj h).1
    have ih := mapM_dotted x (g :: fs) (t :: ss) (List.cons.inj h).2
    simp only [dotted, dots, List.mapM_cons, h1, evF_const, ih, List.map_cons]
    rfl

theorem prim_join (x : Obj) : Core.prim "text:join" x = givenPrim "text:join" x := by
  cases x <;> simp [Core.prim, givenNames]

/-- A fact's name is the values of its roles joined with a dot. -/
theorem evF_nameForm (vs : List String) : evF (nameForm vs.length) (row vs) = some (.a (".".intercalate vs)) := by
  have hs : ((List.range vs.length).map fun i => Form.sel (i + 1)).map (evF · (row vs)) =
      vs.map fun s => some (Obj.a s) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < vs.length := by simpa using h1
    simp [row, evF_sel, hi]
  rw [nameForm, evF_comp, evF_listF, mapM_dotted _ _ _ hs]
  simp only [Option.map_some, Option.bind_some, evF_prim]
  rw [prim_join, given_join, join_dots]

/-! ## The sentences an objectification abbreviates -/

/-- The players of a reading's roles, each with the adjectives its role binds. -/
def players (r : BReading) : List (Words × Words) := ([], r.head) :: r.mids.map (·.2)

def ordinals : List String := ["first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth"]

/-- What tells the role i of r from the others its player plays: the adjectives the role binds, and where another role
says the same player with the same, its place among those. -/
def telling (r : BReading) (i : Nat) : Words :=
  let ps := players r
  let me := ps.getD i ([], [])
  if ps.count me ≤ 1 then me.1 else
    let k := (ps.take i).count me
    me.1 ++ [ordinals.getD k (toString (k + 1))]

/-- The link fact type's reading, `Teaching involves Academic`, or `Parenthood involves first- Person` where a player
plays two roles. -/
def involves (n : Words) (r : BReading) (i : Nat) : BReading :=
  ⟨n, [(["involves"], telling r i, ((players r).getD i ([], [])).2)], []⟩

/-- Its reading from the player, `Academic is involved in Teaching`, or `Person is involved as first in Parenthood`. -/
def involvedIn (n : Words) (r : BReading) (i : Nat) : BReading :=
  let told := telling r i
  ⟨((players r).getD i ([], [])).2, [(["is", "involved"] ++ (if told.isEmpty then [] else "as" :: told) ++ ["in"], [], n)],
    []⟩

/-- A fact's reading as a name's: `Teaching names Academic and Subject`. -/
def names (n : Words) (r : BReading) : BReading :=
  ⟨n, (["names"], [], r.head) :: r.mids.map fun m => (["and"], [], m.2.2), []⟩

/-- The terms of r's roles, each subscripted where the players say a noun twice: "that" at the roles chosen, and "some"
at the others. -/
def terms (r : BReading) (that : Nat → Bool) : List Term :=
  let ns := (players r).map (·.2)
  ns.zipIdx.map fun (n, i) => { q := if that i then .that else .some, sub := if ns.count n ≤ 1 then none else some (i + 1) }

/-- The rule of the role i's link: the fact that the thing names is one of r's. -/
def linkRule (n : Words) (r : BReading) (i : Nat) : Verbalization.Obj :=
  .drule true ⟨involves n r i, [{}, { ((terms r fun _ => true).getD i {}) with q := .bare }]⟩
    [(false, ⟨r, terms r (· == i)⟩), (false, ⟨names n r, { q := .that } :: terms r fun _ => true⟩)]

/-- What an object type n that objectifies r says of the role i. -/
def linkOf (n : Words) (r : BReading) (i : Nat) : List Verbalization.Obj :=
  [.readings (involves n r i) [involvedIn n r i] true,
   .quantified .exactlyOne n ["involves"] (telling r i) ((players r).getD i ([], [])).2 [], linkRule n r i]

/-- The links of the objectifications nests, but for those the sentences declare themselves. -/
def linkObjs (nests : List (BReading × Words)) (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  let ds := declared objs
  nests.flatMap fun (r, n) => if (players r).any (·.2 == n) then [] else
    (List.range (players r).length).flatMap fun i => if ds.contains (involves n r i) then [] else linkOf n r i

theorem mem_linkObjs {nests : List (BReading × Words)} {objs : List Verbalization.Obj} {o : Verbalization.Obj} :
    o ∈ linkObjs nests objs ↔ ∃ r n i, (r, n) ∈ nests ∧ (∀ p ∈ players r, p.2 ≠ n) ∧ i < (players r).length ∧
      involves n r i ∉ declared objs ∧ o ∈ linkOf n r i := by
  simp only [linkObjs, List.mem_flatMap]
  constructor
  · rintro ⟨⟨r, n⟩, hm, h⟩
    split at h
    · cases h
    · rename_i hp
      obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
      split at h
      · cases h
      · rename_i hd
        exact ⟨r, n, i, hm, fun p hp' he => hp (List.any_eq_true.mpr ⟨p, hp', by simpa using he⟩), List.mem_range.mp hi,
          by simpa using hd, h⟩
  · rintro ⟨r, n, i, hm, hp, hi, hd, h⟩
    refine ⟨(r, n), hm, ?_⟩
    rw [ite_eq_right (by
      intro hc
      obtain ⟨p, hp', he⟩ := List.any_eq_true.mp hc
      exact hp p hp' (by simpa using he))]
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by rw [ite_eq_right (by simpa using hd)]; exact h⟩

set_option maxRecDepth 8000 in
theorem core_ntoa : coreTable["ntoa"]? = some L.«ntoa» ∧ coreTable["system:isnum"]? = some L.«system:isnum» ∧
    coreTable["system:numtext"]? = some L.«system:numtext» ∧ coreTable["not"]? = none ∧ coreTable["eq"]? = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

/-- system:numtext writes a number's numeral, within a depth of 13. -/
theorem den_numtext (n i : Nat) : den coreTable (fun _ => none) (n + 13) (.s "system:numtext") (.n i) = some (.s (toString i)) := by
  rw [den_def _ _ core_ntoa.2.2.1, show L.«system:numtext» = form "COMP" [.s "implode", form "CONS" [form "CONST" [.s ""], form "CONS" [.s "id"]]] from rfl,
    den_comp _ _ (core_free _ (by simp))]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [den_cons]
  simp only [List.mapM_cons, List.mapM_nil, den_const _ (n + 2), den_cons _ (n + 1)]
  rw [den_prim _ _ (core_free "id" (by simp)) (by decide)]
  have hid : (primOr (fun _ => none) "id" (V.n i)).toOption = some (V.n i) := rfl
  simp only [hid, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [den_prim _ _ (core_free "implode" (by simp)) (by decide)]
  simp [primOr, Mu.prim, pair, seq, Array.mapM_eq_mapM_toList]
  rfl

/-- And so does ntoa: what a count is written as. -/
theorem given_ntoa (i : Nat) : prim "ntoa" (.n i) = some (.a (toString i)) := by
  have run : den coreTable (fun _ => none) givenFuel (.s "ntoa") (.n i) = some (.s (toString i)) := by
    refine den_le (n := 24) _ _ (by decide) ?_
    rw [den_def _ _ core_ntoa.1, show L.«ntoa» = form "COND" [.s "system:isnum", .s "system:numtext", form "COMP" [.n 1, form "CONST" [.q #[]]]] from rfl,
      den_cond _ _ (core_free _ (by simp)), den_def _ _ core_ntoa.2.1,
      show L.«system:isnum» = form "COMP" [.s "not", form "COMP" [.s "eq", form "CONS" [.s "id",
        form "COMP" [.s "implode", form "CONS" [form "CONST" [.s ""], form "CONS" [.s "id"]]]]]] from rfl]
    have text : den coreTable (fun _ => none) 14 (form "COMP" [.s "implode", form "CONS" [form "CONST" [.s ""], form "CONS" [.s "id"]]]) (.n i) = some (.s (toString i)) := by
      have := den_numtext 2 i
      rwa [den_def _ _ core_ntoa.2.2.1] at this
    have test : den coreTable (fun _ => none) 21 (form "COMP" [.s "not", form "COMP" [.s "eq", form "CONS" [.s "id",
        form "COMP" [.s "implode", form "CONS" [form "CONST" [.s ""], form "CONS" [.s "id"]]]]]]) (.n i) = some Mu.T := by
      rw [den_comp _ _ (core_free _ (by simp))]
      simp only [compL, Option.bind_eq_bind, Option.bind_some]
      rw [den_comp _ _ (core_free _ (by simp))]
      simp only [compL, Option.bind_eq_bind, Option.bind_some]
      rw [den_cons _ 14]
      simp only [List.mapM_cons, List.mapM_nil]
      rw [text, den_prim _ _ (core_free "id" (by simp)) (by decide)]
      have hid : (primOr (fun _ => none) "id" (V.n i)).toOption = some (V.n i) := rfl
      simp only [hid, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
      rw [den_prim _ _ core_ntoa.2.2.2.2 (by decide)]
      have heq : (primOr (fun _ => none) "eq" (V.q [V.n i, V.s (toString i)].toArray)).toOption = some Mu.F := rfl
      rw [heq, Option.bind_some, den_prim _ _ core_ntoa.2.2.2.1 (by decide)]; rfl
    rw [test]
    rw [Option.bind_eq_bind, Option.bind_some, ite_eq_left (show isT Mu.T = true from rfl)]
    exact den_le (n := 13) _ _ (by decide) (den_numtext 0 i)
  show givenPrim "ntoa" (.n i) = _
  rw [givenPrim, show givenV "ntoa" = .s "ntoa" from rfl, show (Obj.n i).toV = .n i from rfl, run]; rfl

end Core.Nested
