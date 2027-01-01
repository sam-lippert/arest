import LambdaHost.Core.SubmitAnswers
import LambdaHost.Core.Theta
/-
THE JOIN ON CHOSEN PLACES, AND THE LOOKUPS, AS LAMBDA/BASE WRITES THEM. theta:JoinOn ⟨⟨⟨i, j⟩, ...⟩, ⟨t1, ..., tn⟩⟩ answers a
function of two relations, as theta:NatJoin does, and Den_joinon says what that function answers: each row of the first
with each row of the second that has at the places j what the first has at the places i, put together from the first and
from the parts t of the second. The lookups find a row by the value of its first member: in a sequence (Den_find_desc,
Den_ftpop), or in what theta:keyed makes of one (Den_assoc_at). A sequence's first members and its last three are
Den_firstn and Den_last3; the name of a pair's cell and a text as a segment of an address are Den_cellkey and
Den_escape_uri.

thetaTable holds these definitions and Codd's operators as lambda/base writes them, and it meets what the proofs here and
in Theta.lean assume of a table of definitions (thetaTable_defs).
-/
DEFS_OF("../../../../lambda/base", "theta:keep_named", "theta:find_desc", "theta:ftpop", "cellkey", "theta:last3",
  "escape_uri", "escape_uri:esc");

namespace Core
namespace Theta
open Mu Algebra

/-- The condition on a truth value. -/
theorem isT_mtv (b : Bool) : isT (Mu.tv b) = b := by cases b <;> rfl

section joinon
variable {defs : Defs} {reg : Reg} (hd : ThetaDefs defs)
include hd

/-! ## The join on chosen places: theta:JoinOn ⟨⟨⟨i, j⟩, ...⟩, ⟨t1, ..., tn⟩⟩ -/

/-- The form that puts two rows together: the first, and the parts ts of the second, or the first alone where no part is
chosen. -/
def glueV (ts : List V) : V :=
  if ts.isEmpty then .n 1 else
    .q #[.s "COMP", .s "cat", .q #[.s "CONS", .n 1, .q #[.s "COMP", pick ts, .n 2]]]

theorem Den_join_pick (x : V) (ts : List V) :
    Den defs reg (.s "theta:join_pick") (.q #[x, .q ts.toArray]) = some (glueV ts) := by
  have e2 : Den defs reg (.n 2) (.q #[x, .q ts.toArray]) = some (.q ts.toArray) := eN2 _ _ _
  rw [Den_def defs reg hd.join_pick, show L.«theta:join_pick» = .q #[.s "COND", .q #[.s "COMP", .s "null", .n 2],
    .q #[.s "CONST", .n 1], .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "CONST", .s "cat"],
      .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "CONST", .n 1],
        .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "COMP", .s "theta:selrow", .n 2], .q #[.s "CONST", .n 2]]]]]
    from rfl, eIf hd.base, eC hd.base]
  simp only [compL, e2, Option.bind_eq_bind, Option.bind_some, Den_null_v hd.toDedupDefs, isT_mtv, glueV]
  cases ts with
  | nil => simp [eK hd.base]
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    simp [eS hd.base, eK hd.base, eC hd.base, compL, e2, Den_selrow hd]

/-- The test of a pair of rows: whether what the first has at its places is what the second has at its own. -/
def placesV (on : List (V × V)) : V := .q #[.s "COMP", .s "eq", .q #[.s "CONS",
  pick (on.map fun p => .q #[.s "COMP", p.1, .n 1]), pick (on.map fun p => .q #[.s "COMP", p.2, .n 2])]]

/-- The function that theta:JoinOn answers. -/
def joinOnV (on : List (V × V)) (ts : List V) : V := .q #[.s "COMP", .s "theta:flatten", .q #[.s "ALPHA",
  if on.isEmpty then .q #[.s "COMP", .q #[.s "ALPHA", glueV ts], .s "distl"]
  else .q #[.s "COMP", .q #[.s "ALPHA", glueV ts], filterV (placesV on), .s "distl"]], .s "distr"]

theorem Den_JoinOn (on : List (V × V)) (ts : List V) :
    Den defs reg (.s "theta:JoinOn") (.q #[.q (on.map fun p => V.q #[p.1, p.2]).toArray, .q ts.toArray]) =
      some (joinOnV on ts) := by
  let x : V := .q #[.q (on.map fun p => V.q #[p.1, p.2]).toArray, .q ts.toArray]
  have e1 : Den defs reg (.n 1) x = some (.q (on.map fun p => V.q #[p.1, p.2]).toArray) := eN1 _ _
  have pk : Den defs reg (.s "theta:join_pick") x = some (glueV ts) := Den_join_pick hd _ ts
  -- the places of one side
  have side : ∀ (i : V) (f : V × V → V), (∀ p ∈ on, Den defs reg i (.q #[p.1, p.2]) = some (f p)) → ∀ n : Int,
      Den defs reg (.q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"],
        .q #[.s "COMP", .q #[.s "ALPHA", .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], i, .q #[.s "CONST", .n n]]], .n 1]]]) x =
        some (pick (on.map fun p => .q #[.s "COMP", f p, .n n])) := by
    intro i f h n
    have each := Den_alpha hd (reg := reg) (.q #[.s "CONS", .q #[.s "CONST", .s "COMP"], i, .q #[.s "CONST", .n n]])
      (fun p : V × V => V.q #[p.1, p.2]) (fun p => V.q #[.s "COMP", f p, .n n]) on fun p hp => by
        simp [eS hd.base, eK hd.base, h p hp]
    simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, e1, each, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.map_some]
    exact Den_apndl_v hd.toDedupDefs _ _
  have s1 := side (.n 1) (·.1) (fun p _ => eN1 _ _) 1
  have s2 := side (.n 2) (·.2) (fun p _ => eN2 _ _ _) 2
  have empty : Den defs reg (.q #[.s "COMP", .s "null", .n 1]) x = some (Mu.tv on.isEmpty) := by
    simp only [eC hd.base, compL, e1, Option.bind_eq_bind, Option.bind_some, Den_null_v hd.toDedupDefs]
    cases on <;> rfl
  rw [Den_def defs reg hd.JoinOn]
  show Den defs reg L.«theta:JoinOn» x = _
  rw [show L.«theta:JoinOn» = .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "CONST", .s "theta:flatten"],
    .q #[.s "CONS", .q #[.s "CONST", .s "ALPHA"], .q #[.s "COND", .q #[.s "COMP", .s "null", .n 1],
      .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "CONS", .q #[.s "CONST", .s "ALPHA"], .s "theta:join_pick"],
        .q #[.s "CONST", .s "distl"]],
      .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "CONS", .q #[.s "CONST", .s "ALPHA"], .s "theta:join_pick"],
        .q #[.s "COMP", .s "theta:Filter", .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "CONST", .s "eq"],
          .q #[.s "CONS", .q #[.s "CONST", .s "CONS"],
            .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 1, .q #[.s "CONST", .n 1]]], .n 1]]],
            .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 2, .q #[.s "CONST", .n 2]]], .n 1]]]]]],
        .q #[.s "CONST", .s "distl"]]]],
    .q #[.s "CONST", .s "distr"]] from rfl]
  have test : Den defs reg (.q #[.s "COMP", .s "theta:Filter", .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "CONST", .s "eq"],
          .q #[.s "CONS", .q #[.s "CONST", .s "CONS"],
            .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 1, .q #[.s "CONST", .n 1]]], .n 1]]],
            .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 2, .q #[.s "CONST", .n 2]]], .n 1]]]]]]) x =
      some (filterV (placesV on)) := by
    generalize hA : V.q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 1, .q #[.s "CONST", .n 1]]], .n 1]]] = A at s1
    generalize hB : V.q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 2, .q #[.s "CONST", .n 2]]], .n 1]]] = B at s2
    simp [eC hd.base, compL, eS hd.base, eK hd.base, s1, s2, Den_Filter hd, placesV]
  generalize V.q #[.s "COMP", .s "theta:Filter", .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .q #[.s "CONST", .s "eq"],
          .q #[.s "CONS", .q #[.s "CONST", .s "CONS"],
            .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 1, .q #[.s "CONST", .n 1]]], .n 1]]],
            .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "CONST", .s "CONS"], .q #[.s "COMP", .q #[.s "ALPHA",
              .q #[.s "CONS", .q #[.s "CONST", .s "COMP"], .n 2, .q #[.s "CONST", .n 2]]], .n 1]]]]]] = T at test ⊢
  generalize V.q #[.s "COMP", .s "null", .n 1] = N at empty ⊢
  cases hon : on.isEmpty <;> rw [hon] at empty <;>
    simp [eS hd.base, eK hd.base, eIf hd.base, empty, isT_mtv, pk, test, joinOnV, hon]

/-- What two rows are put together as. -/
def glued (ts : List V) (t : List V → List V) (r s : List V) : V := if ts.isEmpty then .q r.toArray else .q (r ++ t s).toArray

/-- **The join on chosen places.** Each row of the first relation with each of the second that has at its places what the
first has at its own, or with every one where no place is chosen, in the order of the first and then of the second. -/
theorem Den_joinon (on : List (V × V)) (ts : List V) (R S : List (List V)) (f g : V × V → List V → V) (t : List V → List V)
    (hf : ∀ p ∈ on, ∀ r ∈ R, Den defs reg p.1 (.q r.toArray) = some (f p r))
    (hg : ∀ p ∈ on, ∀ s ∈ S, Den defs reg p.2 (.q s.toArray) = some (g p s))
    (ht : ∀ s ∈ S, Den defs reg (pick ts) (.q s.toArray) = some (.q (t s).toArray)) :
    Den defs reg (joinOnV on ts)
        (.q #[.q (R.map fun r => V.q r.toArray).toArray, .q (S.map fun s => V.q s.toArray).toArray]) =
      some (.q (R.flatMap fun r => (S.filter fun s => on.isEmpty ||
        veq (.q (on.map (f · r)).toArray) (.q (on.map (g · s)).toArray)).map (glued ts t r)).toArray) := by
  let row := fun r : List V => V.q r.toArray
  let Sq := V.q (S.map row).toArray
  have e1 : ∀ a b : V, Den defs reg (.n 1) (.q #[a, b]) = some a := fun a b => eN1 _ _
  have e2 : ∀ a b : V, Den defs reg (.n 2) (.q #[a, b]) = some b := fun a b => eN2 _ _ _
  -- the parts of a pair of rows at some places
  have parts : ∀ (h : V × V → V) (w : V × V → V) (n : Int) (x y : V), Den defs reg (.n n) x = some y →
      (∀ p ∈ on, Den defs reg (h p) y = some (w p)) →
      Den defs reg (pick (on.map fun p => .q #[.s "COMP", h p, .n n])) x = some (.q (on.map w).toArray) := by
    intro h w n x y hn hw
    rw [eS hd.base]
    have : (on.map fun p => V.q #[.s "COMP", h p, .n n]).mapM (fun f => Den defs reg f x) = some (on.map w) := by
      clear hf hg
      induction on with
      | nil => rfl
      | cons p on ih =>
        have hp : Den defs reg (V.q #[.s "COMP", h p, .n n]) x = some (w p) := by
          rw [eC hd.base]
          simp only [compL, hn, Option.bind_eq_bind, Option.bind_some, hw p List.mem_cons_self]
        simp only [List.map_cons, List.mapM_cons, hp, ih fun q hq => hw q (List.mem_cons_of_mem _ hq), Option.pure_def,
          Option.bind_eq_bind, Option.bind_some]
    rw [this]; rfl
  have test : ∀ r ∈ R, ∀ s ∈ S, Den defs reg (placesV on) (.q #[row r, row s]) =
      some (Mu.tv (veq (.q (on.map (f · r)).toArray) (.q (on.map (g · s)).toArray))) := by
    intro r hr s hs
    have p1 := parts (·.1) (f · r) 1 (.q #[row r, row s]) (row r) (e1 _ _) fun p hp => hf p hp r hr
    have p2 := parts (·.2) (g · s) 2 (.q #[row r, row s]) (row s) (e2 _ _) fun p hp => hg p hp s hs
    unfold placesV
    generalize pick (on.map fun p => V.q #[.s "COMP", p.1, .n 1]) = P1 at p1 ⊢
    generalize pick (on.map fun p => V.q #[.s "COMP", p.2, .n 2]) = P2 at p2 ⊢
    simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, p1, p2, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some]
    exact Den_eq_v hd.toDedupDefs _ _
  have glue : ∀ (r : List V), ∀ s ∈ S, Den defs reg (glueV ts) (.q #[row r, row s]) = some (glued ts t r s) := by
    intro r s hs
    unfold glueV glued
    split
    · exact e1 _ _
    · have h := ht s hs
      generalize pick ts = p at h ⊢
      simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, row, h, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.map_some]
      exact Den_cat_v hd.toDedupDefs _ _
  have inner : ∀ r ∈ R, Den defs reg (if on.isEmpty then .q #[.s "COMP", .q #[.s "ALPHA", glueV ts], .s "distl"]
      else .q #[.s "COMP", .q #[.s "ALPHA", glueV ts], filterV (placesV on), .s "distl"]) (.q #[row r, Sq]) =
        some (.q ((S.filter fun s => on.isEmpty || veq (.q (on.map (f · r)).toArray) (.q (on.map (g · s)).toArray)).map
          (glued ts t r)).toArray) := by
    intro r hr
    cases hon : on.isEmpty with
    | true =>
      have each := Den_alpha hd (reg := reg) (glueV ts) (fun s => V.q #[row r, row s]) (glued ts t r) S (glue r)
      simp only [↓reduceIte, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Sq, Den_distl_v hd.toDedupDefs,
        List.map_map, Bool.true_or]
      rw [List.filter_eq_self.mpr fun _ _ => rfl]
      exact each
    | false =>
      have fits := Den_filter hd (placesV on) (fun s => V.q #[row r, row s]) _ S (test r hr)
      have each := Den_alpha hd (reg := reg) (glueV ts) (fun s => V.q #[row r, row s]) (glued ts t r)
        (S.filter fun s => veq (.q (on.map (f · r)).toArray) (.q (on.map (g · s)).toArray)) fun s hs =>
          glue r s (List.mem_filter.mp hs).1
      simp only [Bool.false_eq_true, ↓reduceIte, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Sq,
        Den_distl_v hd.toDedupDefs, List.map_map, Bool.false_or]
      exact (congrArg (Option.bind · _) fits).trans each
  have all := Den_alpha hd _ (fun r => V.q #[row r, Sq]) _ R inner
  simp only [joinOnV, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Den_distr_v hd.toDedupDefs, List.map_map]
  refine (congrArg (Option.bind · _) all).trans ?_
  have := Den_flatten hd.toBaseDefs (reg := reg) (R.map fun r => (S.filter fun s => on.isEmpty ||
    veq (.q (on.map (f · r)).toArray) (.q (on.map (g · s)).toArray)).map (glued ts t r))
  rw [List.map_map] at this
  exact this.trans (by rw [List.flatMap_def])

end joinon
/-- The lookups by a name, as lambda/base writes them. -/
structure NamedDefs (defs : Defs) : Prop extends ThetaDefs defs where
  keep_named : defs["theta:keep_named"]? = some L.«theta:keep_named»
  find_desc : defs["theta:find_desc"]? = some L.«theta:find_desc»
  ftpop : defs["theta:ftpop"]? = some L.«theta:ftpop»
  cellkey : defs["cellkey"]? = some L.cellkey

section named
variable {defs : Defs} {reg : Reg} (hd : NamedDefs defs)
include hd

/-- theta:find_desc ⟨n, D⟩: the first of D whose first member is n, and the empty sequence where there is none. -/
theorem Den_find_desc (n : V) (D : List (V × List V)) :
    Den defs reg (.s "theta:find_desc") (.q #[n, .q (D.map fun d => V.q (d.1 :: d.2).toArray).toArray]) =
      some (((D.find? fun d => veq n d.1).map fun d => V.q (d.1 :: d.2).toArray).getD (.q #[])) := by
  have ht := hd.toThetaDefs
  have keep := Den_gather ht (reg := reg) (.s "theta:keep_named")
    (fun d : V × List V => V.q #[n, .q (d.1 :: d.2).toArray])
    (fun d => if veq n d.1 then [V.q (d.1 :: d.2).toArray] else []) D fun d _ kept => by
      have e1 : ∀ a b : V, Den defs reg (.n 1) (.q #[a, b]) = some a := fun a b => eN1 _ _
      have e2 : ∀ a b : V, Den defs reg (.n 2) (.q #[a, b]) = some b := fun a b => eN2 _ _ _
      have e3 : Den defs reg (.n 1) (.q (d.1 :: d.2).toArray) = some d.1 := eN1 _ _
      rw [Den_def defs reg hd.keep_named]
      simp only [L.«theta:keep_named», eIf ht.base, eC ht.base, compL, eS ht.base, List.mapM_cons, List.mapM_nil, e1, e2, e3,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
      have he := Den_eq_v ht.toDedupDefs (reg := reg) n d.1
      refine (congrArg (Option.bind · _) he).trans ?_
      simp only [Option.bind_some, isT_mtv]
      cases veq n d.1
      · rfl
      · exact Den_apndl_v ht.toDedupDefs _ _
  rw [Den_def defs reg hd.find_desc, show L.«theta:find_desc» = .q #[.s "COMP",
    .q #[.s "COND", .s "null", .q #[.s "CONST", .q #[]], .n 1], .q #[.s "INSERT", .s "theta:keep_named"],
    .s "theta:append_phi", .s "distl"] from rfl, eC ht.base]
  rw [eC ht.base] at keep
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_distl_v ht.toDedupDefs, List.map_map]
  simp only [compL, Option.bind_eq_bind, Option.bind_some] at keep
  refine (congrArg (Option.bind · _) keep).trans ?_
  simp only [Option.bind_some, eIf ht.base, Den_null_v ht.toDedupDefs, isT_mtv, eK ht.base]
  clear keep
  induction D with
  | nil => rfl
  | cons d D ih =>
    rw [List.flatMap_cons, List.find?_cons]
    cases h : veq n d.1 with
    | false => simpa using ih
    | true => simpa using eN1 _ _

/-- theta:ftpop ⟨n, D⟩: the fifth member of the one that theta:find_desc finds, its population, and the empty sequence
where none has the name. -/
theorem Den_ftpop (n : V) (D : List (V × List V)) (hD : ∀ d ∈ D, 4 ≤ d.2.length) :
    Den defs reg (.s "theta:ftpop") (.q #[n, .q (D.map fun d => V.q (d.1 :: d.2).toArray).toArray]) =
      some (((D.find? fun d => veq n d.1).bind fun d => d.2[3]?).getD (.q #[])) := by
  have ht := hd.toThetaDefs
  rw [Den_def defs reg hd.ftpop, show L.«theta:ftpop» = .q #[.s "COMP",
    .q #[.s "COND", .s "null", .q #[.s "CONST", .q #[]], .n 5], .s "theta:find_desc"] from rfl, eC ht.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_find_desc hd]
  cases h : D.find? fun d => veq n d.1 with
  | none =>
    have := Den_null_v ht.toDedupDefs (reg := reg) []
    simp only [Option.map_none, Option.getD_none, eIf ht.base, eK ht.base, Option.bind_none]
    rw [show (V.q #[]) = V.q ([] : List V).toArray from rfl, this]
    rfl
  | some d =>
    have hl := hD d (List.mem_of_find?_eq_some h)
    have e5 : Den defs reg (.n 5) (.q (d.1 :: d.2).toArray) = d.2[3]? := by
      rw [eN]
      have := select_list (d.1 :: d.2) 4 (by simp; omega)
      rw [List.getElem?_eq_getElem (by omega)]
      simpa using this
    simp only [Option.map_some, Option.getD_some, eIf ht.base, Den_null_v ht.toDedupDefs, Option.bind_some, isT_mtv, e5]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

/-- cellkey ⟨a, b⟩: the two texts with a colon between. -/
theorem Den_cellkey (a b : String) :
    Den defs reg (.s "cellkey") (.q #[.s a, .s b]) = some (.s (a ++ ":" ++ b)) := by
  have ht := hd.toThetaDefs
  rw [Den_def defs reg hd.cellkey]
  simp only [L.cellkey, eC ht.base, compL, eS ht.base, List.mapM_cons, List.mapM_nil, eK ht.base, eId ht.base,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [eP ht.implode (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq]

end named
section first
variable {defs : Defs} {reg : Reg}

theorem Den_gt_int (hd : DedupDefs defs) (a b : Int) :
    Den defs reg (.s "gt") (.q #[.n a, .n b]) = some (Mu.tv (decide (b < a))) := by
  rw [eP hd.gt (by decide)]
  have : (compare a b == .gt) = decide (b < a) := by
    have h1 := @Int.compare_eq_gt a b
    cases h : compare a b <;> simp_all <;> omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms, this]

/-- The loop that drops a sequence's last member until no more than k are left. -/
abbrev dropRightV : V := .q #[.s "WHILE", .q #[.s "COMP", .s "gt", .q #[.s "CONS", .q #[.s "COMP", .s "length", .n 2], .n 1]],
  .q #[.s "CONS", .n 1, .q #[.s "COMP", .s "tlr", .n 2]]]

theorem drop_right (hd : DedupDefs defs) (k : Nat) (n : Nat) : ∀ l : List V, l.length = n →
    Den defs reg dropRightV (.q #[.n k, .q l.toArray]) = some (.q #[.n k, .q (l.take k).toArray]) := by
  have test : ∀ l : List V, Den defs reg (.q #[.s "COMP", .s "gt", .q #[.s "CONS", .q #[.s "COMP", .s "length", .n 2], .n 1]])
      (.q #[.n k, .q l.toArray]) = some (Mu.tv (decide (k < l.length))) := by
    intro l
    have e1 : Den defs reg (.n 1) (.q #[.n k, .q l.toArray]) = some (.n k) := eN1 _ _
    have e2 : Den defs reg (.n 2) (.q #[.n k, .q l.toArray]) = some (.q l.toArray) := eN2 _ _ _
    simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, Den_length_v hd, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.map_some]
    refine (Den_gt_int hd _ _).trans ?_
    congr 2
    simp
  induction n with
  | zero =>
    intro l hl
    obtain rfl := List.length_eq_zero_iff.mp hl
    rw [dropRightV, eW hd.while_, test, Option.bind_some, isT_mtv]
    simp
  | succ n ih =>
    intro l hl
    rw [dropRightV, eW hd.while_, test, Option.bind_some, isT_mtv]
    by_cases hk : k < l.length
    · obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one hl)
      have e1 : Den defs reg (.n 1) (.q #[.n k, .q (x :: l).toArray]) = some (.n k) := eN1 _ _
      have e2 : Den defs reg (.n 2) (.q #[.n k, .q (x :: l).toArray]) = some (.q (x :: l).toArray) := eN2 _ _ _
      have step : Den defs reg (.q #[.s "CONS", .n 1, .q #[.s "COMP", .s "tlr", .n 2]]) (.q #[.n k, .q (x :: l).toArray]) =
          some (.q #[.n k, .q (x :: l).dropLast.toArray]) := by
        simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, Den_tlr_v hd, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, Option.map_some]
      have := ih (x :: l).dropLast (by simpa using hl)
      simp only [hk, decide_true, ↓reduceIte, step, Option.bind_some]
      refine this.trans ?_
      have : (x :: l).dropLast.take k = (x :: l).take k := by
        rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by simp only [List.length_cons] at hk ⊢; omega)]
      rw [this]
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.take_of_length_le (by omega)]

set_option maxRecDepth 4000 in
/-- read:firstn ⟨k, l⟩: a sequence's first k members, or all of them where it has fewer, whichever side they are taken
from. -/
theorem Den_firstn (h : OnBase defs) (l : List V) (k : Nat) (hk : (k : Int) + k ≤ MAX) (hl : l.length < 2 ^ 63 - 1) :
    Den defs reg (.s "read:firstn") (.q #[.n k, .q l.toArray]) = some (.q (l.take k).toArray) := by
  have hd := h.dedupDefs
  have hb : defs["read:firstn"]? = some L.«read:firstn» :=
    ext_some h (by simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)
  have e1 : Den defs reg (.n 1) (.q #[.n k, .q l.toArray]) = some (.n k) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[.n k, .q l.toArray]) = some (.q l.toArray) := eN2 _ _ _
  have lt0 : Den defs reg (.s "lt") (.q #[.n k, .n 0]) = some (Mu.tv false) := by
    rw [Den_lt_n hd]; congr 2
  have sum := Den_plus hd (reg := reg) k k (by simp only [MIN]; omega) hk
  have less := Den_lt_n hd (reg := reg) (k + k) l.length
  have right := drop_right (reg := reg) hd k _ l rfl
  have left := Den_take h (reg := reg) l k hl
  have e2' : Den defs reg (.n 2) (.q #[.n k, .q (l.take k).toArray]) = some (.q (l.take k).toArray) := eN2 _ _ _
  rw [Den_def defs reg hb, show L.«read:firstn» = .q #[.s "COND", .q #[.s "COMP", .s "and", .q #[.s "CONS",
    .q #[.s "COMP", .s "not", .q #[.s "COMP", .s "lt", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 0]]]],
    .q #[.s "COMP", .s "lt", .q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS", .n 1, .n 1]],
      .q #[.s "COMP", .s "length", .n 2]]]]],
    .q #[.s "COMP", .s "theta:take", .q #[.s "CONS", .n 2, .n 1]],
    .q #[.s "COMP", .n 2, dropRightV]] from rfl, eIf hd.base]
  generalize dropRightV = W at right ⊢
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, eK hd.base, Den_length_v hd,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, lt0, sum, less, Den_not_v hd, right, e2', left,
    Den_and_v hd, isT_mtv]
  split <;> rfl

/-- theta:last3: a sequence's last three members, or all of them where it has fewer. -/
theorem Den_last3 (h : OnBase defs) (ht : ThetaDefs defs) (hb : defs["theta:last3"]? = some L.«theta:last3») (l : List Obj)
    (hl : l.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:last3") (Obj.q l).toV = some (Obj.q (l.drop (l.length - 3))).toV := by
  have hd := h.dedupDefs
  have r1 := Den_reverse ht (reg := reg) l
  have f := Den_firstn h (reg := reg) (l.reverse.map Obj.toV) 3 (by decide) (by simpa using hl)
  have r2 := Den_reverse ht (reg := reg) (l.reverse.take 3)
  rw [Den_def defs reg hb, show L.«theta:last3» = .q #[.s "COMP", .s "reverse", .q #[.s "COMP", .s "read:firstn",
    .q #[.s "CONS", .q #[.s "CONST", .n 3], .s "reverse"]]] from rfl]
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, r1, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [rel_toV]
  refine (congrArg (Option.bind · _) f).trans ?_
  rw [Option.bind_some, ← List.map_take, ← rel_toV, r2, List.take_reverse, List.reverse_reverse]

/-- theta:assoc_at ⟨k, ix⟩, where ix is what theta:keyed makes of some pairs by their first: the second of the first
pair whose first is k, and the empty sequence where no pair has it. -/
theorem Den_assoc_at (ht : ThetaDefs defs) (S : List (Obj × Obj)) (hn : S.length < 2 ^ 62) :
    ∃ ix : Obj, Den defs reg (.s "theta:keyed") (Obj.q [.n 1, .q (S.map fun p => .q [p.1, p.2])]).toV = some ix.toV ∧
      ∀ k, Den defs reg (.s "theta:assoc_at") (Obj.q [k, ix]).toV =
        some (((S.find? fun p : Obj × Obj => Obj.beq p.1 k).map (·.2)).getD (Obj.q [])).toV := by
  have hm : (S.map fun p => Obj.q [p.1, p.2]).mapM keyEnt = some (S.map fun p => (DS.vt p.1, Obj.q [p.1, p.2])) := by
    clear hn
    induction S with
    | nil => rfl
    | cons p S ih => simp only [List.map_cons, List.mapM_cons, ih, keyEnt]; rfl
  obtain ⟨n, h⟩ := k_keyed ht.toKeyedDefs (reg := reg) _ _ hm (by simpa using hn)
  refine ⟨_, Den_of_DenK h.1, fun k => ?_⟩
  have look : lookO (DS.vt k) (treeO (groupsL (DS.isort leE (S.map fun p => (DS.vt p.1, Obj.q [p.1, p.2]))))) =
      some (.q ((S.filter fun p => Obj.beq p.1 k).map fun p => Obj.q [p.1, p.2])) := by
    have hP : ∀ a b : String × Obj, (a.1 == DS.vt k) = true → (b.1 == DS.vt k) = true → leE a b = true := by
      intro a b ha hb
      rw [leE, Keyed.le_iff, eq_of_beq ha, eq_of_beq hb]
      exact Std.le_refl _
    rw [Keyed.look_tree _ _ (Keyed.groups_strict _ (Keyed.isort_sorted _)), Keyed.groups_rows,
      Keyed.isort_filter leE (fun e => e.1 == DS.vt k) hP, List.filter_map, List.map_map]
    congr 3
    exact List.filter_congr fun p _ => (DS.beq_vt p.1 k).symm
  have at_ := Den_of_DenK (k_at_key ht.toKeyedDefs (reg := reg) k _ _ look)
  rw [Den_def defs reg ht.assoc_at, show L.«theta:assoc_at» = .q #[.s "COMP", .q #[.s "COND", .s "null",
    .q #[.s "CONST", .q #[]], .q #[.s "COMP", .n 2, .n 1]], .s "theta:at_key"] from rfl]
  simp only [eC ht.base, compL, at_, Option.bind_eq_bind, Option.bind_some, eIf ht.base, Den_null ht.toBaseDefs, eK ht.base]
  rw [toV_tv, isT_mtv, ← List.head?_filter]
  cases S.filter fun p => Obj.beq p.1 k with
  | nil => rfl
  | cons p ps =>
    have e1 : Den defs reg (.n 1) (Obj.q ((p :: ps).map fun p => Obj.q [p.1, p.2])).toV = some (Obj.q [p.1, p.2]).toV := eN1 _ _
    have e2 : Den defs reg (.n 2) (Obj.q [p.1, p.2]).toV = some p.2.toV := eN2 _ _ _
    simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at e1 ⊢
    simp only [e1, Option.bind_some, e2, List.head?_cons, Option.map_some, Option.getD_some]

/-! ## A text as a segment of an address -/

/-- The characters that end a segment, a query or an attribute, each with its percent form. -/
def uriForms : List (Char × String) :=
  [('%', "%25"), ('/', "%2F"), ('?', "%3F"), ('#', "%23"), (' ', "%20"), ('\'', "%27"), ('&', "%26"), ('+', "%2B"), ('"', "%22")]

/-- What stands for a character in a segment of an address. -/
def uriEsc (c : Char) : String := (uriForms.lookup c).getD (String.singleton c)

theorem Den_esc (hd : DedupDefs defs) (hb : defs["escape_uri:esc"]? = some L.«escape_uri:esc») (c : Char) :
    Den defs reg (.s "escape_uri:esc") (.s (String.singleton c)) = some (.s (uriEsc c)) := by
  have test : ∀ s : String, Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "id", .q #[.s "CONST", .s s]]])
      (.s (String.singleton c)) = some (Mu.tv (decide (String.singleton c = s))) := by
    intro s
    simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eId hd.base, eK hd.base, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.map_some]
    refine (Den_eq_v hd _ _).trans ?_
    congr 2
  have same : ∀ d : Char, decide (String.singleton c = String.singleton d) = (c == d) := by
    intro d
    rw [Bool.eq_iff_iff]
    simp [String.singleton_inj]
  have of : ∀ (d : Char) (s : String), s = String.singleton d → decide (String.singleton c = s) = (c == d) := by
    rintro d _ rfl
    exact same d
  rw [Den_def defs reg hb]
  simp only [L.«escape_uri:esc», eIf hd.base, test, eK hd.base, eId hd.base, Option.bind_some, isT_mtv,
    of '%' "%" rfl, of '/' "/" rfl, of '?' "?" rfl, of '#' "#" rfl, of ' ' " " rfl, of '\'' "'" rfl, of '&' "&" rfl,
    of '+' "+" rfl, of '"' "\"" rfl]
  simp only [uriEsc, uriForms, List.lookup]
  cases c == '%' <;> cases c == '/' <;> cases c == '?' <;> cases c == '#' <;> cases c == ' ' <;> cases c == '\'' <;>
    cases c == '&' <;> cases c == '+' <;> cases c == '"' <;> rfl

/-- escape_uri: a text as a segment of an address. -/
theorem Den_escape_uri (hd : DedupDefs defs) (hb : defs["escape_uri"]? = some L.escape_uri)
    (he : defs["escape_uri:esc"]? = some L.«escape_uri:esc») (t : String) :
    Den defs reg (.s "escape_uri") (.s t) = some (.s ("".intercalate (t.toList.map uriEsc))) := by
  have cs := Den_chars_obj hd.toBaseDefs (reg := reg) t
  have each : Den defs reg (.q #[.s "ALPHA", .s "escape_uri:esc"])
      (Obj.q (t.toList.map fun c => .a (String.singleton c))).toV = some (.q ((t.toList.map uriEsc).map V.s).toArray) := by
    rw [rel_toV, List.map_map, eA hd.base]
    have : (t.toList.map (Obj.toV ∘ fun c => Obj.a (String.singleton c))).mapM (Den defs reg (.s "escape_uri:esc")) =
        some ((t.toList.map uriEsc).map V.s) := by
      induction t.toList with
      | nil => rfl
      | cons c l ih =>
        have := Den_esc hd (reg := reg) he c
        simp only [List.map_cons, List.mapM_cons, Function.comp_apply, Obj.toV, this, Option.bind_eq_bind, Option.bind_some]
        rw [ih]
        rfl
    rw [show (t.toList.map (Obj.toV ∘ fun c => Obj.a (String.singleton c))).toArray.toList = _ from rfl]
    rw [this]
    rfl
  rw [Den_def defs reg hb]
  simp only [L.escape_uri, eC hd.base, compL]
  rw [show (V.s t) = (Obj.a t).toV from rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, cs, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, each, Option.pure_def,
    Option.map_some]
  have := Den_implode hd (reg := reg) "" ((t.toList.map uriEsc).map V.s) (by simp [isAtomV])
  refine this.trans ?_
  congr 3
  simp [Function.comp_def, txt]

end first
/-! ## lambda/base's own table -/

/-- The definitions of this file and of Theta.lean that coreTable does not hold, each as lambda/base writes it. -/
def thetaNamed : List (String × V) :=
  [("theta:Filter", L.«theta:Filter»), ("theta:Project", L.«theta:Project»), ("theta:selrow", L.«theta:selrow»),
   ("theta:join_combine", L.«theta:join_combine»), ("theta:natjoin0", L.«theta:natjoin0»),
   ("theta:natjoin", L.«theta:natjoin»), ("theta:NatJoin", L.«theta:NatJoin»), ("theta:Restrict", L.«theta:Restrict»),
   ("theta:AntiRestrict", L.«theta:AntiRestrict»), ("theta:tie_keep", L.«theta:tie_keep»),
   ("theta:Tie", L.«theta:Tie»), ("theta:firstseen", L.«theta:firstseen»), ("theta:union", L.«theta:union»),
   ("theta:subset", L.«theta:subset»), ("theta:seteq", L.«theta:seteq»),
   ("theta:keep_notmember", L.«theta:keep_notmember»), ("theta:setminus_scan", L.«theta:setminus_scan»),
   ("theta:setminus", L.«theta:setminus»), ("theta:dedup_on", L.«theta:dedup_on»), ("theta:proj1", L.«theta:proj1»),
   ("theta:assoc_at", L.«theta:assoc_at»), ("theta:keep_single_uc", L.«theta:keep_single_uc»),
   ("theta:singles", L.«theta:singles»), ("theta:or", L.«theta:or»), ("theta:stream", L.«theta:stream»),
   ("theta:groupby1", L.«theta:groupby1»), ("theta:groupby1_rest", L.«theta:groupby1_rest»),
   ("theta:gb_keys", L.«theta:gb_keys»), ("theta:gb_key_keep", L.«theta:gb_key_keep»),
   ("theta:gb_restof", L.«theta:gb_restof»), ("csdp:matches", L.«csdp:matches»),
   ("csdp:matches_at", L.«csdp:matches_at»), ("csdp:keep_keyed_at", L.«csdp:keep_keyed_at»),
   ("theta:natjoin1", L.«theta:natjoin1»), ("theta:pairs_lt", L.«theta:pairs_lt»), ("theta:headp", L.«theta:headp»),
   ("theta:descp", L.«theta:descp»), ("theta:rowp", L.«theta:rowp»), ("theta:pairp", L.«theta:pairp»),
   ("theta:all_headp", L.«theta:all_headp»), ("theta:all_descp", L.«theta:all_descp»),
   ("theta:all_rowp", L.«theta:all_rowp»), ("theta:all_atomp", L.«theta:all_atomp»),
   ("theta:all_pairp", L.«theta:all_pairp»), ("theta:unfold_descs", L.«theta:unfold_descs»),
   ("theta:unfold_heads", L.«theta:unfold_heads»), ("theta:unfold_rows", L.«theta:unfold_rows»),
   ("theta:unfold_atoms", L.«theta:unfold_atoms»), ("theta:unfold_pairs", L.«theta:unfold_pairs»),
   ("value:is_scalar", L.«value:is_scalar»), ("theta:join_pick", L.«theta:join_pick»),
   ("theta:JoinOn", L.«theta:JoinOn»), ("fp:swap", L.«fp:swap»), ("theta:keep_named", L.«theta:keep_named»),
   ("theta:find_desc", L.«theta:find_desc»), ("theta:ftpop", L.«theta:ftpop»), ("cellkey", L.cellkey),
   ("theta:last3", L.«theta:last3»), ("escape_uri", L.escape_uri), ("escape_uri:esc", L.«escape_uri:esc»)]

/-- coreTable and those. -/
def thetaTable : Defs := thetaNamed.foldr (fun p t => t.insert p.1 p.2) coreTable

theorem get_named (l : List (String × V)) (t : Defs) (k : String) :
    (l.foldr (fun p t => t.insert p.1 p.2) t)[k]? = (l.lookup k).or t[k]? := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons, ih]
    by_cases h : p.1 = k
    · subst h; simp
    · have h' : (k == p.1) = false := beq_eq_false_iff_ne.mpr fun e => h e.symm
      simp [h, h']

theorem mem_of_named {k : String} {v : V} : ∀ {l : List (String × V)}, l.lookup k = some v → (k, v) ∈ l
  | p :: l, h => by
    rw [List.lookup_cons] at h
    cases hk : k == p.1 with
    | true =>
      rw [hk] at h
      obtain rfl := Option.some.inj h
      rw [eq_of_beq hk]
      exact List.mem_cons_self
    | false => rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_named h)

/-- What coreTable holds under a name. -/
macro "core_get" : tactic =>
  `(tactic| (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem thetaNamed_fresh : ∀ p ∈ thetaNamed, coreTable[p.1]? = none ∧ Unresolved (fun _ => none) p.1 := by
  simp only [thetaNamed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

/-- It extends lambda/base's definitions by names of its own, so what is proved of those holds of it. -/
theorem thetaTable_on : OnBase thetaTable := by
  intro k
  rw [thetaTable, get_named]
  cases h : thetaNamed.lookup k with
  | none => exact .inl (by simp)
  | some v =>
    have := thetaNamed_fresh (k, v) (mem_of_named h)
    exact .inr this

theorem named_at {k : String} {v : V} (h : thetaNamed.lookup k = some v) : thetaTable[k]? = some v := by
  rw [thetaTable, get_named, h]; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- lambda/base's definitions are what the proofs of Theta.lean and of this file assume. -/
theorem thetaTable_defs : NamedDefs thetaTable :=
  { toKeyedDefs := thetaTable_on.keyedDefs,
    Filter := named_at rfl, Project := named_at rfl, selrow := named_at rfl, join_combine := named_at rfl, natjoin0 := named_at rfl,
    natjoin := named_at rfl, NatJoin := named_at rfl, Restrict := named_at rfl, AntiRestrict := named_at rfl,
    tie_keep := named_at rfl, Tie := named_at rfl, firstseen := named_at rfl, union := named_at rfl, subset := named_at rfl,
    seteq := named_at rfl, reverse := ext_none thetaTable_on (by core_get) (.inr (.inr rfl)),
    last := ext_none thetaTable_on (by core_get) (.inr (.inr rfl)),
    front := ext_none thetaTable_on (by core_get) (.inr (.inr rfl)), keep_notmember := named_at rfl,
    setminus_scan := named_at rfl, setminus := named_at rfl, dedup_on := named_at rfl, proj1 := named_at rfl,
    assoc_at := named_at rfl, keep_single_uc := named_at rfl, singles := named_at rfl, or_ := named_at rfl, stream := named_at rfl,
    groupby1 := named_at rfl, groupby1_rest := named_at rfl, gb_keys := named_at rfl, gb_key_keep := named_at rfl,
    gb_restof := named_at rfl, matches_ := named_at rfl, matches_at := named_at rfl, keep_keyed_at := named_at rfl,
    natjoin1 := named_at rfl, pairs_lt := named_at rfl, headp := named_at rfl, descp := named_at rfl, rowp := named_at rfl,
    pairp := named_at rfl, all_headp := named_at rfl, all_descp := named_at rfl, all_rowp := named_at rfl, all_atomp := named_at rfl,
    all_pairp := named_at rfl, unfold_descs := named_at rfl, unfold_heads := named_at rfl, unfold_rows := named_at rfl,
    unfold_atoms := named_at rfl, unfold_pairs := named_at rfl, is_scalar := named_at rfl,
    is_ := ext_some thetaTable_on (by core_get), isint := ext_some thetaTable_on (by core_get),
    join_pick := named_at rfl, JoinOn := named_at rfl, whileNone := ext_none thetaTable_on (by core_get) (.inr (.inl (by decide))),
    and_all := ext_some thetaTable_on (by core_get), swap := named_at rfl,
    keep_named := named_at rfl, find_desc := named_at rfl, ftpop := named_at rfl, cellkey := named_at rfl }

end Theta
end Core
