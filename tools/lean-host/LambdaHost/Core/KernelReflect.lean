import LambdaHost.Core.KernelProjection
import LambdaHost.Core.KernelBasis

/-!
Reflect a seed from an ordered vector of its relation populations.
Rows remain intact, including any malformed or repeated rows. Canonical
serialization is separate from the positions that a reading declares.
-/
namespace Core.KernelReflect
open Mu Algebra

private abbrev Rows := List (List String)

/-- Fetch any vector of named populations, including repeated or absent
relations. The program sees only the fact objects at evaluation time. -/
def relationsF (names : List String) := listF (names.map rowsF)

def rowsObj (rs : Rows) := Obj.q (rs.map row)

theorem relations_valid (p : List Fact) (names : List String) :
    evF (relationsF names) (popObj p) = some (.q (names.map fun n => rowsObj (ofType p n))) := by
  rw [relationsF, evF_listF, List.mapM_map, mapM_some ((fun f => evF f (popObj p)) ∘ rowsF) (fun n => rowsObj (ofType p n)) _
    (fun n _ => rows_correct p n)]
  rfl

/-- Positional interface of `readSeedRows`. Identity is a role value in
each row, independent of its place in this vector. -/
def columns := [hasRole, isPrimary, playedBy, atPos, hasReading, spans, classified, modality]
def tablesF := relationsF columns

theorem inventory : columns.Perm Bootstrap.vocabulary := by
  exact List.isPerm_iff.mp (by decide)

/-- Exact data, before any decoding or validation. -/
def tables (p : List Fact) := Obj.q (columns.map fun n => rowsObj (ofType p n))

theorem tables_valid (p : List Fact) : evF tablesF (popObj p) = some (tables p) :=
  relations_valid p columns

private def strings? : Obj → Option (List String)
  | .q xs => xs.mapM Obj.atom?
  | _ => none

private def rows? : Obj → Option Rows
  | .q xs => xs.mapM strings?
  | _ => none

private theorem rows_valid (rs : Rows) : rows? (rowsObj rs) = some rs := by
  simp only [rows?, rowsObj, List.mapM_map]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mapM_cons, Function.comp_apply, strings?, row, List.mapM_map, mapM_atoms, ih]
    rfl

/-- Report the head of the first matching row, or an empty list.
The length guard in each matching predicate excludes the empty row. -/
private def firstF (test : Form) : Form :=
  .comp (.cond (.prim "null") (.const (.q [])) (listF [.comp (.sel 1) (.sel 1)]))
    (.filter test)

private theorem first_valid {test : Form} (rs : Rows) (pick : List String → Option String)
    (ok : ∀ r, evF test (row r) = some (tv (pick r).isSome))
    (head : ∀ r v, pick r = some v → r.head? = some v) :
    evF (firstF test) (rowsObj rs) = some (row (rs.findSome? pick).toList) := by
  rw [firstF, evF_comp, rowsObj, evF_filter _ _ (by
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    rw [ok]
    rfl), Option.bind_some]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, ok, holds_tv, List.findSome?_cons]
    cases h : pick r with
    | none => exact ih
    | some v =>
      have he := head r v h
      cases r with
      | nil => contradiction
      | cons a tail =>
        have : a = v := Option.some.inj he
        rw [this]
        rfl

/-- A starting role identifies its player through the second role of
ObjectTypePlaysRole. A longer malformed row remains visible to validation. -/
def playerF (r : String) : Form :=
  .comp (.cond (.prim "null") (.const (.a "")) (.sel 1))
    (firstF (KernelProjection.hasF 1 (.prim "id") (.const (row [r]))))

theorem player_valid (players : Rows) (r : String) :
    evF (playerF r) (rowsObj players) = some (.a (seedPlayer players r)) := by
  let pick := fun xs : List String => if xs[1]? == some r then xs.head? else none
  have matchesRole (xs : List String) :
      evF (KernelProjection.hasF 1 (.prim "id") (.const (row [r]))) (row xs) =
        some (tv (pick xs).isSome) := by
    rw [KernelProjection.hasF_correct (x := xs) (cells := .prim "id") (values := .const (row [r])) (ids := [r]) 1 (prim_id _) (evF_const _ _)]
    match xs with
    | [] | [_] => rfl
    | a :: b :: tail =>
      by_cases h : b = r <;> simp [pick, h]
  have chosen : players.findSome? pick = (players.find? (·[1]? == some r)).bind List.head? := by
    induction players with
    | nil => rfl
    | cons xs rest ih =>
      simp only [List.findSome?_cons, List.find?_cons]
      match xs with
      | [] | [_] => exact ih
      | a :: b :: tail =>
        by_cases h : b = r
        · subst b; simp [pick]
        · have hbr : ((a :: b :: tail)[1]? == some r) = false := by simp [h]
          rw [show pick (a :: b :: tail) = none from ite_eq_right (by simp [h]), hbr]
          exact ih
  rw [playerF, evF_comp, first_valid players pick matchesRole (by
    intro xs v
    unfold pick
    split <;> simp), chosen, Option.bind_some, seedPlayer]
  cases (players.find? (·[1]? == some r)).bind List.head? <;> rfl

private def fieldEqF (k : Nat) (v : String) : Form :=
  .comp (.prim "eq") (.pair (.sel k) (.const (.a v)))

private def placedF (ids : List String) (rd pos : String) : Form :=
  .cond (.comp (.prim "eq") (.pair (.prim "length") (.const (.n 3))))
    (and2 (and2 (fieldEqF 3 rd) (fieldEqF 2 pos))
      (KernelProjection.hasF 0 (.prim "id") (.const (row ids))))
    (.const F)

private def pickRole (ids : List String) (rd pos : String) : List String → Option String
  | [r,p,d] => if d == rd && p == pos && ids.contains r then some r else none
  | _ => none

private theorem placed_valid (ids : List String) (rd pos : String) (xs : List String) :
    evF (placedF ids rd pos) (row xs) = some (tv (pickRole ids rd pos xs).isSome) := by
  have size : evF (.comp (.prim "eq") (.pair (.prim "length") (.const (.n 3)))) (row xs) =
      some (tv (xs.length == 3)) := by
    simp only [evF_comp, evF_pair, evF_prim, row, prim_length, List.length_map, evF_const,
      Option.bind_some, prim_eq, Obj.beq]
  rw [placedF, Compare.evF_cond_tv size]
  match xs with
  | [] | [_] | [_,_] => rfl
  | _ :: _ :: _ :: _ :: _ => rfl
  | [r,p,d] =>
    have hrd : evF (fieldEqF 3 rd) (row [r,p,d]) = some (tv (d == rd)) := rfl
    have hp : evF (fieldEqF 2 pos) (row [r,p,d]) = some (tv (p == pos)) := rfl
    have hr : evF (KernelProjection.hasF 0 (.prim "id") (.const (row ids))) (row [r,p,d]) =
        some (tv (ids.contains r)) :=
      KernelProjection.hasF_correct (x := [r,p,d]) 0 (prim_id _) (evF_const _ _)
    simp only [List.length_cons, List.length_nil, BEq.rfl, ite_true, and2, evF_comp, evF_pair,
      hrd, hp, hr, Option.bind_some, evF_prim, prim_and, pickRole]
    cases (d == rd && p == pos && ids.contains r) <;> rfl

/-- Each requested argument position is found by its *number* and
reading identifier. The order of the supplied position rows is irrelevant
when that information uniquely identifies the role. -/
def orderF (ids : List String) (rd : String) : Form :=
  .comp (.prim "concat") (listF ((List.range ids.length).map fun i =>
    firstF (placedF ids rd (toString (i+1)))))

theorem order_valid (pos : Rows) (ids : List String) (rd : String) :
    evF (orderF ids rd) (rowsObj pos) = some (row (seedOrder pos ids rd)) := by
  let hit := fun i : Nat => pos.findSome? (pickRole ids rd (toString (i+1)))
  let part := fun i => (hit i).toList.map Obj.a
  rw [orderF, evF_comp, evF_listF, List.mapM_map, mapM_some _ (Obj.q ∘ part) _ (by
    intro i _
    apply first_valid pos _ (placed_valid ids rd (toString (i+1)))
    intro xs v h
    unfold pickRole at h
    split at h
    · split at h <;> first | contradiction | exact h
    · contradiction), Option.map_some, Option.bind_some, ← List.map_map, evF_prim, prim_concat]
  change some (.q _) = some (row ((List.range ids.length).filterMap hit))
  unfold row
  congr 2
  generalize List.range ids.length = indices
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.map_cons, List.flatten_cons, ih, List.filterMap_cons]
    cases h : hit i <;> simp [part, h]

/-- Decode only an answer proved present. There is no fallback to the
reference lookups if evaluation fails. -/
private def result (r : Option α) (h : r.isSome) : α := r.get h

private theorem result_eq {r : Option α} {a : α} (h : r.isSome) (e : r = some a) :
    result r h = a := by subst r; rfl

private def player (players : Rows) (r : String) : String :=
  result ((evF (playerF r) (rowsObj players)).bind Obj.atom?) (by rw [player_valid]; rfl)

private def order (pos : Rows) (ids : List String) (rd : String) : List String :=
  result ((evF (orderF ids rd) (rowsObj pos)).bind strings?) (by
    rw [order_valid, Option.bind_some, row, strings?, List.mapM_map, mapM_atoms]
    rfl)

private theorem player_eq (players : Rows) : player players = seedPlayer players := by
  funext r
  apply result_eq
  rw [player_valid]
  rfl

private theorem order_eq (pos : Rows) : order pos = seedOrder pos := by
  funext ids rd
  apply result_eq
  rw [order_valid, Option.bind_some, row, strings?, List.mapM_map, mapM_atoms]

/-- Decode the vector without consulting the input population again. -/
def schema? : Obj → Option Schema
  | .q [members, primary, players, pos, readings, roleSpans, classes, modes] => do
    return assembleSeed (← rows? members) (← rows? primary) (← rows? readings)
      (← rows? roleSpans) (← rows? classes) (← rows? modes) (player (← rows? players))
      (order (← rows? pos))
  | _ => none

def read? (p : List Fact) := (evF tablesF (popObj (canonical p))).bind schema?

theorem read_correct (p : List Fact) : read? p = some (reflect p) := by
  rw [read?, tables_valid, Option.bind_some]
  simp only [tables, columns, List.map_cons, List.map_nil, schema?, rows_valid]
  simp only [player_eq, order_eq]
  rfl

/-- The vector and both lookup programs are executable on the
four-definition table. The registration table may be empty. -/
theorem execute (reg : Reg) (p : List Fact) :
    Den KernelBasis.table reg tablesF.toV (popObj p).toV = some (tables p).toV :=
  KernelBasis.bridge reg _ (by decide) _ _ (tables_valid p)

theorem player_run (reg : Reg) (players : Rows) (r : String) :
    Den KernelBasis.table reg (playerF r).toV (rowsObj players).toV =
      some (Obj.a (seedPlayer players r)).toV :=
  KernelBasis.bridge reg _ rfl _ _ (player_valid players r)

private theorem order_fits (ids : List String) (rd : String) : KernelBasis.fits (orderF ids rd) := by
  let step := fun i : Nat => firstF (placedF ids rd (toString (i+1)))
  suffices h : ∀ indices : List Nat, KernelBasis.fits (listF (indices.map step)) by
    exact h (List.range ids.length)
  intro indices
  induction indices with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem order_run (reg : Reg) (pos : Rows) (ids : List String) (rd : String) :
    Den KernelBasis.table reg (orderF ids rd).toV (rowsObj pos).toV =
      some (row (seedOrder pos ids rd)).toV :=
  KernelBasis.bridge reg _ (order_fits ids rd) _ _ (order_valid pos ids rd)

structure Correct : Prop where
  inventory : columns.Perm Bootstrap.vocabulary
  exactRows : ∀ reg p, Den KernelBasis.table reg tablesF.toV (popObj p).toV = some (tables p).toV
  players : ∀ reg players r, Den KernelBasis.table reg (playerF r).toV (rowsObj players).toV =
    some (Obj.a (seedPlayer players r)).toV
  placements : ∀ reg pos ids rd, Den KernelBasis.table reg (orderF ids rd).toV (rowsObj pos).toV =
    some (row (seedOrder pos ids rd)).toV
  reflects : ∀ p, read? p = some (reflect p)

theorem correct : Correct := ⟨inventory, execute, player_run, order_run, read_correct⟩

section
private def positions : Rows := [
  ["ignored", "1", "rd"], ["a", "1", "rd", "extra"], ["a", "2", "rd"],
  ["a", "1", "alt"], ["b", "1", "rd"], ["b", "2", "alt"]]

#guard order positions ["a","b"] "rd" == ["b","a"]
#guard order positions.reverse ["a","b"] "alt" == ["a","b"]
#guard player [[], ["unused"], ["First","b"], ["Second","b"]] "b" == "First"
#guard player [["First","b"]] "a" == ""
#guard read? seed.reverse == some metaSchema
end

end Core.KernelReflect
