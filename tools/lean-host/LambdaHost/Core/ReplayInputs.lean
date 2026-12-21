import LambdaHost.Core.Filing

/-! Input positions recovered from structural facts. A place describes
which rows can enter the judgment. It grants no permission to write. -/
namespace Core.Serve

/-- Semi-derived predicates accept input. A fully derived predicate has no
input place, even if its result is stored. -/
def inputPlaces (m : Bootstrap.Model) (s : CSchema) : List (String × Nat) :=
  fitPlaces s (m.fts.filterMap fun (k, ns) =>
    if (m.modes.lookup k).any (["fully-derived", "derived-and-stored"].contains ·) then none
    else some (k, ns.length))

theorem inputPlace_mode {m : Bootstrap.Model} {s : CSchema} {k : String} {n : Nat}
    (h : (k,n) ∈ inputPlaces m s) :
    (m.modes.lookup k).any (["fully-derived", "derived-and-stored"].contains ·) = false := by
  obtain ⟨⟨ft, ns⟩, _, he⟩ := List.mem_filterMap.mp (List.mem_filter.mp h).1
  dsimp only at he
  split at he
  · cases he
  · rename_i hm
    cases he
    exact Bool.eq_false_iff.mpr hm

/-- All declared supertypes participate in membership. Only the preferred
identification path determines physical grouping in the relational map. -/
def inputFiling (m : Bootstrap.Model) (places : List (String × Nat)) (ik : String) : Filing :=
  let parents := (ofType m.controls Bootstrap.sub).filterMap fun
    | [x,y] => some (x.splitOn " ", y.splitOn " ")
    | _ => none
  let values := (ofType m.controls Bootstrap.objectKind).filterMap fun
    | [x,"value"] => some (x.splitOn " ")
    | _ => none
  filing (some ik) m.fts places parents values m.independentTypes

/-- Resolve alternate event names and the subject's primary position with
the same machine reader as the authored application. Keep the unresolved
count for callers that require every transition to be executable. -/
def inputMachines (m : Bootstrap.Model) : List Machine × Nat :=
  let pairs := fun k => (ofType m.controls k).filterMap fun
    | [a,b] => some (a,b)
    | _ => none
  let fts := m.fts
  machines pairs fts (resolveEvent (fts.map Prod.fst) m.aliases)

/-- The trigger can be absorbed into either player's table or stored in
its own table. Use its primary role position in the actual SQL projection.
An unavailable place cannot be the input of a transition command. -/
def triggerColumn (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (places : List (String × Nat)) (st : Step) : Option (String × String) := do
  let ns ← fts.lookup st.k
  guard (st.pos > 0 ∧ st.pos ≤ ns.length ∧ (st.k, ns.length) ∈ places)
  let p ← Sql.projectionIn mapping.top mapping.own mapping.group st.k ns
  let col ← p.columns[st.pos - 1]?
  return (p.table, col)

theorem triggerColumn_input {mapping fts places st column}
    (h : triggerColumn mapping fts places st = some column) :
    ∃ ns, fts.lookup st.k = some ns ∧ st.pos > 0 ∧ st.pos ≤ ns.length ∧ (st.k, ns.length) ∈ places := by
  unfold triggerColumn at h
  cases he : fts.lookup st.k with
  | none => simp [he] at h
  | some ns =>
    refine ⟨ns, rfl, ?_⟩
    by_cases ok : st.pos > 0 ∧ st.pos ≤ ns.length ∧ (st.k, ns.length) ∈ places
    · exact ok
    · simp [he, guard, ok] at h
      cases h

section

-- The primary event role is second. The binding follows the relational
-- map whether either end absorbs the predicate or a separate table owns it.
private def eventColumn (group : Option Nat) (pos : Nat := 2) :=
  triggerColumn ⟨[], [], [], fun _ _ => group, id, id⟩
    [("Signal", [["Mode"], ["Gate"]])] [("Signal", 2)] ⟨"close", "open", "closed", "Signal", pos⟩

#guard eventColumn (some 1) == some (Sql.quote "Gate", Sql.quote "Gate")
#guard eventColumn (some 0) == some (Sql.quote "Mode", Sql.quote "Signal")
#guard eventColumn none == some (Sql.quote "Signal", Sql.quote "Gate")
#guard eventColumn none 0 == none
#guard eventColumn none 3 == none

end

end Core.Serve
