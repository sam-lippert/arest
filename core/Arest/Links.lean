import Arest.Store
/-! What an instance offers: the transitions that leave the status it stands in. -/
namespace Arest

/-- An instance: its type and its identifier. -/
structure Entity where
  type : Nat
  id : String
  deriving Inhabited, BEq, Repr

structure Action where
  machine : Machine
  move : Transition
  /-- the roles that the request supplies, each with the value the store already gives it -/
  asks : List (Nat × Option String) := []
  deriving Inhabited

def statusOf (l : Live) (m : Machine) (id : String) : IO (Option String) := do
  let q := ask l.a { vars := l.a.s.facts[m.status]!.players, clauses := [.fact m.status [.var 0, .var 1]] } [0] [1] (some 1)
  return ((← answer l.db q (splitId (width l.a m.type) id))[0]?).bind List.head?

/-- Whether a guard holds of an instance. -/
def guardHolds (l : Live) (m : Machine) (g : Nat) (id : String) : IO Bool := do
  let ps := l.a.s.facts[g]!.players
  let some r := places l.a.s g m.type | return false
  let q := ask l.a { vars := ps, clauses := [.fact g ((List.range ps.size).map .var)] } [r] [] (some 1)
  return !(← answer l.db q (splitId (width l.a m.type) id)).isEmpty

/-- The one value that the store has for a type by a function of the instance, where there is just one. -/
def bound (l : Live) (e : Entity) (t : Nat) : IO (Option String) := do
  let s := l.a.s
  let mut got : List String := []
  for f in [0:s.facts.size] do
    let ft := s.facts[f]!
    if ft.kind != .said || ft.players.size != 2 then continue
    for r in [0, 1] do
      if s.isSub e.type ft.players[r]! && ft.players[1-r]! == t && l.a.m.uniq[f]!.any (·.1 == [r]) then
        let q := ask l.a { vars := ft.players, clauses := [.fact f [.var 0, .var 1]] } [r] [1-r] (some 1)
        for row in ← answer l.db q (splitId (width l.a e.type) e.id) do
          got := got ++ row
  return if got.eraseDups.length == 1 then got.head? else none

/-- The transitions an instance may take now. -/
def actions (l : Live) (e : Entity) : IO (Array Action) := do
  let mut out := #[]
  for m in l.a.s.machines do
    if !(l.a.s.isSub e.type m.type || l.a.s.isSub m.type e.type) then continue
    let some now ← statusOf l m e.id | continue
    for t in m.transitions do
      if t.source != now then continue
      let mut open' := true
      for g in t.guards do if !(← guardHolds l m g e.id) then open' := false
      if !open' then continue
      let ps := l.a.s.facts[t.trigger]!.players
      let mut asks := []
      for r in [0:ps.size] do if r != t.role then asks := asks ++ [(r, ← bound l e ps[r]!)]
      out := out.push { machine := m, move := t, asks }
  return out

/-- Takes a transition: its event is said, with what the request supplies. -/
def submit (l : Live) (e : Entity) (name : String) (told : List (Nat × String)) : IO Outcome := do
  let some a := (← actions l e).find? (·.move.name == name) | do
    let mut now := ""
    for m in l.a.s.machines do
      if l.a.s.isSub e.type m.type then if let some x ← statusOf l m e.id then now := x
    return { broken := #[{ text := s!"{name} is not a next step of {l.a.s.tname e.type} '{e.id}'" ++ (if now == "" then "." else s!", which is in Status '{now}'.") }] }
  let ps := l.a.s.facts[a.move.trigger]!.players
  let mut args : List String := []
  for r in [0:ps.size] do
    if r == a.move.role then args := args ++ [e.id]
    else match (told.find? (·.1 == r)).map (·.2) with
      | some v => args := args ++ [v]
      | none => match (a.asks.find? (·.1 == r)).bind (·.2) with
        | some v => args := args ++ [v]
        | none => return { broken := #[{ text := s!"{name} asks for {l.a.s.tname ps[r]!}." }] }
  step l #[{ f := a.move.trigger, args }] #[]

end Arest
