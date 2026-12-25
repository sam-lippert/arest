import Arest.Resource
/-! The order of an app's types: a type is a child of the types it is a function to. Types without a parent stand first,
and each other type stands below its parents. The screens open on the first rank, and the diagram draws every rank as a
row. -/
namespace Arest

/-- The entity types an app shows. -/
def shownTypes (l : Live) : List Nat := (List.range l.a.s.types.size).filter fun t =>
  let o := l.a.s.types[t]!
  !o.isValue && !o.isMeta && (l.a.s.facts.zipIdx.any fun (f, i) => l.a.m.used[i]! && f.kind == .said && f.players.any fun p => p == t || l.a.s.isSub t p)

/-- Each function between two types: the child, the parent and the fact type. -/
def childEdges (l : Live) : List (Nat × Nat × Nat) := Id.run do
  let s := l.a.s
  let mut out := []
  for f in [0:s.facts.size] do
    let ft := s.facts[f]!
    if !l.a.m.used[f]! || ft.kind != .said || ft.players.size != 2 || ft.mark.derived && !ft.mark.entered then continue
    for r in [0, 1] do
      let c := ft.players[r]!
      let p := ft.players[1-r]!
      if c != p && !s.types[c]!.isValue && !s.types[p]!.isValue && l.a.m.uniq[f]!.any (·.1 == [r]) && !l.a.m.uniq[f]!.any (·.1 == [1-r]) then
        out := out ++ [(c, p, f)]
  return out

/-- The ranks, by taking away the types without a parent until none is left; those on a cycle share the last. -/
def ranks (l : Live) : List (List Nat) := Id.run do
  let ts := shownTypes l
  let edges := childEdges l
  let mut left := ts
  let mut out := []
  let mut going := true
  while going && !left.isEmpty do
    let free := left.filter fun t => !(edges.any fun (c, p, _) => c == t && p != t && left.contains p)
    if free.isEmpty then out := out ++ [left]; left := []; going := false
    else out := out ++ [free]; left := left.filter (!free.contains ·)
  return out

/-- A drawing: boxes with their lines of text, and lines between them, in units of a character's height. -/
structure Box where
  title : String
  lines : Array String
  to : String := ""
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  deriving Inhabited

structure Edge where
  from' : Nat
  to' : Nat
  title : String
  deriving Inhabited

structure Drawing where
  w : Nat := 0
  h : Nat := 0
  boxes : Array Box := #[]
  edges : Array Edge := #[]
  deriving Inhabited

/-- The schema's diagram: ranks are rows, types are cells with their fields, and the functions between types are lines.
Sizes are in pixels for a line of 18. -/
def diagram (l : Live) (width : Nat := 1100) : Drawing := Id.run do
  let s := l.a.s
  let mut d : Drawing := { w := width }
  let mut at' : List (Nat × Nat) := []
  let mut y := 16
  for row in ranks l do
    let mut x := 16
    let mut tall := 0
    for t in row do
      let lines := ((rolesFor l t).filterMap fun (f, r) =>
        let ft := s.facts[f]!
        if determines l f r && (ft.players[r]! == t) then
          let must := l.a.m.must[f]!.any (·.1 == r)
          some (otherLabel l f r ++ (if must then "" else " ?") ++ (if ft.mark.derived && !ft.mark.entered then " *" else ""))
        else none).toArray
      let longest := lines.foldl (fun n x => max n x.length) (s.tname t).length
      let w := max 120 (longest * 8 + 24)
      let h := 34 + lines.size * 18 + (if lines.isEmpty then 0 else 8)
      if x > 16 && x + w > width then x := 16; y := y + tall + 28; tall := 0
      at' := (t, d.boxes.size) :: at'
      d := { d with boxes := d.boxes.push { title := s.tname t, lines, to := "/" ++ plural (s.tname t), x, y, w, h }, w := max d.w (x + w + 16) }
      x := x + w + 32
      tall := max tall h
    y := y + tall + 48
  let box := fun (t : Nat) => (at'.find? (·.1 == t)).map (·.2)
  for (c, p, f) in childEdges l do
    if let (some a, some b) := (box c, box p) then d := { d with edges := d.edges.push { from' := a, to' := b, title := s.facts[f]!.text s } }
  -- what many share with many
  for f in [0:s.facts.size] do
    let ft := s.facts[f]!
    if l.a.m.used[f]! && ft.kind == .said && !hidden l.a f && ft.players.size == 2 && !(determines l f 0) && !(determines l f 1) then
      if let (some a, some b) := (box ft.players[0]!, box ft.players[1]!) then d := { d with edges := d.edges.push { from' := a, to' := b, title := ft.text s } }
  for t in shownTypes l do
    for u in s.types[t]!.supers do
      if let (some a, some b) := (box t, box u) then d := { d with edges := d.edges.push { from' := a, to' := b, title := s!"{s.tname t} is a {s.tname u}" } }
  return { d with h := y }

end Arest
