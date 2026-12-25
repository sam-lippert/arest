import Arest.Load
import Arest.Probe
/-! The machines that the readings say, as facts about the app: a machine for an object type, its transitions, and the
fact type that triggers each. Where an instance stands is a fact about the instance. -/
namespace Arest

def factNamed (s : Schema) (key : String) : Option Nat := s.facts.findIdx? fun f => f.isMeta && f.key == key

/-- What the readings say of a metamodel fact type, as its arguments. -/
def saidOf (s : Schema) (key : String) : List (List String) := match factNamed s key with
  | some f => (s.saidMeta.toList.filter (·.f == f)).map (·.args)
  | none => []

/-- The fact type a text reads, declared where the text is all that speaks of it. -/
def factOfText (text : String) : R (Option Nat) := do
  let st ← get
  let toks := ((Scan.sentences "" text)[0]?.map (·.toks)).getD #[]
  let xs := st.v.items toks
  let ms := st.v.tree.walk xs 0 0 #[] []
  match ms.findSome? fun m => if m.next == xs.size then (bestFact st.s m).map (·.1) else none with
  | some f => return some f
  | none =>
    -- a fact type may be named by its key
    if let some f := st.v.keys[text]? then return some f
    if isFactDecl xs then declareFact xs {} else return none

def places (s : Schema) (f t : Nat) : Option Nat := s.facts[f]!.players.findIdx? fun p => s.isSub t p || s.isSub p t

def readMachines : R Unit := do
  let s := (← get).s
  for m in saidOf s "StateMachineDefinitionIsForObjectType" do
    let [d, tn] := m | continue
    let some t := (← get).v.names[tn]? | continue
    let first := (saidOf s "StatusIsInitialInStateMachineDefinition").filterMap fun
      | [x, y] => if y == d then some x else none | _ => none
    let last := (saidOf s "StatusIsTerminalInStateMachineDefinition").filterMap fun
      | [x, y] => if y == d then some x else none | _ => none
    let mut ts : Array Transition := #[]
    let defined := (saidOf s "TransitionIsDefinedInStateMachineDefinition").filterMap fun
      | [x, y] => some (x, y) | _ => none
    -- a transition that no machine is said to define belongs to the one whose statuses it leaves
    let mut names := (defined.filter (·.2 == d)).map (·.1)
    let loose := (saidOf s "TransitionIsFromStatus").filterMap fun
      | [n, a] => if defined.any (·.1 == n) then none else some (n, a) | _ => none
    let mut reached := first
    for _ in loose do
      for (n, a) in loose do
        if reached.contains a && !names.contains n then
          names := names ++ [n]
          reached := reached ++ (saidOf s "TransitionIsToStatus").filterMap fun | [m, b] => if m == n then some b else none | _ => none
    for n in names do
      let to' := (saidOf s "TransitionIsToStatus").filterMap fun | [a, b] => if a == n then some b else none | _ => none
      let from' := (saidOf s "TransitionIsFromStatus").filterMap fun | [a, b] => if a == n then some b else none | _ => none
      let mut guards := []
      for g in saidOf s "GuardGuardsTransition" do
        if let [gn, tn] := g then if tn == n then
          for r in saidOf s "GuardReferencesFactType" do
            if let [gn', ft] := r then if gn == gn' then
              if let some f := ← factOfText ft then guards := guards ++ [f]
      for e in saidOf s "TransitionIsTriggeredByEventType" do
        let [n', ev] := e | continue
        if n' != n then continue
        let some f := ← factOfText ev | continue
        -- the subject takes the role of its own type before that of a kind of it
        let st ← get
        let role := (st.s.facts[f]!.players.findIdx? (· == t)).orElse fun _ => places st.s f t
        let some role := role | continue
        for a in from' do for b in to'.take 1 do
          ts := ts.push { name := n, source := a, target := b, trigger := f, role, guards }
    let targets := ts.toList.map (·.target)
    let first := first.head?.orElse fun _ => (ts.toList.map (·.source)).find? (!targets.contains ·)
    let some initial := first | continue
    let status ← typeNamed "Status"
    let r : Reading := { words := #["", "is currently in", ""], adjs := #["", ""], order := #[0, 1] }
    let f ← factType #[(r, [noun, "is", "currently", "in", noun])] #[t, status] {} (.status t)
    modify fun st =>
      let two : Path := { vars := #[t, status, status], clauses := [.fact f [.var 0, .var 1], .fact f [.var 0, .var 2], .cmp .ne (.var 1) (.var 2)] }
      let c : Constraint := { text := s!"Each {tn} is currently in at most one Status.", shape := .unique f [0], denials := [two] }
      { st with s := { st.s with constraints := st.s.constraints.push c
                                 machines := st.s.machines.push { type := t, initial, terminal := last, status := f, transitions := ts } } }

/-- Who plays a role is of the role's type: where the type is defined, its definition must hold. -/
def roleTypes : R Unit := do
  let s := (← get).s
  let mut rules : HashMap Nat String := {}
  for r in s.rules do rules := rules.insertIfNew r.head r.text
  let mut out := #[]
  for (f, i) in s.facts.zipIdx do
    if f.isMeta || f.mark.derived then continue
    match f.kind with
    | .said | .status _ =>
      for (p, j) in f.players.zipIdx do
        if let some text := rules[s.isA[p]!]? then
          let vars := f.players
          let denial : Path := { vars, clauses := [.fact i ((List.range vars.size).map .var), .no [] [.fact s.isA[p]! [.var j]]] }
          out := out.push ({ text, shape := .subtype p, denials := [denial] } : Constraint)
    | _ => pure ()
  modify fun st => { st with s := { st.s with constraints := st.s.constraints ++ out } }

/-- What a rule makes itself, a count or a sum, is a value of its role's type. -/
def madeValues : R Unit := modify fun st =>
  let s := st.s
  let limited := s.constraints.toList.filterMap fun c => match c.shape with | .values t rs => some (t, rs) | _ => none
  let denials := fun (t : Nat) (rs : List Range) => s.rules.toList.flatMap fun r =>
    let own := r.body.clauses.flatMap fun
      | .calc _ _ (some (.var v)) | .agg _ _ _ _ (.var v) => [v]
      | _ => []
    (r.args.zip s.facts[r.head]!.players.toList).filterMap fun (x, p) =>
      if s.isSub p t && (match x with | .lit _ => true | .var v => own.contains v) then
        some ({ r.body with clauses := r.body.clauses ++ rs.map fun q => .no [] (q.holds x) } : Path) else none
  if limited.isEmpty then st else
  { st with s := { s with constraints := s.constraints.map fun c => match c.shape with
      | .values t rs => { c with denials := denials t rs }
      | _ => c } }

/-- A schema out of the metamodel's readings and the app's. -/
def compileReadings (metamodel : Array Sentence) (app : Array Sentence) : St :=
  let (_, st) := (readSentences metamodel).run { emptySt with inMeta := true }
  let (_, st) := (do readSentences app; readMachines; roleTypes; madeValues : R Unit).run { st with inMeta := false }
  st

end Arest
