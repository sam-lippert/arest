import Lean
import Ast.Say
import Ast.English.Rules
/-! Sentences as commands of Lean. A sentence begins with a capital, or with the mark of a derived fact type, and goes on to its full stop.
The program's own reader makes the object of it, and the statement is built from that object:

    entity type, value type     a type
    fact type                   what makes a fact of things of its types
    constraint, rule            a proposition about a population
    fact                        that the population has it

A statement is said again from the proposition itself, and the sentence has to come out. And that it is what the object says, by the
statement of the kind that `Ast.Says.Kinds` proves of what runs, is a theorem beside it, `«sentence».stands`. -/
namespace Ast.English
open Lean Elab Command Meta Parser
open Lean.Parser.Term (bracketedBinderF)

/-! ### The syntax -/

/-- The characters up to the full stop, which is one that nothing else follows directly, and the marks behind it. -/
partial def toStop (c : ParserContext) (quote : Option Char) (i : String.Pos.Raw) : Option String.Pos.Raw :=
  if c.atEnd i then none else
  let ch := c.get i
  let j := c.next i
  match quote with
  | some q => toStop c (if ch == q then none else quote) j
  | none =>
    if ch == '\'' && !(c.get j).isWhitespace && (i == 0 || (c.get (c.prev i)).isWhitespace) then toStop c (some '\'') j
    else if ch == '.' && (c.atEnd j || (c.get j).isWhitespace) then some (marks j j) else toStop c none j
where marks (stop i : String.Pos.Raw) : String.Pos.Raw :=
  if c.atEnd i then stop else
  let ch := c.get i
  if ch == ' ' then marks stop (c.next i) else if ch == '*' || ch == '+' then marks (c.next i) (c.next i) else stop

/-- Nothing but space stands before this on its line. -/
partial def startsLine (c : ParserContext) (i : String.Pos.Raw) : Bool :=
  i == 0 || (let j := c.prev i; let ch := c.get j; ch == '\n' || (ch == ' ' && startsLine c j))

def sentenceFn : ParserFn := rawFn (trailingWs := true) fun c s =>
  let ch := c.get s.pos
  if c.atEnd s.pos || !(ch.isUpper || ch == '*' || ch == '+') || !startsLine c s.pos then s.mkUnexpectedError "a sentence begins with a capital"
  else match toStop c none s.pos with
    | some i => s.setPos i
    | none => s.mkUnexpectedError "a sentence ends with a full stop"
def words : Parser := { fn := sentenceFn }
@[combinator_parenthesizer words] def words.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter words] def words.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous
@[command_parser] def english := leading_parser words

instance : Inhabited Said := ⟨{ d := .empty, schema := .empty }⟩
/-- What the sentences before this one said, as the program holds it. -/
initialize said : EnvExtension Said ← registerEnvExtension (pure { d := .empty, schema := .empty })

/-! ### From an object to its statement -/

def nameOf (o : Ob) : Name := .mkSimple o.shown
def population : Ident := mkIdent `P
def typeId (t : Ob) : Ident := mkIdent (nameOf t)
/-- What says of a thing that it is there. -/
def isThere (t : Ob) : Ident := mkIdent (nameOf t ++ `fact)
def letter (i : Nat) : Ident :=
  let ls := ["x", "y", "z", "u", "v", "w"]
  mkIdent (.mkSimple (ls[i]?.getD s!"x{i}"))

structure Var where
  id : Ident
  type : Ob
  deriving Inhabited
abbrev Vars := Array Var

variable (w : World)

def binders (vs : List Var) : TSyntaxArray ``Lean.Parser.Term.bracketedBinder :=
  (vs.map fun v => (Unhygienic.run `(bracketedBinderF| ($(v.id) : $(typeId v.type))))).toArray
def allOf (vs : List Var) (b : Term) : MacroM Term := do
  match vs with
  | [] => return b
  | _ => let bs := binders vs; `(∀ $bs*, $b)
def someOf (vs : List Var) (b : Term) : MacroM Term :=
  vs.foldrM (fun v b => `(∃ $(v.id):ident : $(typeId v.type), $b)) b
def andOf : List Term → MacroM Term
  | [] => `(True)
  | [a] => return a
  | a :: as => do `($a ∧ $(← andOf as))

def termOf (vs : Vars) (t : Ob) : MacroM Term :=
  if t.atomic then return (vs[t.number - 1]!).id
  else let c := Syntax.mkStrLit (t.part 2).shown; `(Entity.of (.atom $c))
def fact (f : Ob) (ts : List Term) : MacroM Term := do
  let ts := ts.toArray
  if (w.schema.rows "Object Type" [(1, f)]).isEmpty then `($population ($(typeId f) $ts*)) else `($population ($(isThere f) $ts*))

/-- The statement of legs, and the variables that there are after them. A new variable is said to be where it comes up first. -/
partial def path (ts : List Ob) (vs : Vars) (legs : List Ob) : MacroM (List Term) :=
  legs.mapM fun leg => do
    let kind := (w.look (leg.part 1)).kind
    if kind == "count" then
      let over := (leg.part 3).items
      let body ← andOf (← path ts vs (leg.part 4).items)
      match over with
      | [x] => `(Count (obj $(← termOf vs (leg.part 2))) fun ($((vs[x.number - 1]!).id):ident : $(typeId (vs[x.number - 1]!).type)) => $body)
      | _ => Macro.throwError "a count of more than one thing together"
    else if kind == "none" then
      let shared := (leg.part 3).items
      let inner := (leg.part 2).items
      let own := (inner.flatMap fun l => l.items.tail).filter fun t => t.atomic && !member t shared
      let own := (distinct own).map fun t => vs[t.number - 1]!
      `(¬ $(← someOf own (← andOf (← path ts vs inner))))
    else fact w (leg.part 1) (← leg.items.tail.mapM (termOf vs))

/-- The variables that the legs of a path bring up by themselves, and not only within a count or a negation. -/
def upIn (legs : List Ob) : List Ob := distinct (legs.flatMap fun leg => speaks (w.look (leg.part 1)) leg)

def varsOf (ts : List Ob) (from' : Nat := 0) : List Var := ts.zipIdx.map fun (t, i) => ⟨letter (from' + i), t⟩

/-- The statement of an object, by its kind. `P` is the population. -/
partial def statement (name o : Ob) : MacroM Term := do
  let p := o.part 2
  let ts := w.typesOf p
  match o.kind with
  | "uniqueness" =>
    let keys := (o.part 3).items.map (·.number)
    let vs := varsOf ts
    let others := vs.zipIdx.filter fun (_, i) => !keys.contains (i + 1)
    let new : List (Nat × Var) := others.zipIdx.map fun ((v, i), j) => (i, { v with id := letter (vs.length + j) })
    let again := vs.zipIdx.map fun (v, i) => ((new.find? fun (q : Nat × Var) => q.1 == i).map fun (q : Nat × Var) => q.2).getD v
    let same ← (others.zip new).mapM fun p => `($(p.1.1.id) = $(p.2.2.id))
    let a ← fact w p (vs.map (·.id))
    let b ← fact w p (again.map (·.id))
    allOf (vs ++ new.map (·.2)) (← `($a → $b → $(← andOf same)))
  | "mandatory" =>
    let x : Var := ⟨letter 0, p⟩
    let alts ← (o.items.drop 2).mapM fun a => do
      let ts := w.typesOf (a.part 1)
      let vs := (varsOf ts 1).zipIdx.map fun (v, i) => if i + 1 == (a.part 2).number then x else if i + 1 < (a.part 2).number then v else { v with id := letter i }
      someOf ((vs.zipIdx.filter fun (_, i) => i + 1 != (a.part 2).number).map (·.1)) (← fact w (a.part 1) (vs.map (·.id)))
    let rec either : List Term → MacroM Term
      | [] => `(False) | [a] => return a | a :: as => do `($a ∨ $(← either as))
    allOf [x] (← `($(← fact w p [x.id]) → $(← either alts)))
  | "one" => do
    let k := (o.part 3).part 1
    let must ← statement name (.ofList ["mandatory", (ts[k.number - 1]?).getD .nil, .ofList [p, k]])
    `($must ∧ $(← statement name (.ofList ["uniqueness", p, o.part 3])))
  | "irreflexive" =>
    let x : Var := ⟨letter 0, ts.headD .nil⟩
    allOf [x] (← `(¬ $(← fact w p [x.id, x.id])))
  | "never" =>
    let vs := varsOf ts
    allOf vs (← `(¬ $(← fact w p (vs.map (·.id)))))
  | "rule" =>
    let some row := (w.schema.rows "Rule" [(1, name)]).head? | Macro.throwError "a rule of no fact type"
    let f := row.part 2
    let heads := (o.part 2).items
    let legs := (o.part 3).items
    let types := typesIn w 20 [] (.ofList (f :: heads) :: legs)
    let vs := varsOf types
    let arr := vs.toArray
    let own := (upIn w legs).filter fun v => !member v heads
    let body ← andOf (← path w types arr legs)
    allOf ((distinct heads).map fun h => arr[h.number - 1]!) (← `($(← fact w f (← heads.mapM (termOf arr))) ↔ $(← someOf (own.map fun v => arr[v.number - 1]!) body)))
  | k => Macro.throwError s!"no statement for {k}"

/-! ### That the statement is the one of the kind -/

partial def literal (constant : Bool) (o : Ob) : MacroM Term := do
  if o.atomic then
    if !constant && o.number != 0 then `(Ast.role $(Syntax.mkNumLit (toString o.number))) else `(Ast.Obj.atom $(Syntax.mkStrLit o.shown))
  else
    let xs ← o.items.toArray.mapM (literal ((o.part 1).is "CONST"))
    `(Ast.Obj.seq [$xs,*])
def numeral (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩

/-- The names that legs speak of, one within another. -/
partial def names (legs : List Ob) : List Ob := legs.flatMap fun leg =>
  let kind := (w.look (leg.part 1)).kind
  if kind == "none" then names (leg.part 2).items else if kind == "count" then names (leg.part 4).items
  else if kind == "other" then [] else [leg.part 1]
/-- What the general theorem of the kind says of this object, and the names that it speaks of. `M` is what a state holds. -/
def general (name o : Ob) : MacroM (Term × List Ob) := do
  let P := mkIdent `M.P
  let p := o.part 2
  let n := numeral (w.typesOf p).length
  let unique ← `(Ast.Unique $P $(← literal false p) $n [$((o.part 3).items.toArray.map fun k => numeral k.number),*])
  let must (t : Ob) (as : List Ob) : MacroM Term := do
    let as ← as.toArray.mapM fun a => do `(($(← literal false (a.part 1)), $(numeral (w.typesOf (a.part 1)).length), $(numeral (a.part 2).number)))
    `(Ast.Mandatory $P $(← literal false t) [$as,*])
  match o.kind with
  | "uniqueness" => return (unique, [p])
  | "mandatory" => return (← must p (o.items.drop 2), p :: (o.items.drop 2).map (·.part 1))
  | "one" =>
    let k := (o.part 3).part 1
    let t := ((w.typesOf p)[k.number - 1]?).getD .nil
    return (← `($(← must t [.ofList [p, k]]) ∧ $unique), [t, p])
  | "irreflexive" => return (← `(Ast.Irreflexive $P $(← literal false p)), [p])
  | "never" => return (← `(Ast.Never $P $(← literal false p) $n), [p])
  | _ =>
    let some row := (w.schema.rows "Rule" [(1, name)]).head? | Macro.throwError "a rule of no fact type"
    let f := row.part 2
    let legs := (o.part 3).items
    return (← `(Ast.Defined $(mkIdent `M) $(← literal false f) $(numeral (o.part 2).items.length) $(← literal false o)), f :: distinct (names w legs))

/-! ### From a statement to its object -/

/-- The variables so far, each with its number. -/
abbrev Scope := Array FVarId
partial def termIn (vs : Scope) (e : Expr) : MetaM Ob := do
  let e := e.consumeMData
  if let .fvar v := e then
    let some i := vs.findIdx? (· == v) | throwError "a variable that nothing brings up"
    return .ofNat (i + 1)
  if e.isAppOf ``Entity.of then
    if let some (Expr.lit (.strVal s)) := (e.appArg!.getAppArgs)[0]? then return .ofList ["CONST", .ofText s]
  if e.isAppOf ``Entity.obj then return ← termIn vs e.appArg!
  throwError "what is {e}?"
/-- `P f`, as a leg. -/
def legIn (P : FVarId) (vs : Scope) (e : Expr) : MetaM Ob := do
  let .app (.fvar p) f := e.consumeMData | throwError "no fact: {e}"
  unless p == P do throwError "no fact: {e}"
  let .const n _ := f.getAppFn | throwError "no fact: {e}"
  let n := if n.getString! == "fact" then n.getPrefix else n
  let args ← f.getAppArgs.toList.mapM (termIn vs)
  return .ofList (.ofText n.getString! :: args)

/-- The legs that a proposition says of the variables, and those that it brings up. -/
partial def pathIn (P : FVarId) (vs : Scope) (e : Expr) (k : Array FVarId → List Ob → MetaM α) : MetaM α := do
  let e := e.consumeMData
  if e.isAppOf ``Exists then
    lambdaBoundedTelescope e.appArg! 1 fun xs b => pathIn P (vs.push xs[0]!.fvarId!) b k
  else if e.isAppOf ``And then
    pathIn P vs e.appFn!.appArg! fun vs xs => pathIn P vs e.appArg! fun vs ys => k vs (xs ++ ys)
  else if e.isAppOf ``Count then
    let args := e.getAppArgs
    let r ← termIn vs args[2]!
    lambdaBoundedTelescope args[3]! 1 fun xs b => do
      let x := xs[0]!.fvarId!
      let inner := vs.push x
      pathIn P inner b fun vs' legs => do
        let over := Ob.ofNat inner.size
        let shared := (distinct (legs.flatMap fun l => l.items.tail.filter (·.atomic))).filter fun t => t.number ≤ vs.size && !(t == r)
        k vs' [.ofList ["count", r, .ofList [over], .ofList legs, .ofList shared]]
  else k vs [← legIn P vs e]

/-- The object that a proposition about a population is the statement of, and the fact type that it gives if it is a rule. -/
partial def objectOf (e : Expr) : MetaM (Ob × Ob) := lambdaBoundedTelescope e 1 fun ps e => do
  let P := ps[0]!.fvarId!
  if e.isAppOf ``And then
    let (a, _) ← objectOf (← mkLambdaFVars ps e.appFn!.appArg!)
    let (b, _) ← objectOf (← mkLambdaFVars ps e.appArg!)
    unless a.kind == "mandatory" && b.kind == "uniqueness" do throwError "no sentence says both"
    return (.ofList ["one", b.part 2, b.part 3], .nil)
  forallTelescope e fun xs c => do
    let mut vs := #[]
    let mut hyps := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then hyps := hyps.push t else vs := vs.push x.fvarId!
    let c := c.consumeMData
    if c.isAppOf ``Iff then
      let head ← legIn P vs c.appFn!.appArg!
      return ← pathIn P vs c.appArg! fun vs legs => return (.ofList ["rule", .ofList head.items.tail, .ofList legs, .ofNat vs.size], head.part 1)
    if c.isAppOf ``Not then
      let leg ← legIn P vs c.appArg!
      match leg.items.tail with
      | [a, b] => if a == b then return (.ofList ["irreflexive", leg.part 1], .nil)
      | _ => pure ()
      return (.ofList ["never", leg.part 1], .nil)
    if hyps.size == 2 then
      let a ← legIn P vs hyps[0]!
      let b ← legIn P vs hyps[1]!
      let keys := ((a.items.tail.zip b.items.tail).zipIdx.filter fun ((x, y), _) => x == y).map fun (_, i) => Ob.ofNat (i + 1)
      return (.ofList ["uniqueness", a.part 1, .ofList keys], .nil)
    if hyps.size == 1 then
      let t ← legIn P vs hyps[0]!
      return ← pathIn P vs c fun _ legs => do
        let [leg] := legs | throwError "no sentence says this"
        let some r := (leg.items.tail.zipIdx.find? fun (x, _) => x == .ofNat 1) | throwError "nothing of the type is spoken of"
        return (.ofList ["mandatory", t.part 1, .ofList [leg.part 1, .ofNat (r.2 + 1)]], .nil)
    let leg ← legIn P vs c
    return (.ofList ("holds" :: leg.items), .nil)

/-- The sentence that says what the proposition of this name says. -/
def sentenceOf (n : Name) : MetaM String := do
  let some v := (← getConstInfo n).value? | throwError "{n} has no statement"
  let (o, f) ← objectOf v
  let x := said.getState (← getEnv)
  let w : World := { d := x.d, schema := x.schema, file := .empty, old := .empty }
  if o.kind == "holds" then return sayFactOf w (o.part 2) ((o.items.drop 2).map (·.part 2))
  let mark := match w.schema.rows "Fact Type" [(1, f)] with | r :: _ => r.part 2 | [] => .nil
  return marked mark (tells o w f) ++ "."

/-! ### The command -/

def rowsNew (was now : Store) (t : String) : List Ob := (now.rows t []).drop (was.rows t []).length
def docOf (s : String) : TSyntax ``Lean.Parser.Command.docComment := mkNode ``Lean.Parser.Command.docComment #[mkAtom "/--", mkAtom (s ++ " -/")]

@[command_elab english] def elabEnglish : CommandElab := fun stx => do
  let text := (stx[0].getAtomVal.trimAscii).toString
  let was := said.getState (← getEnv)
  let now := take' { was with facts := [], unread := [] } text
  unless now.unread.isEmpty do throwError "nothing is read from this"
  modifyEnv (said.setState · now)
  let w : World := { d := now.d, schema := now.schema, file := .empty, old := .empty }
  let define (name : String) (s : Term) : CommandElabM Unit := do
    let id := mkIdent (.mkSimple name)
    elabCommand (← `(command| def $id ($population : Ast.Population) : Prop := $s))
    let again ← liftTermElabM (sentenceOf ((← getCurrNamespace) ++ .mkSimple name))
    unless again == name do throwError "the statement says: {again}"
  let stands (name o : Ob) : CommandElabM Unit := do
    let (says, ns) ← liftMacroM (general w name o)
    let idOf := fun (n : Ob) => if (w.schema.rows "Object Type" [(1, n)]).isEmpty then typeId n else isThere n
    let plain ← liftMacroM (ns.toArray.mapM fun n => do `(Ast.Plain $(mkIdent `M) $(← literal false n)))
    let hs : Array Ident := plain.zipIdx.map fun (_, i) => mkIdent (.mkSimple s!"h{i}")
    let bs ← (hs.zip plain).mapM fun (h, p) => `(bracketedBinderF| ($h : $p))
    let known : Array Ident := #[typeId name, mkIdent `k] ++ ns.toArray.map idOf ++ hs
    let ls ← known.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
    elabCommand (← `(command| theorem $(mkIdent (nameOf name ++ `stands)) ($(mkIdent `M) : Ast.Meaning) ($(mkIdent `k) : Ast.Kinds $(mkIdent `M)) $bs* :
      $(typeId name) $(mkIdent `M.population) ↔ $says := by stands [$ls,*]))
  for row in rowsNew was.schema now.schema "Object Type" do
    let T := typeId (row.part 1)
    let parts := match (row.part 5).items with | [] => ["value"] | ps => ps.map (·.shown)
    let [part] := parts | throwError "a type that several parts identify"
    let part := mkIdent (.mkSimple part)
    elabCommand (← `(command| structure $T where $part:ident : Ast.Obj))
    let n := Syntax.mkStrLit (row.part 1).shown
    elabCommand (← `(command| instance : Ast.Entity $T := ⟨fun x => $(mkIdent (nameOf (row.part 1) ++ part.getId)) x, fun o => ⟨o⟩, fun _ => rfl, fun _ => rfl⟩))
    elabCommand (← `(command| def $(isThere (row.part 1)) (x : $T) : Ast.Fact := ⟨.atom $n, [Ast.obj x]⟩))
  for row in rowsNew was.schema now.schema "Fact Type" do
    let vs := varsOf (w.schema.rolesOf (row.part 1))
    let n := Syntax.mkStrLit (row.part 1).shown
    let bs := binders vs
    let xs ← vs.toArray.mapM fun v => `(Ast.obj $(v.id))
    elabCommand (← `(command| def $(typeId (row.part 1)) $bs* : Ast.Fact := ⟨.atom $n, [$xs,*]⟩))
  for row in rowsNew was.schema now.schema "Constraint" ++ rowsNew was.schema now.schema "Rule" do
    define (row.part 1).shown (← liftMacroM (statement w (row.part 1) (w.look (row.part 1))))
    stands (row.part 1) (w.look (row.part 1))
  for f in now.facts do
    define text (← liftMacroM (fact w (f.part 2) (← liftMacroM ((f.part 3).items.mapM fun v => termOf #[] (.ofList ["CONST", v])))))

/-- `#say name` says the statement as a sentence. -/
elab "#say " n:ident : command => do logInfo (← liftTermElabM (do sentenceOf (← realizeGlobalConstNoOverloadWithInfo n)))

end Ast.English
