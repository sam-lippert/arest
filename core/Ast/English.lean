import Lean
import Ast.Say
import Ast.English.Rules
/-! "Readings are statements" (AREST, section 1): sentences as commands of Lean. A sentence begins with a capital, or with the mark of
a derived fact type, and goes on to its full stop. The program's own reader makes the object of it, and the statement is built from that
object:

    entity type, value type     a type, and a subtype the type above it with a predicate of its own
    fact type                   what makes a fact of things of its types
    constraint                  a proposition about a population, also where it supplies the facts that it asks for
    fact                        that the population has it

An object is made again from the proposition itself, and has to give the sentence that the first one gives. And that the proposition is
what the object says, by the statement of its kind (Lemma 2, `Ast.Says`), is a theorem beside it, `«sentence».stands`. -/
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

/-- The variables that the legs of a path bring up by themselves, and not only within a count or a negation. -/
def upIn (legs : List Ob) : List Ob := distinct (legs.flatMap fun leg => speaks (w.look (leg.part 1)) leg)

def varsOf (ts : List Ob) (from' : Nat := 0) : List Var := ts.zipIdx.map fun (t, i) => ⟨letter (from' + i), t⟩

mutual
/-- The statement of legs, whose variables are these. -/
partial def path (ts : List Ob) (vs : Vars) (legs : List Ob) : MacroM (List Term) :=
  legs.mapM fun leg => do
    let kind := (w.look (leg.part 1)).kind
    if kind == "rule" then body (leg.part 1) (leg.items.tail.map fun t => vs[t.number - 1]!) vs.size
    else if kind == "count" then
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

/-- What the legs of a constraint say, with these for its roles. Its other variables are some things, called from letter `k` on. -/
partial def body (p : Ob) (args : List Var) (k : Nat) : MacroM Term := do
  let (legs, heads, ts) := opened w p
  let own := (upTo ts.length).filter fun v => !member v heads && member v (upIn w legs)
  let given := (heads.zip args) ++ own.zip (varsOf (own.map (Ast.typeOf ts)) k)
  -- the variables that only a count or a negation brings up are called behind these
  let vs := ts.zipIdx.map fun (t, i) => ((given.find? fun q => q.1 == .ofNat (i + 1)).map (·.2)).getD ⟨letter (k + own.length + i), t⟩
  someOf (own.map fun v => vs[v.number - 1]!) (← andOf (← path ts vs.toArray legs))
end
/-- That something of an alternative ⟨fact type, roles⟩ has these in its roles. -/
def alternative (a : Ob) (xs : List Var) (k : Nat) : MacroM Term := do
  let ts := w.typesOf (a.part 1)
  let others := (upTo ts.length).filter fun r => !member r (rolesIn a)
  let own := varsOf (others.map (Ast.typeOf ts)) k
  let given := (rolesIn a).zip xs ++ others.zip own
  let vs := (upTo ts.length).map fun r => ((given.find? fun q => q.1 == r).map (·.2)).getD ⟨letter 0, .nil⟩
  someOf own (← body w (a.part 1) vs (k + own.length))
def orOf : List Term → MacroM Term
  | [] => `(False) | [a] => return a | a :: as => do `($a ∨ $(← orOf as))

def uniqueness (o : Ob) : MacroM Term := do
  let p := o.part 2
  let ts := w.typesOf p
  let keys := (o.part 3).items.map (·.number)
  let vs := varsOf ts
  let others := vs.zipIdx.filter fun (_, i) => !keys.contains (i + 1)
  let new : List (Nat × Var) := others.zipIdx.map fun ((v, i), j) => (i, { v with id := letter (vs.length + j) })
  let again := vs.zipIdx.map fun (v, i) => ((new.find? fun (q : Nat × Var) => q.1 == i).map fun (q : Nat × Var) => q.2).getD v
  let same ← (others.zip new).mapM fun p => `($(p.1.1.id) = $(p.2.2.id))
  let k := vs.length + new.length
  allOf (vs ++ new.map (·.2)) (← `($(← body w p vs k) → $(← body w p again k) → $(← andOf same)))
def mandatory (o : Ob) : MacroM Term := do
  let x : Var := ⟨letter 0, o.part 2⟩
  allOf [x] (← `($(← fact w (o.part 2) [x.id]) → $(← orOf (← (o.items.drop 2).mapM fun a => alternative w a [x] 1))))
/-- Of each two of them that not both hold. -/
def exclusion (o : Ob) : MacroM Term := do
  let alts := o.items.drop 2
  let a := alts.headD .nil
  let xs := varsOf (if (o.part 2).isNil then rolesAt (w.typesOf (a.part 1)) (rolesIn a) else [o.part 2])
  let two (a b : Ob) : MacroM Term := do allOf xs (← `($(← alternative w a xs xs.length) → ¬ $(← alternative w b xs xs.length)))
  let rec pairs : List Ob → MacroM (List Term)
    | [] => return []
    | a :: rest => do return (← rest.mapM (two a)) ++ (← pairs rest)
  andOf (← pairs alts)

/-- What a constraint says that a fact type has the facts of, `x` as ⟨fact type, path⟩: just those that the path gives, or those among others. -/
def supplied (x : Ob) (whole : Bool) : MacroM Term := do
  let f := x.part 1
  let heads := ((x.part 2).part 2).items
  let legs := ((x.part 2).part 3).items
  let types := if w.schema.isType f then typesIn w 20 [f] legs else typesIn w 20 [] (.ofList (f :: heads) :: legs)
  let vs := (varsOf types).toArray
  let own := (upIn w legs).filter fun v => !member v heads
  let head ← fact w f (← heads.mapM (termOf vs))
  let body ← someOf (own.map fun v => vs[v.number - 1]!) (← andOf (← path w types vs legs))
  allOf ((distinct (heads.filter (·.atomic))).map fun h => vs[h.number - 1]!) (← if whole then `($head ↔ $body) else `($body → $head))
/-- That the first and each of the others have the same. -/
def equality (o : Ob) : MacroM Term := do
  let a := o.part 2
  let xs := varsOf (rolesAt (w.typesOf (a.part 1)) (rolesIn a))
  let said ← alternative w a xs xs.length
  allOf xs (← andOf (← (o.items.drop 2).mapM fun b => do `($said ↔ $(← alternative w b xs xs.length))))

/-- The statement of an object, by its kind. `P` is the population. -/
def statement (o : Ob) : MacroM Term := do
  let p := o.part 2
  let ts := w.typesOf p
  match o.kind with
  | "uniqueness" => uniqueness w o
  | "mandatory" => mandatory w o
  | "one" => `($(← mandatory w (Ast.someOf o w)) ∧ $(← uniqueness w o))
  | "exclusion" => exclusion w o
  | "either" => `($(← mandatory w o) ∧ $(← exclusion w o))
  | "subset" =>
    if !(supplies o).isNil then supplied w (supplies o) false else
    let vs := varsOf (w.typesOf (p.part 1))
    let q := o.part 3
    allOf vs (← `($(← body w (p.part 1) vs vs.length) → $(← alternative w q ((rolesIn p).map fun r => vs[r.number - 1]!) vs.length)))
  | "equality" => if !(supplies o).isNil then supplied w (supplies o) true else equality w o
  | "among" =>
    let x : Var := ⟨letter 0, p⟩
    allOf [x] (← `($(← fact w p [x.id]) → $(← orOf (← (o.items.drop 2).mapM fun v => do `($(x.id) = $(← termOf #[] (.ofList ["CONST", v])))))))
  | "irreflexive" =>
    let x : Var := ⟨letter 0, ts.headD .nil⟩
    allOf [x] (← `(¬ $(← fact w p [x.id, x.id])))
  | "never" =>
    let vs := varsOf ts
    allOf vs (← `(¬ $(← body w p vs vs.length)))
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
  else if kind == "other" then [] else leg.part 1 :: if (leg.part 1).atomic then [] else names ((leg.part 1).part 3).items
/-- What the general theorem of the kind says of this object, and what it speaks of: names, and paths. `M` is what a state holds. -/
def general (o : Ob) : MacroM (Term × List Ob) := do
  let P := mkIdent `M.P
  let p := o.part 2
  let sized (a : Ob) := numeral (w.typesOf a).length
  let nums (rs : List Ob) : MacroM Term := `([$(rs.toArray.map fun k => numeral k.number),*])
  let unique (o : Ob) : MacroM Term := do `(Ast.Unique $P $(← literal false (o.part 2)) $(sized (o.part 2)) $(← nums (o.part 3).items))
  let must (o : Ob) : MacroM Term := do
    let as ← (o.items.drop 2).toArray.mapM fun a => do `(($(← literal false (a.part 1)), $(sized (a.part 1)), $(numeral ((rolesIn a).headD .nil).number)))
    `(Ast.Mandatory $P $(← literal false (o.part 2)) [$as,*])
  let one (a : Ob) : MacroM Term := do `(($(← literal false (a.part 1)), $(sized (a.part 1)), $(← nums (rolesIn a))))
  let roled (as : List Ob) : MacroM Term := do `([$(← as.toArray.mapM one),*])
  let alts := o.items.drop 2
  let of (as : List Ob) := distinct (as.map (·.part 1))
  match o.kind with
  | "uniqueness" => return (← unique o, [p])
  | "mandatory" => return (← must o, p :: of alts)
  | "one" => let o' := Ast.someOf o w; return (← `($(← must o') ∧ $(← unique o)), [o'.part 2, p])
  | "exclusion" => return (← `(Ast.Exclusive $P $(← roled alts)), of alts)
  | "either" => return (← `($(← must o) ∧ Ast.Exclusive $P $(← roled alts)), p :: of alts)
  | "subset" => return (← `(Ast.Subset $P $(← literal false (p.part 1)) $(sized (p.part 1)) $(← nums (rolesIn p)) $(← roled alts)), of (p :: alts))
  | "equality" => return (← `(Ast.Equal $P $(← one p) $(← roled alts)), of (p :: alts))
  | "among" => return (← `(Ast.Among $P $(← literal false p) [$(← alts.toArray.mapM (literal true)),*]), [p])
  | "irreflexive" => return (← `(Ast.Irreflexive $P $(← literal false p)), [p])
  | "never" => return (← `(Ast.Never $P $(← literal false p) $(sized p)), [p])
  | k => Macro.throwError s!"no theorem for {k}"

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

/-- A scope of the reader for these variables: the type of each. -/
def scopeOf (vs : Scope) : MetaM Ast.Scope := vs.toList.mapM fun v => do
  match (← v.getType).consumeMData.getAppFn with
  | .const n _ => return .ofList [.ofText n.getString!, .nil, .nil]
  | _ => throwError "a variable of no type that was declared"
/-- Those of the first `n` variables that legs speak of. -/
def spokenOf (n : Nat) (legs : List Ob) : List Ob := (distinct (legs.flatMap fun l => l.items.tail.filter (·.atomic))).filter fun t => t.number ≤ n

/-- The legs that a proposition says of the variables, and those that it brings up. What it says of things that it doesn't bring up for the rest is
a path of its own. -/
partial def pathIn (P : FVarId) (vs : Scope) (e : Expr) (k : Array FVarId → List Ob → MetaM α) : MetaM α := do
  let e := e.consumeMData
  if e.isAppOf ``Exists then
    lambdaBoundedTelescope e.appArg! 1 fun xs b => pathIn P (vs.push xs[0]!.fvarId!) b k
  else if e.isAppOf ``And then
    let a := e.appFn!.appArg!
    if a.isAppOf ``Exists then
      let leg ← pathIn P vs a fun vs' legs => do
        let heads := spokenOf vs.size legs
        let types := (← scopeOf vs').map (·.part 1)
        return .ofList (.ofList ["rule", .ofList heads, .ofList legs, .ofNat vs'.size, .ofList (heads.map (Ast.typeOf types))] :: heads)
      pathIn P vs e.appArg! fun vs ys => k vs (leg :: ys)
    else pathIn P vs a fun vs xs => pathIn P vs e.appArg! fun vs ys => k vs (xs ++ ys)
  else if e.isAppOf ``Count then
    let args := e.getAppArgs
    let r ← termIn vs args[2]!
    lambdaBoundedTelescope args[3]! 1 fun xs b => do
      let x := xs[0]!.fvarId!
      let inner := vs.push x
      pathIn P inner b fun vs' legs => do
        let over := Ob.ofNat inner.size
        let shared := (spokenOf vs.size legs).filter fun t => !(t == r)
        k vs' [.ofList ["count", r, .ofList [over], .ofList legs, .ofList shared]]
  else k vs [← legIn P vs e]

/-- ⟨fact type, roles⟩: the legs that `e` says of the first variables of the scope, and the roles that these have. -/
def alternativeIn (w : World) (P : FVarId) (xs : Scope) (e : Expr) : MetaM Ob :=
  pathIn P xs e fun vs legs => return rolesFor w xs.size (← scopeOf vs) legs
partial def split (op : Name) (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOf op then split op e.appFn!.appArg! ++ split op e.appArg! else [e]

/-- The object that a proposition about a population is the statement of. -/
partial def objectOf (w : World) (e : Expr) : MetaM Ob := lambdaBoundedTelescope e 1 fun ps e => do
  let P := ps[0]!.fvarId!
  let parts := split ``And e
  if parts.length > 1 then
    let os ← parts.mapM fun e => do objectOf w (← mkLambdaFVars ps e)
    let alts := distinct (os.flatMap fun o => if o.kind == "exclusion" then o.items.drop 2 else [])
    match os with
    | [a, b] => if a.kind == "mandatory" && b.kind == "uniqueness" then return .ofList ["one", b.part 2, b.part 3]
    | _ => pure ()
    match os with
    | a :: rest => if a.kind == "mandatory" && rest.all (·.kind == "exclusion") then return .ofList ("either" :: a.items.tail)
    | _ => pure ()
    unless os.all (·.kind == "exclusion") do throwError "no sentence says all of this"
    return .ofList ("exclusion" :: (os.headD .nil).part 2 :: alts)
  forallTelescope e fun xs c => do
    let mut vs := #[]
    let mut hyps := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then hyps := hyps.push t else vs := vs.push x.fvarId!
    let c := c.consumeMData
    let scope := vs
    if c.isAppOf ``Iff then
      let head ← legIn P vs c.appFn!.appArg!
      return ← pathIn P vs c.appArg! fun vs' legs => return ofPath w.schema true (head.part 1) head.items.tail vs.size (← scopeOf vs') legs
    if hyps.size == 0 then
      if c.isAppOf ``Not then
        return ← pathIn P vs c.appArg! fun vs' legs => do
          match legs with
          | [leg] => match leg.items.tail with
            | [a, b] => if a == b then return .ofList ["irreflexive", leg.part 1]
            | _ => pure ()
          | _ => pure ()
          return .ofList ["never", (pathObject w (← scopeOf vs') legs (upTo scope.size)).1]
      let leg ← legIn P vs c
      return .ofList ("holds" :: leg.items)
    if hyps.size == 2 && !c.isAppOf ``Not then
      -- the variables that the second does not speak of are those that are the same as others
      let sames ← if c.isConstOf ``True then pure [] else (split ``And c).mapM fun e => do
        let some (_, a, _) := e.eq? | throwError "no sentence says this"
        termIn vs a
      return ← pathIn P vs hyps[0]! fun vs' legs => do
        let n := scope.size - sames.length
        let (p, ts) := pathObject w (← scopeOf vs') legs (upTo n)
        return .ofList ["uniqueness", p, .ofList (((upTo n).filter fun v => !member v sames).map (placeIn ts))]
    if hyps.size == 1 && c.isAppOf ``Not then
      let ts ← scopeOf vs
      let type := if vs.size == 1 then (ts.headD .nil).part 1 else .nil
      return .ofList ["exclusion", type, ← alternativeIn w P vs hyps[0]!, ← alternativeIn w P vs c.appArg!]
    if hyps.size == 1 then
      let about ← pathIn P vs hyps[0]! fun vs' legs => return pathObject w (← scopeOf vs') legs (upTo scope.size)
      let (p, ts) := about
      let cs := split ``Or c
      if cs.all (·.isAppOf ``Eq) then
        return .ofList ("among" :: p :: (← cs.mapM fun e => do return (← termIn vs e.appArg!).part 2))
      if w.schema.isType p then
        return .ofList ("mandatory" :: p :: (← cs.mapM (alternativeIn w P vs)))
      return ← pathIn P vs c fun vs' legs => do
        let (q, us) := pathObject w (← scopeOf vs') legs
        let shared := ts.filter fun t => member t us
        return .ofList ["subset", .ofList [p, .ofList (shared.map (placeIn ts))], .ofList [q, .ofList (shared.map (placeIn us))]]
    throwError "no sentence says this"

/-- The sentence that says what the proposition of this name says. -/
def sentenceOf (n : Name) : MetaM String := do
  let some v := (← getConstInfo n).value? | throwError "{n} has no statement"
  let x := said.getState (← getEnv)
  let w : World := { d := x.d, schema := x.schema, file := .empty, old := .empty }
  let o ← objectOf w v
  if o.kind == "holds" then return sayFactOf w (o.part 2) ((o.items.drop 2).map (·.part 2))
  return saying w o ((supplies o).part 1)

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
  -- what the statement says is what the object of the sentence says
  let define (name says : String) (s : Term) : CommandElabM Unit := do
    let id := mkIdent (.mkSimple name)
    elabCommand (← `(command| def $id ($population : Ast.Population) : Prop := $s))
    let again ← liftTermElabM (sentenceOf ((← getCurrNamespace) ++ .mkSimple name))
    unless again == says do throwError "the statement says: {again}"
  let stands (name o : Ob) : CommandElabM Unit := do
    let (says, ns) ← liftMacroM (general w o)
    let within := (ns.filter fun n => !n.atomic).flatMap fun p => names w (p.part 3).items
    let idOf := fun (n : Ob) => if w.schema.isType n then isThere n else typeId n
    -- a path without a name is one whose facts are those of its definition
    let ns := (distinct (ns.filter (·.atomic) ++ within)).map (fun n => (n, false)) ++ ((distinct (ns ++ within)).filter fun n => !n.atomic).map fun n => (n, true)
    let plain ← liftMacroM (ns.toArray.mapM fun (n, opened) => do
      let l ← literal false n
      if opened then `(Ast.Defined $(mkIdent `M) $l $(numeral (n.part 2).items.length) $l) else `(Ast.Plain $(mkIdent `M) $l))
    let hs : Array Ident := plain.zipIdx.map fun (_, i) => mkIdent (.mkSimple s!"h{i}")
    let bs ← (hs.zip plain).mapM fun (h, p) => `(bracketedBinderF| ($h : $p))
    let paths := ((ns.toArray.zip hs).filter fun (n, _) => n.2).map (·.2)
    let ns := distinct (ns.map (·.1))
    let ks : Array Ident := #[mkIdent `k] ++ hs.filter fun h => !paths.contains h
    let known : Array Ident := #[typeId name] ++ (ns.filter (·.atomic)).toArray.map idOf ++ ks
    let ls ← known.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
    elabCommand (← `(command| theorem $(mkIdent (nameOf name ++ `stands)) ($(mkIdent `M) : Ast.Meaning) ($(mkIdent `k) : Ast.Kinds $(mkIdent `M)) $bs* :
      $(typeId name) $(mkIdent `M.population) ↔ $says := by
        $(← if paths.isEmpty then `(tactic| stands [$ls,*] knowing $ks*) else `(tactic| stands [$ls,*] knowing $ks* opening $paths*)):tactic))
  for row in rowsNew was.schema now.schema "Object Type" do
    let T := typeId (row.part 1)
    let n := Syntax.mkStrLit (row.part 1).shown
    match w.schema.above (row.part 1) with
    -- what is of a subtype is of the type above it
    | S :: _ => elabCommand (← `(command| abbrev $T := $(typeId S)))
    | [] =>
      -- several parts identify a thing together, as one object
      let part := match (row.part 5).items with | [] => "value" | [p] => p.shown | _ => "id"
      let part := mkIdent (.mkSimple part)
      elabCommand (← `(command| structure $T where $part:ident : Ast.Obj))
      elabCommand (← `(command| instance : Ast.Entity $T := ⟨fun x => $(mkIdent (nameOf (row.part 1) ++ part.getId)) x, fun o => ⟨o⟩, fun _ => rfl, fun _ => rfl⟩))
    elabCommand (← `(command| def $(isThere (row.part 1)) (x : $T) : Ast.Fact := ⟨.atom $n, [Ast.obj x]⟩))
  for row in rowsNew was.schema now.schema "Fact Type" do
    let vs := varsOf (w.schema.rolesOf (row.part 1))
    let n := Syntax.mkStrLit (row.part 1).shown
    let bs := binders vs
    let xs ← vs.toArray.mapM fun v => `(Ast.obj $(v.id))
    elabCommand (← `(command| def $(typeId (row.part 1)) $bs* : Ast.Fact := ⟨.atom $n, [$xs,*]⟩))
  for row in (rowsNew was.schema now.schema "Constraint").filter fun r => r.part 1 == r.part 3 do
    define (row.part 1).shown (sentence w (row.part 1)) (← liftMacroM (statement w (w.look (row.part 1))))
    stands (row.part 1) (w.look (row.part 1))
  for f in now.facts do
    define text text (← liftMacroM (fact w (f.part 2) (← liftMacroM ((f.part 3).items.mapM fun v => termOf #[] (.ofList ["CONST", v])))))

/-- `#say name` says the statement as a sentence. -/
elab "#say " n:ident : command => do logInfo (← liftTermElabM (do sentenceOf (← realizeGlobalConstNoOverloadWithInfo n)))

end Ast.English
