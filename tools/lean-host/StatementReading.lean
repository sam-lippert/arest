import Lean
import ProofNames

/-!
One controlled mathematical sentence per closed theorem statement. The
reader starts at the words, with no expression table or original declaration.
Each binder opens exactly one scope. A repeated name denotes its nearest
binder unless the sentence explicitly names a more distant one.

The vocabulary of constants comes from the theorem's own environment.
An application gives every argument, including implicit and instance
arguments, in order. Quoted symbols have no assumed domain interpretation.
-/
namespace StatementReading
open Lean
open ProofNames (name readName levels readLevels)

private abbrev Result := Except String
private abbrev Scope := List (Name × Bool)

private def literal (s : String) :=
  "'" ++ ((((s.replace "\\" "\\\\").replace "'" "''").replace "\n" "\\n").replace "\r" "\\r").replace "\t" "\\t" ++ "'"

private def style : BinderInfo → String
  | .default => ""
  | .implicit => "implicit "
  | .strictImplicit => "strictly implicit "
  | .instImplicit => "instance "

private def parameter (n : Name) (bi : BinderInfo) := style bi ++ literal (name n)

private def extend (scope : Scope) (n : Name) (t : Expr) : Scope :=
  (n, t.isProp) :: scope

/-- A dependent arrow can bind a type, an object or evidence. Use “if”
only when the premise is known to be a proposition and the conclusion
does not refer to that evidence. Preserve the binder even in this case. -/
private def premise (scope : Scope) (t : Expr) : Bool :=
  match t with
  | .bvar i => (scope[i]?.map Prod.snd).getD false
  | _ => t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 || t.isAppOfArity ``Iff 2 ||
    t.isAppOfArity ``Not 1 || t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 ||
    t.isAppOfArity ``Exists 2 || t.isConstOf ``True || t.isConstOf ``False

/-- The controlled list reading determines all five arguments. Only
the standard instance at level zero admits this spelling. A different
instance, carrier or universe retains its explicit application. -/
private def listMember (t xs x : Expr) : Expr :=
  mkApp5 (mkConst ``Membership.mem [.zero, .zero]) t (mkApp (mkConst ``List [.zero]) t)
    (mkApp (mkConst ``List.instMembership [.zero]) t) xs x

/-- A literal argument is distinct from a numeral elaborated using OfNat.
The same literal must occur in the index and the instance. -/
private def natural (n : Nat) : Expr :=
  let k := Expr.lit (.natVal n)
  mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) k (mkApp (mkConst ``instOfNatNat) k)

/-- The left and right operands are the only holes. Both directions
use these exact prefixes, including the standard instance dictionaries. -/
private def naturalOperators : List (List String × Expr) :=
  let nat := mkConst ``Nat
  let binary := fun f inst => mkApp4 (mkConst f [.zero,.zero,.zero]) nat nat nat inst
  let lifted := fun f lift inst => binary f (mkApp2 (mkConst lift [.zero]) nat (mkConst inst))
  let power := mkApp3 (mkConst ``instHPow [.zero,.zero]) nat nat
    (mkApp2 (mkConst ``instPowNat [.zero]) nat (mkConst ``instNatPowNat))
  [(["plus"], lifted ``HAdd.hAdd ``instHAdd ``instAddNat),
   (["minus"], lifted ``HSub.hSub ``instHSub ``instSubNat),
   (["times"], lifted ``HMul.hMul ``instHMul ``instMulNat),
   (["divided","by"], lifted ``HDiv.hDiv ``instHDiv ``Nat.instDiv),
   (["modulo"], lifted ``HMod.hMod ``instHMod ``Nat.instMod),
   (["raised","to"], binary ``HPow.hPow power),
   (["is","at","most"], mkApp2 (mkConst ``LE.le [.zero]) nat (mkConst ``instLENat)),
   (["is","less","than"], mkApp2 (mkConst ``LT.lt [.zero]) nat (mkConst ``instLTNat))]

private def naturalComparison : Expr → Bool
  | .app (.app f _) _ => naturalOperators.any fun (words,op) =>
    words.head? == some "is" && Expr.equal f op
  | _ => false

private inductive Edition where
  | application | membership | values | arithmetic
  deriving BEq

/-- Only collapse a run whose element type is syntactically unchanged.
An open tail stays an explicit term, even if it reduces to the empty list. -/
private partial def listRun (t : Expr) (xs : Array Expr) (rest : Expr) : Array Expr × Option Expr :=
  match rest with
  | .app (.app (.app (.const ``List.cons [.zero]) u) x) tail =>
    if Expr.equal t u then listRun t (xs.push x) tail else (xs, some rest)
  | .app (.const ``List.nil [.zero]) u => (xs, if Expr.equal t u then none else some rest)
  | _ => (xs, some rest)

/-- These constructors describe values and their types. They do not assert
a predicate. The spelling distinguishes object atoms, numbers and sequences
from the underlying String, Nat and List values. -/
private partial def speakAt (edition : Edition) (scope : Scope) (claim : Bool) (e : Expr) : Result String := do
  let term := speakAt edition scope false
  let prop := speakAt edition scope true
  let direct := edition != .application
  if edition == .arithmetic then
    match e with
    | .app (.app (.app (.const ``OfNat.ofNat [.zero]) _) (.lit (.natVal n))) _ =>
      if Expr.equal e (natural n) then return "natural number " ++ toString n
    | .app (.const ``Nat.succ []) a =>
      return "the successor of " ++ (← term a)
    | .app (.app (.const ``List.length [.zero]) t) xs =>
      return "the length of (" ++ (← term xs) ++ ") with element type " ++ (← term t)
    | .app (.app f a) b =>
      if let some (words, _) := naturalOperators.find? (fun op => Expr.equal f op.2) then
        return "(" ++ (← term a) ++ " " ++ " ".intercalate words ++ " " ++ (← term b) ++ ")"
    | _ => pure ()
  if edition == .values || edition == .arithmetic then
    match e with
    | .app (.const ``List.nil [.zero]) t =>
      return "the empty list with element type " ++ (← term t)
    | .app (.app (.app (.const ``List.cons [.zero]) t) head) tail =>
      let (xs, rest) := listRun t #[head] tail
      let parts ← xs.toList.mapM term
      let items := "(" ++ ", ".intercalate parts ++ ")"
      let ty ← term t
      match rest with
      | none => return "the list " ++ items ++ " with element type " ++ ty
      | some last => return "the list starting with " ++ items ++ " followed by " ++ (← term last) ++
          " with element type " ++ ty
    | .app (.const `Core.Obj.a []) s => return "the text atom " ++ (← term s)
    | .app (.const `Core.Obj.n []) k => return "the numeric atom " ++ (← term k)
    | .app (.const `Core.Obj.q []) xs => return "the sequence of objects in " ++ (← term xs)
    | .app (.app (.const ``Prod [.zero,.zero]) a) b =>
      return "the type of ordered pairs from " ++ (← term a) ++ " and " ++ (← term b)
    | .app (.app (.app (.app (.const ``Prod.mk [.zero,.zero]) a) b) x) y =>
      return "the ordered pair (" ++ (← term x) ++ ", " ++ (← term y) ++ ") with component types " ++
        (← term a) ++ " and " ++ (← term b)
    | .app (.const ``Option [.zero]) t => return "the optional type over " ++ (← term t)
    | .app (.const ``Option.none [.zero]) t => return "no value of type " ++ (← term t)
    | .app (.app (.const ``Option.some [.zero]) t) x =>
      return "the present value " ++ (← term x) ++ " of type " ++ (← term t)
    | _ => pure ()
  if direct then
    if let .app (.const ``List [.zero]) t := e then
      return "list of " ++ (← term t)
    if e.isAppOfArity ``Membership.mem 5 then
      let #[t, _, _, xs, x] := e.getAppArgs | throw "malformed membership"
      if Expr.equal e (listMember t xs x) then
        return "(" ++ (← term x) ++ " is a member of list " ++ (← term xs) ++
          " with element type " ++ (← term t) ++ ")"
  match e with
  | .app (.app (.const ``And []) a) b => return "(" ++ (← prop a) ++ " and " ++ (← prop b) ++ ")"
  | .app (.app (.const ``Or []) a) b => return "(" ++ (← prop a) ++ " or " ++ (← prop b) ++ ")"
  | .app (.app (.const ``Iff []) a) b => return "(" ++ (← prop a) ++ " if and only if " ++ (← prop b) ++ ")"
  | .app (.const ``Not []) a => return "it is false that " ++ (← prop a)
  | .app (.app (.app (.const ``Eq us) t) a) b =>
    return "(" ++ (← term a) ++ " equals " ++ (← term b) ++ " in " ++ (← term t) ++
      " at equality levels " ++ literal (levels us) ++ ")"
  | .app (.app (.app (.const ``Ne us) t) a) b =>
    return "(" ++ (← term a) ++ " differs from " ++ (← term b) ++ " in " ++ (← term t) ++
      " at equality levels " ++ literal (levels us) ++ ")"
  | .app (.app (.const ``Exists us) t) p =>
    let domain := (← term t) ++ " at existential levels " ++ literal (levels us)
    if let .lam n u b bi := p then
      if Expr.equal u t then
        return "there exists " ++ parameter n bi ++ " of type " ++ domain ++ " such that " ++
          (← speakAt edition (extend scope n t) true b)
    return "some element of " ++ domain ++ " satisfies " ++ (← term p)
  | .app .. =>
    let f ← term e.getAppFn
    let args ← e.getAppArgs.toList.mapM term
    return "applying " ++ f ++ " to (" ++ ", ".intercalate args ++ ")"
  | .const n us => return literal (name n) ++ if us.isEmpty then "" else " at levels " ++ literal (levels us)
  | .bvar i =>
    let some (n,_) := scope[i]? | throw s!"variable {i} is outside its scope"
    let shadowed := (scope.take i).any (·.1 == n)
    return "variable " ++ literal (name n) ++ if shadowed then " at distance " ++ toString i else ""
  | .sort .zero => return "Prop"
  | .sort (.succ .zero) => return "Type"
  | .sort u => return "the sort at level " ++ literal (levels [u])
  | .lit (.natVal n) => return "number " ++ toString n
  | .lit (.strVal s) => return "text " ++ literal s
  | .forallE n t b bi =>
    let body ← speakAt edition (extend scope n t) claim b
    let condition := premise scope t || (direct && t.isAppOfArity ``Membership.mem 5) ||
      (edition == .arithmetic && naturalComparison t)
    if claim && condition && !b.hasLooseBVar 0 then
      return "if " ++ (← prop t) ++ " as " ++ parameter n bi ++ ", then " ++ body
    return "for each " ++ parameter n bi ++ " of type " ++ (← term t) ++ ", " ++ body
  | .lam n t b bi =>
    return "the function taking " ++ parameter n bi ++ " of type " ++ (← term t) ++ " to " ++
      (← speakAt edition (extend scope n t) false b)
  | .letE n t v b nd =>
    return (if nd then "let independently " else "let ") ++ literal (name n) ++
      " of type " ++ (← term t) ++ " be " ++ (← term v) ++ " in " ++
      (← speakAt edition (extend scope n t) claim b)
  | .proj n i a =>
    return "field " ++ toString i ++ " of " ++ literal (name n) ++ " in " ++ (← term a)
  | .mdata md a =>
    return "with annotation " ++ literal (← ProofNames.metadata md) ++ " on " ++ (← speakAt edition scope claim a)
  | .fvar _ => throw "free variable in a closed statement"
  | .mvar _ => throw "metavariable in a closed statement"

def render (e : Expr) : Result String := do
  return "It holds that " ++ (← speakAt .arithmetic [] true e) ++ "."

private inductive Token where
  | word (s : String)
  | quoted (s : String)
deriving DecidableEq, Inhabited

private def quoted (acc : String) : List Char → Result (String × List Char)
  | [] => throw "unterminated quoted value"
  | '\'' :: '\'' :: cs => quoted (acc.push '\'') cs
  | '\'' :: cs => pure (acc, cs)
  | '\\' :: c :: cs => do
    let ch ← match c with
      | 'n' => pure '\n'
      | 'r' => pure '\r'
      | 't' => pure '\t'
      | '\\' => pure '\\'
      | _ => throw "unknown escape"
    quoted (acc.push ch) cs
  | c :: cs => quoted (acc.push c) cs

private def punctuation (c : Char) := "(),.".toList.contains c

private partial def tokenize (acc : List Token) : List Char → Result (List Token)
  | [] => pure acc.reverse
  | ' ' :: cs => tokenize acc cs
  | '\'' :: cs => do
    let (s, rest) ← quoted "" cs
    tokenize (.quoted s :: acc) rest
  | c :: cs =>
    if punctuation c then tokenize (.word (String.singleton c) :: acc) cs
    else
      let (more, rest) := cs.span fun ch => ch != ' ' && ch != '\'' && !punctuation ch
      tokenize (.word (String.ofList (c :: more)) :: acc) rest

/-- Inspect the emitted words for applications which still name their
head explicitly. A quoted value containing "applying" is data. Higher
order applications with a variable or lambda head have no constant name. -/
def explicitHeads (s : String) : Result (List String) := do
  let mut heads := []
  let mut applying := false
  for token in ← tokenize [] s.toList do
    if applying then
      if let .quoted n := token then heads := n :: heads
    applying := token == .word "applying"
  return heads.reverse

private abbrev Reader := StateT (List Token) Result

private def takeWord (s : String) : Reader Bool := do
  if let .word w :: ts ← get then
    if w == s then
      set ts
      return true
  return false

private def need (s : String) : Reader Unit := do
  unless ← takeWord s do throw s!"expected {s}"

private def value : Reader String := do
  let .quoted v :: ts ← get | throw "expected quoted value"
  set ts
  return v

private def symbol : Reader Name := do liftM (readName (← value))

private def number : Reader Nat := do
  let .word s :: ts ← get | throw "expected numeral"
  let some n := s.toNat? | throw "invalid numeral"
  set ts
  return n

private def readParameter : Reader (Name × BinderInfo) := do
  let bi ← if ← takeWord "implicit" then pure BinderInfo.implicit
    else if ← takeWord "strictly" then do need "implicit"; pure .strictImplicit
    else if ← takeWord "instance" then pure .instImplicit
    else pure .default
  return (← symbol, bi)

private def readUniverses : Reader (List Level) := do liftM (readLevels (← value))

private def naturalOperator (first : String) : Reader (Option Expr) := do
  let rest ← get
  for (words, op) in naturalOperators do
    if words.head? == some first then
      if ← words.tail.allM takeWord then return some op
      set rest
  return none

private partial def expression (scope : Scope) : Reader Expr := do
  let term := expression scope
  if let .quoted _ :: _ ← get then
    let n ← symbol
    if let .word "at" :: .word "levels" :: rest ← get then
      set rest
      return .const n (← readUniverses)
    return .const n []
  let .word kw :: rest ← get | throw "expected expression"
  set rest
  match kw with
  | "(" =>
    let a ← term
    let .word op :: ts ← get | throw "expected a connective"
    set ts
    if let some f ← naturalOperator op then
      let b ← term
      need ")"
      return mkApp2 f a b
    let r ← match op with
      | "and" => do pure (mkApp2 (mkConst ``And) a (← term))
      | "or" => do pure (mkApp2 (mkConst ``Or) a (← term))
      | "if" => do
        need "and"; need "only"; need "if"
        pure (mkApp2 (mkConst ``Iff) a (← term))
      | "is" => do
        need "a"; need "member"; need "of"; need "list"
        let xs ← term
        need "with"; need "element"; need "type"
        pure (listMember (← term) xs a)
      | "equals" | "differs" => do
        if op == "differs" then need "from"
        let b ← term
        need "in"
        let t ← term
        need "at"; need "equality"; need "levels"
        let n := if op == "equals" then ``Eq else ``Ne
        pure (mkApp3 (mkConst n (← readUniverses)) t a b)
      | _ => throw s!"unsupported connective {op}"
    need ")"
    return r
  | "it" =>
    need "is"; need "false"; need "that"
    return mkApp (mkConst ``Not) (← term)
  | "there" | "some" =>
    let binder ← if kw == "there" then do
        need "exists"
        let b ← readParameter
        need "of"; need "type"
        pure (some b)
      else do need "element"; need "of"; pure none
    let t ← term
    need "at"; need "existential"; need "levels"
    let us ← readUniverses
    let p ← match binder with
      | some (n,bi) => do
        need "such"; need "that"
        pure (Expr.lam n t (← expression (extend scope n t)) bi)
      | none => do need "satisfies"; term
    return mkApp2 (mkConst ``Exists us) t p
  | "list" =>
    need "of"
    return mkApp (mkConst ``List [.zero]) (← term)
  | "applying" =>
    let f ← term
    need "to"; need "("
    let mut r := mkApp f (← term)
    while ← takeWord "," do r := mkApp r (← term)
    need ")"
    return r
  | "variable" =>
    let n ← symbol
    let i ← if let .word "at" :: .word "distance" :: ts ← get then do set ts; number
      else pure (scope.findIdx (·.1 == n))
    unless scope[i]?.map Prod.fst == some n do throw s!"variable {n} is outside its scope"
    return .bvar i
  | "Prop" => return .sort .zero
  | "Type" => return .sort (.succ .zero)
  | "number" => return .lit (.natVal (← number))
  | "natural" =>
    need "number"
    return natural (← number)
  | "text" => return .lit (.strVal (← value))
  | "if" =>
    let t ← term
    need "as"
    let (n,bi) ← readParameter
    need ","; need "then"
    return .forallE n t (← expression (extend scope n t)) bi
  | "for" =>
    need "each"
    let (n,bi) ← readParameter
    need "of"; need "type"
    let t ← term
    need ","
    return .forallE n t (← expression (extend scope n t)) bi
  | "no" =>
    need "value"; need "of"; need "type"
    return mkApp (mkConst ``Option.none [.zero]) (← term)
  | "the" =>
    if ← takeWord "successor" then
      need "of"
      return mkApp (mkConst ``Nat.succ) (← term)
    if ← takeWord "length" then
      need "of"; need "("
      let xs ← term
      need ")"; need "with"; need "element"; need "type"
      return mkApp2 (mkConst ``List.length [.zero]) (← term) xs
    if ← takeWord "empty" then
      need "list"; need "with"; need "element"; need "type"
      return mkApp (mkConst ``List.nil [.zero]) (← term)
    if ← takeWord "list" then
      let more ← takeWord "starting"
      if more then need "with"
      need "("
      let mut xs := [← term]
      while ← takeWord "," do xs := (← term) :: xs
      need ")"
      let tail ← if more then do
          need "followed"; need "by"
          pure (some (← term))
        else pure none
      need "with"; need "element"; need "type"
      let t ← term
      return xs.foldl (fun ys x => mkApp3 (mkConst ``List.cons [.zero]) t x ys)
        (tail.getD (mkApp (mkConst ``List.nil [.zero]) t))
    if ← takeWord "text" then
      need "atom"
      return mkApp (mkConst `Core.Obj.a) (← term)
    if ← takeWord "numeric" then
      need "atom"
      return mkApp (mkConst `Core.Obj.n) (← term)
    if ← takeWord "sequence" then
      need "of"; need "objects"; need "in"
      return mkApp (mkConst `Core.Obj.q) (← term)
    if ← takeWord "type" then
      need "of"; need "ordered"; need "pairs"; need "from"
      let a ← term
      need "and"
      return mkApp2 (mkConst ``Prod [.zero,.zero]) a (← term)
    if ← takeWord "ordered" then
      need "pair"; need "("
      let x ← term
      need ","
      let y ← term
      need ")"; need "with"; need "component"; need "types"
      let a ← term
      need "and"
      return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) a (← term) x y
    if ← takeWord "optional" then
      need "type"; need "over"
      return mkApp (mkConst ``Option [.zero]) (← term)
    if ← takeWord "present" then
      need "value"
      let x ← term
      need "of"; need "type"
      return mkApp2 (mkConst ``Option.some [.zero]) (← term) x
    if ← takeWord "sort" then
      need "at"; need "level"
      let [u] ← readUniverses | throw "a sort has one level"
      return .sort u
    need "function"; need "taking"
    let (n,bi) ← readParameter
    need "of"; need "type"
    let t ← term
    need "to"
    return .lam n t (← expression (extend scope n t)) bi
  | "let" =>
    let nd ← takeWord "independently"
    let n ← symbol
    need "of"; need "type"
    let t ← term
    need "be"
    let v ← term
    need "in"
    return .letE n t v (← expression (extend scope n t)) nd
  | "field" =>
    let i ← number
    need "of"
    let n ← symbol
    need "in"
    return .proj n i (← term)
  | "with" =>
    need "annotation"
    let md ← liftM (ProofNames.readMetadata (← value))
    need "on"
    return .mdata md (← term)
  | _ => throw s!"unknown expression starting at {kw}"

/-- Accept each complete spelling used in previous archives. Mixing the
short and the explicit reading of the same constructor is not canonical. -/
private def checkSpelling (e : Expr) (claim : Bool) (s : String) : Result Unit := do
  for edition in [Edition.arithmetic, .values, .membership, .application] do
    let body ← speakAt edition [] claim e
    if (if claim then "It holds that " ++ body ++ "." else body) == s then return
  throw (if claim then "noncanonical statement" else "noncanonical term")

/-- Require a complete canonical sentence. In particular a change of
scope or an unlicensed implication must never be silently normalized. -/
def parse (s : String) : Result Expr := do
  let ts ← tokenize [] s.toList
  let .word "It" :: .word "holds" :: .word "that" :: more := ts | throw "expected a statement"
  let (e,[.word "."]) ← (expression []).run more | throw "expected a single final period"
  checkSpelling e true s
  return e

/-- A definition may denote a value, an object, a function or a
proposition. Giving its type or its body does not assert that it holds. -/
def renderTerm (e : Expr) : Result String := speakAt .arithmetic [] false e

def parseTerm (s : String) : Result Expr := do
  let (e,[]) ← (expression []).run (← tokenize [] s.toList) | throw "unconsumed term"
  checkSpelling e false s
  return e

section
private def roundTrips (e : Expr) : Bool :=
  match render e >>= parse with
  | .ok e' => Expr.equal e e'
  | .error _ => false

private def memberExample : Expr :=
  .forallE `xs (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
    (.forallE `h (listMember (mkConst ``Nat) (.bvar 0) (.lit (.natVal 2))) (mkConst ``True) .default) .default

#guard roundTrips memberExample
#guard (render memberExample).toOption.any (·.contains "if (number 2 is a member of list variable 'xs'")
#guard (do
  let old ← speakAt .application [] true memberExample
  let back ← parse ("It holds that " ++ old ++ ".")
  return Expr.equal back memberExample : Result Bool).toOption == some true
#guard roundTrips (mkApp5 (mkConst ``Membership.mem [.zero,.zero]) (mkConst ``Nat)
  (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (mkConst `otherInstance) (mkConst `xs) (mkConst `x))
#guard !(render (mkApp (mkConst ``List [.param `u]) (mkConst `A))).toOption.any (·.contains "list of ")

private def pairExample : Expr :=
  let t := mkConst ``String
  let x := mkStrLit "a, (b)"
  let y := mkStrLit "c"
  let cons := mkApp (mkConst ``List.cons [.zero]) t
  let xs := mkApp2 cons x (mkApp2 cons y (mkApp (mkConst ``List.nil [.zero]) t))
  mkApp4 (mkConst ``Prod.mk [.zero,.zero]) t (mkApp (mkConst ``List [.zero]) t) x xs

#guard roundTrips pairExample
#guard (render pairExample).toOption.any (·.contains "the list (text 'a, (b)', text 'c') with element type 'String'")
#guard roundTrips (mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``String) (mkStrLit "x") (mkConst `more))
#guard roundTrips (mkApp (mkConst `Core.Obj.q) (mkConst `objects))
#guard roundTrips (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Nat) (.lit (.natVal 3)))
#guard (do
  let old ← speakAt .membership [] true pairExample
  let back ← parse ("It holds that " ++ old ++ ".")
  return Expr.equal back pairExample : Result Bool).toOption == some true
#guard (parseTerm "the list () with element type 'String'").toOption.isNone
#guard (parseTerm "the ordered pair ('a', 'b') with component types 'A'").toOption.isNone

private def sumExample : Expr :=
  let t := mkConst ``Nat
  let add := mkApp2 (mkConst ``instHAdd [.zero]) t (mkConst ``instAddNat)
  let xs := mkApp3 (mkConst ``List.cons [.zero]) t (natural 5) (mkApp (mkConst ``List.nil [.zero]) t)
  mkApp6 (mkConst ``HAdd.hAdd [.zero,.zero,.zero]) t t t add
    (natural 2) (mkApp2 (mkConst ``List.length [.zero]) t xs)

#guard (renderTerm sumExample).toOption == some
  "(natural number 2 plus the length of (the list (natural number 5) with element type 'Nat') with element type 'Nat')"
#guard roundTrips sumExample
#guard (parseTerm "natural number 2").toOption.any (Expr.equal (natural 2))
#guard (parseTerm "number 2").toOption.any (Expr.equal (.lit (.natVal 2)))
#guard (parseTerm "natural number 02").toOption.isNone
#guard (do
  let sentence := "It holds that if (natural number 2 is less than natural number 4) as 'h', then 'True'."
  let e ← parse sentence
  return (← render e) == sentence : Result Bool).toOption == some true
#guard naturalOperators.all fun (words, op) =>
  let e := mkApp2 op (natural 4) (mkApp (mkConst ``Nat.succ) (natural 2))
  roundTrips e && (renderTerm e).toOption == some
    ("(natural number 4 " ++ " ".intercalate words ++ " the successor of natural number 2)")
#guard [Edition.values, .membership, .application].all fun ed =>
  (do
    let old ← speakAt ed [] false sumExample
    let statement ← parse ("It holds that " ++ old ++ ".")
    let term ← parseTerm old
    return Expr.equal statement sumExample && Expr.equal term sumExample : Result Bool).toOption == some true
#guard (do
  let old ← speakAt .values [] false (natural 2)
  return (parseTerm ("(" ++ old ++ " plus natural number 2)")).toOption.isNone : Result Bool).toOption == some true

-- A different type, universe, instance or numeral index cannot acquire
-- the standard reading, even when the other arguments agree.
#guard (let nat := mkConst ``Nat
  let h := mkConst ``HAdd.hAdd [.zero,.zero,.zero]
  let std := mkApp2 (mkConst ``instHAdd [.zero]) nat (mkConst ``instAddNat)
  let a := natural 1
  let b := natural 2
  [mkApp6 h nat nat nat (mkConst `otherInstance) a b,
   mkApp6 h nat nat (mkConst ``Int) std a b,
   mkApp6 (mkConst ``HAdd.hAdd [.zero,.zero,.param `u]) nat nat nat std a b,
   mkApp5 h nat nat nat std a,
   mkApp2 (mkConst ``List.length [.param `u]) nat (mkConst `xs),
   mkApp3 (mkConst ``OfNat.ofNat [.zero]) nat (.lit (.natVal 1))
     (mkApp (mkConst ``instOfNatNat) (.lit (.natVal 2)))].all fun e =>
       roundTrips e && (renderTerm e).toOption.any (·.startsWith "applying "))

private def shadow : Expr :=
  .forallE `p (.sort .zero)
    (.forallE `p (.sort .zero) (mkApp2 (mkConst ``Iff) (.bvar 1) (.bvar 0)) .strictImplicit)
    .implicit

-- The second occurrence of the name does not capture the outer variable.
#guard roundTrips shadow
#guard (render shadow).toOption == some
  "It holds that for each implicit 'p' of type Prop, for each strictly implicit 'p' of type Prop, (variable 'p' at distance 1 if and only if variable 'p')."
#guard (parse "It holds that variable 'p'.").toOption.isNone
#guard (parse "It holds that for each 'x' of type variable 'x', 'True'.").toOption.isNone
#guard (parse "It holds that if 'Nat' as 'n', then 'True'.").toOption.isNone
#guard (parse "It holds that 'True'. 'False'.").toOption.isNone
#guard (render (.mvar ⟨`m⟩)).toOption.isNone
#guard roundTrips (mkApp2 (mkConst ``And) (mkConst ``True)
  (.forallE `h (mkConst ``True) (mkConst ``False) .default))
#guard roundTrips (.forallE `x (mkConst ``Nat) (.letE `x (mkConst ``Nat) (.bvar 0)
  (mkAppN (mkConst `f [.param `u]) #[.bvar 0, .bvar 1, .lit (.strVal "a, b. It's (x).\n\\")])
  true) .instImplicit)
#guard roundTrips (mkApp2 (mkConst ``Exists [.succ .zero]) (mkConst ``Nat) (mkConst `p))
#guard roundTrips (.mdata ⟨[(`k, .ofString "quoted 'text'")]⟩
  (.proj `Pair 1 (.lam `x (.sort .zero) (.bvar 0) .default)))
end

end StatementReading
