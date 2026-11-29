/-
The one mu, strict, as the other hosts' (tools/js-runner/arest.js Ev is the reference): a number is a selector, an atom
resolves through DEFS, then Backus's primitives, then the platform's registrations, a sequence whose head lambda
defines (or whose head is not an atom) is metacomposed, (ρ <f, x1..xn>):y = (ρ f):<<f, x1..xn>, y>, and the forms
COMP, COND, ALPHA, INSERT and WHILE are the primitive arm. It is a total function of its fuel, which bounds the depth of
application and every WHILE, and it is written over any monad with errors: over Except, with no registrations, it is
the pure mu a proof is stated over; over IO it is the host's. Bottom is an error with its reason.
-/
import LambdaHost.Syntax

namespace Mu

abbrev Defs := Std.HashMap String V

def T : V := .s "T"
def F : V := .s "F"
def tv (b : Bool) : V := if b then T else F

partial def showV : V → String
  | .s s => s
  | .n n => toString n
  | .q xs => "<" ++ ", ".intercalate (xs.toList.map showV) ++ ">"

partial def veq : V → V → Bool
  | .s a, .s b => a == b
  | .n a, .n b => a == b
  | .q a, .q b => a.size == b.size && (a.zip b).all fun (u, w) => veq u w
  | _, _ => false

def isT (v : V) : Bool := match v with | .s "T" => true | _ => false

def MIN : Int := -(2 ^ 63)
def MAX : Int := 2 ^ 63 - 1

section
variable {m : Type → Type} [Monad m] [MonadExcept String m]

def num (n : Int) : m V :=
  if n < MIN || n > MAX then throw s!"a number past 64 bits: {n}" else pure (.n n)

def seq (x : V) : m (Array V) :=
  match x with
  | .q xs => pure xs
  | a => throw s!"expected sequence, got atom: {showV a}"

def pair (x : V) : m (V × V) := do
  let p ← seq x
  if p.size < 2 then throw s!"a pair expected: {showV x}"
  pure (p[0]!, p[1]!)

def int (x : V) : m Int :=
  match x with
  | .n n => pure n
  | a => throw s!"a number expected: {showV a}"

/-- Both numbers: numeric order; both texts: text order; anything else is bottom, so le stays an order. -/
def cmpAtoms (a b : V) : m Ordering :=
  match a, b with
  | .n x, .n y => pure (compare x y)
  | .s x, .s y => pure (compare x y)
  | _, _ => throw s!"compare across atom kinds: {showV a} vs {showV b}"
end

/-- Python's str.strip(cs) and str.rstrip(cs), which lex needs verbatim. -/
def pyStrip (s : List Char) (cs : List Char) : List Char :=
  ((s.dropWhile (cs.contains ·)).reverse.dropWhile (cs.contains ·)).reverse
def pyRstrip (s : List Char) (cs : List Char) : List Char :=
  (s.reverse.dropWhile (cs.contains ·)).reverse

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\x0B' || c == '\x0C' || c == '\r'

/-- lex: ten fields per token, as metamodel/resolution.md types it and every host answers it. -/
def lex (text : String) : V := Id.run do
  let cs := text.toList.toArray
  let mut spans : Array (Nat × Nat) := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\'' then
      let mut j := i + 1
      while j < cs.size && cs[j]! != '\'' do j := j + 1
      if j < cs.size then
        spans := spans.push (i, j + 1)
        i := j + 1
      else i := cs.size
    else i := i + 1
  let mut rows : Array V := #[]
  let mut s := 0
  while s < cs.size do
    if isSpace cs[s]! then s := s + 1; continue
    let mut e := s
    while e < cs.size && !isSpace cs[e]! do e := e + 1
    let tok := (cs.extract s e).toList
    let mut k := 0
    for h : idx in [0:spans.size] do
      let (a, b) := spans[idx]
      if s < b && a < e then k := idx + 1; break
    let qtext : List Char :=
      if k > 0 then
        let (a, b) := spans[k - 1]!
        (cs.extract (max s (a + 1)) (min e (b - 1))).toList
      else []
    let nopunct := pyStrip tok ['.', ';', ':', ',']
    let base := pyRstrip nopunct "0123456789".toList
    let n := tok.length
    let ends2 := n > 2 && tok.drop (n - 2) == ['-', '-']
    let starts2 := n > 2 && tok.take 2 == ['-', '-']
    let tpl : List Char :=
      if ends2 then tok.take (n - 1)
      else if starts2 then tok.drop 1
      else if n > 1 && tok.getLast? == some '-' then tok.take (n - 1)
      else if n > 1 && tok.head? == some '-' then tok.drop 1
      else tok
    let up := match base.head? with | some c => c ≥ 'A' && c ≤ 'Z' | none => false
    rows := rows.push (.q #[.s (String.ofList tok), .s (String.ofList nopunct), .s (String.ofList base),
      .s (String.ofList (nopunct.drop base.length)), .s (String.ofList tok).toLower, .s (String.ofList qtext), tv up,
      .s (String.ofList tpl), tv (k > 0), .n k])
    s := e
  return .q rows

section
variable {m : Type → Type} [Monad m] [MonadExcept String m] (defs : Defs) (reg : String → Option (V → m V))

/-- an error names the definitions it arose in, innermost first, as it unwinds out of them, the first 24. -/
def traced (e name : String) : String :=
  match e.splitOn " -- in " with
  | [_] => e ++ " -- in " ++ name
  | parts => if ((parts.getLast!).splitOn " < ").length < 24 then e ++ " < " ++ name else e

/-- Apply f to x with the definitions defs and the registrations reg, within fuel. -/
def ev : Nat → V → V → m V
  | 0, _, _ => throw "out of fuel"
  | fuel + 1, f, x =>
    match f with
    | .n i => do
      let xs ← (match x with | .q xs => pure xs | a => throw s!"selector {i} on atom: {showV a}")
      if i < 1 || i > xs.size then throw s!"selector {i} out of range {xs.size}"
      pure xs[(i - 1).toNat]!
    | .s name =>
      match defs[name]? with
      | some body => tryCatch (ev fuel body x) fun e => throw (traced e name)
      | none =>
        match name with
        | "id" => pure x
        | "tl" => do let a ← seq x; if a.size == 0 then throw "tl of <>" else pure (.q (a.extract 1 a.size))
        | "atom" => pure (tv (match x with | .q _ => false | _ => true))
        | "apndl" => do let (h, t) ← pair x; pure (.q (#[h] ++ (← seq t)))
        | "apndr" => do let (h, t) ← pair x; pure (.q ((← seq h).push t))
        | "distl" => do let (a, b) ← pair x; pure (.q ((← seq b).map fun e => .q #[a, e]))
        | "distr" => do let (a, b) ← pair x; pure (.q ((← seq a).map fun e => .q #[e, b]))
        | "cat" => do let (a, b) ← pair x; pure (.q ((← seq a) ++ (← seq b)))
        | "null" => pure (tv (match x with | .q a => a.size == 0 | _ => false))
        | "eq" => do let (a, b) ← pair x; pure (tv (veq a b))
        | "not" => pure (tv (!isT x))
        | "and" => do let (a, b) ← pair x; pure (tv (isT a && isT b))
        | "length" => do pure (.n (← seq x).size)
        | "lt" => do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) == .lt))
        | "le" => do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) != .gt))
        | "ge" => do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) != .lt))
        | "gt" => do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) == .gt))
        | "reverse" => do pure (.q (← seq x).reverse)
        | "trans" => do
            let rows ← seq x
            if rows.size == 0 then return .q #[]
            let w := (← seq rows[0]!).size
            let mut out : Array V := #[]
            for c in [0:w] do
              let mut col : Array V := #[]
              for r in rows do
                let rs ← seq r
                if c ≥ rs.size then throw s!"index {c} out of {rs.size}"
                col := col.push rs[c]!
              out := out.push (.q col)
            pure (.q out)
        | "+" => do let (a, b) ← pair x; num ((← int a) + (← int b))
        | "-" => do let (a, b) ← pair x; num ((← int a) - (← int b))
        | "*" => do let (a, b) ← pair x; num ((← int a) * (← int b))
        | "/" => do
            let (a, b) ← pair x
            let d ← int b
            if d == 0 then throw "division by zero"
            num (Int.tdiv (← int a) d)
        | "apply" => do let (g, y) ← pair x; ev fuel g y
        | "lex" => match x with | .s t => pure (lex t) | _ => throw "lex of a non-text"
        | "implode" => do
            let (sep, items) ← pair x
            let sepS ← (match sep with | .s s => pure s | .n n => pure (toString n) | _ => throw "implode on sequence")
            let parts ← (← seq items).mapM fun e =>
              match e with | .s s => pure s | .n n => pure (toString n) | _ => throw "implode on sequence"
            pure (.s (sepS.intercalate parts.toList))
        | "chars" => match x with
            | .s t => pure (.q (t.toList.toArray.map fun c => .s (String.singleton c)))
            | _ => throw "chars of a non-text"
        | "1r" => do let a ← seq x; if a.size == 0 then throw "1r of <>" else pure a[a.size - 1]!
        | "tlr" => do let a ← seq x; if a.size == 0 then throw "tlr of <>" else pure (.q (a.extract 0 (a.size - 1)))
        | _ => match reg name with
          | some impl => impl x
          | none => throw s!"unresolved atom: {name}"
    | .q form => do
      if form.size == 0 then throw "expected sequence, got <>"
      let head := form[0]!
      match head with
      | .s h =>
        if defs.contains h then ev fuel head (.q #[f, x])
        else match h with
          | "COMP" => do
              let mut v := x
              for j in [0:form.size - 1] do
                v ← ev fuel form[form.size - 1 - j]! v
              pure v
          | "COND" => do
              if isT (← ev fuel form[1]! x) then ev fuel form[2]! x else ev fuel form[3]! x
          | "ALPHA" => do pure (.q (← (← seq x).mapM fun e => ev fuel form[1]! e))
          | "INSERT" => do
              let xs ← seq x
              if xs.size == 0 then throw "INSERT on empty"
              let mut acc := xs[xs.size - 1]!
              for j in [0:xs.size - 1] do
                acc ← ev fuel form[1]! (.q #[xs[xs.size - 2 - j]!, acc])
              pure acc
          | "WHILE" => do
              let mut v := x
              for _ in [0:fuel] do
                if !isT (← ev fuel form[1]! v) then return v
                v ← ev fuel form[2]! v
              throw "WHILE out of fuel"
          | _ => throw s!"unknown form: {h}"
      | _ => ev fuel head (.q #[f, x])
end

/-- The pure mu: no registrations, over Except. -/
def evPure (defs : Defs) (fuel : Nat) (f x : V) : Except String V :=
  ev (m := Except String) defs (fun _ => none) fuel f x

end Mu
