import Lean
import Ast
import Ast.Native
/-! The lambda file, emitted. The definitions of the program are Lean functions, which is what the proofs are about.
This writes each of them, and each function they rely on, as a definition over Backus's primitives and combining forms:
`DEF("name", object);`. A definition is applied to the sequence of its arguments, `N(i)` selects one, `let` puts a value
before them, and a function that waits for more arguments is the object `<pap, f, x₁, …>`. -/
open Lean Compiler LCNF

namespace Emit

/-- A function's body, as an expression over its variables. -/
inductive T where
  | var (v : Name)
  | num (n : Nat)
  | text (s : String)
  | atom (s : String)
  | seq (xs : Array T)
  | part (i : Nat) (t : T)
  | call (f : Name) (args : Array T)
  | prim (f : String) (args : Array T)
  | pap (f : Name) (args : Array T)
  | app (f : T) (args : Array T)
  | cond (c a b : T)
  | bind (v : Name) (e b : T)
  | jp (j : Name) (ps : Array Name) (b scope : T)
  | jmp (j : Name) (args : Array T)
  | bot
  deriving Inhabited, BEq

/-- What the program calls of Lean and of `Base` and a host has as its own: the name, how many of the last arguments
count, and what it is made of. -/
def basis : Std.HashMap Name (Nat × (Array T → T)) := .ofList <|
  let p (n : Name) (k : Nat) (f : String) : Name × Nat × (Array T → T) := (n, k, .prim f)
  let le (a : Array T) : T := .prim "not" #[.prim "lt" #[a[1]!, a[0]!]]
  let text (xs : Array T) : T := .prim "text" #[.seq xs]
  let same (n : Name) : Name × Nat × (Array T → T) := (n, 1, (·[0]!))
  [ p ``Nat.add 2 "+", p ``Nat.sub 2 "monus", p ``Nat.mul 2 "*", p ``Nat.div 2 "/", p ``Nat.mod 2 "mod",
    p ``Nat.decEq 2 "eq", p ``Nat.beq 2 "eq", p ``instDecidableEqNat 2 "eq", p ``Nat.decLt 2 "lt", p ``Nat.blt 2 "lt",
    -- the compiler divides by a power of two so
    (``Nat.shiftRight, 2, fun a => match a[1]! with | .num k => .prim "/" #[a[0]!, .num (2 ^ k)] | _ => .bot),
    (``Nat.decLe, 2, le), (``Nat.ble, 2, le),
    (``Nat.succ, 1, fun a => .prim "+" #[a[0]!, .num 1]), (``Nat.pred, 1, fun a => .prim "monus" #[a[0]!, .num 1]),
    (``String.append, 2, fun a => text a), (``Ast.Text.cat, 2, fun a => text a),
    p ``Ast.Text.join 2 "implode", p ``String.decEq 2 "eq", p ``instDecidableEqString 2 "eq", p ``Ast.Text.same 2 "eq", p ``Ast.Text.less 2 "less",
    p ``Ast.Text.size 1 "size", p ``Ast.Text.codes 1 "codes", p ``Ast.Text.ofCodes 1 "ofcodes",
    p ``Ast.Text.sub 3 "sub", p ``Ast.Text.split 2 "split",
    p ``Bool.not 1 "not", p ``not 1 "not",
    p ``List.length 1 "length", p ``List.lengthTR 1 "length", p ``List.append 2 "cat", p ``List.appendTR 2 "cat",
    p ``List.reverse 1 "reverse", (``List.reverseAux, 2, fun a => .prim "cat" #[.prim "reverse" #[a[0]!], a[1]!]),
    p ``List.isEmpty 1 "null",
    p ``Ast.Sq.each 2 "each", p ``Ast.Sq.insert 3 "insert",
    (``Ast.Sq.flat, 1, fun a => .prim "insert" #[.seq #[.atom "COMP", .atom "cat", .seq #[.atom "CONS", .num 2, .num 1]], .prim "reverse" #[a[0]!], .seq #[]]),
    (``Ast.Cells.empty, 0, fun _ => .seq #[]), p ``Ast.Cells.fetch 3 "fetch", p ``Ast.Cells.has 2 "has",
    p ``Ast.Cells.store 3 "store", p ``Ast.Cells.values 1 "values", p ``Ast.Cells.names 1 "names", p ``Ast.Cells.size 1 "length",
    p ``Ast.Cells.restrict 3 "restrict", p ``Ast.distinct 1 "distinct",
    same ``Ast.Ob.ofNat, same ``Ast.Ob.ofText, same ``Ast.Ob.ofList, same ``Ast.Ob.ofStore, same ``Ast.Ob.items, same ``Ast.Ob.asStore,
    same ``Ast.Ob.number, same ``Ast.Ob.shown, p ``Ast.Ob.isNil 1 "null", (``Ast.Ob.atomic, 1, fun a => .prim "atomic" a),
    p ``Ast.Ob.same 2 "eq",
    (``Ast.Ob.part, 2, fun a => match a[1]! with | .num i => .part i a[0]! | i => .prim "apply" #[i, a[0]!]),
    p ``Ast.value 2 "apply", p ``Ast.Host.applied 2 "apply",
    -- what is given of atoms, from which the functions of `Native` are made
    p ``Arest.Native.chars 1 "chars", p ``Arest.Native.text 1 "text", p ``Arest.Native.code 1 "code", p ``Arest.Native.char 1 "char",
    same ``Arest.Native.shown, same ``Arest.Native.value, p ``Arest.Native.same 2 "eq", p ``Arest.Native.sameDigit 2 "eq",
    p ``Arest.Native.sameNat 2 "eq", p ``Arest.Native.sameName 2 "eq",
    p ``Ast.Host.fileText 1 "file" ]

/-- The functions that a host may have of its own, each with its definition. The first are applied to their operand itself. -/
def natives : List (String × Name × Bool) :=
  [("length", ``Arest.Native.length, true), ("reverse", ``Arest.Native.reverse, true),
   ("size", ``Arest.Native.size, true), ("codes", ``Arest.Native.codes, true), ("ofcodes", ``Arest.Native.ofCodes, true),
   ("values", ``Arest.Native.values, true),
   ("+", ``Arest.Native.add, false), ("*", ``Arest.Native.times, false), ("monus", ``Arest.Native.monus, false),
   ("/", ``Arest.Native.over, false), ("mod", ``Arest.Native.rest, false), ("lt", ``Arest.Native.lt, false), ("less", ``Arest.Native.less, false),
   ("apndr", ``Arest.Native.apndr, false), ("cat", ``Arest.Native.cat, false), ("at", ``Arest.Native.at', false),
   ("names", ``Ast.Native.names, true), ("restrict", ``Ast.Native.restrict, false), ("distinct", ``Ast.Native.distinct, true), ("distl", ``Ast.Native.distl, false), ("implode", ``Arest.Native.join, false),
   ("sub", ``Arest.Native.sub, false), ("split", ``Arest.Native.split, false), ("fetch", ``Arest.Native.fetch, false),
   ("has", ``Arest.Native.has, false), ("store", ``Arest.Native.store, false)]

/-- Those that take their operand itself. -/
def unary : List String := ["id", "tl", "null", "atom", "chars", "text", "code", "char", "atomic"] ++ ("not" :: (natives.filter (·.2.2)).map (·.1))

/-- The functions that a host registers: what they answer depends on more than their arguments. -/
def registered : List String := ["file"]

/-- The abilities: what every kind of object can be asked. A call of one is application, by metacomposition. -/
def abilities : List Name := [``Ast.join, ``Ast.fits, ``Ast.ready, ``Ast.cost, ``Ast.speaks, ``Ast.brings, ``Ast.keeps, ``Ast.compares', ``Ast.together, ``Ast.reads,
  ``Ast.denies, ``Ast.seeks, ``Ast.sources, ``Ast.width, ``Ast.figure, ``Ast.arity, ``Ast.tests, ``Ast.asks, ``Ast.formed, ``Ast.supplies, ``Ast.needs, ``Ast.gives,
  ``Ast.allows, ``Ast.home, ``Ast.tolds, ``Ast.tells, ``Ast.couples, ``Ast.run]

structure Known where
  decl : Decl .pure
  code : Code .pure
  /-- which parameters are passed -/
  keep : Array Bool := #[]
  effect : Bool := false

instance : Inhabited Known := ⟨{ decl := default, code := .unreach anyExpr }⟩

structure St where
  known : Std.HashMap Name Known := {}
  order : Array Name := #[]
  /-- the fewest arguments a function that waits for more is made with -/
  waits : Std.HashMap Name Nat := {}
  missing : Array String := #[]
  names : Std.HashMap Name String := {}
  taken : Std.HashSet String := {}
  /-- the definitions, each with its parameters -/
  out : Array (Name × Array Name × T) := #[]
  types : Std.HashMap FVarId Expr := {}
  /-- those that are one object -/
  consts : Std.HashMap Name T := {}
  lifted : Nat := 0

abbrev M := StateT St CoreM

/-- A name of a declaration without the marks of the compiler. -/
def plain (n : Name) : Name := Id.run do
  let mut n := n
  while (match n with | .str _ s => s == "_redArg" | _ => false) do n := n.getPrefix
  return n

def basis? (n : Name) : Option (Nat × (Array T → T)) := if plain n == ``getObjTagNat then some (1, (·[0]!)) else basis[plain n]?

def isDropped (t : Expr) : Bool := t.isVoid || t.isErased

/-! ### Which functions there are -/

partial def constsOf (c : Code .pure) (f : Name → Nat → M Unit) : M Unit := do
  match c with
  | .let d k => do
    match d.value with | .const n _ args _ => f n args.size | _ => pure ()
    constsOf k f
  | .fun d k _ => constsOf d.value f; constsOf k f
  | .jp d k => constsOf d.value f; constsOf k f
  | .cases cs => match cs with | .mk _ _ _ alts => for a in alts do
      match a with | .alt _ _ c _ => constsOf c f | .default c => constsOf c f
  | _ => pure ()

partial def visit (from' : Name) (n : Name) : M Unit := do
  if (← get).known.contains n || (basis? n).isSome || abilities.contains n then return
  if let some (.ctorInfo _) := (← getEnv).find? n then return
  let miss := modify fun (s : St) => { s with missing := s.missing.push s!"{n} for {from'}" }
  let some d ← (getDeclAt? n .mono : CoreM _) | miss; return
  let .code c := d.value | miss; return
  modify fun s => { s with known := s.known.insert n { decl := d, code := c } }
  constsOf c fun m k => do
    visit n m
    if let some x := (← get).known[m]? then
      if k < x.decl.params.size && x.decl.params.size > 0 then
        modify fun s => { s with waits := s.waits.insert m (min k ((s.waits[m]?).getD k)) }
  modify fun s => { s with order := s.order.push n }

/-! ### From the compiler's form to expressions -/

def typeOf (v : FVarId) : M Expr := return ((← get).types[v]?).getD anyExpr

structure Ctor where
  type : Name
  short : String
  /-- which fields there are -/
  fields : Array Bool
  kind : Nat   -- 0 one of a few atoms, 1 the only one, 2 one of several
  numParams : Nat

def ctorOf (n : Name) : M Ctor := do
  let some (.ctorInfo i) := (← getEnv).find? n | throwError "{n} is not a constructor"
  let some (.inductInfo t) := (← getEnv).find? i.induct | throwError "{n} has no type"
  let mut kind := if t.ctors.length == 1 then 1 else 2
  let mut any := false
  for c in t.ctors do
    if let some (.ctorInfo j) := (← getEnv).find? c then if j.numFields > 0 then any := true
  if !any then kind := 0
  let ty ← (getOtherDeclMonoType n : CoreM _)
  let ps := getParamTypes ty
  let fields := (Array.range i.numFields).map fun k => !(isDropped (ps[i.numParams + k]?.getD anyExpr))
  return { type := i.induct, short := n.getString!, fields, kind, numParams := i.numParams }

/-- The members of a sequence that the arguments give. -/
def made (c : Name) (args : Array T) : M T := do
  if c == ``Bool.true then return .atom "T"
  if c == ``Bool.false then return .atom "F"
  if c == ``List.nil || c == ``Option.none || c == ``PUnit.unit || c == ``Unit.unit then return .seq #[]
  let k ← ctorOf c
  let fs := args.extract k.numParams args.size
  if c == ``List.cons then return .prim "apndl" #[fs[0]!, fs[1]!]
  if c == ``Option.some then return .seq #[fs[0]!]
  if (k.type == ``ST.Out || k.type == ``Array) then return fs[0]!
  if k.kind == 0 then return .atom k.short
  let mut xs := #[]
  for i in [0:fs.size] do if k.fields[i]! then xs := xs.push fs[i]!
  return .seq (if k.kind == 1 then xs else #[.atom k.short] ++ xs)

abbrev Sub := Std.HashMap FVarId T

def argT (s : Sub) (a : Arg .pure) : T := match a with
  | .fvar v => (s[v]?).getD (.var v.name)
  | _ => .bot

/-- A function of primitives as the object that says it. -/
partial def formOf : T → Option T
  | .var (.num _ i) => some (.num (i + 1))
  | .prim f #[x] => (formOf x).map fun x => .seq #[.atom "COMP", .atom f, x]
  | .prim f xs => (xs.mapM formOf).map fun xs => .seq #[.atom "COMP", .atom f, .seq (#[.atom "CONS"] ++ xs)]
  | _ => none

def valueT (s : Sub) (ty : Expr) (v : LetValue .pure) : M T := do
  match v with
  | .lit (.nat n) => return .num n
  | .lit (.str x) => return .text x
  | .lit (.uint8 n) => return .num n.toNat
  | .lit (.uint16 n) => return .num n.toNat
  | .lit (.uint32 n) => return .num n.toNat
  | .lit (.uint64 n) => return .num n.toNat
  | .lit (.usize n) => return .num n.toNat
  | .erased => return .bot
  | .fvar f args => if args.isEmpty then return argT s (.fvar f) else
    if ty matches .forallE .. then throwError "a function is applied to only some of its arguments"
    return .app (argT s (.fvar f)) (args.map (argT s))
  | .proj ty i x _ =>
    let some (.inductInfo t) := (← getEnv).find? ty | throwError "a projection of {ty}"
    let k ← ctorOf t.ctors.head!
    if ty == ``ST.Out || ty == ``Array then return argT s (.fvar x)
    return .part (((List.range i).filter fun j => k.fields[j]!).length + 1) (argT s (.fvar x))
  | .const n _ args _ =>
    if let some (.ctorInfo _) := (← getEnv).find? n then return ← made n (args.map (argT s))
    if plain n == ``getObjTagNat then
      -- which constructor made a value is its first part, or the value itself where none has parts
      let some (.fvar v) := args.back? | throwError "the constructor of nothing"
      let some (.inductInfo t) := (← getEnv).find? ((← typeOf v).getAppFn.constName) | throwError "the constructor of a value of no known type"
      return if (← ctorOf t.ctors.head!).kind == 0 then argT s (.fvar v) else .part 1 (argT s (.fvar v))
    if abilities.contains n then
      if ty matches .forallE .. then throwError "{n} is applied to only some of its arguments"
      let xs := args.map (argT s)
      return .prim "apply" #[xs[0]!, .seq (#[.atom n.getString!] ++ xs.extract 1 xs.size)]
    if let some (k, f) := basis? n then
      -- the state of the world comes last and is not passed
      let mut args := args
      let types := (← get).types
      let world := fun (a : Option (Arg .pure)) => match a with | some (.fvar v) => ((types[v]?).map isDropped).getD false | _ => false
      while args.size > k && world args.back? do args := args.pop
      -- what a value of this type still waits for; the types among the arguments don't count
      let waits := ((getParamTypes ty).filter fun p => !(isDropped p)).size
      let n' := k - waits
      let xs := (args.extract (args.size - n') args.size).map (argT s)
      if xs.size < k then
        -- a primitive that waits for arguments
        let vs := (Array.range k).map fun i => T.var (.num `x i)
        match f vs with
        | .prim p ys => if ys == vs && !unary.contains p then return .pap (.str `primitive p) xs
        | _ => pure ()
        if xs.isEmpty then if let some o := formOf (f vs) then return o
        throwError "{n} waits for arguments"
      return f xs
    if let some c := (← get).consts[n]? then return c
    let some x := (← get).known[n]? | return .prim s!"? {n}" (args.map (argT s))
    let np := x.decl.params.size
    let mut xs := #[]
    for i in [0:min np args.size] do if x.keep[i]! then xs := xs.push (argT s args[i]!)
    if args.size < np then return .pap n xs
    let c := T.call n xs
    if args.size > np then return .app c ((args.extract np args.size).map (argT s))
    return c

/-- A call to a registered function. -/
def isRegistered (t : T) : Bool := match t with | .prim f _ => registered.contains f | _ => false

def isAtomic : T → Bool
  | .pap _ xs => xs.isEmpty
  | .var _ | .num _ | .atom _ | .bot => true
  | .seq xs => xs.isEmpty
  | .text _ => true
  | _ => false

partial def isConstant : T → Bool
  | .num _ | .atom _ | .text _ | .bot => true
  | .seq xs => xs.all isConstant
  | _ => false

/-- The jumps to `j` with the arguments that count. -/
def T.dropArgs (j : Name) (keep : Array Bool) : T → T
  | .jmp i args => .jmp i (if i == j then ((args.zip keep).filter (·.2)).map (·.1) else args)
  | .cond c a b => .cond c (dropArgs j keep a) (dropArgs j keep b)
  | .bind v e b => .bind v e (dropArgs j keep b)
  | .jp i ps b s => .jp i ps (dropArgs j keep b) (dropArgs j keep s)
  | t => t

mutual
partial def codeT (s : Sub) (c : Code .pure) : M T := do
  match c with
  | .let d k =>
    modify fun st => { st with types := st.types.insert d.fvarId d.type }
    let e ← valueT s d.type d.value
    if isAtomic e then codeT (s.insert d.fvarId e) k
    else return .bind d.fvarId.name e (← codeT s k)
  | .fun .. => throwError "a function within a function"
  | .jp d k =>
    for p in d.params do modify fun st => { st with types := st.types.insert p.fvarId p.type }
    let mut s' := s
    let mut ps := #[]
    for p in d.params do if isDropped p.type then s' := s'.insert p.fvarId .bot else ps := ps.push p.fvarId.name
    let keep := d.params.map fun p => !(isDropped p.type)
    let b ← codeT s' d.value
    let k ← codeT s k
    return .jp d.fvarId.name ps b (k.dropArgs d.fvarId.name keep)
  | .jmp j args => return .jmp j.name (args.map (argT s))
  | .return v => return argT s (.fvar v)
  | .unreach _ => return .bot
  | .cases (.mk ty _ x alts) => altsT s ty (argT s (.fvar x)) alts.toList

partial def altsT (s : Sub) (ty : Name) (d : T) : List (Alt .pure) → M T
  | [] => return .bot
  | [.default c] => codeT s c
  | [.alt n ps c _] => branchT s d ps n c
  | .default c :: _ => codeT s c
  | .alt n ps c _ :: rest => do
    let c ← branchT s d ps n c
    let r ← altsT s ty d rest
    match ← testT ty d n with
    | .prim "not" #[t] => return .cond t r c
    | t => return .cond t c r

partial def testT (ty : Name) (d : T) (ctor : Name) : M T := do
  if ty == ``Bool then return if ctor == ``Bool.true then d else .prim "not" #[d]
  if ctor == ``List.nil || ctor == ``Option.none then return .prim "null" #[d]
  if ctor == ``List.cons || ctor == ``Option.some then return .prim "not" #[.prim "null" #[d]]
  let k ← ctorOf ctor
  return .prim "eq" #[if k.kind == 0 then d else .part 1 d, .atom k.short]

partial def branchT (s : Sub) (d : T) (params : Array (Param .pure)) (ctor : Name) (code : Code .pure) : M T := do
  for p in params do modify fun st => { st with types := st.types.insert p.fvarId p.type }
  -- a part that there is not is nothing
  let mut s := s
  for p in params do if isDropped p.type then s := s.insert p.fvarId .bot
  if ctor == ``List.cons then
    return .bind params[0]!.fvarId.name (.part 1 d) (.bind params[1]!.fvarId.name (.prim "tl" #[d]) (← codeT s code))
  if ctor == ``Option.some then return .bind params[0]!.fvarId.name (.part 1 d) (← codeT s code)
  if params.isEmpty then return ← codeT s code
  let k ← ctorOf ctor
  if (k.type == ``ST.Out || k.type == ``Array) then return ← codeT (s.insert params[0]!.fvarId d) code
  let mut at' := if k.kind == 1 then 1 else 2
  let mut binds : Array (Name × T) := #[]
  for i in [0:params.size] do
    if k.fields[i]! then binds := binds.push (params[i]!.fvarId.name, .part at' d); at' := at' + 1
    else s := s.insert params[i]!.fvarId .bot
  return binds.foldr (fun (v, e) b => .bind v e b) (← codeT s code)
end

/-! ### Simpler expressions of the same meaning -/

partial def T.subst (s : Std.HashMap Name T) (t : T) : T :=
  if s.isEmpty then t else
  match t with
  | .var v => (s[v]?).getD t
  | .seq xs => .seq (xs.map (subst s))
  | .part i t => match subst s t with
    | .seq xs => if h : 0 < i ∧ i ≤ xs.size then xs[i-1] else .bot
    | t => .part i t
  | .call f xs => .call f (xs.map (subst s))
  | .prim f xs => .prim f (xs.map (subst s))
  | .pap f xs => .pap f (xs.map (subst s))
  | .app f xs => .app (subst s f) (xs.map (subst s))
  | .cond c a b => .cond (subst s c) (subst s a) (subst s b)
  | .bind v e b => .bind v (subst s e) (subst s b)
  | .jp j ps b k => .jp j ps (subst s b) (subst s k)
  | .jmp j xs => .jmp j (xs.map (subst s))
  | t => t

/-- How often a variable is used, up to two. -/
partial def T.uses (v : Name) (t : T) : Nat :=
  match t with
  | .var u => if u == v then 1 else 0
  | .seq xs | .call _ xs | .prim _ xs | .pap _ xs | .jmp _ xs => many xs
  | .part _ t => t.uses v
  | .app f xs => f.uses v + many xs
  | .cond c a b => c.uses v + a.uses v + b.uses v
  | .bind _ e b => e.uses v + b.uses v
  | .jp _ _ b k => b.uses v + k.uses v
  | _ => 0
where many (xs : Array T) : Nat := xs.foldl (fun n x => if n > 1 then n else n + x.uses v) 0

partial def T.jumps (j : Name) : T → Nat
  | .jmp i _ => if i == j then 1 else 0
  | .cond _ a b => a.jumps j + b.jumps j
  | .bind _ _ b => b.jumps j
  | .jp _ _ b k => b.jumps j + k.jumps j
  | _ => 0

partial def T.weight : T → Nat
  | .seq xs | .prim _ xs => 1 + many xs
  | .call _ xs | .pap _ xs | .jmp _ xs => 1 + many xs
  | .part _ t => 1 + t.weight
  | .app f xs => 2 + f.weight + many xs
  | .cond c a b => 1 + c.weight + a.weight + b.weight
  | .bind _ e b => 1 + e.weight + b.weight
  | .jp _ _ b k => 1 + b.weight + k.weight
  | .text s => 1 + s.length / 40
  | _ => 1
where many (xs : Array T) : Nat := xs.foldl (fun n x => n + x.weight) 0

/-- Whether every end of an expression is a jump to `j`, or no end at all. -/
partial def T.allJump (j : Name) (inner : List Name) : T → Bool
  | .jmp i _ => i == j || inner.contains i
  | .bot => true
  | .cond _ a b => a.allJump j inner && b.allJump j inner
  | .bind _ _ b => b.allJump j inner
  | .jp i _ b k => b.allJump j inner && k.allJump j (i :: inner)
  | _ => false

partial def T.mapJumps (j : Name) (f : Array T → T) : T → T
  | .jmp i xs => if i == j then f xs else .jmp i xs
  | .cond c a b => .cond c (a.mapJumps j f) (b.mapJumps j f)
  | .bind v e b => .bind v e (b.mapJumps j f)
  | .jp i ps b k => .jp i ps (b.mapJumps j f) (k.mapJumps j f)
  | t => t

partial def T.free (bound : List Name) (acc : Array Name) : T → Array Name
  | .var v => if bound.contains v || acc.contains v then acc else acc.push v
  | .seq xs | .call _ xs | .prim _ xs | .pap _ xs | .jmp _ xs => xs.foldl (fun a x => x.free bound a) acc
  | .part _ t => t.free bound acc
  | .app f xs => xs.foldl (fun a x => x.free bound a) (f.free bound acc)
  | .cond c a b => b.free bound (a.free bound (c.free bound acc))
  | .bind v e b => b.free (v :: bound) (e.free bound acc)
  | .jp _ ps b k => k.free bound (b.free (ps.toList ++ bound) acc)
  | _ => acc

partial def T.pure (eff : Name → Bool) : T → Bool
  | .seq xs | .pap _ xs => xs.all (T.pure eff)
  | .prim f xs => !registered.contains f && xs.all (T.pure eff)
  | .call f xs => !eff f && xs.all (T.pure eff)
  | .part _ t => t.pure eff
  | .app .. => false
  | .cond c a b => c.pure eff && a.pure eff && b.pure eff
  | .bind _ e b => e.pure eff && b.pure eff
  | .jp .. | .jmp .. => false
  | _ => true

/-- Texts that follow one another are one. -/
def joined (x : T) : T := match x with
  | .seq ys =>
    let ys : Array T := ys.foldl (fun (out : Array T) (y : T) => match y with
      | .prim "text" #[.seq zs] => out ++ zs
      | y => out.push y) #[]
    let ys : Array T := ys.foldl (fun (out : Array T) (y : T) => match out.back?, y with
      | some (.text a), .text b => out.pop.push (.text (a ++ b))
      | _, .text "" => out
      | _, y => out.push y) #[]
    match ys with
    | #[] => .text ""
    | #[.text a] => .text a
    | ys => .prim "text" #[.seq ys]
  | x => .prim "text" #[x]

partial def simp (eff : Name → Bool) (lift : Array Name → T → M Name) (t : T) : M T := do
  match t with
  | .seq xs => return .seq (← xs.mapM (simp eff lift))
  | .part i t =>
    match ← simp eff lift t with
    | .seq xs => if (xs.all (T.pure eff)) && 0 < i && i ≤ xs.size then return xs[i-1]! else return .part i (.seq xs)
    | t => return .part i t
  | .call f xs => return .call f (← xs.mapM (simp eff lift))
  | .prim "text" #[x] => return joined (← simp eff lift x)
  | .prim "null" #[t] =>
    match ← simp eff lift t with
    | .seq xs => if xs.all (T.pure eff) then return .atom (if xs.isEmpty then "T" else "F") else return .prim "null" #[.seq xs]
    | t => return .prim "null" #[t]
  | .prim "not" #[t] =>
    match ← simp eff lift t with
    | .atom "T" => return .atom "F"
    | .atom "F" => return .atom "T"
    | .prim "not" #[t] => return t
    | t => return .prim "not" #[t]
  | .prim "eq" #[a, b] =>
    match ← simp eff lift a, ← simp eff lift b with
    | .atom a, .atom b => return .atom (if a == b then "T" else "F")
    | a, b => return .prim "eq" #[a, b]
  | .prim "cat" #[a, b] =>
    match ← simp eff lift a, ← simp eff lift b with
    | .seq #[], b => return b
    | a, .seq #[] => return a
    | .seq xs, .seq ys => return .seq (xs ++ ys)
    | a, .seq #[y] => return .prim "apndr" #[a, y]
    | .seq #[x], b => return .prim "apndl" #[x, b]
    | a, b => return .prim "cat" #[a, b]
  | .prim "apndl" #[a, b] =>
    match ← simp eff lift a, ← simp eff lift b with
    | a, .seq ys => return .seq (#[a] ++ ys)
    | a, b => return .prim "apndl" #[a, b]
  | .prim "apndr" #[a, b] =>
    match ← simp eff lift a, ← simp eff lift b with
    | .seq xs, b => return .seq (xs.push b)
    | a, b => return .prim "apndr" #[a, b]
  | .prim f xs => return .prim f (← xs.mapM (simp eff lift))
  | .pap f xs => return .pap f (← xs.mapM (simp eff lift))
  | .app f xs => return .app (← simp eff lift f) (← xs.mapM (simp eff lift))
  | .cond c a b =>
    match ← simp eff lift c with
    | .atom "T" => simp eff lift a
    | .atom "F" => simp eff lift b
    | c =>
      -- what was asked is known in either way
      let is := fun (t : String) (x : T) => match c with | .var v => x.subst (.ofList [(v, .atom t)]) | .prim "not" #[.var v] => x.subst (.ofList [(v, .atom (if t == "T" then "F" else "T"))]) | _ => x
      let a ← simp eff lift (is "T" a)
      let b ← simp eff lift (is "F" b)
      let (c, a, b) := match c with | .prim "not" #[c] => (c, b, a) | c => (c, a, b)
      if a == .atom "T" && b == .atom "F" then return c
      if a == .atom "F" && b == .atom "T" then return .prim "not" #[c]
      return .cond c a b
  | .bind v e b =>
    let e ← simp eff lift e
    if isAtomic e || isConstant e && e.weight ≤ 12 then return ← simp eff lift (b.subst (.ofList [(v, e)]))
    if let .bind u x y := e then return ← simp eff lift (.bind u x (.bind v y b))
    if e.pure eff then
      let n := b.uses v
      if n == 0 then return ← simp eff lift b
      if n == 1 then return ← simp eff lift (b.subst (.ofList [(v, e)]))
    let b ← simp eff lift b
    if e.pure eff then
      let n := b.uses v
      if n == 0 then return b
      if n == 1 then return ← simp eff lift (b.subst (.ofList [(v, e)]))
    if b == .var v then return e
    return .bind v e b
  | .jp j ps b k =>
    let n := k.jumps j
    let put := fun (b : T) (args : Array T) => (ps.zip args).foldr (fun (p, a) b => T.bind p a b) b
    if n == 0 then return ← simp eff lift k
    if n == 1 || b.weight ≤ 10 then return ← simp eff lift (k.mapJumps j (put b))
    if k.allJump j [] then
      if ps.size == 1 then return ← simp eff lift (.bind ps[0]! (k.mapJumps j (·[0]!)) b)
      let e ← simp eff lift (k.mapJumps j .seq)
      if ps.isEmpty && e.pure eff then return ← simp eff lift b
      return ← simp eff lift (.bind j e (b.subst (.ofList ((List.range ps.size).map fun i => (ps[i]!, T.part (i + 1) (.var j))))))
    let b ← simp eff lift b
    if b.weight ≤ 10 then return ← simp eff lift (k.mapJumps j (put b))
    let outer := b.free ps.toList #[]
    -- what jumps further out from within stays a jump, so the outer one is given its place first
    let f ← lift (ps ++ outer) b
    simp eff lift (k.mapJumps j fun args => .call f (args ++ outer.map .var))
  | .jmp j xs => return .jmp j (← xs.mapM (simp eff lift))
  | t => return t

/-! ### Written -/

def quoted (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ (match c with | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t" | c => c.toString)
  return out ++ "\""

def odd (s : String) : Bool := s.any fun c => c.toNat < 32 && c != '\n' && c != '\r' && c != '\t'

/-- A constant, if the expression is one. -/
partial def constant? : T → Option String
  -- a numeral is the same atom, and no language has a number that it cannot hold
  | .num n => some (if n < 1000000000 then s!"N({n})" else s!"A(\"{n}\")")
  | .text s => if odd s then none else some s!"A({quoted s})"
  | .atom s => some s!"A({quoted s})"
  | .bot => some "PHI()"
  | .seq xs => if xs.isEmpty then some "PHI()" else (xs.mapM constant?).map fun ys => "S(" ++ ",".intercalate ys.toList ++ ")"
  | _ => none

def comp (fs : List String) : String := "S(A(\"COMP\")," ++ ",".intercalate fs ++ ")"

/-- The parts of the first member, and then the rest. -/
def beside (n : Nat) (first : String) (rest : List String) : String :=
  "S(A(\"CONS\")," ++ ",".intercalate ((List.range n).map (fun i => comp [s!"N({i + 1})", first]) ++ rest) ++ ")"

mutual
partial def write (name : Name → String) (env : List Name) (t : T) : String :=
  if let some c := constant? t then s!"K({c})" else
  match t with
  | .var v => match env.idxOf? v with | some i => s!"N({i + 1})" | none => s!"? {v}"
  | .text s =>
    -- a character that a text of the file cannot hold is made from its number
    let ps := (s.toList.splitBy fun a b => (a.toNat < 32) == (b.toNat < 32)).map fun p =>
      if (p.head!).toNat < 32 then T.prim "ofcodes" #[.seq (p.map fun c => T.num c.toNat).toArray] else T.text (String.ofList p)
    match ps with
    | [p] => write name env p
    | ps => write name env (.prim "text" #[.seq ps.toArray])
  | .seq xs => writeCons name env xs
  | .part i t => comp (s!"N({i})" :: writeSteps name env t)
  | .call f xs => if whole env xs then s!"A({quoted (name f)})" else comp [s!"A({quoted (name f)})", writeCons name env xs]
  -- apply to all, and insert. What the function has beside its operand is put before each member first.
  | .prim "each" #[f, xs] => match f with
    | .pap g caps =>
      if caps.isEmpty then comp [s!"S(A(\"ALPHA\"),{comp [s!"A({quoted (name g)})", "S(A(\"CONS\"),A(\"id\"))"]})", write name env xs]
      else if caps.size == 1 then comp [s!"S(A(\"ALPHA\"),A({quoted (name g)}))", "A(\"distl\")", writeCons name env #[caps[0]!, xs]]
      else comp [s!"S(A(\"ALPHA\"),{comp [s!"A({quoted (name g)})", beside caps.size "N(1)" ["N(2)"]]})", "A(\"distl\")", writeCons name env #[.seq caps, xs]]
    | f => match constant? f with
      | some f => comp [s!"S(A(\"ALPHA\"),{comp [f, "S(A(\"CONS\"),A(\"id\"))"]})", write name env xs]
      | none => comp ["A(\"apply\")", writeCons name env #[.seq #[.atom "ALPHA", .seq #[.atom "COMP", f, .seq #[.atom "CONS", .atom "id"]]], xs]]
  | .prim "insert" #[f, xs, b] => match f with
    | .pap g caps =>
      if caps.isEmpty then comp [s!"S(A(\"INSERT\"),A({quoted (name g)}))", "A(\"apndr\")", writeCons name env #[xs, b]]
      else
        let one := if caps.size == 1 then "S(A(\"CONS\")," ++ comp ["N(1)", "N(1)"] ++ "," ++ comp ["N(2)", "N(1)"] ++ ",N(2))"
          else "S(A(\"CONS\")," ++ ",".intercalate ((List.range caps.size).map fun i => comp [s!"N({i + 1})", "N(1)", "N(1)"]) ++ "," ++ comp ["N(2)", "N(1)"] ++ ",N(2))"
        comp [s!"S(A(\"INSERT\"),{comp [s!"A({quoted (name g)})", one]})", "A(\"apndr\")",
          "S(A(\"CONS\")," ++ comp ["A(\"distl\")", writeCons name env #[if caps.size == 1 then caps[0]! else .seq caps, xs]] ++ "," ++ write name env b ++ ")"]
    | f => match constant? f with
      | some f => comp [s!"S(A(\"INSERT\"),{f})", "A(\"apndr\")", writeCons name env #[xs, b]]
      | none => comp ["A(\"apply\")", writeCons name env #[.seq #[.atom "INSERT", f], .prim "apndr" #[xs, b]]]
  | .prim f xs =>
    if xs.size == 1 then comp (s!"A({quoted f})" :: writeSteps name env xs[0]!)
    else if whole env xs then s!"A({quoted f})" else comp [s!"A({quoted f})", writeCons name env xs]
  | .pap f xs => writeCons name env (#[.atom "pap", .atom (name f)] ++ xs)
  | .app f xs => comp ["A(\"apply\")", writeCons name env #[f, .seq xs]]
  | .cond c a b => s!"S(A(\"COND\"),{write name env c},{write name env a},{write name env b})"
  | .bind v e b => s!"S(A(\"let\"),{write name env e},{write name (v :: env) b})"
  | _ => "? jump"
partial def writeCons (name : Name → String) (env : List Name) (xs : Array T) : String :=
  if xs.isEmpty then "K(PHI())" else "S(A(\"CONS\")," ++ ",".intercalate (xs.map (write name env)).toList ++ ")"
partial def whole (env : List Name) (xs : Array T) : Bool := xs.size == env.length && (xs.toList.zip env).all fun (x, v) => x == .var v
partial def writeSteps (name : Name → String) (env : List Name) (t : T) : List String := match t with
  | .part i t => s!"N({i})" :: writeSteps name env t
  | t => [write name env t]
end

partial def T.depth : T → Nat
  | .seq xs | .prim _ xs | .pap _ xs | .jmp _ xs => 1 + many xs
  | .call _ xs => 2 + many xs
  | .part _ t => 1 + t.depth
  | .app f xs => 3 + max f.depth (many xs)
  | .cond c a b => 1 + max c.depth (max a.depth b.depth)
  | .bind _ e b => 1 + max e.depth b.depth
  | .jp _ _ b k => 1 + max b.depth k.depth
  | _ => 1
where many (xs : Array T) : Nat := xs.foldl (fun n x => max n x.depth) 0

/-- A definition that nests too deep for a host's language to read is given in parts. -/
partial def split (limit : Nat) (lift : Array Name → T → M Name) (t : T) : M T := do
  if t.depth ≤ limit then return t
  let part (x : T) : M T := do
    let x ← split limit lift x
    if x.depth < limit then return x
    let vs := x.free [] #[]
    return .call (← lift vs x) (vs.map .var)
  match t with
  | .bind v e b => return .bind v (← split (limit - 1) lift e) (← part b)
  | .cond c a b => return .cond (← part c) (← part a) (← part b)
  | .seq xs => return .seq (← xs.mapM (split (limit - 1) lift))
  | .prim f xs => return .prim f (← xs.mapM (split (limit - 1) lift))
  | .call f xs => return .call f (← xs.mapM (split (limit - 2) lift))
  | .pap f xs => return .pap f (← xs.mapM (split (limit - 1) lift))
  | .app f xs => return .app (← split (limit - 2) lift f) (← xs.mapM (split (limit - 3) lift))
  | .part i t => return .part i (← split (limit - 1) lift t)
  | t => return t

/-! ### The file -/

/-- Whether a part of a name is one that a person gave. -/
def ownWord (c : Name) : Bool := !c.toString.startsWith "_" && !c.toString.all Char.isDigit
/-- A readable name: the parts that a person gave, and a number where that names more than one. -/
def nameOf (n : Name) : M String := do
  if let some s := (← get).names[n]? then return s
  let good := fun (ps : List String) => ps.filter fun p => p != "Arest" && p != "Ast" && !(p.startsWith "_") && !(p.startsWith "spec_") && !(p.all Char.isDigit)
  -- a function made for one use is named after what uses it
  let sides := (n.components.map (·.toString)).splitBy fun a b => a != "_at_" && b != "_at_"
  let sides := (sides.map good).filter (!·.isEmpty)
  let parts := match sides with
    | [] => ["x"]
    | [one] => one
    | first :: rest => rest.getLast! ++ [first.getLast!]
  let base := ".".intercalate (parts.map fun p => if p.startsWith "«" then ((p.drop 1).dropEnd 1).toString else p)
  let mut s := base
  let mut i := 1
  while (← get).taken.contains s do s := s!"{base}.{i}"; i := i + 1
  modify fun st => { st with names := st.names.insert n s, taken := st.taken.insert s }
  return s

partial def dependsOn (eff : Std.HashSet Name) (c : Code .pure) : Bool := match c with
  | .let d k => (match d.value with
    | .const m _ _ _ => eff.contains m || (match basis? m with | some (k, f) => isRegistered (f (Array.replicate k .bot)) | none => false)
    | .fvar _ args => !args.isEmpty
    | _ => false) || dependsOn eff k
  | .fun d k _ | .jp d k => dependsOn eff d.value || dependsOn eff k
  | .cases (.mk _ _ _ alts) => alts.any fun a => match a with | .alt _ _ c _ | .default c => dependsOn eff c
  | _ => false

partial def usedIn (c : Code .pure) (acc : Std.HashSet Name) : Std.HashSet Name :=
  let arg := fun (acc : Std.HashSet Name) (a : Arg .pure) => match a with | .fvar v => acc.insert v.name | _ => acc
  match c with
  | .let d k => usedIn k (match d.value with
    | .fvar v args => args.foldl arg (acc.insert v.name)
    | .proj _ _ v _ => acc.insert v.name
    | .const _ _ args _ => args.foldl arg acc
    | _ => acc)
  | .fun d k _ | .jp d k => usedIn k (usedIn d.value acc)
  | .jmp _ args => args.foldl arg acc
  | .return v => acc.insert v.name
  | .cases (.mk _ _ v alts) => alts.foldl (fun acc a => match a with | .alt _ _ c _ | .default c => usedIn c acc) (acc.insert v.name)
  | _ => acc

def follow (al : Std.HashMap Name Name) (n : Name) : Name := Id.run do
  let mut n := n
  for _ in [0:20] do match al[n]? with | some m => n := m | none => return n
  return n

def named (names : Std.HashMap Name String) (al : Std.HashMap Name Name) (n : Name) : String :=
  match n with
  | .str `primitive p => p
  | n => (names[follow al n]?).getD s!"? {n}"

/-- What is said of an object as such, and the two forms of the program beside Backus's: a form is applied to itself and the
operand (13.3.2). -/
def forms : Array (String × String) := #[
  ("= atomic", "S(A(\"COND\"),A(\"null\"),K(A(\"F\")),A(\"atom\"))"),
  -- <ALPHA, f>:<x1, .., xn> = <f:x1, .., f:xn>, and <INSERT, f>:<x1, .., xn> = f:<x1, <INSERT, f>:<x2, .., xn>>
  ("= ALPHA", "S(A(\"COND\"),S(A(\"COMP\"),A(\"null\"),N(2)),K(PHI()),S(A(\"COMP\"),A(\"apndl\"),S(A(\"CONS\")," ++
    "S(A(\"COMP\"),A(\"apply\"),S(A(\"CONS\"),S(A(\"COMP\"),N(2),N(1)),S(A(\"COMP\"),N(1),N(2)))),S(A(\"COMP\"),A(\"apply\"),S(A(\"CONS\"),N(1),S(A(\"COMP\"),A(\"tl\"),N(2)))))))"),
  ("= INSERT", "S(A(\"COND\"),S(A(\"COMP\"),A(\"null\"),A(\"tl\"),N(2)),S(A(\"COMP\"),N(1),N(2)),S(A(\"COMP\"),A(\"apply\"),S(A(\"CONS\"),S(A(\"COMP\"),N(2),N(1)),S(A(\"CONS\")," ++
    "S(A(\"COMP\"),N(1),N(2)),S(A(\"COMP\"),A(\"apply\"),S(A(\"CONS\"),N(1),S(A(\"COMP\"),A(\"tl\"),N(2))))))))"),
  ("= not", "S(A(\"COND\"),A(\"id\"),K(A(\"F\")),K(A(\"T\")))"),
  -- <let, e, f>:x = f:<e:x, ..x>
  ("= let", "S(A(\"COMP\"),A(\"apply\"),S(A(\"CONS\"),S(A(\"COMP\"),N(3),N(1)),S(A(\"COMP\"),A(\"apndl\"),S(A(\"CONS\"),S(A(\"COMP\"),A(\"apply\")," ++
    "S(A(\"CONS\"),S(A(\"COMP\"),N(2),N(1)),N(2))),N(2)))))"),
  -- <pap, f, ..a>:x = f:<..a, ..x>
  ("= pap", "S(A(\"COMP\"),A(\"apply\"),S(A(\"CONS\"),S(A(\"COMP\"),N(2),N(1)),S(A(\"COMP\"),A(\"cat\"),S(A(\"CONS\"),S(A(\"COMP\"),A(\"tl\"),A(\"tl\"),N(1)),N(2)))))")]

/-- What the kinds answer: ability, kind and function, and the function of any other kind. -/
structure Kinds where
  answers : List (String × List (String × Name))
  others : List (String × Name)

/-- The definition of a kind: the operand is ⟨object, ⟨ability, argument, …⟩⟩. -/
def kindT (known : Std.HashMap Name Known) (fs : List (String × Name)) (last : T) : T :=
  let y := T.var `y
  fs.foldr (fun (a, f) b =>
    let keep := ((known[f]?).map (·.keep)).getD #[]
    let args := (Array.range keep.size).filter (keep[·]!) |>.map fun i => if i == 0 then T.var `o else .part (i + 1) y
    .cond (.prim "eq" #[.part 1 y, .atom a]) (.call f args) b) last

def run (roots : List Name) (kinds : Kinds) : M (Array (String × String)) := do
  -- names that a host or a kind has
  for (_, ks) in kinds.answers do for (k, _) in ks do
    if unary.contains k || natives.any (·.1 == k) || registered.contains k then throwError "the kind {k} has the name of a function"
  let own := unary ++ natives.map (·.1) ++ registered ++ ["apndl", "eq", "apply", "let", "pap", "otherwise"] ++ kinds.answers.flatMap (·.2.map (·.1))
  modify fun s => { s with taken := own.foldl (·.insert ·) s.taken }
  let all' := kinds.answers.flatMap (·.2.map (·.2)) ++ kinds.others.map (·.2)
  for r in roots ++ all' do visit `file r
  for f in all' do if ((← get).known[f]?).isNone then throwError "{f} is no function of its own"
  let st ← get
  if !st.missing.isEmpty then throwError "no definition of {st.missing.toList}"
  -- what depends on the world
  let mut eff : Std.HashSet Name := {}
  let mut more := true
  while more do
    more := false
    for n in st.order do
      if !eff.contains n && dependsOn eff st.known[n]!.code then eff := eff.insert n; more := true
  -- which parameters are passed
  for n in st.order do
    let x := st.known[n]!
    let w := st.waits[n]?
    let names := usedIn x.code {}
    let mut keep := #[]
    for i in [0:x.decl.params.size] do
      let p := x.decl.params[i]!
      let needed := !isDropped p.type && names.contains p.fvarId.name
      keep := keep.push (match w with | some k => i ≥ k || needed | none => needed)
    if eff.contains n && keep.size > 0 && !(keep.any id) then keep := keep.set! 0 true
    modify fun s => { s with known := s.known.insert n { x with keep, effect := eff.contains n } }
  let effects := eff
  let isEff := fun (n : Name) => effects.contains n || (match n with | .num p _ => effects.contains p | _ => false)
  for n in st.order do
    let x := (← get).known[n]!
    modify fun s => { s with types := {} }
    for p in x.decl.params do modify fun s => { s with types := s.types.insert p.fvarId p.type }
    let mut s : Sub := {}
    let mut ps := #[]
    for i in [0:x.decl.params.size] do
      let p := x.decl.params[i]!
      if x.keep[i]! then ps := ps.push p.fvarId.name else s := s.insert p.fvarId .bot
    let t ← try codeT s x.code catch e => throwError "{n}: {e.toMessageData}"
    let lift := fun (qs : Array Name) (b : T) => do
      let k := (← get).lifted + 1
      let f := Name.num n k
      modify fun s => { s with lifted := k, out := s.out.push (f, qs, b) }
      return f
    let at' := (← get).out.size
    let t ← simp isEff lift t
    if ps.isEmpty && isConstant t && t.weight ≤ 12 then modify fun s => { s with consts := s.consts.insert n t }
    modify fun s => { s with out := s.out.push (n, ps, t) }
    -- deep ones in parts
    for i in [at':(← get).out.size] do
      let (f, qs, b) := (← get).out[i]!
      let b ← split 60 lift b
      modify fun s => { s with out := s.out.set! i (f, qs, b) }
  -- one definition for each kind, under its name
  let ks := (kinds.answers.flatMap (·.2.map (·.1))).eraseDups
  let known := (← get).known
  let other := `otherwise
  modify fun s => { s with out := s.out.push (other, #[`o, `y], kindT known kinds.others .bot), names := s.names.insert other "otherwise" }
  for k in ks do
    let fs := kinds.answers.filterMap fun (a, l) => (l.find? (·.1 == k)).map fun (_, f) => (a, f)
    let n := Name.mkSimple k
    modify fun s => { s with out := s.out.push (n, #[`o, `y], kindT known fs (.call other #[.var `o, .var `y])), names := s.names.insert n k }
  -- the names that a person gave come first, and then those of a definition's parts
  for (n, _, _) in (← get).out do if n.components.all ownWord then let _ ← nameOf n
  for (n, _, _) in (← get).out do if n.components.getLast? == some `_redArg && n.getPrefix.components.all ownWord then let _ ← nameOf n
  let mut parts : Std.HashMap Name Nat := {}
  for n in (← get).order do let _ ← nameOf n
  for (f, _, _) in (← get).out do
    if let .num p _ := f then if (← get).known.contains p && !(← get).known.contains f then
      let k := (parts[p]?).getD 0 + 1
      parts := parts.insert p k
      let s ← nameOf p
      modify fun st => { st with names := st.names.insert f s!"{s}/{k}" }
  if (← IO.getEnv "NAMES").isSome then for (n, _, _) in (← get).out do IO.println s!"{((← get).names[n]?).getD ""} = {n}"
  -- definitions that say the same are one
  let names := (← get).names
  let mut alias : Std.HashMap Name Name := {}
  let mut out := (← get).out
  let mut again := true
  while again do
    again := false
    let mut seen : Std.HashMap String Name := {}
    let mut kept := #[]
    let al := alias
    let mut new := alias
    for (f, ps, b) in out do
      -- a definition that only goes on to another is that one
      if let .call g xs := b then if g != f && whole ps.toList xs && !al.contains g then
        new := new.insert f g; again := true; continue
      let nm := fun (n : Name) => if n == f then "@" else named names al n
      let s := write nm ps.toList b
      match seen[s]? with
      | some g => new := new.insert f g; again := true
      | none => seen := seen.insert s f; kept := kept.push (f, ps, b)
    alias := new
    out := kept
  let al := alias
  -- a function that only went on to a part of it gives the part its name
  let plain := fun (n : Name) => n.components.all ownWord
  let mut names := names
  let mut given : Std.HashSet Name := {}
  for (f, _, _) in (← get).out do
    if al.contains f && plain f then
      let mut g := f
      while al.contains g do g := (al[g]?).getD g
      if !plain g && !given.contains g then
        names := names.insert g ((names[f]?).getD ""); given := given.insert g
  let nm := named names al
  let own := natives.toArray.map fun (n, f, one) =>
    ("= " ++ n, if one then s!"S(A(\"COMP\"),A({quoted (nm f)}),S(A(\"CONS\"),A(\"id\")))" else s!"A({quoted (nm f)})")
  return own ++ forms ++ out.map fun (f, ps, b) => (nm f, write nm ps.toList b)

unsafe def kindsOf : CoreM Kinds := do
  let answers ← abilities.mapM fun a => return (a.getString!, ← evalConst (List (String × Name)) (a ++ `kinds))
  return { answers, others := abilities.map fun a => (a.getString!, a ++ `other) }

unsafe def file (roots : List Name) : CoreM String := do
  let (ds, _) ← (run roots (← kindsOf)).run {}
  return "\n".intercalate (ds.map fun (n, b) => s!"DEF({quoted n},{b});").toList ++ "\n"

end Emit

/-- Writes the definitions that the roots rely on: `astemit <file>`. `astemit <file> check` compares them with the file instead. -/
unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Ast }, { module := `Ast.Native }] {} (loadExts := true)
  let t0 ← IO.monoMsNow
  let (text, _) ← (Emit.file ([``Ast.system] ++ Emit.natives.map (·.2.1))).toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }
  let path := args.headD "../lambda/ast"
  if args.contains "check" then
    -- the readings that the build holds are those of the library, and not of an earlier one
    unless Ast.libraryText.replace "\r" "" == (← IO.FS.readFile "library/core.md").replace "\r" "" do
      IO.println "the build holds other readings than library/core.md"; return 1
    let old := (← IO.FS.readFile path).splitOn "\n"
    let new := text.splitOn "\n"
    if old == new then IO.println s!"{path} is what the core gives, byte for byte"; return 0
    for (a, b) in old.zip new do if a != b then IO.println s!"{path} has\n  {a.take 200}\nand the core gives\n  {b.take 200}"; return 1
    IO.println s!"{path} has {old.length - 1} definitions, and the core gives {new.length - 1}"; return 1
  IO.FS.writeFile path text
  IO.println s!"{path}: {(text.splitOn "\n").length - 1} definitions, {text.utf8ByteSize} bytes, {(text.splitOn "? ").length - 1} not written, {(← IO.monoMsNow) - t0} ms"
  return 0
