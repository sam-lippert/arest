/-
The one mu, strict, as the other hosts' (tools/js-runner/arest.js Ev is the reference): a number is a selector, an atom
resolves through DEFS, then Backus's primitives, then the platform's registrations, a sequence whose head lambda
defines (or whose head is not an atom) is metacomposed, (ρ <f, x1..xn>):y = (ρ f):<<f, x1..xn>, y>, and the forms
COMP, COND, ALPHA, INSERT and WHILE are the primitive arm. It is a total function of its fuel, which bounds the depth of
application and every WHILE, and it is written over any monad with errors: over Except, with no registrations, it is
the pure mu a proof is stated over; over IO it is the host's. Bottom is an error with its reason. Its parts are
written apart so that a proof can take them one at a time (LambdaHost.Algebra): the primitives that do not apply (prim),
the selector (select), and the loops of COMP, INSERT and WHILE (compose, fold, iterate), each structural in its count
and given the application at the form's fuel; apply, which applies, is the mu's own.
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

mutual
/-- Equality of values: texts and numbers by their value, sequences member by member. Structural, so a proof can
read it (veqL_eq: the members compared pairwise where the lengths agree); the compiled host runs veqFast in its place,
proved the same function (veq_csimp). -/
def veq : V → V → Bool
  | .s a, .s b => a == b
  | .n a, .n b => a == b
  | .q ⟨a⟩, .q ⟨b⟩ => veqL a b
  | _, _ => false
/-- Two lists of values equal member by member. -/
def veqL : List V → List V → Bool
  | [], [] => true
  | u :: us, w :: ws => veq u w && veqL us ws
  | _, _ => false
end

theorem veqL_eq (a b : List V) : veqL a b = (a.length == b.length && (a.zip b).all fun (u, w) => veq u w) := by
  induction a generalizing b with
  | nil => cases b <;> simp [veqL]
  | cons u us ih => cases b with
    | nil => simp [veqL]
    | cons w ws =>
      simp only [veqL, ih, List.length_cons, List.zip_cons_cons, List.all_cons]
      have : (us.length + 1 == ws.length + 1) = (us.length == ws.length) := by simp
      rw [this]; cases veq u w <;> cases (us.length == ws.length) <;> rfl

/-- The equality the compiled host runs: sizes compared first, so sequences of different lengths answer at once, and
the members compared in place, with nothing built from them. -/
def veqFast : V → V → Bool
  | .s a, .s b => a == b
  | .n a, .n b => a == b
  | .q a, .q b => if h : a.size = b.size then a.size.all fun i hi => veqFast a[i] (b[i]'(h ▸ hi)) else false
  | _, _ => false
termination_by x => sizeOf x
decreasing_by
  have := Array.sizeOf_getElem a i hi
  simp_wf; omega

theorem natAll_iff : ∀ (n : Nat) (f : (i : Nat) → i < n → Bool), n.all f = true ↔ ∀ i hi, f i hi = true
  | 0, _ => by simp
  | n + 1, f => by
    rw [Nat.all_succ, Bool.and_eq_true, natAll_iff n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · exact h2
    · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem veqFast_iff : ∀ x y : V, veqFast x y = true ↔ x = y
  | .s a, y => by cases y <;> simp [veqFast]
  | .n a, y => by cases y <;> simp [veqFast]
  | .q a, y => by
    cases y with
    | s _ => simp [veqFast]
    | n _ => simp [veqFast]
    | q b =>
      have ih : ∀ (i : Nat) (hi : i < a.size) (y : V), veqFast a[i] y = true ↔ a[i] = y :=
        fun i hi y => veqFast_iff a[i] y
      rw [veqFast, V.q.injEq]
      split
      · rename_i h
        rw [natAll_iff]
        constructor
        · exact fun all => Array.ext h fun i hi _ => (ih i hi _).mp (all i hi)
        · rintro rfl i hi
          exact (ih i hi _).mpr rfl
      · rename_i h
        simp only [Bool.false_eq_true, false_iff]
        rintro rfl
        exact h rfl
termination_by x => sizeOf x
decreasing_by
  have := Array.sizeOf_getElem a i hi
  simp_wf; omega

mutual
theorem veq_iff : ∀ x y : V, veq x y = true ↔ x = y
  | .s a, y => by cases y <;> simp [veq]
  | .n a, y => by cases y <;> simp [veq]
  | .q ⟨a⟩, .s _ => by simp [veq]
  | .q ⟨a⟩, .n _ => by simp [veq]
  | .q ⟨a⟩, .q ⟨b⟩ => by rw [veq, veqL_iff a b]; simp
theorem veqL_iff : ∀ a b : List V, veqL a b = true ↔ a = b
  | [], [] => by simp [veqL]
  | [], _ :: _ => by simp [veqL]
  | _ :: _, [] => by simp [veqL]
  | u :: us, w :: ws => by rw [veqL, Bool.and_eq_true, veq_iff u w, veqL_iff us ws, List.cons.injEq]
end
theorem veq_eq_veqFast (x y : V) : veq x y = veqFast x y :=
  Bool.eq_iff_iff.mpr ((veq_iff x y).trans (veqFast_iff x y).symm)

/-- The compiled host evaluates veq as veqFast: the two are one function. -/
@[csimp] theorem veq_csimp : @veq = @veqFast := funext fun x => funext fun y => veq_eq_veqFast x y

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
  (tick : m Unit)

/-- an error names the definitions it arose in, innermost first, as it unwinds out of them, the first 24. -/
def traced (e name : String) : String :=
  match e.splitOn " -- in " with
  | [_] => e ++ " -- in " ++ name
  | parts => if ((parts.getLast!).splitOn " < ").length < 24 then e ++ " < " ++ name else e

/-- A number applied as a selector: the i-th member of a sequence, counted from 1. -/
def select (i : Int) (x : V) : m V := do
  let xs ← (match x with | .q xs => pure xs | a => throw s!"selector {i} on atom: {showV a}")
  if i < 1 || i > xs.size then throw s!"selector {i} out of range {xs.size}"
  pure xs[(i - 1).toNat]!

/-- COMP's stages from the last: form[k], then form[k-1], down to form[1], each applied to what the one after it
answered (ap is the application, at the fuel of the form's stages). -/
@[specialize] def compose (ap : V → V → m V) (form : Array V) : Nat → V → m V
  | 0, v => pure v
  | k + 1, v => do compose ap form k (← ap form[k + 1]! v)

/-- INSERT's fold from the right: acc is the fold of the members after xs[k-1], f applied to <xs[k-1], acc> in turn. -/
@[specialize] def fold (ap : V → V → m V) (f : V) (xs : Array V) : Nat → V → m V
  | 0, acc => pure acc
  | k + 1, acc => do fold ap f xs k (← ap f (.q #[xs[k]!, acc]))

/-- WHILE's iteration, at most k steps: p tested, then g applied while p answers T. -/
@[specialize] def iterate (ap : V → V → m V) (p g : V) : Nat → V → m V
  | 0, _ => throw "WHILE out of fuel"
  | k + 1, v => do
    if !isT (← ap p v) then return v
    iterate ap p g k (← ap g v)

/-- Backus's primitives, apply aside (it applies, so it is the mu's own): the answer of an atom no definition names, over
Except whatever the mu runs over (none effects anything), none where the atom is not one of them. -/
def prim (name : String) (x : V) : Option (Except String V) :=
  match name with
  | "id" => some <| pure x
  | "tl" => some <| do let a ← seq x; if a.size == 0 then throw "tl of <>" else pure (.q (a.extract 1 a.size))
  | "atom" => some <| pure (tv (match x with | .q _ => false | _ => true))
  | "apndl" => some <| do let (h, t) ← pair x; pure (.q (#[h] ++ (← seq t)))
  | "apndr" => some <| do let (h, t) ← pair x; pure (.q ((← seq h).push t))
  | "distl" => some <| do let (a, b) ← pair x; pure (.q ((← seq b).map fun e => .q #[a, e]))
  | "distr" => some <| do let (a, b) ← pair x; pure (.q ((← seq a).map fun e => .q #[e, b]))
  | "cat" => some <| do let (a, b) ← pair x; pure (.q ((← seq a) ++ (← seq b)))
  | "null" => some <| pure (tv (match x with | .q a => a.size == 0 | _ => false))
  | "eq" => some <| do let (a, b) ← pair x; pure (tv (veq a b))
  | "not" => some <| pure (tv (!isT x))
  | "and" => some <| do let (a, b) ← pair x; pure (tv (isT a && isT b))
  | "length" => some <| do pure (.n (← seq x).size)
  | "lt" => some <| do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) == .lt))
  | "le" => some <| do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) != .gt))
  | "ge" => some <| do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) != .lt))
  | "gt" => some <| do let (a, b) ← pair x; pure (tv ((← cmpAtoms a b) == .gt))
  | "reverse" => some <| do pure (.q (← seq x).reverse)
  | "trans" => some <| do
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
  | "+" => some <| do let (a, b) ← pair x; num ((← int a) + (← int b))
  | "-" => some <| do let (a, b) ← pair x; num ((← int a) - (← int b))
  | "*" => some <| do let (a, b) ← pair x; num ((← int a) * (← int b))
  | "/" => some <| do
      let (a, b) ← pair x
      let d ← int b
      if d == 0 then throw "division by zero"
      num (Int.tdiv (← int a) d)
  | "lex" => some <| match x with | .s t => pure (lex t) | _ => throw "lex of a non-text"
  | "implode" => some <| do
      let (sep, items) ← pair x
      let sepS ← (match sep with | .s s => pure s | .n n => pure (toString n) | _ => throw "implode on sequence")
      let parts ← (← seq items).mapM fun e =>
        match e with | .s s => pure s | .n n => pure (toString n) | _ => throw "implode on sequence"
      pure (.s (sepS.intercalate parts.toList))
  | "chars" => some <| match x with
      | .s t => pure (.q (t.toList.toArray.map fun c => .s (String.singleton c)))
      | _ => throw "chars of a non-text"
  | "1r" => some <| do let a ← seq x; if a.size == 0 then throw "1r of <>" else pure a[a.size - 1]!
  | "tlr" => some <| do let a ← seq x; if a.size == 0 then throw "tlr of <>" else pure (.q (a.extract 0 (a.size - 1)))
  | _ => none

/-- Apply f to x with the definitions defs and the registrations reg, within fuel: fuel bounds the depth of
application (and each WHILE's steps), and tick is done once at every application, a step, so that a runner counts its
steps and stops one past its budget. -/
@[specialize] def ev : Nat → V → V → m V
  | 0, _, _ => throw "out of fuel"
  | fuel + 1, f, x => do
    tick
    match f with
    | .n i => select i x
    | .s name =>
      match defs[name]? with
      | some body => tryCatch (ev fuel body x) fun e => throw (traced e name)
      | none =>
        if name == "apply" then do let (g, y) ← pair x; ev fuel g y
        else match prim name x with
          | some r => MonadExcept.ofExcept r
          | none => match reg name with
            | some impl => impl x
            | none => throw s!"unresolved atom: {name}"
    | .q form => do
      if form.size == 0 then throw "expected sequence, got <>"
      let head := form[0]!
      match head with
      | .s h =>
        if defs.contains h then ev fuel head (.q #[f, x])
        else match h with
          | "COMP" => compose (ev fuel) form (form.size - 1) x
          | "COND" => do
              if isT (← ev fuel form[1]! x) then ev fuel form[2]! x else ev fuel form[3]! x
          | "ALPHA" => do pure (.q (← (← seq x).mapM fun e => ev fuel form[1]! e))
          | "INSERT" => do
              let xs ← seq x
              if xs.size == 0 then throw "INSERT on empty"
              fold (ev fuel) form[1]! xs (xs.size - 1) xs[xs.size - 1]!
          | "WHILE" => iterate (ev fuel) form[1]! form[2]! fuel x
          | _ => throw s!"unknown form: {h}"
      | _ => ev fuel head (.q #[f, x])
end

/-- The pure mu: no registrations, no step counted, over Except. -/
def evPure (defs : Defs) (fuel : Nat) (f x : V) : Except String V :=
  ev (m := Except String) defs (fun _ => none) (pure ()) fuel f x

end Mu
