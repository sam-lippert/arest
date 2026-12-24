import LambdaHost.Core.JoinForm
/-
A FUNCTION A PREDICATE CARRIES, AND WHAT A RULE CALCULATES WITH IT. A fact type is a function (core.md: a Fact Type is a
subtype of Function through Event Type), and one whose population is calculated carries its Implementation: Backus's
forms over the primitives, written as lambda writes them, A("+") a primitive or a definition, N(1) a selector, K(x) a
constant, PHI() the empty sequence and S(x, ...) a sequence, which is an object, a combining form where its head names
one (Backus 11.2.4, 13.3.2). A name alone is the primitive or the definition of that name.

formOf reads the text as a form of the core. It reads every text: one that writes no form answers the empty sequence
everywhere, as a function does where it has no value. An operation outside `allowed` answers nothing (within), so a
function calls no host's registration, and its form applies no dedup, as an aggregate's fold may not (Close.lean, formOf_noDedup).
The six comparisons are the core's own (Compare.holdsF), under names a function may use too. textOf writes a form of
this vocabulary down again.

A rule's calculation is a sequence of steps over the values its join binds in one row (Step): a function applied to
values known, its answer known from there on, or a test that the values must pass. A function that answers the empty
sequence, and a test that fails, leave the row without an answer. answer says what the steps give, and evF_calcF that
their form gives it.
-/
namespace Core.Fn
open Compare

/-- The operations a function may be built of: the mu's own at the core's interface, theta:flatten and theta:member, and
the definitions the core leaves to the mu. -/
def allowed : List String :=
  ["tl", "eq", "not", "and", "distl", "distr", "apndl", "id", "null", "length", "gt", "+", "*", "chars", "concat",
    "member"] ++ givenNames

/-- A form with each operation outside `allowed` answering nothing. -/
def within : Form → Form
  | .prim p => if allowed.contains p then .prim p else .sel 0
  | .sel k => .sel k
  | .const c => .const c
  | .comp f g => .comp (within f) (within g)
  | .pair f g => .pair (within f) (within g)
  | .alpha f => .alpha (within f)
  | .filter f => .filter (within f)
  | .cond p f g => .cond (within p) (within f) (within g)
  | .iter n f => .iter n (within f)
  | .insert f => .insert (within f)

/-! ### Forms compared -/

instance : DecidableEq Obj := fun a b => decidable_of_iff _ (DS.beq_iff a b)

deriving instance DecidableEq for Form

/-! ### Reading a function's text -/

def skip (cs : List Char) : List Char := cs.dropWhile Char.isWhitespace

/-- The characters of a quoted name, to its closing quote. -/
def quoted : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest => (quoted rest).map fun p => (c :: p.1, p.2)
  | c :: rest => (quoted rest).map fun p => (c :: p.1, p.2)

mutual
/-- An object of lambda's notation and the text after it, read to a depth of n. -/
def value : Nat → List Char → Option (Obj × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skip cs with
    | 'A' :: '(' :: '"' :: rest =>
      (quoted rest).bind fun p => match skip p.2 with
        | ')' :: r => some (.a (String.ofList p.1), r)
        | _ => none
    | 'N' :: '(' :: rest =>
      let ds := (skip rest).takeWhile Char.isDigit
      match skip ((skip rest).dropWhile Char.isDigit) with
      | ')' :: r => if ds.isEmpty then none else some (.n (Join.digitsVal ds), r)
      | _ => none
    | 'K' :: '(' :: rest =>
      (value n rest).bind fun p => match skip p.2 with
        | ')' :: r => some (.q [.a "CONST", p.1], r)
        | _ => none
    | 'P' :: 'H' :: 'I' :: '(' :: ')' :: r => some (.q [], r)
    | 'S' :: '(' :: rest => (values n rest).map fun p => (.q p.1, p.2)
    | _ => none
/-- The members of a sequence, to its closing parenthesis. -/
def values : Nat → List Char → Option (List Obj × List Char)
  | 0, _ => none
  | n + 1, cs =>
    (value n cs).bind fun p => match skip p.2 with
      | ',' :: r => (values n r).map fun q => (p.1 :: q.1, q.2)
      | ')' :: r => some ([p.1], r)
      | _ => none
end

/-- The forms composed, the last applied first. -/
def comps : List Form → Form
  | [] => .prim "id"
  | [f] => f
  | f :: fs => .comp f (comps fs)

/-- The construction of the forms. -/
def conses : List Form → Form
  | [f, g] => .pair f g
  | fs => listF fs

/-- The comparisons of two values, as Join.holds says them, by the names a function calls them by. -/
def comparisons : List (String × Join.Op) :=
  [("compare:lt", .lt), ("compare:le", .le), ("compare:gt", .gt), ("compare:ge", .ge), ("compare:eq", .eq),
    ("compare:ne", .ne)]

/-- The form a name is: a comparison, and else the primitive the core calls so. -/
def named (p : String) : Form :=
  match comparisons.lookup p with
  | some op => holdsF op
  | none => .prim (if p = "theta:flatten" then "concat" else if p = "theta:member" then "member" else p)

/-- The form an object is as a function, read to a depth of n. -/
def ofObj : Nat → Obj → Option Form
  | 0, _ => none
  | _ + 1, .a p => some (named p)
  | _ + 1, .n k => some (.sel k)
  | _ + 1, .q [.a "CONST", c] => some (.const c)
  | n + 1, .q [.a "ALPHA", f] => (ofObj n f).map .alpha
  | n + 1, .q [.a "INSERT", f] => (ofObj n f).map .insert
  | n + 1, .q [.a "COND", p, f, g] =>
    (ofObj n p).bind fun p => (ofObj n f).bind fun f => (ofObj n g).map fun g => .cond p f g
  | n + 1, .q (.a "COMP" :: fs) => (fs.mapM (ofObj n)).map comps
  | n + 1, .q (.a "CONS" :: fs) => (fs.mapM (ofObj n)).map conses
  | _ + 1, _ => none

/-- A function's text as a form: a name alone, or lambda's notation with nothing after it. -/
def read (s : String) : Option Form :=
  let cs := s.toList
  if cs.contains '(' then
    (value (cs.length + 1) cs).bind fun p => if (skip p.2).isEmpty then ofObj (cs.length + 1) p.1 else none
  else if cs.isEmpty then none else some (named s)

/-- Whether a text writes a function: it reads as a form, and each operation in it is one a function may use. -/
def writes (s : String) : Bool := (read s).any fun f => decide (within f = f)

/-- A function's form, the empty sequence everywhere where its text writes none. -/
def formOf (s : String) : Form := match read s with
  | some f => within f
  | none => .const (.q [])

/-! ### Writing a form down -/

mutual
/-- An object in lambda's notation. -/
def show_ : Obj → String
  | .a s => "A(\"" ++ String.ofList (s.toList.flatMap fun c => if c == '"' || c == '\\' then ['\\', c] else [c]) ++ "\")"
  | .n k => "N(" ++ Nat.repr k ++ ")"
  | .q [] => "PHI()"
  | .q (x :: xs) => "S(" ++ show_ x ++ shows xs ++ ")"
def shows : List Obj → String
  | [] => ""
  | x :: xs => ", " ++ show_ x ++ shows xs
end

/-- A form as the object lambda writes it, a comparison by its name. -/
def objOf (f : Form) : Obj :=
  match comparisons.find? fun p => decide (holdsF p.2 = f) with
  | some p => .a p.1
  | none =>
    match f with
    | .prim p => .a (if p = "concat" then "theta:flatten" else if p = "member" then "theta:member" else p)
    | .sel k => .n k
    | .const c => .q [.a "CONST", c]
    | .comp f g => .q [.a "COMP", objOf f, objOf g]
    | .pair f g => .q [.a "CONS", objOf f, objOf g]
    | .alpha f => .q [.a "ALPHA", objOf f]
    | .insert f => .q [.a "INSERT", objOf f]
    | .cond p f g => .q [.a "COND", objOf p, objOf f, objOf g]
    | .filter f => .q [.a "FILTER", objOf f]
    | .iter n f => .q [.a "ITER", .n n, objOf f]

/-- A form's text. -/
def textOf (f : Form) : String := show_ (objOf f)

/-! ### A row's calculation -/

/-- A value a step reads: one of the values known, by its place from 0, or a constant. -/
inductive In where
  | at (i : Nat)
  | val (v : String)
deriving DecidableEq, Repr

def In.of (vs : List String) : In → Option String
  | .at i => vs[i]?
  | .val v => some v

def In.form : In → Form
  | .at i => .sel (i + 1)
  | .val v => .const (.a v)

/-- A step over the values known: a function's answer for some of them put before them all, or a test they must pass. -/
inductive Step where
  | put (f : Form) (xs : List In)
  | ask (f : Form) (xs : List In)
deriving DecidableEq

/-- What a function answers for the values xs reads. -/
def applied (f : Form) (xs : List In) (vs : List String) : Option Obj :=
  (xs.mapM fun x : In => x.of vs).bind fun ys => evF f (row ys)

/-- What a step leaves of the values known: them with the function's answer, them where the test holds, and no values
where the function has no value or the test fails. -/
def Step.run (vs : List String) : Step → Option (Option (List String))
  | .put f xs => match applied f xs vs with
    | some (.a s) => some (some (s :: vs))
    | some (.q []) => some none
    | _ => none
  | .ask f xs => match applied f xs vs with
    | some (.a s) => if s = "T" then some (some vs) else if s = "F" then some none else none
    | _ => none

/-- What steps leave of the values known, each after the last. -/
def runs : List Step → Option (List String) → Option (Option (List String))
  | [], o => some o
  | _ :: _, none => some none
  | s :: ss, some vs => (s.run vs).bind (runs ss)

/-- What a row's calculation answers: the value k reads once every step is taken, or none. -/
def answer (ss : List Step) (k : In) (vs : List String) : Option (Option String) :=
  (runs ss (some vs)).bind fun o => match o with
    | none => some none
    | some ws => (k.of ws).map some

/-- A form on a row of values, the empty sequence left as it is. -/
def onF (g : Form) : Form := .cond (.prim "null") (.const (.q [])) g

/-- A function applied to values known. -/
def applyF (f : Form) (xs : List In) : Form := .comp f (listF (xs.map In.form))

/-- A step as a form over the row of the values known. -/
def Step.form : Step → Form
  | .put f xs =>
    onF (.comp (.cond (eqF (.sel 1) (.const (.q []))) (.const (.q [])) (.prim "id"))
      (.comp (.prim "apndl") (.pair (applyF f xs) (.prim "id"))))
  | .ask f xs => onF (.cond (applyF f xs) (.prim "id") (.const (.q [])))

def stepsF : List Step → Form
  | [] => .prim "id"
  | s :: ss => .comp (stepsF ss) s.form

/-- A row's calculation as a form. -/
def calcF (ss : List Step) (k : In) : Form := .comp (onF k.form) (stepsF ss)

/-- The values known as an object, none the empty sequence. -/
def known : Option (List String) → Obj
  | some vs => row vs
  | none => .q []

theorem evF_onF_nil (g : Form) : evF (onF g) (.q []) = some (.q []) := by
  rw [onF, evF_cond_tv (b := true) (by rw [evF_prim]; rfl)]
  rfl

theorem evF_onF_row (g : Form) {vs : List String} (h : vs ≠ []) : evF (onF g) (row vs) = evF g (row vs) := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs =>
    rw [onF, evF_cond_tv (b := false) (by rw [evF_prim]; rfl)]
    rfl

theorem evF_in {i : In} {vs : List String} {s : String} (h : i.of vs = some s) :
    evF i.form (row vs) = some (.a s) := by
  cases i with
  | «at» i =>
    simp only [In.of] at h
    simp [In.form, row, evF_sel, h]
  | val v =>
    simp only [In.of, Option.some.injEq] at h
    simp [In.form, evF_const, h]

theorem evF_applyF {f : Form} {xs : List In} {vs : List String} {v : Obj} (h : applied f xs vs = some v) :
    evF (applyF f xs) (row vs) = some v := by
  obtain ⟨ys, hy, hv⟩ := Option.bind_eq_some_iff.mp h
  rw [applyF, evF_comp, evF_listF]
  have : (xs.map In.form).mapM (fun f => evF f (row vs)) = some (ys.map .a) := by
    clear h hv
    induction xs generalizing ys with
    | nil => simp at hy; subst hy; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at hy
      obtain ⟨y, hx, hy⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨zs, hz, hy⟩ := Option.bind_eq_some_iff.mp hy
      obtain rfl : y :: zs = ys := by simpa using hy
      rw [List.map_cons, List.mapM_cons, evF_in hx, ih zs hz]
      rfl
  rw [this]
  exact hv

theorem run_ne {s : Step} {vs ws : List String} (h : vs ≠ []) (hr : s.run vs = some (some ws)) : ws ≠ [] := by
  cases s with
  | put f xs =>
    simp only [Step.run] at hr
    split at hr <;> simp at hr
    subst hr
    simp
  | ask f xs =>
    simp only [Step.run] at hr
    split at hr
    · split at hr
      · simp at hr; exact hr ▸ h
      · split at hr <;> simp at hr
    · cases hr

/-- A step's form answers what the step leaves. -/
theorem evF_step {s : Step} {vs : List String} {o : Option (List String)} (h : vs ≠ []) (hr : s.run vs = some o) :
    evF s.form (row vs) = some (known o) := by
  cases s with
  | put f xs =>
    simp only [Step.run] at hr
    rw [Step.form, evF_onF_row _ h, evF_comp, evF_comp, evF_pair, evF_prim, prim_id]
    split at hr
    · rename_i s ha
      obtain rfl : some (s :: vs) = o := by simpa using hr
      rw [evF_applyF ha, Option.bind_some, Option.bind_some, Option.bind_some, evF_prim]
      rw [show prim "apndl" (.q [.a s, row vs]) = some (row (s :: vs)) from prim_apndl _ _, Option.bind_some,
        evF_cond_tv (b := false) (evF_eqF (u := .a s) (v := .q []) rfl rfl)]
      simp [evF_prim, prim_id, known]
    · rename_i ha
      obtain rfl : none = o := by simpa using hr
      rw [evF_applyF ha, Option.bind_some, Option.bind_some, Option.bind_some, evF_prim]
      rw [show prim "apndl" (.q [.q [], row vs]) = some (.q (.q [] :: vs.map .a)) from prim_apndl _ _,
        Option.bind_some, evF_cond_tv (b := true) (evF_eqF (u := .q []) (v := .q []) rfl rfl)]
      rfl
    · cases hr
  | ask f xs =>
    simp only [Step.run] at hr
    rw [Step.form, evF_onF_row _ h]
    split at hr
    · rename_i s ha
      split at hr
      · rename_i hs
        obtain rfl : some vs = o := by simpa using hr
        rw [evF_cond_tv (b := true) (by rw [evF_applyF ha, hs]; rfl)]
        simp [evF_prim, prim_id, known]
      · split at hr
        · rename_i hs
          obtain rfl : none = o := by simpa using hr
          rw [evF_cond_tv (b := false) (by rw [evF_applyF ha, hs]; rfl)]
          rfl
        · cases hr
    · cases hr

theorem evF_stepsF_nil : ∀ ss : List Step, evF (stepsF ss) (.q []) = some (.q [])
  | [] => by rw [stepsF, evF_prim, prim_id]
  | s :: ss => by
    have : evF s.form (.q []) = some (.q []) := by cases s <;> exact evF_onF_nil _
    rw [stepsF, evF_comp, this, Option.bind_some, evF_stepsF_nil ss]

/-- The steps' form answers what the steps leave. -/
theorem evF_stepsF : ∀ (ss : List Step) {vs : List String} {o : Option (List String)}, vs ≠ [] →
    runs ss (some vs) = some o → evF (stepsF ss) (row vs) = some (known o) ∧ o ≠ some []
  | [], vs, o, hv, h => by
    obtain rfl : some vs = o := by simpa [runs] using h
    exact ⟨by rw [stepsF, evF_prim, prim_id]; rfl, by simpa using hv⟩
  | s :: ss, vs, o, hv, h => by
    obtain ⟨o', hs, h⟩ := Option.bind_eq_some_iff.mp h
    rw [stepsF, evF_comp, evF_step hv hs, Option.bind_some]
    cases o' with
    | none =>
      obtain rfl : none = o := by cases ss <;> simpa [runs] using h
      exact ⟨evF_stepsF_nil ss, by simp⟩
    | some ws => exact evF_stepsF ss (run_ne hv hs) h

/-- A row's calculation answers what its steps give: the value it calculates, or the empty sequence where a function has
no value or a test fails. -/
theorem evF_calcF {ss : List Step} {k : In} {vs : List String} {o : Option String} (hv : vs ≠ [])
    (h : answer ss k vs = some o) : evF (calcF ss k) (row vs) = some ((o.map Obj.a).getD (.q [])) := by
  obtain ⟨o', hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he, hn⟩ := evF_stepsF ss hv hr
  rw [calcF, evF_comp, he, Option.bind_some]
  cases o' with
  | none =>
    obtain rfl : none = o := by simpa using h
    exact evF_onF_nil _
  | some ws =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [known, evF_onF_row _ (by simpa using hn), evF_in hs]
    rfl

end Core.Fn
