import Census
import Lean
import LambdaHost.SemanticRoundTrip

/-!
Build a proof from the reviewed text and recover a reading from the type
of a Lean theorem independently. Both elaborators emit ordinary data.
Their output must pass the kernel checks below.
-/
namespace VisibilityTest
open Lean Meta Elab
open Core.Surface.English Core.Surface.English.Visibility

elab "visibilityDocument" : term => do
  let source := include_str "../examples/visibility.md"
  let toks := mkConst ``Verbalization.Tok
  let rows ← (Census.sentences source).mapM fun sentence => do
    let ts ← (Census.proofTokens sentence).mapM fun
      | .word w => pure (mkApp (mkConst ``Verbalization.Tok.word) (mkStrLit w))
      | .kw .iff => pure (mkApp (mkConst ``Verbalization.Tok.kw) (mkConst ``Verbalization.Kw.iff))
      | .kw .andKw => pure (mkApp (mkConst ``Verbalization.Tok.kw) (mkConst ``Verbalization.Kw.andKw))
      | other => throwError "Unsupported visibility token {repr other}"
    mkListLit toks ts
  mkListLit (mkApp (mkConst ``List [.zero]) toks) rows

/-- Match the open proposition, with its actual arguments, to exactly
one interpretation. A theorem name is never used as a lookup key. -/
private def identify (interpret atom : Expr) : MetaM Expr := do
  let mut found := #[]
  for n in (← getConstInfoInduct ``Predicate).ctors do
    let p := mkConst n
    if ← isDefEq (mkApp (mkConst ``inScope) p) (mkConst ``Bool.true) then
      if ← isDefEq (mkApp interpret p) atom then found := found.push p
  let #[p] := found | throwError "Expected one reading for {atom}, got {found.size}"
  return p

elab "readVisibility% " t:term : term => do
  let ty ← inferType (← Term.elabTerm t none)
  forallTelescope ty fun xs body => do
    let #[d, m, q, k] := xs | throwError "Expected four arguments"
    let ctx := mkApp4 (mkConst ``binding) d m q k
    let view := mkApp3 (mkConst ``Core.Surface.present) d m q
    let interp := mkApp2 (mkConst ``holds) ctx view
    let_expr Iff lhs rhs := body | throwError "Expected a biconditional"
    let mut atoms := #[]
    let mut tail := rhs
    while tail.isAppOfArity ``And 2 do
      atoms := atoms.push (← identify interp tail.appFn!.appArg!)
      tail := tail.appArg!
    let p :: ps := (atoms.push (← identify interp tail)).toList | throwError "Missing premise"
    return mkApp3 (mkConst ``Law.mk) (← identify interp lhs) p (← mkListLit (mkConst ``Predicate) ps)

def document : List (List Verbalization.Tok) := visibilityDocument
def claim := document.headD []
def steps := document.drop 1
def recovered : Law := readVisibility% Core.Surface.visible

-- The kernel checks the original theorem at the recovered type, then
-- checks the exact words independently of the input to the inference step.
example : proposition recovered := Core.Surface.visible
theorem sameWords : say recovered = claim := by decide

set_option maxHeartbeats 3000000 in
theorem fromSteps : derive steps = some recovered := by decide +kernel

theorem sameClaim : translate claim = some (proposition recovered) := by
  rw [← sameWords, translate, recover]
  rfl

theorem synthesized : proposition recovered := fromEnglish fromSteps

/- A counterexample to using canonicalization alone as a semantic check.
This deliberately faulty compiler forgets every premise after the first.
It passes the general RoundTrip criterion because the loss is idempotent. -/
private def forget (l : Law) : Law := { l with rest := [] }

theorem lossyRoundTrip : Verbalization.RoundTrip read forget say := by
  intro _ l _
  rw [recover, Option.map_some]
  rfl

-- No authorization designation means reading is open. No instance is
-- held, so no transition can be visible. Dropping admissibility is false.
theorem lostCondition : ¬proposition (forget recovered) := by
  intro h
  let q : Core.Surface.Request :=
    ⟨Core.gateOpsMachine, "sal", "n2", .stack, ⟨0, 0, 1, 1⟩, 1, fun _ => 1⟩
  have absent := (h [] [] q (.transition "Note has Stamp")).mpr (by rfl)
  have row : Admissibility.Control.transition "Note has Stamp" ∈
      ([] : List Admissibility.Control) := absent.2
  exact List.not_mem_nil row

theorem rejectsLoss :
    ¬ Verbalization.SemanticRoundTrip (fun s => (read s).map forget) say
        (· = claim) (fun _ => True) translate (fun l => some (proposition l)) := by
  refine Verbalization.SemanticRoundTrip.reject_loss (s := claim) (o := forget recovered) rfl ?_ ?_
  · rw [← sameWords, recover]; rfl
  · rw [sameClaim]
    intro eq
    exact lostCondition (Eq.mp (Option.some.inj eq) synthesized)

-- In the compact contract a view is supplied separately. Do not silently
-- close this sentence over a generated view when reading it on its own.
example : translate (say ⟨.sees, .canRead, [.permitted]⟩) = none := by
  rw [translate, recover]
  rfl

#print axioms synthesized
#print axioms lostCondition
#print axioms rejectsLoss
end VisibilityTest
