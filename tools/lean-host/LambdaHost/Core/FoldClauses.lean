import LambdaHost.Core.LiteralComparison
/-
A FOLD OVER CLAUSES THAT SAY RELATIVE CLAUSES. `Big Count is the count of Order where that Order was placed by that
Customer and that Order has some Amount that is at least 200` folds the orders of whom three clauses hold: the relative
clause is one of its own, as in a rule with no fold (Verbalization.relDRule), and a comparison with a literal is read in
full (Core.inFull). What is read so is well formed (foldRelative_wf), and is the fold over each clause's atoms in the
order they are said (foldRel_said).
-/
namespace Core
open Verbalization

/-- An aggregate each of whose clauses may say relative clauses, each of them a clause of its own. -/
def foldRel (S : Segmenter) (ts : List Tok) : Option Verbalization.Obj := do
  let (i, pre, post) ← breakConn ts
  let (a0, as) := splitTok (.kw .andKw) post
  let (v, f, x) ← breakAgg a0
  let c ← parseAtom S pre
  let as ← as.mapM (danteRel S)
  some (.agg i c v f x as.flatten)

/-- The same with each comparison with a literal in full, where what it says is well formed. -/
def foldRelative (S : Segmenter) (ts : List Tok) : Option Verbalization.Obj :=
  (foldRel S (inFull S ts)).filter (Verbalization.wf S)

theorem foldRelative_wf {S : Segmenter} {ts : List Tok} {o : Verbalization.Obj} (h : foldRelative S ts = some o) :
    Verbalization.wf S o = true := (Option.filter_eq_some_iff.mp h).2

/-- The fold is over each clause's atoms, a relative clause's after that of the clause it stands in. -/
theorem foldRel_said {S : Segmenter} {i : Bool} {c : Atom} {v x : Words × Option Nat} {f : Fold}
    {cs : List (List Tok)} {as : List (List (Bool × Atom))} (hc : atomOK S c = true)
    (hs : cs.mapM (danteRel S) = some as) (ha : ∀ y ∈ cs, Tok.kw .andKw ∉ y) :
    foldRel S (atomToks c ++ .kw (if i then .iff else .ifKw) :: sepBy (.kw .andKw) (aggToks v f x :: cs)) =
      some (.agg i c v f x as.flatten) := by
  have hb := breakConn_append (atomToks c) (sepBy (.kw .andKw) (aggToks v f x :: cs)) i fun t ht => by
    have := Verbalization.atomToks_all c t ht
    cases t with
    | kw k => cases k <;> simp_all [connTok, atomTok]
    | _ => rfl
  have hp := splitTok_sepBy (.kw .andKw) (aggToks v f x) cs fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact no_and_aggToks v f x
    · exact ha y hy
  unfold foldRel
  rw [hb]
  simp only [Option.bind_eq_bind, Option.bind_some, hp, breakAgg_aggToks, hs]
  rw [show parseAtom S (atomToks c) = some c from parseAtom_atomToks S c hc]
  rfl

end Core
