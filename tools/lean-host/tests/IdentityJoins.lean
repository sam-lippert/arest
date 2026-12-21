import Census

/-!
Run `lake env lean tests/IdentityJoins.lean` after building readings-census.
Read the three clauses with the census lexer and the relative clause parser.
Only a positive binding of the specific noun can supply the membership.
-/
namespace IdentityJoins
open Core

private def vocabulary := Verbalization.vocabulary
  (["Fact", "Fact Type", "Event", "Event Type", "Function", "Derivation Rule", "Constraint"].map (·.splitOn " "))

private def sentence (s : String) : IO Verbalization.Obj := do
  let ts := Census.proofTokens s
  let some o := (Census.parseSentence vocabulary ts).orElse (fun _ => Verbalization.relative vocabulary ts)
    | throw (IO.userError s!"unreadable clause {s}")
  return o

private def sources : List String :=
  ["Fact is a subtype of Event", "Fact Type is a subtype of Event Type", "Event Type is a subtype of Function",
   "Fact is of Fact Type", "Derivation Rule is provided by Constraint", "Derivation Rule has antecedent Fact Type",
   "Derivation Rule produces Fact Type", "Event is of Event Type"]

private def clauses : List String :=
  ["Fact is of Function iff that Fact is of some Fact Type that is that Function",
   "Event is of Event Type if that Event is some Fact that is of some Fact Type that is that Event Type",
   "Fact is in consequent Fact Type1 iff some Derivation Rule is provided by some Constraint and that Derivation Rule produces Fact Type1 and that Derivation Rule has antecedent some Fact Type2 and that Fact is of some Function that is that Fact Type2"]

private def check : IO Unit := do
  let base ← sources.mapM sentence
  let rules ← clauses.mapM sentence
  let defs := base ++ rules.filterMap fun
    | .drule _ c _ => some (Verbalization.Obj.factType c.r true)
    | _ => none
  let cs := schemaOf (defs ++ rules)
  let fact := ("FactIsOfFactType", ["f","input"])
  let viaFunction := ("FactIsOfFunction", ["f","input"])
  let provider := ("DerivationRuleIsProvidedByConstraint", ["r","c"])
  let data := [viaFunction, ("FactIsOfFunction", ["unrelated","other"]), provider,
    ("DerivationRuleProducesFactType", ["r","output"]),
    ("DerivationRuleHasAntecedentFactType", ["r","input"]),
    ("DerivationRuleHasAntecedentFactType", ["other","input"])]
  for (result, rows, required) in [(viaFunction, [fact], fact), (("EventIsOfEventType", ["f","input"]), [fact], fact),
      (("FactIsInConsequentFactType", ["f","output"]), data, provider)] do
    let [r] := cs.rules.filter (·.head == result.1) | throw (IO.userError s!"missing or repeated {result.1}")
    unless Join.derive rows r == [result] && Join.derive (rows.erase required) r == [] do
      throw (IO.userError s!"incorrect re-projection {repr r}")
  let some (.drule i c [(false, body), (false, link)]) := rules.head?
    | throw (IO.userError "the first relative clause was not expanded")
  let other := { body with ts := body.ts.set 1 { sub := some 7 } }
  for ants in [[(false, link)], [(false, body), (true, link)], [(true, body), (false, link)],
               [(false, other), (false, link)], [(false, c), (false, link)]] do
    let o := Verbalization.Obj.drule i c ants
    let some (_, r) := Join.jruleOf defs o | throw (IO.userError "missing subtype guard")
    if roundJoin r || !(ruleOf defs o).isEmpty then
      throw (IO.userError s!"an unwitnessed or denied identity was erased {repr r}")

#eval check
end IdentityJoins
