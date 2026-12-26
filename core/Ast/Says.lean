import Ast.Says.Frequency
import Ast.Says.Mode
import Ast.Says.There
/-! What is proven of the definitions that run, the ones that the shared file is written from, and what each proof assumes:
`lake build Ast.Says` prints it. A state is one whose relations were made by `store`, and a path one that compile accepts. Two things
are asked of the state beside that, in `World.Sane`: that no fact type rests on its own facts, and that a sum doesn't depend on the order
of what it adds. -/

-- a store gives what was stored last, and its index the rows that a reading of all of them gives
#print axioms Ast.Cells.fetch_store
#print axioms Ast.Cells.restrict_eq
-- the ways of a path are those in which all of its legs hold, and what a name's own paths say is what its facts are
#print axioms Ast.ask_says
#print axioms Ast.path_says
#print axioms Ast.facts_says
-- the statement of each kind
#print axioms Ast.uniqueness_says
#print axioms Ast.mandatory_says
#print axioms Ast.subset_says
#print axioms Ast.equality_says
#print axioms Ast.exclusion_says
#print axioms Ast.frequency_says
#print axioms Ast.possible_says
#print axioms Ast.impossible_says
#print axioms Ast.independent_says
-- a constraint that supplies what it asks for has nothing to check
#print axioms Ast.byDefinition_clean
-- what compile checks a path in stands for the app
#print axioms Ast.asThere_stands
