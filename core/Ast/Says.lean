import Ast.Says.App
/-! What is proven of the definitions that run, the ones that the shared file is written from, and what each proof assumes:
`lake build Ast.Says` prints it. Nothing is assumed of an app: a state is one whose relations were made by `store`, and a path one that
compile accepts. -/

-- a store gives what was stored last, and its index the rows that a reading of all of them gives
#print axioms Ast.Cells.fetch_store
#print axioms Ast.Cells.restrict_eq
-- the ways of a path are those in which all of its legs hold
#print axioms Ast.ask_says
#print axioms Ast.facts_says
-- the statement of each kind
#print axioms Ast.uniqueness_says
#print axioms Ast.mandatory_says
#print axioms Ast.subset_says
#print axioms Ast.exclusion_says
#print axioms Ast.either_says
#print axioms Ast.among_says
#print axioms Ast.irreflexive_says
#print axioms Ast.never_says
#print axioms Ast.equality_says
-- a constraint that supplies what it asks for has nothing to check, and a path the facts of its definition
#print axioms Ast.byDefinition_clean
#print axioms Ast.path_says
#print axioms Ast.sound_compile
#print axioms Ast.sound_talk
#print axioms Ast.app_says
#print axioms Ast.app_rules
#print axioms Ast.app_path
