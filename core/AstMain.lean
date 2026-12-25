import Ast
def main (args : List String) : IO Unit := do IO.println (← Ast.system args)
