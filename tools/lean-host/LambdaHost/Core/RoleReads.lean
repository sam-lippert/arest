import LambdaHost.Core.Serve

/-! A role a read asks for, and what gathers the answers. -/
namespace Core.Serve.RoleRead

abbrev Role := String × Nat

def roleObj (r : Role) : Obj := .q [.a r.1, .n r.2]

def collectF : Form := .comp (.prim "dedup") (.prim "concat")

end Core.Serve.RoleRead
