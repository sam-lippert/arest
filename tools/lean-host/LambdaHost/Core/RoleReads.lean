import LambdaHost.Core.Serve

/-! The reads by a role, one query for each role and player. -/
namespace Core.Serve.RoleRead

abbrev Role := String × Nat

def roleObj (r : Role) : Obj := .q [.a r.1, .n r.2]

def collectF : Form := .comp (.prim "dedup") (.prim "concat")

/-- One application of the role reader's query form per request. -/
def roleRowF (ix : Obj) : Form :=
  let role := Form.comp (.sel 1) (.sel 2)
  let query := Form.comp (.sel 2) (.comp (.sel 1)
    (.comp (.prim "theta:at_key") (.pair role (.const ix))))
  let rows := Form.comp (.prim "sqlite:query")
    (listF [.sel 1, query, listF [.comp (.sel 2) (.sel 2)]])
  .comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair (.comp (.sel 1) role) rows))

def roleReader (ix : Obj) : Form :=
  .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (roleRowF ix)) (.prim "distl")))

theorem readRoles_emitted (ix : Obj) : readRolesF ix = roleReader ix := rfl

end Core.Serve.RoleRead
