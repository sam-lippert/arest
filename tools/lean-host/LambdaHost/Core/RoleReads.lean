import LambdaHost.Core.Serve

/-! The reads by a role, one query for each role and player, and the number of rows they answer. -/
namespace Core.Serve.RoleRead

abbrev Role := String × Nat

def roleObj (r : Role) : Obj := .q [.a r.1, .n r.2]

def cross (roles ids : List Obj) : List Obj :=
  roles.flatMap fun r => ids.map fun x => Obj.q [r, x]

theorem cross_length (roles ids : List Obj) : (cross roles ids).length = roles.length * ids.length := by
  induction roles with
  | nil => simp [cross]
  | cons r rs ih => simp [cross] at ih ⊢; rw [ih, Nat.succ_mul, Nat.add_comm]

theorem filter_project_length (i : Nat) (pred : Form) (xs ys : List Obj)
    (h : evF (.comp (.alpha (.sel i)) (.filter pred)) (.q xs) = some (.q ys)) :
    ys.length ≤ xs.length := by
  rw [evF_comp, evF_filter_def] at h
  cases hn : xs.mapM (evF pred) with
  | none => simp [hn] at h
  | some flags =>
    rw [hn, Option.map_some, Option.bind_some, evF_alpha] at h
    let keep := ((xs.zip flags).filter fun yb => holds (some yb.2)).map (·.1)
    change (keep.mapM (evF (.sel i))).map Obj.q = some (.q ys) at h
    cases hm : keep.mapM (evF (.sel i)) with
    | none => simp [hm] at h
    | some out =>
      rw [hm, Option.map_some] at h
      injection h with h
      injection h with h
      subst out
      rw [← mapM_length _ _ _ hm, List.length_map]
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [List.length_zip]
      exact Nat.min_le_left _ _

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
