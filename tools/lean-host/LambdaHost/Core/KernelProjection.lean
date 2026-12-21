import LambdaHost.Core.KernelSlice
import LambdaHost.Core.KeyedRuns
import LambdaHost.Core.Grant

/-!
Read identities by following the roles of a relation. In particular,
a role and a reading are objects named by the stored facts. Their
identifiers need no assumed spelling, and each referencing row is
retained with its multiplicity.
-/
namespace Core.KernelProjection
open Mu Algebra

/-- Test membership by distributing the candidate over the rows and
keeping equality witnesses. No named membership operation is required. -/
def memberF : Form :=
  .comp (.prim "not") (.comp (.prim "null") (.comp (.filter (.prim "eq")) (.prim "distl")))

theorem member_correct (x : Obj) (ys : List Obj) :
    evF memberF (.q [x, .q ys]) = prim "member" (.q [x, .q ys]) := by
  let pair := fun y => Obj.q [x, y]
  have same : (fun o => holds (evF (.prim "eq") o)) ∘ pair = Obj.beq x := by
    funext y
    exact (congrArg holds (prim_eq x y)).trans (holds_tv _)
  rw [memberF, evF_comp, evF_comp, evF_comp, evF_prim, prim_distl, Option.bind_some,
    evF_filter _ _ (by
      intro o h
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
      rw [evF_prim, prim_eq]
      rfl), Option.bind_some, evF_prim, prim_null, Option.bind_some, evF_prim, prim_not,
    filter_isEmpty, List.any_map]
  change some (tv (!!(ys.any ((fun o => holds (evF (.prim "eq") o)) ∘ pair)))) = _
  rw [same, Bool.not_not]
  rfl

/-- A zero-based column of the input exists. -/
private def presentF (k : Nat) (cells : Form) : Form :=
  .comp (.prim "gt") (.pair (.comp (.prim "length") cells) (.const (.n k)))

private theorem present_correct {input : Obj} {x : List String} {cells : Form}
    (k : Nat) (hc : evF cells input = some (row x)) :
    evF (presentF k cells) input = some (tv (decide (k < x.length))) := by
  simp only [presentF, evF_comp, evF_pair, hc, evF_const, row, Option.bind_some, evF_prim,
    prim_length, List.length_map, prim_gt_n]

/-- Test membership of a value at a position. Never select a missing field. -/
def hasF (k : Nat) (cells values : Form) : Form :=
  .cond (presentF k cells)
    (.comp memberF (.pair (.comp (.sel (k+1)) cells) values))
    (.const F)

theorem hasF_correct {input : Obj} {x ids : List String} {cells values : Form}
    (k : Nat) (hc : evF cells input = some (row x)) (hv : evF values input = some (row ids)) :
    evF (hasF k cells values) input = some (tv (x[k]?.any ids.contains)) := by
  rw [hasF, Compare.evF_cond_tv (present_correct k hc)]
  by_cases h : k < x.length
  · simp only [h, decide_true, ite_true, evF_comp, evF_pair, hc, hv, Option.bind_some,
      row, evF_sel, Nat.add_sub_cancel, row_get, List.getElem?_eq_getElem h, Option.map_some,
      member_correct, member_atoms, Option.any_some]
  · simp [h, evF_const, tv]

theorem hasF_pure (k : Nat) {cells values : Form} (hc : cells.usesDedup = false)
    (hv : values.usesDedup = false) : (hasF k cells values).usesDedup = false := by
  simp [hasF, presentF, memberF, Form.usesDedup, hc, hv]

/-- The current row yields an empty sequence or one selected field. -/
private def yieldF (k : Nat) (cells : Form) : Form :=
  .cond (presentF k cells)
    (listF [.comp (.sel (k+1)) cells])
    (.const (.q []))

private theorem yield_correct {input : Obj} {x : List String} {cells : Form}
    (k : Nat) (hc : evF cells input = some (row x)) :
    evF (yieldF k cells) input = some (row x[k]?.toList) := by
  rw [yieldF, Compare.evF_cond_tv (present_correct k hc)]
  by_cases h : k < x.length
  · simp only [h, decide_true, ite_true, evF_listF, List.mapM_cons, List.mapM_nil, evF_comp,
      hc, Option.bind_some, row, evF_sel, Nat.add_sub_cancel, row_get, List.getElem?_eq_getElem h]
    rfl
  · simp [h, evF_const, row]

private def collect (f : Form) : Form := .comp (.prim "concat") (.alpha f)

private theorem collect_correct {α : Type} {f : Form} (xs : List α) (asObj : α → Obj)
    (emit : α → Option String)
    (h : ∀ x, evF f (asObj x) = some (row (emit x).toList)) :
    evF (collect f) (.q (xs.map asObj)) = some (row (xs.filterMap emit)) := by
  let out := fun x => (emit x).toList.map Obj.a
  have ready : (xs.map asObj).mapM (evF f) = some ((xs.map out).map Obj.q) := by
    rw [List.mapM_map, List.map_map]
    exact mapM_some _ _ _ fun x _ => h x
  rw [collect, evF_comp, evF_alpha, ready, Option.map_some, Option.bind_some, evF_prim, prim_concat]
  unfold row
  congr 2
  clear ready
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.flatten_cons, ih, List.filterMap_cons]
    cases he : emit a <;> simp [out, he]

/-- Follow the relation from column i to column j. The set of starting
objects may itself be computed by a program over the input population. -/
def followF (rel : String) (i j : Nat) (ids : Form) : Form :=
  .comp (collect (.cond (hasF i (.sel 1) (.sel 2)) (yieldF j (.sel 1)) (.const (.q []))))
    (.comp (.prim "distr") (.pair (rowsF rel) ids))

theorem follow_correct {p : List Fact} {ids : Form} {roots : List String}
    (rel : String) (i j : Nat) (h : evF ids (popObj p) = some (row roots)) :
    evF (followF rel i j ids) (popObj p) = some (row ((ofType p rel).filterMap fun vs =>
      if vs[i]?.any roots.contains then vs[j]? else none)) := by
  rw [followF, evF_comp, evF_comp, evF_pair, rows_correct, Option.bind_some, h, Option.bind_some,
    Option.bind_some, evF_prim, prim_distr, Option.bind_some, List.map_map]
  apply collect_correct
  intro vs
  let input := Obj.q [row vs, row roots]
  have hc : evF (.sel 1) input = some (row vs) := rfl
  have hv : evF (.sel 2) input = some (row roots) := rfl
  change evF (.cond _ _ _) input = _
  rw [Compare.evF_cond_tv (hasF_correct i hc hv), yield_correct j hc]
  split <;> rfl

def membersF (rel : String) (roots : List String) := followF rel 0 1 (.const (row roots))

theorem members_valid (p : List Fact) (rel : String) :
    evF (membersF rel Bootstrap.vocabulary) (popObj p) = some (row (KernelSeed.members p rel)) :=
  follow_correct rel 0 1 (evF_const _ _)

theorem members_pure (rel : String) (roots : List String) :
    (membersF rel roots).usesDedup = false := rfl

/-- Test the exact pair with this object and label in relation n of the
evidence. Shorter or longer tuples are not evidence for the pair. -/
private def evidence (n : Nat) (label : String) : Form :=
  .comp memberF (.pair (.pair (.sel 1) (.const (.a label))) (.comp (.sel n) (.sel 2)))

private def isKey := and2 (evidence 1 "UC") (evidence 2 "Alethic")

private def packed (classes modes : List (List String)) (u : String) : Obj :=
  .q [.a u, .q [.q (classes.map row), .q (modes.map row)]]

private theorem isKey_correct (classes modes : List (List String)) (u : String) :
    evF isKey (packed classes modes u) =
      some (tv (classes.contains [u, "UC"] && modes.contains [u, "Alethic"])) := by
  have h₁ : evF (evidence 1 "UC") (packed classes modes u) =
      some (tv (classes.contains [u,"UC"])) :=
    (member_correct (row [u,"UC"]) (classes.map row)).trans (member_rows [u,"UC"] classes)
  have h₂ : evF (evidence 2 "Alethic") (packed classes modes u) =
      some (tv (modes.contains [u,"Alethic"])) :=
    (member_correct (row [u,"Alethic"]) (modes.map row)).trans (member_rows [u,"Alethic"] modes)
  rw [isKey, and2, evF_comp, evF_pair, h₁, Option.bind_some, h₂, Option.bind_some,
    Option.bind_some, evF_prim, prim_and]

/-- Follow spans *backwards*, from a role to every constraint that
mentions it. Require both the classification and modality of each owner. -/
def keysF (roots : List String) : Form :=
  let owners := followF spans 1 0 (membersF hasRole roots)
  .comp (collect (.cond isKey (listF [.sel 1]) (.const (.q []))))
    (.comp (.prim "distr") (.pair owners (.pair (rowsF classified) (rowsF modality))))

theorem keys_valid (p : List Fact) :
    evF (keysF Bootstrap.vocabulary) (popObj p) = some (row (KernelSeed.keys p)) := by
  let owners := (ofType p spans).filterMap fun vs =>
    if vs[1]?.any (KernelSeed.members p hasRole).contains then vs[0]? else none
  let classes := ofType p classified
  let modes := ofType p modality
  have ho : evF (followF spans 1 0 (membersF hasRole Bootstrap.vocabulary)) (popObj p) =
      some (row owners) := follow_correct spans 1 0 (members_valid _ _)
  unfold keysF
  dsimp only
  rw [evF_comp, evF_comp, evF_pair, ho, Option.bind_some, evF_pair, rows_correct,
    Option.bind_some, rows_correct, Option.bind_some, Option.bind_some, Option.bind_some,
    evF_prim, row, prim_distr, Option.bind_some, List.map_map]
  let accept := fun u : String => classes.contains [u,"UC"] && modes.contains [u,"Alethic"]
  have owners_ok : KernelSeed.keys p = owners.filterMap (fun u => if accept u then some u else none) := by
    change owners.filter accept = _
    induction owners with
    | nil => rfl
    | cons u us ih =>
      simp only [List.filter_cons, List.filterMap_cons, ih]
      split <;> rfl
  rw [owners_ok]
  apply collect_correct owners (packed classes modes)
  intro u
  rw [Compare.evF_cond_tv (isKey_correct classes modes u)]
  change (if accept u then _ else _) = _
  split <;> rfl

theorem keys_pure (roots : List String) : (keysF roots).usesDedup = false := rfl

/-- The same operands suffice with no registrations and with any table
of registered effects. Input sequences may contain malformed rows. -/
theorem run (reg : Reg) (p : List Fact) :
    (∀ rel, Den dedupTable reg (membersF rel Bootstrap.vocabulary).toV (popObj p).toV =
      some (row (KernelSeed.members p rel)).toV) ∧
    Den dedupTable reg (keysF Bootstrap.vocabulary).toV (popObj p).toV =
      some (row (KernelSeed.keys p)).toV :=
  ⟨fun rel => bridge_pure dedupTable_core _ (members_pure rel _) _ _ (members_valid p rel),
    bridge_pure dedupTable_core _ (keys_pure _) _ _ (keys_valid p)⟩

structure Correct : Prop where
  following : ∀ {p ids roots} rel i j, evF ids (popObj p) = some (row roots) →
    evF (followF rel i j ids) (popObj p) = some (row ((ofType p rel).filterMap fun vs =>
      if vs[i]?.any roots.contains then vs[j]? else none))
  guarded : ∀ k {cells values : Form}, cells.usesDedup = false → values.usesDedup = false →
    (hasF k cells values).usesDedup = false
  execution : ∀ reg p,
    (∀ rel, Den dedupTable reg (membersF rel Bootstrap.vocabulary).toV (popObj p).toV =
      some (row (KernelSeed.members p rel)).toV) ∧
    Den dedupTable reg (keysF Bootstrap.vocabulary).toV (popObj p).toV =
      some (row (KernelSeed.keys p)).toV

theorem correct : Correct := ⟨follow_correct, hasF_pure, run⟩

section
private def sample : List Fact :=
  [(hasRole, []), (hasRole, [spans]), (hasRole, ["other", "foreign"]),
   (hasRole, [spans, "r"]), (hasRole, [spans, "r"]), (spans, []), (spans, ["bad"]),
   (spans, ["k", "r"]), (spans, ["m", "r"]), (spans, ["k", "r"]),
   (classified, ["k","UC"]), (classified, ["m","UC","extra"]),
   (modality, ["k","Alethic"]), (modality, ["m","Alethic"])]

#guard (evF (membersF hasRole [spans]) (popObj sample)).any (Obj.beq (row ["r","r"]))
#guard (evF (keysF [spans]) (popObj sample)).any (Obj.beq (row ["k","k"]))
#guard (evF (keysF ["other"]) (popObj sample)).any (Obj.beq (row []))
end

end Core.KernelProjection
