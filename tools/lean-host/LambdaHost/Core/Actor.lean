import LambdaHost.Core.Delta
import LambdaHost.Core.Seed
/-
THE ACTOR IS THE WRITER. A constraint of Constraint Type 'AW' spans a role that the caller of a write fills: an approval
is the approver's own act. So a write that names another in such a role is refused, whatever else the readings grant,
and whichever verb writes it. The constraint is asked of the facts a caller enters, not of the population: a rule, a
machine's Status and what a call answers are the store's own and have no caller.

foreign says which facts name another; foreignF is its form over ⟨the caller, the facts⟩ (foreignF_correct), and signedF
asks it before the write it guards, so that write runs only where every such role holds the caller (signedF_correct).
-/
namespace Core.Actor
open Core

/-- The constraint type. -/
def kind : String := "AW"

/-- What the readings say of these roles is said in facts of these fact types. -/
def saidIn : List String := [classified, spans, hasRole, atPos, isPrimary]

/-- The roles that only the writer fills, ⟨fact type, position from 0⟩, as the facts of a schema say them: those that a
constraint of the type spans, each at its position in its fact type's primary reading. One whose position the facts do
not say is given a place no fact has, so that no write of its fact type passes. -/
def rolesOf (P : List Fact) : List (String × Nat) :=
  let keys := (ofType P classified).filterMap fun | [c, t] => if t == kind then some c else none | _ => none
  if keys.isEmpty then [] else
  let roles := (ofType P spans).filterMap fun | [c, r] => if keys.contains c then some r else none | _ => none
  let first := Std.HashSet.ofList ((ofType P isPrimary).filterMap List.head?)
  let placed := (ofType P atPos).filterMap fun
    | [r, i, text] => if roles.contains r && first.contains text then i.toNat?.map ((r, · - 1)) else none
    | _ => none
  (ofType P hasRole).filterMap fun
    | [k, r] => if roles.contains r then some (k, (placed.lookup r).getD 1000000) else none
    | _ => none

/-- Whether a fact names another than the caller in one of these roles, ⟨fact type, position from 0⟩. A role the fact has
no value for is no caller's. -/
def foreignB (roles : List (String × Nat)) (who : String) (f : Fact) : Bool :=
  roles.any fun (k, i) => f.1 == k && !(f.2[i]? == some who)

/-- The facts that name another than the caller in a role that only the writer fills. -/
def foreign (roles : List (String × Nat)) (who : String) (I : List Fact) : List Fact := I.filter (foreignB roles who)

theorem foreign_nil {roles : List (String × Nat)} {who : String} {I : List Fact} :
    foreign roles who I = [] ↔ ∀ f ∈ I, ∀ r ∈ roles, f.1 = r.1 → f.2[r.2]? = some who := by
  simp only [foreign, foreignB, List.filter_eq_nil_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, not_exists, not_and, Decidable.not_not]

/-- ⟨the caller, a fact⟩ to whether it names another: each role in turn, one the fact has no value for as another's. -/
def foreignTF : List (String × Nat) → Form
  | [] => .const F
  | (k, i) :: rest =>
    let f := Form.sel 2
    let here := Form.cond (.comp (.prim "gt") (.pair (.comp (.prim "length") f) (.const (.n (i + 1)))))
      (.comp (.prim "not") (.comp (.prim "eq") (.pair (.comp (.sel (i + 2)) f) (.sel 1)))) (.const T)
    .cond (.comp (.prim "eq") (.pair (.comp (.sel 1) f) (.const (.a k))))
      (.cond here (.const T) (foreignTF rest)) (foreignTF rest)

theorem evF_foreignTF (who : String) (f : Fact) : ∀ roles : List (String × Nat),
    evF (foreignTF roles) (.q [.a who, f.obj]) = some (tv (foreignB roles who f))
  | [] => rfl
  | (k, i) :: rest => by
    have ih := evF_foreignTF who f rest
    have hf : evF (.sel 2) (.q [.a who, f.obj]) = some f.obj := by rw [evF_sel]; rfl
    have hk : evF (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 2)) (.const (.a k)))) (.q [.a who, f.obj]) =
        some (tv (f.1 == k)) := by
      simp [evF_comp, evF_pair, evF_const, evF_sel, evF_prim, Fact.obj, prim_eq, Obj.beq]
    have hl : evF (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n (i + 1)))))
        (.q [.a who, f.obj]) = some (tv (decide (i < f.2.length))) := by
      have hn : evF (.comp (.prim "length") (.sel 2)) (.q [.a who, f.obj]) = some (.n (f.2.length + 1)) := by
        rw [evF_comp, hf, Option.bind_some, evF_prim]
        simp [Fact.obj, prim]
      have hq : evF (.pair (.comp (.prim "length") (.sel 2)) (.const (.n (i + 1)))) (.q [.a who, f.obj]) =
          some (.q [.n (f.2.length + 1), .n (i + 1)]) := by rw [evF_pair, hn, evF_const]; rfl
      rw [evF_comp, hq, Option.bind_some, evF_prim, prim_gt_n]
      simp
    have hv : ∀ h : i < f.2.length, evF (.comp (.prim "not") (.comp (.prim "eq")
        (.pair (.comp (.sel (i + 2)) (.sel 2)) (.sel 1)))) (.q [.a who, f.obj]) = some (tv (!(f.2[i] == who))) := by
      intro h
      simp [evF_comp, evF_pair, hf, evF_sel, Fact.obj, prim_eq, Obj.beq, evF_prim, prim_not, h]
    have hh : evF (.cond (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n (i + 1)))))
        (.comp (.prim "not") (.comp (.prim "eq") (.pair (.comp (.sel (i + 2)) (.sel 2)) (.sel 1)))) (.const T))
        (.q [.a who, f.obj]) = some (tv (!(f.2[i]? == some who))) := by
      by_cases h : i < f.2.length
      · rw [evF_cond_T _ _ _ _ (by rw [hl, decide_eq_true h]; rfl), hv h, List.getElem?_eq_getElem h]
        rfl
      · rw [evF_cond_F _ _ _ _ (by rw [hl, decide_eq_false h]; rfl), List.getElem?_eq_none (by omega)]
        rfl
    simp only [foreignTF]
    cases h1 : f.1 == k
    · rw [evF_cond_F _ _ _ _ (by rw [hk, h1]; rfl), ih]
      simp [foreignB, h1]
    · rw [evF_cond_T _ _ _ _ (by rw [hk, h1]; rfl)]
      cases h2 : !(f.2[i]? == some who)
      · rw [evF_cond_F _ _ _ _ (by rw [hh, h2]; rfl), ih]
        simp only [foreignB, List.any_cons, h1, h2, Bool.and_false, Bool.false_or]
      · rw [evF_cond_T _ _ _ _ (by rw [hh, h2]; rfl)]
        simp only [foreignB, List.any_cons, h1, h2, Bool.and_self, Bool.true_or]
        rfl

/-- ⟨the caller, the facts⟩ to those that name another. -/
def foreignF (roles : List (String × Nat)) : Form :=
  .comp (.alpha (.sel 2)) (.comp (.filter (foreignTF roles)) (.prim "distl"))

theorem foreignF_correct (roles : List (String × Nat)) (who : String) (I : List Fact) :
    evF (foreignF roles) (.q [.a who, popObj I]) = some (popObj (foreign roles who I)) := by
  let entry := fun f : Fact => Obj.q [.a who, f.obj]
  have he : ∀ y ∈ I.map entry, (evF (foreignTF roles) y).isSome := by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [evF_foreignTF]; rfl
  have hs : (I.map entry).filter (fun y => holds (evF (foreignTF roles) y)) = (foreign roles who I).map entry := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun f _ => by simp only [Function.comp_apply, entry, evF_foreignTF, holds_tv]
  have h2 : ∀ J : List Fact, (J.map entry).mapM (evF (.sel 2)) = some (J.map Fact.obj) := by
    intro J
    induction J with
    | nil => rfl
    | cons f J ih =>
      rw [List.map_cons, List.mapM_cons, ih, show evF (.sel 2) (entry f) = some f.obj from by rw [evF_sel]; rfl]
      rfl
  rw [foreignF, evF_comp, evF_comp, evF_prim, popObj, prim_distl, Option.bind_some, List.map_map]
  rw [show ((fun y => Obj.q [.a who, y]) ∘ Fact.obj) = entry from rfl, evF_filter _ _ he, hs, Option.bind_some, evF_alpha,
    h2]
  rfl

/-- What a write that names another answers. -/
def refusal : String := "the actor is not the writer"

/-- A write behind the check: over what the verb is asked, caller answers who asks and facts what it enters. Where one
of them names another in a role that only the writer fills it is refused, with those facts, and nothing runs. -/
def signedF (roles : List (String × Nat)) (caller facts write : Form) : Form :=
  if roles.isEmpty then write else
  let others := Form.comp (foreignF roles) (.pair caller facts)
  .cond (.comp (.prim "null") others) write (listF [.const (.a "refused"), listF [listF [.const (.a refusal), others]]])

/-- A guarded write is the write where each role that only the writer fills holds the caller, and a refusal that names
the other facts where one does not. -/
theorem signedF_correct {roles : List (String × Nat)} {caller facts write : Form} {x : Obj} {who : String}
    {I : List Fact} (hc : evF caller x = some (.a who)) (hf : evF facts x = some (popObj I)) :
    evF (signedF roles caller facts write) x = if foreign roles who I = [] then evF write x else
      some (.q [.a "refused", .q [.q [.a refusal, popObj (foreign roles who I)]]]) := by
  have ho : evF (.comp (foreignF roles) (.pair caller facts)) x = some (popObj (foreign roles who I)) := by
    rw [evF_comp, evF_pair, hc, hf]; exact foreignF_correct roles who I
  have hn : evF (.comp (.prim "null") (.comp (foreignF roles) (.pair caller facts))) x =
      some (tv (foreign roles who I).isEmpty) := by
    rw [evF_comp, ho, popObj, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  unfold signedF
  by_cases hr : roles.isEmpty = true
  · have : roles = [] := List.isEmpty_iff.mp hr
    subst this
    simp [foreign, foreignB]
  · rw [if_neg hr]
    by_cases h : foreign roles who I = []
    · rw [if_pos h, evF_cond_T _ _ _ _ (by rw [hn, h]; rfl)]
    · rw [if_neg h, evF_cond_F _ _ _ _ (by rw [hn, List.isEmpty_eq_false_iff.mpr h]; rfl)]
      simp [evF_listF, evF_const, ho]

/-- What the constraint asks of a write: it runs only where every role that only the writer fills holds the caller, and
where one holds another it is refused and names the facts. -/
def Signed : Prop :=
  ∀ (roles : List (String × Nat)) (caller facts write : Form) (x : Obj) (who : String) (I : List Fact),
    evF caller x = some (.a who) → evF facts x = some (popObj I) →
    ((∀ f ∈ I, ∀ r ∈ roles, f.1 = r.1 → f.2[r.2]? = some who) → evF (signedF roles caller facts write) x = evF write x) ∧
    ((∃ f ∈ I, ∃ r ∈ roles, f.1 = r.1 ∧ f.2[r.2]? ≠ some who) → evF (signedF roles caller facts write) x =
      some (.q [.a "refused", .q [.q [.a refusal, popObj (foreign roles who I)]]]))

theorem signed : Signed := by
  intro roles caller facts write x who I hc hf
  refine ⟨fun h => ?_, fun ⟨f, hm, r, hr, hk, hv⟩ => ?_⟩
  · rw [signedF_correct hc hf, if_pos (foreign_nil.mpr h)]
  · rw [signedF_correct hc hf, if_neg fun h => hv (foreign_nil.mp h f hm r hr hk)]

end Core.Actor
