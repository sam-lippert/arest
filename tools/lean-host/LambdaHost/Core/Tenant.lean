import LambdaHost.Core.DedupRuns
import LambdaHost.Tenancy
/-
A TENANT'S STEP WRITES ITS OWN FILE CELL AND NO OTHER. Proposition 4 (LambdaHost.Tenancy) is stated of stores: a store
is a sequence of named cells, a cell may hold a whole store, and a tenant is such a cell; fetch and store resolve only
cells of their store argument. Here the step is the app's create run by the mu at a tenant (tenantCreate): the
population the tenant's FILE cell holds and the input go to the mu's create over the app's definitions (createWV over
dedupTable, under the host's registered functions); where it answers the closed population with the verdict T, that
population is stored in the tenant's FILE cell, D[FILE ↦ P'']; where it answers F, or answers nothing, the store is as
it was, D. That is Definition 5's create wherever the mu answers create, as Theorem 1 has it (tenant_commits): where
FILE holds a population whose facts and the input's, of each fact type the schema's mandatory constraints read, are
pairs, and each fact type a uniqueness constraint spans holds fewer than 2^63 - 1 facts of the closed population.
Elsewhere the mu may answer nothing, and the step then leaves the store as it was where Definition 5 might commit.

Proved: every cell on a path that diverges from the tenant's FILE cell is as it was after the step, at any depth: a
sibling tenant, its sub-tenants and the parent's other cells, and every cell of the tenant's own store but FILE, its
sub-tenants among them (tenant_isolated); what the tenant's store holds after the step depends on that store alone
(tenant_own); and where FILE holds a population whose facts and the input's, of each fact type the schema's mandatory
constraints read, are pairs, and each fact type a uniqueness constraint spans holds fewer than 2^63 - 1 facts of the
closed population, the step stores the closed population in FILE where it validates and leaves the store as it was where
it does not (tenant_commits).

A population is laid out in FILE as the object create reads: the sequence of its facts, each the sequence of its fact
type and its values (popVal, read back by valPop?). Neither resolve's advance of an allocator nor the creation of a cell
is modeled: a step at a path that names no FILE cell holding a population leaves the store as it was. Every tenant runs
the one schema over the one table of definitions, the paper's ordinary data-isolated case of a tenant inheriting its
parent's DEFS; a tenant carrying DEFS of its own is not modeled. Registered functions with ambient access, external
identity and transport are outside, as the paper says.
-/
namespace Core
open Mu Algebra

/-- The name of a store's population cell. -/
def fileCell : String := "FILE"

/-- A population as a store's value: the sequence of its facts, each the sequence of its fact type and its values. -/
def popVal (P : List Fact) : Tenancy.Val :=
  .seq (P.map fun f => .seq (.atom f.1 :: f.2.map .atom))

/-- An atom's text, where a store's value is an atom. -/
def valAtom? : Tenancy.Val → Option String
  | .atom s => some s
  | _ => none

/-- A fact read back from a store's value. -/
def valFact? : Tenancy.Val → Option Fact
  | .seq (.atom ft :: vs) => (vs.mapM valAtom?).map (ft, ·)
  | _ => none

/-- The population a store's value holds, where it holds one. -/
def valPop? : Tenancy.Val → Option (List Fact)
  | .seq fs => fs.mapM valFact?
  | _ => none

theorem mapM_left_inv {α β : Type} (g : α → β) (h : β → Option α) (hg : ∀ a, h (g a) = some a) :
    ∀ xs : List α, (xs.map g).mapM h = some xs
  | [] => rfl
  | a :: xs => by simp [List.mapM_cons, hg, mapM_left_inv g h hg xs]

theorem valPop?_popVal (P : List Fact) : valPop? (popVal P) = some P := by
  have hf : ∀ f : Fact, valFact? (.seq (.atom f.1 :: f.2.map .atom)) = some f := fun f => by
    simp [valFact?, mapM_left_inv Tenancy.Val.atom valAtom? (fun _ => rfl) f.2]
  exact mapM_left_inv _ valFact? hf P

/-- A text, where a value of the mu is an atom. -/
def vAtom? : V → Option String
  | .s s => some s
  | _ => none

/-- A fact read back from a value of the mu. -/
def vFact? : V → Option Fact
  | .q xs => match xs.toList with
    | .s ft :: vs => (vs.mapM vAtom?).map (ft, ·)
    | _ => none
  | _ => none

/-- The population a value of the mu holds, where it holds one. -/
def vPop? : V → Option (List Fact)
  | .q fs => fs.toList.mapM vFact?
  | _ => none

theorem vPop?_popObj (P : List Fact) : vPop? (popObj P).toV = some P := by
  have hf : ∀ f : Fact, vFact? (Fact.obj f).toV = some f := fun f => by
    have ha : ((f.2.map Obj.a).map Obj.toV).mapM vAtom? = some f.2 := by
      rw [List.map_map]
      exact mapM_left_inv (Obj.toV ∘ Obj.a) vAtom? (fun _ => rfl) f.2
    simp only [Fact.obj, toV_q, List.map_cons, toV_a, vFact?]
    rw [ha]
    rfl
  simp only [popObj, toV_q, vPop?, List.map_map]
  exact mapM_left_inv (Obj.toV ∘ Fact.obj) vFact? hf P

/-- The population create commits, read from its answer: the first of a pair whose second is the verdict T. -/
def committed? : V → Option (List Fact)
  | .q xs => match xs.toList with
    | [p, .s "T"] => vPop? p
    | _ => none
  | _ => none

/-- Read from what create answers, the population it commits is the model of the entered facts where it validates, and
none where it does not. -/
theorem committed?_createWSpec (S : CSchema) (P I : List Fact) :
    committed? (createWSpec S P I).toV =
      if validSpec S (modelSpec S (entered S.lv (P ++ I))) then
        some (modelSpec S (entered S.lv (P ++ I))) else none := by
  by_cases hv : validSpec S (modelSpec S (entered S.lv (P ++ I))) = true
  · simp only [createWSpec, hv, ↓reduceIte, toV_q, List.map_cons, List.map_nil, toV_T, Mu.T, committed?]
    exact vPop?_popObj _
  · simp only [createWSpec, hv, Bool.false_eq_true, ↓reduceIte, toV_q, List.map_cons, List.map_nil, toV_F, Mu.F,
      committed?]
    rfl

/-- The population a step at a tenant commits, given what the tenant's FILE cell holds: create run by the mu over the
population FILE holds and the input, under the host's registered functions, read from its answer where it answers the
verdict T. -/
noncomputable def commitOf (reg : Reg) (S : CSchema) (I : List Fact) (file : Option Tenancy.Val) : Option (List Fact) :=
  (file.bind valPop?).bind fun P => (Den dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV).bind committed?

/-- The app's step at a tenant: where the mu's create over the population FILE holds and the input commits, the closed
population is stored in the tenant's FILE cell, D[FILE ↦ P'']; where it answers F or nothing, the store is as it was, D.
It is Definition 5's create wherever the mu answers create (tenant_commits). -/
noncomputable def tenantCreate (reg : Reg) (S : CSchema) (root : Tenancy.Val) (t : List String) (I : List Fact) :
    Tenancy.Val :=
  match commitOf reg S I (Tenancy.fetch root (t ++ [fileCell])) with
  | some P' => Tenancy.update root (t ++ [fileCell]) (popVal P')
  | none => root

/-- The step leaves every cell on a path that diverges from the tenant's FILE cell as it was, at any depth. -/
theorem tenant_isolated (reg : Reg) (S : CSchema) (root : Tenancy.Val) (t : List String) (I : List Fact)
    (q : List String) (h : Tenancy.Diverge (t ++ [fileCell]) q) :
    Tenancy.fetch (tenantCreate reg S root t I) q = Tenancy.fetch root q := by
  unfold tenantCreate
  split
  · exact Tenancy.update_diverge root _ _ q h
  · rfl

/-- Proposition 4 as the paper states it, of sibling tenant cells: the step at a top-level tenant leaves every cell of
a sibling's store as it was. -/
theorem tenant_sibling (reg : Reg) (S : CSchema) (root : Tenancy.Val) {a b : String} (hab : a ≠ b) (I : List Fact)
    (q : List String) : Tenancy.fetch (tenantCreate reg S root [a] I) (b :: q) = Tenancy.fetch root (b :: q) := by
  unfold tenantCreate
  split
  · exact Tenancy.sibling_write root _ a b hab [fileCell] q
  · rfl

/-- The containment recurses: the step at a sub-tenant leaves every cell of a sibling sub-tenant of the same parent as
it was. -/
theorem tenant_nested (reg : Reg) (S : CSchema) (root : Tenancy.Val) (pre : List String) {x y : String} (hxy : x ≠ y)
    (I : List Fact) (q : List String) :
    Tenancy.fetch (tenantCreate reg S root (pre ++ [x]) I) (pre ++ y :: q) = Tenancy.fetch root (pre ++ y :: q) := by
  unfold tenantCreate
  split
  · rw [List.append_assoc]
    exact Tenancy.nested_write root _ pre x y hxy [fileCell] q
  · rfl

/-- What the tenant's store holds after the step depends on the tenant's store alone. -/
theorem tenant_own (reg : Reg) (S : CSchema) (root root' : Tenancy.Val) (t : List String) (I : List Fact)
    (h : Tenancy.fetch root t = Tenancy.fetch root' t) :
    Tenancy.fetch (tenantCreate reg S root t I) t = Tenancy.fetch (tenantCreate reg S root' t I) t := by
  have hF : Tenancy.fetch root (t ++ [fileCell]) = Tenancy.fetch root' (t ++ [fileCell]) := by
    rw [Tenancy.fetch_relative, Tenancy.fetch_relative, h]
  unfold tenantCreate
  rw [hF]
  cases commitOf reg S I (Tenancy.fetch root' (t ++ [fileCell])) with
  | none => exact h
  | some P' => rw [Tenancy.fetch_update_prefix, Tenancy.fetch_update_prefix, h]

/-- Where the tenant's FILE cell holds a population whose facts and the input's, of each fact type the schema's
mandatory constraints read, are pairs, each fact type a uniqueness constraint spans holds fewer than 2^63 - 1 facts of
the model of their entered facts, and each aggregate's fold answers on each of its groups, the step stores that model
in FILE where it validates and leaves the store as it was where it does not. -/
theorem tenant_commits (reg : Reg) (S : CSchema) (hS : WF S) (root : Tenancy.Val) (t : List String) (I P : List Fact)
    (hP : Tenancy.fetch root (t ++ [fileCell]) = some (popVal P)) (h : BinOn S.binFTs (P ++ I))
    (hR : VerdictsFit S (modelSpec S (entered S.lv (P ++ I))))
    (hA : answersSpec S (entered S.lv (P ++ I)) = true) :
    tenantCreate reg S root t I = if validSpec S (modelSpec S (entered S.lv (P ++ I))) then
      Tenancy.update root (t ++ [fileCell]) (popVal (modelSpec S (entered S.lv (P ++ I)))) else root := by
  have hc : commitOf reg S I (Tenancy.fetch root (t ++ [fileCell])) =
      if validSpec S (modelSpec S (entered S.lv (P ++ I))) then
        some (modelSpec S (entered S.lv (P ++ I))) else none := by
    simp only [commitOf, hP, Option.bind_some, valPop?_popVal, createW_lambda reg S hS P I h hR hA]
    exact committed?_createWSpec S P I
  unfold tenantCreate
  rw [hc]
  by_cases hv : validSpec S (modelSpec S (entered S.lv (P ++ I))) = true <;> simp [hv]

end Core
