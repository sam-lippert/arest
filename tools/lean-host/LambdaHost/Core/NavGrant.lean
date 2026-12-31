import LambdaHost.Core.NavPolicy

/- Policy projection for a route. The SQL boundary supplies membership
in user and public grants. We reason about the same candidate spellings
as the compiler and about the two existential tests per spelling. -/
namespace Core.Serve.NavPolicy

abbrev Binding := String × String
abbrev Request := String × String × String

theorem spellings_iff (names : List String) (aliases : List Binding) (raw k : String) :
    raw ∈ spellings names aliases k ↔ (resolveEvent names aliases raw).getD raw = k := by
  simp only [spellings, List.mem_filter, List.mem_eraseDups, beq_iff_eq]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  by_cases eq : raw = k
  · exact List.mem_cons.mpr (.inl eq)
  have pair : (raw,k) ∈ aliases := by
    let ks := ((aliases.filter (·.1 == raw)).map Prod.snd).eraseDups
    have choose : resolveEvent names aliases raw = if names.contains raw then some raw else
        match ks with | [x] => some x | _ => none := rfl
    rw [choose] at h
    by_cases present : names.contains raw = true
    · rw [ite_eq_left present] at h
      exact False.elim (eq h)
    have e : ks = [k] := by
      rw [ite_eq_right present] at h
      generalize ks = xs at h ⊢
      match xs with
      | [] => exact False.elim (eq h)
      | [x] => rw [show x = k from h]
      | _ :: _ :: _ => exact False.elim (eq h)
    have hm : k ∈ ks := by simp [e]
    obtain ⟨⟨r,t⟩,hr,ht⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
    simp only [List.mem_filter, beq_iff_eq] at hr
    exact (show r = raw from hr.2) ▸ (show t = k from ht) ▸ hr.1
  exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(raw,k), List.mem_filter.mpr ⟨pair, by simp⟩, rfl⟩))

theorem wanted_iff (names : List String) (aliases : List Binding) (op : String) (ts : List String)
    (raw k : String) :
    (raw,k,op) ∈ wanted names aliases op ts ↔
      k ∈ ts ∧ (resolveEvent names aliases raw).getD raw = k := by
  simp [wanted, List.mem_flatMap, spellings_iff]
  constructor
  · rintro ⟨_,ha,_,hr,rfl,rfl⟩
    exact ⟨ha,hr⟩
  · rintro ⟨hk,hr⟩
    exact ⟨k,hk,raw,hr,rfl,rfl⟩

/-- Relational meaning of the two SELECTs for one operation. Public
grants authorize everyone authenticated, so they never need a separate
reservation to block fallback. -/
def allowed (P : List Fact) (caller op raw : String) : Prop :=
  (grants, [caller,op,raw]) ∈ P ∨ (publicGrant, [raw,op]) ∈ P

/-- Whether anyone is granted this by name: a user, a role or an organization. -/
def specific (P : List Fact) (op raw : String) : Prop :=
  (∃ u, (grants, [u,op,raw]) ∈ P) ∨ (∃ r, (roleGrant, [r,op,raw]) ∈ P) ∨
    ∃ o, (organizationGrant, [o,op,raw]) ∈ P

/-- The reservation applies even when only a different user has the
specific permission, or a role that no user has. A table grant can
then no longer authorize it. -/
def projected (rows : List Request) (P : List Fact) (caller op k : String) (fallback : Prop) : Prop :=
  (∃ r, (r,k,op) ∈ rows ∧ allowed P caller op r) ∨
    (fallback ∧ ¬ ∃ r, (r,k,op) ∈ rows ∧ specific P op r)

/-- Reference decision with all grant rows available, resolving the
function argument on the way out. -/
def full (names : List String) (aliases : List Binding) (P : List Fact)
    (caller op k : String) (fallback : Prop) : Prop :=
  let resolves := fun r => (resolveEvent names aliases r).getD r = k
  (∃ r, resolves r ∧ allowed P caller op r) ∨
    (fallback ∧ ¬ ∃ r, resolves r ∧ (specific P op r ∨ (publicGrant, [r,op]) ∈ P))

theorem projected_iff (names : List String) (aliases : List Binding) (op : String) (ts : List String)
    (P : List Fact) (caller k : String) (fallback : Prop) (hk : k ∈ ts) :
    projected (wanted names aliases op ts) P caller op k fallback ↔
      full names aliases P caller op k fallback := by
  simp only [projected, wanted_iff, hk, true_and, full]
  constructor
  · rintro (h | ⟨hf,hn⟩)
    · exact .inl h
    by_cases pub : ∃ r, (resolveEvent names aliases r).getD r = k ∧ (publicGrant, [r,op]) ∈ P
    · obtain ⟨r,hr,h⟩ := pub
      exact .inl ⟨r,hr,.inr h⟩
    refine .inr ⟨hf, ?_⟩
    rintro ⟨r,hr,h|h⟩
    · exact hn ⟨r,hr,h⟩
    · exact pub ⟨r,hr,h⟩
  · rintro (h | ⟨hf,hn⟩)
    · exact .inl h
    exact .inr ⟨hf, fun ⟨r,hr,h⟩ => hn ⟨r,hr,.inl h⟩⟩

/-- A decision is the same whichever of two lists says each spelling, so the alternate readings may be probed from a list
of their own (NavPolicy.apart). -/
theorem projected_apart (alternate : String → Bool) (rows : List Request) (P : List Fact) (caller op k : String)
    (fallback : Prop) :
    projected (rows.filter (fun r => !alternate r.1) ++ rows.filter fun r => alternate r.1) P caller op k fallback ↔
      projected rows P caller op k fallback := by
  have same : ∀ x, x ∈ rows.filter (fun r => !alternate r.1) ++ rows.filter (fun r => alternate r.1) ↔ x ∈ rows := by
    intro x
    simp only [List.mem_append, List.mem_filter]
    cases alternate x.1 <;> simp
  simp only [projected, same]

/-- Count the spellings probed, independently of users and grant rows. -/
theorem wanted_bound (names : List String) (aliases : List Binding) (op : String) (ts : List String) :
    (wanted names aliases op ts).length ≤ ts.length * (aliases.length + 1) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (length_eraseDups_le _ ts (Nat.le_refl _)))
  unfold wanted
  generalize ts.eraseDups = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine Nat.add_le_add ih ?_
    unfold spellings
    refine Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (length_eraseDups_le _ _ (Nat.le_refl _)) ?_)
    rw [List.length_cons, List.length_map]
    exact Nat.succ_le_succ (List.length_filter_le _ _)

def GrantProjection : Prop :=
  ∀ (names : List String) (aliases : List Binding) (op : String) (ts : List String),
    (wanted names aliases op ts).length ≤ ts.length * (aliases.length + 1) ∧
    ∀ (P : List Fact) (caller k : String) (fallback : Prop), k ∈ ts →
      (projected (wanted names aliases op ts) P caller op k fallback ↔ full names aliases P caller op k fallback) ∧
      ∀ alternate : String → Bool, (projected ((wanted names aliases op ts).filter (fun r => !alternate r.1) ++
        (wanted names aliases op ts).filter fun r => alternate r.1) P caller op k fallback ↔
          full names aliases P caller op k fallback)

theorem grantProjection : GrantProjection :=
  fun names aliases op ts => ⟨wanted_bound names aliases op ts, fun P caller k fallback hk =>
    have h := projected_iff names aliases op ts P caller k fallback hk
    ⟨h, fun alternate => (projected_apart alternate _ P caller op k fallback).trans h⟩⟩

end Core.Serve.NavPolicy
