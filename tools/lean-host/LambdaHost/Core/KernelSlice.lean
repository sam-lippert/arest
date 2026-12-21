import LambdaHost.Core.JoinCore

namespace Core.Bootstrap
def vocabulary := [modality, classified, spans, hasReading, hasRole, playedBy, isPrimary, atPos]
end Core.Bootstrap

/-!
Recover the seed before opening the full model. The only roots are the
names of the eight relations used by Core.reflect. Role, reading and key
identities are discovered in the input, including the roles shared by
an alternate reading and by several constraint spans.

No expected rows, counts, role positions or constraint names are inputs
to extraction. Comparison against the proved seed is a separate test.
-/
namespace Core.KernelSeed
open Bootstrap (vocabulary)

/-- Role or reading identifiers owned by a seed relation. -/
def members (p : List Fact) (rel : String) : List String :=
  (ofType p rel).filterMap fun vs =>
    if vs[0]?.any vocabulary.contains then vs[1]? else none

private theorem member_iff {p : List Fact} {rel id : String} :
    id ∈ members p rel ↔
    ∃ vs, (rel,vs) ∈ p ∧ vs[0]?.any vocabulary.contains = true ∧ vs[1]? = some id := by
  simp only [members, List.mem_filterMap, mem_ofType]
  apply exists_congr
  intro vs
  split <;> simp_all

/-- Each UC touching a seed role contributes its *entire* span. A foreign
role on such a span must not be mistaken for a shorter key. MCs and other
constraints on the same roles remain in the full model. -/
def keys (p : List Fact) : List String :=
  let ids := members p hasRole
  let classes := ofType p classified
  let modes := ofType p modality
  let owners := (ofType p spans).filterMap fun vs =>
    if vs[1]?.any ids.contains then vs[0]? else none
  owners.filter fun u => classes.contains [u, "UC"] && modes.contains [u, "Alethic"]

private theorem key_iff {p : List Fact} {u : String} :
    u ∈ keys p ↔ (∃ vs, (spans,vs) ∈ p ∧ vs[1]?.any (members p hasRole).contains = true ∧ vs[0]? = some u)
      ∧ (classified,[u,"UC"]) ∈ p ∧ (modality,[u,"Alethic"]) ∈ p := by
  simp only [keys, List.mem_filter, List.mem_filterMap, List.contains_iff_mem,
    Bool.and_eq_true, mem_ofType]
  apply and_congr_left
  intro _
  apply exists_congr
  intro vs
  split <;> simp_all

/-- Keep all relevant rows with their multiplicities. Conflicting
ownership, position, player or classification evidence remains visible. -/
def relevant (rs rd cs : String → Bool) (f : Fact) : Bool :=
  let vs := f.2
  if f.1 == hasRole then vs[0]?.any vocabulary.contains || vs[1]?.any rs
  else if f.1 == hasReading then vs[0]?.any vocabulary.contains || vs[1]?.any rd
  else if f.1 == playedBy then vs[1]?.any rs
  else if f.1 == isPrimary then vs[0]?.any rd
  else if f.1 == atPos then vs[0]?.any rs || vs[2]?.any rd
  else if f.1 == spans || f.1 == classified || f.1 == modality then vs[0]?.any cs
  else false

private def select (p : List Fact) :=
  relevant (members p hasRole).contains (members p hasReading).contains (keys p).contains

@[noinline] private def selected (p : List Fact) (r d u : List String) :=
  p.filter (relevant r.contains d.contains u.contains)

/-- Project from an arbitrary enumeration of *all* declaration rows. -/
def slice (p : List Fact) : List Fact :=
  selected p (members p hasRole) (members p hasReading) (keys p)

private theorem sliced (p : List Fact) : slice p = p.filter (select p) := rfl

private theorem selectors {p q : List Fact}
    (roles : ∀ r, r = hasRole ∨ r = hasReading → ∀ id, id ∈ members p r ↔ id ∈ members q r)
    (ucs : ∀ u, u ∈ keys p ↔ u ∈ keys q) :
    select p = select q := by
  have r (k : String) (hk : k = hasRole ∨ k = hasReading) :
      (members p k).contains = (members q k).contains := by
    funext id
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, roles k hk])
  have c : (keys p).contains = (keys q).contains := by
    funext id
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, ucs])
  rw [select, select, r hasRole (.inl rfl), r hasReading (.inr rfl), c]

theorem slice_perm {p q : List Fact} (h : p.Perm q) : (slice p).Perm (slice q) := by
  have m (r id : String) : id ∈ members p r ↔ id ∈ members q r := by
    simp only [member_iff, h.mem_iff]
  have a : (members p hasRole).contains = (members q hasRole).contains := by
    funext id
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, m])
  have u (id : String) : id ∈ keys p ↔ id ∈ keys q := by
    simp only [key_iff, h.mem_iff, a]
  rw [sliced, sliced, selectors (fun r _ => m r) u]
  exact h.filter _

private theorem sliced_members (p : List Fact) (r : String) (h : r = hasRole ∨ r = hasReading) (id : String) :
    id ∈ members (slice p) r ↔ id ∈ members p r := by
  rw [member_iff, member_iff]
  constructor
  · rintro ⟨vs,hv,rest⟩
    rw [sliced, List.mem_filter] at hv
    exact ⟨vs,hv.1,rest⟩
  · rintro ⟨vs,hv,ho,hi⟩
    refine ⟨vs, ?_,ho,hi⟩
    rw [sliced, List.mem_filter]
    refine ⟨hv,?_⟩
    rcases h with rfl|rfl <;> simp [select,relevant,hasRole,hasReading,ho]

private theorem sliced_keys (p : List Fact) (u : String) : u ∈ keys (slice p) ↔ u ∈ keys p := by
  have a : (members (slice p) hasRole).contains = (members p hasRole).contains := by
    funext id
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, sliced_members p hasRole (.inl rfl)]
  rw [key_iff, key_iff, a]
  constructor
  · rintro ⟨⟨vs,hvs,rest⟩,hc,hm⟩
    simp only [sliced,List.mem_filter] at hvs hc hm
    exact ⟨⟨vs,hvs.1,rest⟩,hc.1,hm.1⟩
  · intro hu
    have hit := key_iff.mpr hu
    obtain ⟨⟨vs,hvs,hrole,hid⟩,hc,hm⟩ := hu
    simp only [sliced,List.mem_filter]
    refine ⟨⟨vs,⟨hvs,?_⟩,hrole,hid⟩, ⟨hc,?_⟩, ⟨hm,?_⟩⟩ <;>
      simp [select,relevant,hasRole,hasReading,playedBy,isPrimary,atPos,spans,classified,modality,hid,hit]

/-- The same membership witnesses suffice on the extracted population.
No second pass can further reduce it. -/
theorem slice_closed (p : List Fact) : slice (slice p) = slice p := by
  have eq := selectors (sliced_members p) (sliced_keys p)
  rw [sliced (slice p), eq, sliced p]
  simp [List.filter_filter]

/-- Extraction needs no table outside the eight metamodel relations.
Removing any other rows, including the program needed later for replay,
cannot alter which rows are selected or their multiplicity. -/
theorem retained (p : List Fact) (keep : Fact → Bool)
    (all : ∀ f : Fact, f.1 ∈ vocabulary → keep f = true) :
    slice (p.filter keep) = slice p := by
  have m (r : String) (h : r = hasRole ∨ r = hasReading) (id : String) :
      id ∈ members (p.filter keep) r ↔ id ∈ members p r := by
    have use (vs : List String) : keep (r,vs) = true := by
      apply all
      rcases h with rfl|rfl <;> simp [vocabulary]
    simp only [member_iff, List.mem_filter, use, and_true]
  have a : (members (p.filter keep) hasRole).contains = (members p hasRole).contains := by
    funext id
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, m hasRole (.inl rfl)]
  have u (id : String) : id ∈ keys (p.filter keep) ↔ id ∈ keys p := by
    have sp (vs : List String) : keep (spans,vs) = true := all _ (by simp [vocabulary])
    have cl (vs : List String) : keep (classified,vs) = true := all _ (by simp [vocabulary])
    have md (vs : List String) : keep (modality,vs) = true := all _ (by simp [vocabulary])
    simp only [key_iff, List.mem_filter, a, sp, cl, md, and_true]
  have included (f : Fact) (h : select p f = true) : keep f = true := by
    apply all
    apply Classical.byContradiction
    intro absent
    simp [vocabulary] at absent
    obtain ⟨a,b,c,d,e,f,g,h'⟩ := absent
    simp [select,relevant,a,b,c,d,e,f,g,h'] at h
  rw [sliced, sliced, selectors m u, List.filter_filter]
  congr 1
  funext f
  cases h : select p f <;> simp [h, included]

end Core.KernelSeed
