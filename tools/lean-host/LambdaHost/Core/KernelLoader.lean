import LambdaHost.Core.KernelCompiler
import LambdaHost.Core.KernelSelection
import LambdaHost.Core.KernelReflect

/-!
The executable read starts with a population of facts. Projection,
reading positions, role players and compilation use ordinary FP forms.
The reference implementation is only needed to state the agreement.
-/
namespace Core.KernelLoader
open Mu Algebra

/-- The input contains the self-description and any extensions.
A rejected stage aborts the load. There is no alternate source of rows. -/
def load (fuel : Nat) (p : List Fact) : Option Schema := do
  let rows ← KernelSelection.read p
  let s ← KernelReflect.read? rows
  KernelCompiler.admitRows fuel rows s

theorem exact_read (fuel : Nat) (p : List Fact) :
    load fuel p = KernelCompiler.boot fuel (KernelSeed.slice p) := by
  simp only [load, KernelSelection.read_eq, KernelReflect.read_correct]
  rfl

theorem perm (fuel : Nat) {p q : List Fact} (h : p.Perm q) : load fuel p = load fuel q := by
  rw [exact_read, exact_read, KernelCompiler.boot_perm _ (KernelSeed.slice_perm h)]

theorem sound {fuel : Nat} {p : List Fact} {s : Schema} (h : load fuel p = some s) :
    bootstrap (KernelSeed.slice p) = some s :=
  KernelCompiler.sound ((exact_read fuel p).symm.trans h)

/-- A single fuel suffices for every population with the same embedded
seed. The extensions may vary and the input may be in any order.
Fuel here bounds the evaluator for the generated constraint calls. -/
theorem sufficient : ∃ n, ∀ m ≥ n, ∀ p, (KernelSeed.slice p).Perm seed →
    load m p = some metaSchema := by
  obtain ⟨n, hn⟩ := KernelCompiler.sufficient
  exact ⟨n, fun m hm p hp => (exact_read m p).trans (hn m hm _ hp)⟩

open KernelCompiler in
structure Correct : Prop where
  selection : KernelSelection.Correct
  reflection : KernelReflect.Correct
  library : ∀ reg f, KernelBasis.fits f → ∀ x v, evF f x = some v →
    Den KernelBasis.table reg f.toV x.toV = some v.toV
  checker : ∀ reg P ft ks, (∀ k ∈ ks, Arity P ft k) →
    Den KernelBasis.table reg (call ft ks) (popObj P).toV =
      Den dedupTable reg (call ft ks) (popObj P).toV
  lossless : ∀ {fuel p s}, load fuel p = some s → bootstrap (KernelSeed.slice p) = some s
  stable : ∀ fuel {p q : List Fact}, p.Perm q → load fuel p = load fuel q
  bootstraps : ∃ n, ∀ m ≥ n, ∀ p, (KernelSeed.slice p).Perm seed → load m p = some metaSchema

theorem correct : Correct :=
  ⟨KernelSelection.correct, KernelReflect.correct, KernelBasis.bridge, KernelCompiler.same,
    sound, perm, sufficient⟩

end Core.KernelLoader
