import LambdaHost.Core.Seed
/-
THE ORDER LAMBDA SORTS BY, AND THE TEXT IT KEYS AN OBJECT BY. rmap:msort sorts as the insertion sort does (isort;
Core.Dedup's Den_msort): stably, each member before the members after it that it is le to. rmap:vtext gives each object
a text no other object has (vt; Core.DedupSort's vt_inj). The core's keyed lookup (Core.FP's keyedP) sorts by these and
cuts what is sorted into its runs (runsL), and Core.DedupSort and Core.Keyed prove what the sort and the cut keep.
-/
namespace Core
namespace DS

section sort
variable {β : Type} (le : β → β → Bool)

/-- a inserted before the first member it is le to. -/
def ins (a : β) : List β → List β
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: ins a l

/-- The insertion sort: stable, each member before the members after it that it is le to. -/
def isort : List β → List β
  | [] => []
  | a :: l => ins le a (isort l)

/-- A member put before the first run. -/
def consR (x : β) : List (List β) → List (List β)
  | [] => [[x]]
  | r :: rs => (x :: r) :: rs

/-- The runs of a list: its members in their order, cut where a member is not the same as the next (rmap:runs). -/
def runsL (same : β → β → Bool) : List β → List (List β)
  | [] => []
  | [x] => [[x]]
  | x :: y :: r => if same x y then consR x (runsL same (y :: r)) else [x] :: runsL same (y :: r)

end sort

mutual
/-- The text rmap:vtext gives an object (its doc): a number as n, its digits and ;, a text as s, its length, : and
itself, a sequence as q, its length, : and its members' texts. -/
def vt : Obj → String
  | .a s => "".intercalate ["s", toString (Int.ofNat s.toList.length), ":", s]
  | .n k => "".intercalate ["n", toString (Int.ofNat k), ";"]
  | .q xs => "".intercalate ("q" :: toString (Int.ofNat xs.length) :: ":" :: vts xs)
/-- The members' texts. -/
def vts : List Obj → List String
  | [] => []
  | x :: xs => vt x :: vts xs
end

theorem vts_eq : ∀ xs : List Obj, vts xs = xs.map vt
  | [] => rfl
  | x :: xs => by rw [vts, vts_eq xs]; rfl

end DS
end Core
