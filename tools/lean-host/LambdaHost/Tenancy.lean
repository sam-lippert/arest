/-
The paper's Proposition 4 (Store-relative tenant isolation), and its sub-tenancy: a store is a sequence of cells, a
cell's contents may be an entire store, and a tenant is such a cell. Fetch (↑) and store (↓) resolve only cells of
their store argument, so an address relative to a tenant's store is a path of cell names below it.

Proved: fetching relative to a tenant is fetching inside the tenant's own store; a store at one path leaves every cell
on a path that diverges from it as it was, at any depth, so a write in one tenant leaves its siblings, their
sub-tenants and its parent's other cells unchanged; and what a tenant reads depends on its own store alone. Isolation
is the shape of the state, not a filter: a sibling's cell is not forbidden to a store-relative expression, it is not
among the paths such an expression can form.

A store along a path writes the first cell of each name on it, the one fetch reads, so a store writes the cell a path
denotes and no other. Registered functions with ambient access, external identity and transport are outside, as the
paper says. So is the creation of a cell: a store along a path whose cell is absent leaves the store as it was, so the
model has no step that makes a tenant. Isolation does not need one; a store that made its cell would leave the other
paths' cells as they were in the same way.
-/
namespace Tenancy

/-- A value: an atom, a sequence of values, or a store, a sequence of named cells whose contents are values. -/
inductive Val where
  | atom (s : String)
  | seq (vs : List Val)
  | store (cells : List (String × Val))
deriving Repr

/-- The contents of the first cell of a name. -/
def lookup : List (String × Val) → String → Option Val
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else lookup rest n

/-- ↑ along a path of cell names: the cell a path denotes, where it denotes one. -/
def fetch : Val → List String → Option Val
  | v, [] => some v
  | .store cs, n :: p => (lookup cs n).bind fun v => fetch v p
  | .atom _, _ :: _ => none
  | .seq _, _ :: _ => none

/-- The cells with the first of a name passed through f, the one lookup reads, and every other as it was. -/
def setFirst (f : Val → Val) : List (String × Val) → String → List (String × Val)
  | [], _ => []
  | (k, v) :: rest, n => if k = n then (k, f v) :: rest else (k, v) :: setFirst f rest n

/-- ↓ along a path: the store with the cell a path denotes replaced, every other cell as it was. -/
def update : Val → List String → Val → Val
  | _, [], w => w
  | .store cs, n :: p, w => .store (setFirst (fun v => update v p w) cs n)
  | .atom s, _ :: _, _ => .atom s
  | .seq vs, _ :: _, _ => .seq vs

theorem lookup_setFirst_ne (f : Val → Val) (cs : List (String × Val)) (n m : String) (h : n ≠ m) :
    lookup (setFirst f cs n) m = lookup cs m := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨k, v⟩ := c
    by_cases hk : k = n
    · subst hk
      simp [setFirst, lookup, h]
    · by_cases hm : k = m
      · subst hm
        simp [setFirst, lookup, hk]
      · simp [setFirst, lookup, hk, hm, ih]

theorem lookup_setFirst_eq (f : Val → Val) (cs : List (String × Val)) (n : String) :
    lookup (setFirst f cs n) n = (lookup cs n).map f := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨k, v⟩ := c
    by_cases hk : k = n
    · subst hk; simp [setFirst, lookup]
    · simp [setFirst, lookup, hk, ih]

/-- Relative addressing: the cell a path below a tenant denotes is the cell that path denotes in the tenant's own
store. -/
theorem fetch_relative (root : Val) (t : List String) (rel : List String) :
    fetch root (t ++ rel) = (fetch root t).bind fun D => fetch D rel := by
  induction t generalizing root with
  | nil => simp [fetch]
  | cons n t ih =>
    cases root with
    | atom s => simp [fetch]
    | seq vs => simp [fetch]
    | store cs =>
      simp only [List.cons_append, fetch]
      cases lookup cs n with
      | none => rfl
      | some v => simp [ih]

/-- Two paths diverge when, after a common prefix, they name different cells. -/
def Diverge (p q : List String) : Prop :=
  ∃ c x y p' q', p = c ++ x :: p' ∧ q = c ++ y :: q' ∧ x ≠ y

/-- A store at one path leaves every cell on a diverging path as it was, at any depth. -/
theorem update_diverge (root : Val) (w : Val) (p q : List String) (h : Diverge p q) :
    fetch (update root p w) q = fetch root q := by
  obtain ⟨c, x, y, p', q', rfl, rfl, hxy⟩ := h
  induction c generalizing root with
  | nil =>
    cases root with
    | atom s => simp [update, fetch]
    | seq vs => simp [update, fetch]
    | store cs =>
      have hl := lookup_setFirst_ne (fun v => update v p' w) cs x y hxy
      simp only [List.nil_append, update, fetch, hl]
  | cons n c ih =>
    cases root with
    | atom s => simp [update, fetch]
    | seq vs => simp [update, fetch]
    | store cs =>
      have hl := lookup_setFirst_eq (fun v => update v (c ++ x :: p') w) cs n
      simp only [List.cons_append, update, fetch, hl]
      cases lookup cs n with
      | none => rfl
      | some v => simp [ih v]

/-- Extending a path that diverges from another keeps it diverging from that path. -/
theorem diverge_append {p q : List String} (h : Diverge p q) (r : List String) : Diverge (p ++ r) q := by
  obtain ⟨c, x, y, p', q', rfl, rfl, hxy⟩ := h
  exact ⟨c, x, y, p' ++ r, q', by simp, rfl, hxy⟩

/-- A store at a path that extends p, fetched at p, is the store along the rest of the path in what p denoted. -/
theorem fetch_update_prefix (w : Val) : ∀ (p r : List String) (root : Val),
    fetch (update root (p ++ r) w) p = (fetch root p).map fun D => update D r w
  | [], _, _ => rfl
  | _ :: _, _, .atom _ => rfl
  | _ :: _, _, .seq _ => rfl
  | n :: p, r, .store cs => by
    simp only [List.cons_append, update, fetch]
    rw [lookup_setFirst_eq (fun v => update v (p ++ r) w) cs n]
    cases lookup cs n with
    | none => rfl
    | some v => simp [fetch_update_prefix w p r v]

/-- Proposition 4, writes: a store relative to tenant a leaves every cell of a sibling tenant b as it was, so
nothing b reads changes. -/
theorem sibling_write (root : Val) (w : Val) (a b : String) (hab : a ≠ b) (rel q : List String) :
    fetch (update root (a :: rel) w) (b :: q) = fetch root (b :: q) :=
  update_diverge root w (a :: rel) (b :: q) ⟨[], a, b, rel, q, rfl, rfl, hab⟩

/-- Sub-tenancy: a write in a tenant's sub-tenant leaves the tenant's other sub-tenants, and every cell outside the
tenant, as they were. -/
theorem nested_write (root : Val) (w : Val) (pre : List String) (x y : String) (hxy : x ≠ y) (rel q : List String) :
    fetch (update root (pre ++ x :: rel) w) (pre ++ y :: q) = fetch root (pre ++ y :: q) :=
  update_diverge root w _ _ ⟨pre, x, y, rel, q, rfl, rfl, hxy⟩

/-- Proposition 4, reads: what an expression relative to tenant a reads depends on a's store alone. -/
theorem tenant_read (root root' : Val) (a : String) (h : fetch root [a] = fetch root' [a]) (rel : List String) :
    fetch root (a :: rel) = fetch root' (a :: rel) := by
  have e1 := fetch_relative root [a] rel
  have e2 := fetch_relative root' [a] rel
  simp only [List.singleton_append] at e1 e2
  rw [e1, e2, h]

/-! ### Example -/

def two : Val :=
  .store [("acme", .store [("orders", .atom "3")]), ("globex", .store [("orders", .atom "7")])]

/-- A write to acme's orders leaves globex's orders as they were, and acme reads its own. -/
example : fetch (update two ["acme", "orders"] (.atom "4")) ["globex", "orders"] = fetch two ["globex", "orders"] :=
  sibling_write two (.atom "4") "acme" "globex" (by decide) ["orders"] ["orders"]

end Tenancy
