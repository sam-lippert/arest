import LambdaHost.Core.PaneInteraction
import LambdaHost.Core.Serve

/-!
PaneManager is shared behavior. A target registers its stacks and reports
vetoes from departing entries. The server calculates the next histories and
the activation differences. No path in this value is evidence of read access.
A client still follows each activated path through resource or navigate.
-/
namespace Core.PaneProgram
open PaneInteraction

def visible (h : History) (s : Stack) : Option Entry :=
  match s with
  | .master tab => if tab = h.tab then (h.views s).head? else none
  | _ => (h.views s).head?

def exposure (h : History) (s : Stack) : Option (String × List String) :=
  (visible h s).map fun e => (e.stackID,e.path)

/-- A refresh of an already visible identity and address does not cause a
second activation. The same identity at a new address does change focus. -/
def lifecycle (h k : History) (s : Stack) :=
  if exposure h s = exposure k s then (none,none)
  else (exposure h s,exposure k s)

def activation (h : History) (allow : Allows) (r : Request) :=
  lifecycle h (PaneInteraction.navigate h allow r)

private def a (s : String) := Form.const (.a s)
private def nil := Form.const (.q [])
private def atF (n : Nat) (f : Form) := Form.comp (.sel n) f
private def un (s : String) (x : Form) := Form.comp (.prim s) x
private def bin (s : String) (x y : Form) := un s (.pair x y)
private def eq := bin "eq"
private def has := bin "member"
private def both := bin "and"
private def neg := un "not"
private def either (x y : Form) := neg (both (neg x) (neg y))
private def empty := un "null"
private def filter (p xs : Form) := Form.comp (.filter p) xs
private def map (f xs : Form) := Form.comp (.alpha f) xs
private def rootF (xs : Form) := Form.cond (empty xs) nil (listF [un "theta:last" xs])
private def prepend := bin "apndl"
private def here := Form.prim "id"
private def master (tab : Form) := Form.pair (a "master") tab
private def detail := Form.pair (a "detail") (a "")
private def pop := Form.pair (a "popover") (a "")

/-- ⟨entry, trail, clear⟩. Stack identities are unique within a
well-formed trail. The first occurrence wins even on duplicate input. -/
def pushF : Form :=
  let xs := Form.sel 2
  let numbered := bin "theta:zip" (un "theta:iota" (un "length" xs)) xs
  let hits := map (atF 1 (.sel 2)) (filter (eq (.sel 1) (atF 1 (atF 2 (.sel 2))))
    (bin "distl" (atF 1 (.sel 1)) numbered))
  let older := Form.comp (.cond (empty (.sel 1)) (.sel 2)
    (bin "theta:drop" (.sel 2) (atF 1 (.sel 1)))) (.pair hits xs)
  let base := un "theta:last" xs
  let protectedBase := Form.cond (empty xs) nil (.cond (atF 3 base) (listF [base]) nil)
  prepend (.sel 1) (.cond (atF 3 (.sel 1)) nil (.cond (.sel 3) protectedBase older))

def backF : Form :=
  .cond (.prim "null") nil (.cond (empty (.prim "tl")) here (.prim "tl"))

/-- ⟨active tab, [[key,trail]], op, requested pane, next tab, entry, clear, vetoes⟩.
Keys are ⟨master,tab⟩, ⟨detail,""⟩ or ⟨popover,""⟩. -/
def routeF : Form :=
  let keys := map (.sel 1) (.sel 2)
  let fallback := master (.sel 1)
  let d := Form.cond (has detail keys) detail fallback
  let p := Form.cond (has pop keys) pop d
  .cond (eq (.sel 3) (a "tab")) fallback
    (.cond (eq (.sel 4) (a "popover")) p (.cond (eq (.sel 4) (a "detail")) d fallback))

def higherF : Form :=
  .cond (eq (.sel 1) (a "master")) (listF [detail,pop])
    (.cond (eq (.sel 1) (a "detail")) (listF [pop]) nil)

-- ⟨⟨request,key,higher⟩,⟨stack,entries⟩⟩
private def updateSlot : Form :=
  let request := atF 1 (.sel 1)
  let stack := atF 1 (.sel 2)
  let entries := atF 2 (.sel 2)
  let op := atF 3 request
  let add := Form.comp pushF (listF [atF 6 request, entries, atF 7 request])
  let current := Form.cond (eq op (a "show")) add
    (.cond (eq op (a "back")) (.comp backF entries) entries)
  .pair stack (.cond (eq stack (atF 2 (.sel 1))) current
    (.cond (has stack (atF 3 (.sel 1))) (rootF entries) entries))

/-- Visible tops, including the tab in a master key. -/
def activeF : Form :=
  let key := atF 1 (.sel 2)
  let present := neg (empty (atF 2 (.sel 2)))
  let visible := either (neg (eq (atF 1 key) (a "master"))) (eq key (master (.sel 1)))
  map (.pair key (atF 1 (atF 2 (.sel 2)))) (filter (both present visible) (.prim "distl"))

private def nextF : Form :=
  -- ⟨request,key,higher⟩
  let req := fun i => atF i (.sel 1)
  let stacks := req 2
  let tab := eq (req 3) (a "tab")
  let same := Form.pair (req 1) stacks
  let next := Form.pair (.cond tab (req 5) (req 1))
    (map updateSlot (bin "distl" here stacks))
  let keys := map (.sel 1) stacks
  let affected := prepend (.sel 2) (.sel 3)
  -- Vetoes identify the complete current entry. A departed view or
  -- a hidden tab cannot block an unrelated request.
  let veto := both (has (atF 1 (.sel 2)) (atF 1 (.sel 1))) (has (.sel 2) (atF 2 (.sel 1)))
  let denied := neg (empty (filter veto (bin "distl" (.pair affected (req 8)) (.comp activeF same))))
  let target := filter (eq (.sel 1) (atF 1 (.sel 2))) (bin "distl" (.sel 2) stacks)
  let entries := atF 2 (atF 2 (atF 1 target))
  let allowed := Form.cond tab (both (has (master (req 5)) keys) (neg (eq (req 5) (req 1))))
    (.cond (eq (req 3) (a "back")) (bin "gt" (un "length" entries) (.const (.n 1)))
      (eq (req 3) (a "show")))
  let stopped := Form.pair (a "unchanged") same
  .cond (has (.sel 2) keys)
    (.cond allowed (.cond denied (.pair (a "vetoed") same) (.pair (a "accepted") next)) stopped) stopped

def stepF : Form :=
  let state := Form.pair (.sel 1) (.sel 2)
  let routed := Form.comp (listF [.sel 1,.sel 2,.comp higherF (.sel 2)]) (.pair here routeF)
  let result := Form.comp nextF routed
  -- ⟨old state, outcome⟩ → ⟨outcome, old tops, next tops⟩
  let before := Form.comp activeF (.sel 1)
  let after := Form.comp activeF (atF 2 (.sel 2))
  let diff := fun x y => Form.comp Serve.diffF (.pair x y)
  .comp (listF [atF 1 (.sel 1),atF 1 (atF 2 (.sel 1)),atF 2 (atF 2 (.sel 1)),
    diff (.sel 2) (.sel 3),diff (.sel 3) (.sel 2)])
    (.comp (listF [.sel 2,before,after]) (.pair state result))

def verb : Form := .comp stepF (.sel 3)

structure Correct : Prop where
  interaction : PaneInteraction.Correct
  stable : ∀ h k s, exposure h s = exposure k s → lifecycle h k s = (none,none)
  veto : ∀ h allow r, permits h allow r = false → ∀ s, activation h allow r s = (none,none)
  hidden : ∀ h tab, tab ≠ h.tab → visible h (.master tab) = none
  switch : ∀ h allow n, permits h allow (.selectTab n) = true → n ≠ h.tab →
    activation h allow (.selectTab n) (.master n) = (none,exposure (PaneInteraction.navigate h allow (.selectTab n)) (.master n))
  back : ∀ a b xs, evF backF (.q (a :: b :: xs)) = some (.q (b :: xs))
  base : ∀ x, evF backF (.q [x]) = some (.q [x])
  emptyBack : evF backF (.q []) = some (.q [])

theorem correct : Correct where
  interaction := PaneInteraction.correct
  stable := by intros; simp [lifecycle, *]
  veto := by intros; simp [activation, PaneInteraction.navigate, lifecycle, *]
  hidden := by intros; simp [visible, *]
  switch := by
    intro h allow n consent ne
    have old : exposure h (.master n) = none := by simp [exposure,visible,ne]
    unfold activation lifecycle
    rw [old]
    split <;> simp_all
  back := fun _ _ _ => rfl
  base := fun _ => rfl
  emptyBack := rfl

end Core.PaneProgram
