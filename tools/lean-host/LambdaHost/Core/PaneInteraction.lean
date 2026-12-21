import Std

/-!
Default navigation of a MonoView grid cell, after resolving its links.
The two event subscriptions, the target pane and the answers to
ShouldNavigate are inputs. A handler may request another action separately.
This model describes the ordinary stack with the current entry first,
one master per tab and shared detail and popover stacks. It takes the
effective output pane after the single-pane fallback has been resolved.
-/
namespace Core.PaneInteraction

inductive Pane where | master | detail | popover

inductive Stack where | master (tab : Nat) | detail | popover
  deriving DecidableEq

structure Entry where
  stackID : String
  path : List String
  forceRoot : Bool

abbrev Trail := List Entry

structure History where
  tab : Nat
  views : Stack → Trail

inductive Request where
  | forward (pane : Pane) (view : Entry) (clear : Bool)
  | back (pane : Pane)
  | selectTab (tab : Nat)

inductive Part where | cell | accessory

structure Action where
  handled : Bool
  link : Option Request

inductive Style where | neither | indicatorOnly | highlightOnly | both

def indicator : Style → Bool
  | .indicatorOnly | .both => true
  | _ => false

def highlight : Style → Bool
  | .highlightOnly | .both => true
  | _ => false

structure Cell where
  main : Action
  accessory : Action
  style : Style
  current : Bool
  hovered : Bool

def raised (c : Cell) : Part → Action
  | .cell => c.main
  | .accessory => c.accessory

def consult (c : Cell) (p : Part) : Option Request :=
  let a := raised c p
  if a.handled then none else a.link

def locate (tab : Nat) : Pane → Stack
  | .master => .master tab
  | .detail => .detail
  | .popover => .popover

def target (h : History) : Request → Stack
  | .forward p .. | .back p => locate h.tab p
  | .selectTab _ => .master h.tab

def above : Stack → List Stack
  | .master _ => [.detail, .popover]
  | .detail => [.popover]
  | .popover => []

def affected (h : History) (r : Request) := target h r :: above (target h r)

/-- Only the current entries of the departing panes can veto the request. -/
abbrev Allows := Stack → Entry → Request → Bool

def permits (h : History) (allow : Allows) (r : Request) : Bool :=
  (affected h r).all fun s =>
    match (h.views s).head? with
    | some e => allow s e r
    | none => true

def root (xs : Trail) : Trail := xs.getLast?.toList

/-- A matching stack identity keeps its place. Discard the entries
above it and replace its contents. A fresh identity extends the trail. -/
def push (e : Entry) (xs : Trail) : Trail :=
  match xs.dropWhile (fun x => x.stackID != e.stackID) with
  | [] => e :: xs
  | _ :: older => e :: older

def place (xs : Trail) (e : Entry) (clear : Bool) : Trail :=
  if e.forceRoot then [e]
  else if clear then
    match xs.getLast? with
    | some base => if base.forceRoot then [e, base] else [e]
    | none => [e]
  else push e xs

def revise (xs : Trail) : Request → Trail
  | .forward _ view clear => place xs view clear
  | .back _ => xs.tail
  | .selectTab _ => xs

def possible (h : History) : Request → Bool
  | .forward .. => true
  | .back p => !(h.views (locate h.tab p)).tail.isEmpty
  | .selectTab n => n != h.tab

def applyRequest (h : History) (r : Request) : History where
  tab := match r with | .selectTab n => n | _ => h.tab
  views s := if s = target h r then revise (h.views s) r
    else if s ∈ above (target h r) then root (h.views s)
    else h.views s

def navigate (h : History) (allow : Allows) (r : Request) : History :=
  if possible h r && permits h allow r then applyRequest h r else h

def select (h : History) (allow : Allows) (c : Cell) (p : Part) : History :=
  (consult c p).elim h (navigate h allow)

private theorem skipOther (e : Entry) (newer older : Trail)
    (fresh : ∀ x ∈ newer, x.stackID ≠ e.stackID) :
    (newer ++ older).dropWhile (fun x => x.stackID != e.stackID) =
      older.dropWhile (fun x => x.stackID != e.stackID) := by
  induction newer with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forall_mem_cons] at fresh
    simp [fresh.1, ih fresh.2]

private theorem allAgree (h : History) (allow : Allows) (r : Request) :
    permits h allow r = true ↔
      ∀ s ∈ affected h r, ∀ e, (h.views s).head? = some e → allow s e r = true := by
  rw [permits, List.all_eq_true]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  cases (h.views s).head? <;> simp

structure Correct : Prop where
  style : ∀ s, (indicator s = true ↔ s = .indicatorOnly ∨ s = .both) ∧
    (highlight s = true ↔ s = .highlightOnly ∨ s = .both)
  main : ∀ c r, consult c .cell = some r ↔ c.main.handled = false ∧ c.main.link = some r
  accessory : ∀ c r, consult c .accessory = some r ↔
    c.accessory.handled = false ∧ c.accessory.link = some r
  appearance : ∀ h allow c p style current hovered,
    select h allow { c with style, current, hovered } p = select h allow c p
  handled : ∀ h allow c p, (raised c p).handled = true → select h allow c p = h
  unbound : ∀ h allow c p, (raised c p).link = none → select h allow c p = h
  consent : ∀ h allow r, permits h allow r = true ↔
    ∀ s ∈ affected h r, ∀ e, (h.views s).head? = some e → allow s e r = true
  veto : ∀ h allow c p r s e, consult c p = some r → s ∈ affected h r →
    (h.views s).head? = some e → allow s e r = false → select h allow c p = h
  fresh : ∀ e xs, (∀ x ∈ xs, x.stackID ≠ e.stackID) → push e xs = e :: xs
  replace : ∀ e old newer older, old.stackID = e.stackID →
    (∀ x ∈ newer, x.stackID ≠ e.stackID) → push e (newer ++ old :: older) = e :: older
  protectedRoot : ∀ e base xs, e.forceRoot = false → base.forceRoot = true →
    place (xs ++ [base]) e true = [e, base]
  forceRoot : ∀ e xs clear, e.forceRoot = true → place xs e clear = [e]
  forward : ∀ h allow c part p e clear, consult c part = some (.forward p e clear) →
    permits h allow (.forward p e clear) = true →
    ((select h allow c part).views (locate h.tab p)).head? = some e
  back : ∀ h allow p current prev older, h.views (locate h.tab p) = current :: prev :: older →
    permits h allow (.back p) = true →
    (navigate h allow (.back p)).views (locate h.tab p) = prev :: older
  atRoot : ∀ h allow p, (h.views (locate h.tab p)).tail = [] → navigate h allow (.back p) = h
  dismiss : ∀ h allow r s, possible h r = true → permits h allow r = true →
    s ∈ above (target h r) → (navigate h allow r).views s = root (h.views s)
  untouched : ∀ h allow r s, s ∉ affected h r → (navigate h allow r).views s = h.views s
  tabs : ∀ h allow n, permits h allow (.selectTab n) = true →
    (navigate h allow (.selectTab n)).tab = n ∧
    ∀ t, (navigate h allow (.selectTab n)).views (.master t) = h.views (.master t)

theorem correct : Correct := by
  constructor
  · intro s; cases s <;> simp [indicator, highlight]
  · intro c r; cases hm : c.main.handled <;> simp [consult, raised, hm]
  · intro c r; cases ha : c.accessory.handled <;> simp [consult, raised, ha]
  · intro h allow c p style current hovered; cases p <;> rfl
  · intro h allow c p hh; simp [select, consult, hh]
  · intro h allow c p hu; simp [select, consult, hu]
  · exact allAgree
  · intro h allow c p r s e hr hs he no
    have veto : permits h allow r ≠ true := fun ok => by
      have yes := (allAgree h allow r).mp ok s hs e he
      simp [no] at yes
    simp [select, hr, navigate, veto]
  · intro e xs fresh
    have skip := skipOther e xs [] fresh
    simp at skip
    simp [push, skip]
  · intro e old newer older matchID fresh
    unfold push
    rw [skipOther e newer (old :: older) fresh]
    simp [List.dropWhile, matchID]
  · intro e base xs he hb; simp [place, he, hb]
  · intro e xs clear he; simp [place, he]
  · intro h allow c part p e clear hr ok
    simp [select, hr, navigate, possible, ok, applyRequest, target, revise]
    unfold place push
    repeat' first | rfl | split
  · intro h allow p current prev older atTop ok
    simp [navigate, possible, atTop, ok, applyRequest, target, revise]
  · intro h allow p last; simp [navigate, possible, last]
  · intro h allow r s yes ok hs
    have ne : s ≠ target h r := by
      intro eq
      rw [eq] at hs
      have irreflexive : ∀ k : Stack, k ∉ above k := by
        intro k
        cases k <;> simp [above]
      exact irreflexive _ hs
    simp [navigate, yes, ok, applyRequest, ne, hs]
  · intro h allow r s hs
    simp [affected] at hs
    unfold navigate
    split <;> simp [applyRequest, hs]
  · intro h allow n ok
    by_cases eq : n = h.tab
    · simp [navigate, possible, eq]
    · simp [navigate, possible, eq, ok, applyRequest, target, revise, above]

end Core.PaneInteraction
