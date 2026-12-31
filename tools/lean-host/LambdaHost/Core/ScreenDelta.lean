import LambdaHost.Core.CrudProof
import LambdaHost.Core.FrameLayout
import LambdaHost.Core.GuardImpact
import LambdaHost.Core.NavMap
import LambdaHost.Core.NavGrant

/-!
Apply updates to a pane before placement. The target order is explicit.
Omitted controls disappear, existing controls can move, and only new or
changed controls require a body. Every comparison includes the complete
member sequence, including command addresses and their old-value witnesses.

An invalidation first selects the projections whose reads may have changed.
It compares the caller's visible answers only. A missing change set always
requires a fresh read. The registered store must cover the actual changes,
including the changes that constraints and machine steps have produced.
-/
namespace Core.ScreenDelta
open Serve Serve.Frames

/-- A key is local to its pane and complete resource address. A field's
binding includes SubmitGroup and SubmitKey. Equal captions need not have
equal bindings. The ordinal distinguishes repeated occurrences. -/
structure Key where
  pane : String
  path : List String
  binding : List String
  ordinal : Nat
  deriving DecidableEq

abbrev Screen := List (Key × Row)
abbrev Edit := Key × Option Row

def same (x y : Row) : Bool := x.1 == y.1 && Obj.beq x.2 y.2

theorem same_iff (x y : Row) : same x y = true ↔ x = y := by
  simp [same, DS.beq_iff, Prod.ext_iff]

def edit (prior : Screen) (control : Key × Row) : Edit :=
  let old := prior.lookup control.1
  (control.1, if old.any (same control.2) then none else some control.2)

def delta (prior target : Screen) : List Edit := target.map (edit prior)

def restore (prior : Screen) (e : Edit) : Option (Key × Row) :=
  (e.2.orElse fun _ => prior.lookup e.1).map fun body => (e.1,body)

def applyEdits (prior : Screen) (es : List Edit) : Option Screen :=
  es.mapM (restore prior)

theorem reused (prior : Screen) (control : Key × Row) :
    (edit prior control).2 = none ↔ prior.lookup control.1 = some control.2 := by
  cases hit : prior.lookup control.1 with
  | none => simp [edit, hit]
  | some r =>
    by_cases h : control.2 = r
    · simp [edit, hit, ← h, same_iff]
    · have neq := Bool.eq_false_iff.mpr (mt (same_iff _ _).mp h)
      simp [edit, hit, neq, Ne.symm h]

theorem restored (prior : Screen) (control : Key × Row) :
    restore prior (edit prior control) = some control := by
  rcases control with ⟨k,r⟩
  cases hit : prior.lookup k with
  | none => simp [edit, restore, hit]
  | some s =>
    by_cases h : r = s
    · subst s; simp [edit, restore, hit, same_iff]
    · have neq : same r s = false := Bool.eq_false_iff.mpr (mt (same_iff _ _).mp h)
      simp [edit, restore, hit, neq]

theorem reconstruct (prior target : Screen) :
    applyEdits prior (delta prior target) = some target := by
  induction target with
  | nil => rfl
  | cons x xs ih =>
    unfold applyEdits delta at ih ⊢
    rw [List.map_cons, List.mapM_cons, restored, ih]
    rfl

/-- Changing positions also changes the layout of reusable rows. Place
the reconstructed rows in the target order with the actual emitted form. -/
def placeEdits (p : Layout.Profile) (w : Nat) (prior : Screen) (es : List Edit) := do
  let screen ← applyEdits prior es
  ((screen.map Prod.snd).zipIdx).mapM fun (r,j) => evF (placeRow p) (packed w j r)

def PlacedCorrect : Prop :=
  ∀ (p : Layout.Profile) (w : Nat) (prior target : Screen), p.pitch 0 * target.length < 2^63 →
    placeEdits p w prior (delta prior target) =
      some ((Layout.flow p w (fun _ => 0) 0 (target.map Prod.snd)).map wire)

theorem placed : PlacedCorrect := by
  intro p w prior target bound
  simp only [placeEdits, reconstruct]
  simpa using Frames.rows p w 0 (target.map Prod.snd) (by simpa using bound)

/-! ### Reads of the navigation map -/

abbrev Population := List Fact

/-- Agreeing on the reads selected in the previous population must suffice.
This includes an absent row whose insertion would change a decision. -/
structure Projection (α : Type) where
  view : Population → α
  reads : Population → Fact → Prop
  stable : ∀ P Q, (∀ f, reads P f → (f ∈ P ↔ f ∈ Q)) → view P = view Q

variable {α β : Type}

/-- Only the branch selected by the first result was read. If the branch
changes, the first projection necessarily invalidates the composite. -/
def thenRead (a : Projection α) (b : α → Projection β) : Projection β where
  view P := (b (a.view P)).view P
  reads P f := a.reads P f ∨ (b (a.view P)).reads P f
  stable P Q h := by
    rw [← a.stable P Q (fun f hf => h f (.inl hf))]
    exact (b (a.view P)).stable P Q (fun f hf => h f (.inr hf))

def authorized (access : Projection Bool) (content : Projection α) : Projection (Option α) :=
  thenRead access fun showIt =>
    if showIt then ⟨fun P => some (content.view P), content.reads,
      fun P Q h => congrArg some (content.stable P Q h)⟩
    else ⟨fun _ => none, fun _ _ => False, fun _ _ _ => rfl⟩

theorem visible (a : Projection Bool) (v : Projection α) (P : Population) :
    (authorized a v).view P = if a.view P then some (v.view P) else none := by
  cases e : a.view P <;> simp [authorized, thenRead, e]

/-- Subject reads are the membership answers from the generated app:roles
probe. Different enumeration orders impose no further dependencies. -/
def subject (id : String) (ks : List String) (o : Obj) : Projection Prop where
  view P := o ∈ Resource.Subject.replies P id ks
  reads _ f := f.1 ∈ ks ∧ f.2.head? = some id
  stable P Q h := propext (Resource.Subject.local_replies P Q id ks
    (fun f hk hi => h f ⟨hk,hi⟩) o)

/-- Attachments may change, an attached guard may acquire or lose any
reference, or a witness may change at any player of the event. -/
def guardRead (tr : String) (event : Fact) (P : Population) (f : Fact) : Prop :=
  (∃ g, f = (Guard.attaches, [g,tr])) ∨
  ∃ g, (Guard.attaches, [g,tr]) ∈ P ∧
    ((∃ k, f = (Guard.references, [g,k])) ∨
      ((Guard.references, [g,f.1]) ∈ P ∧ f.1 ≠ event.1 ∧ ∃ x ∈ event.2, f.2.head? = some x))

def guard (tr : String) (event : Fact) : Projection Bool where
  view P := Guard.permits P tr event
  reads := guardRead tr event
  stable P Q h := by
    have fixed (f : Fact) (hr : guardRead tr event P f) (hc : Guard.Changed Q P f) : False := by
      rcases hc with ⟨hq,hp⟩ | ⟨hp,hq⟩
      · exact hp ((h f hr).mpr hq)
      · exact hq ((h f hr).mp hp)
    apply Classical.byContradiction
    intro ne
    rcases Guard.impact (Ne.symm ne) with (⟨g,hg⟩ | ⟨g,hg,k,hk⟩) | ⟨g,hg,w,hw,r⟩
    · exact fixed _ (.inl ⟨g,rfl⟩) hg
    · exact fixed _ (.inr ⟨g,hg,.inl ⟨k,rfl⟩⟩) hk
    · exact fixed w (.inr ⟨g,hg,.inr r⟩) hw

/-- Another user's grant, a role's or an organization's can reserve a field against inherited access.
Include all such grants under the requested aliases, plus public grants.
Activation, authentication and inherited rights remain separate reads. -/
def permission (requests : List NavPolicy.Request) (caller op k : String)
    (fallback : Projection Prop) : Projection Prop where
  view P := NavPolicy.projected requests P caller op k (fallback.view P)
  reads P f := fallback.reads P f ∨ ∃ r, (r,k,op) ∈ requests ∧
    ((∃ u, f = (NavPolicy.grants,[u,op,r]) ∨ f = (NavPolicy.roleGrant,[u,op,r]) ∨
      f = (NavPolicy.organizationGrant,[u,op,r])) ∨ f = (NavPolicy.publicGrant,[r,op]))
  stable P Q h := by
    have named (r : String) (hr : (r,k,op) ∈ requests) (u : String) :=
      h _ (.inr ⟨r,hr,.inl ⟨u,.inl rfl⟩⟩)
    have role (r : String) (hr : (r,k,op) ∈ requests) (u : String) :=
      h _ (.inr ⟨r,hr,.inl ⟨u,.inr (.inl rfl)⟩⟩)
    have organization (r : String) (hr : (r,k,op) ∈ requests) (u : String) :=
      h _ (.inr ⟨r,hr,.inl ⟨u,.inr (.inr rfl)⟩⟩)
    have general (r : String) (hr : (r,k,op) ∈ requests) := h _ (.inr ⟨r,hr,.inr rfl⟩)
    apply propext
    unfold NavPolicy.projected
    rw [fallback.stable P Q (fun f hf => h f (.inl hf))]
    refine or_congr (exists_congr fun r => and_congr_right fun hr => ?_)
      (and_congr_right fun _ => not_congr (exists_congr fun r => and_congr_right fun hr => ?_))
    · exact or_congr (named r hr caller) (general r hr)
    · exact or_congr (exists_congr (named r hr))
        (or_congr (exists_congr (role r hr)) (exists_congr (organization r hr)))

/-! ### Reusing a cached answer -/

/-- A reported change set may overestimate the affected facts. No set
means an unknown writer or lost continuity and always forces a read. -/
def Covered (P Q : Population) (changes : Option (List Fact)) : Prop :=
  ∀ fs, changes = some fs → ∀ f, Guard.Changed P Q f → f ∈ fs

def revisit (a : Projection α) (P : Population) : Option (List Fact) → Prop
  | none => True
  | some fs => ∃ f ∈ fs, a.reads P f

theorem disjoint (a : Projection α) (P Q : Population) (changes : Option (List Fact))
    (covers : Covered P Q changes) (skip : ¬ revisit a P changes) : a.view P = a.view Q := by
  cases changes with
  | none => exact False.elim (skip trivial)
  | some fs =>
    apply a.stable P Q
    intro f hf
    have unchanged : ¬ Guard.Changed P Q f := fun h => skip ⟨f, covers fs rfl f h, hf⟩
    exact ⟨fun hp => Classical.byContradiction fun hn => unchanged (.inl ⟨hp, hn⟩),
      fun hq => Classical.byContradiction fun hn => unchanged (.inr ⟨hq, hn⟩)⟩

def refresh (a : Projection α) (P Q : Population) (changes : Option (List Fact))
    [Decidable (revisit a P changes)] :=
  if revisit a P changes then a.view Q else a.view P

theorem refresh_eq (a : Projection α) (P Q : Population) (changes : Option (List Fact))
    [Decidable (revisit a P changes)] (covers : Covered P Q changes) :
    refresh a P Q changes = a.view Q := by
  unfold refresh
  split
  · rfl
  · exact disjoint a P Q changes covers ‹_›

def ExactInvalidation : Prop :=
  ∀ {α : Type} [DecidableEq α] (a : Projection Bool) (v : Projection α) (P Q : Population)
    (changes : Option (List Fact)) [Decidable (revisit (authorized a v) P changes)],
    Covered P Q changes →
    let before := (authorized a v).view P
    let after := refresh (authorized a v) P Q changes
    CrudProof.invalidate before after = true ↔
      a.view P ≠ a.view Q ∨ (a.view P = true ∧ v.view P ≠ v.view Q)

theorem exactInvalidation : ExactInvalidation := by
  intro α _ a v P Q changes _ covers
  dsimp only
  rw [refresh_eq _ _ _ _ covers, visible, visible]
  cases hp : a.view P <;> cases hq : a.view Q <;> simp [CrudProof.invalidate]

structure Correct : Prop where
  exactReuse : ∀ prior control, (edit prior control).2 = none ↔ prior.lookup control.1 = some control.2
  reconstruction : ∀ prior target, applyEdits prior (delta prior target) = some target
  layout : PlacedCorrect
  subjects : ∀ id ks o P, (subject id ks o).view P ↔
    ∃ f ∈ P, f.1 ∈ ks ∧ f.2.head? = some id ∧ f.obj = o
  guarded : ∀ tr event P, (guard tr event).view P = Guard.permits P tr event
  grants : ∀ names aliases op ts caller k fallback P, k ∈ ts →
    ((permission (NavPolicy.wanted names aliases op ts) caller op k fallback).view P ↔
      NavPolicy.full names aliases P caller op k (fallback.view P))
  composed : ∀ {α β : Type} (a : Projection α) (b : α → Projection β) P Q changes,
    Covered P Q changes → ¬ revisit (thenRead a b) P changes →
    (b (a.view P)).view P = (b (a.view Q)).view Q
  invalidation : ExactInvalidation

theorem correct : Correct where
  exactReuse := reused
  reconstruction := reconstruct
  layout := placed
  subjects id ks o P := Resource.Subject.reply_iff P id ks o
  guarded _ _ _ := rfl
  grants names aliases op ts caller k fallback P :=
    NavPolicy.projected_iff names aliases op ts P caller k (fallback.view P)
  composed a b := disjoint (thenRead a b)
  invalidation := exactInvalidation

end Core.ScreenDelta
