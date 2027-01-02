import LambdaHost.Core.ChangeApp
import LambdaHost.Core.DriverSteps

/-! # What an app's changes are followed by, beside its rules

The compile writes two kinds of definition of its own: that a row kept under a type makes its instance one of that type
and of those above it, and that an instance that has passed a Transition stands in the Status that it was moved to. What
each answers of the facts asked of it is said here, and proved of the form as the mu runs it. -/
namespace Core.Change
open Reach (op bin each)
open Join (JRule Leg Arg)

/-- A row kept of an instance, from the facts that it is of a type. -/
def memberQ (ik kept t : String) : JRule :=
  { head := kept, out := [.var 0, .var 1], legs := [⟨ik, [.var 0, .val t], false⟩, ⟨kept, [.var 0, .var 1], false⟩] }
/-- The facts that an instance is of a type t, where a row of it is kept under one of ks. -/
def memberF (E : Setting) (ik kept t : String) (ks : List String) : Form :=
  op "dedup" (each (Core.listF [.const (.a ik), .sel 2, .const (.a t)])
    (.comp (.filter (bin "member" (.sel 3) (.const (.q (ks.map .a))))) (joinF E (memberQ ik kept t))))

/-- The Status that an instance stands in, where it has passed a Transition and stands in no other. -/
def stoodQ (cur passed : String) : JRule :=
  { head := cur, out := [.var 0, .var 1], legs := [⟨cur, [.var 0, .var 1], false⟩, ⟨passed, [.var 0, .var 2], false⟩,
      ⟨cur, [.var 0, .var 3], true⟩] }
def stoodF (E : Setting) (cur passed : String) : Form := op "dedup" (joinF E (stoodQ cur passed))

/-- A leg whose first variable is the only one known is read at it. -/
theorem roleOf_first (E : Setting) {l : Leg} {B : List Nat}
    (h : (l.args.zipIdx.filterMap fun x => match x.1 with | .var v => if B.contains v then some x.2 else none | _ => none) = [0])
    (h' : (l.args.zipIdx.filterMap fun x => match x.1 with | .val _ => some x.2 | _ => none) = []) : roleOf E B l = some 0 := by
  unfold roleOf
  have first : ∀ (p : Nat → Bool) (a b : List Nat), a = [0] → b = [] → (((a ++ b).find? p).orElse fun _ => (a ++ b).head?) = some 0 := by
    rintro p _ _ rfl rfl
    cases c : p 0 <;> simp [List.find?, c]
  exact first _ _ _ h h'

section
variable {J : Reach.Calc} (hJ : Reach.Steady J) {asks : List (String × Option Nat)} {X : Obj} {P : List Fact}
  {read : String → Option Nat → List String → List Fact} {E : Setting} (h : Reader J asks X P read) (hL : Lits E P)
include h hL

theorem mem_member {ik kept t : String} {N : List Fact} {f : Fact} : f ∈ joinAt E read N (memberQ ik kept t) ↔
    ∃ i k, f = (kept, [i, k]) ∧ (ik, [i, t]) ∈ N ∧ (kept, [i, k]) ∈ P := by
  rw [mem_joinAt h hL]
  constructor
  · intro hf
    obtain ⟨σ, h1, h2, _, _, e⟩ := deriveFrom_sound (l := ⟨ik, [.var 0, .val t], false⟩) (said := [⟨kept, [.var 0, .var 1], false⟩]) (denied := []) rfl
      (by simp) (by simp) hf
    exact ⟨σ 0, σ 1, e, h1, h2 _ List.mem_cons_self⟩
  · rintro ⟨i, k, rfl, h1, h2⟩
    exact deriveFrom_complete (l := ⟨ik, [.var 0, .val t], false⟩) (said := [⟨kept, [.var 0, .var 1], false⟩]) (denied := [])
      (q := memberQ ik kept t) (σ := fun n => if n = 0 then i else k)
      ⟨rfl, by simp, by simp, by simp [Join.Safe, Join.vars, memberQ]⟩ h1 (by simpa [Join.ev] using h2) (by simp) (by simp [memberQ])

theorem mem_stood {cur passed : String} {N : List Fact} {f : Fact} : f ∈ joinAt E read N (stoodQ cur passed) ↔
    ∃ i s, f = (cur, [i, s]) ∧ f ∈ N ∧ (∃ t, (passed, [i, t]) ∈ P) ∧ ∀ s', (cur, [i, s']) ∉ P := by
  rw [mem_joinAt h hL]
  constructor
  · intro hf
    obtain ⟨σ, h1, h2, h3, _, e⟩ := deriveFrom_sound (l := ⟨cur, [.var 0, .var 1], false⟩) (said := [⟨passed, [.var 0, .var 2], false⟩])
      (denied := [⟨cur, [.var 0, .var 3], true⟩]) rfl (by simp) (by simp) hf
    refine ⟨σ 0, σ 1, e, by rw [e]; exact h1, ⟨σ 2, h2 _ List.mem_cons_self⟩, fun s' => ?_⟩
    have := h3 _ List.mem_cons_self (fun n => if n = 3 then s' else σ n) (by
      intro l hl i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [Join.vars] at hi <;> rcases hi with rfl | rfl <;> rfl)
    simpa [Join.ev] using this
  · rintro ⟨i, s, rfl, h1, ⟨t, h2⟩, h3⟩
    exact deriveFrom_complete (l := ⟨cur, [.var 0, .var 1], false⟩) (said := [⟨passed, [.var 0, .var 2], false⟩])
      (denied := [⟨cur, [.var 0, .var 3], true⟩]) (q := stoodQ cur passed) (σ := fun n => if n = 0 then i else if n = 1 then s else t)
      ⟨rfl, by simp, by simp, by simp [Join.Safe, Join.vars, stoodQ]⟩ (by simpa [Join.ev] using h1) (by simpa [Join.ev] using h2)
      (by
        intro l hl τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        have : τ 0 = i := hτ _ List.mem_cons_self 0 (by simp [Join.vars])
        simpa [Join.ev, this] using h3 (τ 3)) (by simp [stoodQ])


omit h hL in
include hJ in
/-- What a filter keeps, where its test answers of each. -/
theorem filter_run {α : Type} {f : Form} (hu : f.usesDedup = false) {enc : α → Obj} (q : α → Bool) {g : Form} {x : Obj} {xs : List α}
    (hg : J.R g x (.q (xs.map enc))) (ht : ∀ a ∈ xs, evF f (enc a) = some (tv (q a))) : J.R (.comp (.filter f) g) x (.q ((xs.filter q).map enc)) :=
  .comp hJ hg (.pure hJ (by simpa [Form.usesDedup] using hu) (filter_enc q ht))

/-- What is answered of the facts N that an instance is of t. -/
def memberOf (E : Setting) (read : String → Option Nat → List String → List Fact) (ik kept t : String) (ks : List String) (N : List Fact) : List Fact :=
  ddS (((joinAt E read N (memberQ ik kept t)).filter fun f => ks.contains (f.2.getD 1 "")).map fun f => (ik, [f.2.getD 0 "", t]))

include hJ in
theorem member_run {ik kept t : String} {ks : List String} {N : List Fact} (hasks : (kept, some 1) ∈ asks) (nl : E.lits.contains kept = false)
    (few : FewOf E read N (memberQ ik kept t)) (small : (joinAt E read N (memberQ ik kept t)).length < 2 ^ 62) :
    J.R (memberF E ik kept t ks) (.q [popObj N, X]) (popObj (memberOf E read ik kept t ks N)) := by
  have run := joinF_run (E := E) hJ h (q := memberQ ik kept t) (by
    intro a ha
    simp only [joinAsks, memberQ, legsAsk, nl, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    have : roleOf E (JoinForm.nextB [] ⟨ik, [.var 0, .val t], false⟩) ⟨kept, [.var 0, .var 1], false⟩ = some 0 := roleOf_first E rfl rfl
    rw [this]; exact hasks) few
  have shape : ∀ f ∈ joinAt E read N (memberQ ik kept t), ∃ i k, f = (kept, [i, k]) := fun f hf => by
    obtain ⟨i, k, e, _⟩ := (mem_member h hL).mp hf; exact ⟨i, k, e⟩
  have kept' := filter_run hJ (f := bin "member" (.sel 3) (.const (.q (ks.map .a)))) rfl (enc := Fact.obj) (fun f : Fact => ks.contains (f.2.getD 1 "")) run (by
    intro f hf
    obtain ⟨i, k, rfl⟩ := shape f hf
    show (prim "member" (.q [.a k, .q (ks.map .a)])) = _
    rw [prim_member, any_beq_atoms, List.contains_eq_mem]; rfl)
  have mapped := Reach.Calc.R.comp hJ kept' (Reach.Calc.R.each hJ (f := Core.listF [.const (.a ik), .sel 2, .const (.a t)]) (enc := Fact.obj) (out := fun f : Fact => Fact.obj (ik, [f.2.getD 0 "", t])) (by
    intro f hf
    obtain ⟨i, k, rfl⟩ := shape f (List.mem_filter.mp hf).1
    exact .pure hJ rfl rfl))
  have := Reach.Calc.R.dedup hJ mapped (by rw [List.length_map]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) small)
  have e : ∀ xs : List Fact, dedupL (xs.map fun f => Fact.obj (ik, [f.2.getD 0 "", t])) = (ddS (xs.map fun f => ((ik, [f.2.getD 0 "", t]) : Fact))).map Fact.obj :=
    fun xs => by rw [← dedupL_emb obj_beq_eq, List.map_map]; rfl
  rw [e] at this
  exact this

/-- What is answered of the facts N that an instance stands in a Status. -/
def stoodOf (E : Setting) (read : String → Option Nat → List String → List Fact) (cur passed : String) (N : List Fact) : List Fact :=
  ddS (joinAt E read N (stoodQ cur passed))

include hJ in
omit hL in
theorem stood_run {cur passed : String} {N : List Fact} (hp : (passed, some 1) ∈ asks) (hc : (cur, some 1) ∈ asks) (np : E.lits.contains passed = false)
    (nc : E.lits.contains cur = false) (few : FewOf E read N (stoodQ cur passed)) (small : (joinAt E read N (stoodQ cur passed)).length < 2 ^ 62) :
    J.R (stoodF E cur passed) (.q [popObj N, X]) (popObj (stoodOf E read cur passed N)) := by
  have run := joinF_run (E := E) hJ h (q := stoodQ cur passed) (by
    intro a ha
    simp only [joinAsks, stoodQ, legsAsk, np, nc, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at ha
    have r1 : roleOf E (JoinForm.nextB [] ⟨cur, [.var 0, .var 1], false⟩) ⟨passed, [.var 0, .var 2], false⟩ = some 0 := roleOf_first E rfl rfl
    have r2 : roleOf E (JoinForm.nextB (JoinForm.nextB [] ⟨cur, [.var 0, .var 1], false⟩) ⟨passed, [.var 0, .var 2], false⟩) ⟨cur, [.var 0, .var 3], true⟩ = some 0 := roleOf_first E rfl rfl
    rcases ha with rfl | rfl
    · rw [r1]; exact hp
    · rw [r2]; exact hc) few
  have := Reach.Calc.R.dedup hJ run (by rw [List.length_map]; exact small)
  rw [dedupL_emb obj_beq_eq] at this
  exact this

theorem mem_memberOf {ik kept t : String} {ks : List String} {N : List Fact} {x : Fact} : x ∈ memberOf E read ik kept t ks N ↔
    x ∈ N ∧ ∃ i k, x = (ik, [i, t]) ∧ k ∈ ks ∧ (kept, [i, k]) ∈ P := by
  rw [memberOf, mem_ddS]
  constructor
  · intro hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hf, hk⟩ := List.mem_filter.mp hf
    obtain ⟨i, k, rfl, hn, hp⟩ := (mem_member h hL).mp hf
    exact ⟨hn, i, k, rfl, List.contains_iff_mem.mp hk, hp⟩
  · rintro ⟨hn, i, k, rfl, hk, hp⟩
    exact List.mem_map.mpr ⟨(kept, [i, k]), List.mem_filter.mpr ⟨(mem_member h hL).mpr ⟨i, k, rfl, hn, hp⟩, List.contains_iff_mem.mpr hk⟩, rfl⟩

theorem mem_stoodOf {cur passed : String} {N : List Fact} {x : Fact} : x ∈ stoodOf E read cur passed N ↔
    x ∈ N ∧ ∃ i s, x = (cur, [i, s]) ∧ (∃ t, (passed, [i, t]) ∈ P) ∧ ∀ s', (cur, [i, s']) ∉ P := by
  rw [stoodOf, mem_ddS, mem_stood h hL]
  constructor
  · rintro ⟨i, s, e, hn, r⟩; exact ⟨hn, i, s, e, r⟩
  · rintro ⟨hn, i, s, e, r⟩; exact ⟨i, s, e, hn, r⟩

end
end Core.Change
