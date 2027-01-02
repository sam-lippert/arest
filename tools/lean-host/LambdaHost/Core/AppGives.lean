import LambdaHost.Core.AppOrder

/-! # What a compile gives beside rules, and the facts that an app is entered

An instance is entered under a type and those above it by the row kept of it, and stands in the Status that it was moved
to. So what the definitions of these two kinds give again is what is entered now. -/
namespace Core.Change
open Reach (op bin each)
open Join (JRule Leg Arg)

/-- The object types that the filings of an app name. -/
def kindsIn (A : Serve.App) : List String :=
  distinct (A.up.map (·.1) ++ A.fl.flatMap (fun (_, rs) => rs.flatMap (·.2)) ++ A.ms.map (·.ty))
/-- Each type with those below it. -/
def belowIn (A : Serve.App) : Std.HashMap String (List String) :=
  A.up.foldl (init := ({} : Std.HashMap String (List String))) fun m (t, us) => us.foldl (fun m u => m.insert u (t :: m.getD u [])) m

theorem sourceOf_given (A : Serve.App) (w : List (Join.JRule × String)) : (sourceOf A w).given =
    (if A.ik.isEmpty then [] else (kindsIn A).map fun t => (A.ik ++ " " ++ t, memberF (sourceOf A w).setting A.ik A.kept t (t :: (belowIn A).getD t []))) ++
      if A.passed.isEmpty then [] else [(A.cur, stoodF (sourceOf A w).setting A.cur A.passed)] := rfl
theorem sourceOf_apart (A : Serve.App) (w : List (Join.JRule × String)) : (sourceOf A w).apart = A.apart.map fun k => (k, kindsIn A) := rfl

theorem memberF_inj {E : Setting} {ik kept t t' : String} {ks ks' : List String} (h : memberF E ik kept t ks = memberF E ik kept t' ks') : t = t' := by
  simp only [memberF, op, each, Core.listF, Form.comp.injEq, Form.alpha.injEq, Form.pair.injEq, Form.const.injEq, Core.Obj.a.injEq, true_and, and_true] at h
  exact h.1

theorem joinF_shape (E : Setting) (q : JRule) : joinF E q = Reach.nilF ∨ ∃ a b c, joinF E q = .comp (.comp a b) c := by
  unfold joinF; split
  · exact .inl rfl
  · dsimp only; split
    · exact .inl rfl
    · exact .inr ⟨_, _, _, rfl⟩

theorem stood_member {E : Setting} {ik kept t cur passed : String} {ks : List String} : stoodF E cur passed ≠ memberF E ik kept t ks := by
  intro h
  have h : joinF E (stoodQ cur passed) = .comp (.alpha _) _ := (Form.comp.inj h).2
  rcases joinF_shape E (stoodQ cur passed) with e | ⟨a, b, c, e⟩
  · rw [e] at h; exact Form.noConfusion h
  · rw [e] at h; exact Form.noConfusion (Form.comp.inj h).1

/-- The types whose rows make an instance one of t: t and those below it. -/
def under' (A : Serve.App) (t : String) : List String := t :: (belowIn A).getD t []

section
variable (A : Serve.App) (w : List (JRule × String))

open Classical in
/-- What the definitions beside the rules answer, of a state and of the facts asked: E is how the joins are made and read how
the state is read. -/
noncomputable def givesOf (read : St → String → Option Nat → List String → List Fact) (S : St) (f : Form) (N : List Fact) : List Fact :=
  let E := (sourceOf A w).setting
  if f = stoodF E A.cur A.passed then stoodOf E (read S) A.cur A.passed N
  else if h : ∃ t, f = memberF E A.ik A.kept t (under' A t) then memberOf E (read S) A.ik A.kept (choose h) (under' A (choose h)) N else []

/-- What gives a fact beside the rules, in a state of a store that holds O. -/
def ByOf (O : Fact → Prop) (S : St) (f : Form) (x : Fact) : Prop :=
  let E := (sourceOf A w).setting
  (f = stoodF E A.cur A.passed ∧ ∃ i s, x = (A.cur, [i, s]) ∧ (∃ t, S.holds O (A.passed, [i, t])) ∧ ∀ s', ¬ S.holds O (A.cur, [i, s'])) ∨
  ∃ t, f = memberF E A.ik A.kept t (under' A t) ∧ ∃ i k, x = (A.ik, [i, t]) ∧ k ∈ under' A t ∧ S.holds O (A.kept, [i, k])

theorem givesOf_stood {read : St → String → Option Nat → List String → List Fact} {S : St} {N : List Fact} :
    givesOf A w read S (stoodF (sourceOf A w).setting A.cur A.passed) N = stoodOf (sourceOf A w).setting (read S) A.cur A.passed N := by
  unfold givesOf; exact ite_eq_left rfl
theorem givesOf_member {read : St → String → Option Nat → List String → List Fact} {S : St} {t : String} {N : List Fact} :
    givesOf A w read S (memberF (sourceOf A w).setting A.ik A.kept t (under' A t)) N = memberOf (sourceOf A w).setting (read S) A.ik A.kept t (under' A t) N := by
  have h : ∃ t', memberF (sourceOf A w).setting A.ik A.kept t (under' A t) = memberF (sourceOf A w).setting A.ik A.kept t' (under' A t') := ⟨t, rfl⟩
  unfold givesOf
  dsimp only
  rw [ite_eq_right fun e => stood_member e.symm, dite_eq_left h, ← memberF_inj (Classical.choose_spec h)]

/-- The facts that an app is entered, E, beside those of its rules, as its model M after a change and the one before, Was,
have them: an instance is of a type where a row of it is kept under that type or one below it; an instance stands in a
Status that is entered where it has passed a Transition, and in that one alone; and what is entered of another fact type
that rules conclude is kept under a name of its own. -/
structure Entered (E M Was : Fact → Prop) : Prop where
  others : ∀ x, E x → x.1 ∈ (sourceOf A w).heads → A.ik ≠ "" ∧ x.1 = A.ik ∨ A.passed ≠ "" ∧ x.1 = A.cur
  members : A.ik ≠ "" → ∀ x, x.1 = A.ik → (E x ↔ ∃ i t k, x = (A.ik, [i, t]) ∧ t ∈ kindsIn A ∧ k ∈ under' A t ∧ E (A.kept, [i, k]))
  stands : A.passed ≠ "" → ∀ x, x.1 = A.cur → E x → ∃ i s, x = (A.cur, [i, s]) ∧ (∃ t, E (A.passed, [i, t])) ∧ ∀ s', M (A.cur, [i, s']) → s' = s
  moved : A.passed ≠ "" → ∀ i t, E (A.passed, [i, t]) → ∃ s, E (A.cur, [i, s])
  one : A.passed ≠ "" → ∀ i s s', Was (A.cur, [i, s]) → Was (A.cur, [i, s']) → s = s'

/-- The names of an app's fact types: those that the store keeps of its own no rule concludes, and no name is that of a
filing under a type. -/
structure Distinct : Prop where
  kept : A.ik ≠ "" → A.kept ∉ (sourceOf A w).heads
  passed : A.passed ≠ "" → A.passed ∉ (sourceOf A w).heads
  cur : A.passed ≠ "" → A.cur ≠ A.ik
  spaced : A.ik ≠ "" → ∀ k, k ∈ typesOf A ∨ k ∈ (sourceOf A w).heads → ∀ t, k ≠ A.ik ++ " " ++ t

end

section
variable {A : Serve.App} {w : List (JRule × String)}

theorem apart_ix {k : String} : (sourceOf A w).ix[k]? = if A.ik ≠ "" ∧ k = A.ik then some (kindsIn A) else none := by
  unfold Source.ix
  rw [sourceOf_apart, Serve.App.apart]
  by_cases h : A.ik = ""
  · simp [h]
  · have : A.ik.isEmpty = false := by simpa [String.isEmpty_iff] using h
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, ne_eq, h, not_false_eq_true, true_and]
    by_cases e : k = A.ik
    · subst e; simp [Std.HashMap.ofList_singleton]
    · have e' : ¬ A.ik = k := fun c => e c.symm
      simp [Std.HashMap.ofList_singleton, e, e']

/-- No two fact types of an app share a definition's name. -/
theorem sourceOf_named (d : Distinct A w) : (sourceOf A w).Apart := by
  have one : ∀ {k c}, (k, c) ∈ (sourceOf A w).cells (sourceOf A w).ix → k ∈ typesOf A ∧ ((A.ik ≠ "" ∧ k = A.ik ∧ ∃ t, c = A.ik ++ " " ++ t) ∨ c = k) := by
    intro k c h
    obtain ⟨k', hk, h⟩ := List.mem_flatMap.mp h
    rw [apart_ix] at h
    by_cases e : A.ik ≠ "" ∧ k' = A.ik
    · rw [ite_eq_left e] at h
      obtain ⟨t, _, h⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hk, .inl ⟨e.1, e.2, t, by rw [← e.2]⟩⟩
    · rw [ite_eq_right e] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨hk, .inr rfl⟩
  intro k k' c h h'
  obtain ⟨a, b⟩ := one h
  obtain ⟨a', b'⟩ := one h'
  rcases b with ⟨n, e, t, et⟩ | e <;> rcases b' with ⟨n', e', t', et'⟩ | e'
  · rw [e, e']
  · exact absurd (e' ▸ et) (d.spaced n k' (.inl a') t)
  · exact absurd (e ▸ et') (d.spaced n' k (.inl a) t')
  · rw [← e, ← e']

theorem sourceOf_asks : (sourceOf A w).asks = (sourceOf A).asks := rfl

theorem mem_given {p : String × Form} : p ∈ (sourceOf A w).given ↔
    (A.ik ≠ "" ∧ ∃ t ∈ kindsIn A, p = (A.ik ++ " " ++ t, memberF (sourceOf A w).setting A.ik A.kept t (under' A t))) ∨
      (A.passed ≠ "" ∧ p = (A.cur, stoodF (sourceOf A w).setting A.cur A.passed)) := by
  have em : ∀ s : String, s.isEmpty = true ↔ s = "" := fun s => String.isEmpty_iff
  rw [sourceOf_given, List.mem_append]
  refine or_congr ?_ ?_
  · by_cases h : A.ik = ""
    · simp [h]
    · simp only [em, h, ↓reduceIte, List.mem_map, ne_eq, not_false_eq_true, true_and]
      exact ⟨fun ⟨t, a, b⟩ => ⟨t, a, b.symm⟩, fun ⟨t, a, b⟩ => ⟨t, a, b.symm⟩⟩
  · by_cases h : A.passed = ""
    · simp [h]
    · simp [em, h]

section
variable {J : Reach.Calc} {Pl : String × Option Nat → Prop} {db : Obj} {wide : String → Option Nat} {O E M Was : Fact → Prop} {F : List Fact}
  {role : String → Nat → List String → List (List String)} {all : String → List (List String)} (a : Stored J Pl db wide O role all) (hF : ∀ f, f ∈ F ↔ O f)
  (d : Distinct A w) (en : Entered A w E M Was) (free : ∀ k ∈ [A.ik, A.kept, A.cur, A.passed], (sourceOf A w).lit k = false)
include a hF free

include d en in
/-- **What a compile gives beside rules is what is entered**, of a state that a change has come to. -/
theorem sourceOf_gives (new : (sourceOf A w).app.Model E M) : (sourceOf A w).Gives O E M Was (givesOf A w fun S => (sourceOf A w).read role all S) (ByOf A w O) where
  each p hp S N x := by
    have rd := reads_in a (sourceOf A w).lits_lit hF S
    have ov := pop_lists (D := sourceOf A w) hF S
    have ll := lits_lists ov
    have held : ∀ {k : String} {vs : List String}, (sourceOf A w).lit k = false → ((k, vs) ∈ (sourceOf A w).pop F S ↔ S.holds O (k, vs)) := fun h => ov.held _ h
    rcases mem_given.mp hp with ⟨_, t, _, rfl⟩ | ⟨_, rfl⟩
    · show x ∈ givesOf A w _ S (memberF _ _ _ t (under' A t)) N ↔ _
      rw [givesOf_member]
      refine (mem_memberOf rd ll).trans (and_congr_right fun _ => ?_)
      constructor
      · rintro ⟨i, k, e, hk, h⟩
        exact .inr ⟨t, rfl, i, k, e, hk, (held (free _ (by simp))).mp h⟩
      · rintro (⟨e, _⟩ | ⟨t', e, i, k, h1, h2, h3⟩)
        · exact absurd e.symm stood_member
        · cases memberF_inj e
          exact ⟨i, k, h1, h2, (held (free _ (by simp))).mpr h3⟩
    · show x ∈ givesOf A w _ S (stoodF _ _ _) N ↔ _
      rw [givesOf_stood]
      refine (mem_stoodOf rd ll).trans (and_congr_right fun _ => ?_)
      have c := free A.cur (by simp); have p := free A.passed (by simp)
      constructor
      · rintro ⟨i, s, e, ⟨t, h1⟩, h2⟩
        exact .inl ⟨rfl, i, s, e, ⟨t, (held p).mp h1⟩, fun s' k => h2 s' ((held c).mpr k)⟩
      · rintro (⟨_, i, s, e, ⟨t, h1⟩, h2⟩ | ⟨t, e, _⟩)
        · exact ⟨i, s, e, ⟨t, (held p).mpr h1⟩, fun s' k => h2 s' ((held c).mp k)⟩
        · exact absurd e stood_member
  entered S x m hx below same not was fresh := by
    have hd : x.1 ∈ (sourceOf A w).heads := (Source.lev_some (v := x.2).mp hx).1
    -- what no rule concludes is held as it is entered
    have base : ∀ {k : String} {vs : List String}, k ∉ (sourceOf A w).heads → (S.holds O (k, vs) ↔ E (k, vs)) := fun {k vs} nk => by
      have l : (sourceOf A w).app.lev (k, vs) = none := ite_eq_right nk
      exact (below _ fun n hn => by rw [l] at hn; cases hn).trans (new.base _ l)
    constructor
    · rintro ⟨f, hf, by_⟩
      rcases by_ with ⟨rfl, i, s, rfl, ⟨t, h1⟩, h2⟩ | ⟨t, rfl, i, k, rfl, hk, h⟩
      · have np : A.passed ≠ "" := by
          rcases mem_given.mp hf with ⟨_, t, _, e⟩ | ⟨h, _⟩
          · exact absurd (Prod.mk.inj e).2 stood_member
          · exact h
        obtain ⟨s', h⟩ := en.moved np i t ((base (d.passed np)).mp h1)
        have old : Was (A.cur, [i, s']) := (fresh _ ((Source.lev_some (v := [i, s'])).mpr ((Source.lev_some (v := [i, s])).mp hx)) h).resolve_right (h2 s')
        rw [en.one np i s s' was old]; exact h
      · have : A.ik ≠ "" ∧ t ∈ kindsIn A := by
          rcases mem_given.mp hf with ⟨h, t', ht, e⟩ | ⟨_, e⟩
          · cases memberF_inj (Prod.mk.inj e).2; exact ⟨h, ht⟩
          · exact absurd (Prod.mk.inj e).2.symm stood_member
        exact (en.members this.1 _ rfl).mpr ⟨i, t, k, rfl, this.2, hk, (base (d.kept this.1)).mp h⟩
    · intro e
      rcases en.others x e hd with ⟨n, h⟩ | ⟨n, h⟩
      · obtain ⟨i, t, k, rfl, ht, hk, hh⟩ := (en.members n x h).mp e
        refine ⟨_, mem_given.mpr (.inl ⟨n, t, ht, ?_⟩), .inr ⟨t, rfl, i, k, rfl, hk, (base (d.kept n)).mpr hh⟩⟩
        refine Prod.ext ?_ rfl
        show cellOf (sourceOf A w).ix (A.ik, [i, t]) = _
        unfold cellOf
        rw [apart_ix, ite_eq_left ⟨n, rfl⟩]; rfl
      · obtain ⟨i, s, rfl, ⟨t, h1⟩, h2⟩ := en.stands n x h e
        refine ⟨_, mem_given.mpr (.inr ⟨n, ?_⟩), .inl ⟨rfl, i, s, rfl, ⟨t, (base (d.passed n)).mpr h1⟩, fun s' k => ?_⟩⟩
        · refine Prod.ext ?_ rfl
          show cellOf (sourceOf A w).ix (A.cur, [i, s]) = _
          unfold cellOf
          rw [apart_ix, ite_eq_right fun c => d.cur n c.2]
        · have := h2 s' (same _ ((Source.lev_some (v := [i, s'])).mpr ((Source.lev_some (v := [i, s])).mp hx)) k)
          exact not (this ▸ k)

end
end
end Core.Change
