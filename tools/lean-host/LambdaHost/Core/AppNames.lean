import LambdaHost.Core.AppForms

/-! # What the definitions of an app's source name

The checks and the givens that a compile makes of any app name only what the order of the layers allows, so the bound of a
write holds of every app. -/
namespace Core.Change
open Reach

theorem named_mem {α : Type} [Hashable α] {word : String} {xs : List α} {p : String × α} (h : p ∈ namedByWhat word xs) : p.2 ∈ xs := by
  have go : ∀ (l : List α) (s : Std.HashMap UInt64 Nat × Array (String × α)), (∀ q ∈ s.2, q.2 ∈ xs) → (∀ x ∈ l, x ∈ xs) →
      ∀ q ∈ (l.foldl (fun (seen, out) x =>
        let h := hash x
        let n := seen.getD h 0
        (seen.insert h (n + 1), out.push (word ++ hex h ++ (if n == 0 then "" else "." ++ toString n), x))) s).2, q.2 ∈ xs := by
    intro l
    induction l with
    | nil => exact fun _ h _ => h
    | cons a l ih =>
      intro s hs hl
      refine ih _ (fun q hq => ?_) fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rcases Array.mem_push.mp hq with hq | rfl
      · exact hs q hq
      · exact hl a List.mem_cons_self
  exact go xs _ (fun q hq => absurd hq (Array.not_mem_empty q)) (fun _ h => h) p (Array.mem_toList_iff.mp h)

/-- The form of a check names the library alone. -/
def Check.Plain (c : Check) : Prop := Names (· ∈ basic) c.tell ∧ ∀ o, c.only = some o → Names (· ∈ basic) o

theorem checksOf_plain {word : String} {arity : Std.HashMap String Nat} {S : CSchema} {ns : List String} {updates : List Join.JRule} :
    ∀ p ∈ checksOf word arity S ns updates, p.2.Plain := by
  intro p hp
  have k : ∀ p ∈ basic, p ∈ basic := fun _ h => h
  have rows : ∀ n, Names (· ∈ basic) (.pair (Core.listF ((List.range n).map fun i => .sel (i + 2))) (Core.listF ((List.range n).map fun i => .sel (n + i + 2)))) := fun n =>
    .pair (.listF (fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact .sel) (k _ (by decide +kernel)))
      (.listF (fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact .sel) (k _ (by decide +kernel)))
  have pr : ∀ {q : String}, q ∈ basic → Names (· ∈ basic) (.prim q) := fun h => .prim h
  have head : ∀ h : String, Names (· ∈ basic) (Form.alpha (.comp (.prim "apndl") (.pair (.const (.a h)) (.prim "tl")))) := fun h =>
    .alpha (.comp (pr (by decide +kernel)) (.pair .const (pr (by decide +kernel))))
  obtain ⟨⟨c, name⟩, hc, e⟩ := List.mem_filterMap.mp (named_mem hp)
  have hc := (List.of_mem_zip hc).1
  simp only at e
  split at e
  · cases e
  · rw [← Option.some.inj e]
    have plain : c.Plain := by
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · rcases List.mem_append.mp hc with hc | hc
            · obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hc
              refine ⟨Names.comp (.comp (pr (by decide +kernel)) (pr (by decide +kernel))) (.alpha (rows _)), fun o ho => ?_⟩
              obtain rfl := Option.some.inj ho
              exact Names.filter (.comp (.comp (pr (by decide +kernel)) (pr (by decide +kernel))) (rows _))
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
              exact ⟨pr (by decide +kernel), fun _ h => by cases h⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
            exact ⟨head _, fun _ h => by cases h⟩
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
          refine ⟨Names.comp (.comp (pr (by decide +kernel)) (pr (by decide +kernel))) (.alpha (rows _)), fun o ho => ?_⟩
          obtain rfl := Option.some.inj ho
          exact Names.filter (.comp (.comp (pr (by decide +kernel)) (pr (by decide +kernel))) (rows _))
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
        exact ⟨head _, fun _ h => by cases h⟩
    exact plain

/-- **What a compile makes of an app names what the layers ask**, whatever the app. -/
theorem sourceOf_formed (A : Serve.App) (wording : List (Join.JRule × String)) : (sourceOf A wording).Formed where
  checks p hp := (List.mem_append.mp hp).elim (checksOf_plain p) (checksOf_plain p)
  given p hp := by
    have k : ∀ p ∈ basic, p ∈ basic ∨ p = "change:ask" ∨ p = "change:held" := fun _ h => .inl h
    have pr : ∀ {q : String}, q ∈ basic → Names (fun q => q ∈ basic ∨ q = "change:ask" ∨ q = "change:held") (.prim q) := fun h => .prim (.inl h)
    rcases List.mem_append.mp hp with hp | hp
    · split at hp
      · cases hp
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
        refine Names.comp (pr (by decide +kernel)) (Names.comp (.alpha (.listF (fun f hf => ?_) (.inl (by decide +kernel)))) (.comp (.filter (.comp (pr (by decide +kernel)) (.pair .sel .const)))
          (names_join k (.inr (.inl rfl)) (.inr (.inr rfl)) _ _)))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact .const
          · exact .sel
          · exact .const
    · split at hp
      · cases hp
      · obtain rfl := List.mem_singleton.mp hp
        exact Names.comp (pr (by decide +kernel)) (names_join k (.inr (.inl rfl)) (.inr (.inr rfl)) _ _)

end Core.Change
