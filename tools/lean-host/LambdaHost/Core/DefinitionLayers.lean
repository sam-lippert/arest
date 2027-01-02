import LambdaHost.Core.DefinitionNames
import LambdaHost.Core.ChangeBound

/-! # The definitions of an app stand in order

Each layer asks what stands below it, and no name has two meanings, whatever the app's readings are. -/
namespace Core.Change
open Mu Algebra Made Reach

/-- The word that a definition's name begins with, as far as it tells. -/
def tag (s : String) : List Char := s.toList.take 4

theorem tag_append {s t : String} (h : 4 ≤ s.toList.length) : tag (s ++ t) = tag s := by
  rw [tag, tag, String.toList_append, List.take_append_of_le_length h]

/-- The words of what the mandatory constraints owe, and those of the other definitions. -/
def baseTags : List (List Char) := ["owes".toList, "play".toList]
def restTags : List (List Char) := ["from".toList, "agai".toList, "why ".toList, "wake".toList, "own ".toList, "subj".toList, "held".toList, "told".toList, "fold".toList]

theorem basic_tags : ∀ p ∈ "apply" :: "change:ask" :: "change:held" :: "change:doubt" :: "change:gain" :: basic, tag p ∉ baseTags ∧ tag p ∉ restTags := by decide +kernel
theorem change_basic : ∀ p ∈ ["change:ask", "change:held", "change:doubt", "change:gain"], p ∉ basic := by decide +kernel
theorem tags_apart : ∀ g ∈ baseTags, g ∉ restTags := by decide +kernel

/-- An item's own names are such as the compile gives. -/
def Item.Named : Item → Prop
  | .folds name .. => tag name = "fold".toList
  | .owed owes plays _ => tag owes = "owes".toList ∧ tag plays = "play".toList
  | _ => True

theorem Item.base_tags {i : Item} (h : i.Named) : ∀ d ∈ i.base, tag d.name ∈ baseTags := by
  cases i with
  | owed owes plays o =>
    intro d hd
    simp only [Item.base, Item.said, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [show tag owes = _ from h.1]; decide
    · rw [show tag plays = _ from h.2]; decide
  | _ => intro d hd; cases hd

theorem Item.rest_tags {i : Item} (h : i.Named) : ∀ d ∈ i.rest, tag d.name ∈ restTags := by
  have pre : ∀ (w : String) (t : String), 4 ≤ w.toList.length → tag w ∈ restTags → tag (w ++ t) ∈ restTags := fun w t l k => by rw [tag_append l]; exact k
  cases i with
  | owed owes plays o =>
    intro d hd
    simp only [Item.rest, Item.said, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.mem_map] at hd
    obtain ⟨r, _, rfl⟩ := hd
    exact pre "told " _ (by decide) (by decide)
  | cell c k said denied again why own subjects held asked =>
    intro d hd
    simp only [Item.rest, Item.said, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Option.mem_toList] at hd
    rcases hd with ((rfl | rfl | rfl) | ⟨rs, _, rfl⟩) | rfl | rfl | rfl | rfl
    · exact pre "from " _ (by decide) (by decide)
    · exact pre "against " _ (by decide) (by decide)
    · exact pre "again " _ (by decide) (by decide)
    · exact pre "why " _ (by decide) (by decide)
    · exact pre "wakes " _ (by decide) (by decide)
    · exact pre "own " _ (by decide) (by decide)
    · exact pre "subject " _ (by decide) (by decide)
    · exact pre "held " _ (by decide) (by decide)
  | told h' c asked => intro d hd; obtain rfl := List.mem_singleton.mp hd; exact pre "told " _ (by decide) (by decide)
  | folds name a seed asked => intro d hd; obtain rfl := List.mem_singleton.mp hd; rw [show tag name = _ from h]; decide

/-- What a level's loop asks: the definitions of the facts, by apply. -/
theorem names_call {K : String → Prop} (k : ∀ p ∈ basic, K p) (ka : K "apply") (apart : List String) (p : String) : Names K (callF apart p) := by
  have c : Names K (cellF apart p) := by unfold cellF op; dsimp only; split <;> form_names
  unfold callF; dsimp only; form_names
theorem names_new {K : String → Prop} (k : ∀ p ∈ basic, K p) (ka : K "apply") (apart : List String) : Names K (newF apart) := by
  have := names_call k ka apart "held "
  unfold newF; form_names
theorem names_doubt {K : String → Prop} (k : ∀ p ∈ basic, K p) (ka : K "apply") (apart : List String) : Names K (doubtF apart) := by
  have := names_call k ka apart "from "
  unfold doubtF; dsimp only; form_names
theorem names_gain {K : String → Prop} (k : ∀ p ∈ basic, K p) (ka : K "apply") (apart : List String) : Names K (gainF apart) := by
  have a := names_call k ka apart "from "; have b := names_new k ka apart
  have c : Names K shiftF := names_closed k (by decide +kernel)
  unfold gainF; dsimp only; form_names

/-- **The layers of an app are in order**, where its items are named as the compile names them, each part that asks what a
mandatory constraint owes asks an item of the app, and the rest names what reads a state. -/
theorem layers_ordered {D : Source} {more times : String → Nat} (named : ∀ i ∈ D.items, i.Named)
    (parts : ∀ i ∈ D.items, ItemNames (fun p => (p ∈ basic ∨ p = "change:ask" ∨ p = "change:held") ∨ ∃ i ∈ D.items, ∃ d ∈ i.base, d.name = p) i) :
    (D.layers more times).Ordered where
  mids := by
    have low : ∀ p, p = "change:ask" ∨ p = "change:held" → isOf [⟨"change:ask", askF, more "change:ask", times "change:ask"⟩, ⟨"change:held", heldF, more "change:held", times "change:held"⟩] p = true := by
      rintro p (rfl | rfl)
      · exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, beq_self_eq_true "change:ask"⟩
      · exact List.any_eq_true.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, beq_self_eq_true "change:held"⟩
    have low' : ∀ p, isOf [⟨"change:ask", askF, more "change:ask", times "change:ask"⟩, ⟨"change:held", heldF, more "change:held", times "change:held"⟩] p = true → p = "change:ask" ∨ p = "change:held" := by
      intro p h
      obtain ⟨d, hd, e⟩ := List.any_eq_true.mp h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact .inl (beq_iff_eq.mp e).symm
      · obtain rfl := List.mem_singleton.mp hd; exact .inr (beq_iff_eq.mp e).symm
    have known : ∀ p, p ∈ basic ∨ p = "change:ask" ∨ p = "change:held" → tag p ∉ baseTags ∧ tag p ∉ restTags := fun p h => basic_tags p (by
      rcases h with h | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, trivial⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨names_ask fun _ h => h, change_basic _ (by simp)⟩
      · obtain rfl := List.mem_singleton.mp hd
        exact ⟨names_held fun _ h => h, change_basic _ (by simp)⟩
    · obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      refine ⟨?_, fun h => (known _ (h.imp_right (low' _))).1 (Item.base_tags (named i hi) e he)⟩
      cases i with
      | owed owes plays o =>
        simp only [Item.base, Item.said, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact names_owes (fun _ h => .inl h) (.inr (low _ (.inl rfl))) (.inr (low _ (.inr rfl))) o
        · exact names_plays (fun _ h => .inl h) (.inr (low _ (.inl rfl))) (.inr (low _ (.inr rfl))) o
      | _ => cases he
    · obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      refine ⟨?_, fun h => ?_⟩
      · have all := names_item (fun _ h => .inl (.inl h)) (.inl (.inr (.inl rfl))) (.inl (.inr (.inr rfl))) i (parts i hi) e
          (i.base_rest ▸ List.mem_append_right _ he)
        refine all.up fun p h => ?_
        rcases h with (h | h) | ⟨j, hj, b, hb, rfl⟩
        · exact .inl (.inl h)
        · exact .inl (.inr (low _ h))
        · exact .inr (isOf_mem (d := counted more times b) (List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr ⟨b, hb, rfl⟩⟩))
      · rcases h with h | h
        · exact (known _ (h.imp_right (low' _))).2 (Item.rest_tags (named i hi) e he)
        · obtain ⟨w, hw, e1⟩ := List.any_eq_true.mp h
          obtain ⟨j, hj, hw⟩ := List.mem_flatMap.mp hw
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
          have a := Item.base_tags (named j hj) b hb
          rw [show b.name = e.name from beq_iff_eq.mp e1] at a
          exact tags_apart _ a (Item.rest_tags (named i hi) e he)
  ne := by
    have apart : ∀ p, p ≠ "change:doubt" → p ≠ "change:gain" → isOf (D.layers more times).top p = false := fun p a b => by
      simp only [Source.layers, isOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun e => a e.symm, fun e => b e.symm⟩
    have item : ∀ n : String, tag n ∈ baseTags ∨ tag n ∈ restTags → n ≠ "apply" ∧ isOf (D.layers more times).top n = false := fun n h => by
      have no : ∀ q ∈ ["apply", "change:doubt", "change:gain"], n ≠ q := fun q hq e => by
        have := basic_tags q (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        subst e
        exact h.elim this.1 this.2
      exact ⟨no _ List.mem_cons_self, apart _ (no _ (List.mem_cons_of_mem _ List.mem_cons_self)) (no _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    intro d hd
    simp only [Source.layers, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hd
    rcases hd with hd | hd | hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨show "change:ask" ≠ "apply" by decide, apart "change:ask" (by decide) (by decide)⟩
      · obtain rfl := List.mem_singleton.mp hd
        exact ⟨show "change:held" ≠ "apply" by decide, apart "change:held" (by decide) (by decide)⟩
    · obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact item _ (.inl (Item.base_tags (named i hi) e he))
    · obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact item _ (.inr (Item.rest_tags (named i hi) e he))
  top := fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨names_doubt (fun _ h => .inl h) (.inr (.inr rfl)) _, change_basic _ (by simp), show "change:doubt" ≠ "apply" by decide⟩
    · obtain rfl := List.mem_singleton.mp hd
      exact ⟨names_gain (fun _ h => .inl h) (.inr (.inr rfl)) _, change_basic _ (by simp), show "change:gain" ≠ "apply" by decide⟩

end Core.Change
