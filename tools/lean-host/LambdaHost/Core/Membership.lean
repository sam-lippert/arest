import LambdaHost.Core.Sql
import LambdaHost.Core.DefaultForms
import LambdaHost.Core.JoinForm

/-! An instance of a type is an instance of each of its supertypes (Halpin, Information Modeling and Relational
Databases, 2001, Section 6.5: a subtype's population is included in its supertype's). The store keeps an instance
under the type that plays a role it fills, and under a type that a sentence states. Every other membership follows from
the subtype links, by one definition: `follow`. The program closes the kept rows with it, and the store answers the
same population through a view of the kept rows and the links. -/
namespace Core.Serve
open Verbalization (Words)

/-- The player itself, followed by its supertypes in breadth-first order.
Shared ancestors are visited once, including in a cyclic declaration. -/
def ancestors (sps : List (Words × Words)) (n : Words) : List Words := Id.run do
  let mut out : List Words := [n]
  let mut frontier : List Words := [n]
  for _ in [0:sps.length + 1] do
    let next := (frontier.flatMap fun x => sps.filterMap fun p => if p.1 == x then some p.2 else none).eraseDups
      |>.filter (!out.contains ·)
    if next.isEmpty then break
    out := out ++ next
    frontier := next
  return out

end Core.Serve

namespace Core.Membership
open Mu Algebra
open Verbalization (Words)

/-- The name of the rows the store keeps, beside the fact type's own, which names what follows from them. -/
def kept (ik : String) : String := ik ++ ".own"

/-- Each subtype with every supertype above it. -/
abbrev Links := List (String × List String)

/-- The links of the declared subtype pairs. -/
def linksOf (sps : List (Words × Words)) : Links :=
  (sps.map Prod.fst).eraseDups.map fun n =>
    (" ".intercalate n, ((Serve.ancestors sps n).drop 1).map (" ".intercalate ·))

/-- The supertypes of a type. -/
def above (up : Links) (t : String) : List String := (up.lookup t).getD []

/-- A type with the subtypes below it: the types whose instances are instances of it. -/
def below (up : Links) (t : String) : List String :=
  t :: (up.map Prod.fst).filter fun s => s != t && (above up s).contains t

/-- Whether each type's list holds the supertypes of every type in it. -/
def Links.whole (up : Links) : Bool :=
  up.all fun (t, us) => us.all fun u => (above up u).all fun v => v == t || us.contains v

/-- The memberships that follow from the kept rows of a population: each row itself, and one for each supertype. -/
def follow (ik own : String) (up : Links) (P : List Fact) : List Fact :=
  (sliceOf P own).map (fun f => (ik, f.2)) ++
    (sliceOf P own).flatMap fun f => (above up (f.2.getD 1 "")).map fun u => (ik, [f.2.getD 0 "", u])

/-- The types in which the instances of the known types change from some links to others. -/
def relinked (known : String → Bool) (o n : Links) : List String :=
  (((o ++ n).map Prod.fst).filter known |>.flatMap fun t =>
    (above o t).filter (!(above n t).contains ·) ++ (above n t).filter (!(above o t).contains ·)).eraseDups

/-- Facts of one fact type under another's name. -/
def renamedF (a b : String) : Form :=
  .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a b)) (.prim "tl")))) (typeF a)

/-- Each subtype beside one supertype, found by the subtype. -/
def linkRows (up : Links) : List Obj := up.flatMap fun (t, us) => us.map fun u => .q [.a t, .a u]

/-- Facts to the memberships of the kept rows' supertypes. -/
def aboveF (ik own : String) (up : Links) : Form :=
  let one := Form.comp (.alpha (listF [.const (.a ik), .sel 1, .comp (.sel 2) (.sel 2)])) (.comp (.prim "distl")
    (.pair (.sel 2) (.comp (.prim "theta:at_key") (.pair (.sel 3) (.const (Sql.keyed (linkRows up)))))))
  .comp (.prim "concat") (.comp (.alpha one) (typeF own))

/-- Facts to the memberships that follow from the kept rows among them, each once. -/
def followF (ik own : String) (up : Links) : Form :=
  .comp (.prim "dedup") (.comp (.prim "concat") (.pair (renamedF own ik) (aboveF ik own up)))

theorem mem_follow {ik own : String} {up : Links} {P : List Fact} (pairs : ∀ f ∈ sliceOf P own, f.2.length = 2)
    {x u : String} : (ik, [x, u]) ∈ follow ik own up P ↔
      ∃ t, (own, [x, t]) ∈ P ∧ (u = t ∨ u ∈ above up t) := by
  have pair : ∀ f ∈ sliceOf P own, ∃ y t, f = (own, [y, t]) := by
    intro f hf
    have hn := pairs f hf
    have hk : f.1 = own := by simpa using (List.mem_filter.mp hf).2
    obtain ⟨k, v⟩ := f
    match v, hn with
    | [y, t], _ => exact ⟨y, t, by simp_all⟩
  rw [follow, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨f, hf, h⟩ | ⟨f, hf, h⟩)
    · obtain ⟨y, t, rfl⟩ := pair f hf
      simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact ⟨t, h.1 ▸ (List.mem_filter.mp hf).1, .inl h.2.symm⟩
    · obtain ⟨y, t, rfl⟩ := pair f hf
      obtain ⟨w, hw, h⟩ := List.mem_map.mp h
      simp only [List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h hw
      exact ⟨t, h.1 ▸ (List.mem_filter.mp hf).1, .inr (h.2 ▸ hw)⟩
  · rintro ⟨t, ht, rfl | hu⟩
    · exact .inl ⟨(own, [x, u]), List.mem_filter.mpr ⟨ht, by simp⟩, rfl⟩
    · exact .inr ⟨(own, [x, t]), List.mem_filter.mpr ⟨ht, by simp⟩, List.mem_map.mpr ⟨u, by simpa using hu, by simp⟩⟩

/-- What follows depends on the kept rows alone. -/
theorem follow_same {ik own : String} {up : Links} {P Q : List Fact} (h : Same (sliceOf P own) (sliceOf Q own)) :
    Same (follow ik own up P) (follow ik own up Q) := by
  intro f
  simp only [follow, List.mem_append, List.mem_map, List.mem_flatMap]
  exact or_congr (exists_congr fun a => and_congr_left' (h a)) (exists_congr fun a => and_congr_left' (h a))

/-- While a row is left, so is all that follows from it. -/
theorem follow_left {ik own : String} {up : Links} {P gone : List Fact}
    (pairs : ∀ f ∈ sliceOf P own, f.2.length = 2) {x t u : String} (row : (own, [x, t]) ∈ P)
    (left : (own, [x, t]) ∉ gone) (hu : u = t ∨ u ∈ above up t) :
    (ik, [x, u]) ∈ follow ik own up (P.filter fun f => !gone.contains f) := by
  refine (mem_follow fun f hf => pairs f ?_).mpr ⟨t, List.mem_filter.mpr ⟨row, by simpa using left⟩, hu⟩
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp (List.mem_filter.mp hf).1).1, (List.mem_filter.mp hf).2⟩

theorem mem_below {up : Links} {t s : String} : s ∈ below up t ↔ s = t ∨ t ∈ above up s := by
  by_cases h : s = t
  · simp [below, h]
  · simp only [below, List.mem_cons, h, false_or, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, not_false_eq_true,
      true_and, List.contains_iff_mem, and_iff_right_iff_imp]
    intro hu
    unfold above at hu
    cases hl : up.lookup s with
    | none => simp [hl] at hu
    | some us =>
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp hl
      exact List.mem_map.mpr ⟨(s, us), e ▸ List.mem_append_right _ (List.mem_cons_self ..), rfl⟩

/-- The identifiers in the reference tables of these types: of each kept row under the type or a subtype of it. The
type's name in the model keeps its spaces. Each instance contributes one row per such type. -/
def referenceRowsIn (own : String) (up : Links) (names : List Words) (P : List Fact) : List (Words × String) :=
  let rows := ofType P own
  (names.flatMap fun n => rows.filterMap fun
    | [x, t] => if t ∈ below up (" ".intercalate n) then some (n, x) else none
    | _ => none).eraseDups

/-- They are the identifiers of the type's instances. -/
theorem mem_referenceRowsIn {ik own : String} {up : Links} {names : List Words} {P : List Fact}
    (pairs : ∀ f ∈ sliceOf P own, f.2.length = 2) {n : Words} {x : String} :
    (n, x) ∈ referenceRowsIn own up names P ↔ n ∈ names ∧ (ik, [x, " ".intercalate n]) ∈ follow ik own up P := by
  rw [mem_follow pairs]
  simp only [referenceRowsIn, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap, mem_ofType, mem_below]
  constructor
  · rintro ⟨m, hm, row, hp, hr⟩
    split at hr
    · split at hr
      · rename_i t ht
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨hm, _, hp, ht.imp_left Eq.symm⟩
      · contradiction
    · contradiction
  · rintro ⟨hn, t, hp, ht⟩
    exact ⟨n, hn, _, hp, by simp [ht.imp_left Eq.symm]⟩

theorem referenceRowsIn_nodup (own : String) (up : Links) (names : List Words) (P : List Fact) :
    (referenceRowsIn own up names P).Nodup := nodup_eraseDups _

theorem mem_above {up : Links} (whole : up.whole = true) {t u v : String} (hu : u ∈ above up t)
    (hv : v ∈ above up u) : v = t ∨ v ∈ above up t := by
  unfold above at hu
  cases h : up.lookup t with
  | none => simp [h] at hu
  | some us =>
    have hm : (t, us) ∈ up := by
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp h
      exact e ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp whole _ hm) u (by simpa [h] using hu)) v hv
    simpa [above, h] using this

/-- What follows is closed: an instance of a type is one of each of its supertypes. -/
theorem follow_closed {ik own : String} {up : Links} {P : List Fact} (whole : up.whole = true)
    (pairs : ∀ f ∈ sliceOf P own, f.2.length = 2) {x u v : String}
    (h : (ik, [x, u]) ∈ follow ik own up P) (hv : v ∈ above up u) : (ik, [x, v]) ∈ follow ik own up P := by
  obtain ⟨t, ht, e⟩ := (mem_follow pairs).mp h
  refine (mem_follow pairs).mpr ⟨t, ht, ?_⟩
  rcases e with rfl | hu
  · exact .inr hv
  · exact (mem_above whole hu hv)

/-- Nothing less than what follows is closed: it is in every closed population that holds the kept rows. -/
theorem follow_least {ik own : String} {up : Links} {P Q : List Fact} (pairs : ∀ f ∈ sliceOf P own, f.2.length = 2)
    (rows : ∀ x t, (own, [x, t]) ∈ P → (ik, [x, t]) ∈ Q)
    (closed : ∀ x t u, (ik, [x, t]) ∈ Q → u ∈ above up t → (ik, [x, u]) ∈ Q) {x u : String}
    (h : (ik, [x, u]) ∈ follow ik own up P) : (ik, [x, u]) ∈ Q := by
  obtain ⟨t, ht, rfl | hu⟩ := (mem_follow pairs).mp h
  · exact rows x u ht
  · exact closed x t u (rows x t ht) hu

/-- What follows in any other type is the same before and after the links change. -/
theorem follow_relinked {ik own : String} {o n : Links} {known : String → Bool} {P : List Fact}
    (pairs : ∀ f ∈ sliceOf P own, f.2.length = 2) (typed : ∀ x t, (own, [x, t]) ∈ P → known t = true) {x u : String}
    (same : u ∉ relinked known o n) : (ik, [x, u]) ∈ follow ik own o P ↔ (ik, [x, u]) ∈ follow ik own n P := by
  have alike : ∀ t, known t = true → (u ∈ above o t ↔ u ∈ above n t) := by
    intro t ht
    have listed : ∀ up : Links, u ∈ above up t → t ∈ up.map Prod.fst := by
      intro up hu
      unfold above at hu
      cases h : up.lookup t with
      | none => simp [h] at hu
      | some us =>
        obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp h
        exact List.mem_map.mpr ⟨(t, us), e ▸ List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    have out : ∀ {a b : Links}, u ∈ above a t → u ∉ above b t → (a = o ∧ b = n) ∨ (a = n ∧ b = o) → False := by
      intro a b ha hb h
      refine same (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨?_, ht⟩, ?_⟩))
      · rw [List.map_append]
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact List.mem_append_left _ (listed _ ha)
        · exact List.mem_append_right _ (listed _ ha)
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨ha, by simpa using hb⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ha, by simpa using hb⟩)
    exact ⟨fun h => Decidable.byContradiction fun hn => out h hn (.inl ⟨rfl, rfl⟩),
      fun h => Decidable.byContradiction fun hn => out h hn (.inr ⟨rfl, rfl⟩)⟩
  rw [mem_follow pairs, mem_follow pairs]
  exact exists_congr fun t => and_congr_right fun ht => or_congr_right (alike t (typed x t ht))

theorem renamedF_correct (a b : String) (P : List Fact) :
    evF (renamedF a b) (popObj P) = some (popObj ((sliceOf P a).map fun f => (b, f.2))) := by
  rw [renamedF, evF_comp, typeF_correct, Option.bind_some]
  exact evF_alpha_pop (h := fun f => (b, f.2)) fun f _ => by
    simp only [Fact.obj, evF_comp, evF_pair, evF_const, evF_prim, prim_tl, Option.bind_some, prim_apndl]

private theorem atLink (up : Links) (size : (linkRows up).length < 2 ^ 62) (t : String) :
    atKeyP (.q [.a t, Sql.keyed (linkRows up)]) =
      some (.q ((linkRows up).filter fun r => Obj.beq (Keyed.headO r) (.a t))) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (linkRows up) (by
    intro r hr
    obtain ⟨⟨t, us⟩, _, h⟩ := List.mem_flatMap.mp hr
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, rfl⟩) size
  rw [Sql.keyed, hix]
  exact (hk _).1

/-- The links found of a type name its supertypes, where each type has one list. -/
private theorem links_of (up : Links) (one : (up.map Prod.fst).Nodup) (t : String) :
    (linkRows up).filter (fun r => Obj.beq (Keyed.headO r) (.a t)) = (above up t).map fun u => .q [.a t, .a u] := by
  induction up with
  | nil => rfl
  | cons e up ih =>
    obtain ⟨k, us⟩ := e
    simp only [List.map_cons, List.nodup_cons] at one
    have rest := ih one.2
    simp only [linkRows, List.flatMap_cons, List.filter_append] at rest ⊢
    rw [rest]
    by_cases h : k = t
    · subst h
      have gone : (List.lookup k up).getD [] = [] := by
        cases hl : up.lookup k with
        | none => rfl
        | some vs =>
          obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.mp hl
          exact absurd (List.mem_map.mpr ⟨(k, vs), e ▸ List.mem_append_right _ (List.mem_cons_self ..), rfl⟩) one.1
      have all : us.filter (fun _ => true) = us := List.filter_eq_self.mpr fun _ _ => rfl
      simp [above, gone, all, List.filter_map, Function.comp_def, Keyed.headO, Obj.beq, List.lookup]
    · have h' : (t == k) = false := by simpa using fun e : t = k => h e.symm
      simp [above, List.filter_map, Function.comp_def, Keyed.headO, Obj.beq, List.lookup, h, h']

/-- The form gives what follows, each membership once. -/
theorem followF_correct (ik own : String) (up : Links) (P : List Fact) (one : (up.map Prod.fst).Nodup)
    (size : (linkRows up).length < 2 ^ 62) (pairs : ∀ f ∈ sliceOf P own, f.2.length = 2) :
    evF (followF ik own up) (popObj P) = some (.q (dedupL ((follow ik own up P).map Fact.obj))) := by
  have above_ : evF (aboveF ik own up) (popObj P) = some (popObj ((sliceOf P own).flatMap fun f =>
      (above up (f.2.getD 1 "")).map fun u => (ik, [f.2.getD 0 "", u]))) := by
    rw [aboveF, evF_comp, evF_comp, typeF_correct, Option.bind_some, popObj, evF_alpha,
      mapM_map_some _ _ (fun f : Fact => .q ((above up (f.2.getD 1 "")).map fun u =>
        Fact.obj (ik, [f.2.getD 0 "", u]))) _ (by
        intro f hf
        have hn := pairs f hf
        obtain ⟨k, v⟩ := f
        match v, hn with
        | [x, t], _ =>
          simp only [Fact.obj, List.map_cons, List.map_nil, evF_comp, evF_pair, evF_sel, evF_const, evF_prim,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_one_sub_one, Option.bind_some,
            JoinForm.prim_atKey, atLink up size, links_of up one, prim_distl, List.map_map, evF_alpha]
          rw [mapM_map_some _ _ (fun u => .q [.a ik, .a x, .a u]) _ (by intro u _; rfl)]
          simp [List.getD])]
    simp only [Option.map_some, Option.bind_some, evF_prim]
    have := prim_concat ((sliceOf P own).map fun f => (above up (f.2.getD 1 "")).map fun u =>
      Fact.obj (ik, [f.2.getD 0 "", u]))
    rw [List.map_map] at this
    rw [show ((fun f : Fact => Obj.q ((above up (f.2.getD 1 "")).map fun u => Fact.obj (ik, [f.2.getD 0 "", u])))) =
      Obj.q ∘ fun f : Fact => (above up (f.2.getD 1 "")).map fun u => Fact.obj (ik, [f.2.getD 0 "", u]) from rfl, this]
    simp [popObj, List.flatMap, List.map_flatten, Function.comp_def]
  rw [followF, evF_comp, evF_comp, evF_pair, renamedF_correct, Option.bind_some, above_, Option.bind_some,
    Option.bind_some, evF_prim, popObj, popObj, prim_concat2, Option.bind_some, evF_prim, prim_dedup, follow,
    List.map_append]

/-- What is proved of the memberships that follow from the kept rows. -/
structure Correct : Prop where
  /-- each is of a type a row names, or of one above it -/
  member : type_of% @mem_follow
  /-- an instance of a type is one of each type above it -/
  closed : type_of% @follow_closed
  /-- and nothing less than these is so closed -/
  least : type_of% @follow_least
  /-- the program works them out -/
  form : type_of% @followF_correct
  /-- the types whose rows make an instance of a type are itself and those below it -/
  below : type_of% @mem_below
  /-- other links change them in the types named, and nowhere else -/
  relinked : type_of% @follow_relinked

theorem correct : Correct :=
  ⟨@mem_follow, @follow_closed, @follow_least, @followF_correct, @mem_below, @follow_relinked⟩

end Core.Membership
