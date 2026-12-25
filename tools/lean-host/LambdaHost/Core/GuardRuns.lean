import LambdaHost.Core.GuardLookup
import LambdaHost.Core.SubjectReads
/-
WHAT A MENU ASKS OF THE STORE BEFORE IT OFFERS A TRANSITION. Which guards the transitions have and what each guard names
(declarationsF_run), and whether the players of an event support every guard (offeredF_run). GuardOffer and GuardLookup
say this of a reader that is itself a form of the core. The reader an app is served is app:roles, a definition that asks
SQLite, and it is said here of that one, under the mu: what is offered is Guard.permits over the facts the store holds.
-/
namespace Core.Serve.Guard
open Mu Algebra Publication Reach

/-- Keeping the members a test answers T for, also where the test asks the store. -/
theorem filter_run {defs : Defs} {reg : Reg} (hd : CoreDefs defs) {α : Type} {p : Form} {enc : α → Obj} {b : α → Bool}
    {xs : List α} (h : ∀ a ∈ xs, Ans defs reg p (enc a) (tv (b a))) :
    Ans defs reg (.filter p) (.q (xs.map enc)) (.q ((xs.filter b).map enc)) := by
  let body : V := .q #[.s "COND", p.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]
  have one : ∀ a ∈ xs, Den defs reg body (enc a).toV = some (V.q (if b a then [(enc a).toV] else []).toArray) := by
    intro a ha
    rw [Den_cond' hd.base, show Den defs reg p.toV (enc a).toV = _ from h a ha, Option.bind_some, isT_toV]
    cases b a
    · exact Den_const reg hd.base _ _
    · rw [show V.q #[V.s "CONS", V.s "id"] = form "CONS" [.s "id"] from rfl]
      refine (Den_cons reg hd.base _ _).trans ?_
      simp [Den_id reg hd.base]
  have all : ((xs.map enc).map Obj.toV).mapM (Den defs reg body) =
      some ((xs.map fun a => if b a then [(enc a).toV] else []).map fun l => V.q l.toArray) := by
    rw [List.map_map, List.map_map]
    exact mapM_map_some _ _ _ xs one
  have flat : (xs.map fun a => if b a then [(enc a).toV] else []).flatten = ((xs.filter b).map enc).map Obj.toV := by
    clear all one h
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons, List.flatten_cons, ih, List.filter_cons]
      cases b a <;> rfl
  show Den defs reg (.q #[.s "COMP", .s "theta:flatten", .q #[.s "ALPHA", body]]) _ = _
  rw [Den_comp2 hd.base, show V.q #[V.s "ALPHA", body] = form "ALPHA" [body] from rfl, toV_q,
    Den_alpha defs reg hd.base.alpha,
    show ((xs.map enc).map Obj.toV).toArray.toList = (xs.map enc).map Obj.toV from rfl, all, Option.map_some,
    Option.bind_some, Den_flatten hd.toBaseDefs, flat, toV_q]

/-- No reading of the store at distinct roles and values answers 2^30 rows, which no host could hold. -/
def Few (role : String → Nat → List String → List (List String)) : Prop :=
  ∀ rs : List ((String × Nat) × String), rs.Nodup →
    (rs.flatMap fun r => Subject.rowsAt role r.2 r.1).length < 2 ^ 30

private theorem flatMap_le {α β : Type} {f : α → List β} {n : Nat} (h : ∀ a, (f a).length ≤ n) :
    ∀ l : List α, (l.flatMap f).length ≤ l.length * n
  | [] => by simp
  | a :: l => by
    have := flatMap_le h l
    have := h a
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The fact types that a transition's guards name are no more than its declarations can give. -/
theorem groups_few {D : List Fact} (small : D.length < 2 ^ 31) (tr : String) :
    (groups D tr).flatten.length < 2 ^ 62 := by
  have types : ∀ k, (ofType D k).length ≤ D.length := fun k => by
    rw [ofType, List.length_map]; exact List.length_filter_le _ _
  have h1 := flatMap_le (other_one true tr) (ofType D attaches)
  have h2 := fun g => flatMap_le (other_one false g) (ofType D references)
  have h3 := flatMap_le (f := fun g => (ofType D references).flatMap (other false g)) (n := D.length)
    (fun g => Nat.le_trans (h2 g) (by have := types references; omega)) ((ofType D attaches).flatMap (other true tr))
  rw [groups, ← List.flatMap_def]
  have := types attaches
  exact Nat.lt_of_le_of_lt h3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : _ ≤ D.length))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' small small) (by decide)))

/-- The probes of an offer, each a role with the value it is read at. -/
def asked (names keys xs : List String) : List ((String × Nat) × String) :=
  ((ddS keys).filter names.contains).flatMap fun k => (ddS xs).map fun x => ((k, 1), x)

private theorem probes_asked (names keys xs : List String) :
    probes names keys xs = (asked names keys xs).map fun r => Subject.probeO r.2 r.1 := by
  simp only [probes, asked, List.map_flatMap, List.map_map]
  rfl

private theorem mem_asked {names keys xs : List String} {r : (String × Nat) × String} :
    r ∈ asked names keys xs ↔ r.1.1 ∈ keys ∧ r.1.1 ∈ names ∧ r.1.2 = 1 ∧ r.2 ∈ xs := by
  obtain ⟨⟨k, i⟩, x⟩ := r
  simp only [asked, List.mem_flatMap, List.mem_filter, mem_ddS, List.contains_iff_mem, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨hk, hn⟩, _, hx, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hk, hn, rfl, hx⟩
  · rintro ⟨hk, hn, rfl, hx⟩
    exact ⟨k, ⟨hk, hn⟩, x, hx, ⟨rfl, rfl⟩, rfl⟩

private theorem nodup_asked (names keys xs : List String) : (asked names keys xs).Nodup := by
  have once : ((ddS keys).filter names.contains).Nodup := (nodup_ddS keys).filter _
  rw [asked]
  generalize (ddS keys).filter names.contains = ks at once ⊢
  induction ks with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp once
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b h => ?_) (nodup_ddS xs), ih hks, ?_⟩
    · simpa using h
    · rintro a ha b hb rfl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k', hk', hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨_, _, hb⟩ := List.mem_map.mp hb
      simp only [Prod.mk.injEq] at hb
      exact hk (hb.1.1 ▸ hk')

private theorem nodup_at (r : String × Nat) {xs : List String} (h : xs.Nodup) : (xs.map fun x => (r, x)).Nodup :=
  List.Pairwise.map _ (fun a b h => by simpa using h) h

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hq : DedupSpec defs reg)
  {one many whole : List Obj} {quote : String → String} {db : Obj} {w : String → Option Nat} {P : List Fact}
  {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
include hd hq

/-- What an offer asks of the store: each fact type a guard names, once, for each player of the event. -/
theorem probesF_run {names keys xs : List String} (hk : keys.length < 2 ^ 62) (hx : xs.length < 2 ^ 62) {x : Obj}
    {f g : Form} (hf : Ans defs reg f x (atoms keys)) (hg : Ans defs reg g x (atoms xs)) :
    Ans defs reg (.comp (probesF names) (.pair f g)) x (.q (probes names keys xs)) := by
  have once : ∀ {i : Nat} {ys : List String}, evF (.sel i) (.q [atoms keys, atoms xs]) = some (atoms ys) →
      ys.length < 2 ^ 62 →
        Ans defs reg (.comp (.prim "dedup") (.sel i)) (.q [atoms keys, atoms xs]) (atoms (ddS ys)) := by
    intro i ys h small
    have := Ans.dedup hd hq (.pure hd rfl h) (by simpa using small)
    rwa [dedupL_atoms] at this
  let ks := (ddS keys).filter names.contains
  refine .comp hd (.pair hd hf hg) (.comp hd (.comp hd (.comp hd (.pair hd (.comp hd (.comp hd (once (i := 1) rfl hk)
    (.pure hd rfl (selected names (ddS keys)))) (.pure (v := .q (ks.map fun k => .q [.a k, .n 1])) hd rfl ?_))
      (once (i := 2) rfl hx)) (.pure (v := .q (ks.map fun k => .q [.q [.a k, .n 1], atoms (ddS xs)])) hd rfl ?_))
        (.pure (v := .q (ks.map fun k => .q ((ddS xs).map (probe k)))) hd rfl ?_)) (.pure hd rfl ?_))
  · exact each_ev fun _ _ => rfl
  · rw [evF_prim, prim_distr, List.map_map]; rfl
  · refine each_ev (enc := fun k => .q [.q [.a k, .n 1], atoms (ddS xs)]) fun k _ => ?_
    rw [evF_prim, atoms, prim_distl, List.map_map]; rfl
  · rw [evF_prim]; exact prim_concat_map (fun k => (ddS xs).map (probe k)) ks

/-- **What a menu offers is what the guards permit.** Over the declarations read for a transition, the offer answers
whether the event's players meet every guard of the transition over the facts the store holds. -/
theorem offeredF_run (h : Answered defs reg one many whole quote db w (· ∈ P) role all) (few : Few role)
    {names : List String} (stated : ∀ k ∈ names, (statement one (Subject.roleO (k, 1))).isSome)
    (mapped : ∀ f ∈ P, f.1 ∈ names) {D : List Fact} (size : D.length < 2 ^ 31) {tr : String}
    (decl : DeclaredAt P D tr) (event : Fact) (short : event.2.length < 2 ^ 62) :
    Ans defs reg (offeredF names) (.q [db, popObj D, .a tr, event.obj]) (tv (permits P tr event)) := by
  let refs := groups D tr
  let input := Obj.q [db, popObj D, .a tr, event.obj]
  let prepared := Obj.q [db, .q (refs.map atoms), event.obj]
  let lookup := Form.comp (probesF names) (.pair (.comp (.prim "concat") (.sel 2)) (.comp (.prim "tl") (.sel 3)))
  rw [← permits_of_declarations event decl]
  show Ans defs reg (.comp (.cond (.comp (.prim "null") (.sel 2)) (.const T) (.comp holdsF (listF [.sel 2, .sel 3,
    .comp (.prim "app:roles") (.pair (.sel 1) lookup)]))) (listF [.sel 1, .comp groupsF (.pair (.sel 2) (.sel 3)),
      .sel 4])) input (tv (holds refs event P))
  have hs : evF (.comp groupsF (.pair (.sel 2) (.sel 3))) input = some (.q (refs.map atoms)) := groupsF_correct D tr
  have hn : evF (.comp (.prim "null") (.sel 2)) prepared = some (tv refs.isEmpty) := by
    change prim "null" (.q (refs.map atoms)) = _
    rw [prim_null, List.isEmpty_map]
  refine .comp hd (u := prepared) (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl hs) (.cons hd
    (.pure hd rfl rfl) (.nil hd)))) (.when hd rfl hn (fun he => ?_) fun _ => ?_)
  · rw [List.isEmpty_iff.mp he, unguarded]
    exact .const hd
  let rs := asked names refs.flatten event.2
  let ws := ddS (rs.flatMap fun r => Subject.rowsAt role r.2 r.1)
  have hl : Ans defs reg lookup prepared (.q (rs.map fun r => Subject.probeO r.2 r.1)) := by
    have hc : evF (.comp (.prim "concat") (.sel 2)) prepared = some (atoms refs.flatten) := by
      have := prim_concat (refs.map (fun ks => ks.map Obj.a))
      simp only [List.map_map, ← List.map_flatten] at this
      exact this
    have ht : evF (.comp (.prim "tl") (.sel 3)) prepared = some (atoms event.2) :=
      prim_tl (.a event.1) (event.2.map Obj.a)
    rw [← probes_asked]
    exact probesF_run hd hq (groups_few size tr) short (.pure hd rfl hc) (.pure hd rfl ht)
  have read : Ans defs reg (.comp (.prim "app:roles") (.pair (.sel 1) lookup)) prepared (popObj ws) :=
    .comp hd (.pair hd (.pure (v := db) hd rfl rfl) hl) (Subject.probes_run hd hq h rs
      (fun r hr => by
        obtain ⟨⟨k, i⟩, x⟩ := r
        obtain ⟨_, hk, rfl, _⟩ := mem_asked.mp hr
        exact ⟨Nat.one_pos, stated k hk⟩) (Nat.lt_trans (few rs (nodup_asked _ _ _)) (by decide)))
  have same : holds refs event ws = holds refs event P := by
    refine frame fun k hk _ x hx => ⟨?_, ?_⟩
    · rintro ⟨f, hf, hfk, hfx⟩
      obtain ⟨r, _, hf⟩ := List.mem_flatMap.mp (mem_ddS.mp hf)
      exact ⟨f, ((Subject.mem_rowsAt h.heldAt).mp hf).1, hfk, hfx⟩
    · rintro ⟨f, hf, rfl, hfx⟩
      refine ⟨f, mem_ddS.mpr (List.mem_flatMap.mpr ⟨((f.1, 1), x), mem_asked.mpr ⟨hk, mapped f hf, rfl, hx⟩,
        (Subject.mem_rowsAt h.heldAt).mpr ⟨hf, rfl, ?_⟩⟩), rfl, hfx⟩
      rw [List.head?_eq_getElem?] at hfx
      simp [valueAt?, hfx]
  rw [← same]
  exact .comp hd (.cons hd (.pure (v := .q (refs.map atoms)) hd rfl rfl) (.cons hd (.pure (v := event.obj) hd rfl rfl)
    (.cons hd read (.nil hd)))) (.pure hd rfl (holdsF_correct refs event ws))

/-- **Which guards the transitions have**, and what those guards name: for each transition asked, every declaration of
it the store holds. -/
theorem declarationsF_run (h : Answered defs reg one many whole quote db w (· ∈ P) role all) (few : Few role)
    {names : List String} (guards : attaches ∈ names →
      (statement one (Subject.roleO (attaches, 2))).isSome ∧ w attaches = some 2)
    (named : references ∈ names → (statement one (Subject.roleO (references, 1))).isSome)
    (mapped : ∀ f ∈ P, f.1 ∈ names) (ts : List String) (once : ts.Nodup) :
    ∃ D, Ans defs reg (declarationsF names) (.q [db, atoms ts]) (popObj D) ∧ D.length < 2 ^ 31 ∧
      ∀ t ∈ ts, DeclaredAt P D t := by
  have ne : attaches ≠ references := by decide
  unfold declarationsF declarationsWith
  split
  · rename_i hn
    have absent (g t : String) : (attaches, [g, t]) ∉ P := fun h => by simp [mapped _ h] at hn
    exact ⟨[], .const hd, by decide, fun t _ => ⟨fun g => by simp [absent], fun g hg => absurd hg (absent g t)⟩⟩
  rename_i ha
  obtain ⟨said, pairs⟩ := guards (by simpa using ha)
  let at_ := fun (r : String × Nat) (xs : List String) => ddS ((xs.map fun x => (r, x)).flatMap fun r =>
    Subject.rowsAt role r.2 r.1)
  have probe : ∀ (k : String) (i : Nat) {ids : Form} {x : Obj} {xs : List String},
      evF (.sel 1) x = some db → Ans defs reg ids x (atoms xs) → xs.Nodup → 0 < i →
      (statement one (Subject.roleO (k, i))).isSome →
      Ans defs reg (.comp (.prim "app:roles") (.pair (.sel 1) (.comp (.prim "distl")
        (.pair (.pair (.const (.a k)) (.const (.n i))) ids)))) x (popObj (at_ (k, i) xs)) := by
    intro k i ids x xs h1 hids hx hi hs
    refine .comp hd (.pair hd (.pure hd rfl h1) (.comp hd (.pair hd (.pair hd (.const hd) (.const hd)) hids)
      (.pure hd rfl ?_))) (Subject.probes_run hd hq h (xs.map fun x => ((k, i), x)) (fun r hr => ?_)
        (Nat.lt_trans (few _ (nodup_at _ hx)) (by decide)))
    · rw [evF_prim, atoms, prim_distl, List.map_map, List.map_map]
      rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨hi, hs⟩
  have mem_at : ∀ {r : String × Nat} {xs : List String} {f : Fact},
      f ∈ at_ r xs ↔ f ∈ P ∧ f.1 = r.1 ∧ valueAt? f (some (r.2 - 1)) ∈ xs := by
    intro r xs f
    simp only [at_, mem_ddS, List.flatMap_map, List.mem_flatMap, Subject.mem_rowsAt h.heldAt]
    exact ⟨fun ⟨x, hx, hf, hk, hv⟩ => ⟨hf, hk, hv ▸ hx⟩, fun ⟨hf, hk, hv⟩ => ⟨_, hv, hf, hk, rfl⟩⟩
  have size : ∀ (r : String × Nat) {xs : List String}, xs.Nodup → (at_ r xs).length < 2 ^ 30 := fun r _ hx =>
    Nat.lt_of_le_of_lt (length_ddS_le _) (few _ (nodup_at r hx))
  let gs := at_ (attaches, 2) ts
  have first := probe attaches 2 (ids := .sel 2) (x := .q [db, atoms ts]) rfl (.pure hd rfl rfl) once (by decide) said
  have here : ∀ {t : String}, t ∈ ts → ∀ g, (attaches, [g, t]) ∈ gs ↔ (attaches, [g, t]) ∈ P := fun ht g =>
    mem_at.trans ⟨fun h => h.1, fun h => ⟨h, rfl, ht⟩⟩
  dsimp only
  split
  · rename_i hn
    have absent (g k : String) : (references, [g, k]) ∉ P := fun h => by simp [mapped _ h] at hn
    refine ⟨gs, first, Nat.lt_trans (size _ once) (by decide), fun t ht =>
        ⟨here ht, fun g _ k => ⟨fun hf => ?_, fun hf => absurd hf (absent g k)⟩⟩⟩
    exact absurd (mem_at.mp hf).2.1 ne.symm
  rename_i hr
  let ids := ddS (gs.map fun f => valueAt? f (some 0))
  have two : ∀ f ∈ gs, ∃ g t, f = (attaches, [g, t]) := by
    intro f hf
    obtain ⟨hP, hk, _⟩ := mem_at.mp hf
    obtain ⟨k, vs⟩ := f
    obtain rfl : k = attaches := hk
    have := (h.wide _ _ hP).symm.trans pairs
    match vs, this with
    | [g, t], _ => exact ⟨g, t, rfl⟩
  have hids : Ans defs reg (.comp (.prim "dedup") (.comp (.alpha (.sel 2)) (.sel 2))) (.q [db, popObj gs])
      (atoms ids) := by
    have : atoms ids = .q (dedupL ((gs.map fun f => valueAt? f (some 0)).map Obj.a)) := by rw [dedupL_atoms]; rfl
    rw [this]
    refine .dedup hd hq (.comp hd (.pure (v := popObj gs) hd rfl rfl) (.pure hd rfl ?_)) (by
      simpa using Nat.lt_trans (size (attaches, 2) once) (by decide : 2 ^ 30 < 2 ^ 62))
    rw [popObj, List.map_map]
    refine each_ev fun f hf => ?_
    obtain ⟨g, t, rfl⟩ := two f hf
    rfl
  have second := probe references 1 (x := .q [db, popObj gs]) rfl hids (nodup_ddS _) (by decide)
    (named (by simpa using hr))
  refine ⟨gs ++ at_ (references, 1) ids, .comp hd (.pair hd (.pure (v := db) hd rfl rfl) first)
    (.comp hd (.pair hd (.pure (v := popObj gs) hd rfl rfl) second) (.pure hd rfl ?_)), ?_, fun t ht => ⟨fun g => ?_,
      fun g hg k => ?_⟩⟩
  · rw [evF_prim, popObj, popObj, prim_concat2, popObj, List.map_append]
  · have h1 := size (attaches, 2) once
    have h2 := size (references, 1) (xs := ids) (nodup_ddS _)
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (by decide)
  · rw [List.mem_append, here ht]
    exact ⟨fun h => h.resolve_right fun h => ne (mem_at.mp h).2.1, .inl⟩
  · have hid : g ∈ ids := mem_ddS.mpr (List.mem_map.mpr ⟨_, (here ht g).mpr hg, rfl⟩)
    rw [List.mem_append]
    exact ⟨fun h => h.elim (fun h => absurd (mem_at.mp h).2.1 ne.symm) fun h => (mem_at.mp h).1,
      fun h => .inr (mem_at.mpr ⟨h, rfl, hid⟩)⟩

end
end Core.Serve.Guard
