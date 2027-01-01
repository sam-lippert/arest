import LambdaHost.Core.WriteCommands
/-
A TRIGGER JUDGED AGAIN. A fact that triggers a Transition moves an instance only where the Status it stands in has such a
Transition and its guards hold then. One that arrived before its time stays in the population and has moved nothing.
replay [instance] states such facts of an instance again, and no others: each trigger the store holds of it, by none of
whose Transitions it has moved (mem_waiting). What they come to is what stating them comes to (replayF_run), in one
judged step, so they move the instance in the order of its machine as facts said together do.

It is asked for, since nothing says by itself that a time has come. What the store knows of a move is the Transition
that was passed, and not by which fact. So where an instance has moved by a Transition of a fact type, a later fact of
that type is taken to have been judged, and is not stated again.
-/
namespace Core.Serve
open Mu Algebra Publication Reach

/-- The facts held that name one of xs in a role. -/
def naming (role : String → Nat → List String → List (List String)) (k : String) (i : Nat) (xs : List String) :
    List Fact := ddS ((xs.map fun x => ((k, i), x)).flatMap fun r => Subject.rowsAt role r.2 r.1)

/-- The instances that have passed one of these Transitions. -/
def gone (trs : List String) (ps : List Fact) : List String :=
  (ps.filter fun f => trs.contains (valueAt? f (some 1))).map fun f => valueAt? f (some 0)

def waitingAt (role : String → Nat → List String → List (List String)) (xs : List String) (ps : List Fact) (t : Trigger) :
    List Fact := (naming role t.k t.i xs).filter fun f => !(gone t.trs ps).contains (valueAt? f (some (t.i - 1)))

def waiting (role : String → Nat → List String → List (List String)) (passed : String) (ts : List Trigger)
    (xs : List String) : List Fact := ddS (ts.flatMap (waitingAt role xs (naming role passed 1 xs)))

section
variable {defs : Defs} {reg : Reg} {one many whole : List Obj} {quote : String → String} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}

theorem mem_naming (h : Answered defs reg one many whole quote db w O role all) {k : String} {i : Nat} {xs : List String}
    {f : Fact} : f ∈ naming role k i xs ↔ O f ∧ f.1 = k ∧ valueAt? f (some (i - 1)) ∈ xs := by
  simp only [naming, mem_ddS, List.flatMap_map, List.mem_flatMap, Subject.mem_rowsAt h.heldAt]
  exact ⟨fun ⟨x, hx, hf, hk, hv⟩ => ⟨hf, hk, hv ▸ hx⟩, fun ⟨hf, hk, hv⟩ => ⟨_, hv, hf, hk, rfl⟩⟩

theorem not_contains {l : List String} {x : String} : (!l.contains x) = true ↔ x ∉ l := by simp

/-- **What waits.** The facts held that name one of the instances in a trigger's role, where that instance has passed none
of the trigger's Transitions. -/
theorem mem_waiting (h : Answered defs reg one many whole quote db w O role all) {passed : String} (two : w passed = some 2)
    {ts : List Trigger} {xs : List String} {f : Fact} :
    f ∈ waiting role passed ts xs ↔ O f ∧ ∃ t ∈ ts, f.1 = t.k ∧ ∃ x ∈ xs, valueAt? f (some (t.i - 1)) = x ∧
      ∀ tr ∈ t.trs, ¬ O (passed, [x, tr]) := by
  simp only [waiting, waitingAt, mem_ddS, List.mem_flatMap, List.mem_filter, mem_naming h, not_contains]
  constructor
  · rintro ⟨t, ht, ⟨hf, hk, hx⟩, hg⟩
    refine ⟨hf, t, ht, hk, _, hx, rfl, fun tr htr hp => hg ?_⟩
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨(mem_naming h).mpr ⟨hp, rfl, hx⟩, by simpa [valueAt?] using htr⟩, rfl⟩
  · rintro ⟨hf, t, ht, hk, x, hx, rfl, none_⟩
    refine ⟨t, ht, ⟨hf, hk, hx⟩, fun hg => ?_⟩
    obtain ⟨⟨k, vs⟩, hp, he⟩ := List.mem_map.mp hg
    obtain ⟨hp, htr⟩ := List.mem_filter.mp hp
    obtain ⟨ho, rfl, _⟩ := (mem_naming h).mp hp
    have := (h.wide _ _ ho).symm.trans two
    match vs, this with
    | [y, tr], _ =>
      have hy : y = valueAt? f (some (t.i - 1)) := he
      exact none_ tr (by simpa [valueAt?] using htr) (hy ▸ ho)

end

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- The facts of several forms, one after the other. -/
theorem Ans.cat {x : Obj} : ∀ fs : List (Form × List Fact), (∀ f ∈ fs, Ans defs reg f.1 x (popObj f.2)) →
    Ans defs reg (catF (fs.map Prod.fst)) x (popObj (fs.flatMap Prod.snd))
  | [], _ => .const hd
  | f :: fs, h => .comp hd (.pair hd (h f (by simp)) (Ans.cat fs fun g hg => h g (by simp [hg])))
      (.pure hd rfl (by rw [evF_prim, popObj, popObj, prim_concat2, ← List.map_append]; rfl))

variable (hq : DedupSpec defs reg) {one many whole : List Obj} {quote : String → String} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}
include hq

/-- What a role is read by: each instance with it. -/
theorem namingF_run (h : Answered defs reg one many whole quote db w O role all) {k : String} {i : Nat} (hi : 0 < i)
    (said : (statement one (Subject.roleO (k, i))).isSome) {xs : List String} {more : List Obj}
    (small : ((xs.map fun x => ((k, i), x)).flatMap fun r => Subject.rowsAt role r.2 r.1).length < 2 ^ 62) :
    Ans defs reg (namingF k i) (.q (db :: atoms xs :: more)) (popObj (naming role k i xs)) := by
  refine .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.pure hd rfl ?_))
    (Subject.probes_run hd hq h (xs.map fun x => ((k, i), x)) (fun r hr => ?_) small)
  · rw [evF_comp, show evF (.pair (.pair (.const (.a k)) (.const (.n i))) (.sel 2)) (.q (db :: atoms xs :: more)) =
      some (.q [.q [.a k, .n i], .q (xs.map .a)]) from rfl, Option.bind_some, evF_prim, prim_distl, List.map_map,
      List.map_map]
    rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨hi, said⟩

omit hd hq in
/-- The members a test answers T of, where it answers of each. -/
theorem evF_keep {α : Type} {p : Form} {b : α → Bool} {enc : α → Obj} {P : List α}
    (hp : ∀ f ∈ P, evF p (enc f) = some (tv (b f))) :
    evF (.filter p) (.q (P.map enc)) = some (.q ((P.filter b).map enc)) := by
  rw [evF_filter]
  · rw [List.filter_map]
    congr 3
    exact List.filter_congr fun f hf => by simp [hp f hf, holds_tv]
  · intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    rw [hp f hf]
    rfl

omit hd hq in
theorem evF_gone {trs : List String} {ps : List Fact} (two : ∀ f ∈ ps, f.2.length = 2) {a b : Obj} :
    evF (goneF trs) (.q [a, b, popObj ps]) = some (atoms (gone trs ps)) := by
  have parts : ∀ f ∈ ps, ∃ k x t, f = (k, [x, t]) := by
    rintro ⟨k, vs⟩ hf
    match vs, two _ hf with
    | [x, t], _ => exact ⟨k, x, t, rfl⟩
  have kept : evF (.filter (.comp (.prim "member") (.pair (.sel 3) (.const (atoms trs))))) (.q (ps.map Fact.obj)) =
      some (.q ((ps.filter fun f => trs.contains (valueAt? f (some 1))).map Fact.obj)) :=
    evF_keep fun f hf => by
      obtain ⟨k, x, t, rfl⟩ := parts f hf
      exact member_atoms t trs
  rw [goneF, evF_comp, evF_comp, show evF (.sel 3) (.q [a, b, popObj ps]) = some (.q (ps.map Fact.obj)) from rfl,
    Option.bind_some, kept, Option.bind_some, gone, atoms, List.map_map]
  refine each_ev fun f hf => ?_
  obtain ⟨k, x, t, rfl⟩ := parts f (List.mem_filter.mp hf).1
  rfl

theorem waitingAtF_run (h : Answered defs reg one many whole quote db w O role all) {t : Trigger} {xs : List String}
    {ps : List Fact} (two : ∀ f ∈ ps, f.2.length = 2) (hi : 0 < t.i)
    (said : (statement one (Subject.roleO (t.k, t.i))).isSome) {n : Nat} (wide : w t.k = some n) (hn : t.i ≤ n)
    (small : ((xs.map fun x => ((t.k, t.i), x)).flatMap fun r => Subject.rowsAt role r.2 r.1).length < 2 ^ 62) :
    Ans defs reg (waitingAtF t) (.q [db, atoms xs, popObj ps]) (popObj (waitingAt role xs ps t)) := by
  let held := naming role t.k t.i xs
  let left := gone t.trs ps
  let enc := fun f : Fact => Obj.q [f.obj, atoms left]
  have both : Ans defs reg (.comp (.prim "distr") (.pair (namingF t.k t.i) (goneF t.trs))) (.q [db, atoms xs, popObj ps])
      (.q (held.map enc)) :=
    .comp hd (.pair hd (namingF_run hd hq h hi said small) (.pure hd rfl (evF_gone two)))
      (.pure hd rfl (by rw [evF_prim, popObj, prim_distr, List.map_map]; rfl))
  have at_ : ∀ f ∈ held, evF (.comp (.sel (t.i + 1)) (.sel 1)) (enc f) = some (.a (valueAt? f (some (t.i - 1)))) := by
    intro f hf
    obtain ⟨ho, hk, _⟩ := (mem_naming h).mp hf
    have hw : f.2.length = n := Option.some.inj ((h.wide f.1 f.2 ho).symm.trans (hk ▸ wide))
    have hl : t.i - 1 < f.2.length := by omega
    obtain ⟨j, hj⟩ : ∃ j, t.i = j + 1 := ⟨t.i - 1, by omega⟩
    rw [evF_comp, show evF (.sel 1) (enc f) = some f.obj from rfl, Option.bind_some, Fact.obj, evF_sel]
    simp only [hj, Nat.add_sub_cancel, List.getElem?_cons_succ, List.getElem?_map, valueAt?, Option.bind_some]
    rw [hj, Nat.add_sub_cancel] at hl
    simp [List.getElem?_eq_getElem hl]
  have kept : evF (.filter (.comp (.prim "not") (.comp (.prim "member")
      (.pair (.comp (.sel (t.i + 1)) (.sel 1)) (.sel 2))))) (.q (held.map enc)) =
        some (.q ((waitingAt role xs ps t).map enc)) :=
    evF_keep fun f hf => by
      rw [evF_comp, evF_comp, evF_pair, at_ f hf, Option.bind_some, show evF (.sel 2) (enc f) = some (atoms left) from rfl,
        Option.bind_some, Option.bind_some, atoms, evF_prim, member_atoms, Option.bind_some]
      cases left.contains (valueAt? f (some (t.i - 1))) <;> rfl
  refine .comp hd (.comp hd both (.pure hd (by simp [Form.usesDedup]) kept)) (.pure hd rfl ?_)
  rw [popObj]
  exact each_ev fun f _ => rfl

/-- What a read of a role for each instance asks the store for. -/
def asked (role : String → Nat → List String → List (List String)) (xs : List String) (k : String) (i : Nat) :
    List Fact := (xs.map fun x => ((k, i), x)).flatMap fun r => Subject.rowsAt role r.2 r.1

/-- Whether the core has the statements that the triggers and the passages are read by, each role one its fact type has. -/
structure Ready (one : List Obj) (w : String → Option Nat) (passed : String) (ts : List Trigger) : Prop where
  two : w passed = some 2
  once : (statement one (Subject.roleO (passed, 1))).isSome
  at_ : ∀ t ∈ ts, 0 < t.i ∧ (statement one (Subject.roleO (t.k, t.i))).isSome ∧ ∃ n, w t.k = some n ∧ t.i ≤ n

theorem waitingF_run (h : Answered defs reg one many whole quote db w O role all) {passed : String} {ts : List Trigger}
    (r : Ready one w passed ts) {xs : List String} (few : ∀ k i, (asked role xs k i).length < 2 ^ 62)
    (small : (ts.flatMap (waitingAt role xs (naming role passed 1 xs))).length < 2 ^ 62) :
    Ans defs reg (waitingF passed ts) (.q [db, atoms xs]) (popObj (waiting role passed ts xs)) := by
  let ps := naming role passed 1 xs
  have two : ∀ f ∈ ps, f.2.length = 2 := fun f hf => by
    obtain ⟨ho, hk, _⟩ := (mem_naming h).mp hf
    exact Option.some.inj ((h.wide f.1 f.2 ho).symm.trans (hk ▸ r.two))
  have read : Ans defs reg (listF [.sel 1, .sel 2, namingF passed 1]) (.q [db, atoms xs])
      (.q [db, atoms xs, popObj ps]) :=
    .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd
      (namingF_run hd hq h (by decide) r.once (few _ _)) (.nil hd)))
  have each := Ans.cat hd (reg := reg) (x := .q [db, atoms xs, popObj ps]) (ts.map fun t => (waitingAtF t, waitingAt role xs ps t))
    (fun f hf => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
      obtain ⟨hi, said, n, wide, hn⟩ := r.at_ t ht
      exact waitingAtF_run hd hq h two hi said wide hn (few _ _))
  rw [List.map_map, List.flatMap_map] at each
  have : popObj (waiting role passed ts xs) = .q (dedupL ((ts.flatMap (waitingAt role xs ps)).map Fact.obj)) := by
    rw [dedupL_emb fun _ _ => obj_inj]; rfl
  rw [this]
  exact .dedup hd hq (.comp hd read each) (by simpa using small)

/-- **replay** of one instance, or of several, comes to what stating the triggers that wait comes to. -/
theorem replayF_run {A : App} (h : Answered defs reg one many whole quote db w O role all) (atom : defs["atom"]? = none)
    (r : Ready one w A.passed A.triggers) (who : String) {xs : List String} {given : Obj}
    (hg : given = atoms xs ∨ ∃ x, given = .a x ∧ xs = [x]) (few : ∀ k i, (asked role xs k i).length < 2 ^ 62)
    (small : (A.triggers.flatMap (waitingAt role xs (naming role A.passed 1 xs))).length < 2 ^ 62) :
    Den defs reg (replayF A).toV (Obj.q [db, .a who, .q [given]]).toV =
      change defs reg db (waiting role A.passed A.triggers xs) [] := by
  have ids : Ans defs reg (.cond (.comp (.prim "atom") (argF 1)) (listF [argF 1]) (argF 1))
      (.q [db, .a who, .q [given]]) (atoms xs) := by
    have of : Den defs reg (Form.comp (.prim "atom") (argF 1)).toV (Obj.q [db, .a who, .q [given]]).toV =
        Den defs reg (.s "atom") given.toV := Den_after hd (u := given) (.pure hd rfl rfl)
    show Den defs reg (form "COND" [_, _, _]) _ = _
    rw [Den_cond defs reg hd.base.cond, of]
    rcases hg with rfl | ⟨x, rfl, rfl⟩
    · rw [show Den defs reg (.s "atom") (atoms xs).toV = some Mu.F from Den_native atom (by decide) rfl]
      exact Ans.pure hd (f := argF 1) rfl rfl
    · rw [show Den defs reg (.s "atom") (Obj.a x).toV = some Mu.T from Den_native atom (by decide) rfl]
      exact Ans.pure hd (f := listF [argF 1]) rfl rfl
  have both : Ans defs reg (.pair dbF (.cond (.comp (.prim "atom") (argF 1)) (listF [argF 1]) (argF 1)))
      (.q [db, .a who, .q [given]]) (.q [db, atoms xs]) := .pair hd (.pure hd rfl rfl) ids
  refine Den_after hd (u := .q [db, popObj (waiting role A.passed A.triggers xs), popObj []]) ?_
  exact .comp hd both (.cons hd (.pure hd rfl rfl) (.cons hd (waitingF_run hd hq h r few small)
    (.cons hd (.pure hd rfl rfl) (.nil hd))))
end
end Core.Serve
