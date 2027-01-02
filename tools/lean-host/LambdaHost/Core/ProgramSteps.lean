import LambdaHost.Core.DefinitionLayers
import LambdaHost.Core.SharedSteps

/-! # The definitions of an app as a program writes them

What the readings compile to is named as the order of the layers asks (layers_ordered), and each definition takes, as it is
written, what its form does and a number of its own besides (takes_made). So the bound of a write (write_steps) holds of the
program that a compile writes. -/
namespace Core.Change
open Mu Algebra Made Reach

/-- What the forms that come with the readings name: how a constraint tells its violations and which rows break it, and what
gives a fact besides the rules. -/
structure Source.Formed (D : Source) : Prop where
  checks : ∀ p ∈ D.refuse ++ D.warn, Names (· ∈ basic) p.2.tell ∧ ∀ o, p.2.only = some o → Names (· ∈ basic) o
  given : ∀ p ∈ D.given, Names (fun q => q ∈ basic ∨ q = "change:ask" ∨ q = "change:held") p.2

theorem mem_byKey {α : Type} {xs : List (String × α)} {k : String} {y : String × α} (h : y ∈ (byKey (·.1) xs).getD k []) : y ∈ xs := by
  rw [byKey_get] at h; exact (List.mem_filter.mp h).1

theorem Source.items_named {D : Source} : ∀ i ∈ D.items, i.Named := by
  intro i hi
  simp only [Source.items, List.mem_append, List.mem_map, List.mem_flatMap] at hi
  rcases hi with (⟨⟨a, n⟩, _, rfl⟩ | ⟨⟨word, cs, owed⟩, _, ⟨⟨h, c⟩, _, rfl⟩ | ⟨⟨g, o⟩, _, rfl⟩⟩) | ⟨⟨k, c⟩, _, rfl⟩
  · show tag ("fold " ++ a.head ++ " " ++ toString n) = _
    rw [String.append_assoc, String.append_assoc, tag_append (by decide)]; rfl
  · trivial
  · exact ⟨by rw [tag_append (by decide)]; rfl, by rw [tag_append (by decide)]; rfl⟩
  · trivial

/-- A definition of what is owed stands among the app's. -/
theorem Source.owes_item {D : Source} {word : String} {cs : List (String × Check)} {owed : List Owed} (h : (word, cs, owed) ∈ [(must, D.refuse, D.owed), (ought, D.warn, D.owing)])
    {p : String × Owed} (hp : p ∈ namedByWhat word owed) : Item.owed ("owes " ++ p.1) ("plays " ++ p.1) p.2 ∈ D.items := by
  simp only [Source.items, List.mem_append, List.mem_map, List.mem_flatMap]
  exact .inl (.inr ⟨_, h, .inr ⟨p, hp, rfl⟩⟩)

theorem Source.staged_only {D : Source} (f : D.Formed) {x : Nat × Join.JRule × Option Form} (hx : x ∈ D.staged) : ∀ o, x.2.2 = some o → Names (· ∈ basic) o := by
  intro o e
  simp only [Source.staged, List.mem_append, List.mem_map, List.mem_flatMap] at hx
  rcases hx with (⟨r, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨⟨s, cs⟩, hcs, ⟨h, c⟩, hc, ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩⟩
  · cases e
  · cases e
  · refine (f.checks (h, c) ?_).2 o e
    have hc := (List.mem_filter.mp hc).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcs
    rcases hcs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ hc
  · cases e

theorem Source.items_parts {D : Source} (f : D.Formed) :
    ∀ i ∈ D.items, ItemNames (fun p => (p ∈ basic ∨ p = "change:ask" ∨ p = "change:held") ∨ ∃ i ∈ D.items, ∃ d ∈ i.base, d.name = p) i := by
  have up : ∀ {g : Form}, Names (· ∈ basic) g → Names (fun p => (p ∈ basic ∨ p = "change:ask" ∨ p = "change:held") ∨ ∃ i ∈ D.items, ∃ d ∈ i.base, d.name = p) g :=
    fun h => h.up fun _ h => .inl (.inl h)
  have base : ∀ {word cs owed}, (word, cs, owed) ∈ [(must, D.refuse, D.owed), (ought, D.warn, D.owing)] → ∀ {p : String × Owed}, p ∈ namedByWhat word owed →
      (∃ i ∈ D.items, ∃ d ∈ i.base, d.name = "owes " ++ p.1) ∧ ∃ i ∈ D.items, ∃ d ∈ i.base, d.name = "plays " ++ p.1 := fun h _ hp =>
    ⟨⟨_, Source.owes_item h hp, _, List.mem_cons_self, rfl⟩, ⟨_, Source.owes_item h hp, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩
  intro i hi
  have hi' := hi
  simp only [Source.items, List.mem_append, List.mem_map, List.mem_flatMap] at hi
  rcases hi with (⟨⟨a, n⟩, _, rfl⟩ | ⟨⟨word, cs, owed⟩, hw, ⟨⟨h, c⟩, hc, rfl⟩ | ⟨⟨g, o⟩, hg, rfl⟩⟩) | ⟨⟨k, c⟩, _, rfl⟩
  · trivial
  · refine up (f.checks (h, c) ?_).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    rcases hw with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ hc
  · exact .inr (base hw hg).2
  · refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hy := mem_byKey hy
      simp only [Source.saids, List.mem_append, List.mem_flatMap] at hy
      rcases hy with ⟨⟨s, word, owed⟩, hw, ⟨g, o⟩, hg, ⟨f', j⟩, _, hy⟩ | ⟨⟨n, r, only⟩, hr, hy⟩
      · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
        refine .inr ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
        rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact (base (List.mem_cons_self) hg).1
        · exact (base (List.mem_cons_of_mem _ List.mem_cons_self) hg).1
      · split at hy
        · obtain ⟨l, _, hy⟩ := List.mem_flatMap.mp hy
          split at hy
          · cases hy
          · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
            exact fun o e => up (Source.staged_only f hr o e)
        · cases hy
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hy := mem_byKey hy
      simp only [Source.denieds, List.mem_append, List.mem_flatMap] at hy
      rcases hy with (⟨⟨s, word, owed⟩, _, ⟨g, o⟩, _, ⟨h', n', k', j⟩, _, hy⟩ | ⟨⟨n, r, only⟩, hr, hy⟩) | ⟨⟨n, l, q⟩, _, hy⟩
      · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy; trivial
      · split at hy
        · obtain ⟨⟨l, q⟩, _, hy⟩ := List.mem_flatMap.mp hy
          split at hy
          · cases hy
          · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
            exact fun o e => up (Source.staged_only f hr o e)
        · cases hy
      · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
        exact fun o e => by cases e
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hy := mem_byKey hy
      simp only [Source.agains, List.mem_append, List.mem_flatMap] at hy
      rcases hy with (⟨⟨a, n⟩, _, hy⟩ | ⟨r, _, hy⟩) | hy
      · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy; trivial
      · split at hy
        · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy; exact fun o e => by cases e
        · cases hy
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
        exact (f.given g hg).up fun _ h => .inl h

/-- **The definitions of any app stand in order.** -/
theorem Source.ordered {D : Source} (f : D.Formed) (more times : String → Nat) : (D.layers more times).Ordered :=
  layers_ordered Source.items_named (Source.items_parts f)

/-! ## What a compile writes -/

/-- A program holds what the compile writes of a source: each definition, by its name, takes at most twice what it was given
as does, as the text that the census prints is proved to (serve_takes), and what makes the functions of a kind stands. -/
structure Source.In (D : Source) (defs : Defs) (reg : Reg) : Prop where
  written : ∀ p ∈ D.definitions, Takes defs reg p.1 (p.2 ()) 0 2
  made : defs["MADE"]? = some L.MADE

open Classical in
/-- What a definition takes beside its form, as it is written. -/
noncomputable def besides (defs : Defs) (reg : Reg) (d : Made.Said) : Nat :=
  if h : ∃ a, Takes defs reg d.name (d.means ()).toV a 2 then choose h else 0
theorem besides_takes {defs : Defs} {reg : Reg} {d : Made.Said} (h : ∃ a, Takes defs reg d.name (d.means ()).toV a 2) :
    Takes defs reg d.name (d.means ()).toV (besides defs reg d) 2 := by
  unfold besides; rw [dite_eq_left h]; exact Classical.choose_spec h

theorem Takes.more {defs : Defs} {reg : Reg} {k : String} {g : V} {a a' b : Nat} (h : Takes defs reg k g a b) (le : a ≤ a') : Takes defs reg k g a' b := fun x v j hs => by
  obtain ⟨i, hi, e⟩ := h x v j hs; exact ⟨i, by omega, e⟩

theorem Source.follow_mem (D : Source) : ∀ p ∈ [("change:ask", fun _ => askF.toV), ("change:held", fun _ => heldF.toV), ("change:doubt", fun (_ : Unit) => whileNew (doubtF (D.apart.map (·.1)))),
    ("change:gain", fun _ => whileNew (gainF (D.apart.map (·.1)))), ("change:follow", fun _ => followV (D.apart.map (·.1)))], p ∈ D.following := fun p h => by
  unfold Source.following
  refine List.mem_append_left _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

section
variable {defs : Defs} {reg : Reg} (hB : OnBase defs) {D : Source} (w : D.In defs reg)

include w in
theorem Source.In.follows {k : String} {v : Unit → V} (h : (k, v) ∈ D.following) : Takes defs reg k (v ()) 0 2 := w.written (k, v) (List.mem_append_right _ h)

include w in
theorem Source.In.kind (k : Made.Kind) : Takes defs reg k.name k.maker.toV 0 2 :=
  Source.In.follows w (List.mem_append_right _ (List.mem_map.mpr ⟨k, k.mem_all, rfl⟩))

include w in
/-- The definitions that follow a change, whatever the app. -/
theorem Source.In.five : Takes defs reg "change:ask" askF.toV 0 2 ∧ Takes defs reg "change:held" heldF.toV 0 2 ∧
    Takes defs reg "change:doubt" (whileNew (doubtF (D.apart.map (·.1)))) 0 2 ∧ Takes defs reg "change:gain" (whileNew (gainF (D.apart.map (·.1)))) 0 2 ∧
    Takes defs reg "change:follow" (followV (D.apart.map (·.1))) 0 2 := by
  have m := fun p h => w.written p (List.mem_append_right _ (D.follow_mem p h))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at m
  exact m

include hB w

/-- Each definition of a fact type, as it is written, takes twice what its form does at most, and a number of its own. -/
theorem Source.In.said {i : Item} (hi : i ∈ D.items) {d : Made.Said} (hd : d ∈ i.said) : ∃ a, Takes defs reg d.name (d.means ()).toV a 2 := by
  have h : Takes defs reg d.name d.value 0 2 := w.written (d.name, fun _ => d.value) (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨d, hd, rfl⟩⟩))
  have s := i.said_sound d hd
  unfold Said.value at h
  split at h
  · rename_i k o e
    exact takes_kind hB.baseDefs hB.coreDefs w.made h (Source.In.kind w k) k.pure (s k o e)
  · exact ⟨0, h⟩

/-- **The program's definitions take what the layers say**, each with a number that the program alone fixes. -/
theorem Source.In.takes : ∃ more : String → Nat, (∀ d ∈ (D.layers more fun _ => 2).mids.flatten, Takes defs reg d.name d.form.toV d.more d.times) ∧
    ∀ d ∈ (D.layers more fun _ => 2).top, Takes defs reg d.name (form "WHILE" [(someAt 2).toV, d.form.toV]) d.more d.times := by
  have key : ∃ more : String → Nat, (∀ n, 1 ≤ more n) ∧ ∀ i ∈ D.items, ∀ e ∈ i.said, Takes defs reg e.name (e.means ()).toV (more e.name) 2 :=
    ⟨fun n => (((D.items.flatMap (·.said)).filter (·.name == n)).map (besides defs reg)).sum + 1, fun _ => Nat.le_add_left _ _, fun i hi e he =>
      Takes.more (besides_takes (Source.In.said hB w hi he (reg := reg)))
        (Nat.le_succ_of_le (sum_ge (g := besides defs reg) (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i, hi, he⟩, beq_self_eq_true _⟩)))⟩
  obtain ⟨more, some_, item⟩ := key
  refine ⟨more, fun d hd => ?_, fun d hd => ?_⟩
  · have one : ∀ {n : String} {f : Form}, Takes defs reg n f.toV 0 2 → Takes defs reg n f.toV (more n) 2 := fun h => Takes.more h (Nat.zero_le _)
    simp only [Source.layers, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hd
    rcases hd with hd | hd | hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact one (Source.In.five w).1
      · obtain rfl := List.mem_singleton.mp hd
        exact one (Source.In.five w).2.1
    · obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact item i hi e (i.base_rest ▸ List.mem_append_left _ he)
    · obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact item i hi e (i.base_rest ▸ List.mem_append_right _ he)
  · have loop : ∀ e : Written, Takes defs reg e.name (whileNew e.form) 0 2 → e.more = more e.name → e.times = 2 →
        Takes defs reg e.name (form "WHILE" [(someAt 2).toV, e.form.toV]) e.more e.times := fun e h m o => by
      rw [m, o]; exact Takes.more h (Nat.zero_le _)
    have hd' : d = ⟨"change:doubt", doubtF (D.apart.map (·.1)), more "change:doubt", 2⟩ ∨ d = ⟨"change:gain", gainF (D.apart.map (·.1)), more "change:gain", 2⟩ := by
      simpa only [Source.layers, List.mem_cons, List.not_mem_nil, or_false] using hd
    refine loop d ?_ ?_ ?_
    · rcases hd' with e | e
      · rw [e]; exact (Source.In.five w).2.2.1
      · rw [e]; exact (Source.In.five w).2.2.2.1
    · rcases hd' with e | e <;> rw [e]
    · rcases hd' with e | e <;> rw [e]

set_option linter.unusedVariables false in
/-- **How long the program that a compile writes takes to find what follows a change is bounded by the app and by what the
change reaches.** Each definition of the program has a number of its own (more), which no operand and no fact changes. With
these, and whatever the store and the change are, the program answers what the change takes from the model and what it adds,
in no more steps than stepsK. Of the store it names its pace: how many steps a lookup takes and how much its answer holds, by
the values that are asked. Of the change it names how many facts it can reach and how much the longest holds (B, u). How many
facts the store holds stands nowhere in it, unless the app reads a fact type as a whole (Source.asks tells). -/
theorem program_steps (fm : D.Formed) : ∃ more : String → Nat, ∀ (ord : D.Ordered) (ap : D.Apart)
    (wf : ∀ p ∈ D.folds, p.1.WF) {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
    {O E M M0 : Fact → Prop} {F U W : List Fact} {gives : St → Form → List Fact → List Fact} {By : St → Form → Fact → Prop}
    {Pl : String × Option Nat → Prop} {store : Obj} {w : String → Option Nat} {P : Reach.Pace} {B u lim : Nat} (a : Looked defs reg P Pl store w O role all) (hF : ∀ f, f ∈ F ↔ O f)
    (asks : D.Asks Pl) (giv : D.Gives O E M M0 gives By) (closed : D.Closed O U W) (top : B ≤ 2 ^ 52)
    (room : D.Room role all (D.family role all O E F gives) U W B)
    (given : D.Given (paying defs reg (D.tariff more (fun _ => 2) P (mass store) B u lim) B (Source.heldM (mass store) B u lim)) store gives U B)
    (small : ∀ f ∈ U, mass f.obj ≤ u) (high : ∀ k, D.level k < lim) (limits : lim < 2 ^ 59) {E0 : Fact → Prop} {S : St}
    (before : ∀ x, S.holds O x ↔ M0 x) (old : D.app.Model E0 M0) (new : D.app.Model E M) (hS : ∀ x ∈ S.2, x ∈ U) (hS0 : ∀ x ∈ S.1, x ∈ U)
    (fewU : U.length < B) (fewW : W.length < B) (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) {L G : List Fact} (fewL : L.length < 2 * B)
    (once : G.Nodup) (hL : ∀ x, x ∈ L ↔ E0 x ∧ ¬ E x) (hG : ∀ x, x ∈ G ↔ E x ∧ ¬ E0 x) (hU : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U),
    ∃ (lost gained : List Fact) (n : Nat), n ≤ 2 * D.stepsK more (fun _ => 2) P (mass store) B u lim ∧
      Steps.Steps defs reg (.s "change:follow") (Obj.q [stateO store S.1 S.2, popObj L, popObj G]).toV (Obj.q [popObj lost, popObj gained]).toV n ∧
      gained.Nodup ∧ (∀ x, x ∈ lost ↔ M0 x ∧ ¬ M x) ∧ ∀ x, x ∈ gained ↔ M x ∧ ¬ M0 x := by
  obtain ⟨more, t1, t2⟩ := Source.In.takes hB w (reg := reg)
  refine ⟨more, fun ord ap wf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a hF asks giv closed top room given small high limits _ _ before old new hS hS0 fewU fewW fewS fewS' _ _ fewL once hL hG hU => ?_⟩
  obtain ⟨lost, gained, n, le, run, rest⟩ := write_steps hB (Source.ordered fm more _) t1 t2 ord ap wf a hF asks giv closed top room given small high limits
    before old new hS hS0 fewU fewW fewS fewS' fewL once hL hG hU
  obtain ⟨m, hm, run⟩ := (Source.In.five w).2.2.2.2 _ _ _ run
  exact ⟨lost, gained, m, by omega, run, rest⟩

end

end Core.Change
