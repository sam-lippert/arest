import Ast.Says.Kinds
import Ast.Talk
/-! What holds of an app that compile accepts, and of every state after it. What the theorems on paths and kinds assume is what compile checks and
what a step keeps, so of an app and its states nothing is left to assume. -/
namespace Ast
open Sq

/-! ### The state: a step stores in FILE, and every relation there is one that was made by `store` -/

/-- The relations of a population. -/
structure Kept (file : Store) : Prop where
  good : file.Good
  all : ∀ t, (file.at' t).asStore.Good

theorem at_store {s : Store} (g : s.Good) (k x j : Ob) : (s.store k x).at' j = if j.key = k.key then x else s.at' j := Cells.fetch_store g .nil k x j
theorem kept_empty : Kept .empty := ⟨Cells.good_empty, fun t => by
  rw [show Cells.at' .empty t = .nil from Cells.fetch_none Cells.good_empty fun x h => by simp [Cells.At, Cells.empty, Tree.toList, Tree.into] at h]
  exact Cells.good_empty⟩
theorem kept_store {file : Store} (h : Kept file) (t : Ob) {r : Store} (g : r.Good) : Kept (file.store t (.ofStore r)) :=
  ⟨(Cells.good_store h.good _ _).1, fun t' => by rw [at_store h.good]; split; exact g; exact h.all t'⟩
theorem kept_row {file : Store} (h : Kept file) (t k x : Ob) : Kept (file.store t (.ofStore ((file.at' t).asStore.store k x))) :=
  kept_store h t (Cells.good_store (h.all t) _ _).1

theorem kept_fold {α : Type} {f : Store → α → Store} (step : ∀ file x, Kept file → Kept (f file x)) (xs : List α) : ∀ {file : Store}, Kept file → Kept (Sq.fold f file xs) := by
  simp only [fold_eq]
  induction xs with
  | nil => exact fun h => h
  | cons x xs ih => exact fun h => ih (step _ x h)

theorem kept_add {file : Store} (h : Kept file) (o : Ob) (vs : List Ob) : Kept (addFact file o vs) := by
  unfold addFact
  dsimp only
  split
  · exact kept_row h _ _ _
  · exact kept_row h _ _ _
theorem kept_drop {file : Store} (h : Kept file) (o : Ob) (vs : List Ob) : Kept (dropFact file o vs) := by
  unfold dropFact
  exact kept_fold (fun file c h => kept_row h _ _ _) _ h

theorem kept_resolve {w : World} (h : Kept w.file) (changes : List Ob) : Kept (resolve w changes).file := by
  have go : ∀ {f : Course → Ob → Course} (_ : ∀ c x, Kept c.file → Kept (f c x).file) (xs : List Ob) (c : Course), Kept c.file → Kept (Sq.fold f c xs).file := by
    intro f step xs
    simp only [fold_eq]
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun c h => ih _ (step c x h)
  unfold resolve
  dsimp only
  refine go (fun c x h => ?_) _ _ (go (fun c x h => ?_) _ _ h)
  all_goals
    split
    · exact h
    · split
      · exact kept_add h _ _
      · exact kept_drop h _ _

theorem derive_file (now before : World) (feeds checks : Store) : ∀ (k : Nat) (c : Course), (derive now before feeds checks k c).file = c.file
  | 0, _ => rfl
  | k + 1, c => by
    simp only [derive]
    split
    · rfl
    · rw [derive_file now before feeds checks k]

theorem kept_step {d : Store} (h : Kept (world d).file) (changes : List Ob) : Kept (step d changes).file := by
  unfold step
  dsimp only
  split
  · exact h
  · split
    · exact h
    · split
      · rw [derive_file]; exact kept_resolve h changes
      · exact h

/-! ### What compile checks is of the definitions and the schema alone -/

theorem look_same (w : World) (f o : Store) (k : Ob) : World.look { w with file := f, old := o } k = w.look k := rfl
theorem pickLeg_same (w : World) (f o : Store) (e : Ob) : ∀ legs, pickLeg { w with file := f, old := o } e legs = pickLeg w e legs
  | [] => rfl
  | leg :: legs => by simp only [pickLeg, look_same, pickLeg_same w f o e legs]; rfl
theorem plan_same (w : World) (f o : Store) : ∀ k path e, plan { w with file := f, old := o } k path e = plan w k path e
  | 0, _, _ => rfl
  | k + 1, path, e => by simp only [plan, look_same, pickLeg_same, plan_same w f o k]
theorem able_same (w : World) (f o : Store) : ∀ deep, ableTo { w with file := f, old := o } deep = ableTo w deep
  | 0 => rfl
  | deep + 1 => by funext path e; simp only [ableTo, look_same, plan_same, able_same w f o deep]

theorem asks_same (w : World) (f o : Store) (x : Ob) : asks x { w with file := f, old := o } = asks x w := by
  have types : ∀ p, World.typesOf { w with file := f, old := o } p = w.typesOf p := fun _ => rfl
  have fill : ∀ n ks a, filling { w with file := f, old := o } n ks a = filling w n ks a := fun _ _ _ => rfl
  have apart' : ∀ these, apart { w with file := f, old := o } these = apart w these := by
    intro these; induction these with
    | nil => rfl
    | cons a rest ih => simp only [apart, ih, types, fill]
  simp only [asks, uniquenessAsks, mandatoryAsks, oneAsks, irreflexiveAsks, neverAsks, subsetAsks, exclusionAsks, eitherAsks, amongAsks, subsetOf, someOf, types, fill,
    apart', asks.other]
theorem formed_same (w : World) (f o : Store) (x : Ob) : formed x { w with file := f, old := o } = formed x w := rfl

theorem works_same (w : World) (f o : Store) (path : List Ob) (n : Nat) : works { w with file := f, old := o } path n = works w path n := by
  simp only [works, World.able, able_same]
theorem faults_same (w : World) (f o : Store) : faults { w with file := f, old := o } = faults w := by
  have rule : ∀ s, ruleHolds { w with file := f, old := o } s = ruleHolds w s := fun s => by simp only [ruleHolds, look_same, works_same]
  have con : ∀ s, constraintHolds { w with file := f, old := o } s = constraintHolds w s := fun s => by
    simp only [constraintHolds, look_same, works_same, asks_same, formed_same]
  simp only [faults, rule, con, look_same]

/-! ### Sound: compile gives it, and whatever is said to the app keeps it -/

structure Sound (d : Store) : Prop where
  cells : d.Good
  kept : Kept (world d).file
  checked : faults (world d) = []

theorem name_ne {a b : String} (h : a ≠ b) : (Ob.ofText a).key ≠ (Ob.ofText b).key := by
  intro e
  have out : ∀ s : String, (match (Ob.ofText s).key with | .num n => toString n | .text t => t) = s := by
    intro s
    simp only [Ob.ofText, Ob.key]
    split <;> rename_i k <;> split at k
    · split at k <;> simp_all
    · simp at k
    · split at k <;> simp_all
    · simpa using k.symm
  rw [← out a, ← out b, e] at h
  exact h rfl
/-- A cell that is none of the schema's keeps what the app is. -/
theorem sound_store {d : Store} (s : Sound d) {k : String} {x : Ob} (h1 : k ≠ "DEFS") (h2 : k ≠ "SCHEMA") (h3 : k = "FILE" → Kept x.asStore) : Sound (d.store (.ofText k) x) := by
  have g := s.cells
  have at1 : (d.store (.ofText k) x).at' "DEFS" = d.at' "DEFS" := by rw [at_store g]; exact ite_eq_right (name_ne (Ne.symm h1))
  have at2 : (d.store (.ofText k) x).at' "SCHEMA" = d.at' "SCHEMA" := by rw [at_store g]; exact ite_eq_right (name_ne (Ne.symm h2))
  have w' : world (d.store (.ofText k) x) = { world d with file := ((d.store (.ofText k) x).at' "FILE").asStore, old := ((d.store (.ofText k) x).at' "FILE").asStore } := by
    simp only [world, at1, at2]
  refine ⟨(Cells.good_store g _ _).1, ?_, by rw [w', faults_same]; exact s.checked⟩
  show Kept ((d.store (.ofText k) x).at' "FILE").asStore
  rw [at_store g]
  by_cases e : k = "FILE"
  · subst e; rw [ite_eq_left rfl]; exact h3 rfl
  · rw [ite_eq_right (name_ne (Ne.symm e))]; exact s.kept

theorem sound_run {d : Store} (s : Sound d) (x : Ob) : Sound (run x d).2 := by
  have go : ∀ {f : Ob → Store → Answer}, (Sound (f x d).2) → Sound (f x d).2 := fun h => h
  unfold run
  split
  · unfold doStep; dsimp only
    split
    · exact sound_store s (by decide) (by decide) fun _ => kept_step s.kept _
    · exact s
  · split
    · unfold doAsk; dsimp only; split; exact s; split <;> exact s
    · split
      · exact s
      · split
        · exact s
        · exact s

/-- **Whatever is said to an app, it stays sound.** -/
theorem sound_talk {d : Store} (s : Sound d) (line : String) : Sound (talk d line).2 := by
  have held : ∀ {d : Store} {x : Ob}, Sound d → Sound (d.store "HELD" x) := fun s => sound_store s (by decide) (by decide) fun h => absurd h (by decide)
  unfold talk
  dsimp only
  split
  · exact held s
  · split
    · exact sound_run (held s) _
    · split
      · split
        · exact sound_run s _
        · exact held s
      · exact sound_run s _

theorem layout_kept (d schema : Store) : (layout d schema).Good ∧ Kept (world (layout d schema)).file := by
  unfold layout
  dsimp only
  simp only [fold_eq, List.foldl_cons, List.foldl_nil]
  generalize Ob.ofStore _ = a1
  have e : ∀ (s : Store) (n : String) (x : Ob), s.Good → (s.store (Ob.ofText n) x).Good := fun s n x g => (Cells.good_store g _ _).1
  refine ⟨?_, ?_⟩
  · exact e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ Cells.good_empty))))
  · show Kept (Cells.at' _ "FILE").asStore
    rw [at_store (e _ _ _ (e _ _ _ (e _ _ _ (e _ _ _ Cells.good_empty)))), ite_eq_left rfl]
    exact kept_empty

/-- **An app that compile accepts is sound.** -/
theorem sound_compile {library text : String} (h : (compile library text).1.accepted = true) : Sound (compile library text).2.1 := by
  unfold compile at h ⊢
  dsimp only at h ⊢
  generalize e : layout _ _ = d at h ⊢
  obtain ⟨g, k⟩ : d.Good ∧ Kept (world d).file := e ▸ layout_kept _ _
  cases f : faults (world d) with
  | cons s ss => rw [f] at h; simp at h
  | nil => exact sound_store ⟨g, k, f⟩ (by decide) (by decide) fun _ => kept_step k _

/-! ### Every constraint says what its kind says -/

theorem hasFacts_iff {w : World} {n : Nat} {p : Ob} (h : hasFacts w n p = true) : IsPredicate w p ∧ n ≤ (w.typesOf p).length := by
  simp only [hasFacts, aboutLegs, all_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Text.same, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  exact ⟨by simpa only [IsPredicate, meaning_kind] using h.1, h.2⟩

theorem rolesGood_iff {n : Nat} : ∀ {vs : List Ob}, rolesGood n vs = true →
    vs.map Ob.den = (vs.map Ob.number).map role ∧ (vs.map Ob.number).Nodup ∧ ∀ k ∈ vs.map Ob.number, k ≠ 0 ∧ k ≤ n
  | [], _ => by simp
  | v :: vs, h => by
    simp only [rolesGood, Bool.and_eq_true, Ob.beq_iff, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨i1, i2, i3⟩ := rolesGood_iff h5
    rw [Ob.den_ofNat] at h1
    refine ⟨by simp only [List.map_cons, i1, h1]; rfl, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hv => h4 ((member_iff _ _).2 ?_), i2⟩
      have : v.den ∈ vs.map Ob.den := by rw [i1, h1]; exact List.mem_map_of_mem (f := role) hv
      obtain ⟨y, hy, e⟩ := List.mem_map.1 this
      exact ⟨y, hy, e⟩
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨h2, h3⟩, i3⟩

/-- What an object ⟨fact type, roles⟩ names. -/
def roled (a : Ob) : Ob × List Nat := (a.part 1, (rolesIn a).map Ob.number)
theorem allGood_iff {w : World} {k : Nat} {as : List Ob} (h : allGood w k as = true) : Roles w as (as.map roled) ∧ ∀ a ∈ as, (rolesIn a).length = k := by
  simp only [allGood, all_eq, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨⟨?_, ?_, ?_⟩, fun a ha => (h a ha).2⟩
  · rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp, roled, (rolesGood_iff (h a ha).1.2).1]
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (hasFacts_iff (h a ha).1.1).1
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (rolesGood_iff (h a ha).1.2).2

/-- The one role that an object ⟨fact type, role⟩ names. -/
def roleOf (a : Ob) : Ob × Nat := (a.part 1, ((rolesIn a).headD .nil).number)
theorem singles {w : World} {as : List Ob} (h : allGood w 1 as = true) : Roles w as ((as.map roleOf).map fun a => (a.1, [a.2])) := by
  obtain ⟨r, len⟩ := allGood_iff h
  have : (as.map roleOf).map (fun a => (a.1, [a.2])) = as.map roled := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 (len a ha)
    simp [roleOf, roled, hv]
  rwa [this]

/-- The type and the roles of ⟨mandatory, type, ⟨fact type, role⟩, …⟩, as a statement. -/
def MandatorySays (w : World) (o : Ob) : Prop :=
  Mandatory w.meaning.P (o.part 2).den ((drop 2 o.items).map fun a => ((a.part 1).den, (w.typesOf (a.part 1)).length, ((rolesIn a).headD .nil).number))
def UniquenessSays (w : World) (o : Ob) : Prop :=
  Unique w.meaning.P (o.part 2).den (w.typesOf (o.part 2)).length ((o.part 3).items.map Ob.number)
def ExclusionSays (w : World) (o : Ob) : Prop := Exclusive w.meaning.P (w.sized ((drop 2 o.items).map roled))
/-- **What the object of a constraint says of the population**, by its kind. -/
def Says (w : World) (o : Ob) : Prop :=
  if o.kind = "uniqueness" then UniquenessSays w o
  else if o.kind = "mandatory" then MandatorySays w o
  else if o.kind = "one" then MandatorySays w (someOf o w) ∧ UniquenessSays w o
  else if o.kind = "irreflexive" then Irreflexive w.meaning.P (o.part 2).den
  else if o.kind = "never" then Never w.meaning.P (o.part 2).den (w.typesOf (o.part 2)).length
  else if o.kind = "subset" then
    Subset w.meaning.P ((o.part 2).part 1).den (w.typesOf ((o.part 2).part 1)).length ((rolesIn (o.part 2)).map Ob.number) (w.sized ((drop 2 o.items).map roled))
  else if o.kind = "exclusion" then ExclusionSays w o
  else if o.kind = "either" then MandatorySays w o ∧ ExclusionSays w o
  else if o.kind = "among" then Among w.meaning.P (o.part 2).den ((drop 2 o.items).map Ob.den)
  else False

section
variable {w : World} (made : w.Made) (none : (w.look "none").kind = "none") (other : (w.look "other").kind = "other") {o : Ob}
include made none other

theorem uniqueness_stands (f : uniquenessFormed o w = true) (work : ∀ dn ∈ uniquenessAsks o w, Workable w dn) :
    (∀ dn ∈ uniquenessAsks o w, Clean w dn) ↔ UniquenessSays w o := by
  simp only [uniquenessFormed, Bool.and_eq_true] at f
  obtain ⟨a, b, c⟩ := rolesGood_iff f.2
  exact uniqueness_says made a (fun k hk => (c k hk).1) (hasFacts_iff f.1).1 other work

theorem mandatory_stands (f : mandatoryFormed o w = true) (work : ∀ dn ∈ mandatoryAsks o w, Workable w dn) :
    (∀ dn ∈ mandatoryAsks o w, Clean w dn) ↔ MandatorySays w o := by
  simp only [mandatoryFormed, Bool.and_eq_true, beq_iff_eq] at f
  rw [mandatory_says made (singles f.2) (hasFacts_iff f.1.1).1 f.1.2 none work, MandatorySays, List.map_map]
  rfl

theorem exclusion_stands {k : Nat} (f : allGood w k (drop 2 o.items) = true) (work : ∀ dn ∈ exclusionAsks o w, Workable w dn) :
    (∀ dn ∈ exclusionAsks o w, Clean w dn) ↔ ExclusionSays w o := exclusion_says made (allGood_iff f).1 work

theorem subset_stands (f : subsetFormed o w = true) (work : ∀ dn ∈ subsetAsks o w, Workable w dn) :
    (∀ dn ∈ subsetAsks o w, Clean w dn) ↔
      Subset w.meaning.P ((o.part 2).part 1).den (w.typesOf ((o.part 2).part 1)).length ((rolesIn (o.part 2)).map Ob.number) (w.sized ((drop 2 o.items).map roled)) := by
  simp only [subsetFormed, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨long, f⟩ := f
  have two : o.items.tail = o.part 2 :: drop 2 o.items := by
    cases e : o.items with
    | nil => simp [e] at long
    | cons a as => cases as with
      | nil => simp [e] at long
      | cons b bs => simp [Ob.part, e, drop]
  rw [two] at f
  obtain ⟨r, len⟩ := allGood_iff f
  have ks := r.good _ (.head _)
  have p := r.known _ (.head _)
  have den := r.same
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at den
  exact subset_says (ks := rolesIn (o.part 2)) made p den.1.2 ks.2
    ⟨den.2, fun a h => r.known a (.tail _ h), fun a h => r.good a (.tail _ h)⟩ none work

/-- Of an object that compile accepts, what its kind asks finds nothing just where what it says holds. -/
theorem formed_says (f : formed o w = true) (work : ∀ dn ∈ asks o w, Workable w dn) : (∀ dn ∈ asks o w, Clean w dn) ↔ Says w o := by
  simp only [formed, formed.other, Text.same, beq_iff_eq] at f
  simp only [asks, asks.other, Text.same, beq_iff_eq] at work ⊢
  unfold Says
  split at f
  · rename_i k; simp only [k, ite_true] at work ⊢; exact uniqueness_stands made none other f work
  split at f
  · rename_i k; simp only [k] at work ⊢; exact mandatory_stands made none other f work
  split at f
  · rename_i k; simp only [k] at work ⊢
    simp only [oneFormed, Bool.and_eq_true] at f
    have work : ∀ dn ∈ mandatoryAsks (someOf o w) w ++ uniquenessAsks o w, Workable w dn := work
    show (∀ dn ∈ mandatoryAsks (someOf o w) w ++ uniquenessAsks o w, Clean w dn) ↔ MandatorySays w (someOf o w) ∧ UniquenessSays w o
    simp only [List.mem_append, or_imp, forall_and] at work ⊢
    exact and_congr (mandatory_stands made none other f.2 work.1) (uniqueness_stands made none other f.1.2 work.2)
  split at f
  · rename_i k; simp only [k] at work ⊢; exact irreflexive_says made (hasFacts_iff f).1 work
  split at f
  · rename_i k; simp only [k] at work ⊢; exact never_says made (hasFacts_iff f).1 work
  split at f
  · rename_i k; simp only [k] at work ⊢; exact subset_stands made none other f work
  split at f
  · rename_i k; simp only [k] at work ⊢; exact exclusion_stands made none other f work
  split at f
  · rename_i k; simp only [k] at work ⊢
    have work : ∀ dn ∈ mandatoryAsks o w ++ exclusionAsks o w, Workable w dn := work
    show (∀ dn ∈ mandatoryAsks o w ++ exclusionAsks o w, Clean w dn) ↔ MandatorySays w o ∧ ExclusionSays w o
    simp only [List.mem_append, or_imp, forall_and] at work ⊢
    refine and_congr (mandatory_stands made none other f work.1) (exclusion_stands (k := 1) made none other ?_ work.2)
    simp only [mandatoryFormed, Bool.and_eq_true] at f; exact f.2
  split at f
  · rename_i k; simp only [k] at work ⊢; exact among_says made (hasFacts_iff f).1 other work
  · simp at f
end

theorem faults_none {w : World} (h : faults w = []) : (∀ k ∈ aboutLegs, (w.look (.ofText k)).kind = k) ∧
    (∀ r ∈ w.schema.rows "Rule" [], ruleHolds w (r.part 1) = true) ∧ ∀ r ∈ w.schema.rows "Constraint" [], constraintHolds w (r.part 1) = true := by
  simp only [faults, each_eq, keep_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false, Text.same,
    beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **In every state of an app, what a constraint asks finds nothing just where the constraint holds** (Lemma 2 of AREST). Of an app that compile accepted and
of what was said to it since (`sound_compile`, `sound_talk`) there is nothing else to assume. -/
theorem app_says {d : Store} (s : Sound d) {r : Ob} (h : r ∈ (world d).schema.rows "Constraint" []) :
    let o := (world d).look (r.part 1)
    (∀ dn ∈ asks o (world d), Clean (world d) dn) ↔ Says (world d) o := by
  obtain ⟨k, -, c⟩ := faults_none s.checked
  have c := c r h
  simp only [constraintHolds, Bool.and_eq_true, all_eq, List.all_eq_true, works, Option.isSome_iff_exists] at c
  exact formed_says s.kept.all (k "none" (by decide)) (k "other" (by decide)) c.1 c.2

/-- **In every state of an app, a rule gives the facts that its definition says**, and no other (Lemma 2 of AREST). -/
theorem app_rules {d : Store} (s : Sound d) {r : Ob} (h : r ∈ (world d).schema.rows "Rule" []) (k : ((world d).look (r.part 1)).kind = "rule") (xs : List Obj) :
    let o := (world d).look (r.part 1)
    (world d).meaning.P (r.part 1).den xs ↔
      ∃ env, xs = (o.part 2).items.map (fun t => mean env t.den) ∧ ∀ leg ∈ (o.part 3).items, Holds (world d).meaning leg.den env := by
  obtain ⟨-, c, -⟩ := faults_none s.checked
  have c := c r h
  simp only [ruleHolds, works, Option.isSome_iff_exists] at c
  obtain ⟨after, ab⟩ := c
  obtain ⟨q, f⟩ := able_mem ab _ (List.mem_singleton.2 rfl)
  have p1 : ∀ xs, (Ob.ofList (r.part 1 :: xs)).part 1 = r.part 1 := fun _ => rfl
  rw [p1, fits_kind] at f
  simp only [k, String.reduceEq, ite_true, ite_false, ruleFits, Bool.and_eq_true] at f
  have f := f.2
  split at f
  · rename_i e; exact rule_says _ k ⟨_, _, e⟩ xs
  · simp at f

end Ast
