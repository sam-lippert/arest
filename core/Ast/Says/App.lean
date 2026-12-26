import Ast.Says.Kinds
import Ast.Talk
/-! What holds of an app that compile accepts, and of every state after it. What the theorems on paths and kinds assume is what compile checks and
what a step keeps, so of an app and its states nothing is left to assume. -/
namespace Ast
open Sq

/-- What every step of a fold keeps holds at its end. -/
theorem fold_keeps {α β : Type} {P : β → Prop} {f : β → α → β} (xs : List α) (step : ∀ b, ∀ x ∈ xs, P b → P (f b x)) : ∀ {b : β}, P b → P (Sq.fold f b xs) := by
  simp only [fold_eq]
  induction xs with
  | nil => exact fun h => h
  | cons x xs ih => exact fun h => ih (fun b x hx => step b x (.tail _ hx)) (step _ x (.head _) h)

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

theorem kept_put {c : Course} (h : Kept c.file) (t k x : Ob) : Kept (c.put t k x).file := kept_row h t k x
theorem kept_add {c : Course} (h : Kept c.file) (w : World) (table o : Ob) (vs : List Ob) : Kept (addFact w table c o vs).file := by
  unfold addFact
  dsimp only
  split <;> exact kept_put h _ _ _
theorem kept_drop {c : Course} (h : Kept c.file) (w : World) (table o : Ob) (vs : List Ob) : Kept (dropFact w table c o vs).file := by
  unfold dropFact
  exact fold_keeps (P := fun c : Course => Kept c.file) _ (fun c x _ h => kept_put h _ _ _) h

theorem kept_resolve {w : World} (h : Kept w.file) (tables : Store) (changes : List Ob) : Kept (resolve w tables changes).file := by
  unfold resolve
  dsimp only
  refine fold_keeps (P := fun c : Course => Kept c.file) _ (fun c x _ h => ?_) (fold_keeps (P := fun c : Course => Kept c.file) _ (fun c x _ h => ?_) h)
  all_goals
    split
    · exact h
    · split
      · exact kept_add h _ _ _ _
      · exact kept_drop h _ _ _ _

/-- What is said is put into FILE, and nothing else of the state is other than it was. -/
theorem said_now {w now : World} {tables : Store} {changes told : List Ob} (h : said w tables changes = .ok (now, told)) :
    now = { w with file := (resolve w tables changes).file } := by
  unfold said at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.1.symm
theorem verdict_file (w : World) (was : Store) (found : List Ob) : (verdict w was found).file = w.file ∨ (verdict w was found).file = was := by
  unfold verdict; dsimp only; split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

theorem kept_step {d : Store} (h : Kept (world d).file) (changes : List Ob) : Kept (step d changes).file := by
  unfold step
  dsimp only
  split
  · exact h
  · rename_i now told e
    have k : Kept now.file := by rw [said_now e]; exact kept_resolve h _ changes
    split
    · exact h
    · rcases verdict_file now (world d).file _ with e | e <;> rw [e]
      · exact k
      · exact h
theorem kept_start {d : Store} (h : Kept (world d).file) (changes : List Ob) : Kept (start d changes).file := by
  unfold start
  dsimp only
  split
  · exact h
  · rename_i now told e
    have k : Kept now.file := by rw [said_now e]; exact kept_resolve h _ changes
    rcases verdict_file now (world d).file _ with e | e <;> rw [e]
    · exact k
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
  simp only [asks, uniquenessAsks, mandatoryAsks, oneAsks, irreflexiveAsks, neverAsks, subsetAsks, equalityAsks, exclusionAsks, eitherAsks, amongAsks, within, subsetOf,
    someOf, types, fill, apart', asks.other]
theorem formed_same (w : World) (f o : Store) (x : Ob) : formed x { w with file := f, old := o } = formed x w := rfl

theorem works_same (w : World) (f o : Store) (path : List Ob) (n : Nat) : works { w with file := f, old := o } path n = works w path n := by
  simp only [works, World.able, able_same]
theorem reads_same (w : World) (f o : Store) : ∀ k leg, readsOf { w with file := f, old := o } k leg = readsOf w k leg
  | 0, _ => rfl
  | k + 1, leg => by
    have : readsOf { w with file := f, old := o } k = readsOf w k := funext (reads_same w f o k)
    simp only [readsOf, look_same, this]
theorem feed_same (w : World) (f o : Store) (cell : Store) (legs vs what : List Ob) : feed cell { w with file := f, old := o } legs vs what = feed cell w legs vs what := by
  have : readsOf { w with file := f, old := o } 50 = readsOf w 50 := funext (reads_same w f o 50)
  simp only [feed, this]
theorem feeds_same (w : World) (f o : Store) : feedsOf { w with file := f, old := o } = feedsOf w := by
  simp only [feedsOf, feed_same, look_same]; rfl
theorem denials_same (w : World) (f o : Store) : denials { w with file := f, old := o } = denials w := by simp only [denials, look_same, asks_same]; rfl
theorem checks_same (w : World) (f o : Store) : checksOf { w with file := f, old := o } = checksOf w := by simp only [checksOf, feed_same, denials_same]
theorem tables_same (w : World) (f o : Store) (read : Ob → Bool) : tablesOf { w with file := f, old := o } read = tablesOf w read := rfl
theorem unasked_same (w : World) (f o : Store) (a b : Store) : unasked { w with file := f, old := o } a b = unasked w a b := by
  have good : ∀ n, nameGood { w with file := f, old := o } n = nameGood w n := fun _ => rfl
  have able : World.able { w with file := f, old := o } = w.able := able_same w f o 1000
  have dn : unasked.dn { w with file := f, old := o } = unasked.dn w := funext fun a => by simp only [unasked.dn, look_same, asks_same]
  have types : ∀ p, World.typesOf { w with file := f, old := o } p = w.typesOf p := fun _ => rfl
  simp only [unasked, asksAll, asksWell, able, dn, good, types]
  rfl

/-- That a state is one that `stateOf` gives, but for its population. -/
structure Laid (d : Store) : Prop where
  feeds : (d.at' "FEEDS").asStore = feedsOf (world d)
  checks : (d.at' "CHECKS").asStore = checksOf (world d)
  tables : (d.at' "TABLES").asStore = tablesOf (world d) fun n => (feedsOf (world d)).has n || (checksOf (world d)).has n

/-! ### Sound: compile gives it, and whatever is said to the app keeps it -/

structure Sound (d : Store) : Prop where
  cells : d.Good
  defs : (world d).d.Good
  kept : Kept (world d).file
  laid : Laid d
  checked : faults d = []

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
theorem sound_store {d : Store} (s : Sound d) {k : String} {x : Ob} (h : k ∉ ["DEFS", "SCHEMA", "TABLES", "FEEDS", "CHECKS"]) (h3 : k = "FILE" → Kept x.asStore) :
    Sound (d.store (.ofText k) x) := by
  have g := s.cells
  have at1 : ∀ n ∈ ["DEFS", "SCHEMA", "TABLES", "FEEDS", "CHECKS"], (d.store (.ofText k) x).at' (.ofText n) = d.at' (.ofText n) := by
    intro n hn; rw [at_store g]; exact ite_eq_right (name_ne fun (e : n = k) => h (e ▸ hn))
  have w' : world (d.store (.ofText k) x) = { world d with file := ((d.store (.ofText k) x).at' "FILE").asStore, old := ((d.store (.ofText k) x).at' "FILE").asStore } := by
    simp only [world, at1 "DEFS" (by simp), at1 "SCHEMA" (by simp)]
  refine ⟨(Cells.good_store g _ _).1, by rw [w']; exact s.defs, ?_, ?_, ?_⟩
  · show Kept ((d.store (.ofText k) x).at' "FILE").asStore
    rw [at_store g]
    by_cases e : k = "FILE"
    · subst e; rw [ite_eq_left rfl]; exact h3 rfl
    · rw [ite_eq_right (name_ne (Ne.symm e))]; exact s.kept
  · refine ⟨?_, ?_, ?_⟩
    · rw [at1 "FEEDS" (by simp), w', feeds_same]; exact s.laid.feeds
    · rw [at1 "CHECKS" (by simp), w', checks_same]; exact s.laid.checks
    · rw [at1 "TABLES" (by simp), w', feeds_same, checks_same, tables_same]; exact s.laid.tables
  · have := s.checked
    have con : ∀ f o q, constraintHolds { world d with file := f, old := o } q = constraintHolds (world d) q := fun f o q => by
      simp only [constraintHolds, look_same, works_same, asks_same, formed_same]
    simpa only [faults, w', con, look_same, unasked_same, at1 "FEEDS" (by simp), at1 "CHECKS" (by simp)] using this

theorem sound_run {d : Store} (s : Sound d) (x : Ob) : Sound (run x d).2 := by
  have go : ∀ {f : Ob → Store → Answer}, (Sound (f x d).2) → Sound (f x d).2 := fun h => h
  unfold run
  split
  · unfold doStep; dsimp only
    split
    · exact sound_store s (by decide) fun _ => kept_step s.kept _
    · exact s
  · split
    · unfold doAsk; dsimp only; split; exact s; split <;> exact s
    · split
      · unfold doValues; dsimp only; split <;> exact s
      · split
        · exact s
        · split <;> exact s

/-- **Whatever is said to an app, it stays sound.** -/
theorem sound_talk {d : Store} (s : Sound d) (line : String) : Sound (talk d line).2 := by
  have held : ∀ {d : Store} {x : Ob}, Sound d → Sound (d.store "HELD" x) := fun s => sound_store s (by decide) fun h => absurd h (by decide)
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

theorem state_laid (w : World) : (stateOf w).Good ∧ (world (stateOf w)).d = w.d ∧ Kept (world (stateOf w)).file ∧ Laid (stateOf w) := by
  have e : ∀ (s : Store) (n : String) (x : Ob), s.Good → (s.store (Ob.ofText n) x).Good := fun s n x g => (Cells.good_store g _ _).1
  let cells : List (String × Store) := [("DEFS", w.d), ("SCHEMA", w.schema),
    ("TABLES", tablesOf w fun n => (feedsOf w).has n || (checksOf w).has n), ("FEEDS", feedsOf w), ("CHECKS", checksOf w), ("FILE", .empty)]
  have fold' : stateOf w = cells.foldl (fun (s : Store) p => s.store p.1 (.ofStore p.2)) .empty := by
    simp only [stateOf, fold_eq]; rfl
  have go : ∀ (l : List (String × Store)) (s : Store), s.Good → (l.map (·.1)).Nodup →
      (l.foldl (fun (s : Store) p => s.store p.1 (.ofStore p.2)) s).Good ∧
      (∀ p ∈ l, ((l.foldl (fun (s : Store) p => s.store p.1 (.ofStore p.2)) s).at' (.ofText p.1)) = .ofStore p.2) ∧
      ∀ n, n ∉ l.map (·.1) → (l.foldl (fun (s : Store) p => s.store p.1 (.ofStore p.2)) s).at' (.ofText n) = s.at' (.ofText n) := by
    intro l
    induction l with
    | nil => intro s g _; exact ⟨g, by simp, fun _ _ => rfl⟩
    | cons p l ih =>
      intro s g nd
      rw [List.map_cons, List.nodup_cons] at nd
      obtain ⟨i1, i2, i3⟩ := ih _ (e s p.1 (.ofStore p.2) g) nd.2
      refine ⟨i1, ?_, fun n hn => ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [List.foldl_cons, i3 _ nd.1, at_store g, ite_eq_left rfl]
        · exact i2 q hq
      · rw [List.map_cons, List.mem_cons, not_or] at hn
        rw [List.foldl_cons, i3 _ hn.2, at_store g, ite_eq_right (name_ne hn.1)]
  obtain ⟨g, all, -⟩ := go cells .empty Cells.good_empty (by simp [cells])
  rw [← fold'] at g all
  have a : ∀ n s, (n, s) ∈ cells → ((stateOf w).at' (.ofText n)).asStore = s := fun n s h => by rw [all _ h]; rfl
  have w' : world (stateOf w) = { w with file := .empty, old := .empty } := by
    simp only [world, a "DEFS" w.d (by simp [cells]), a "SCHEMA" w.schema (by simp [cells]), a "FILE" .empty (by simp [cells])]
  refine ⟨g, by rw [w'], by rw [w']; exact kept_empty, ?_, ?_, ?_⟩
  · rw [w', feeds_same]; exact a _ _ (by simp [cells])
  · rw [w', checks_same]; exact a _ _ (by simp [cells])
  · rw [w', feeds_same, checks_same, tables_same]; exact a _ _ (by simp [cells])

/-! ### The definitions are put into their cells by `store`, one by one -/

theorem stored {s : Store} (g : s.Good) (k x : Ob) : (s.store k x).Good := (Cells.good_store g k x).1
theorem good_rest {x : Said} (g : x.d.Good) (s us : Ob) : (declareRest x s us).d.Good := by
  unfold declareRest
  dsimp only
  split
  · split <;> split <;> first | exact g | exact stored g _ _
  · split <;> exact g
theorem good_names (kind : String) {d : Store} (rows : List Ob) (g : d.Good) : (nameAll kind d rows).Good :=
  fold_keeps (P := Cells.Good) _ (fun d r _ g => by split; exact g; exact stored g _ _) g
theorem good_take {x : Said} (g : x.d.Good) (text : String) : (take' x text).d.Good := by
  unfold take'
  generalize declared x.schema text = p
  obtain ⟨schema, ss⟩ := p
  exact fold_keeps (P := fun x : Said => x.d.Good) _ (fun x s _ g => good_rest g _ _) (good_names _ _ (good_names _ _ g))
theorem good_layout {d : Store} (g : d.Good) (schema : Store) : (layout d schema).d.Good := by
  have facts : ∀ schema parts, (layFacts schema d parts).2.Good := fun schema parts =>
    fold_keeps (P := fun p : Store × Store => p.2.Good) _ (fun p r _ g => by dsimp only; split <;> exact stored g _ _) g
  have parts : ∀ schema {d : Store} types ps, d.Good → (layParts schema d types ps).1.Good := fun schema d types ps g =>
    fold_keeps (P := fun p : Store × Store => p.1.Good) _ (fun p x _ g => stored g _ _) g
  have types : ∀ schema {d : Store} types defined, d.Good → (layTypes schema d types defined).Good := fun schema d types defined g =>
    fold_keeps (P := Cells.Good) _ (fun d r _ g => by
      dsimp only
      split
      · exact stored (stored (stored g _ _) _ _) _ _
      · exact stored g _ _) g
  unfold layout
  dsimp only
  have f := facts schema (pick (fun row => partOf schema (row.part 1)) (schema.rows "Fact Type" []))
  generalize layFacts _ _ _ = p at f ⊢
  obtain ⟨schema', d'⟩ := p
  dsimp only at f ⊢
  have q := parts schema' (layPlaces schema' d') (pick (fun row => partOf schema (row.part 1)) (schema.rows "Fact Type" [])) f
  generalize layParts _ _ _ _ = p at q ⊢
  obtain ⟨d'', types'⟩ := p
  exact types _ _ _ q

/-- **An app that compile accepts is sound.** -/
theorem sound_compile {library text : String} (h : (compile library text).1.accepted = true) : Sound (compile library text).2 := by
  unfold compile at h ⊢
  dsimp only at h ⊢
  have g1 := good_take (x := { d := .empty, schema := .empty }) Cells.good_empty library
  generalize take' _ library = x at h g1 ⊢
  generalize fold _ x.schema _ = schema at h ⊢
  have g2 := good_take (x := { x with schema := schema }) g1 text
  generalize take' _ text = y at h g2 ⊢
  have gd := good_layout g2 y.schema
  generalize layout _ _ = w at h gd ⊢
  rw [ite_eq_left h]
  obtain ⟨g, e, k, l⟩ := state_laid w
  generalize e' : each _ _ ++ faults (stateOf w) = ss at h ⊢
  cases ss with
  | nil => exact sound_store ⟨g, by rw [e]; exact gd, k, l, (List.append_eq_nil_iff.1 e').2⟩ (by decide) fun _ => kept_start k _
  | cons s ss => simp at h

/-! ### Every constraint says what its kind says -/

theorem hasFacts_iff {w : World} {n : Nat} {p : Ob} (h : hasFacts w n p = true) : IsPredicate w p ∧ n ≤ (w.typesOf p).length := by
  simp only [hasFacts, aboutLegs, all_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Text.same, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  exact ⟨by simpa only [IsPredicate, meaning_kind] using ⟨h.1.1, h.1.2.1, h.1.2.2.2⟩, h.2⟩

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
def SubsetSays (w : World) (o : Ob) : Prop :=
  Subset w.meaning.P ((o.part 2).part 1).den (w.typesOf ((o.part 2).part 1)).length ((rolesIn (o.part 2)).map Ob.number) (w.sized ((drop 2 o.items).map roled))
def EqualitySays (w : World) (o : Ob) : Prop := Equal w.meaning.P (w.size (roled (o.part 2))) (w.sized ((drop 2 o.items).map roled))
/-- **What the object of a constraint says of the population**, by its kind. -/
def Says (w : World) (o : Ob) : Prop :=
  if o.kind = "uniqueness" then UniquenessSays w o
  else if o.kind = "mandatory" then MandatorySays w o
  else if o.kind = "one" then MandatorySays w (someOf o w) ∧ UniquenessSays w o
  else if o.kind = "irreflexive" then Irreflexive w.meaning.P (o.part 2).den
  else if o.kind = "never" then Never w.meaning.P (o.part 2).den (w.typesOf (o.part 2)).length
  else if o.kind = "subset" then SubsetSays w o
  else if o.kind = "equality" then EqualitySays w o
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

omit made none other in
theorem both_formed (f : subsetFormed o w = true) : Roles w (o.part 2 :: drop 2 o.items) (roled (o.part 2) :: (drop 2 o.items).map roled) := by
  simp only [subsetFormed, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨long, f⟩ := f
  have two : o.items.tail = o.part 2 :: drop 2 o.items := by
    cases e : o.items with
    | nil => simp [e] at long
    | cons a as => cases as with
      | nil => simp [e] at long
      | cons b bs => simp [Ob.part, e, drop]
  rw [two] at f
  exact (allGood_iff f).1
theorem equality_stands (f : subsetFormed o w = true) (work : ∀ dn ∈ equalityAsks o w, Workable w dn) :
    (∀ dn ∈ equalityAsks o w, Clean w dn) ↔ EqualitySays w o := equality_says made (both_formed f) none work
theorem subset_stands (f : subsetFormed o w = true) (work : ∀ dn ∈ subsetAsks o w, Workable w dn) :
    (∀ dn ∈ subsetAsks o w, Clean w dn) ↔ SubsetSays w o := by
  have r := both_formed f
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
  · rename_i k; simp only [k] at work ⊢; exact equality_stands made none other f work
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

theorem faults_none {d : Store} (h : faults d = []) : let w := world d; (∀ k ∈ aboutLegs, (w.look (.ofText k)).kind = k) ∧
    ∀ r ∈ w.schema.rows "Constraint" [], constraintHolds w (r.part 1) = true := by
  intro w
  simp only [faults, each_eq, keep_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false, Text.same,
    beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-- **In every state of an app, what a constraint asks finds nothing just where the constraint holds** (Lemma 2 of AREST). Of an app that compile accepted and
of what was said to it since (`sound_compile`, `sound_talk`) there is nothing else to assume. -/
theorem app_says {d : Store} (s : Sound d) {r : Ob} (h : r ∈ (world d).schema.rows "Constraint" []) :
    let o := (world d).look (r.part 1)
    (∀ dn ∈ asks o (world d), Clean (world d) dn) ↔ Says (world d) o := by
  obtain ⟨k, c⟩ := faults_none s.checked
  have c := c r h
  simp only [constraintHolds, Bool.and_eq_true, all_eq, List.all_eq_true, works, Option.isSome_iff_exists] at c
  exact formed_says s.kept.all (k "none" (by decide)) (k "other" (by decide)) c.1.2 c.2

/-- **In every state of an app, a constraint holds of which all that it asks for is given by its own path**: that is a rule, which supplies the facts of a fact
type, and there is nothing to check of it (Lemma 2 of AREST, and `metamodel/core.md`, "Derivations provided by constraints"). -/
theorem app_rules {d : Store} (s : Sound d) {r : Ob} (h : r ∈ (world d).schema.rows "Constraint" [])
    (given : ∀ dn ∈ asks ((world d).look (r.part 1)) (world d), byDefinition (world d) dn = true) : Says (world d) ((world d).look (r.part 1)) := by
  refine (app_says s h).1 fun dn hd => ?_
  obtain ⟨k, c⟩ := faults_none s.checked
  have c := c r h
  simp only [constraintHolds, Bool.and_eq_true, all_eq, List.all_eq_true, works, Option.isSome_iff_exists] at c
  exact byDefinition_clean s.kept.all (k "none" (by decide)) (given dn hd) (c.2 dn hd)

/-- **What a path has, in every state of an app**: a path as a fact type of its own that a constraint speaks of has just the facts of its definition. -/
theorem app_path {d : Store} (s : Sound d) {r dn leg : Ob} (h : r ∈ (world d).schema.rows "Constraint" []) (hd : dn ∈ asks ((world d).look (r.part 1)) (world d))
    (hl : leg ∈ (dn.part 2).items) (k : ((world d).look (leg.part 1)).kind = "rule") (xs : List Obj) :
    let o := (world d).look (leg.part 1)
    (world d).meaning.P (leg.part 1).den xs ↔
      ∃ env, xs = (o.part 2).items.map (fun t => mean env t.den) ∧ ∀ leg ∈ (o.part 3).items, Holds (world d).meaning leg.den env := by
  have c := (faults_none s.checked).2 r h
  simp only [constraintHolds, Bool.and_eq_true, all_eq, List.all_eq_true, works, Option.isSome_iff_exists] at c
  obtain ⟨after, ab⟩ := c.2 dn hd
  obtain ⟨q, f⟩ := able_mem (deep := 999) ab _ hl
  rw [fits_kind] at f
  simp only [k, String.reduceEq, ite_true, ite_false, ruleFits, Bool.and_eq_true] at f
  have f := f.2
  split at f
  · rename_i e; exact path_says _ k ⟨_, _, e⟩ xs
  · simp at f

end Ast
