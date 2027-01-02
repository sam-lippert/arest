import LambdaHost.Core.ChangeFamily

/-! # A write of a compiled app, from its definitions as they are written to the difference of two models -/
namespace Core.Change
open Mu Algebra JoinForm Agg Reach

/-! ## No more is answered than is asked of -/

/-- The facts of each name, name by name, are no more than all. -/
theorem names_len (cell : Fact → String) (N : List Fact) : ∀ {ns : List String}, ns.Nodup →
    (ns.map fun n => (N.filter (cell · == n)).length).sum ≤ N.length := by
  induction N with
  | nil => intro ns _; induction ns <;> simp_all
  | cons f N ih =>
    intro ns nd
    have one : (ns.map fun n => ((f :: N).filter (cell · == n)).length).sum =
        (ns.map fun n => (N.filter (cell · == n)).length).sum + ns.count (cell f) := by
      clear nd
      induction ns with
      | nil => rfl
      | cons n ns ihn =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihn, List.count_cons, List.filter_cons]
        by_cases e : cell f = n
        · rw [ite_eq_left (by simpa using e), ite_eq_left (by simpa using e.symm), List.length_cons]; omega
        · rw [ite_eq_right (by simpa using e), ite_eq_right (by simpa using fun h : n = cell f => e h.symm)]; omega
    have := ih nd
    have := List.nodup_iff_count.mp nd (cell f)
    rw [one, List.length_cons]; omega

theorem called_len {α : Type} {cell : Fact → String} {N : List Fact} {out : List Fact → List α} (h : ∀ G, (out G).length ≤ G.length) :
    (calledBy cell N out).length ≤ N.length := by
  rw [calledBy, List.length_flatMap]
  refine Nat.le_trans ?_ (names_len cell N (nodup_ddS ((groupsO cell N).map (·.1))))
  generalize ddS ((groupsO cell N).map (·.1)) = ns
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih => exact Nat.add_le_add (h _) ih

theorem heldOut_len (D : Source) (read : String → Option Nat → List String → List Fact) (G : List Fact) : (heldOut D read G).length ≤ G.length :=
  List.length_filter_le _ _

theorem ownOut_len (D : Source) (G : List Fact) : (ownOut D G).length ≤ G.length := by
  unfold ownOut; split <;> simp

/-! ## The levels that facts wake and are concluded at -/

section
variable {D : Source}

theorem numbered (as : List ARule) (st : Std.HashMap String Nat × Array (ARule × Nat)) :
    (as.foldl (fun (counts, (out : Array (ARule × Nat))) a => let i := counts.getD a.head 0
      (counts.insert a.head (i + 1), out.push (a, i))) st).2.toList.map (·.1) = st.2.toList.map (·.1) ++ as := by
  induction as generalizing st with
  | nil => simp
  | cons a as ih => rw [List.foldl_cons, ih]; simp

theorem folds_aggs (D : Source) : D.folds.map (·.1) = D.S.aggs := by
  rw [Source.folds, numbered]; rfl

theorem heads_lv (D : Source) : ruleHeads D.S.lv = D.heads := by
  rw [Source.heads, ruleHeads, CSchema.lv, List.map_append, List.map_map, ← folds_aggs, List.map_map]; rfl

theorem ownAt_lev {x : Fact} {m : Nat} : D.ownAt x.1 = some m ↔ D.app.lev x = some m := by
  rw [Source.ownAt, Std.HashSet.contains_ofList, heads_lv]
  show _ ↔ (if x.1 ∈ D.heads then some (D.level x.1) else none) = some m
  by_cases h : x.1 ∈ D.heads <;> simp [h]

theorem level_low (k : String) : 2 ≤ D.level k := levelIn_ge _ k

open Classical in
/-- The levels that read one of some facts. -/
noncomputable def Source.wakesBy (D : Source) (top : Nat) : App.Wakes := fun N =>
  if ∀ f ∈ N, Fit D f then calledBy (fun f => "wakes " ++ cellOf D.ix f) N (wakeOut D) else (List.range top).filter (2 ≤ ·)

open Classical in
/-- Of some facts those that rules or folds conclude, each with its level. -/
noncomputable def Source.ownedBy (D : Source) (N : List Fact) : List (Nat × Fact) :=
  if ∀ f ∈ N, Fit D f then calledBy (fun f => "own " ++ cellOf D.ix f) N (ownOut D) else N.filterMap fun x => (D.app.lev x).map (·, x)

theorem mem_ownedBy (ap : D.Apart) (N : List Fact) (m : Nat) (x : Fact) : (m, x) ∈ D.ownedBy N ↔ x ∈ N ∧ D.app.lev x = some m := by
  unfold Source.ownedBy
  split
  · rename_i h
    rw [mem_own ap (fun f hf => (h f hf).typed) (fun f hf => (h f hf).placed), ownAt_lev]
  · simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
    exact ⟨fun ⟨y, hy, n, hn, e, e'⟩ => by subst e e'; exact ⟨hy, hn⟩, fun ⟨hx, hm⟩ => ⟨x, hx, m, hm, rfl, rfl⟩⟩

theorem mem_wakesAt {c : String} {m : Nat} : m ∈ D.wakesAt c ↔
    ∃ s, 4 ≤ s ∧ s / 2 = m ∧ ((∃ a, (c, a) ∈ ofStage s (D.saids D.ix)) ∨ ∃ a, (c, a) ∈ ofStage s (D.denieds D.ix)) := by
  have at' : ∀ {ps : List (String × Nat × Part)} {s : Nat}, s ∈ (partsAt c ps).map (·.1) ↔ ∃ a, (c, a) ∈ ofStage s ps := fun {ps s} => by
    simp only [partsAt, ofStage, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨⟨c', s', a⟩, ⟨h, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, _, ⟨h, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨c', s', a'⟩, ⟨h, rfl⟩, e⟩; cases e; exact ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, rfl⟩
  simp only [Source.wakesAt, List.mem_eraseDups, List.mem_map (f := (· / 2)), List.mem_filter, List.mem_append, at', decide_eq_true_eq]
  exact ⟨fun ⟨s, ⟨h, k⟩, e⟩ => ⟨s, k, e, h⟩, fun ⟨s, k, e, h⟩ => ⟨s, ⟨h, k⟩, e⟩⟩

/-- A stage's rules are of a level of the app. -/
theorem stage_level {s : Nat} {r : Join.JRule} (h : r ∈ D.rulesOf s) : ∃ k, D.level k = s / 2 := by
  unfold Source.rulesOf at h
  split at h
  · exact ⟨_, by simpa using (List.mem_filter.mp h).2⟩
  · obtain ⟨p, hp, _⟩ := List.mem_map.mp h
    exact ⟨_, by simpa using (List.mem_filter.mp hp).2⟩

theorem wakesBy_low {top : Nat} (high : ∀ k, D.level k < top) (N : List Fact) : ∀ m ∈ D.wakesBy top N, 2 ≤ m ∧ m < top := by
  intro m hm
  unfold Source.wakesBy at hm
  split at hm
  · obtain ⟨f, _, k⟩ := mem_wakes.mp hm
    obtain ⟨s, hs, es, h⟩ := mem_wakesAt.mp k
    clear hm k
    subst es
    have : ∃ r, r ∈ D.rulesOf s := by
      rcases h with ⟨a, h⟩ | ⟨a, h⟩
      · obtain ⟨r, only, st, _⟩ := (said_parts hs).mp h; exact ⟨r, ((staged_of hs r only).mp st).2⟩
      · obtain ⟨r, only, st, _⟩ := (denied_parts hs).mp h; exact ⟨r, ((staged_of hs r only).mp st).2⟩
    obtain ⟨r, hr⟩ := this
    obtain ⟨k, e⟩ := stage_level hr
    exact ⟨by omega, e ▸ high k⟩
  · simpa [and_comm] using hm

/-- **A level that reads a fact is woken by it.** -/
theorem wakesBy_reads {top : Nat} (high : ∀ k, D.level k < top) (N : List Fact) (m : Nat) (h : ∃ x ∈ N, D.app.reads m x) : m ∈ D.wakesBy top N := by
  obtain ⟨x, hx, g, hg, hr⟩ := h
  -- the rule whose instance reads it, at a stage of the level
  obtain ⟨s, hs, es, r, hr', σ, rd, rfl⟩ : ∃ s, 4 ≤ s ∧ s / 2 = m ∧ ∃ r ∈ D.rulesOf s, ∃ σ, ReadsBy D.lit D.S.lits r σ ∧ g = instBy D.lit r σ := by
    rcases hg with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    · have : D.level r.head = m := by simpa using (List.mem_filter.mp hr).2
      have := level_low (D := D) r.head
      exact ⟨m + m + 1, by omega, by omega, r, by rw [rulesOf_odd]; exact hr, h⟩
    · obtain ⟨p, hp, _⟩ := List.mem_map.mp hr
      have : D.level p.1.head = m := by simpa using (List.mem_filter.mp hp).2
      have := level_low (D := D) p.1.head
      exact ⟨m + m, by omega, by omega, r, by rw [rulesOf_even]; exact hr, h⟩
  unfold Source.wakesBy
  split
  · rename_i fit
    refine mem_wakes.mpr ⟨x, hx, mem_wakesAt.mpr ⟨s, hs, es, ?_⟩⟩
    have st := (staged_of hs r none).mpr ⟨rfl, hr'⟩
    rcases hr with hb | ⟨free, l, hl, τ, _, rfl⟩
    · obtain ⟨hb, free⟩ := List.mem_filter.mp hb
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
      exact .inl ⟨_, (said_parts hs).mpr ⟨r, none, st, rd.1.1, l, hl, by rw [lit_contains]; simpa using free,
        cellOf_leg (fun _ h => h) (fit _ hx).placed, rfl⟩⟩
    · exact .inr ⟨_, (denied_parts hs).mpr ⟨r, none, st, rd.1.1, l, hl, by rw [lit_contains]; exact free,
        cellOf_leg (fun _ h => h) (fit _ hx).placed, rfl⟩⟩
  · rename_i fit
    obtain ⟨k, e⟩ := stage_level hr'
    have := high k
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using (by omega : 2 ≤ m)⟩

end

/-! ## The sizes, and the run -/

section
variable (D : Source) (role : String → Nat → List String → List (List String)) (all : String → List (List String))

/-- What is joined and answered for some facts of a change fits in the sequences of a machine. B bounds what a change can
reach. -/
structure Source.Room (A : Family) (U W : List Fact) (B : Nat) : Prop where
  rows : ∀ (S : St) N, S.2.length < 32 * B → (∀ f ∈ S.2, f ∈ U) → N.length < 32 * B → ((∀ f ∈ N, f ∈ U) ∨ ∀ f ∈ N, f ∈ W) →
    ∀ q ∈ D.joins, FewOf D.setting (D.read role all S) N q
  sums : ∀ p ∈ D.folds, ∀ (S : St) N, S.2.length < 32 * B → (∀ f ∈ S.2, f ∈ U) → N.length < 32 * B →
    ((∀ f ∈ N, f ∈ W) → (ofRows p.1).answers (joinAt D.setting (D.read role all S) N (seedR p.1.jr (seedOf p))) = true) ∧
      ((∀ f ∈ N, f ∈ U) → (ofRows p.1).answers (joinAt D.setting (D.read role all S) N (seedR p.1.jr (headOf p.1))) = true)
  short : ∀ (S : St) N, S.2.length < 32 * B → (∀ f ∈ S.2, f ∈ U) → N.length < 32 * B →
    ((∀ f ∈ N, f ∈ U) → (∀ s, (A.froms s S N).length < 2 ^ 57 ∧ (A.against s S N).length < 2 ^ 57) ∧ (A.again S N).length < 2 ^ 57) ∧
      ((∀ f ∈ N, f ∈ W) → (A.fold S N).length < 2 ^ 57)
  woken : ∀ N, N.length < 32 * B → (∀ f ∈ N, f ∈ U) → (calledBy (fun f => "wakes " ++ cellOf D.ix f) N (wakeOut D)).length < 2 ^ 57

/-- The definitions that a compile writes of its own beside rules run as what they give is said. -/
def Source.Given (J : Calc) (store : Obj) (gives : St → Form → List Fact → List Fact) (U : List Fact) (B : Nat) : Prop :=
  ∀ p ∈ D.given, ∀ (S : St) N, S.1.length < 32 * B → S.2.length < 32 * B → (∀ f ∈ S.2, f ∈ U) → N.length < 32 * B → (∀ f ∈ N, f ∈ U) →
    J.R p.2 (.q [popObj N, stateO store S.1 S.2]) (popObj (gives S p.2 N))

/-- The store answers by role and whole for what the definitions ask of it. -/
def Source.Asks (Pl : String × Option Nat → Prop) : Prop := ∀ k j, (k, j) ∈ D.asks → D.lit k = false ∧ match j with
  | some j => Pl (k, some j)
  | none => Pl (k, none)

end

section
variable {J : Calc} (hJ : Steady J) {D : Source} (here : Compiled D J) (ord : D.Ordered) (ap : D.Apart)
  (wf : ∀ p ∈ D.folds, p.1.WF) {role : String → Nat → List String → List (List String)} {all : String → List (List String)}
  {O E M M0 : Fact → Prop} {F U W : List Fact} {gives : St → Form → List Fact → List Fact} {By : St → Form → Fact → Prop}
  {Pl : String × Option Nat → Prop} {store : Obj} {w : String → Option Nat} (a : Stored J Pl store w O role all) (hF : ∀ f, f ∈ F ↔ O f)
  (ask : J.Std "change:ask" askF) (held : J.Std "change:held" heldF)
  (asks : D.Asks Pl) (giv : D.Gives O E M M0 gives By) (closed : D.Closed O U W) {B : Nat} (top : B ≤ 2 ^ 52)
  (room : D.Room role all (D.family role all O E F gives) U W B) (given : D.Given J store gives U B)
include hJ here ord ap wf a hF ask held asks giv closed top room given

/-- **Each family of a compile's definitions, run by the mu over a store, answers what the proof of a change asks of it.** -/
theorem family_answers : Answers J B (D.apart.map (·.1)) store U W (D.family role all O E F gives) := by
  have rd := fun (S : St) (h1 : S.1.length < 32 * B) (h2 : S.2.length < 32 * B) =>
    reader_in hJ a ask held D.lits_lit hF asks (S := S) (by omega) (by omega)
  have says := family_says (W := W) a hF ord ap giv closed
  have fits : ∀ {N : List Fact}, (∀ f ∈ N, f ∈ U) → ∀ f ∈ N, Fit D f := fun h f hf => closed.fit f (h f hf)
  have inU : ∀ {s} (_ : 4 ≤ s) {S : St} {N : List Fact}, (∀ f ∈ S.2, f ∈ U) → (∀ f ∈ N, f ∈ U) →
      (∀ f ∈ (D.family role all O E F gives).froms s S N, f ∈ if s % 2 = 0 then W else U) ∧
        ∀ f ∈ (D.family role all O E F gives).against s S N, f ∈ if s % 2 = 0 then W else U := fun {s} _ {S N} hS hN => by
    rcases Nat.mod_two_eq_zero_or_one s with e | e
    · obtain ⟨m, rfl⟩ : ∃ m, s = m + m := ⟨s / 2, by omega⟩
      rw [ite_eq_left e]; exact (says.reach S N hS hN m).2
    · obtain ⟨m, rfl⟩ : ∃ m, s = m + m + 1 := ⟨s / 2, by omega⟩
      rw [ite_eq_right (by omega)]; exact (says.reach S N hS hN m).1
  have rows : ∀ (S : St), (S.2.length < 32 * B ∧ ∀ f ∈ S.2, f ∈ U) → ∀ {N : List Fact}, N.length < 32 * B → ((∀ f ∈ N, f ∈ U) ∨ ∀ f ∈ N, f ∈ W) →
      ∀ q ∈ D.joins, ∀ N', N'.Sublist N → FewOf D.setting (D.read role all S) N' q := fun S h2 N hN inN q hq N' sub =>
    room.rows S N' h2.1 h2.2 (Nat.lt_of_le_of_lt sub.length_le hN) (inN.imp (fun h f hf => h f (sub.subset hf)) fun h f hf => h f (sub.subset hf)) q hq
  refine { froms := ?_, against := ?_, again := ?_, held := ?_, fold := ?_, has := ?_, fewer := ?_ }
  · intro s hs S h1 h2 N hN inN
    have fit := fits inN
    refine ⟨?_, (((room.short S N h2.1 h2.2 hN).1 inN).1 s).1, (inU hs h2.2 inN).1⟩
    have := from_run hJ here (rd S h1 h2.1) hs (staged_of hs) (by omega) (fun f hf => (fit f hf).typed) (fun f hf => (fit f hf).placed)
      (rows S h2 hN (.inl inN)) (gives := gives S)
    rw [show (D.family role all O E F gives).froms s S N = _ from ite_eq_left ⟨hs, fit⟩]
    exact this
  · intro s hs S h1 h2 N hN inN
    have fit := fits inN
    refine ⟨?_, (((room.short S N h2.1 h2.2 hN).1 inN).1 s).2, (inU hs h2.2 inN).2⟩
    have := against_run hJ here (rd S h1 h2.1) hs (staged_of hs) (by omega) (fun f hf => (fit f hf).typed) (fun f hf => (fit f hf).placed)
      (rows S h2 hN (.inl inN)) (gives := gives S)
    rw [show (D.family role all O E F gives).against s S N = _ from ite_eq_left ⟨hs, fit⟩]
    exact this
  · intro S h1 h2 N hN inN
    have fit := fits inN
    refine ⟨?_, ((room.short S N h2.1 h2.2 hN).1 inN).2, fun f hf => inN f (says.onlyAgain S N f hf)⟩
    have := again_run hJ here (rd S h1 h2.1) wf (by omega) (fun f hf => (fit f hf).typed) (fun f hf => (fit f hf).placed) (rows S h2 hN (.inl inN))
      (fun p hp N' sub => (room.sums p hp S N' h2.1 h2.2 (Nat.lt_of_le_of_lt sub.length_le hN)).2 fun f hf => inN f (sub.subset hf)) (gives := gives S)
      fun p hp N' sub => given p hp S N' h1 h2.1 h2.2 (Nat.lt_of_le_of_lt sub.length_le hN) fun f hf => inN f (sub.subset hf)
    rw [show (D.family role all O E F gives).again S N = _ from ite_eq_left fit]
    exact this
  · intro S h1 h2 N hN inN
    have fit := fits inN
    have eq : (D.family role all O E F gives).held S N = calledBy (fun f => "held " ++ cellOf D.ix f) N (heldOut D (D.read role all S)) := ite_eq_left fit
    refine ⟨?_, ?_, fun f hf => inN f ((says.held S N f).mp hf).1⟩
    · rw [eq]
      exact held_run hJ here ap (rd S h1 h2.1) (by omega) (fun f hf => (fit f hf).typed) (fun f hf => (fit f hf).placed) (fun f hf => (fit f hf).wide)
    · rw [eq]
      have := called_len (cell := fun f => "held " ++ cellOf D.ix f) (N := N) (heldOut_len D (D.read role all S))
      omega
  · intro S h1 h2 N hN inN
    refine ⟨?_, (room.short S N h2.1 h2.2 hN).2 inN, says.folded S N h2.2 inN⟩
    exact fold_run hJ here (rd S h1 h2.1) ord wf (by omega) (fun t ht => closed.named t (inN t ht)) (fun p hp => rows S h2 hN (.inr inN) _ (joins_fold hp))
      fun p hp N' sub => (room.sums p hp S N' h2.1 h2.2 (Nat.lt_of_le_of_lt sub.length_le hN)).1 fun f hf => inN f (sub.subset hf)
  · exact fun S N f hf hs => (says.held S N f).mpr ⟨hf, .inr hs⟩
  · intro S N _
    classical
    show (if _ then _ else _ : List Fact).length ≤ _
    split
    · exact called_len (heldOut_len D _)
    · exact List.length_filter_le _ _

omit ord wf a hF ask held asks giv given in
theorem family_levelled (lim : Nat) : Levelled J B (D.apart.map (·.1)) U (D.wakesBy lim) D.ownedBy where
  wakes N hN inN := by
    have fit : ∀ f ∈ N, Fit D f := fun f hf => closed.fit f (inN f hf)
    rw [show D.wakesBy lim N = _ from ite_eq_left fit]
    exact ⟨wakes_run hJ here (by omega) (fun f hf => (fit f hf).typed) (fun f hf => (fit f hf).placed), room.woken N hN inN⟩
  owned N hN inN := by
    have fit : ∀ f ∈ N, Fit D f := fun f hf => closed.fit f (inN f hf)
    rw [show D.ownedBy N = _ from ite_eq_left fit]
    refine ⟨own_run hJ here ap (by omega) (fun f hf => (fit f hf).typed) (fun f hf => (fit f hf).placed), ?_⟩
    have := called_len (cell := fun f => "own " ++ cellOf D.ix f) (N := N) (ownOut_len D)
    omega

/-- **A write finds what follows it.** D is the source of an app whose definitions a compile wrote, and O what the store
holds, read by its driver. S is the state of a write so far, M0 what it holds: the model of what was entered, E0. Given
the facts entered no longer and those entered now that were not, the program that the write runs answers the difference
between that model and the one of what is entered now, each gained fact once. What is asked beside it is that the change
reaches finitely many facts, and that what is joined on the way fits in a machine's sequences. -/
theorem write_finds {lim : Nat} (doubt : J.Loop "change:doubt" (doubtF (D.apart.map (·.1))))
    (gain : J.Loop "change:gain" (gainF (D.apart.map (·.1)))) (enough : U.length + 1 ≤ J.rounds) (small : Loops J B store U (2 * lim))
    (high : ∀ k, D.level k < lim) (limits : lim < 2 ^ 59) {E0 : Fact → Prop} {S : St} (before : ∀ x, S.holds O x ↔ M0 x)
    (old : D.app.Model E0 M0) (new : D.app.Model E M) (hS : ∀ x ∈ S.2, x ∈ U) (hS0 : ∀ x ∈ S.1, x ∈ U) (fewU : U.length < B) (fewW : W.length < B)
    (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) {L G : List Fact} (fewL : L.length < 2 * B) (once : G.Nodup)
    (hL : ∀ x, x ∈ L ↔ E0 x ∧ ¬ E x) (hG : ∀ x, x ∈ G ↔ E x ∧ ¬ E0 x) (hU : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U) :
    ∃ lost gained : List Fact, Goes J (D.apart.map (·.1)) lim (Turn B lim store S U) (.q [stateO store S.1 S.2, popObj L, popObj G]) (.q [popObj lost, popObj gained]) ∧
      gained.Nodup ∧ (∀ x, x ∈ lost ↔ M0 x ∧ ¬ M x) ∧ ∀ x, x ∈ gained ↔ M x ∧ ¬ M0 x :=
  followV_run hJ (by omega) ord.stratified (family_says (W := W) a hF ord ap giv closed) before old new hS hS0
    (family_answers hJ here ord ap wf a hF ask held asks giv closed top room given) doubt gain enough small (wakesBy_reads high)
    (mem_ownedBy ap) (family_levelled hJ here ap closed top room lim) limits (Nat.le_refl _)
    (fun x m h => by have e := (Source.lev_some.mp h).2; exact ⟨e ▸ level_low _, e ▸ high _⟩) (wakesBy_low high) fewU fewW fewS fewS' fewL once hL hG hU

end

end Core.Change
