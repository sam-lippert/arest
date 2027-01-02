import LambdaHost.Core.ChangeReads

/-! # The loop that a write runs is the change algorithm

Core/ChangeForms.lean writes the change of a model as a program: the levels a change wakes, each settled in its turn
(followV). Here that program, run by the mu, answers what the algorithm of Core/ChangeLevel.lean does (followV_run), and
so the difference between the model before the change and the one after it. -/
namespace Core.Change
open Mu Algebra JoinForm
open Reach (Calc Steady Rounds someAt valueAt? op bin each nilF)

/-- Levels as an object, and facts each with its level. -/
def numsO (l : List Nat) : Obj := .q (l.map .n)
def ownO (l : List (Nat × Fact)) : Obj := .q (l.map fun p => .q [.n p.1, p.2.obj])

variable {J : Calc} (hJ : Steady J)
include hJ

theorem joinO_run {x y : Form} {o : Obj} {xs ys : List Obj} (hx : J.R x o (.q xs)) (hy : J.R y o (.q ys)) :
    J.R (bin "concat" x y) o (.q (xs ++ ys)) :=
  .bin hJ rfl hx hy (by simpa using prim_concat [xs, ys])

theorem uniqN_run {x : Form} {o : Obj} {l : List Nat} (few : l.length < 2 ^ 62) (h : J.R x o (numsO l)) :
    J.R (op "dedup" x) o (numsO (ddS l)) := by
  have := Calc.R.dedup hJ h (by simpa using few)
  rwa [dedupL_emb (fun x y => by show (x == y) = _; by_cases h : x = y <;> simp [h]) l] at this

omit hJ in
theorem foldl_min_cons (t y : Nat) (ys : List Nat) : (y :: ys).foldl min t = min t (ys.foldl min y) := by
  induction ys generalizing t y with
  | nil => rfl
  | cons z zs ih =>
    have a := ih (min t y) z
    have b := ih y z
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons] at *
    rw [← List.foldl_cons (f := min) (b := min t y), ih (min t y) z, ← List.foldl_cons (f := min) (b := y), ih y z]
    omega

omit hJ in
theorem least_ev : ∀ (ts : List Nat) (t : Nat), insO (evF (.cond (.prim "gt") (.sel 2) (.sel 1))) ((t :: ts).map .n) = some (.n (ts.foldl min t))
  | [], _ => rfl
  | y :: ys, t => by
    rw [List.map_cons, List.map_cons, insO, ← List.map_cons, least_ev ys y, Option.bind_some, foldl_min_cons]
    have g : evF (.prim "gt") (.q [.n t, .n (ys.foldl min y)]) = some (tv (decide (ys.foldl min y < t))) := prim_gt_n _ _
    by_cases h : ys.foldl min y < t
    · rw [evF_cond_T _ _ _ _ (by rw [g, decide_eq_true h]; rfl)]
      show some (Obj.n _) = _
      rw [Nat.min_eq_right (Nat.le_of_lt h)]
    · rw [evF_cond_F _ _ _ _ (by rw [g, decide_eq_false h]; rfl)]
      show some (Obj.n _) = _
      rw [Nat.min_eq_left (Nat.le_of_not_lt h)]

/-- The definitions that say at which levels facts are read, and at which their own rules conclude them. -/
structure Levelled (J : Calc) (B : Nat) (apart : List String) (U : List Fact) (wakes : App.Wakes) (owned : List Fact → List (Nat × Fact)) : Prop where
  wakes : ∀ D, D.length < 32 * B → (∀ f ∈ D, f ∈ U) →
    J.R (callF apart "wakes ") (.q [popObj D, .q []]) (numsO (wakes D)) ∧ (wakes D).length < 2 ^ 57
  owned : ∀ D, D.length < 32 * B → (∀ f ∈ D, f ∈ U) →
    J.R (callF apart "own ") (.q [popObj D, .q []]) (ownO (owned D)) ∧ (owned D).length ≤ D.length

variable {B : Nat} (top' : B ≤ 2 ^ 56)

theorem wakesF_run {apart : List String} {U : List Fact} {wakes : App.Wakes} {owned : List Fact → List (Nat × Fact)}
    (h : Levelled J B apart U wakes owned) {facts : Form} {o : Obj} {D : List Fact} (few : D.length < 32 * B) (hD : ∀ f ∈ D, f ∈ U)
    (hf : J.R facts o (popObj D)) : J.R (wakesF apart facts) o (numsO (wakes D)) :=
  .comp hJ (.pair hJ hf (.const hJ)) (h.wakes D few hD).1

include top' in
/-- **One turn of the loop settles the lowest level woken, and wakes the levels that read what it changes.** -/
theorem nextF_run {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A)
    (doubt : J.Loop "change:doubt" (doubtF apart)) (gain : J.Loop "change:gain" (gainF apart)) (enough : U.length + 1 ≤ J.rounds) {lim : Nat} (small : Loops J B db U lim)
    {wakes : App.Wakes} {owned : List Fact → List (Nat × Fact)} (lv : Levelled J B apart U wakes owned)
    (fewU : U.length < B) (fewW : W.length < B) {S : St} {L G : List Fact} {own : List (Nat × Fact)} {t : Nat} {ts : List Nat}
    (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) (fewL : L.length < 2 * B) (fewG : G.length < 2 * B)
    (fewO : own.length < 2 ^ 57) (fewT : (t :: ts).length < 2 ^ 60) (low : 2 ≤ ts.foldl min t ∧ ts.foldl min t < 2 ^ 61) (low' : ts.foldl min t + ts.foldl min t + 1 < lim)
    (hS : ∀ f ∈ S.2, f ∈ U) (hS0 : ∀ f ∈ S.1, f ∈ U) (hL : ∀ f ∈ L, f ∈ U) (hG : ∀ f ∈ G, f ∈ U) (hO : ∀ p ∈ own, p.2 ∈ U)
    (fewC : (App.next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).2.2.length < 2 ^ 62)
    (changed : let c := (A.level (U.length + 1) (ts.foldl min t + ts.foldl min t) (ts.foldl min t + ts.foldl min t + 1) S L G
        ((own.filter (·.1 == ts.foldl min t)).map (·.2))).2.2
      c.length < 4 * B ∧ ∀ f ∈ c, f ∈ U) :
    J.R (nextF apart) (.q [stateO db S.1 S.2, popObj L, popObj G, numsO (t :: ts), ownO own])
      (.q [stateO db S.1 S.2, popObj (App.next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).1,
        popObj (App.next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).2.1,
        numsO (App.next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).2.2, ownO own]) := by
  have least : J.R (Form.comp (.insert (.cond (.prim "gt") (.sel 2) (.sel 1))) (.sel 4))
      (.q [stateO db S.1 S.2, popObj L, popObj G, numsO (t :: ts), ownO own]) (.n (ts.foldl min t)) :=
    .comp hJ (.pure hJ (f := .sel 4) rfl rfl) (.pure hJ rfl (least_ev ts t))
  have c1 := one_more hJ 5 rfl least
  generalize hm : ts.foldl min t = m at *
  -- the facts lost of the level's own
  have ownR : J.R (each (.comp (.sel 2) (.sel 1)) (.comp (.filter (bin "eq" (.comp (.sel 1) (.sel 1)) (.sel 2))) (bin "distr" (.sel 5) (.sel 6))))
      (.q [stateO db S.1 S.2, popObj L, popObj G, numsO (t :: ts), ownO own, .n m]) (popObj ((own.filter (·.1 == m)).map (·.2))) := by
    refine .pure hJ rfl ?_
    have a : evF (bin "distr" (.sel 5) (.sel 6)) (.q [stateO db S.1 S.2, popObj L, popObj G, numsO (t :: ts), ownO own, .n m]) =
        some (.q (own.map fun p => .q [.q [.n p.1, p.2.obj], .n m])) := by
      show prim "distr" (.q [ownO own, .n m]) = _
      rw [ownO, prim_distr, List.map_map]; rfl
    have b : evF (.filter (bin "eq" (.comp (.sel 1) (.sel 1)) (.sel 2))) (.q (own.map fun p => .q [.q [.n p.1, p.2.obj], .n m])) =
        some (.q ((own.filter (·.1 == m)).map fun p => .q [.q [.n p.1, p.2.obj], .n m])) :=
      filter_enc (fun p : Nat × Fact => p.1 == m) fun p _ => by
        show prim "eq" (.q [Obj.n p.1, Obj.n m]) = _
        rw [prim_eq]; simp [Obj.beq]
    rw [each, evF_comp, evF_comp, a, Option.bind_some, b, Option.bind_some,
      Reach.each_ev (out := fun p : Nat × Fact => p.2.obj) fun p _ => rfl, popObj, List.map_map]
    rfl
  have twice : ∀ {o : Obj} {xs : List Obj}, o = .q xs → xs[5]? = some (.n m) → J.R (bin "+" (.sel 6) (.sel 6)) o (.n (m + m)) := by
    rintro _ xs rfl e
    refine .pure hJ rfl ?_
    rw [bin, op, evF_comp, evF_pair, evF_sel, e, Option.bind_some, Option.bind_some, Option.bind_some]
    exact prim_plus m m (by omega)
  have plus : J.R (bin "+" (bin "+" (.sel 6) (.sel 6)) (.const (.n 1)))
      (.q [stateO db S.1 S.2, popObj L, popObj G, numsO (t :: ts), ownO own, .n m]) (.n (m + m + 1)) :=
    .bin hJ rfl (twice rfl rfl) (.const hJ) (prim_plus (m + m) 1 (by omega))
  have inO : ∀ f ∈ (own.filter (·.1 == m)).map (·.2), f ∈ U := fun f hf => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact hO p (List.mem_filter.mp hp).1
  have lenO : ((own.filter (·.1 == m)).map (·.2)).length < 2 ^ 57 := by
    rw [List.length_map]; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) fewO
  have settled := levelF_run hJ top' h doubt gain enough small low' fewU fewW (s := m + m) (t := m + m + 1) (by omega) (by omega) (by omega) (by omega) fewS fewS' fewL fewG lenO hS hS0 hL hG inO
  have c2 := Calc.R.comp hJ c1 (one_more hJ 6 rfl (Calc.R.comp hJ (.cons hJ (twice rfl rfl) (.cons hJ plus (.cons hJ (.pure hJ (f := .sel 1) rfl rfl)
    (.cons hJ (.pure hJ (f := .sel 2) rfl rfl) (.cons hJ (.pure hJ (f := .sel 3) rfl rfl) (.cons hJ ownR (.nil hJ))))))) settled))
  have e : App.next A wakes (U.length + 1) S L G (t :: ts) own m =
      ((A.level (U.length + 1) (m + m) (m + m + 1) S L G ((own.filter (·.1 == m)).map (·.2))).1,
        (A.level (U.length + 1) (m + m) (m + m + 1) S L G ((own.filter (·.1 == m)).map (·.2))).2.1,
        (ddS ((t :: ts) ++ wakes (A.level (U.length + 1) (m + m) (m + m + 1) S L G ((own.filter (·.1 == m)).map (·.2))).2.2)).filter (m < ·)) := rfl
  rw [e] at fewC ⊢
  generalize A.level (U.length + 1) (m + m) (m + m + 1) S L G ((own.filter (·.1 == m)).map (·.2)) = out at *
  obtain ⟨L', G', C⟩ := out
  clear c1 settled e
  have fewC' : C.length < 4 * B := changed.1
  have w := lv.wakes C (by omega) changed.2
  have all := uniqN_run hJ (l := (t :: ts) ++ wakes C)
    (o := .q [stateO db S.1 S.2, popObj L, popObj G, numsO (t :: ts), ownO own, .n m, .q [popObj L', popObj G', popObj C]]) (by rw [List.length_append]; omega) (by
      have := joinO_run hJ (.pure hJ (f := .sel 4) rfl rfl) (wakesF_run hJ lv (by omega) changed.2
        (facts := .comp (.sel 3) (.sel 7)) (o := .q [stateO db S.1 S.2, popObj L, popObj G, numsO (t :: ts), ownO own, .n m, .q [popObj L', popObj G', popObj C]]) (.pure hJ rfl rfl))
      rwa [← List.map_append] at this)
  have later := Calc.R.comp hJ (Calc.R.comp hJ (Calc.R.comp hJ (Calc.R.pair hJ all (.pure hJ (f := .sel 6) (v := .n m) rfl rfl))
      (Calc.R.pure hJ (f := .prim "distr") (v := .q ((ddS ((t :: ts) ++ wakes C)).map fun k => .q [.n k, .n m])) rfl (by
        rw [evF_prim, numsO, prim_distr, List.map_map]; rfl)))
      (Calc.R.pure hJ (f := .filter (bin "gt" (.sel 1) (.sel 2))) (v := .q (((ddS ((t :: ts) ++ wakes C)).filter (m < ·)).map fun k => .q [.n k, .n m])) rfl
        (filter_enc (fun k : Nat => decide (m < k)) fun k _ => prim_gt_n k m)))
    (Calc.R.pure hJ (f := .alpha (.sel 1)) (v := numsO ((ddS ((t :: ts) ++ wakes C)).filter (m < ·))) rfl (by
      have := Reach.each_ev (f := .sel 1) (enc := fun k : Nat => Obj.q [.n k, .n m]) (out := fun k : Nat => Obj.n k)
        (xs := (ddS ((t :: ts) ++ wakes C)).filter (m < ·)) fun k _ => rfl
      exact this))
  refine Calc.R.comp hJ c2 (.cons hJ (.pure hJ (f := .sel 1) rfl rfl) (.cons hJ (.pure hJ (f := .comp (.sel 1) (.sel 7)) rfl rfl)
    (.cons hJ (.pure hJ (f := .comp (.sel 2) (.sel 7)) rfl rfl) (.cons hJ ?_ (.cons hJ (.pure hJ (f := .sel 5) rfl rfl) (.nil hJ))))))
  exact later

omit hJ in
theorem range_len {l : List Nat} {n : Nat} (nd : l.Nodup) (h : ∀ m ∈ l, m < n) : l.length ≤ n := by
  have := nd.length_le_of_subset (l₂ := List.range n) fun m hm => List.mem_range.mpr (h m hm)
  rwa [List.length_range] at this

/-- What the loop starts from: of what is given, what the state holds of the lost and lacks of the gained, the levels those
wake, and the lost ones that rules conclude too, each with its level. -/
def begin (A : Family) (wakes : App.Wakes) (owned : List Fact → List (Nat × Fact)) (S : St) (L G : List Fact) :
    List Fact × List Fact × List Nat × List (Nat × Fact) :=
  let lost := A.held S L
  let gained := G.filter fun f => !decide (f ∈ A.held S G)
  (lost, gained, ddS (wakes (lost ++ gained) ++ (owned lost).map (·.1)), owned lost)

theorem startF_run {apart : List String} {db : Obj} {U W : List Fact} {A : Family} (h : Answers J B apart db U W A)
    {wakes : App.Wakes} {owned : List Fact → List (Nat × Fact)} (lv : Levelled J B apart U wakes owned)
    {S : St} {L G : List Fact} (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) (fewL : L.length < 2 * B) (fewG : G.length < 2 * B)
    (hS : ∀ f ∈ S.2, f ∈ U) (hL : ∀ f ∈ L, f ∈ U) (hG : ∀ f ∈ G, f ∈ U) :
    J.R (startF apart) (.q [stateO db S.1 S.2, popObj L, popObj G])
      (.q [stateO db S.1 S.2, popObj (begin A wakes owned S L G).1, popObj (begin A wakes owned S L G).2.1,
        numsO (begin A wakes owned S L G).2.2.1, ownO (begin A wakes owned S L G).2.2.2]) := by
  have held := h.held S (by omega) ⟨by omega, hS⟩
  have hl := held L (by omega) hL
  have hg := newF_run hJ held (by omega : G.length < 32 * B) hG
  have lessL := h.fewer S L (by omega)
  have lessG := List.length_filter_le (fun f => !decide (f ∈ A.held S G)) G
  have inG : ∀ f ∈ G.filter fun f => !decide (f ∈ A.held S G), f ∈ U := fun f hf => hG f (List.mem_filter.mp hf).1
  show J.R _ _ (.q [stateO db S.1 S.2, popObj (A.held S L), popObj (G.filter fun f => !decide (f ∈ A.held S G)),
    numsO (ddS (wakes (A.held S L ++ G.filter fun f => !decide (f ∈ A.held S G)) ++ (owned (A.held S L)).map (·.1))), ownO (owned (A.held S L))])
  generalize A.held S L = l0 at *
  generalize G.filter (fun f => !decide (f ∈ A.held S G)) = g0 at *
  have ow := lv.owned l0 (by omega) hl.2.2
  have inB : ∀ f ∈ l0 ++ g0, f ∈ U := fun f hf => (List.mem_append.mp hf).elim (hl.2.2 f) (inG f)
  have wk := lv.wakes (l0 ++ g0) (by rw [List.length_append]; omega) inB
  have c1 := Calc.R.cons hJ (Calc.R.pure hJ (f := .sel 1) (x := .q [stateO db S.1 S.2, popObj L, popObj G]) rfl rfl)
    (.cons hJ (.comp hJ (.pure hJ (f := .pair (.sel 2) (.sel 1)) rfl rfl) hl.1) (.cons hJ (.comp hJ (.pure hJ (f := .pair (.sel 3) (.sel 1)) rfl rfl) hg) (.nil hJ)))
  have c2 := Calc.R.comp hJ c1 (.cons hJ (.pure hJ (f := .sel 1) rfl rfl) (.cons hJ (.pure hJ (f := .sel 2) rfl rfl) (.cons hJ (.pure hJ (f := .sel 3) rfl rfl)
    (.cons hJ (.comp hJ (.pair hJ (.pure hJ (f := .sel 2) rfl rfl) (.const hJ)) ow.1) (.nil hJ)))))
  refine Calc.R.comp hJ c2 (.cons hJ (.pure hJ (f := .sel 1) rfl rfl) (.cons hJ (.pure hJ (f := .sel 2) rfl rfl) (.cons hJ (.pure hJ (f := .sel 3) rfl rfl)
    (.cons hJ (uniqN_run hJ (by rw [List.length_append, List.length_map]; omega) ?_) (.cons hJ (.pure hJ (f := .sel 4) rfl rfl) (.nil hJ))))))
  have levels : J.R (each (.sel 1) (.sel 4)) (.q [stateO db S.1 S.2, popObj l0, popObj g0, ownO (owned l0)]) (.q ((owned l0).map fun p => .n p.1)) :=
    .pure hJ rfl (by
      show evF (.alpha (.sel 1)) (ownO (owned l0)) = _
      exact Reach.each_ev fun p _ => rfl)
  have := joinO_run hJ (wakesF_run hJ lv (by rw [List.length_append]; omega) inB (join_run hJ (.pure hJ (f := .sel 2) rfl rfl) (.pure hJ (f := .sel 3) rfl rfl))) levels
  have e : (wakes (l0 ++ g0)).map Obj.n ++ (owned l0).map (fun p => Obj.n p.1) = (wakes (l0 ++ g0) ++ (owned l0).map (·.1)).map Obj.n := by
    rw [List.map_append, List.map_map]; rfl
  rw [e] at this
  exact this

/-- What the loop holds at a turn: facts that can be reached, each list of them as few as a write may have, and some levels. -/
def Turn (B top : Nat) (db : Obj) (S : St) (U : List Fact) (x : Obj) : Prop :=
  ∃ (L G : List Fact) (todo : List Nat) (own : List (Nat × Fact)), x = .q [stateO db S.1 S.2, popObj L, popObj G, numsO todo, ownO own] ∧
    L.length < 2 * B ∧ G.length < 2 * B ∧ todo.length ≤ top ∧ own.length < 2 * B ∧ (∀ f ∈ L, f ∈ U) ∧ (∀ f ∈ G, f ∈ U) ∧ (∀ m ∈ todo, m < top) ∧
    ∀ p ∈ own, p.2 ∈ U ∧ p.1 < top

/-- The program that follows a change answers so: it starts, takes so many turns at most, each state one that it may hold, and tells what it holds then. -/
def Goes (J : Calc) (apart : List String) (turns : Nat) (may : Obj → Prop) (x v : Obj) : Prop :=
  ∃ u w, J.R (startF apart) x u ∧ (∃ m ≤ turns, Rounds { J with small := may } (someAt 4) (nextF apart) m u w) ∧ J.R (.pair (.sel 2) (.sel 3)) w v

section
open App
variable {P : App} (wf : P.Stratified) {A : Family} {db : Fact → Prop} {E E' M M' : Fact → Prop} {U W : List Fact} (says : P.Says A db E' M' M U W)
  {S : St} (before : ∀ x, S.holds db x ↔ M x) (old : P.Model E M) (new : P.Model E' M') {own : List (Nat × Fact)}
  (hown : ∀ m x, (m, x) ∈ own ↔ P.lev x = some m ∧ E x ∧ ¬ E' x) (hS : ∀ x ∈ S.2, x ∈ U) {wakes : Wakes}
  (hwakes : ∀ N m, (∃ x ∈ N, P.reads m x) → m ∈ wakes N)
include wf says before old new hown hS hwakes

include top' in
/-- **The loop that a write runs is the algorithm.** -/
theorem loop_run {apart : List String} {dbO : Obj} (h : Answers J B apart dbO U W A)
    (doubt : J.Loop "change:doubt" (doubtF apart)) (gain : J.Loop "change:gain" (gainF apart)) (enough : U.length + 1 ≤ J.rounds) {lim : Nat} (small : Loops J B dbO U lim)
    {owned : List Fact → List (Nat × Fact)} (lv : Levelled J B apart U wakes owned)
    (fewU : U.length < B) (fewW : W.length < B) (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B) (fewO : own.length < 2 * B) (hS0 : ∀ f ∈ S.1, f ∈ U)
    (hO : ∀ p ∈ own, p.2 ∈ U) {top : Nat} (hl : ∀ p ∈ own, p.1 < top) (wide : 2 * top ≤ lim) (high : top < 2 ^ 59) (hw : ∀ N, ∀ m ∈ wakes N, m < top) :
    ∀ (fuel k : Nat) (L G : List Fact) (todo : List Nat), Stage P E E' M M' own U top k L G todo → 2 ≤ k → todo.Nodup → L.length < 2 * B → top ≤ k + fuel →
      ∃ m ≤ fuel, Rounds { J with small := Turn B top dbO S U } (someAt 4) (nextF apart) m (.q [stateO dbO S.1 S.2, popObj L, popObj G, numsO todo, ownO own])
        (.q [stateO dbO S.1 S.2, popObj (follow A wakes (U.length + 1) S own fuel L G todo).1,
          popObj (follow A wakes (U.length + 1) S own fuel L G todo).2, numsO [], ownO own]) := by
  have test : ∀ (L G : List Fact) (todo : List Nat), evF (someAt 4) (.q [stateO dbO S.1 S.2, popObj L, popObj G, numsO todo, ownO own]) = some (tv (!todo.isEmpty)) :=
    fun L G todo => by cases todo <;> rfl
  have stop : ∀ (fuel k : Nat) (L G : List Fact), Stage P E E' M M' own U top k L G [] → L.length < 2 * B →
      ∃ m ≤ fuel, Rounds { J with small := Turn B top dbO S U } (someAt 4) (nextF apart) m (.q [stateO dbO S.1 S.2, popObj L, popObj G, numsO [], ownO own])
        (.q [stateO dbO S.1 S.2, popObj L, popObj G, numsO [], ownO own]) := fun fuel k L G st fewL =>
    ⟨0, Nat.zero_le _, .stop (test L G []) ⟨L, G, [], own, rfl, fewL, by have := len_le st.once st.inU.2; omega, Nat.zero_le _, fewO, st.inU.1, st.inU.2, fun _ h => (by cases h), fun p h => ⟨hO p h, hl p h⟩⟩⟩
  intro fuel
  induction fuel with
  | zero =>
    intro k L G todo st _ _ fewL hk
    obtain rfl : todo = [] := List.eq_nil_iff_forall_not_mem.mpr fun m hm => by have := st.between m hm; omega
    exact stop _ _ L G st fewL
  | succ fuel ih =>
    intro k L G todo st two nd fewL hk
    cases todo with
    | nil => exact stop _ _ L G st fewL
    | cons t ts =>
      have km := st.between _ (foldl_min_mem ts t).1
      obtain ⟨_, _, lev⟩ := st.level wf says before old new hown hS
      have step := st.step wf says before old new hown hS hwakes hw
      have fewT := range_len nd fun m hm => (st.between m hm).2
      have ndN : (next A wakes (U.length + 1) S L G (t :: ts) own (ts.foldl min t)).2.2.Nodup := (nodup_ddS _).sublist List.filter_sublist
      have fewN := range_len ndN fun m hm => (step.between m hm).2
      have some := lev.settle_few st.once
      have one := nextF_run hJ top' h doubt gain enough small lv fewU fewW fewS fewS' fewL (by have := len_le st.once st.inU.2; omega) (by omega)
        (by omega) ⟨by omega, by omega⟩ (by omega) hS hS0 st.inU.1 st.inU.2 hO (by omega) ⟨Nat.lt_of_le_of_lt some.2.2 (by omega), lev.settle_in.2.2⟩
      obtain ⟨m, hm, r⟩ := ih _ _ _ _ step (by omega) ndN (Nat.lt_of_le_of_lt some.1 (by omega)) (by omega)
      exact ⟨m + 1, by omega, .step (test L G (t :: ts)) ⟨L, G, t :: ts, own, rfl, fewL, by have := len_le st.once st.inU.2; omega, fewT, fewO, st.inU.1, st.inU.2, fun m h => (st.between m h).2, fun p h => ⟨hO p h, hl p h⟩⟩ one r⟩

end

omit hJ in
/-- The state a change starts from: of what is given, with what is entered now and was before. -/
theorem App.begins {P : App} {E E' M M' : Fact → Prop} {A : Family} {db : Fact → Prop} {U W : List Fact} (says : P.Says A db E' M' M U W)
    {S : St} (before : ∀ x, S.holds db x ↔ M x) (old : P.Model E M) (new : P.Model E' M') {wakes : App.Wakes}
    (hwakes : ∀ N m, (∃ x ∈ N, P.reads m x) → m ∈ wakes N) {owned : List Fact → List (Nat × Fact)}
    (howned : ∀ D m x, (m, x) ∈ owned D ↔ x ∈ D ∧ P.lev x = some m) {top : Nat} (bound : ∀ x m, P.lev x = some m → 2 ≤ m ∧ m < top)
    (hw : ∀ N, ∀ m ∈ wakes N, 2 ≤ m ∧ m < top) {L G : List Fact} (hL : ∀ x, x ∈ L ↔ E x ∧ ¬ E' x) (hG : ∀ x, x ∈ G ↔ E' x ∧ ¬ E x)
    (once : G.Nodup) (hU : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U) :
    (∀ m x, (m, x) ∈ (begin A wakes owned S L G).2.2.2 ↔ P.lev x = some m ∧ E x ∧ ¬ E' x) ∧
      App.Stage P E E' M M' (begin A wakes owned S L G).2.2.2 U top 2 (begin A wakes owned S L G).1 (begin A wakes owned S L G).2.1
        (begin A wakes owned S L G).2.2.1 := by
  have kept : ∀ {x}, E x → M x := fun {x} h => by
    cases hx : P.lev x with
    | none => exact (old.base x hx).mpr h
    | some m => exact (old.level m x hx).mpr (.given (.inl ⟨hx, .inl h⟩))
  have l0 : ∀ x, x ∈ A.held S L ↔ E x ∧ ¬ E' x := fun x => by
    rw [says.held, before, hL]; exact ⟨fun h => h.1, fun h => ⟨h, kept h.1⟩⟩
  have g0 : ∀ x, x ∈ G.filter (fun f => !decide (f ∈ A.held S G)) ↔ E' x ∧ ¬ M x := fun x => by
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, says.held, before, hG]
    exact ⟨fun h => ⟨h.1.1, fun k => h.2 ⟨h.1, k⟩⟩, fun h => ⟨⟨h.1, fun k => h.2 (kept k)⟩, fun k => h.2 k.2⟩⟩
  have none : ∀ x, (∀ m, P.lev x = some m → m < 2) → P.lev x = none := fun x h => by
    cases hx : P.lev x with
    | none => rfl
    | some m => exact absurd (h m hx) (Nat.not_lt.mpr (bound x m hx).1)
  have own0 : ∀ m x, (m, x) ∈ owned (A.held S L) ↔ P.lev x = some m ∧ E x ∧ ¬ E' x := fun m x => by
    rw [howned, l0]; exact and_comm
  refine ⟨own0, ⟨fun x h => ?_, fun x h => ?_, fun x _ _ _ => l0 x, fun x _ _ _ => g0 x⟩, ?_, ⟨fun x h => hU.1 x ((hL x).mpr ((l0 x).mp h)),
    fun x h => hU.2 x (List.mem_filter.mp h).1⟩, once.sublist List.filter_sublist, ?_⟩
  · have n := none x h
    show x ∈ A.held S L ↔ _
    rw [l0, old.base x n, new.base x n]
  · have n := none x h
    show x ∈ G.filter _ ↔ _
    rw [g0, new.base x n]
  · intro m _ h
    refine mem_ddS.mpr (List.mem_append.mpr ?_)
    rcases h with ⟨x, hx, r⟩ | ⟨x, hx⟩
    · exact .inl (hwakes _ m ⟨x, List.mem_append.mpr hx, r⟩)
    · exact .inr (List.mem_map.mpr ⟨_, hx, rfl⟩)
  · intro m hm
    rcases List.mem_append.mp (mem_ddS.mp hm) with h | h
    · exact hw _ m h
    · obtain ⟨⟨n, x⟩, hx, rfl⟩ := List.mem_map.mp h
      exact bound x n ((own0 n x).mp hx).1

include top' in
/-- **What follows a change, as a write finds it, is the difference between the model before it and the one after it.**
followV is the program that runs. It is given the facts entered no longer and those entered now that were not, and it
answers what the two models differ by, each gained fact once. -/
theorem followV_run {P : App} (wf : P.Stratified) {A : Family} {db : Fact → Prop} {E E' M M' : Fact → Prop} {U : List Fact}
    (says : P.Says A db E' M' M U W) {S : St} (before : ∀ x, S.holds db x ↔ M x) (old : P.Model E M) (new : P.Model E' M')
    (hS : ∀ x ∈ S.2, x ∈ U) (hS0 : ∀ x ∈ S.1, x ∈ U) {apart : List String} {dbO : Obj} (h : Answers J B apart dbO U W A)
    (doubt : J.Loop "change:doubt" (doubtF apart)) (gain : J.Loop "change:gain" (gainF apart)) (enough : U.length + 1 ≤ J.rounds) {lim : Nat} (small : Loops J B dbO U lim)
    {wakes : App.Wakes} (hwakes : ∀ N m, (∃ x ∈ N, P.reads m x) → m ∈ wakes N)
    {owned : List Fact → List (Nat × Fact)} (howned : ∀ D m x, (m, x) ∈ owned D ↔ x ∈ D ∧ P.lev x = some m)
    (lv : Levelled J B apart U wakes owned) {top : Nat} (high : top < 2 ^ 59) (wide : 2 * top ≤ lim) (bound : ∀ x m, P.lev x = some m → 2 ≤ m ∧ m < top)
    (hw : ∀ N, ∀ m ∈ wakes N, 2 ≤ m ∧ m < top) (fewU : U.length < B) (fewW : W.length < B) (fewS : S.1.length < 2 * B) (fewS' : S.2.length < 2 * B)
    {L G : List Fact} (fewL : L.length < 2 * B) (once : G.Nodup) (hL : ∀ x, x ∈ L ↔ E x ∧ ¬ E' x) (hG : ∀ x, x ∈ G ↔ E' x ∧ ¬ E x)
    (hU : (∀ x ∈ L, x ∈ U) ∧ ∀ x ∈ G, x ∈ U) :
    ∃ lost gained : List Fact, Goes J apart top (Turn B top dbO S U) (.q [stateO dbO S.1 S.2, popObj L, popObj G]) (.q [popObj lost, popObj gained]) ∧
      gained.Nodup ∧ (∀ x, x ∈ lost ↔ M x ∧ ¬ M' x) ∧ ∀ x, x ∈ gained ↔ M' x ∧ ¬ M x := by
  have st := App.begins says before old new hwakes howned bound hw hL hG once hU
  have fewG : G.length < 2 * B := by have := len_le once hU.2; omega
  have start := startF_run hJ h lv fewS fewS' fewL fewG hS hU.1 hU.2
  have held := h.held S (by omega) ⟨by omega, hS⟩ L (by omega) hU.1
  have lessL := h.fewer S L (by omega)
  have ow := lv.owned (A.held S L) (by omega) held.2.2
  have fewH : (A.held S L).length < 2 * B := Nat.lt_of_le_of_lt lessL fewL
  generalize hb : begin A wakes owned S L G = b at *
  obtain ⟨L0, G0, todo, own⟩ := b
  have eL : A.held S L = L0 := congrArg (·.1) hb
  have eO : owned (A.held S L) = own := congrArg (·.2.2.2) hb
  rw [eO] at ow
  rw [eL] at held lessL ow fewH
  have hO : ∀ p ∈ own, p.2 ∈ U := fun p hp => hU.1 _ ((hL _).mpr ((st.1 p.1 p.2).mp hp).2)
  have nd : todo.Nodup := by
    have : todo = ddS _ := (congrArg (·.2.2.1) hb).symm
    rw [this]; exact nodup_ddS _
  have run := loop_run hJ top' wf says before old new st.1 hS hwakes h doubt gain enough small lv fewU fewW fewS fewS' (Nat.lt_of_le_of_lt ow.2 fewH) hS0 hO (fun p hp => (bound p.2 p.1 ((st.1 p.1 p.2).mp hp).1).2) wide high (fun N m k => (hw N m k).2) top 2 L0 G0 todo st.2 (Nat.le_refl _) nd (by omega) (by omega)
  have exact_ := App.follow_exact wf says before old new st.1 hS hwakes (fun x m k => (bound x m k).2) (fun N m k => (hw N m k).2) top 2 L0 G0 todo st.2 (by omega)
  have onceG := App.follow_once wf says before old new st.1 hS hwakes (fun N m k => (hw N m k).2) top 2 L0 G0 todo st.2 (by omega)
  generalize App.follow A wakes (U.length + 1) S own top L0 G0 todo = out at *
  exact ⟨out.1, out.2, ⟨_, _, start, run, .pure hJ rfl rfl⟩, onceG, exact_⟩

end Core.Change
