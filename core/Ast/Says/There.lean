import Ast.Says.Facts
import Ast.Compile
/-! What compile checks a path in: the app where each name that can be asked, whatever is known of its facts, stands for facts that are there. What can be
worked out there, can be in the app, where the name stands for its rules. -/
namespace Ast
open Sq

variable {w now : World}

theorem able_one (w : World) (deep : Nat) (leg q : Ob) : ableTo (deep + 1) w [leg] q =
    if fits (w.look (leg.part 1)) w (ableTo deep) leg q then some (mark (speaks (w.look (leg.part 1)) leg) q) else none := by
  have p : plan w [leg].length [leg] q = [leg] := List.perm_singleton.1 (plan_perm _ _ _ _)
  rw [ableTo_eq, p]; rfl

/-! ### Whether a leg can be worked out is a matter of which terms are known, not of what they are -/

/-- Another leg of the same name, with other terms, of which those in the same places are known. -/
structure Turned (leg leg' q q' : Ob) : Prop where
  head : (leg.part 1).atomic = (leg'.part 1).atomic
  good : goodTerms leg'.items.tail = true
  len : leg.items.tail.length = leg'.items.tail.length
  known : ∀ p ∈ leg.items.tail.zip leg'.items.tail, isKnown q p.1 = isKnown q' p.2

theorem all_turned {us ts : List Ob} {p e : Ob} (len : us.length = ts.length) (known : ∀ q ∈ us.zip ts, isKnown p q.1 = isKnown e q.2) : allKnown us p = allKnown ts e := by
  induction us generalizing ts with
  | nil => cases ts with | nil => rfl | cons _ _ => simp at len
  | cons u us ih =>
    cases ts with
    | nil => simp at len
    | cons t ts =>
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at known
      have := ih (by simpa using len) known.2
      simp only [allKnown, all_eq, List.all_cons, known.1] at this ⊢; rw [this]
theorem begun_turned {hs us ts : List Ob} {p e : Ob} (len : us.length = ts.length) (known : ∀ q ∈ us.zip ts, isKnown p q.1 = isKnown e q.2) (s : Ob) :
    begun hs us p s = begun hs ts e s := by
  have : (zip hs us).flatMap (fun (h, t) => if isKnown p t then [h] else []) = (zip hs ts).flatMap fun (h, t) => if isKnown e t then [h] else [] := by
    simp only [zip_eq]
    induction hs generalizing us ts with
    | nil => rfl
    | cons h hs ih =>
      cases us with
      | nil => cases ts with | nil => rfl | cons _ _ => simp at len
      | cons u us =>
        cases ts with
        | nil => simp at len
        | cons t ts =>
          simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at known
          simp only [List.zip_cons_cons, List.flatMap_cons, known.1, ih (by simpa using len) known.2]
  simp only [begun, gather_eq]; rw [this]

theorem fits_turned {able : Able} {o leg leg' q q' : Ob} (g : goodTerms leg.items.tail = true) (t : Turned leg leg' q q')
    (each : ∀ x ∈ o.items.tail, (able w [.ofList (x :: leg.items.tail)] q).isSome = true → (able w [.ofList (x :: leg'.items.tail)] q').isSome = true)
    (f : fits o w able leg q = true) : fits o w able leg' q' = true := by
  have own := own_fits f g
  obtain ⟨h, g', len, known⟩ := t
  refine fits_to ?_
  cases fits_of f with
  | fact k f => refine .fact k ?_; simp only [factFits, Bool.and_eq_true, beq_iff_eq] at f ⊢; exact ⟨g', by rw [← len]; exact f.2⟩
  | type k f => refine .type k ?_; simp only [typeFits, Bool.and_eq_true, beq_iff_eq] at f ⊢; exact ⟨g', by rw [← len]; exact f.2⟩
  | asked k f => refine .asked k ?_; simp only [askedFits, Bool.and_eq_true] at f ⊢; exact ⟨by rw [← h]; exact f.1, g'⟩
  | least k f => refine .least k ?_; simp only [leastFits, Bool.and_eq_true] at f ⊢; exact ⟨⟨by rw [← h]; exact f.1.1, g'⟩, f.2⟩
  | any k f => refine .any k ?_; simp only [anyFits, Bool.and_eq_true, all_eq, List.all_eq_true] at f ⊢; exact ⟨g', fun x hx => each x hx (f.2 x hx)⟩
  | rule k f =>
    refine .rule k ?_
    simp only [ruleFits, Bool.and_eq_true, beq_iff_eq] at f ⊢
    exact ⟨⟨⟨g', f.1.1.2⟩, by rw [← len]; exact f.1.2⟩, by rw [← begun_turned len known]; exact f.2⟩
  | less k f =>
    refine .less k ?_
    simp only [lessFits, lessReady, Bool.and_eq_true, beq_iff_eq] at f ⊢
    exact ⟨⟨g', by rw [← len]; exact f.1.2⟩, by rw [← all_turned len known]; exact f.2⟩
  | function k f =>
    refine .function k ?_
    simp only [functionFits, functionReady, Bool.and_eq_true, beq_iff_eq] at f ⊢
    refine ⟨⟨g', by rw [← len]; exact f.1.2⟩, ?_⟩
    have f := f.2
    unfold inputs at f ⊢
    split at f
    · rename_i t; rw [ite_eq_left t, ← all_turned len known]; exact f
    · rename_i t
      rw [ite_eq_right t, ← all_turned (us := leg.items.tail.tail) (p := q) (by simp only [List.length_tail] at len ⊢; omega) fun p hp => known p ?_]; · exact f
      cases h1 : leg.items.tail with
      | nil => rw [h1] at hp; simp at hp
      | cons a as => cases h2 : leg'.items.tail with
        | nil => rw [h2] at hp; simp at hp
        | cons b bs => rw [h1, h2] at hp; exact .tail _ hp
  | none k => exact absurd k own.1
  | other k => exact absurd k own.2.1
  | amount k => exact absurd k own.2.2

theorem able_turned (deep : Nat) : ∀ {x : Ob} {us ts : List Ob} {p e : Ob}, goodTerms us = true → goodTerms ts = true → us.length = ts.length →
    (∀ q ∈ us.zip ts, isKnown p q.1 = isKnown e q.2) → (ableTo deep w [.ofList (x :: us)] p).isSome = true → (ableTo deep w [.ofList (x :: ts)] e).isSome = true := by
  induction deep with
  | zero => intro x us ts p e _ _ _ _ h; simp [ableTo] at h
  | succ deep ih =>
    intro x us ts p e gu gt len known h
    rw [able_one] at h ⊢
    split at h
    · rename_i f
      have f' : fits (w.look x) w (ableTo deep) (.ofList (x :: ts)) e = true :=
        fits_turned (leg := .ofList (x :: us)) gu ⟨rfl, gt, len, known⟩ (fun y _ hy => ih gu gt len known hy) f
      show Option.isSome (if fits (w.look x) w (ableTo deep) (.ofList (x :: ts)) e = true then some (mark (speaks (w.look x) (.ofList (x :: ts))) e) else none) = true
      rw [ite_eq_left f']; rfl
    · simp at h

/-- What may be known of some terms, as `patterns` has it. -/
theorem pattern_of (e : Ob) : ∀ ts : List Ob, ∃ p ∈ patterns ts.length, p.length = ts.length ∧ ∀ i t, ts[i]? = some t → isKnown (.ofList p) (.ofNat (i + 1)) = isKnown e t := by
  intro ts
  induction ts with
  | nil => exact ⟨[], by simp [patterns], rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨p, hp, len, known⟩ := ih
    refine ⟨(if isKnown e t then ("T" : Ob) else .nil) :: p, ?_, by simp [len], ?_⟩
    · simp only [List.length_cons, patterns, gather_eq, List.mem_flatMap]
      refine ⟨p, hp, ?_⟩
      split <;> simp
    · intro i u hu
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
        subst hu
        have : value (.ofNat 1) (.ofList ((if isKnown e t then ("T" : Ob) else .nil) :: p)) = if isKnown e t then ("T" : Ob) else .nil := rfl
        rw [isKnown, this]
        cases isKnown e t <;> rfl
      | succ i =>
        rw [← known i u (by simpa using hu)]
        rfl

/-! ### A world that stands for another where paths are checked -/

/-- What a name stands for there: as many roles whose facts are there. -/
def thereFor (n : Ob) (k : Nat) : Ob := .ofList ["any", .ofList ["fact", n, .ofList (upTo k), .nil, .nil, .nil]]
/-- Each name gives the same object in both, or one that is there where the other can be worked out whatever is known of it. -/
def Stands (deep : Nat) (now w : World) : Prop := ∀ h : Ob, now.look h = w.look h ∨ ∃ n k, now.look h = thereFor n k ∧
  ((w.look h).kind = "any" ∨ (w.look h).kind = "rule") ∧ ∀ leg q, goodTerms leg.items.tail = true → leg.items.tail.length = k → fits (w.look h) w (ableTo deep) leg q = true

theorem stands_kind {deep : Nat} (s : Stands deep now w) (h : Ob) : now.look h = w.look h ∨ (now.look h).kind = "any" ∧ ((w.look h).kind = "any" ∨ (w.look h).kind = "rule") := by
  rcases s h with e | ⟨n, k, e, kinds, -⟩
  · exact .inl e
  · exact .inr ⟨by rw [e]; rfl, kinds⟩
theorem stands_cost {deep : Nat} (s : Stands deep now w) (h leg e : Ob) : cost (now.look h) leg e = cost (w.look h) leg e ∧ ready (now.look h) leg e = ready (w.look h) leg e ∧
    speaks (now.look h) leg = speaks (w.look h) leg := by
  rcases stands_kind s h with e | ⟨k, k'⟩
  · rw [e]; exact ⟨rfl, rfl, rfl⟩
  · rcases k' with k' | k' <;> simp only [cost, ready, ready.other, speaks, speaks.other, Text.same, k, k', ruleCost, String.reduceBEq, Bool.false_eq_true, ite_true, ite_false] <;> exact ⟨rfl, trivial, rfl⟩
theorem stands_pick {deep : Nat} (s : Stands deep now w) (e : Ob) : ∀ legs, pickLeg now e legs = pickLeg w e legs
  | [] => rfl
  | leg :: legs => by simp only [pickLeg, stands_pick s e legs, (stands_cost s (leg.part 1) leg e).1, (stands_cost s (leg.part 1) leg e).2.1]
theorem stands_plan {deep : Nat} (s : Stands deep now w) : ∀ k path e, plan now k path e = plan w k path e
  | 0, _, _ => rfl
  | k + 1, path, e => by simp only [plan, stands_pick s, stands_plan s k, (stands_cost s _ _ e).2.2]

/-- What is asked of a world where a leg is checked is which paths can be worked out in it. -/
theorem fits_world {w w' : World} {able able' : Able} {o leg q : Ob} (k : o.kind ≠ "least") (h : ∀ path q after, able w path q = some after → able' w' path q = some after)
    (f : fits o w able leg q = true) : fits o w' able' leg q = true := by
  have f' : fits o w' (fun _ => able w) leg q = true := by
    rw [fits_kind] at f ⊢
    simp only [k, ite_false] at f ⊢
    exact f
  have f'' : fits o w' (fun _ => able' w') leg q = true := fits_mono (fun _ path q after => h path q after) f'
  rw [fits_kind] at f'' ⊢
  simp only [k, ite_false] at f'' ⊢
  exact f''

/-- **What can be worked out in a world that stands for another can be worked out in that.** -/
theorem stands_able {deep : Nat} (plain : Plain w) (s : Stands deep now w) (d : Nat) : ∀ path q after, ableTo d now path q = some after → ableTo (d + deep) w path q = some after := by
  induction d with
  | zero => intro path q after h; simp [ableTo] at h
  | succ d ih =>
    intro path q after h
    rw [show d + 1 + deep = d + deep + 1 by omega, ableTo_eq, ← stands_plan s]
    rw [ableTo_eq] at h
    generalize plan now path.length path q = legs at h ⊢
    induction legs generalizing q with
    | nil => exact h
    | cons leg legs ihl =>
      rw [List.foldl_cons, ableStep] at h ⊢
      split at h
      case isFalse => rw [ableStep_none] at h; simp at h
      rename_i f
      have f' : fits (w.look (leg.part 1)) w (ableTo (d + deep)) leg q = true := by
        rcases s (leg.part 1) with e | ⟨n, k, e, kinds, all⟩
        · rw [e] at f
          by_cases l : (w.look (leg.part 1)).kind = "least"
          · have : (leg.part 1).atomic = true := by
              rw [fits_kind] at f
              simp only [l, String.reduceEq, ite_true, ite_false, leastFits, Bool.and_eq_true] at f
              exact f.1.1
            exact absurd l (plain _ this).1
          · exact fits_world l (fun p q a h => ih p q a h) f
        · refine fits_mono (fun w p q a h => ableTo_mono (by omega) w p q a h) (all leg q ?_ ?_)
          all_goals
            rw [e, fits_kind] at f
            simp only [show (thereFor n k).kind = "any" from rfl, String.reduceEq, ite_true, ite_false, anyFits, Bool.and_eq_true, all_eq, List.all_eq_true] at f
          · exact f.1
          · have := f.2 (.ofList ["fact", n, .ofList (upTo k), .nil, .nil, .nil]) (.head _)
            cases d with
            | zero => simp [ableTo] at this
            | succ d =>
              rw [able_one] at this
              split at this
              · rename_i f
                have o : now.look ((Ob.ofList (.ofList ["fact", n, .ofList (upTo k), .nil, .nil, .nil] :: leg.items.tail)).part 1) =
                  .ofList ["fact", n, .ofList (upTo k), .nil, .nil, .nil] := rfl
                rw [o, fits_kind] at f
                simp only [show (Ob.ofList ["fact", n, .ofList (upTo k), .nil, .nil, .nil]).kind = "fact" from rfl, ite_true, factFits, Bool.and_eq_true, beq_iff_eq] at f
                exact f.2.trans (length_upTo k)
              · simp at this
      rw [ite_eq_left f', ← (stands_cost s (leg.part 1) leg q).2.2]
      exact ihl _ h

/-! ### The app in which each name that can be asked stands for facts that are there -/

theorem key_shown {h : Ob} (a : h.atomic = true) : (match h.key with | .num n => toString n | .text t => t) = h.shown := by
  cases h with
  | num n => rfl
  | text s =>
    show (match (match s.toNat? with | some n => if toString n == s then Atom.num n else .text s | none => .text s) with | .num n => toString n | .text t => t) = s
    split <;> rename_i k <;> split at k
    · split at k <;> simp_all
    · simp at k
    · split at k <;> simp_all
    · simpa using k.symm
  | list _ => simp [Ob.atomic] at a
  | cells _ => simp [Ob.atomic] at a
/-- Two names of the same cell stand for the same, and where there is no such cell for themselves. -/
theorem look_key {h n : Ob} (ah : h.atomic = true) (an : n.atomic = true) (e : h.key = n.key) : w.look h = w.look n ∨ (w.look h = .ofList [h] ∧ w.look n = .ofList [n]) := by
  simp only [World.look, ah, an, ite_true, Cells.fetch, e]
  split
  · exact .inl rfl
  · exact .inr ⟨rfl, rfl⟩
/-- What gives its facts by paths is asked by its terms alone. -/
theorem fits_tail {o leg leg' q : Ob} {able : Able} (k : o.kind = "any" ∨ o.kind = "rule") (e : leg.items.tail = leg'.items.tail) : fits o w able leg q = fits o w able leg' q := by
  rw [fits_kind, fits_kind]
  rcases k with k | k <;> simp only [k, String.reduceEq, ite_true, ite_false, anyFits, ruleFits, e]

theorem stands_store (plain : Plain w) (good : now.d.Good) {deep : Nat} (s : Stands deep now w) {n : Ob} (an : n.atomic = true) (rules : (rulesOf w n).isEmpty = false) {k : Nat}
    (all : ∀ p ∈ patterns k, (now.able [.ofList (n :: upTo k)] (.ofList p)).isSome = true) : Stands (deep + 100) { now with d := now.d.store n (thereFor n k) } w := by
  have kinds : (w.look n).kind = "any" ∨ (w.look n).kind = "rule" := by
    obtain ⟨y, hy⟩ : ∃ y, y ∈ rulesOf w n := by
      cases h : rulesOf w n with
      | nil => simp [h] at rules
      | cons y ys => exact ⟨y, .head _⟩
    rw [rulesOf, keep_eq, List.mem_filter] at hy
    exact kind_sources hy.1 (by simpa [Text.same] using hy.2) (plain n an).1
  have there : ∀ leg q, goodTerms leg.items.tail = true → leg.items.tail.length = k → fits (w.look n) w (ableTo (deep + 100)) leg q = true := by
    intro leg q g len
    obtain ⟨p, hp, lp, known⟩ := pattern_of q leg.items.tail
    rw [len] at hp
    obtain ⟨after, h⟩ := Option.isSome_iff_exists.1 (all p hp)
    have h := stands_able plain s 100 _ _ _ h
    rw [show 100 + deep = deep + 99 + 1 by omega, able_one] at h
    split at h
    case isFalse => simp at h
    rename_i f
    have same : (upTo k).length = leg.items.tail.length := by rw [length_upTo, len]
    have known : ∀ r ∈ (upTo k).zip leg.items.tail, isKnown (.ofList p) r.1 = isKnown q r.2 := by
      intro r hr
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
      rw [upTo_get] at h1
      split at h1
      · rw [← Option.some.inj h1]; exact known i _ h2
      · simp at h1
    have t : fits (w.look n) w (ableTo (deep + 99)) (.ofList (n :: leg.items.tail)) q = true :=
      fits_turned (leg := .ofList (n :: upTo k)) (good_upTo k) ⟨rfl, g, same, known⟩ (fun x _ hx => able_turned _ (good_upTo k) g same known hx) f
    rw [fits_tail (leg := .ofList (n :: leg.items.tail)) (leg' := leg) kinds rfl] at t
    exact fits_mono (fun w p q a h => ableTo_mono (by omega) w p q a h) t
  intro h
  by_cases c : h.atomic = true ∧ h.key = n.key
  · obtain ⟨ah, e⟩ := c
    refine .inr ⟨n, k, ?_, ?_⟩
    · show World.look { now with d := now.d.store n (thereFor n k) } h = _
      simp only [World.look, ah, ite_true]
      rw [Cells.fetch_store good, ite_eq_left e]
    · rcases look_key (w := w) ah an e with e' | ⟨e1, e2⟩
      · rw [e']; exact ⟨kinds, there⟩
      · have sh : h.shown = n.shown := by rw [← key_shown ah, ← key_shown an, e]
        rw [e2] at kinds there
        have k1 : (Ob.ofList [h]).kind = (Ob.ofList [n]).kind := sh
        rw [e1, k1]
        refine ⟨kinds, fun leg q g len => ?_⟩
        rw [← there leg q g len, fits_kind, fits_kind, k1]
        rcases kinds with k | k <;> rw [k] <;> rfl
  · have : World.look { now with d := now.d.store n (thereFor n k) } h = now.look h := by
      simp only [World.look]
      split
      · rename_i ah; rw [Cells.fetch_store good, ite_eq_right (fun e => c ⟨ah, e⟩)]
      · rfl
    rw [this]
    rcases s h with e | ⟨n', k', e, kinds, all⟩
    · exact .inl e
    · exact .inr ⟨n', k', e, kinds, fun leg q g len => fits_mono (fun w p q a h => ableTo_mono (by omega) w p q a h) (all leg q g len)⟩

theorem inTurn_length (rests : Ob → List Ob) : ∀ (k : Nat) (more : List (Bool × Ob)) (seen : Store) (out : List Ob), (inTurn rests k more seen out).length ≤ k + out.length
  | 0, _, _, out => by simp [inTurn]
  | _ + 1, [], _, out => by simp [inTurn]
  | k + 1, (opened, n) :: more, seen, out => by
    simp only [inTurn]
    split
    · have := inTurn_length rests k more seen (n :: out); simp only [List.length_cons] at this; omega
    · split
      · have := inTurn_length rests k more seen out; omega
      · have := inTurn_length rests k (each (fun m => (false, m)) (rests n) ++ (true, n) :: more) (seen.store n "T") out; omega

/-- **What compile works out in the app where names stand for facts that are there, can be worked out in the app.** -/
theorem asThere_stands (plain : Plain w) (good : w.d.Good) : ∃ deep, deep ≤ 100000000 ∧ Stands deep (asThere w) w ∧ (asThere w).schema = w.schema := by
  unfold asThere
  dsimp only
  have bound := inTurn_length (restsOn w) 1000000 (each (fun n => (false, n)) (keep (fun n => !(rulesOf w n).isEmpty) w.d.names)) .empty []
  generalize inTurn _ _ _ _ _ = ns at bound ⊢
  rw [fold_eq]
  have go : ∀ (ns : List Ob) (now : World) (deep : Nat), Stands deep now w → now.d.Good → now.schema = w.schema →
      ∃ deep', deep' ≤ deep + 100 * ns.length ∧ Stands deep' (ns.foldl (fun (now : World) n =>
        let vs := upTo (w.typesOf n).length
        if !n.atomic || (rulesOf w n).isEmpty || !all (fun p => (now.able [.ofList (n :: vs)] (.ofList p)).isSome) (patterns vs.length) then now
        else { now with d := now.d.store n (.ofList ["any", .ofList ["fact", n, .ofList vs, .nil, .nil, .nil]]) }) now) w ∧
        (ns.foldl (fun (now : World) n =>
        let vs := upTo (w.typesOf n).length
        if !n.atomic || (rulesOf w n).isEmpty || !all (fun p => (now.able [.ofList (n :: vs)] (.ofList p)).isSome) (patterns vs.length) then now
        else { now with d := now.d.store n (.ofList ["any", .ofList ["fact", n, .ofList vs, .nil, .nil, .nil]]) }) now).schema = w.schema := by
    intro ns
    induction ns with
    | nil => intro now deep s _ sc; exact ⟨deep, by simp, s, sc⟩
    | cons n ns ih =>
      intro now deep s g sc
      rw [List.foldl_cons]
      dsimp only
      split
      · obtain ⟨d, hd, r⟩ := ih now deep s g sc
        exact ⟨d, by simp only [List.length_cons]; omega, r⟩
      · rename_i c
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true, all_eq, List.all_eq_true, length_upTo] at c
        obtain ⟨d, hd, r⟩ := ih _ (deep + 100) (stands_store plain g s c.1.1 c.1.2 c.2) (Cells.good_store g _ _).1 sc
        exact ⟨d, by simp only [List.length_cons]; omega, r⟩
  obtain ⟨d, hd, r⟩ := go ns w 0 (fun h => .inl rfl) good rfl
  exact ⟨d, by simp only [List.length_nil] at bound; omega, r⟩

end Ast
