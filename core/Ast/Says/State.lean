import Ast.Says.Solve
import Ast.Says.Cells
/-! What a state says: its rows, the object behind each name, and the population that follows. The population is worked out from the
rows in rounds, each rule from what the round before it gave, and a fact is in it when it is in every round from some round on.
So `World.ask` gives what a path says in every state whose relations were made by `store`, and nothing is assumed of the app. -/
namespace Ast
open Sq

theorem key_den {x y : Ob} (h : x.den = y.den) : x.key = y.key := by
  have num : ∀ (n : Nat) (s : String), Ob.den (.num n) = Ob.den (.text s) → Ob.key (.num n) = Ob.key (.text s) := by
    intro n s h
    obtain rfl : toString n = s := by simpa [Ob.den] using h
    simp only [Ob.key]
    rw [show toString n = n.repr from rfl, Nat.toNat?_repr]
    simp
  have list : ∀ x : Ob, x.atomic = false → x.key = .text "" := by intro x h; cases x <;> simp_all [Ob.atomic, Ob.key]
  have same : x.atomic = y.atomic := by rw [← Ob.atomic_den, h, Ob.atomic_den]
  cases ha : x.atomic with
  | false => rw [list x ha, list y (same ▸ ha)]
  | true =>
    have hb := same ▸ ha
    cases x <;> cases y <;> simp only [Ob.atomic, Bool.false_eq_true] at ha hb
    · simp only [Ob.den, Obj.atom.injEq] at h; rw [Nat.repr_injective h]
    · exact num _ _ h
    · exact (num _ _ h.symm).symm
    · simp only [Ob.den, Obj.atom.injEq] at h; rw [h]

theorem fetch_den (none none' : Ob) (s : Store) {x y : Ob} (h : x.den = y.den) (hn : none.den = none'.den) :
    (s.fetch none x).den = (s.fetch none' y).den := by
  simp only [Cells.fetch, key_den h]; split <;> simp [hn]

theorem look_den (w : World) {x y : Ob} (h : x.den = y.den) : (w.look x).den = (w.look y).den := by
  have same : x.atomic = y.atomic := by rw [← Ob.atomic_den, h, Ob.atomic_den]
  simp only [World.look, same]
  split
  · exact fetch_den _ _ _ h (by simp [h])
  · exact h

/-- The rows of a relation in FILE. -/
def World.rows (w : World) (t row : Obj) : Prop := ∃ c ∈ (w.file.at' t.toOb).asStore.tree.toList, c.2.den = row

/-- What there is after so many rounds. -/
def World.round (w : World) : Nat → Meaning
  | 0 => { look := fun x => (w.look x.toOb).den, rows := w.rows, P := fun _ _ => False }
  | n + 1 =>
    let M := w.round n
    { M with P := fun h xs =>
      let o := M.look h
      if o.kind = "fact" then FactSays M o xs else if o.kind = "type" then TypeSays M o xs
      else if o.kind = "rule" then RuleSays M o xs else if o.kind = "any" then AnySays M o xs
      else if o.kind = "precedes" then PrecedesSays xs else if o.kind = "function" then FunctionSays o xs else False }

/-- What a state says. -/
def World.meaning (w : World) : Meaning :=
  { look := fun x => (w.look x.toOb).den, rows := w.rows, P := fun h xs => ∃ n, ∀ m, n ≤ m → (w.round m).P h xs }

variable {w : World}

theorem round_look (n : Nat) (x : Obj) : (w.round n).look x = (w.look x.toOb).den := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem round_rows (n : Nat) : (w.round n).rows = w.rows := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem look_ob (h : Ob) : (w.look h.den.toOb).den = (w.look h).den := look_den w (den_toOb _)
theorem round_kind (n : Nat) (h : Ob) : ((w.round n).look h.den).kind = (w.look h).kind := by rw [round_look, look_ob, kind_den]
theorem meaning_look (h : Ob) : w.meaning.look h.den = (w.look h).den := look_ob h
theorem meaning_kind (h : Ob) : (w.meaning.look h.den).kind = (w.look h).kind := by rw [meaning_look, kind_den]

/-- Two meanings of a state, which differ at most in the population. -/
structure Of (w : World) (M : Meaning) : Prop where
  look : ∀ h : Ob, M.look h.den = (w.look h).den
  rows : M.rows = w.rows
theorem of_round (n : Nat) : Of w (w.round n) := ⟨fun h => by rw [round_look, look_ob], round_rows n⟩
theorem of_meaning : Of w w.meaning := ⟨meaning_look, rfl⟩
theorem Of.kind {M : Meaning} (o : Of w M) (h : Ob) : (M.look h.den).kind = (w.look h).kind := by rw [o.look, kind_den]

/-- That a path says the same in two populations. -/
def Same (M M' : Meaning) (path : List Ob) : Prop := ∀ leg ∈ path, ∀ env, Holds M leg.den env ↔ Holds M' leg.den env

/-- What a leg says, by its kind, where it can be worked out: only on the population of its own name, and on its own path. -/
theorem holds_same {M M' : Meaning} (o : Of w M) (o' : Of w M') {able : Able} {leg q : Ob}
    (f : fits (w.look (leg.part 1)) w able leg q = true)
    (paths : ∀ path q after, able w path q = some after → Same M M' path)
    (own : Own (w.look (leg.part 1)).kind →
      ∀ env, M.P (leg.part 1).den ((leg.items.tail.map Ob.den).map (mean env)) ↔ M'.P (leg.part 1).den ((leg.items.tail.map Ob.den).map (mean env))) :
    ∀ env, Holds M leg.den env ↔ Holds M' leg.den env := by
  intro env
  have alone : ∀ k : Own (w.look (leg.part 1)).kind, (w.look (leg.part 1)).kind ≠ "" → (Holds M leg.den env ↔ Holds M' leg.den env) := by
    intro k ne
    rw [leg_den leg ne, holds_fact M _ _ _ (by rw [o.kind]; exact k), holds_fact M' _ _ _ (by rw [o'.kind]; exact k)]
    exact own k env
  cases fits_of f with
  | none k f =>
    simp only [noneFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists] at f
    obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, -⟩, -⟩, after, ab⟩ := f
    have p := paths _ _ _ ab
    rw [three n a2 a3, holds_none M _ _ _ _ (by rw [o.kind, k]), holds_none M' _ _ _ _ (by rw [o'.kind, k])]
    refine not_congr (exists_congr fun env' => and_congr_right fun _ => ?_)
    rw [den_mem, den_mem]
    exact ⟨fun h l hl => (p l hl env').1 (h l hl), fun h l hl => (p l hl env').2 (h l hl)⟩
  | other k f =>
    simp only [otherFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at f
    obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, -⟩, -⟩, -⟩ := f
    rw [three n a2 a3, holds_other M _ _ _ _ (by rw [o.kind, k]), holds_other M' _ _ _ _ (by rw [o'.kind, k])]
  | amount k f =>
    simp only [countFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at f
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨n, a3⟩, a4⟩, a5⟩, -⟩, -⟩, -⟩, -⟩, f⟩ := f
    split at f
    case h_2 => simp at f
    rename_i after ab
    have p := paths _ _ _ ab
    rw [six n a3 a4 a5, holds_amount M _ _ _ _ _ _ _ (by rw [o.kind]; exact k), holds_amount M' _ _ _ _ _ _ _ (by rw [o'.kind]; exact k), o.kind, o'.kind]
    refine exists_congr fun l => and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun x => ?_
    refine iff_congr Iff.rfl (exists_congr fun env' => and_congr_right fun _ => and_congr_left fun _ => ?_)
    rw [den_mem, den_mem]
    exact ⟨fun h l hl => (p l hl env').1 (h l hl), fun h l hl => (p l hl env').2 (h l hl)⟩
  | fact k | rule k | any k | least k | asked k | type k | less k | function k =>
    exact alone (by rw [k]; decide) (by rw [k]; decide)

theorem ruleSays_same {M M' : Meaning} {o : Ob} (s : Same M M' (o.part 3).items) (xs : List Obj) : RuleSays M o.den xs ↔ RuleSays M' o.den xs := by
  refine exists_congr fun env => and_congr_right fun _ => ?_
  rw [← Ob.den_part, Ob.den_items, den_mem, den_mem]
  exact ⟨fun h l hl => (s l hl env).1 (h l hl), fun h l hl => (s l hl env).2 (h l hl)⟩

theorem any_single {able : List Ob → Ob → Option Ob} {M M' : Meaning} (o : Of w M) (o' : Of w M') (single : Single M able) {x : Ob} {ts : List Ob} {q after : Ob}
    (g : goodTerms ts = true) (ab : able [.ofList (x :: ts)] q = some after) (s : Same M M' [.ofList (x :: ts)]) (env : Env) :
    M.P x.den ((ts.map Ob.den).map (mean env)) ↔ M'.P x.den ((ts.map Ob.den).map (mean env)) := by
  have k := (single _ _ _ _ g ab).1
  have k' : Own (M'.look x.den).kind := by rw [o'.kind, ← o.kind]; exact k
  have := s _ (List.mem_singleton.2 rfl) env
  rw [Ob.den_ofList, List.map_cons, holds_fact M _ _ _ k, holds_fact M' _ _ _ k'] at this
  exact this

theorem factSays_of {M M' : Meaning} (o : Of w M) (o' : Of w M') (x : Obj) (xs : List Obj) : FactSays M x xs ↔ FactSays M' x xs := by
  simp only [FactSays, o.rows, o'.rows]
theorem typeSays_of {M M' : Meaning} (o : Of w M) (o' : Of w M') (x : Obj) (xs : List Obj) : TypeSays M x xs ↔ TypeSays M' x xs := by
  simp only [TypeSays, o.rows, o'.rows]

/-- What one round more says of a name. -/
theorem round_says (n : Nat) (h : Ob) (xs : List Obj) : (w.round (n + 1)).P h.den xs ↔
    ((w.look h).kind = "fact" ∧ FactSays (w.round n) (w.look h).den xs) ∨ ((w.look h).kind = "type" ∧ TypeSays (w.round n) (w.look h).den xs) ∨
    ((w.look h).kind = "rule" ∧ RuleSays (w.round n) (w.look h).den xs) ∨ ((w.look h).kind = "any" ∧ AnySays (w.round n) (w.look h).den xs) ∨
    ((w.look h).kind = "precedes" ∧ PrecedesSays xs) ∨ ((w.look h).kind = "function" ∧ FunctionSays (w.look h).den xs) := by
  show (if ((w.round n).look h.den).kind = "fact" then FactSays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "type" then TypeSays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "rule" then RuleSays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "any" then AnySays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "precedes" then PrecedesSays xs
    else if ((w.round n).look h.den).kind = "function" then FunctionSays ((w.round n).look h.den) xs else False) ↔ _
  rw [round_kind, (of_round n).look]
  by_cases a : (w.look h).kind = "fact"; · simp [a]
  by_cases b : (w.look h).kind = "type"; · simp [b]
  by_cases c : (w.look h).kind = "rule"; · simp [c]
  by_cases d : (w.look h).kind = "any"; · simp [d]
  by_cases e : (w.look h).kind = "precedes"; · simp [e]
  by_cases f : (w.look h).kind = "function"; · simp [f]
  simp [a, b, c, d, e, f]

theorem able_mem {deep : Nat} {path : List Ob} {q after : Ob} (h : ableTo (deep + 1) w path q = some after) :
    ∀ leg ∈ path, ∃ q, fits (w.look (leg.part 1)) w (ableTo deep) leg q = true := by
  rw [ableTo_eq] at h
  exact fun leg hl => able_legs _ _ _ _ _ h leg ((plan_perm w path.length path q).mem_iff.2 hl)

/-- What can be worked out within so many rounds is the same in every round after them. -/
theorem rounds_same (plain : Plain w) (deep : Nat) : ∀ path q after, ableTo deep w path q = some after →
    ∀ n m, deep ≤ n → deep ≤ m → Same (w.round n) (w.round m) path := by
  induction deep with
  | zero => intro path q after h; simp [ableTo] at h
  | succ deep ih =>
    intro path q after h n m hn hm leg hl
    obtain ⟨q', f⟩ := able_mem h leg hl
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine holds_same (of_round _) (of_round _) f (fun path q after ab => ih path q after ab _ _ (by omega) (by omega)) fun own env => ?_
    have on := of_round (w := w) n
    have om := of_round (w := w) m
    rw [round_says, round_says]
    cases fits_of f with
    | none k => exact absurd k own.1
    | other k => exact absurd k own.2.1
    | amount k => exact absurd k own.2.2
    | least k f => simp only [leastFits, Bool.and_eq_true] at f; exact absurd k (plain _ f.1.1).1
    | asked k f => simp only [askedFits, Bool.and_eq_true] at f; exact absurd k (plain _ f.1).2
    | fact k => simp [k, factSays_of on om]
    | type k => simp [k, typeSays_of on om]
    | less k => simp [k]
    | function k => simp [k]
    | rule k f =>
      simp only [ruleFits, Bool.and_eq_true] at f
      obtain ⟨-, f⟩ := f
      split at f
      case h_2 => simp at f
      rename_i ab
      simp [k, ruleSays_same (ih _ _ _ ab n m (by omega) (by omega))]
    | any k f =>
      simp only [anyFits, Bool.and_eq_true, all_eq, List.all_eq_true, Option.isSome_iff_exists] at f
      obtain ⟨g, f⟩ := f
      have : AnySays (w.round n) (w.look (leg.part 1)).den ((leg.items.tail.map Ob.den).map (mean env)) ↔
          AnySays (w.round m) (w.look (leg.part 1)).den ((leg.items.tail.map Ob.den).map (mean env)) := by
        refine exists_congr fun p => and_congr_right fun hp => ?_
        rw [Ob.den_items, ← List.map_tail, List.mem_map] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        obtain ⟨after, ab⟩ := f x hx
        exact any_single on om (single_able on.kind deep) g ab (ih _ _ _ ab n m (by omega) (by omega)) env
      rw [this]; simp only [k]; simp

theorem same_trans {M M' M'' : Meaning} {path : List Ob} (h : Same M M' path) (h' : Same M' M'' path) : Same M M'' path :=
  fun leg hl env => (h leg hl env).trans (h' leg hl env)
theorem same_symm {M M' : Meaning} {path : List Ob} (h : Same M M' path) : Same M' M path := fun leg hl env => (h leg hl env).symm

/-- What is the same in every round from some round on is so in the population. -/
theorem from_there {h : Obj} {xs : List Obj} {S : Prop} (n : Nat) (s : ∀ m, n ≤ m → ((w.round m).P h xs ↔ S)) : w.meaning.P h xs ↔ S := by
  constructor
  · rintro ⟨k, hk⟩; exact (s (max n k) (by omega)).1 (hk _ (by omega))
  · intro hs; exact ⟨n, fun m hm => (s m hm).2 hs⟩

/-- What can be worked out says of the population what it says of the rounds. -/
theorem meaning_same (plain : Plain w) (deep : Nat) : ∀ path q after, ableTo deep w path q = some after → ∀ n, deep ≤ n → Same w.meaning (w.round n) path := by
  induction deep with
  | zero => intro path q after h; simp [ableTo] at h
  | succ deep ih =>
    intro path q after h n hn leg hl
    obtain ⟨q', f⟩ := able_mem h leg hl
    refine holds_same of_meaning (of_round _) f (fun path q after ab => ih path q after ab n (by omega)) fun own env => ?_
    have ne : (w.look (leg.part 1)).kind ≠ "" := by
      intro e; rw [fits_kind, e] at f; simp at f
    refine from_there n fun m hm => ?_
    have := rounds_same plain (deep + 1) path q after h m n (by omega) hn leg hl env
    rw [leg_den leg ne, holds_fact _ _ _ _ (by rw [round_kind]; exact own), holds_fact _ _ _ _ (by rw [round_kind]; exact own)] at this
    exact this

/-- **Every state has its population.** -/
theorem meaning_populated (w : World) (plain : Plain w) (deep : Nat) : Populated w w.meaning (ableTo deep w) := by
  have ob : ∀ h : Obj, (w.meaning.look h) = (w.look h.toOb).den := fun _ => rfl
  -- what each round after the first says of a name
  have each : ∀ (h : Obj) (xs : List Obj) (m : Nat), 1 ≤ m → ((w.round m).P h xs ↔ (w.round (m - 1 + 1)).P h.toOb.den xs) := by
    intro h xs m hm; rw [den_toOb, Nat.sub_add_cancel hm]
  refine ⟨fun h k xs => ?_, fun h k xs => ?_, fun h k xs => ?_, fun h k xs => ?_, fun h k q after ab xs => ?_, fun h k ts q g f env => ?_⟩
  · rw [ob, kind_den] at k
    rw [ob]
    refine from_there 1 fun m hm => ?_
    rw [each h xs m hm, round_says, factSays_of (of_round _) of_meaning]; simp [k]
  · rw [ob, kind_den] at k
    rw [ob]
    refine from_there 1 fun m hm => ?_
    rw [each h xs m hm, round_says, typeSays_of (of_round _) of_meaning]; simp [k]
  · rw [ob, kind_den] at k
    refine from_there 1 fun m hm => ?_
    rw [each h xs m hm, round_says]; simp [k]
  · rw [ob, kind_den] at k
    rw [ob]
    refine from_there 1 fun m hm => ?_
    rw [each h xs m hm, round_says]; simp [k]
  · refine from_there (deep + 1) fun m hm => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [round_says, ruleSays_same (same_symm (meaning_same plain deep _ _ _ ab m (by omega)))]; simp [k]
  · refine from_there (deep + 1) fun m hm => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [round_says]
    have : AnySays (w.round m) (w.look h).den ((ts.map Ob.den).map (mean env)) ↔ AnySays w.meaning (w.look h).den ((ts.map Ob.den).map (mean env)) := by
      refine exists_congr fun p => and_congr_right fun hp => ?_
      rw [Ob.den_items, ← List.map_tail, List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨after, ab⟩ := f x hx
      exact any_single (of_round m) of_meaning (single_able (of_round m).kind deep) g ab (same_symm (meaning_same plain deep _ _ _ ab m (by omega))) env
    rw [this]; simp only [k]; simp

/-- That the relations of FILE were made by `store`. -/
def World.Made (w : World) : Prop := ∀ t, (w.file.at' t).asStore.Good

theorem meaning_keeps (made : w.Made) : Keeps w w.meaning := by
  have at_den : ∀ t : Ob, w.file.at' t.den.toOb = w.file.at' t := by
    intro t; simp only [Cells.at', Cells.fetch, key_den (den_toOb t.den)]
  refine ⟨fun h => (meaning_look h).symm, fun t cs vs c hc => ?_, fun t cs vs row hr ha => ?_⟩
  · rw [Cells.restrict_eq (made t)] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact ⟨c', by rw [at_den]; exact (List.mem_filter.1 hc').1, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := hr
    rw [at_den] at hc
    rw [Cells.restrict_eq (made t)]
    refine ⟨Ob.ofCell c, List.mem_map_of_mem (List.mem_filter.2 ⟨hc, ?_⟩), rfl⟩
    rw [Cells.agrees_iff]
    exact fun p hp => by rw [Ob.den_part]; exact ha p hp

/-- What the statements take from a state: that the relations of FILE were made by `store`; and still that no fact type depends on itself, and that a sum is
the same in any order. -/
structure World.Sane (w : World) : Prop where
  made : w.Made
  plain : Plain w
  adds : AddsUp

/-- **What `World.ask` gives of a path is just what the path says** (AREST, Lemma 2, by Codd's reduction of 1972): the values that agree with the way and make every leg hold are
those with which one of the ways agrees that come back, and in all of those the same is known. -/
theorem ask_says (sane : w.Sane) {path : List Ob} {e q after : Ob} {deep : Nat} (able : ableTo deep w path q = some after) (enough : deep ≤ 1000000000)
    (al : Alike e q := by exact fun _ => rfl) :
    (∀ env, (∃ e' ∈ w.ask path e, Agrees e' env) ↔ Agrees e env ∧ ∀ leg ∈ path, Holds w.meaning leg.den env) ∧
      ∀ e' ∈ w.ask path e, Alike e' after :=
  solve_says sane.adds (meaning_keeps sane.made) sane.plain (meaning_populated w sane.plain) 1000000000 path q after (ableTo_mono enough _ _ _ _ able) e al

end Ast
