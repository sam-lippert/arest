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
      else if o.kind = "precedes" then PrecedesSays xs else False }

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
    (f : fits (w.look (leg.part 1)) able leg q = true)
    (paths : ∀ path q after, able path q = some after → Same M M' path)
    (own : (w.look (leg.part 1)).kind ≠ "none" → (w.look (leg.part 1)).kind ≠ "other" → (w.look (leg.part 1)).kind ≠ "count" →
      ∀ env, M.P (leg.part 1).den ((leg.items.tail.map Ob.den).map (mean env)) ↔ M'.P (leg.part 1).den ((leg.items.tail.map Ob.den).map (mean env))) :
    ∀ env, Holds M leg.den env ↔ Holds M' leg.den env := by
  intro env
  rw [fits_kind] at f
  by_cases h5 : (w.look (leg.part 1)).kind = "none"
  · simp [h5] at f
    simp only [noneFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists] at f
    obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, -⟩, -⟩, after, ab⟩ := f
    have p := paths _ _ _ ab
    rw [three n a2 a3, holds_none M _ _ _ _ (by rw [o.kind, h5]), holds_none M' _ _ _ _ (by rw [o'.kind, h5])]
    refine not_congr (exists_congr fun env' => and_congr_right fun _ => ?_)
    rw [den_mem, den_mem]
    exact ⟨fun h l hl => (p l hl env').1 (h l hl), fun h l hl => (p l hl env').2 (h l hl)⟩
  by_cases h6 : (w.look (leg.part 1)).kind = "other"
  · simp [h6] at f
    simp only [otherFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at f
    obtain ⟨⟨⟨⟨⟨n, a2⟩, a3⟩, -⟩, -⟩, -⟩ := f
    rw [three n a2 a3, holds_other M _ _ _ _ (by rw [o.kind, h6]), holds_other M' _ _ _ _ (by rw [o'.kind, h6])]
  by_cases h7 : (w.look (leg.part 1)).kind = "count"
  · simp [h7] at f
    simp only [countFits, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at f
    obtain ⟨⟨⟨⟨⟨⟨⟨n, a3⟩, a4⟩, a5⟩, -⟩, -⟩, -⟩, f⟩ := f
    split at f
    case h_2 => simp at f
    rename_i after ab
    have p := paths _ _ _ ab
    rw [five n a3 a4 a5, holds_count M _ _ _ _ _ _ (by rw [o.kind, h7]), holds_count M' _ _ _ _ _ _ (by rw [o'.kind, h7])]
    refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => ?_
    refine iff_congr Iff.rfl (exists_congr fun env' => and_congr_right fun _ => and_congr_left fun _ => ?_)
    rw [den_mem, den_mem]
    exact ⟨fun h l hl => (p l hl env').1 (h l hl), fun h l hl => (p l hl env').2 (h l hl)⟩
  · have ne : (w.look (leg.part 1)).kind ≠ "" := by
      intro e; simp [e] at f
    rw [leg_den leg ne, holds_fact M _ _ _ (by rw [o.kind]; exact ⟨h5, h6, h7⟩), holds_fact M' _ _ _ (by rw [o'.kind]; exact ⟨h5, h6, h7⟩)]
    exact own h5 h6 h7 env

theorem ruleSays_same {M M' : Meaning} {o : Ob} (s : Same M M' (o.part 3).items) (xs : List Obj) : RuleSays M o.den xs ↔ RuleSays M' o.den xs := by
  refine exists_congr fun env => and_congr_right fun _ => ?_
  rw [← Ob.den_part, Ob.den_items, den_mem, den_mem]
  exact ⟨fun h l hl => (s l hl env).1 (h l hl), fun h l hl => (s l hl env).2 (h l hl)⟩

theorem fits_other {o leg q : Ob} {able : Able} (f : fits o able leg q = true) (h1 : o.kind ≠ "none") (h2 : o.kind ≠ "other") (h3 : o.kind ≠ "count") :
    o.kind = "fact" ∨ o.kind = "type" ∨ o.kind = "rule" ∨ o.kind = "any" ∨ o.kind = "precedes" := by
  rw [fits_kind] at f
  by_cases a : o.kind = "fact"; · exact .inl a
  by_cases b : o.kind = "type"; · exact .inr (.inl b)
  by_cases c : o.kind = "rule"; · exact .inr (.inr (.inl c))
  by_cases d : o.kind = "any"; · exact .inr (.inr (.inr (.inl d)))
  by_cases e : o.kind = "precedes"; · exact .inr (.inr (.inr (.inr e)))
  simp [a, b, c, d, e, h1, h2, h3] at f

theorem any_single {able : Able} {M M' : Meaning} (o : Of w M) (o' : Of w M') (single : Single M able) {x : Ob} {ts : List Ob} {q after : Ob} (g : goodTerms ts = true)
    (ab : able [.ofList (x :: ts)] q = some after) (s : Same M M' [.ofList (x :: ts)]) (env : Env) :
    M.P x.den ((ts.map Ob.den).map (mean env)) ↔ M'.P x.den ((ts.map Ob.den).map (mean env)) := by
  have k := (single _ _ _ _ g ab).1
  have k' : ((M'.look x.den).kind ≠ "none" ∧ (M'.look x.den).kind ≠ "other" ∧ (M'.look x.den).kind ≠ "count") := by
    rw [o'.kind, ← o.kind]; exact k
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
    ((w.look h).kind = "precedes" ∧ PrecedesSays xs) := by
  show (if ((w.round n).look h.den).kind = "fact" then FactSays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "type" then TypeSays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "rule" then RuleSays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "any" then AnySays (w.round n) ((w.round n).look h.den) xs
    else if ((w.round n).look h.den).kind = "precedes" then PrecedesSays xs else False) ↔ _
  rw [round_kind, (of_round n).look]
  by_cases a : (w.look h).kind = "fact"; · simp [a]
  by_cases b : (w.look h).kind = "type"; · simp [b]
  by_cases c : (w.look h).kind = "rule"; · simp [c]
  by_cases d : (w.look h).kind = "any"; · simp [d]
  by_cases e : (w.look h).kind = "precedes"; · simp [e]
  simp [a, b, c, d, e]

theorem able_mem {deep : Nat} {path : List Ob} {q after : Ob} (h : ableTo w (deep + 1) path q = some after) :
    ∀ leg ∈ path, ∃ q, fits (w.look (leg.part 1)) (ableTo w deep) leg q = true := by
  rw [ableTo_eq] at h
  exact fun leg hl => able_legs _ _ _ _ _ h leg ((plan_perm w path.length path q).mem_iff.2 hl)

/-- What can be worked out within so many rounds is the same in every round after them. -/
theorem rounds_same (deep : Nat) : ∀ path q after, ableTo w deep path q = some after →
    ∀ n m, deep ≤ n → deep ≤ m → Same (w.round n) (w.round m) path := by
  induction deep with
  | zero => intro path q after h; simp [ableTo] at h
  | succ deep ih =>
    intro path q after h n m hn hm leg hl
    obtain ⟨q', f⟩ := able_mem h leg hl
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine holds_same (of_round _) (of_round _) f (fun path q after ab => ih path q after ab _ _ (by omega) (by omega)) fun k1 k2 k3 env => ?_
    have on := of_round (w := w) n
    have om := of_round (w := w) m
    rw [round_says, round_says]
    have kinds := fits_other f k1 k2 k3
    rw [fits_kind] at f
    rcases kinds with k | k | k | k | k
    · simp [k, factSays_of on om]
    · simp [k, typeSays_of on om]
    · simp [k] at f
      simp only [ruleFits, Bool.and_eq_true] at f
      obtain ⟨-, f⟩ := f
      split at f
      case h_2 => simp at f
      rename_i ab
      simp [k, ruleSays_same (ih _ _ _ ab n m (by omega) (by omega))]
    · simp [k] at f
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
    · simp [k]

theorem same_trans {M M' M'' : Meaning} {path : List Ob} (h : Same M M' path) (h' : Same M' M'' path) : Same M M'' path :=
  fun leg hl env => (h leg hl env).trans (h' leg hl env)
theorem same_symm {M M' : Meaning} {path : List Ob} (h : Same M M' path) : Same M' M path := fun leg hl env => (h leg hl env).symm

/-- What is the same in every round from some round on is so in the population. -/
theorem settled {h : Obj} {xs : List Obj} {S : Prop} (n : Nat) (s : ∀ m, n ≤ m → ((w.round m).P h xs ↔ S)) : w.meaning.P h xs ↔ S := by
  constructor
  · rintro ⟨k, hk⟩; exact (s (max n k) (by omega)).1 (hk _ (by omega))
  · intro hs; exact ⟨n, fun m hm => (s m hm).2 hs⟩

/-- What can be worked out says of the population what it says of the rounds. -/
theorem meaning_same (deep : Nat) : ∀ path q after, ableTo w deep path q = some after → ∀ n, deep ≤ n → Same w.meaning (w.round n) path := by
  induction deep with
  | zero => intro path q after h; simp [ableTo] at h
  | succ deep ih =>
    intro path q after h n hn leg hl
    obtain ⟨q', f⟩ := able_mem h leg hl
    refine holds_same of_meaning (of_round _) f (fun path q after ab => ih path q after ab n (by omega)) fun k1 k2 k3 env => ?_
    have ne : (w.look (leg.part 1)).kind ≠ "" := by
      rcases fits_other f k1 k2 k3 with k | k | k | k | k <;> rw [k] <;> decide
    refine settled n fun m hm => ?_
    have := rounds_same (deep + 1) path q after h m n (by omega) hn leg hl env
    rw [leg_den leg ne, holds_fact _ _ _ _ (by rw [round_kind]; exact ⟨k1, k2, k3⟩), holds_fact _ _ _ _ (by rw [round_kind]; exact ⟨k1, k2, k3⟩)] at this
    exact this

/-- **Every state has its population.** -/
theorem meaning_populated (w : World) (deep : Nat) : Populated w w.meaning (ableTo w deep) := by
  have ob : ∀ h : Obj, (w.meaning.look h) = (w.look h.toOb).den := fun _ => rfl
  refine ⟨fun h k xs => ?_, fun h k xs => ?_, fun h k xs => ?_, fun h k q after ab xs => ?_, fun h k ts q g f env => ?_⟩
  · rw [ob, kind_den] at k
    rw [ob]
    refine settled 1 fun m hm => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := round_says (w := w) m h.toOb xs
    rw [den_toOb] at this
    rw [this, factSays_of (of_round m) of_meaning]; simp [k]
  · rw [ob, kind_den] at k
    rw [ob]
    refine settled 1 fun m hm => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := round_says (w := w) m h.toOb xs
    rw [den_toOb] at this
    rw [this, typeSays_of (of_round m) of_meaning]; simp [k]
  · rw [ob, kind_den] at k
    refine settled 1 fun m hm => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := round_says (w := w) m h.toOb xs
    rw [den_toOb] at this
    rw [this]; simp [k]
  · refine settled (deep + 1) fun m hm => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [round_says, ruleSays_same (same_symm (meaning_same deep _ _ _ ab m (by omega)))]; simp [k]
  · refine settled (deep + 1) fun m hm => ?_
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [round_says]
    have : AnySays (w.round m) (w.look h).den ((ts.map Ob.den).map (mean env)) ↔ AnySays w.meaning (w.look h).den ((ts.map Ob.den).map (mean env)) := by
      refine exists_congr fun p => and_congr_right fun hp => ?_
      rw [Ob.den_items, ← List.map_tail, List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨after, ab⟩ := f x hx
      exact any_single (of_round m) of_meaning (single_able (of_round m).kind deep) g ab (same_symm (meaning_same deep _ _ _ ab m (by omega))) env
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

/-- **What `World.ask` gives of a path is just what the path says** (AREST, Lemma 2, by Codd's reduction of 1972): the values that agree with the way and make every leg hold are
those with which one of the ways agrees that come back, and in all of those the same is known. -/
theorem ask_says (made : w.Made) {path : List Ob} {e q after : Ob} (able : w.able path q = some after) (al : Alike e q := by exact fun _ => rfl) :
    (∀ env, (∃ e' ∈ w.ask path e, Agrees e' env) ↔ Agrees e env ∧ ∀ leg ∈ path, Holds w.meaning leg.den env) ∧
      ∀ e' ∈ w.ask path e, Alike e' after :=
  solve_says (meaning_keeps made) (meaning_populated w) 1000 path q after able e al

end Ast
