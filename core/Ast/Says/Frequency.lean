import Ast.Says.Facts
import Ast.Says.Numbers
/-! How often something may stand in roles: frequency, and of no role the cardinality of a population (Halpin 2001, sections 7.2 and 7.4). -/
namespace Ast
open Sq

variable {w : World}

/-- What stands in the roles of the key in a fact, stands there in at least so many facts, and in at most so many. The facts are a finite list, each once. -/
def Frequent (P : Obj → List Obj → Prop) (p : Obj) (n : Nat) (key : List Nat) (least : Nat) (most : Option Nat) : Prop :=
  ∀ xs : List Obj, xs.length = n → P p xs → ∃ l : List (List Obj), l.Nodup ∧
    (∀ ys, ys ∈ l ↔ ys.length = n ∧ P p ys ∧ ∀ k ∈ key, ys[k - 1]? = xs[k - 1]?) ∧ least ≤ l.length ∧ ∀ m, most = some m → l.length ≤ m

/-- All facts of a name are a finite list, if they can be asked for. -/
theorem facts_list (made : w.Sane) {p : Ob} {n : Nat} (work : Works w [.ofList (p :: upTo n)] n) :
    ∃ l : List (List Obj), l.Nodup ∧ ∀ xs, xs ∈ l ↔ w.meaning.P p.den xs ∧ xs.length = n := by
  obtain ⟨deep, enough, after, able⟩ := work
  have len : (fill n Ob.nil).length = n := by rw [fill_eq, List.length_replicate]
  have able' : ableTo deep w [.ofList (p :: upTo (fill n Ob.nil).length)] (blank n) = some after := by rw [len]; exact able
  refine ⟨(w.facts p (fill n .nil)).map fun v => v.items.map Ob.den, project_once _ _, fun xs => ?_⟩
  have says := facts_says made able' enough (fun _ => rfl) xs
  rw [len] at says
  have shape : ∀ v ∈ w.facts p (fill n .nil), v.den = .seq (v.items.map Ob.den) := by
    intro v hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (mem_of_distinct hv)
    rw [Ob.den_ofList]; rfl
  rw [List.mem_map]
  refine Iff.trans ⟨?_, ?_⟩ (says.trans ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun i v hi ne => ?_⟩⟩)
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, shape v hv⟩
  · rintro ⟨v, hv, e⟩; exact ⟨v, hv, by rw [shape v hv] at e; exact Obj.seq.inj e⟩
  · rw [fill_eq] at hi
    have := List.mem_replicate.1 (List.mem_of_getElem? hi)
    rw [this.2] at ne; simp at ne

/-- Those that agree with one in the roles of a key. -/
theorem agreeing (key : List Nat) (xs : List Obj) (l : List (List Obj)) (once : l.Nodup) :
    ∃ l' : List (List Obj), l'.Nodup ∧ ∀ ys, ys ∈ l' ↔ ys ∈ l ∧ ∀ k ∈ key, ys[k - 1]? = xs[k - 1]? := by
  classical
  exact ⟨l.filter fun ys => decide (∀ k ∈ key, ys[k - 1]? = xs[k - 1]?), once.filter _, fun ys => by simp [List.mem_filter]⟩
theorem same_length {l l' : List (List Obj)} (h : l.Nodup) (h' : l'.Nodup) (same : ∀ x, x ∈ l ↔ x ∈ l') : l.length = l'.length :=
  ((List.perm_ext_iff_of_nodup h h').2 same).length_eq

/-- One of the limits: that no number for which `T` is true is how often something stands in the roles of the key. -/
theorem limit_says (made : w.Sane) {p : Ob} {n : Nat} {ks : List Ob} {key : List Nat} (hk : ks.map Ob.den = key.map role) (good : ∀ k ∈ key, k ≠ 0 ∧ k ≤ n)
    (h : IsPredicate w p) (count : (w.look "count").kind = "count") (less : (w.look "precedes").kind = "precedes") {types a b : Ob} {keys each' : List Ob}
    (work : Workable w (denial (n + 1) [.ofList (.ofList ["rule", .ofList ks, .ofList [.ofList (p :: upTo n)], .ofNat n, types] :: ks),
      .ofList ["count", .ofNat (n + 1), .ofList (upTo n), .ofList [.ofList (p :: upTo n)], .ofList ks, .nil], .ofList ["precedes", a, b]] keys each'))
    {T : Nat → Prop} (test : ∀ env c, env (n + 1) = (Ob.ofNat c).den → (before (mean env a.den).toOb (mean env b.den).toOb = true ↔ T c)) :
    Clean w (denial (n + 1) [.ofList (.ofList ["rule", .ofList ks, .ofList [.ofList (p :: upTo n)], .ofNat n, types] :: ks),
      .ofList ["count", .ofNat (n + 1), .ofList (upTo n), .ofList [.ofList (p :: upTo n)], .ofList ks, .nil], .ofList ["precedes", a, b]] keys each') ↔
      ∀ xs : List Obj, xs.length = n → w.meaning.P p.den xs → ∀ l : List (List Obj), l.Nodup →
        (∀ ys, ys ∈ l ↔ ys.length = n ∧ w.meaning.P p.den ys ∧ ∀ k ∈ key, ys[k - 1]? = xs[k - 1]?) → ¬ T l.length := by
  have fit := Works.reads work |>.fit
  rw [clean_iff made work]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  generalize hr : Ob.ofList ["rule", .ofList ks, .ofList [.ofList (p :: upTo n)], .ofNat n, types] = r at fit
  have rk : r.kind = "rule" := by rw [← hr]; rfl
  have own : w.look r = r := look_list (kind_list (by rw [rk]; decide))
  have isP : IsPredicate w r := by rw [IsPredicate, meaning_kind, own, rk]; decide
  have p2 : (r.part 2).items = ks := by rw [← hr]; rfl
  have p3 : (r.part 3).items = [.ofList (p :: upTo n)] := by rw [← hr]; rfl
  have reads : Reads w (r.part 3).items := by
    have := ((fit _ (.head _)).rule (by show (w.look r).kind = "rule"; rw [own, rk])).1
    change Reads w ((w.look r).part 3).items at this
    rwa [own] at this
  -- what stands in the roles of the key somewhere
  have there : ∀ env, Holds w.meaning (Ob.ofList (r :: ks)).den env ↔ ∃ env1 : Env, (∀ k ∈ key, env k = env1 k) ∧ w.meaning.P p.den (((upTo n).map Ob.den).map (mean env1)) := by
    intro env
    rw [holds_leg isP, path_says made.plain r (by rw [own, rk]) (by rw [own]; exact reads), own, ruleSays_iff, p2, p3]
    refine exists_congr fun env1 => and_congr ?_ ?_
    · rw [show ks.map (fun t => mean env1 t.den) = (ks.map Ob.den).map (mean env1) from by rw [List.map_map]; rfl, hk, List.map_map, List.map_map]
      rw [List.map_inj_left]
      refine forall₂_congr fun k _ => ?_
      show mean env (role k) = mean env1 (role k) ↔ _
      rw [show role k = (Ob.ofNat k).den from (Ob.den_ofNat k).symm, mean_nat, mean_nat]
    · simp only [List.mem_singleton, forall_eq]; rw [holds_leg h]
  -- how often they do
  have often : ∀ env : Env, Holds w.meaning (Ob.ofList ["count", .ofNat (n + 1), .ofList (upTo n), .ofList [.ofList (p :: upTo n)], .ofList ks, .nil]).den env ↔
      ∃ l : List (List Obj), l.Nodup ∧ (∀ x, x ∈ l ↔ ∃ env' : Env, (∀ k ∈ key, env' k = env k) ∧ w.meaning.P p.den (((upTo n).map Ob.den).map (mean env')) ∧
        x = ((upTo n).map Ob.den).map (mean env')) ∧ env (n + 1) = (Ob.ofNat l.length).den := by
    intro env
    rw [Ob.den_ofList]
    simp only [List.map_cons, List.map_nil]
    rw [Ob.den_ofList, Ob.den_ofList, Ob.den_ofList, holds_amount _ _ _ _ _ _ _ _ (.inl (by rw [meaning_kind, count]))]
    refine exists_congr fun l => and_congr_right fun _ => and_congr (forall_congr' fun x => iff_congr Iff.rfl (exists_congr fun env' => and_congr ?_ (and_congr ?_ Iff.rfl))) ?_
    · rw [hk]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun k _ => ?_
      rw [show role k = (Ob.ofNat k).den from (Ob.den_ofNat k).symm, mean_nat, mean_nat]
    · rw [den_mem]; simp only [List.mem_singleton, forall_eq]; rw [holds_leg h]
    · rw [meaning_kind, count, Comes, ite_eq_left rfl, mean_nat, Ob.den_ofNat]
  have test' : ∀ env : Env, Holds w.meaning (Ob.ofList ["precedes", a, b]).den env ↔ before (mean env a.den).toOb (mean env b.den).toOb = true := by
    intro env
    rw [holds_leg (by rw [IsPredicate, meaning_kind, less]; decide), (meaning_populated w made.plain 0).less _ (by rw [meaning_kind, less])]
    simp only [List.map_cons, List.map_nil, PrecedesSays, List.cons.injEq, and_true]
    exact ⟨fun ⟨x, y, ⟨e1, e2⟩, h⟩ => by rw [e1, e2]; exact h, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
  have up : ∀ {xs : List Obj} {env : Env}, xs.length = n → (∀ i, i ≤ n → env i = given xs i) → ((upTo n).map Ob.den).map (mean env) = xs := by
    intro xs env lx same
    apply List.ext_getElem?
    intro i
    rw [means_up]
    split
    · rw [same _ (by omega)]; exact (given_get (i := i + 1) (by omega) (by omega)).symm
    · rw [List.getElem?_eq_none (by omega)]
  -- the values of the key say that a fact agrees with another one in its roles
  have agree : ∀ {env env' : Env}, (∀ k ∈ key, env' k = env k) ↔ ∀ k ∈ key, (((upTo n).map Ob.den).map (mean env'))[k - 1]? = (((upTo n).map Ob.den).map (mean env))[k - 1]? := by
    intro env env'
    refine forall₂_congr fun k hk => ?_
    have := good k hk
    rw [means_up, means_up, ite_eq_left (by omega), ite_eq_left (by omega), show k - 1 + 1 = k by omega, Option.some.injEq]
  simp only [there, often, test']
  constructor
  · intro clean xs lx px l once mem t
    let env : Env := fun i => if i ≤ n then given xs i else (Ob.ofNat l.length).den
    have low : ∀ i, i ≤ n → env i = given xs i := fun i hi => ite_eq_left hi
    have high : env (n + 1) = (Ob.ofNat l.length).den := ite_eq_right (by omega)
    refine clean env ⟨⟨env, fun _ _ => rfl, by rw [up lx low]; exact px⟩, ⟨l, once, fun x => ?_, high⟩, (test env _ high).2 t⟩
    rw [mem]
    constructor
    · rintro ⟨ly, py, eq⟩
      have e := up (env := given x) ly fun _ _ => rfl
      refine ⟨given x, ?_, by rw [e]; exact py, e.symm⟩
      rw [agree, e, up lx low]; exact eq
    · rintro ⟨env', eq, py, rfl⟩
      refine ⟨by simp, py, ?_⟩
      rw [agree, up lx low] at eq; exact eq
  · rintro all env ⟨⟨env1, eq, px⟩, ⟨l, once, mem, high⟩, t⟩
    refine all _ (by simp) px l once (fun ys => ?_) ((test env _ high).1 t)
    rw [mem]
    constructor
    · rintro ⟨env', eq', py, rfl⟩
      exact ⟨by simp, py, agree.1 fun k hk => (eq' k hk).trans (eq k hk)⟩
    · rintro ⟨ly, py, eq'⟩
      have e := up (env := given ys) ly fun _ _ => rfl
      refine ⟨given ys, fun k hk => ?_, by rw [e]; exact py, e.symm⟩
      rw [← e] at eq'
      exact (agree.2 eq' k hk).trans (eq k hk).symm

/-- ⟨frequency, p, ⟨k, …⟩, ⟨least, most⟩⟩ -/
theorem frequency_says (made : w.Sane) {o : Ob} {key : List Nat} (o3 : (o.part 3).items.map Ob.den = key.map role)
    (good : ∀ k ∈ key, k ≠ 0 ∧ k ≤ (w.typesOf (o.part 2)).length) (h : IsPredicate w (o.part 2)) (count : (w.look "count").kind = "count")
    (less : (w.look "precedes").kind = "precedes") {least : Nat} {most : Option Nat} (e1 : ((o.part 4).part 1).den = (Ob.ofNat least).den)
    (e2 : ((o.part 4).part 2).den = (match most with | some m => (Ob.ofNat m).den | none => .nil))
    (all : Works w [.ofList (o.part 2 :: upTo (w.typesOf (o.part 2)).length)] (w.typesOf (o.part 2)).length)
    (work : ∀ dn ∈ frequencyAsks o w, Workable w dn) :
    (∀ dn ∈ frequencyAsks o w, Clean w dn) ↔ Frequent w.meaning.P (o.part 2).den (w.typesOf (o.part 2)).length key least most := by
  have ln : ((o.part 4).part 1).number = least := by
    rw [← Ob.den_number, e1, Ob.den_number]; rfl
  have mn : ((o.part 4).part 2).isNil = most.isNone := by
    rw [Bool.eq_iff_iff, Ob.isNil_iff, e2]
    cases most with
    | none => simp
    | some m => simp [Ob.den_ofNat]
  have number : ∀ (env : Env) (c : Nat), env ((w.typesOf (o.part 2)).length + 1) = (Ob.ofNat c).den →
      mean env (Ob.ofNat ((w.typesOf (o.part 2)).length + 1)).den = (Ob.ofNat c).den := fun env c e => by rw [mean_nat, e]
  have constant : ∀ (env : Env) (x : Ob), mean env (Ob.ofList ["CONST", x]).den = x.den := fun env x => by rw [mean_den]; rfl
  have order : ∀ (a b : Obj) (c d : Nat), a = (Ob.ofNat c).den → b = (Ob.ofNat d).den → (before a.toOb b.toOb = true ↔ c < d) := by
    intro a b c d ea eb
    rw [before_den (a' := .ofNat c) (b' := .ofNat d) (by rw [den_toOb, ea]) (by rw [den_toOb, eb]), before_nat, decide_eq_true_eq]
  simp only [frequencyAsks, ln, mn] at work ⊢
  generalize hn : (w.typesOf (o.part 2)).length = n at *
  -- the two limits, each by itself
  have one : ∀ {xs : List Obj} {l : List (List Obj)}, xs.length = n → w.meaning.P (o.part 2).den xs →
      (∀ ys, ys ∈ l ↔ ys.length = n ∧ w.meaning.P (o.part 2).den ys ∧ ∀ k ∈ key, ys[k - 1]? = xs[k - 1]?) → 0 < l.length :=
    fun lx px mem => List.length_pos_of_mem ((mem _).2 ⟨lx, px, fun _ _ => rfl⟩)
  simp only [List.mem_append, or_imp, forall_and] at work ⊢
  obtain ⟨work1, work2⟩ := work
  refine Iff.trans (and_congr
    (c := ∀ xs : List Obj, xs.length = n → w.meaning.P (o.part 2).den xs → ∀ l : List (List Obj), l.Nodup →
      (∀ ys, ys ∈ l ↔ ys.length = n ∧ w.meaning.P (o.part 2).den ys ∧ ∀ k ∈ key, ys[k - 1]? = xs[k - 1]?) → least ≤ l.length)
    (d := ∀ xs : List Obj, xs.length = n → w.meaning.P (o.part 2).den xs → ∀ l : List (List Obj), l.Nodup →
      (∀ ys, ys ∈ l ↔ ys.length = n ∧ w.meaning.P (o.part 2).den ys ∧ ∀ k ∈ key, ys[k - 1]? = xs[k - 1]?) → ∀ m, most = some m → l.length ≤ m) ?_ ?_) ?_
  · by_cases l2 : least < 2
    · rw [ite_eq_left l2]
      exact ⟨fun _ xs lx px l _ mem => by have := one lx px mem; omega, fun _ _ h => by simp at h⟩
    · rw [ite_eq_right l2] at work1 ⊢
      simp only [List.mem_singleton, forall_eq] at work1 ⊢
      rw [limit_says (T := fun c => c < least) made o3 good h count less work1 fun env c e => order _ _ c least (number env c e) (by rw [constant, e1])]
      simp only [Nat.not_lt]
  · cases most with
    | none => simp
    | some m =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, List.mem_singleton, forall_eq] at work2 ⊢
      rw [limit_says (T := fun c => m < c) made o3 good h count less work2 fun env c e => order _ _ m c (by rw [constant, e2]) (number env c e)]
      simp only [Nat.not_lt, Option.some.injEq, forall_eq']
  · constructor
    · rintro ⟨few, many⟩ xs lx px
      obtain ⟨l, once, mem⟩ := facts_list made all
      obtain ⟨l', once', mem'⟩ := agreeing key xs l once
      have mem' : ∀ ys, ys ∈ l' ↔ ys.length = n ∧ w.meaning.P (o.part 2).den ys ∧ ∀ k ∈ key, ys[k - 1]? = xs[k - 1]? := by
        intro ys; rw [mem', mem]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      exact ⟨l', once', mem', few xs lx px l' once' mem', many xs lx px l' once' mem'⟩
    · intro all
      refine ⟨fun xs lx px l once mem => ?_, fun xs lx px l once mem => ?_⟩ <;> obtain ⟨l', once', mem', few, many⟩ := all xs lx px <;>
        rw [same_length once once' fun ys => (mem ys).trans (mem' ys).symm]
      · exact few
      · exact many

end Ast
