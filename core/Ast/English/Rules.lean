import Ast.English.Statement
/-! That a sentence says what its object does, by one script for every sentence. A path speaks of assignments, and a sentence of things.
Here the one becomes the other: a leg depends on the terms that it names and on
nothing else, so that there is an assignment is that there are things for the variables which the path brings up. -/
namespace Ast

/-- The terms that a leg depends on. What is only within a negation or a count is not among them. -/
def dependsOn (M : Meaning) : Obj → List Obj
  | .seq [h, .seq a, .seq b] => if (M.look h).kind = "none" then b else if (M.look h).kind = "other" then a ++ b else [.seq a, .seq b]
  | .seq [h, r, .seq over, .seq a, .seq b] => if (M.look h).kind = "count" then r :: b else [r, .seq over, .seq a, .seq b]
  | .seq (_ :: ts) => ts
  | _ => []

theorem holds_terms (M : Meaning) (leg : Obj) {env env' : Env} (h : ∀ t ∈ dependsOn M leg, mean env t = mean env' t) :
    Holds M leg env ↔ Holds M leg env' := by
  have maps : ∀ {ts : List Obj}, (∀ t ∈ ts, mean env t = mean env' t) → ts.map (mean env) = ts.map (mean env') :=
    fun h => List.map_congr_left h
  have inner : ∀ {b a : List Obj}, (∀ t ∈ b, mean env t = mean env' t) → ∀ e : Env,
      ((∀ v ∈ b, mean e v = mean env v) ∧ HoldAll M a e ↔ (∀ v ∈ b, mean e v = mean env' v) ∧ HoldAll M a e) :=
    fun h e => and_congr_left fun _ => forall_congr' fun v => forall_congr' fun hv => by rw [h v hv]
  match leg, h with
  | .atom _, _ => simp [Holds]
  | .seq [], _ => simp [Holds]
  | .seq (h' :: ts), h =>
    by_cases s2 : ∃ a b, ts = [.seq a, .seq b]
    · obtain ⟨a, b, rfl⟩ := s2
      simp only [dependsOn] at h
      rw [Holds.eq_1, Holds.eq_1]
      by_cases k : (M.look h').kind = "none"
      · rw [ite_eq_left k] at h
        rw [ite_eq_left k, ite_eq_left k]; exact not_congr (exists_congr fun e => inner h e)
      · rw [ite_eq_right k] at h
        rw [ite_eq_right k, ite_eq_right k]
        by_cases k' : (M.look h').kind = "other"
        · rw [ite_eq_left k'] at h
          rw [ite_eq_left k', ite_eq_left k', maps fun t ht => h t (List.mem_append_left _ ht), maps fun t ht => h t (List.mem_append_right _ ht)]
        · rw [ite_eq_right k'] at h
          rw [ite_eq_right k', ite_eq_right k', h (.seq a) (by simp), h (.seq b) (by simp)]
    · by_cases s4 : ∃ r o a b, ts = [r, .seq o, .seq a, .seq b]
      · obtain ⟨r, o, a, b, rfl⟩ := s4
        simp only [dependsOn] at h
        rw [Holds.eq_2, Holds.eq_2]
        by_cases k : (M.look h').kind = "count"
        · rw [ite_eq_left k] at h
          rw [ite_eq_left k, ite_eq_left k, h _ (List.mem_cons_self)]
          refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => ?_
          refine iff_congr Iff.rfl (exists_congr fun e => ?_)
          rw [← and_assoc, ← and_assoc]
          exact and_congr_left fun _ => inner (fun t ht => h t (List.mem_cons_of_mem _ ht)) e
        · rw [ite_eq_right k] at h
          rw [ite_eq_right k, ite_eq_right k, h r (by simp), h (.seq o) (by simp), h (.seq a) (by simp), h (.seq b) (by simp)]
      · have n2 : ∀ a b, ts = [.seq a, .seq b] → False := fun a b e => s2 ⟨a, b, e⟩
        have n4 : ∀ r o a b, ts = [r, .seq o, .seq a, .seq b] → False := fun r o a b e => s4 ⟨r, o, a, b, e⟩
        rw [dependsOn.eq_3 _ _ _ n2 n4] at h
        rw [Holds.eq_3 _ _ _ _ n2 n4, Holds.eq_3 _ _ _ _ n2 n4, maps h]

/-- The values with others for these variables. -/
def over (env : Env) (own : List Nat) (zs : List Obj) : Env := fun n => if n ∈ own then zs.getD (own.idxOf n) .nil else env n

theorem mean_same {env env' : Env} {t : Obj} (h : t.isAtom = true → env t.number = env' t.number) : mean env t = mean env' t := by
  cases t with
  | atom s => exact h rfl
  | seq xs => rfl

/-- That there is an assignment is that there are things for the variables of the path's own. -/
theorem some_env (M : Meaning) (own : List Nat) {a b : List Obj} (env : Env) (shared : ∀ t ∈ b, t.isAtom = true → t.number ∉ own)
    (up : ∀ leg ∈ a, ∀ t ∈ dependsOn M leg, t.isAtom = true → (∃ t' ∈ b, t'.isAtom = true ∧ t'.number = t.number) ∨ t.number ∈ own) (S : Env → Prop)
    (hS' : ∀ e e', (∀ t ∈ b, mean e t = mean e' t) → (∀ n ∈ own, e n = e' n) → (S e ↔ S e')) :
    (∃ e, (∀ t ∈ b, mean e t = mean env t) ∧ HoldAll M a e ∧ S e) ↔
      ∃ zs : List Obj, zs.length = own.length ∧ HoldAll M a (over env own zs) ∧ S (over env own zs) := by
  have get : ∀ (e : Env) n, n ∈ own → (own.map e).getD (own.idxOf n) .nil = e n := by
    intro e n hn
    have lt := List.idxOf_lt_length_of_mem hn
    simp [List.getD_eq_getElem?_getD, lt]
  constructor
  · rintro ⟨e, he, ha, hs⟩
    have same : ∀ t ∈ b, mean e t = mean (over env own (own.map e)) t := by
      intro t ht; rw [he t ht]
      refine mean_same fun at' => ?_
      simp [over, shared t ht at']
    have same' : ∀ n ∈ own, e n = over env own (own.map e) n := by intro n hn; simp only [over, hn, ite_true, get e n hn]
    refine ⟨own.map e, by simp, ?_, (hS' _ _ same same').1 hs⟩
    rw [holdAll_iff] at ha ⊢
    intro leg hl
    refine (holds_terms M leg fun t ht => ?_).1 (ha leg hl)
    cases at' : t.isAtom with
    | false => exact mean_same fun h => by rw [at'] at h; cases h
    | true => rcases up leg hl t ht at' with ⟨t', h, at2, e'⟩ | h
              · have := same t' h
                cases t' with
                | seq _ => cases at2
                | atom s' => exact mean_same fun _ => by rw [← e']; exact this
              · exact mean_same fun _ => same' _ h
  · rintro ⟨zs, _, ha, hs⟩
    exact ⟨_, fun t ht => mean_same fun at' => by simp [over, shared t ht at'], ha, hs⟩

/-- The variables that legs bring up beside those of `b`. -/
def numbersIn (ts : List Obj) : List Nat := (ts.filter Obj.isAtom).map Obj.number
def ownOf (M : Meaning) (a b : List Obj) : List Nat :=
  ((numbersIn (a.flatMap (dependsOn M))).filter fun n => decide (n ∉ numbersIn b)).foldr (fun n s => if n ∈ s then s else n :: s) []

theorem mem_once (n : Nat) (l : List Nat) : n ∈ l.foldr (fun n s => if n ∈ s then s else n :: s) [] ↔ n ∈ l := by
  induction l generalizing n with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    split <;> rename_i h
    · rw [ih]; exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ (ih m).1 h) id⟩
    · rw [List.mem_cons, ih]
theorem mem_numbersIn (n : Nat) (ts : List Obj) : n ∈ numbersIn ts ↔ ∃ t ∈ ts, t.isAtom = true ∧ t.number = n := by
  simp [numbersIn, and_assoc]
theorem mem_ownOf (M : Meaning) (a b : List Obj) (n : Nat) : n ∈ ownOf M a b ↔ (∃ leg ∈ a, ∃ t ∈ dependsOn M leg, t.isAtom = true ∧ t.number = n) ∧ n ∉ numbersIn b := by
  rw [ownOf, mem_once]
  simp only [List.mem_filter, decide_eq_true_eq, mem_numbersIn n (List.flatMap _ _), List.mem_flatMap]
  refine and_congr_left fun _ => ⟨fun ⟨t, ⟨leg, hl, ht⟩, h⟩ => ⟨leg, hl, t, ht, h⟩, fun ⟨leg, hl, t, ht, h⟩ => ⟨t, ⟨leg, hl, ht⟩, h⟩⟩

theorem own_shared (M : Meaning) {a b : List Obj} : ∀ t ∈ b, t.isAtom = true → t.number ∉ ownOf M a b :=
  fun t ht at' h => ((mem_ownOf M a b _).1 h).2 ((mem_numbersIn _ _).2 ⟨t, ht, at', rfl⟩)
theorem own_up (M : Meaning) {a b : List Obj} : ∀ leg ∈ a, ∀ t ∈ dependsOn M leg, t.isAtom = true →
    (∃ t' ∈ b, t'.isAtom = true ∧ t'.number = t.number) ∨ t.number ∈ ownOf M a b := fun leg hl t ht at' => by
  by_cases h : t.number ∈ numbersIn b
  · exact .inl ((mem_numbersIn _ _).1 h)
  · exact .inr ((mem_ownOf M a b _).2 ⟨⟨leg, hl, t, ht, at', rfl⟩, h⟩)

/-! ### Each kind of leg -/

/-- What a name has to stand for to have facts of its own. -/
def Plain (M : Meaning) (h : Obj) : Prop := (M.look h).kind ≠ "none" ∧ (M.look h).kind ≠ "other" ∧ (M.look h).kind ≠ "count"
/-- The names of the kinds of legs stand for themselves. -/
structure Kinds (M : Meaning) : Prop where
  none : (M.look (.atom "none")).kind = "none"
  other : (M.look (.atom "other")).kind = "other"
  count : (M.look (.atom "count")).kind = "count"

/-- In every state of an app that compile accepted they do, and what compile found to have facts has them of its own. -/
theorem Sound.kinds {d : Store} (s : Sound d) : Kinds (world d).meaning := by
  have k := (faults_none s.checked).1
  have look : ∀ n, n ∈ aboutLegs → ((world d).meaning.look (.atom n)).kind = n := fun n h => by
    rw [← Ob.den_ofText, meaning_kind]; exact k n h
  exact ⟨look _ (by decide), look _ (by decide), look _ (by decide)⟩
theorem hasFacts_plain {w : World} {n : Nat} {p : Ob} (h : hasFacts w n p = true) : Plain w.meaning p.den := (hasFacts_iff h).1

theorem holds_plain {M : Meaning} {h : Obj} (p : Plain M h) (ts : List Obj) (env : Env) : Holds M (.seq (h :: ts)) env ↔ M.P h (ts.map (mean env)) :=
  holds_fact M h ts env p
theorem depends_plain {M : Meaning} {h : Obj} (p : Plain M h) (ts : List Obj) : dependsOn M (.seq (h :: ts)) = ts := by
  obtain ⟨p1, p2, p3⟩ := p
  unfold dependsOn; split <;> simp_all
theorem depends_none {M : Meaning} (k : Kinds M) (a b : List Obj) : dependsOn M (.seq [.atom "none", .seq a, .seq b]) = b := by
  rw [dependsOn.eq_1, ite_eq_left k.none]
theorem depends_other {M : Meaning} (k : Kinds M) (a b : List Obj) : dependsOn M (.seq [.atom "other", .seq a, .seq b]) = a ++ b := by
  rw [dependsOn.eq_1, ite_eq_right (by simp [k.other]), ite_eq_left k.other]
theorem depends_count {M : Meaning} (k : Kinds M) (r : Obj) (o a b : List Obj) : dependsOn M (.seq [.atom "count", r, .seq o, .seq a, .seq b]) = r :: b := by
  rw [dependsOn.eq_2, ite_eq_left k.count]

theorem leg_none {M : Meaning} (k : Kinds M) (a b : List Obj) (env : Env) : Holds M (.seq [.atom "none", .seq a, .seq b]) env ↔
    ¬ ∃ zs : List Obj, zs.length = (ownOf M a b).length ∧ HoldAll M a (over env (ownOf M a b) zs) := by
  rw [Holds.eq_1, ite_eq_left k.none]
  refine not_congr ?_
  simpa using some_env M (ownOf M a b) env (own_shared M) (own_up M) (fun _ => True) (fun _ _ _ _ => Iff.rfl)
theorem leg_other {M : Meaning} (k : Kinds M) (a b : List Obj) (env : Env) : Holds M (.seq [.atom "other", .seq a, .seq b]) env ↔
    a.map (mean env) ≠ b.map (mean env) := by
  rw [Holds.eq_1, ite_eq_right (by simp [k.other]), ite_eq_left k.other]
/-- What is counted has to come up in the path. -/
theorem leg_count {M : Meaning} (k : Kinds M) (r : Obj) (o a b : List Obj) (env : Env) (up : ∀ t ∈ o, t.isAtom = true → t.number ∈ ownOf M a b) :
    Holds M (.seq [.atom "count", r, .seq o, .seq a, .seq b]) env ↔
      ∃ l : List (List Obj), l.Nodup ∧ mean env r = .atom (toString l.length) ∧ ∀ y, y ∈ l ↔
        ∃ zs : List Obj, zs.length = (ownOf M a b).length ∧ y = o.map (mean (over env (ownOf M a b) zs)) ∧ HoldAll M a (over env (ownOf M a b) zs) := by
  rw [Holds.eq_2, ite_eq_left k.count]
  refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => iff_congr Iff.rfl ?_
  simpa only [and_comm (a := y = _)] using some_env M (ownOf M a b) env (own_shared M) (own_up M) (fun e => y = o.map (mean e))
    (fun e e' _ same => by rw [List.map_congr_left fun t ht => mean_same fun at' => same _ (up t ht at')])

/-- That a rule is the definition of a predicate: its facts of this length are those that its object says. -/
def Defined (M : Meaning) (f : Obj) (n : Nat) (o : Obj) : Prop :=
  ∀ xs : List Obj, xs.length = n → (M.P f xs ↔ ∃ env, xs = (o.part 2).items.map (mean env) ∧ HoldAll M (o.part 3).items env)
/-- The variables of the head come up in the legs. -/
theorem defined_iff {M : Meaning} {f : Obj} {n : Nat} {k : Obj} {hs legs more : List Obj} (up : ∀ t ∈ hs, t.isAtom = true → t.number ∈ ownOf M legs []) :
    Defined M f n (.seq (k :: .seq hs :: .seq legs :: more)) ↔ ∀ xs : List Obj, xs.length = n → (M.P f xs ↔ ∃ zs : List Obj, zs.length = (ownOf M legs []).length ∧
      xs = hs.map (mean (over (fun _ => .nil) (ownOf M legs []) zs)) ∧ HoldAll M legs (over (fun _ => .nil) (ownOf M legs []) zs)) := by
  refine forall_congr' fun xs => forall_congr' fun _ => iff_congr Iff.rfl ?_
  have := some_env (b := []) M (ownOf M legs []) (fun _ => .nil) (own_shared M) (own_up M) (fun e => xs = hs.map (mean e))
    (fun e e' _ same => by rw [List.map_congr_left fun t ht => mean_same fun at' => same _ (up t ht at')])
  simpa [and_comm, Obj.part, Obj.items] using this

theorem atom_role (k : Nat) : (role k).isAtom = true := rfl
theorem mean_role (env : Env) (k : Nat) : mean env (role k) = env k := mean_nat env k
theorem number_role (k : Nat) : (role k).number = k := by
  have h : ∀ n, (.atom (toString n) : Obj) = .atom (toString (role k).number) → n = (role k).number := fun n h => role_inj.1 h
  exact ((h k (mean_role (fun n => .atom (toString n)) k).symm)).symm

/-- A list of rows of one column is a list of things. -/
theorem count_things {T : Type} [Entity T] {n : Obj} {S : T → Prop} :
    Count n S ↔ ∃ l : List (List Obj), l.Nodup ∧ n = .atom (toString l.length) ∧ ∀ y, y ∈ l ↔ ∃ o, y = [o] ∧ S (Entity.of o) := by
  constructor
  · rintro ⟨l, nd, len, all⟩
    refine ⟨l.map fun x => [obj x], ?_, by simpa using len, fun y => ?_⟩
    · refine List.pairwise_map.2 (nd.imp fun {a b} hab e => hab ?_)
      rw [← Entity.of_obj a, ← Entity.of_obj b, (List.cons.inj e).1]
    · rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨obj x, rfl, by rw [Entity.of_obj]; exact (all x).1 hx⟩
      · rintro ⟨o, rfl, s⟩; exact ⟨Entity.of o, (all _).2 s, by rw [Entity.obj_of]⟩
  · rintro ⟨l, nd, len, all⟩
    have one : ∀ y ∈ l, ∃ x : T, y = [obj x] := fun y hy => by
      obtain ⟨o, rfl, _⟩ := (all y).1 hy; exact ⟨Entity.of o, by rw [Entity.obj_of]⟩
    let back : List Obj → T := fun y => Entity.of (y.headD .nil)
    have back_one : ∀ x : T, back [obj x] = x := fun x => Entity.of_obj x
    refine ⟨l.map back, ?_, by simpa using len, fun x => ?_⟩
    · refine List.pairwise_map.2 (nd.imp_of_mem fun {a b} ha hb hab e => hab ?_)
      obtain ⟨x, rfl⟩ := one a ha; obtain ⟨y, rfl⟩ := one b hb
      rw [back_one, back_one] at e; rw [e]
    · rw [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩; obtain ⟨o, rfl, s⟩ := (all y).1 hy; exact s
      · intro s; exact ⟨[obj x], (all _).2 ⟨obj x, rfl, by rwa [Entity.of_obj]⟩, back_one x⟩

theorem atom_seq (xs : List Obj) : (Obj.seq xs).isAtom = false := rfl
theorem mean_const (env : Env) (v : Obj) : mean env (.seq [.atom "CONST", v]) = v := rfl
/-- That one fact has in these of its roles what the other has in those. -/
def Agree (xs ys : List Obj) : List Nat → List Nat → Prop
  | k :: ks, j :: js => ys[j - 1]? = xs[k - 1]? ∧ Agree xs ys ks js
  | _, _ => True
theorem agree_iff (xs ys : List Obj) : ∀ ks js : List Nat, (∀ i ∈ ks.zip js, ys[i.2 - 1]? = xs[i.1 - 1]?) ↔ Agree xs ys ks js
  | [], _ => by simp [Agree]
  | _ :: _, [] => by simp [Agree]
  | k :: ks, j :: js => by rw [List.zip_cons_cons, List.forall_mem_cons, agree_iff xs ys ks js, Agree]
theorem subset_iff (P : Obj → List Obj → Prop) (p : Obj) (n : Nat) (ks : List Nat) (others : List (Obj × Nat × List Nat)) : Subset P p n ks others ↔
    ∀ xs : List Obj, xs.length = n → P p xs → ∃ a ∈ others, ∃ ys : List Obj, ys.length = a.2.1 ∧ Agree xs ys ks a.2.2 ∧ P a.1 ys := by
  simp only [Subset, agree_iff, and_comm (a := P _ _)]
theorem exclusive_iff (P : Obj → List Obj → Prop) (these : List (Obj × Nat × List Nat)) : Exclusive P these ↔
    these.Pairwise fun a b => ∀ xs ys : List Obj, xs.length = a.2.1 → ys.length = b.2.1 → P a.1 xs → P b.1 ys → ¬ Agree xs ys a.2.2 b.2.2 := by
  simp only [Exclusive, agree_iff]

open Lean.Parser.Tactic (simpLemma location) in
/-- What is said of fact types and of a rule's definition, as statements about lists of objects. -/
syntax "in_objects" "[" simpLemma,* "]" (location)? : tactic
macro_rules
  | `(tactic| in_objects [$ls,*] $[$at']?) => `(tactic| (
    set_option linter.unusedSimpArgs false in
    simp [$ls,*, Meaning.population, Unique, Mandatory, Irreflexive, Never, Equal, subset_iff, exclusive_iff, Agree, Among, lists_two, lists_more, lists_none,
      list_more, list_none, defined_iff, count_things, ownOf, numbersIn, atom_role, atom_seq, number_role, mean_role, mean_const, List.filter_cons,
      List.idxOf_cons, over, HoldAll, holds_plain, leg_none, leg_other, leg_count, depends_plain, depends_none, depends_other, depends_count, and_assoc] $[$at']?))

/-- What a sentence says is what its object says: both become the same about lists of objects. The names are those of the statement, of
the fact types and of what is known of them. A path without a name is first opened to what its definition says, and one within another
before that. -/
syntax "stands" "[" Lean.Parser.Tactic.simpLemma,* "]" "knowing" ident+ ("opening" ident+)? : tactic
macro_rules
  | `(tactic| stands [$ls,*] knowing $ks*) => `(tactic| (
    in_objects [$ls,*]
    all_goals clear $ks*
    all_goals first | done | grind | (constructor <;> intro h <;> intros <;> subst_vars <;> grind)))
  | `(tactic| stands [$ls,*] knowing $ks* opening $hs*) => do
    let mut opened : Array (Lean.TSyntax `tactic) := #[]
    let mut ls : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) := ls.getElems
    for h in hs.reverse do
      opened := opened.push (← `(tactic| in_objects [$ls,*] at $h:ident))
      ls := ls.push (← `(Lean.Parser.Tactic.simpLemma| $h:ident))
    `(tactic| (
      $[$opened]*
      in_objects [$ls,*]
      all_goals clear $hs* $ks*
      all_goals first | done | grind | (constructor <;> intro h <;> intros <;> subst_vars <;> grind)))

end Ast
