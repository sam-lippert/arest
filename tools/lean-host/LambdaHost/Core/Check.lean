import LambdaHost.Core.Close
import LambdaHost.Core.Delta
import LambdaHost.Core.KeyedRuns
/-
A STORE IS CHECKED BY KEY. A write is judged by the violations it adds to the facts it loads (Core.Judge, Core.Delta).
Validate asks every constraint of everything a store holds, and verify asks validate. A population of fact objects
stands in no order by fact type, so a constraint's form over one reads all of it for each fact type it names, and
asking c constraints of n facts reads c times n facts.

The check reads the store as a database holds it, a table of each fact type once with its rows (Tbl), and finds by key
whatever it looks for:

  - a fact type's rows, by the fact type. The table is keyed once, and each constraint reads the rows of the fact types
    it names (rdK).
  - The facts of one fact type that hold a value a leg says, by the value. The filings of instances under object types
    hold every instance of every type, and most constraints that read them ask for the instances of one, so a leg that
    says the type reads the facts under it alone (legByValue), and the rule derives what it says (derive_byValue).
  - A uniqueness constraint's offending pairs, by the values at the roles it spans (pairsKF).
  - What a mandatory role's players, or a subset's antecedents, are missing, by the whole value (diffF).

Each answers what reading everything answers, in the same order, so the check lists each constraint's violations over
the store's facts that hold over none (checkAllF_correct), and, for the entity a synthesis speaks, those of the
constraints its facts touch (checkTouchedF_correct). WholeCheck states both under the mu, a conjunct of the root's run
by AST.
-/
namespace Core
open Finiteness Mu Algebra

/-! ## A table's rows by fact type -/

/-- Over a table: its entries keyed by fact type. -/
def keyTblF : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))

/-- Over a table keyed by fact type: a fact type's rows, its entries found by halving. -/
def rdK (ft : String) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.sel 2))
    (.comp (.prim "theta:at_key") (.pair (.const (.a ft)) (.prim "id"))))

/-- A table of fewer than 2^62 entries is keyed, and rdK reads its facts there. -/
theorem rdK_reads (L : Tbl) (hn : L.length < 2 ^ 62) :
    ∃ ix, evF keyTblF (tblObj L) = some ix ∧ Reads rdK ix (tblFacts L) := by
  let ent : String × List (List String) → Obj := fun e => .q [.a e.1, .q (e.2.map row)]
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (L.map ent)
    (fun r hr => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using hn)
  refine ⟨ix, ?_, fun ft => ?_⟩
  · simp only [keyTblF, evF_comp, evF_pair, evF_const, evF_prim, prim_id, Option.bind_some, tblObj, Agg.prim_keyedP]
    exact hix
  · have hf : (L.map ent).filter (fun r => Obj.beq (Keyed.headO r) (.a ft)) = (L.filter (·.1 == ft)).map ent := by
      rw [List.filter_map]; congr 1
    simp only [rdK, evF_comp, evF_pair, evF_const, evF_prim, prim_id, Option.bind_some, JoinForm.prim_atKey,
      (hk (.a ft)).1, hf, evF_alpha]
    rw [JoinForm.mapM_map', mapM_some (evF (.sel 2) ∘ ent) (fun e => .q (e.2.map row)) _ (fun _ _ => rfl),
      Option.map_some, Option.bind_some, evF_prim, prim_concat_map, ofType_tblFacts]
    simp [List.map_flatMap]

/-! ## A set difference by key -/

/-- ⟨A, B⟩, two lists, to the members of A that are not members of B, each found among B's by key (theta:keyed). -/
def keyedDiffF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.prim "theta:has_key")))
    (.comp (.prim "distr") (.pair (.sel 1) (.comp (.prim "theta:keyed")
      (.pair (.const (.n 1)) (.comp (.alpha (.pair (.prim "id") (.prim "id"))) (.sel 2)))))))

/-- The difference indexes the whole of each member, so two rows that agree at one role alone stay distinct. -/
theorem keyedDiffF_correct (xs ys : List Obj) (size : ys.length < 2 ^ 62) :
    evF keyedDiffF (.q [.q xs, .q ys]) = some (.q (except xs ys)) := by
  let entry := fun y => Obj.q [y, y]
  obtain ⟨ix, keyed, look⟩ := Keyed.keyed_find (ys.map entry) (by
    intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, _, rfl⟩) (by simpa)
  let pred := Form.comp (.prim "not") (.prim "theta:has_key")
  have hp (x : Obj) : evF pred (.q [x, ix]) = some (tv !(ys.any (Obj.beq x))) := by
    have same : ((ys.map entry).any fun r => Obj.beq (Keyed.headO r) x) = ys.any (Obj.beq x) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_map, List.any_eq_true, entry, Keyed.headO, DS.beq_iff]
    unfold pred
    rw [evF_comp, evF_prim, JoinForm.prim_hasKey, (look x).2,
        same, Option.bind_some, evF_prim, prim_not]
  have pairs : ys.mapM (evF (.pair (.prim "id") (.prim "id"))) = some (ys.map entry) :=
    mapM_some _ _ _ (by intros; rfl)
  have first : evF (.sel 1) (.q [.q xs, .q ys]) = some (.q xs) := rfl
  have second : evF (.sel 2) (.q [.q xs, .q ys]) = some (.q ys) := rfl
  unfold pred at hp
  simp only [keyedDiffF, first, Option.bind_some, evF_comp, evF_pair, evF_const, second,
    evF_alpha, pairs, Option.map_some, evF_prim, Agg.prim_keyedP, keyed, prim_distr]
  rw [evF_filter _ _ (by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [hp]
      rfl), Option.bind_some, evF_alpha, List.filter_map, List.mapM_map]
  rw [mapM_some (evF (.sel 1) ∘ fun x => Obj.q [x, ix]) id]
  · simp only [List.map_id, except, Option.map_some]
    congr 2
    exact List.filter_congr fun x _ => by simp only [Function.comp, hp, holds_tv]
  · intro x _
    rfl

/-- The most members of A that are each compared with every member of B. An index sorts B for whatever is asked of it,
some hundreds of comparisons for each of B's members. -/
def scanMembers : Nat := 256

/-- ⟨A, B⟩ to the members of A that are not members of B: by key (keyedDiffF) where A has many members and B fewer than
theta:keyed numbers, and by comparing each with B's otherwise (exceptF). -/
def diffF : Form :=
  .cond (Compare.andF (Compare.gtF (.comp (.prim "length") (.sel 1)) (.const (.n scanMembers)))
    (Compare.gtF (.const (.n (2 ^ 62))) (.comp (.prim "length") (.sel 2)))) keyedDiffF exceptF

theorem diffF_correct (xs ys : List Obj) : evF diffF (.q [.q xs, .q ys]) = some (.q (except xs ys)) := by
  have hlen (zs : List Obj) : prim "length" (.q zs) = some (.n zs.length) := rfl
  have hfit : evF (Compare.andF (Compare.gtF (.comp (.prim "length") (.sel 1)) (.const (.n scanMembers)))
      (Compare.gtF (.const (.n (2 ^ 62))) (.comp (.prim "length") (.sel 2)))) (.q [.q xs, .q ys]) =
      some (tv (decide (xs.length > scanMembers) && decide (ys.length < 2 ^ 62))) := by
    refine Compare.evF_andF ?_ ?_ <;>
      simp [Compare.gtF, evF_comp, evF_pair, evF_const, evF_prim, evF_sel, hlen, prim_gt_n]
  rw [diffF, Compare.evF_cond_tv hfit]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact keyedDiffF_correct xs ys h.2
  · exact exceptF_correct xs ys

/-- A form's answer less the members of zs. -/
def lessF (v : Form) (zs : List Obj) : Form := if zs.isEmpty then v else .comp diffF (.pair v (.const (.q zs)))

theorem lessF_correct {v : Form} {X : Obj} {xs : List Obj} (h : evF v X = some (.q xs)) (zs : List Obj) :
    evF (lessF v zs) X = some (.q (except xs zs)) := by
  cases zs with
  | nil => simp only [lessF, List.isEmpty_nil, ↓reduceIte, h, except_nil]
  | cons z zs =>
    simp only [lessF, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, evF_comp, evF_pair, h, evF_const,
      Option.bind_some]
    exact diffF_correct _ _

/-! ## The rows that share a key -/

/-- Two rows that hold every position ks names have one key exactly where they agree at each. -/
theorem key_beq {ks : List Nat} {x y : List String} (hx : holdsAll ks x = true) (hy : holdsAll ks y = true) :
    (key ks y == key ks x) = ks.all fun k => (x[k]?).isSome && x[k]? == y[k]? := by
  rw [holdsAll_iff] at hx hy
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, List.all_eq_true]
  simp only [key]
  constructor
  · intro h k hk
    have he := List.map_inj_left.mp h k hk
    simp only [List.getElem?_eq_getElem (hx k hk), List.getElem?_eq_getElem (hy k hk), Option.getD_some] at he ⊢
    simp [he]
  · intro h
    apply List.map_congr_left
    intro k hk
    have he := h k hk
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    rw [he.2]

/-- Over rows: each beside its key at ks, keyed. -/
def keyRowsF (ks : List Nat) : Form :=
  .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.alpha (.pair (keyF ks) (.prim "id"))))

/-- Over ⟨a row, the rows keyed at ks⟩: the row paired with each row that has its key and is not the row. -/
def sharersF (ks : List Nat) : Form :=
  .comp (.filter (.comp (.prim "not") (.prim "eq"))) (.comp (.prim "distl") (.pair (.sel 1)
    (.comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.comp (keyF ks) (.sel 1)) (.sel 2))))))

/-- Over rows that each hold every position ks names: the pairs of them that differ and agree at ks, each row's found
by its key, or among all pairs (crossF) where the rows are more than theta:keyed numbers. -/
def pairsKF (ks : List Nat) : Form :=
  .cond fitsPopF
    (.comp (.prim "concat") (.comp (.alpha (sharersF ks)) (.comp (.prim "distr") (.pair (.prim "id") (keyRowsF ks)))))
    (.comp (crossF ks) (.pair (.prim "id") (.prim "id")))

theorem pairsKF_correct (ks : List Nat) (R : List (List String)) (hR : ∀ r ∈ R, holdsAll ks r = true) :
    evF (pairsKF ks) (.q (R.map row)) =
      some (.q (((R.flatMap fun x => R.map fun y => (x, y)).filter (offends ks)).map pairObj)) := by
  have hlen : prim "length" (.q (R.map row)) = some (.n R.length) := by simp [prim]
  have hfit : evF fitsPopF (.q (R.map row)) = some (tv (decide (R.length < 2 ^ 62))) := by
    simp [fitsPopF, Compare.gtF, evF_comp, evF_pair, evF_const, evF_prim, hlen, prim_gt_n]
  rw [pairsKF, Compare.evF_cond_tv hfit]
  by_cases hn : R.length < 2 ^ 62
  · simp only [decide_eq_true hn, ↓reduceIte]
    let ent : List String → Obj := fun r => .q [row (key ks r), row r]
    obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (R.map ent)
      (fun e he => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, _, rfl⟩) (by simpa using hn)
    have hent : evF (.alpha (.pair (keyF ks) (.prim "id"))) (.q (R.map row)) = some (.q (R.map ent)) := by
      rw [evF_alpha, JoinForm.mapM_map', mapM_some _ ent R (fun r hr => by
        simp only [Function.comp, evF_pair, keyF_correct r ks (holdsAll_iff.mp (hR r hr)), evF_prim, prim_id,
          Option.bind_some]; rfl)]
      rfl
    have hkeyed : evF (keyRowsF ks) (.q (R.map row)) = some ix := by
      simp only [keyRowsF, evF_comp, evF_pair, evF_const, hent, Option.bind_some, evF_prim, Agg.prim_keyedP]
      exact hix
    have hone : ∀ x ∈ R, evF (sharersF ks) (.q [row x, ix]) =
        some (.q (((R.map fun y => (x, y)).filter (offends ks)).map pairObj)) := by
      intro x hx
      have hkx := keyF_correct x ks (holdsAll_iff.mp (hR x hx))
      have hf : (R.map ent).filter (fun e => Obj.beq (Keyed.headO e) (row (key ks x))) =
          (R.filter fun y => key ks y == key ks x).map ent := by
        rw [List.filter_map]
        congr 1
        exact List.filter_congr fun y _ => by simp only [Function.comp, ent, Keyed.headO, beq_rows]
      have hs1 : evF (.sel 1) (.q [row x, ix]) = some (row x) := rfl
      have hs2 : evF (.sel 2) (.q [row x, ix]) = some ix := rfl
      have hal : evF (.alpha (.sel 2)) (.q ((R.filter fun y => key ks y == key ks x).map ent)) =
          some (.q ((R.filter fun y => key ks y == key ks x).map row)) := by
        rw [evF_alpha, JoinForm.mapM_map', mapM_some (evF (.sel 2) ∘ ent) row _ (fun _ _ => rfl)]
        rfl
      simp only [sharersF, evF_comp, evF_pair, hs1, hs2, hkx, Option.bind_some, evF_prim, JoinForm.prim_atKey,
        (hk (row (key ks x))).1, hf, hal]
      rw [show row x = Obj.q (x.map .a) from rfl, prim_distl, Option.bind_some, evF_filter _ _ (by
        intro o ho
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp ho
        simp [evF_comp, evF_prim, prim_eq, prim_not]), List.map_map, List.filter_map, List.filter_filter,
        List.filter_map, List.map_map]
      congr 3
      refine List.filter_congr fun y hy => ?_
      have hxy := key_beq (hR x hx) (hR y hy)
      simp only [Function.comp, evF_comp, evF_prim, prim_eq, Option.bind_some, prim_not, holds_tv, offends, hxy]
      rw [show Obj.q (x.map Obj.a) = row x from rfl, beq_rows]
      rfl
    have hall : evF (.alpha (sharersF ks)) (.q ((R.map row).map fun y => Obj.q [y, ix])) =
        some (.q (R.map fun x => .q (((R.map fun y => (x, y)).filter (offends ks)).map pairObj))) := by
      rw [evF_alpha, List.map_map, JoinForm.mapM_map', mapM_some _
        (fun x => .q (((R.map fun y => (x, y)).filter (offends ks)).map pairObj)) R hone]
      rfl
    simp only [evF_comp, evF_pair, evF_prim, prim_id, hkeyed, Option.bind_some, prim_distr, hall]
    rw [prim_concat_map, List.filter_flatMap, List.map_flatMap]
  · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte, evF_comp, evF_pair, evF_prim, prim_id,
      Option.bind_some]
    exact crossF_correct ks R R hR hR

/-! ## A fact type's facts by the value of their second role -/

/-- The name the facts of a fact type that hold n at their second role are read under. -/
def tagOf (n : String) : String := String.ofList ('#' :: n.toList)

/-- The value whose facts a name reads, where it is a name tagOf makes. -/
def untag (s : String) : Option String :=
  match s.toList with
  | '#' :: cs => some (String.ofList cs)
  | _ => none

theorem untag_tagOf (n : String) : untag (tagOf n) = some n := by simp [untag, tagOf]

theorem untag_some {s n : String} (h : untag s = some n) : s = tagOf n := by
  unfold untag at h
  split at h
  · rename_i cs hs
    rw [← Option.some.inj h, tagOf, String.toList_ofList, ← hs, String.ofList_toList]
  · cases h

/-- What a fact of two values that holds n at its second role holds at its first. -/
def underValue (n : String) : List String → Option (List String)
  | [x, m] => if m = n then some [x] else none
  | _ => none

/-- A fact of two values as a fact of its first alone, under its second's name. -/
def tagged : List String → Option Fact
  | [x, m] => some (tagOf m, [x])
  | _ => none

/-- P, its facts of ik of two values held also as facts of their first alone, under their second's name. -/
def byValue (ik : String) (P : List Fact) : List Fact :=
  P.filter (fun f => (untag f.1).isNone) ++ (ofType P ik).filterMap tagged

theorem ofType_cons (f : Fact) (P : List Fact) (ft : String) :
    ofType (f :: P) ft = if f.1 = ft then f.2 :: ofType P ft else ofType P ft := by
  by_cases h : f.1 = ft <;> simp [ofType, h]

theorem ofType_plain (P : List Fact) (ft : String) :
    ofType (P.filter fun f => (untag f.1).isNone) ft = if (untag ft).isNone then ofType P ft else [] := by
  induction P with
  | nil => simp [ofType]
  | cons f P ih =>
    by_cases hf : f.1 = ft
    · subst hf
      cases h : untag f.1 <;> simp [h, ofType_cons, ih]
    · cases h : untag f.1 <;> simp [h, ofType_cons, ih, hf]

theorem ofType_tagged (L : List (List String)) (ft : String) :
    ofType (L.filterMap tagged) ft = match untag ft with
      | none => []
      | some n => L.filterMap (underValue n) := by
  induction L with
  | nil => cases untag ft <;> rfl
  | cons r L ih =>
    have hskip : tagged r = none → (∀ n, underValue n r = none) →
        ofType ((r :: L).filterMap tagged) ft = match untag ft with
          | none => []
          | some n => (r :: L).filterMap (underValue n) := by
      intro ht hu
      rw [List.filterMap_cons_none ht, ih]
      cases untag ft with
      | none => rfl
      | some n => exact (List.filterMap_cons_none (hu n)).symm
    match r with
    | [] => exact hskip rfl fun _ => rfl
    | [_] => exact hskip rfl fun _ => rfl
    | _ :: _ :: _ :: _ => exact hskip rfl fun _ => rfl
    | [x, m] =>
      rw [List.filterMap_cons_some (show tagged [x, m] = some (tagOf m, [x]) from rfl), ofType_cons, ih]
      cases h : untag ft with
      | none =>
        have hne : tagOf m ≠ ft := fun e => by rw [← e, untag_tagOf] at h; cases h
        simp [hne]
      | some n =>
        have he : (tagOf m = ft) ↔ m = n := by
          rw [untag_some h]
          exact ⟨fun e => by simpa [untag_tagOf] using congrArg untag e, fun e => e ▸ rfl⟩
        by_cases hm : m = n
        · simp only [he.mpr hm, ↓reduceIte]
          exact (List.filterMap_cons_some (by simp [underValue, hm])).symm
        · simp only [show ¬ tagOf m = ft from fun e => hm (he.mp e), ↓reduceIte]
          exact (List.filterMap_cons_none (by simp [underValue, hm])).symm

theorem ofType_byValue (ik : String) (P : List Fact) (ft : String) :
    ofType (byValue ik P) ft = match untag ft with
      | none => ofType P ft
      | some n => (ofType P ik).filterMap (underValue n) := by
  rw [byValue, ofType_append, ofType_plain, ofType_tagged]
  cases untag ft <;> simp

/-- A leg over ik that says a value at the second of its two roles, as a leg over the facts under that value's name. -/
def legByValue (ik : String) (l : Join.Leg) : Join.Leg :=
  match l.args with
  | [a, .val n] => if l.ft = ik then { l with ft := tagOf n, args := [a] } else l
  | _ => l

/-- A rule whose legs over ik that say a value read the facts under that value's name. -/
def ruleByValue (ik : String) (r : Join.JRule) : Join.JRule := { r with legs := r.legs.map (legByValue ik) }

theorem matchArgs_val (e : Join.Env) (a : Join.Arg) (n : String) (v : List String) :
    Join.matchArgs e [a, .val n] v = (underValue n v).bind (Join.matchArgs e [a]) := by
  match v with
  | [] => rfl
  | [x] => simp [Join.matchArgs, underValue]
  | [x, m] =>
    by_cases h : m = n
    · subst h
      cases Join.matchArg e a x <;> simp [Join.matchArgs, underValue, Join.matchArg]
    · have h' : ¬ n = m := fun e => h e.symm
      cases Join.matchArg e a x <;> simp [Join.matchArgs, underValue, Join.matchArg, h, h']
  | x :: m :: z :: vs => cases Join.matchArg e a x <;> simp [Join.matchArgs, underValue]

theorem any_filterMap_isSome {α β γ : Type} (g : α → Option β) (h : β → Option γ) (L : List α) :
    ((L.filterMap g).any fun w => (h w).isSome) = L.any fun v => ((g v).bind h).isSome := by
  induction L with
  | nil => rfl
  | cons v L ih => cases hg : g v <;> simp [hg, ih]

theorem all_filterMap_isNone {α β γ : Type} (g : α → Option β) (h : β → Option γ) (L : List α) :
    ((L.filterMap g).all fun w => (h w).isNone) = L.all fun v => ((g v).bind h).isNone := by
  induction L with
  | nil => rfl
  | cons v L ih => cases hg : g v <;> simp [hg, ih]

theorem step_byValue {ik : String} {P : List Fact} {l : Join.Leg} (h : untag l.ft = none) (E : List Join.Env) :
    Join.step (byValue ik P) E (legByValue ik l) = Join.step P E l := by
  have hsame : Join.step (byValue ik P) E l = Join.step P E l := by simp only [Join.step, ofType_byValue, h]
  obtain ⟨ft, args, neg⟩ := l
  unfold legByValue
  split
  · rename_i a n hargs
    simp only at hargs
    subst hargs
    split
    · rename_i hft
      simp only at hft
      subst hft
      have hb : ∀ e, Join.boundB e [a, .val n] = Join.boundB e [a] := fun e => by simp [Join.boundB]
      have hf : ∀ e, (fun v => (underValue n v).bind (Join.matchArgs e [a])) = Join.matchArgs e [a, .val n] :=
        fun e => funext fun v => (matchArgs_val e a n v).symm
      simp only [Join.step, ofType_byValue, untag_tagOf, any_filterMap_isSome, all_filterMap_isNone,
        List.filterMap_filterMap, hf, matchArgs_val, hb]
    · exact hsame
  · exact hsame

theorem derive_byValue {ik : String} {P : List Fact} {r : Join.JRule} (h : ∀ l ∈ r.legs, untag l.ft = none) :
    Join.derive (byValue ik P) (ruleByValue ik r) = Join.derive P r := by
  have hf : ∀ (legs : List Join.Leg) (E : List Join.Env), (∀ l ∈ legs, untag l.ft = none) →
      (legs.map (legByValue ik)).foldl (Join.step (byValue ik P)) E = legs.foldl (Join.step P) E := by
    intro legs
    induction legs with
    | nil => intro _ _; rfl
    | cons l ls ih =>
      intro E h
      simp only [List.map_cons, List.foldl_cons]
      rw [step_byValue (h l (by simp))]
      exact ih _ fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
  simp only [Join.derive, Join.envsOf, ruleByValue, hf r.legs [[]] h]
  rfl

/-- The same beside literal facts, none of them of ik or of a name a value's facts are read under. -/
theorem derive_byValue_lits {ik : String} {Ls P : List Fact} {r : Join.JRule} (h : ∀ l ∈ r.legs, untag l.ft = none)
    (hL : ∀ f ∈ Ls, untag f.1 = none ∧ f.1 ≠ ik) :
    Join.derive (withLits Ls (byValue ik P)) (ruleByValue ik r) = Join.derive (withLits Ls P) r := by
  rw [← derive_byValue (ik := ik) (P := withLits Ls P) h]
  apply Join.derive_congr
  intro l _
  have hik : Ls.any (·.1 == ik) = false := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact fun f hf => (hL f hf).2
  rw [ofType_withLits, ofType_byValue, ofType_byValue, ofType_withLits, ofType_withLits, hik]
  cases hu : untag l.ft with
  | none => rfl
  | some n =>
    have : Ls.any (·.1 == l.ft) = false := by
      simp only [List.any_eq_false, beq_iff_eq]
      exact fun f hf e => by rw [← e, (hL f hf).1] at hu; cases hu
    simp [this]

/-! ## The facts under each value, found by the value -/

/-- Over a table keyed by fact type: ik's facts of two values, each the row of its first beside its second, keyed by
the second. -/
def byValueF (ik : String) : Form :=
  .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.comp (.alpha (.pair (.sel 2) (listF [.sel 1])))
    (.comp (.filter (.comp (.prim "eq") (.pair (.prim "length") (.const (.n 2))))) (rdK ik))))

/-- Over ⟨a table keyed by fact type, its byValueF⟩: a fact type's rows, those under a value's name found by the
value. -/
def rdV (ft : String) : Form :=
  match untag ft with
  | some n => .comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.const (.a n)) (.sel 2)))
  | none => .comp (rdK ft) (.sel 1)

/-- A row of two values, as a pair. -/
def twoOf : List String → Option (String × String)
  | [x, m] => some (x, m)
  | _ => none

theorem underValue_pairs (n : String) (R : List (List String)) :
    R.filterMap (underValue n) = ((R.filterMap twoOf).filter (·.2 == n)).map fun p => [p.1] := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    have hskip : twoOf r = none → underValue n r = none →
        (r :: R).filterMap (underValue n) = (((r :: R).filterMap twoOf).filter (·.2 == n)).map fun p => [p.1] := by
      intro h1 h2
      rw [List.filterMap_cons_none h1, List.filterMap_cons_none h2, ih]
    match r with
    | [] => exact hskip rfl rfl
    | [_] => exact hskip rfl rfl
    | _ :: _ :: _ :: _ => exact hskip rfl rfl
    | [x, m] =>
      rw [List.filterMap_cons_some (show twoOf [x, m] = some (x, m) from rfl)]
      by_cases h : m = n
      · rw [List.filterMap_cons_some (show underValue n [x, m] = some [x] by simp [underValue, h]), ih]
        simp [h]
      · rw [List.filterMap_cons_none (show underValue n [x, m] = none by simp [underValue, h]), ih]
        simp [h]

theorem two_rows (R : List (List String)) :
    R.filter (fun r => r.length == 2) = (R.filterMap twoOf).map fun p => [p.1, p.2] := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    match r with
    | [] => rw [List.filterMap_cons_none rfl, ← ih]; rfl
    | [_] => rw [List.filterMap_cons_none rfl, ← ih]; rfl
    | _ :: _ :: _ :: _ => rw [List.filterMap_cons_none rfl, ← ih]; simp
    | [x, m] =>
      rw [List.filterMap_cons_some (show twoOf [x, m] = some (x, m) from rfl), List.map_cons, ← ih]
      simp

theorem rdV_reads {ik : String} {ix : Obj} {P : List Fact} (hr : Reads rdK ix P)
    (hn : (ofType P ik).length < 2 ^ 62) :
    ∃ iy, evF (byValueF ik) ix = some iy ∧ Reads rdV (.q [ix, iy]) (byValue ik P) := by
  let prs := (ofType P ik).filterMap twoOf
  let ent : String × String → Obj := fun p => .q [.a p.2, row [p.1]]
  have hent : evF (.comp (.alpha (.pair (.sel 2) (listF [.sel 1])))
      (.comp (.filter (.comp (.prim "eq") (.pair (.prim "length") (.const (.n 2))))) (rdK ik))) ix =
        some (.q (prs.map ent)) := by
    have hlen : ∀ r : List String, evF (.comp (.prim "eq") (.pair (.prim "length") (.const (.n 2)))) (row r) =
        some (tv (r.length == 2)) := by
      intro r
      have hl : prim "length" (row r) = some (.n r.length) := by simp [prim, row]
      simp only [evF_comp, evF_pair, evF_prim, hl, evF_const, Option.bind_some, prim_eq]
      rfl
    have hfil : ∀ R : List (List String),
        R.filter ((fun o => holds (evF (.comp (.prim "eq") (.pair (.prim "length") (.const (.n 2)))) o)) ∘ row) =
          R.filter fun r => r.length == 2 :=
      fun R => List.filter_congr fun r _ => by simp only [Function.comp, hlen, holds_tv]
    rw [evF_comp, evF_comp, hr ik, Option.bind_some, evF_filter _ _ (by
      intro o ho
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ho
      rw [hlen]; rfl), Option.bind_some, evF_alpha, List.filter_map, hfil, two_rows, List.map_map,
      mapM_map_some _ (row ∘ fun p : String × String => [p.1, p.2]) ent _ (fun _ _ => rfl)]
    rfl
  obtain ⟨iy, hiy, hk⟩ := Keyed.keyed_find (prs.map ent)
    (fun e he => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact ⟨_, _, rfl⟩)
    (by rw [List.length_map]; exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hn)
  refine ⟨iy, ?_, fun ft => ?_⟩
  · rw [byValueF, evF_comp, evF_pair, evF_const, hent]
    simp only [Option.bind_some, evF_prim, Agg.prim_keyedP]
    exact hiy
  · rw [rdV, ofType_byValue]
    cases hu : untag ft with
    | none =>
      show evF (.comp (rdK ft) (.sel 1)) (.q [ix, iy]) = _
      rw [evF_comp, show evF (.sel 1) (.q [ix, iy]) = some ix from rfl, Option.bind_some, hr ft]
    | some n =>
      have hf : (prs.map ent).filter (fun e => Obj.beq (Keyed.headO e) (.a n)) =
          (prs.filter (·.2 == n)).map ent := by
        rw [List.filter_map]; congr 1
      show evF (.comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.const (.a n)) (.sel 2)))) _ = _
      simp only [evF_comp, evF_pair, evF_const, show evF (.sel 2) (.q [ix, iy]) = some iy from rfl, Option.bind_some,
        evF_prim, JoinForm.prim_atKey, (hk (.a n)).1, hf, evF_alpha]
      rw [JoinForm.mapM_map', mapM_some (evF (.sel 2) ∘ ent) (fun p => row [p.1]) _ (fun _ _ => rfl),
        underValue_pairs, List.map_map]
      rfl

/-! ## Each constraint's violations over a reader -/

/-- A uniqueness constraint's violations, its fact type's facts read by rd: the pairs of those that hold every position
it spans that share a key there and differ. -/
def ucKF (ft : String) (ks : List Nat) (rd : String → Form := rowsF) : Form := .comp (pairsKF ks) (holdRowsF ft ks rd)

theorem ucKF_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (ft : String)
    (ks : List Nat) : evF (ucKF ft ks rd) X = some (.q ((ucSpec P ft ks).map pairObj)) := by
  rw [ucKF, evF_comp, holdRows_reads hX, holdRows_correct, Option.bind_some, pairsKF_correct ks _ (fun r hr => by
    rw [ofType_keep] at hr
    exact (List.mem_filter.mp hr).2), ← ucSpec_offends, ucSpec_keep]

/-- A mandatory constraint's violations, the facts read by rd: the players of its roles that do not play its mandatory
role, found among that role's players by key. -/
def mcKF (plays : List (String × Nat)) (ft : String) (k : Nat) (rd : String → Form) : Form :=
  .comp diffF (.pair (playsF plays rd) (colF ft k rd))

theorem mcKF_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P)
    (plays : List (String × Nat)) (ft : String) (k : Nat) (hp : ∀ fp ∈ plays, Arity P fp.1 fp.2) (hk : Arity P ft k) :
    evF (mcKF plays ft k rd) X = some (.q ((mcSpec P plays ft k).map .a)) := by
  have he : except ((playersOf P plays).map Obj.a) ((mandCol P ft k).map Obj.a) = (mcSpec P plays ft k).map .a := by
    rw [except_emb Obj.a (fun a b => by rw [beq_atoms]; exact Bool.beq_eq_decide_eq a b), mcSpec_eq]
    congr 1
  rw [mcKF, evF_comp, evF_pair, playsF_correct hX plays hp, col_correctR hX ft k hk]
  simp only [Option.bind_some]
  rw [show (ofType P ft).filterMap (·[k]?) = mandCol P ft k from rfl, diffF_correct, he]

/-- An external uniqueness's violations over the rows its join x answers, the facts read by rd: the pairs of them that
differ and agree at ks. -/
def xucKF (head : String) (ks : List Nat) (x : Join.JRule) (rd : String → Form) : Form :=
  .comp (ucKF head ks) (JoinForm.compileJR x rd)

theorem xucKF_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (head : String)
    (ks : List Nat) (x : Join.JRule) :
    evF (xucKF head ks x rd) X = some (.q ((ucSpec (Join.derive P x) head ks).map pairObj)) := by
  rw [xucKF, evF_comp, JoinForm.compileJR_correctR hX x, Option.bind_some]
  exact ucKF_correctR (rows_reads (Join.derive P x)) head ks

/-- A join subset's violations, the facts read by rd: what its first join answers that its second does not, found among
the second's by key. -/
def subKF (s : Join.JRule × Join.JRule) (rd : String → Form) : Form :=
  .comp diffF (.pair (JoinForm.compileJR s.1 rd) (JoinForm.compileJR s.2 rd))

theorem subKF_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P)
    (s : Join.JRule × Join.JRule) : evF (subKF s rd) X = some (.q ((subViol P s).map Fact.obj)) := by
  rw [subKF, evF_comp, evF_pair, JoinForm.compileJR_correctR hX s.1, JoinForm.compileJR_correctR hX s.2]
  simp only [Option.bind_some]
  rw [diffF_correct, except_emb Fact.obj obj_beq_eq]
  simp only [Option.some.injEq, Obj.q.injEq, subViol]
  congr 1
  apply List.filter_congr
  intro y _
  by_cases h : y ∈ Join.derive P s.2 <;> simp [h]

/-! ## Every constraint of a schema -/

/-- Each constraint's violations over a population that are not violations over no facts, in the order violLSpec lists
the constraints. A uniqueness and a mandatory read their fact types' facts by rd; a join reads by rj the fact types its
rule names after re, which answers over what rj reads as the rule does over what rd reads. A constraint that reads
literal facts can have a violation over no facts, which no store's facts add; those are found when the form is formed.
Each constraint's form is given to w with the fact types whose facts can bear on the constraint (its touch set). -/
def checkLF (S : CSchema) (rd rj : String → Form) (re : Join.JRule → Join.JRule) (w : List String → Form → Form) :
    Form :=
  let t := Touch.of (chTable S)
  listF ((S.ucs.map fun u => w (t.at [u.1]) (ucKF u.1 u.2 rd)) ++
    (S.mcs.map fun m => w (t.at (mcReads m)) (mcKF m.1 m.2.1 m.2.2 rd)) ++
      (S.tests.map fun q => w (t.at (joinReads q))
        (lessF (testRF S (re q) rj) ((Join.derive (withLits (litsFor S q) []) q).map Fact.obj))) ++
        (S.xucs.map fun x => w (t.at (joinReads x))
          (lessF (xucKF x.head (xucKs x) (re x) rj) ((ucSpec (Join.derive [] x) x.head (xucKs x)).map pairObj))) ++
          S.subs.map fun s => w (t.at (subReads s))
            (lessF (subKF (re s.1, re s.2) rj) ((subViol [] s).map Fact.obj)))

theorem ucSpec_none (ft : String) (ks : List Nat) : ucSpec [] ft ks = [] := rfl

theorem mcSpec_none (plays : List (String × Nat)) (ft : String) (k : Nat) : mcSpec [] plays ft k = [] := by
  rw [mcSpec_eq, show playersOf [] plays = [] from List.flatMap_eq_nil_iff.mpr fun _ _ => rfl, List.filter_nil]

/-- What the constraints' forms answer, each through w: where w answers a form's list where the guard g picks the fact
types and none where it does not, each picked constraint's violations over the population P that rd reads that it does
not have over no facts. -/
theorem checkLF_correct {S : CSchema} {rd rj : String → Form} {re : Join.JRule → Join.JRule} {X : Obj}
    {P Q : List Fact} (hX : Reads rd X P) (hJ : Reads rj X Q)
    (ht : ∀ q ∈ S.tests, Join.derive (withLits S.lits Q) (re q) = Join.derive (withLits S.lits P) q)
    (hj : ∀ r, (r ∈ S.xucs ∨ ∃ s ∈ S.subs, r = s.1 ∨ r = s.2) → Join.derive Q (re r) = Join.derive P r)
    (hP : PosOn S.mcPos P) {w : List String → Form → Form} {g : List String → Bool} {Y : Obj}
    (hw : ∀ ts f zs, evF f X = some (.q zs) → evF (w (touchSet S ts) f) Y = some (.q (if g ts then zs else []))) :
    evF (checkLF S rd rj re w) Y = some (.q ((newLSpec S g P []).map .q)) := by
  have ha := listF_correct Y
    ((S.ucs.map fun u => (w (touchSet S [u.1]) (ucKF u.1 u.2 rd),
        Obj.q (newOf (g [u.1]) ((ucSpec P u.1 u.2).map pairObj) ((ucSpec [] u.1 u.2).map pairObj)))) ++
      (S.mcs.map fun m => (w (touchSet S (mcReads m)) (mcKF m.1 m.2.1 m.2.2 rd),
        Obj.q (newOf (g (mcReads m)) ((mcSpec P m.1 m.2.1 m.2.2).map .a) ((mcSpec [] m.1 m.2.1 m.2.2).map .a)))) ++
        (S.tests.map fun q => (w (touchSet S (joinReads q))
            (lessF (testRF S (re q) rj) ((Join.derive (withLits (litsFor S q) []) q).map Fact.obj)),
          Obj.q (newOf (g (joinReads q)) ((Join.derive (withLits S.lits P) q).map Fact.obj)
            ((Join.derive (withLits S.lits []) q).map Fact.obj)))) ++
          (S.xucs.map fun x => (w (touchSet S (joinReads x))
              (lessF (xucKF x.head (xucKs x) (re x) rj) ((ucSpec (Join.derive [] x) x.head (xucKs x)).map pairObj)),
            Obj.q (newOf (g (joinReads x)) ((ucSpec (Join.derive P x) x.head (xucKs x)).map pairObj)
              ((ucSpec (Join.derive [] x) x.head (xucKs x)).map pairObj)))) ++
            (S.subs.map fun s => (w (touchSet S (subReads s))
                (lessF (subKF (re s.1, re s.2) rj) ((subViol [] s).map Fact.obj)),
              Obj.q (newOf (g (subReads s)) ((subViol P s).map Fact.obj) ((subViol [] s).map Fact.obj)))))
    (by
      intro fv hfv
      rcases List.mem_append.mp hfv with hmx | hs
      rotate_left
      · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hs
        have he : subViol Q (re s.1, re s.2) = subViol P s := by
          simp only [subViol, hj s.1 (.inr ⟨s, hs', .inl rfl⟩), hj s.2 (.inr ⟨s, hs', .inr rfl⟩)]
        exact hw _ _ _ (lessF_correct (by rw [subKF_correctR hJ, he]) _)
      rcases List.mem_append.mp hmx with humt | hx
      · rcases List.mem_append.mp humt with hum | ht'
        · rcases List.mem_append.mp hum with hu | hm
          · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
            rw [hw _ _ _ (ucKF_correctR hX u.1 u.2), newOf, ucSpec_none, List.map_nil, except_nil]
          · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
            rw [hw _ _ _ (mcKF_correctR hX m.1 m.2.1 m.2.2 (fun fp hfp => posOn_arity hP (mc_role_pos hm' hfp))
              (posOn_arity hP (mc_pos hm'))), newOf, mcSpec_none, List.map_nil, except_nil]
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht'
          rw [hw _ _ _ (lessF_correct (testRF_correct S (re q) hJ) _), ht q hq, derive_litsFor]
          rfl
      · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
        exact hw _ _ _ (lessF_correct (by rw [xucKF_correctR hJ, hj x (.inl hx')]) _))
  simp only [List.map_append, List.map_map, Function.comp_def] at ha
  simp only [checkLF, Touch.at_of]
  rw [show touchIn (chTable S) = touchSet S from rfl, ha]
  simp [newLSpec, Function.comp_def]

/-! ## The check of a whole store, and of the constraints some facts touch -/

/-- Whether a schema's joins read a fact type ik by value: no join and no literal fact is of a name a value's facts are
read under, and no literal fact is of ik. -/
def byValueB (S : CSchema) (ik : String) : Bool :=
  S.lits.all (fun f => (untag f.1).isNone && f.1 != ik) &&
    (S.tests ++ S.xucs ++ S.subs.flatMap fun s => [s.1, s.2]).all fun r => r.legs.all fun l => (untag l.ft).isNone

/-- Over a database's table, each fact type once with its rows: the table keyed by fact type, beside ik's facts keyed
by the value of their second role. -/
def heldF (ik : String) : Form := .comp (.pair (.prim "id") (byValueF ik)) keyTblF

/-- The constraints' violations over heldF's answer: a join's leg over ik that says a value reads the facts under it. -/
def checkAtF (S : CSchema) (ik : String) (w : List String → Form → Form) : Form :=
  let v := byValueB S ik
  checkLF S (onF (.sel 1) rdK) (if v then rdV else onF (.sel 1) rdK) (if v then ruleByValue ik else id) w

theorem checkAtF_correct {S : CSchema} {ik : String} {ix iy : Obj} {P : List Fact} (hx : Reads rdK ix P)
    (hy : Reads rdV (.q [ix, iy]) (byValue ik P)) (hP : PosOn S.mcPos P) {w : List String → Form → Form}
    {g : List String → Bool} {Y : Obj} (hw : ∀ ts f zs, evF f (.q [ix, iy]) = some (.q zs) →
      evF (w (touchSet S ts) f) Y = some (.q (if g ts then zs else []))) :
    evF (checkAtF S ik w) Y = some (.q ((newLSpec S g P []).map .q)) := by
  have hr : Reads (onF (.sel 1) rdK) (.q [ix, iy]) P := onF_reads (p := .sel 1) rfl hx
  unfold checkAtF
  cases hv : byValueB S ik with
  | false => exact checkLF_correct hr hr (fun _ _ => rfl) (fun _ _ => rfl) hP hw
  | true =>
    simp only [byValueB, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq,
      List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    exact checkLF_correct hr hy (fun q hq => derive_byValue_lits (hv.2 q (.inl (.inl hq))) hv.1)
      (fun r hr => derive_byValue (hv.2 r (hr.elim (fun h => .inl (.inr h)) .inr))) hP hw

theorem heldF_reads (ik : String) {L : Tbl} (hn : L.length < 2 ^ 62) (hk : (ofType (tblFacts L) ik).length < 2 ^ 62) :
    ∃ ix iy, evF (heldF ik) (tblObj L) = some (.q [ix, iy]) ∧ Reads rdK ix (tblFacts L) ∧
      Reads rdV (.q [ix, iy]) (byValue ik (tblFacts L)) := by
  obtain ⟨ix, hix, hr⟩ := rdK_reads L hn
  obtain ⟨iy, hiy, hv⟩ := rdV_reads hr hk
  refine ⟨ix, iy, ?_, hr, hv⟩
  rw [heldF, evF_comp, hix, Option.bind_some, evF_pair, evF_prim, prim_id, hiy]
  rfl

/-- Over a database's table as heldF keys it: each constraint's violations over the facts it holds that hold over none,
in the order violLSpec lists the constraints. -/
def checkAllF (S : CSchema) (ik : String) : Form := checkAtF S ik fun _ f => f

theorem checkAllF_correct (S : CSchema) (ik : String) {L : Tbl} (hn : L.length < 2 ^ 62)
    (hk : (ofType (tblFacts L) ik).length < 2 ^ 62) (hP : PosOn S.mcPos (tblFacts L)) :
    evF (.comp (checkAllF S ik) (heldF ik)) (tblObj L) =
      some (.q ((newLSpec S (fun _ => true) (tblFacts L) []).map .q)) := by
  obtain ⟨ix, iy, h, hx, hy⟩ := heldF_reads ik hn hk
  rw [checkAllF, evF_comp, h, Option.bind_some]
  exact checkAtF_correct hx hy hP fun _ _ _ h => by simpa using h

/-- Over ⟨X, facts⟩: what f answers over X where one of the facts is of a fact type among ts, and none otherwise. -/
def touchedF (ts : List String) (f : Form) : Form :=
  .cond (.comp (anyOfF ts) (.sel 2)) (.comp f (.sel 1)) (.const (.q []))

theorem touchedF_correct (ts : List String) (f : Form) (X : Obj) (I : List Fact) (zs : List Obj)
    (h : evF f X = some (.q zs)) :
    evF (touchedF ts f) (.q [X, popObj I]) = some (.q (if I.any (fun x => ts.contains x.1) then zs else [])) := by
  have hg : evF (.comp (anyOfF ts) (.sel 2)) (.q [X, popObj I]) = some (tv (I.any fun x => ts.contains x.1)) := by
    rw [evF_comp, evF_sel]
    exact anyOfF_correct ts I
  cases hb : I.any fun x => ts.contains x.1
  · rw [hb] at hg
    rw [touchedF, evF_cond_F _ _ _ _ hg, evF_const]
    rfl
  · rw [hb] at hg
    rw [touchedF, evF_cond_T _ _ _ _ hg, evF_comp, evF_sel]
    simpa using h

/-- Over ⟨a database's table as heldF keys it, facts⟩: the violations checkAllF lists, of only the constraints the facts
touch. -/
def checkTouchedF (S : CSchema) (ik : String) : Form := checkAtF S ik touchedF

/-- Over ⟨a database's table, facts⟩: the table as heldF keys it, beside the facts. -/
def besideF (ik : String) : Form := .pair (.comp (heldF ik) (.sel 1)) (.sel 2)

theorem checkTouchedF_correct (S : CSchema) (ik : String) {L : Tbl} (I : List Fact) (hn : L.length < 2 ^ 62)
    (hk : (ofType (tblFacts L) ik).length < 2 ^ 62) (hP : PosOn S.mcPos (tblFacts L)) :
    evF (.comp (checkTouchedF S ik) (besideF ik)) (.q [tblObj L, popObj I]) =
      some (.q ((newLSpec S (guardOf S I) (tblFacts L) []).map .q)) := by
  obtain ⟨ix, iy, h, hx, hy⟩ := heldF_reads ik hn hk
  have hs : evF (besideF ik) (.q [tblObj L, popObj I]) = some (.q [.q [ix, iy], popObj I]) := by
    simp [besideF, evF_pair, evF_comp, evF_sel, h]
  rw [checkTouchedF, evF_comp, hs, Option.bind_some]
  exact checkAtF_correct hx hy hP (g := guardOf S I) fun ts f zs h =>
    touchedF_correct (touchSet S ts) f (.q [ix, iy]) I zs h

/-! ## No dedup, so the evaluator answers as the forms do -/

theorem pairsKF_noDedup (ks : List Nat) : (pairsKF ks).usesDedup = false := by
  simp [pairsKF, sharersF, keyRowsF, crossF, fitsPopF, Compare.gtF, Form.usesDedup, keyF_noDedup, testF_noDedup]

theorem diffF_noDedup : diffF.usesDedup = false := by
  simp [diffF, keyedDiffF, exceptF, Compare.andF, Compare.gtF, Form.usesDedup]

theorem lessF_noDedup {v : Form} (h : v.usesDedup = false) (zs : List Obj) : (lessF v zs).usesDedup = false := by
  cases zs <;> simp [lessF, h, diffF_noDedup, Form.usesDedup]

theorem ucKF_noDedup (ft : String) (ks : List Nat) {rd : String → Form} (hrd : ∀ ft, (rd ft).usesDedup = false) :
    (ucKF ft ks rd).usesDedup = false := by
  simp [ucKF, Form.usesDedup, pairsKF_noDedup, holdRowsF_noDedupR ft ks hrd]

theorem mcKF_noDedup (plays : List (String × Nat)) (ft : String) (k : Nat) {rd : String → Form}
    (hrd : ∀ ft, (rd ft).usesDedup = false) : (mcKF plays ft k rd).usesDedup = false := by
  simp [mcKF, colF, Form.usesDedup, diffF_noDedup, playsF_noDedup plays hrd, hrd]

theorem rdV_noDedup (ft : String) : (rdV ft).usesDedup = false := by
  unfold rdV
  split <;> rfl

theorem checkLF_noDedup (S : CSchema) {rd rj : String → Form} (re : Join.JRule → Join.JRule)
    {w : List String → Form → Form} (hrd : ∀ ft, (rd ft).usesDedup = false) (hrj : ∀ ft, (rj ft).usesDedup = false)
    (hw : ∀ ts f, f.usesDedup = false → (w ts f).usesDedup = false) : (checkLF S rd rj re w).usesDedup = false := by
  refine JoinForm.listF_noDedup _ fun f hf => ?_
  simp only [List.mem_append, List.mem_map] at hf
  rcases hf with (((⟨u, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨q, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨s, _, rfl⟩
  · exact hw _ _ (ucKF_noDedup _ _ hrd)
  · exact hw _ _ (mcKF_noDedup _ _ _ hrd)
  · exact hw _ _ (lessF_noDedup (testRF_noDedup S (re q) hrj) _)
  · refine hw _ _ (lessF_noDedup ?_ _)
    simp [xucKF, Form.usesDedup, ucKF_noDedup x.head (xucKs x) (fun ft => rowsF_noDedup ft),
      JoinForm.compileJR_noDedupR _ rj hrj]
  · refine hw _ _ (lessF_noDedup ?_ _)
    simp [subKF, Form.usesDedup, diffF_noDedup, JoinForm.compileJR_noDedupR _ rj hrj]

theorem checkAtF_noDedup (S : CSchema) (ik : String) {w : List String → Form → Form}
    (hw : ∀ ts f, f.usesDedup = false → (w ts f).usesDedup = false) : (checkAtF S ik w).usesDedup = false := by
  have hr : ∀ ft, (onF (.sel 1) rdK ft).usesDedup = false := fun ft => rfl
  unfold checkAtF
  cases byValueB S ik with
  | false => exact checkLF_noDedup S _ hr hr hw
  | true => exact checkLF_noDedup S _ hr rdV_noDedup hw

theorem heldF_noDedup (ik : String) : (heldF ik).usesDedup = false := rfl

theorem checkAllF_noDedup (S : CSchema) (ik : String) : (Form.comp (checkAllF S ik) (heldF ik)).usesDedup = false := by
  simp [checkAllF, Form.usesDedup, heldF_noDedup, checkAtF_noDedup S ik (w := fun _ f => f) fun _ _ h => h]

theorem checkTouchedF_noDedup (S : CSchema) (ik : String) :
    (Form.comp (checkTouchedF S ik) (besideF ik)).usesDedup = false := by
  have h : (checkAtF S ik touchedF).usesDedup = false := checkAtF_noDedup S ik fun ts f hf => by
    simp [touchedF, anyOfF, Form.usesDedup, hf]
  simp [checkTouchedF, besideF, Form.usesDedup, heldF_noDedup, h]

/-- **The check of a whole store, by key.** Over a database's table L of fewer fact types, and fewer facts of the fact
type ik that is read by value, than theta:keyed numbers, whose facts hold a value at each position a mandatory
constraint reads: the evaluator answers for one form each constraint's violations over the table's facts that hold over
none, and for another those of only the constraints the facts I touch. Where no constraint has a violation over no
facts, the first lists none exactly where the table's facts validate. -/
def WholeCheck (reg : Reg) (S : CSchema) : Prop :=
  ∀ (ik : String) (L : Tbl) (I : List Fact), L.length < 2 ^ 62 → (ofType (tblFacts L) ik).length < 2 ^ 62 →
    PosOn S.mcPos (tblFacts L) →
      Den dedupTable reg (Form.comp (checkAllF S ik) (heldF ik)).toV (tblObj L).toV =
          some (Obj.q ((newLSpec S (fun _ => true) (tblFacts L) []).map .q)).toV ∧
        Den dedupTable reg (Form.comp (checkTouchedF S ik) (besideF ik)).toV (Obj.q [tblObj L, popObj I]).toV =
          some (Obj.q ((newLSpec S (guardOf S I) (tblFacts L) []).map .q)).toV ∧
        (validSpec S [] = true → ((∀ l ∈ newLSpec S (fun _ => true) (tblFacts L) [], l = []) ↔
          validSpec S (tblFacts L) = true))

theorem wholeCheck (reg : Reg) (S : CSchema) : WholeCheck reg S := by
  intro ik L I hn hk hP
  have hall : ∀ P, validOn S (fun _ => true) P = validSpec S P := fun P => by simp [validOn, validSpec]
  refine ⟨bridge_pure dedupTable_core _ (checkAllF_noDedup S ik) _ _ (checkAllF_correct S ik hn hk hP),
    bridge_pure dedupTable_core _ (checkTouchedF_noDedup S ik) _ _ (checkTouchedF_correct S ik I hn hk hP), fun h => ?_⟩
  rw [newLSpec_valid (tblFacts L) (by rw [hall, h]), ← validOn_iff_noViol, hall]

end Core
