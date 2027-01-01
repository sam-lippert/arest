import LambdaHost.Core.KeyedRuns
/-
CODD'S OPERATORS, AS LAMBDA/BASE WRITES THEM. A relation is a sequence of rows and a row a sequence of values. An
operator that takes parts of a row is a combining form (Backus 13.3): theta:Filter p, theta:Project ⟨s1, ..., sn⟩ and the
joins answer a function, and that function is applied to the relations. Each theorem here says what such a function
answers as a list of rows: a selection (Den_filter), a projection with each row once (Den_project), the natural join
(Den_natjoin), Codd's restriction of one relation by another and its complement (Den_restrict, Den_antirestrict), the tie
(Den_tie), and union, inclusion and equality as sets (Den_union, Den_subset, Den_seteq).

The bounds are theta:dedup's: it takes fewer than 2^63 - 1 members (DedupSpec).
-/

DEFS_OF("../../../../lambda/base", "theta:Filter", "theta:Project", "theta:selrow", "theta:join_combine", "theta:natjoin0",
  "theta:natjoin", "theta:NatJoin", "theta:Restrict", "theta:AntiRestrict", "theta:tie_keep", "theta:Tie",
  "theta:firstseen", "theta:union", "theta:subset", "theta:seteq", "theta:keep_notmember", "theta:setminus_scan",
  "theta:setminus", "theta:dedup_on", "theta:proj1", "theta:assoc_at", "theta:keep_single_uc", "theta:singles",
  "theta:or", "theta:stream", "theta:groupby1", "theta:groupby1_rest", "theta:gb_keys", "theta:gb_key_keep", "theta:gb_restof",
  "csdp:matches", "csdp:matches_at", "csdp:keep_keyed_at", "theta:natjoin1",
  "theta:pairs_lt", "theta:headp", "theta:descp", "theta:rowp", "theta:pairp", "theta:all_headp", "theta:all_descp",
  "theta:all_rowp", "theta:all_atomp", "theta:all_pairp", "theta:unfold_descs", "theta:unfold_heads", "theta:unfold_rows",
  "theta:unfold_atoms", "theta:unfold_pairs", "value:is_scalar", "theta:join_pick", "theta:JoinOn");

namespace Core
namespace Theta
open Mu Algebra

/-- The operators as lambda/base writes them, with what they apply. -/
structure ThetaDefs (defs : Defs) : Prop extends KeyedDefs defs where
  Filter : defs["theta:Filter"]? = some L.«theta:Filter»
  Project : defs["theta:Project"]? = some L.«theta:Project»
  selrow : defs["theta:selrow"]? = some L.«theta:selrow»
  join_combine : defs["theta:join_combine"]? = some L.«theta:join_combine»
  natjoin0 : defs["theta:natjoin0"]? = some L.«theta:natjoin0»
  natjoin : defs["theta:natjoin"]? = some L.«theta:natjoin»
  NatJoin : defs["theta:NatJoin"]? = some L.«theta:NatJoin»
  Restrict : defs["theta:Restrict"]? = some L.«theta:Restrict»
  AntiRestrict : defs["theta:AntiRestrict"]? = some L.«theta:AntiRestrict»
  tie_keep : defs["theta:tie_keep"]? = some L.«theta:tie_keep»
  Tie : defs["theta:Tie"]? = some L.«theta:Tie»
  firstseen : defs["theta:firstseen"]? = some L.«theta:firstseen»
  union : defs["theta:union"]? = some L.«theta:union»
  subset : defs["theta:subset"]? = some L.«theta:subset»
  seteq : defs["theta:seteq"]? = some L.«theta:seteq»
  reverse : defs["reverse"]? = none
  last : defs["1r"]? = none
  front : defs["tlr"]? = none
  keep_notmember : defs["theta:keep_notmember"]? = some L.«theta:keep_notmember»
  setminus_scan : defs["theta:setminus_scan"]? = some L.«theta:setminus_scan»
  setminus : defs["theta:setminus"]? = some L.«theta:setminus»
  dedup_on : defs["theta:dedup_on"]? = some L.«theta:dedup_on»
  proj1 : defs["theta:proj1"]? = some L.«theta:proj1»
  assoc_at : defs["theta:assoc_at"]? = some L.«theta:assoc_at»
  keep_single_uc : defs["theta:keep_single_uc"]? = some L.«theta:keep_single_uc»
  singles : defs["theta:singles"]? = some L.«theta:singles»
  or_ : defs["theta:or"]? = some L.«theta:or»
  stream : defs["theta:stream"]? = some L.«theta:stream»
  groupby1 : defs["theta:groupby1"]? = some L.«theta:groupby1»
  groupby1_rest : defs["theta:groupby1_rest"]? = some L.«theta:groupby1_rest»
  gb_keys : defs["theta:gb_keys"]? = some L.«theta:gb_keys»
  gb_key_keep : defs["theta:gb_key_keep"]? = some L.«theta:gb_key_keep»
  gb_restof : defs["theta:gb_restof"]? = some L.«theta:gb_restof»
  matches_ : defs["csdp:matches"]? = some L.«csdp:matches»
  matches_at : defs["csdp:matches_at"]? = some L.«csdp:matches_at»
  keep_keyed_at : defs["csdp:keep_keyed_at"]? = some L.«csdp:keep_keyed_at»
  natjoin1 : defs["theta:natjoin1"]? = some L.«theta:natjoin1»
  pairs_lt : defs["theta:pairs_lt"]? = some L.«theta:pairs_lt»
  headp : defs["theta:headp"]? = some L.«theta:headp»
  descp : defs["theta:descp"]? = some L.«theta:descp»
  rowp : defs["theta:rowp"]? = some L.«theta:rowp»
  pairp : defs["theta:pairp"]? = some L.«theta:pairp»
  all_headp : defs["theta:all_headp"]? = some L.«theta:all_headp»
  all_descp : defs["theta:all_descp"]? = some L.«theta:all_descp»
  all_rowp : defs["theta:all_rowp"]? = some L.«theta:all_rowp»
  all_atomp : defs["theta:all_atomp"]? = some L.«theta:all_atomp»
  all_pairp : defs["theta:all_pairp"]? = some L.«theta:all_pairp»
  unfold_descs : defs["theta:unfold_descs"]? = some L.«theta:unfold_descs»
  unfold_heads : defs["theta:unfold_heads"]? = some L.«theta:unfold_heads»
  unfold_rows : defs["theta:unfold_rows"]? = some L.«theta:unfold_rows»
  unfold_atoms : defs["theta:unfold_atoms"]? = some L.«theta:unfold_atoms»
  unfold_pairs : defs["theta:unfold_pairs"]? = some L.«theta:unfold_pairs»
  is_scalar : defs["value:is_scalar"]? = some L.«value:is_scalar»
  is_ : defs["dec:is"]? = some L.«dec:is»
  isint : defs["value:isint"]? = some L.«value:isint»
  join_pick : defs["theta:join_pick"]? = some L.«theta:join_pick»
  JoinOn : defs["theta:JoinOn"]? = some L.«theta:JoinOn»
  whileNone : defs["WHILE"]? = none
  and_all : defs["fp:and_all"]? = some L.«fp:and_all»
  swap : defs["fp:swap"]? = some L.«fp:swap»

section filter
variable {defs : Defs} {reg : Reg} (hd : ThetaDefs defs)
include hd

/-- The function that theta:Filter p answers. -/
def filterV (p : V) : V := .q #[.s "COMP", .q #[.s "INSERT", .q #[.s "COND", .q #[.s "COMP", p, .n 1], .s "apndl", .n 2]],
  .s "theta:append_phi"]

theorem Den_Filter (p : V) : Den defs reg (.s "theta:Filter") p = some (filterV p) := by
  rw [Den_def defs reg hd.Filter]
  simp [L.«theta:Filter», filterV, eS hd.base, eK hd.base, eId hd.base]

omit hd in
/-- A fold from the right over the members with the empty sequence last, by a form that puts what a member gives before
what the ones after it gave. The members are given by what stands for them. -/
theorem Den_gather {defs : Defs} {reg : Reg} (hd : BaseDefs defs) {α : Type} (g : V) (e : α → V) (out : α → List V) (l : List α)
    (h : ∀ a ∈ l, ∀ kept : List V, Den defs reg g (.q #[e a, .q kept.toArray]) = some (.q (out a ++ kept).toArray)) :
    Den defs reg (.q #[.s "COMP", .q #[.s "INSERT", g], .s "theta:append_phi"]) (.q (l.map e).toArray) =
      some (.q (l.flatMap out).toArray) := by
  rw [eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_append_phi hd]
  refine (Den_insert defs reg hd.insert _ _).trans ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨z, zs, hz⟩ : ∃ z zs, l.map e ++ [V.q #[]] = z :: zs := by cases l <;> exact ⟨_, _, rfl⟩
    rw [List.map_cons, List.cons_append, hz, insL, ← hz, ih, Option.bind_some, h a List.mem_cons_self, List.flatMap_cons]

/-- The same by a form that puts a member before what is kept where c says so. -/
theorem Den_keep {α : Type} (g : V) (e : α → V) (c : α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∀ kept : List V, Den defs reg g (.q #[e a, .q kept.toArray]) =
      some (.q (if c a then e a :: kept else kept).toArray)) :
    Den defs reg (.q #[.s "COMP", .q #[.s "INSERT", g], .s "theta:append_phi"]) (.q (l.map e).toArray) =
      some (.q ((l.filter c).map e).toArray) := by
  have := Den_gather hd.toBaseDefs (reg := reg) g e (fun a => if c a then [e a] else []) l fun a ha kept => by
    rw [h a ha kept]; cases c a <;> rfl
  rw [this]
  congr 3
  clear this h
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.filter_cons]; cases c a <;> rfl

/-- theta:Filter p keeps the members of which p holds, in their order. -/
theorem Den_filter {α : Type} (p : V) (e : α → V) (c : α → Bool) (l : List α)
    (h : ∀ a ∈ l, Den defs reg p (e a) = some (Mu.tv (c a))) :
    Den defs reg (filterV p) (.q (l.map e).toArray) = some (.q ((l.filter c).map e).toArray) := by
  refine Den_keep hd _ e c l fun a ha kept => ?_
  have e1 : Den defs reg (.n 1) (.q #[e a, .q kept.toArray]) = some (e a) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[e a, .q kept.toArray]) = some (.q kept.toArray) := eN2 _ _ _
  rw [eIf hd.base, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, e1, h a ha, isT_tv]
  cases c a <;> simp [e2, Den_apndl_v hd.toDedupDefs]

omit hd in
/-- A form applied to each member. -/
theorem Den_each {defs : Defs} {reg : Reg} (hd : BaseDefs defs) {α : Type} (g : V) (e f : α → V) (l : List α) (h : ∀ a ∈ l, Den defs reg g (e a) = some (f a)) :
    Den defs reg (.q #[.s "ALPHA", g]) (.q (l.map e).toArray) = some (.q (l.map f).toArray) := by
  rw [eA hd.base]
  have : (l.map e).mapM (Den defs reg g) = some (l.map f) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.mapM_cons, h a List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  simp [this]

theorem Den_alpha {α : Type} (g : V) (e f : α → V) (l : List α) (h : ∀ a ∈ l, Den defs reg g (e a) = some (f a)) :
    Den defs reg (.q #[.s "ALPHA", g]) (.q (l.map e).toArray) = some (.q (l.map f).toArray) :=
  Den_each hd.toBaseDefs g e f l h

end filter

/-! ## Rows as objects -/

/-- A relation as the mu holds it. -/
theorem rel_toV (R : List Obj) : (Obj.q R).toV = .q (R.map Obj.toV).toArray := toV_q R

section rows
variable {defs : Defs} {reg : Reg} (hd : ThetaDefs defs)
include hd

/-! ## Projection: theta:Project ⟨s1, ..., sn⟩ -/

/-- The construction of some selectors, which picks a part of a row. -/
abbrev pick (ss : List V) : V := .q (.s "CONS" :: ss).toArray

theorem Den_selrow (ss : List V) : Den defs reg (.s "theta:selrow") (.q ss.toArray) = some (pick ss) := by
  rw [Den_def defs reg hd.selrow]
  simp [L.«theta:selrow», eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL, Den_apndl_v hd.toDedupDefs]

/-- The function that theta:Project answers. -/
def projectV (ss : List V) : V := .q #[.s "COMP", .s "theta:dedup", .q #[.s "ALPHA", pick ss]]

theorem Den_Project (ss : List V) : Den defs reg (.s "theta:Project") (.q ss.toArray) = some (projectV ss) := by
  rw [Den_def defs reg hd.Project]
  simp [L.«theta:Project», eS hd.base, eK hd.base, Den_selrow hd, projectV]

/-- The part of each row that the selectors pick, each once and where it last stands. -/
theorem Den_project (ss : List V) (f : Obj → Obj) (R : List Obj) (hn : R.length < 2 ^ 63 - 1)
    (h : ∀ r ∈ R, Den defs reg (pick ss) r.toV = some (f r).toV) :
    Den defs reg (projectV ss) (Obj.q R).toV = some (Obj.q (dedupL (R.map f))).toV := by
  rw [projectV, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, rel_toV, Den_alpha hd _ Obj.toV (fun r => (f r).toV) R h]
  have := Den_dedup hd.toDedupDefs (reg := reg) (R.map f) (by simpa using hn)
  rw [rel_toV, List.map_map] at this
  exact this.trans (by rw [rel_toV])

/-! ## Restriction: theta:Restrict and theta:AntiRestrict, each over ⟨⟨s1, ..., sn⟩, ⟨t1, ..., tn⟩⟩ -/

/-- The rows of the first relation of which the part ss is, or is not, the part ts of a row of the second. -/
def restrictV (neg : Bool) (ss ts : List V) : V :=
  let row : V := .q #[.s "CONS", .q #[.s "COMP", pick ss, .n 1], .n 2]
  .q #[.s "COMP", .q #[.s "ALPHA", .n 1],
    filterV (if neg then .q #[.s "COMP", .s "not", .s "theta:member", row] else .q #[.s "COMP", .s "theta:member", row]),
    .s "distr", .q #[.s "CONS", .n 1, .q #[.s "COMP", projectV ts, .n 2]]]

theorem Den_Restrict (ss ts : List V) :
    Den defs reg (.s "theta:Restrict") (.q #[.q ss.toArray, .q ts.toArray]) = some (restrictV false ss ts) := by
  have e1 : Den defs reg (.n 1) (.q #[.q ss.toArray, .q ts.toArray]) = some (.q ss.toArray) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[.q ss.toArray, .q ts.toArray]) = some (.q ts.toArray) := eN2 _ _ _
  rw [Den_def defs reg hd.Restrict]
  simp [L.«theta:Restrict», eS hd.base, eK hd.base, eC hd.base, compL, e1, e2, Den_selrow hd, Den_Project hd, Den_Filter hd,
    restrictV]

theorem Den_AntiRestrict (ss ts : List V) :
    Den defs reg (.s "theta:AntiRestrict") (.q #[.q ss.toArray, .q ts.toArray]) = some (restrictV true ss ts) := by
  have e1 : Den defs reg (.n 1) (.q #[.q ss.toArray, .q ts.toArray]) = some (.q ss.toArray) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[.q ss.toArray, .q ts.toArray]) = some (.q ts.toArray) := eN2 _ _ _
  rw [Den_def defs reg hd.AntiRestrict]
  simp [L.«theta:AntiRestrict», eS hd.base, eK hd.base, eC hd.base, compL, e1, e2, Den_selrow hd, Den_Project hd,
    Den_Filter hd, restrictV]

/-- Codd's restriction of R by S on the parts f and g of their rows, and what it leaves out. -/
theorem Den_restrict (neg : Bool) (ss ts : List V) (f g : Obj → Obj) (R S : List Obj) (hn : S.length < 2 ^ 63 - 1)
    (hf : ∀ r ∈ R, Den defs reg (pick ss) r.toV = some (f r).toV)
    (hg : ∀ s ∈ S, Den defs reg (pick ts) s.toV = some (g s).toV) :
    Den defs reg (restrictV neg ss ts) (Obj.q [.q R, .q S]).toV =
      some (Obj.q (R.filter fun r => ((S.map g).any (Obj.beq (f r))) != neg)).toV := by
  have hp := Den_project hd ts g S hn hg
  have e1 : ∀ a b : Obj, Den defs reg (.n 1) (Obj.q [a, b]).toV = some a.toV := fun a b => eN1 _ _
  have e2 : ∀ a b : Obj, Den defs reg (.n 2) (Obj.q [a, b]).toV = some b.toV := fun a b => eN2 _ _ _
  have both : Den defs reg (.q #[.s "CONS", .n 1, .q #[.s "COMP", projectV ts, .n 2]]) (Obj.q [.q R, .q S]).toV =
      some (Obj.q [.q R, .q (dedupL (S.map g))]).toV := by
    simp only [eS hd.base, List.mapM_cons, List.mapM_nil, e1, eC hd.base, compL, e2, hp, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some]
    rfl
  have test : ∀ r ∈ R, Den defs reg (let row : V := .q #[.s "CONS", .q #[.s "COMP", pick ss, .n 1], .n 2]
        if neg then .q #[.s "COMP", .s "not", .s "theta:member", row] else .q #[.s "COMP", .s "theta:member", row])
        (Obj.q [r, .q (dedupL (S.map g))]).toV = some (Mu.tv ((S.map g).any (Obj.beq (f r)) != neg)) := by
    intro r hr
    have row : Den defs reg (.q #[.s "CONS", .q #[.s "COMP", pick ss, .n 1], .n 2])
        (Obj.q [r, .q (dedupL (S.map g))]).toV = some (Obj.q [f r, .q (dedupL (S.map g))]).toV := by
      have hr := hf r hr
      generalize pick ss = p at hr ⊢
      simp only [eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, eC hd.base, compL, hr, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.map_some]
      rfl
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true, eC hd.base, compL, row, Option.bind_eq_bind,
      Option.bind_some, Den_member hd.toBaseDefs, any_beq_dedupL, toV_tv, Den_not_v hd.toDedupDefs] <;> simp
  rw [restrictV, eC hd.base]
  simp only [compL, both, Option.bind_eq_bind, Option.bind_some, Den_distr hd.toBaseDefs]
  rw [rel_toV, List.map_map]
  simp only [Function.comp_def]
  rw [Den_filter hd _ (fun r => (Obj.q [r, .q (dedupL (S.map g))]).toV) _ _ test, Option.bind_some,
    Den_alpha hd _ _ Obj.toV _ fun r _ => e1 _ _, rel_toV]

/-! ## Union, inclusion and equality, as sets -/

/-- The members, each where it first stands. -/
def firstL (l : List Obj) : List Obj := (dedupL l.reverse).reverse

theorem Den_reverse (R : List Obj) : Den defs reg (.s "reverse") (Obj.q R).toV = some (Obj.q R.reverse).toV := by
  rw [eP hd.reverse (by decide)]
  simp [primOr, Mu.prim, Mu.seq]

theorem Den_firstseen (R : List Obj) (hn : R.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:firstseen") (Obj.q R).toV = some (Obj.q (firstL R)).toV := by
  rw [Den_def defs reg hd.firstseen]
  simp only [L.«theta:firstseen», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Den_reverse hd,
    Den_dedup hd.toDedupDefs _ (show R.reverse.length < 2 ^ 63 - 1 by simpa using hn)]
  rfl

/-- The members of either, each once. -/
theorem Den_union (R S : List Obj) (hn : (R ++ S).length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:union") (Obj.q [.q R, .q S]).toV = some (Obj.q (firstL (R ++ S))).toV := by
  have hc : Den defs reg (.s "cat") (Obj.q [.q R, .q S]).toV = some (Obj.q (R ++ S)).toV := by
    have := Den_cat hd.toBaseDefs (reg := reg) (R.map Obj.toV) (S.map Obj.toV)
    rwa [← List.map_append, ← rel_toV, ← rel_toV, ← rel_toV] at this
  rw [Den_def defs reg hd.union]
  simp only [L.«theta:union», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, hc, Den_firstseen hd _ hn]

omit hd in
theorem mem_firstL {l : List Obj} {x : Obj} : (firstL l).any (Obj.beq x) = l.any (Obj.beq x) := by
  rw [firstL, List.any_reverse, any_beq_dedupL, List.any_reverse]

omit hd in
/-- Whether all of some truth values hold. -/
theorem Den_ands {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (ha : defs["fp:and_all"]? = some L.«fp:and_all») (bs : List Bool) :
    Den defs reg (.s "fp:and_all") (.q (bs.map Mu.tv).toArray) = some (Mu.tv (bs.all id)) := by
  rw [Den_def defs reg ha, show L.«fp:and_all» = .q #[.s "COND", .s "null", .q #[.s "CONST", .s "T"],
    .q #[.s "INSERT", .s "and"]] from rfl, eIf hd.base, Den_null_v hd]
  cases bs with
  | nil => simp only [List.map_nil, List.isEmpty_nil, Option.bind_some, isT_tv, ite_true, eK hd.base]; rfl
  | cons b bs =>
    simp only [List.map_cons, List.isEmpty_cons, Option.bind_some, isT_tv, Bool.false_eq_true, ite_false]
    refine (Den_insert defs reg hd.insert _ _).trans ?_
    induction bs generalizing b with
    | nil => simp [insL]
    | cons c bs ih => rw [List.map_cons, insL, ih c, Option.bind_some, Den_and_v hd]; simp

theorem Den_all (bs : List Bool) :
    Den defs reg (.s "fp:and_all") (.q (bs.map Mu.tv).toArray) = some (Mu.tv (bs.all id)) := Den_ands hd.toDedupDefs hd.and_all bs

/-- Whether each member of the one is a member of the other. -/
def subB (R S : List Obj) : Bool := R.all fun r => S.any (Obj.beq r)

theorem Den_subset (R S : List Obj) :
    Den defs reg (.s "theta:subset") (Obj.q [.q R, .q S]).toV = some (Mu.tv (subB R S)) := by
  have test : ∀ r ∈ R, Den defs reg (.s "theta:member") (Obj.q [r, .q S]).toV = some (Mu.tv (S.any (Obj.beq r))) :=
    fun r _ => by rw [Den_member hd.toBaseDefs, toV_tv]
  have ha := Den_alpha hd (.s "theta:member") _ _ R test
  rw [Den_def defs reg hd.subset]
  simp only [L.«theta:subset», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Den_distr hd.toBaseDefs]
  rw [rel_toV, List.map_map]
  refine (congrArg (Option.bind · _) ha).trans ?_
  have := Den_all hd (reg := reg) (R.map fun r => S.any (Obj.beq r))
  rw [List.map_map] at this
  exact this.trans (by simp [subB, List.all_map, Function.comp_def])

/-- Whether two sequences have the same members. -/
theorem Den_seteq (R S : List Obj) :
    Den defs reg (.s "theta:seteq") (Obj.q [.q R, .q S]).toV = some (Mu.tv (subB R S && subB S R)) := by
  have hs : Den defs reg (.s "fp:swap") (Obj.q [.q R, .q S]).toV = some (Obj.q [.q S, .q R]).toV := by
    rw [Den_def defs reg hd.swap]
    have e1 : Den defs reg (.n 1) (Obj.q [.q R, .q S]).toV = some (Obj.q R).toV := eN1 _ _
    have e2 : Den defs reg (.n 2) (Obj.q [.q R, .q S]).toV = some (Obj.q S).toV := eN2 _ _ _
    simp only [L.«fp:swap», eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some]
    rfl
  rw [Den_def defs reg hd.seteq]
  simp only [L.«theta:seteq», eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, hs, Den_subset hd,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  exact Den_and_v hd.toDedupDefs _ _

/-! ## The difference -/

/-- The members of the one that are no members of the other. -/
def lessL (R S : List Obj) : List Obj := R.filter fun r => !S.any (Obj.beq r)

theorem Den_setminus_scan (R S : List Obj) :
    Den defs reg (.s "theta:setminus_scan") (Obj.q [.q R, .q S]).toV = some (Obj.q (lessL R S)).toV := by
  have keep := Den_keep hd (reg := reg) (.s "theta:keep_notmember") (fun r => (Obj.q [r, .q S]).toV)
    (fun r => !S.any (Obj.beq r)) R fun r _ kept => by
      have e1 : Den defs reg (.n 1) (.q #[(Obj.q [r, .q S]).toV, .q kept.toArray]) = some (Obj.q [r, .q S]).toV := eN1 _ _
      have e2 : Den defs reg (.n 2) (.q #[(Obj.q [r, .q S]).toV, .q kept.toArray]) = some (.q kept.toArray) := eN2 _ _ _
      rw [Den_def defs reg hd.keep_notmember]
      simp only [L.«theta:keep_notmember», eIf hd.base, eC hd.base, compL, e1, Den_member hd.toBaseDefs, toV_tv,
        Den_not_v hd.toDedupDefs, Option.bind_eq_bind, Option.bind_some, isT_tv]
      cases S.any (Obj.beq r)
      · exact Den_apndl_v hd.toDedupDefs _ _
      · exact e2
  have firsts := Den_alpha hd (reg := reg) (.n 1) (fun r => (Obj.q [r, .q S]).toV) Obj.toV
    (R.filter fun r => !S.any (Obj.beq r)) fun r _ => eN1 _ _
  rw [Den_def defs reg hd.setminus_scan, show L.«theta:setminus_scan» = .q #[.s "COMP", .q #[.s "ALPHA", .n 1],
    .q #[.s "COMP", .q #[.s "INSERT", .s "theta:keep_notmember"], .s "theta:append_phi"], .s "distr"] from rfl, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_distr hd.toBaseDefs]
  rw [rel_toV, List.map_map]
  exact (congrArg (Option.bind · _) keep).trans (firsts.trans (by rw [lessL, rel_toV]))

/-- What the lookup of S by its members answers at one: whether it is one of S. -/
theorem Den_has_self (S : List Obj) (hn : S.length < 2 ^ 62) :
    ∃ ix : Obj, Den defs reg (.s "theta:keyed") (Obj.q [.a "id", .q S]).toV = some ix.toV ∧
      ∀ r, Den defs reg (.s "theta:has_key") (Obj.q [r, ix]).toV = some (Mu.tv (S.any (Obj.beq r))) := by
  obtain ⟨n, h⟩ := k_keyedSelf hd.toKeyedDefs (reg := reg) S hn
  refine ⟨_, h.den, fun r => ?_⟩
  have look : lookO (DS.vt r) (treeO (groupsL (DS.isort leE (S.map fun r => (DS.vt r, r))))) =
      some (.q (S.filter fun s => Obj.beq s r)) := by
    have hP : ∀ a b : String × Obj, (a.1 == DS.vt r) = true → (b.1 == DS.vt r) = true → leE a b = true := by
      intro a b ha hb
      rw [leE, Keyed.le_iff, eq_of_beq ha, eq_of_beq hb]
      exact Std.le_refl _
    rw [Keyed.look_tree _ _ (Keyed.groups_strict _ (Keyed.isort_sorted _)), Keyed.groups_rows,
      Keyed.isort_filter leE (fun e => e.1 == DS.vt r) hP, List.filter_map, List.map_map]
    have : ((·.2) ∘ fun r : Obj => (DS.vt r, r)) = id := rfl
    rw [this, List.map_id]
    congr 2
    exact List.filter_congr fun s _ => (DS.beq_vt s r).symm
  have := Den_of_DenK (k_has_key hd.toKeyedDefs (reg := reg) r _ _ _ look rfl)
  rw [this, toV_tv]
  congr 2
  have comm : ∀ s : Obj, Obj.beq s r = Obj.beq r s := fun s => by rw [DS.beq_vt, DS.beq_vt, Bool.beq_comm]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true, comm]

/-- **The difference**, by a lookup where both are long and by a scan otherwise, is one answer. -/
theorem Den_setminus (R S : List Obj) (hn : S.length < 2 ^ 62) :
    Den defs reg (.s "theta:setminus") (Obj.q [.q R, .q S]).toV = some (Obj.q (lessL R S)).toV := by
  have e1 : Den defs reg (.n 1) (Obj.q [.q R, .q S]).toV = some (Obj.q R).toV := eN1 _ _
  have e2 : Den defs reg (.n 2) (Obj.q [.q R, .q S]).toV = some (Obj.q S).toV := eN2 _ _ _
  have byKey : Den defs reg (.q #[.s "COMP", .s "theta:flatten", .q #[.s "ALPHA", .q #[.s "COND", .s "theta:has_key",
      .q #[.s "CONST", .q #[]], .q #[.s "CONS", .n 1]]], .s "distr", .q #[.s "CONS", .n 1, .q #[.s "COMP",
        .s "theta:keyed", .q #[.s "CONS", .q #[.s "CONST", .s "id"], .n 2]]]]) (Obj.q [.q R, .q S]).toV =
        some (Obj.q (lessL R S)).toV := by
    obtain ⟨ix, hix, has⟩ := Den_has_self hd (reg := reg) S hn
    have h2 : Den defs reg (.q #[.s "CONS", .q #[.s "CONST", .s "id"], .n 2]) (Obj.q [.q R, .q S]).toV =
        some (Obj.q [.a "id", .q S]).toV := by
      simp only [eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, e2, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.map_some]
      rfl
    have h1 : Den defs reg (.q #[.s "CONS", .n 1, .q #[.s "COMP", .s "theta:keyed", .q #[.s "CONS",
        .q #[.s "CONST", .s "id"], .n 2]]]) (Obj.q [.q R, .q S]).toV = some (Obj.q [.q R, ix]).toV := by
      rw [eS hd.base]
      simp only [List.mapM_cons, List.mapM_nil, eC hd.base, compL, e1, h2, hix, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.map_some]
      rfl
    have each := Den_alpha hd (reg := reg) (.q #[.s "COND", .s "theta:has_key", .q #[.s "CONST", .q #[]],
      .q #[.s "CONS", .n 1]]) (fun r => (Obj.q [r, ix]).toV)
      (fun r => V.q (if S.any (Obj.beq r) then [] else [r.toV]).toArray) R fun r _ => by
        have f1 : Den defs reg (.n 1) (Obj.q [r, ix]).toV = some r.toV := eN1 _ _
        rw [eIf hd.base, has r, Option.bind_some, isT_tv]
        cases S.any (Obj.beq r)
        · simp only [Bool.false_eq_true, ite_false, eS hd.base, List.mapM_cons, List.mapM_nil, f1, Option.pure_def,
            Option.bind_eq_bind, Option.bind_some, Option.map_some]
        · simp only [ite_true, eK hd.base]
    rw [eC hd.base]
    simp only [compL, Option.bind_eq_bind, Option.bind_some, h1, Den_distr hd.toBaseDefs]
    rw [rel_toV, List.map_map]
    refine (congrArg (Option.bind · _) each).trans ?_
    have := Den_flatten hd.toBaseDefs (reg := reg) (R.map fun r => if S.any (Obj.beq r) then [] else [r.toV])
    rw [List.map_map] at this
    refine this.trans ?_
    rw [lessL, rel_toV]
    congr 3
    clear each this h1 h2 e1 e2
    induction R with
    | nil => rfl
    | cons r R ih =>
      rw [List.map_cons, List.flatten_cons, ih, List.filter_cons]
      cases S.any (Obj.beq r) <;> simp
  have scan := Den_setminus_scan hd (reg := reg) R S
  have test : ∃ b, Den defs reg (.q #[.s "COND", .q #[.s "COMP", .s "lt", .q #[.s "CONS", .q #[.s "COMP", .s "length", .n 1],
      .q #[.s "CONST", .n 256]]], .q #[.s "CONST", .s "F"], .q #[.s "COMP", .s "not", .s "lt", .q #[.s "CONS",
        .q #[.s "COMP", .s "length", .n 2], .q #[.s "CONST", .n 256]]]]) (Obj.q [.q R, .q S]).toV = some (Mu.tv b) := by
    simp only [eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base,
      e1, e2, rel_toV R, rel_toV S, Den_length_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some, Den_lt_n hd.toDedupDefs, Den_not_v hd.toDedupDefs]
    split
    · exact ⟨false, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := test
  rw [Den_def defs reg hd.setminus]
  refine (eIf hd.base _ _ _ _).trans ?_
  refine (congrArg (Option.bind · _) hb).trans ?_
  cases b
  · exact scan
  · exact byKey

/-- theta:dedup_on ⟨R, S⟩: R's members that are not in S and then S's, each of S once; the whole of R where S is empty. -/
theorem Den_dedup_on (R S : List Obj) (hn : S.length < 2 ^ 62) :
    Den defs reg (.s "theta:dedup_on") (Obj.q [.q R, .q S]).toV = some (Obj.q (lessL R S ++ dedupL S)).toV := by
  have e1 : Den defs reg (.n 1) (Obj.q [.q R, .q S]).toV = some (Obj.q R).toV := eN1 _ _
  have e2 : Den defs reg (.n 2) (Obj.q [.q R, .q S]).toV = some (Obj.q S).toV := eN2 _ _ _
  rw [Den_def defs reg hd.dedup_on]
  simp only [L.«theta:dedup_on», eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2,
    Den_null hd.toBaseDefs, toV_tv, isT_tv, Den_setminus hd R S hn, Den_dedup hd.toDedupDefs S (by omega),
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  cases S with
  | nil =>
    have : lessL R [] = R := by simp [lessL]
    simp [this, dedupL]
  | cons s S =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, rel_toV]
    exact (Den_cat_v hd.toDedupDefs _ _).trans (by rw [List.map_append])

/-- theta:or of two truth values. -/
theorem Den_or (a b : Bool) : Den defs reg (.s "theta:or") (.q #[Mu.tv a, Mu.tv b]) = some (Mu.tv (a || b)) := by
  have e1 : Den defs reg (.n 1) (.q #[Mu.tv a, Mu.tv b]) = some (Mu.tv a) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[Mu.tv a, Mu.tv b]) = some (Mu.tv b) := eN2 _ _ _
  rw [Den_def defs reg hd.or_]
  simp only [L.«theta:or», eIf hd.base, e1, e2, eK hd.base, Option.bind_some, isT_tv]
  cases a <;> cases b <;> rfl

/-- theta:singles takes the third part of a triple, whose members are sequences, and answers what stands alone in one. -/
theorem Den_singles (a b : V) (ls : List (List V)) :
    Den defs reg (.s "theta:singles") (.q #[a, b, .q (ls.map fun l => V.q l.toArray).toArray]) =
      some (.q (ls.flatMap fun l => if l.length = 1 then l else []).toArray) := by
  have e3 : Den defs reg (.n 3) (.q #[a, b, .q (ls.map fun l => V.q l.toArray).toArray]) =
      some (.q (ls.map fun l => V.q l.toArray).toArray) := by
    rw [eN]
    have := select_list [a, b, .q (ls.map fun l => V.q l.toArray).toArray] 2 (by simp)
    simpa using this
  have all := Den_gather hd.toBaseDefs (reg := reg) (.s "theta:keep_single_uc") (fun l : List V => V.q l.toArray)
    (fun l => if l.length = 1 then l else []) ls fun l _ kept => by
      have e1 : Den defs reg (.n 1) (.q #[.q l.toArray, .q kept.toArray]) = some (.q l.toArray) := eN1 _ _
      have e2 : Den defs reg (.n 2) (.q #[.q l.toArray, .q kept.toArray]) = some (.q kept.toArray) := eN2 _ _ _
      rw [Den_def defs reg hd.keep_single_uc]
      simp only [L.«theta:keep_single_uc», eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil,
        eK hd.base, e1, e2, Den_length_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.map_some]
      have hl : Den defs reg (.s "eq") (.q [V.n l.length, V.n 1].toArray) = some (Mu.tv (decide (l.length = 1))) := by
        refine (Den_eq_v hd.toDedupDefs _ _).trans ?_
        congr 2
        rw [Bool.eq_iff_iff]
        simp only [veq, beq_iff_eq, decide_eq_true_eq]
        omega
      rw [hl, Option.bind_some, isT_tv]
      match l with
      | [] => rfl
      | [x] =>
        have e3 : Den defs reg (.n 1) (.q [x].toArray) = some x := eN1 _ _
        simp only [List.length_singleton, decide_true, ite_true, e3, Option.bind_some, Option.map_some]
        exact Den_apndl_v hd.toDedupDefs _ _
      | x :: y :: l =>
        have : decide ((x :: y :: l).length = 1) = false := by simp
        rw [this]
        simp
  rw [Den_def defs reg hd.singles, show L.«theta:singles» = .q #[.s "COMP", .q #[.s "INSERT", .s "theta:keep_single_uc"],
    .s "theta:append_phi", .n 3] from rfl, eC hd.base]
  rw [eC hd.base] at all
  simp only [compL, Option.bind_eq_bind, Option.bind_some, e3]
  simpa only [compL, Option.bind_eq_bind, Option.bind_some] using all

/-! ## Rows by the value they hold in one place -/

/-- csdp:matches_at ⟨p, v, R⟩: the rows of which p answers v, in their order. -/
theorem Den_matches_at {α : Type} (p k : V) (row f : α → V) (R : List α)
    (hf : ∀ r ∈ R, Den defs reg p (row r) = some (f r)) :
    Den defs reg (.s "csdp:matches_at") (.q #[p, k, .q (R.map row).toArray]) =
      some (.q ((R.filter fun r => veq k (f r)).map row).toArray) := by
  have e1 : ∀ a b : V, Den defs reg (.n 1) (.q #[a, b]) = some a := fun a b => eN1 _ _
  have e2 : ∀ a b : V, Den defs reg (.n 2) (.q #[a, b]) = some b := fun a b => eN2 _ _ _
  have keep := Den_gather hd.toBaseDefs (reg := reg) (.s "csdp:keep_keyed_at") (fun r => V.q #[.q #[p, k], row r])
    (fun r => if veq k (f r) then [row r] else []) R fun r hr kept => by
      rw [Den_def defs reg hd.keep_keyed_at]
      simp only [L.«csdp:keep_keyed_at», eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Den_apply_v hd.toDedupDefs, hf r hr,
        Den_eq_v hd.toDedupDefs, isT_tv, Den_apndl_v hd.toDedupDefs]
      cases veq k (f r) <;> rfl
  have e3 : Den defs reg (.n 3) (.q #[p, k, .q (R.map row).toArray]) = some (.q (R.map row).toArray) := by
    rw [eN]
    have := select_list [p, k, .q (R.map row).toArray] 2 (by simp)
    simpa using this
  have h1 : Den defs reg (.n 1) (.q #[p, k, .q (R.map row).toArray]) = some p := eN1 _ _
  have h2 : Den defs reg (.n 2) (.q #[p, k, .q (R.map row).toArray]) = some k := eN2 _ _ _
  rw [eC hd.base] at keep
  rw [Den_def defs reg hd.matches_at]
  simp only [L.«csdp:matches_at», eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, h1, h2, e3,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Den_distl_v hd.toDedupDefs, List.map_map]
  simp only [compL, Option.bind_eq_bind, Option.bind_some] at keep
  refine keep.trans ?_
  congr 3
  clear keep hf h1 h2 e3
  induction R with
  | nil => rfl
  | cons r R ih => rw [List.flatMap_cons, ih, List.filter_cons]; cases veq k (f r) <;> rfl

/-- csdp:matches ⟨v, R⟩: the rows that begin with v, in their order. -/
theorem Den_matches (k : Obj) (R : List (List Obj)) (hR : ∀ r ∈ R, r ≠ []) :
    Den defs reg (.s "csdp:matches") (Obj.q [k, .q (R.map .q)]).toV =
      some (Obj.q ((R.filter fun r => Obj.beq k (r.headD (.q []))).map .q)).toV := by
  have := Den_matches_at hd (reg := reg) (.n 1) k.toV (fun r : List Obj => (Obj.q r).toV)
    (fun r => (r.headD (.q [])).toV) R fun r hr => by
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil (hR r hr)
      exact eN1 _ _
  have ap : Den defs reg (.s "apndl") (.q #[.n 1, (Obj.q [k, .q (R.map .q)]).toV]) =
      some (.q #[.n 1, k.toV, (Obj.q (R.map .q)).toV]) := Den_apndl_v hd.toDedupDefs _ _
  rw [Den_def defs reg hd.matches_]
  simp only [L.«csdp:matches», eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  refine (congrArg (Option.bind · _) ap).trans ?_
  simp only [Option.bind_some, rel_toV, List.map_map]
  refine this.trans ?_
  simp only [veq_toV]
  rfl

/-! ## Grouping -/

/-- What the rows of two values or more begin with, each once, as first seen. -/
def keysL (R : List (List Obj)) : List Obj := firstL ((R.filter fun r => 2 ≤ r.length).map (·.headD (.q [])))

/-- The rows of two values or more that begin with k, without it. -/
def restL (R : List (List Obj)) (k : Obj) : List (List Obj) :=
  (R.filter fun r => Obj.beq k (r.headD (.q [])) && decide (2 ≤ r.length)).map List.tail

theorem Den_gb_keys (R : List (List Obj)) (hn : R.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:gb_keys") (Obj.q (R.map .q)).toV = some (Obj.q (keysL R)).toV := by
  have all := Den_gather hd.toBaseDefs (reg := reg) (.s "theta:gb_key_keep") (fun r : List Obj => (Obj.q r).toV)
    (fun r => if 2 ≤ r.length then [(r.headD (.q [])).toV] else []) R fun r _ kept => by
      have e1 : ∀ a b : V, Den defs reg (.n 1) (.q #[a, b]) = some a := fun a b => eN1 _ _
      have e2 : ∀ a b : V, Den defs reg (.n 2) (.q #[a, b]) = some b := fun a b => eN2 _ _ _
      rw [Den_def defs reg hd.gb_key_keep]
      simp only [L.«theta:gb_key_keep», eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil,
        eK hd.base, e1, e2, rel_toV, Den_length_v hd.toDedupDefs, List.length_map, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.map_some, Den_ge_n hd.toDedupDefs, isT_tv]
      match r with
      | [] => rfl
      | [x] => rfl
      | x :: y :: l =>
        have e3 : Den defs reg (.n 1) (.q (List.map Obj.toV (x :: y :: l)).toArray) = some x.toV := eN1 _ _
        have : decide ((2 : Int) ≤ ((x :: y :: l).length : Int)) = true := by simp; omega
        rw [this]
        simp only [ite_true, e3, Option.bind_some, Option.map_some]
        refine (Den_apndl_v hd.toDedupDefs _ _).trans ?_
        simp
  rw [Den_def defs reg hd.gb_keys, show L.«theta:gb_keys» = .q #[.s "COMP", .s "theta:firstseen",
    .q #[.s "INSERT", .s "theta:gb_key_keep"], .s "theta:append_phi"] from rfl, eC hd.base]
  rw [eC hd.base] at all
  simp only [compL, Option.bind_eq_bind, Option.bind_some] at all
  simp only [compL, Option.bind_eq_bind, Option.bind_some, rel_toV, List.map_map]
  refine (congrArg (Option.bind · _) all).trans ?_
  have flat : ∀ R : List (List Obj), R.flatMap (fun r => if 2 ≤ r.length then [(r.headD (.q [])).toV] else []) =
      ((R.filter fun r => 2 ≤ r.length).map (·.headD (.q []))).map Obj.toV := by
    intro R
    induction R with
    | nil => rfl
    | cons r R ih => rw [List.flatMap_cons, ih, List.filter_cons]; by_cases h : 2 ≤ r.length <;> simp [h]
  rw [Option.bind_some, flat, ← rel_toV]
  exact (Den_firstseen hd _ (by simpa using Nat.lt_of_le_of_lt (List.length_filter_le _ _) hn)).trans (by rw [keysL, rel_toV])

theorem Den_gb_restof (k : Obj) (R : List (List Obj)) (hR : ∀ r ∈ R, r ≠ []) :
    Den defs reg (.s "theta:gb_restof") (Obj.q [k, .q (R.map .q)]).toV = some (Obj.q ((restL R k).map .q)).toV := by
  have each := Den_alpha hd (reg := reg) (.q #[.s "COND", .q #[.s "COMP", .s "ge", .q #[.s "CONS", .s "length",
      .q #[.s "CONST", .n 2]]], .q #[.s "CONS", .s "tl"], .q #[.s "CONST", .q #[]]]) (fun r : List Obj => (Obj.q r).toV)
    (fun r => V.q (if 2 ≤ r.length then [(Obj.q r.tail).toV] else []).toArray)
    (R.filter fun r => Obj.beq k (r.headD (.q []))) fun r _ => by
      simp only [eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, rel_toV,
        Den_length_v hd.toDedupDefs, List.length_map, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.map_some]
      refine (congrArg (Option.bind · _) (Den_ge_n hd.toDedupDefs _ _)).trans ?_
      match r with
      | [] => rfl
      | [x] => rfl
      | x :: y :: l =>
        have : decide ((2 : Int) ≤ ((x :: y :: l).length : Int)) = true := by simp; omega
        rw [this]
        simp only [Option.bind_some, isT_tv, ite_true]
        have ht : Den defs reg (.s "tl") (.q (List.map Obj.toV (x :: y :: l)).toArray) =
            some (.q (List.map Obj.toV (y :: l)).toArray) := Den_tl_v hd.toDedupDefs _ _
        rw [ht]
        simp
  rw [Den_def defs reg hd.gb_restof, show L.«theta:gb_restof» = .q #[.s "COMP", .s "theta:flatten", .q #[.s "ALPHA",
    .q #[.s "COND", .q #[.s "COMP", .s "ge", .q #[.s "CONS", .s "length", .q #[.s "CONST", .n 2]]],
      .q #[.s "CONS", .s "tl"], .q #[.s "CONST", .q #[]]]], .s "csdp:matches"] from rfl, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_matches hd k R hR]
  rw [rel_toV, List.map_map]
  refine (congrArg (Option.bind · _) each).trans ?_
  have := Den_flatten hd.toBaseDefs (reg := reg) ((R.filter fun r => Obj.beq k (r.headD (.q []))).map fun r =>
    if 2 ≤ r.length then [(Obj.q r.tail).toV] else [])
  rw [List.map_map] at this
  refine this.trans ?_
  rw [restL, rel_toV]
  congr 3
  clear this each hR
  induction R with
  | nil => rfl
  | cons r R ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases h : 2 ≤ r.length
    · cases Obj.beq k (r.headD (.q [])) <;> simp_all
    · have hf := eq_false h
      cases Obj.beq k (r.headD (.q [])) <;> simp only [hf, decide_false, Bool.and_false, Bool.false_eq_true,
        ite_false, ite_true, List.map_cons, List.flatten_cons, List.nil_append, ih]

/-- **theta:groupby1**: for each first value of the rows of two values or more, the second values of its rows. -/
theorem Den_groupby1 (R : List (List Obj)) (hR : ∀ r ∈ R, r ≠ []) (hn : R.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:groupby1") (Obj.q (R.map .q)).toV =
      some (Obj.q ((keysL R).map fun k => .q [k, .q ((restL R k).map (·.headD (.q [])))])).toV := by
  have pairs : ∀ k : Obj, Den defs reg (.q #[.s "CONS", .n 2, .q #[.s "COMP", .s "theta:gb_restof", .q #[.s "CONS", .n 2,
      .n 1]]]) (Obj.q [.q (R.map .q), k]).toV = some (Obj.q [k, .q ((restL R k).map .q)]).toV := by
    intro k
    have e1 : Den defs reg (.n 1) (Obj.q [.q (R.map .q), k]).toV = some (Obj.q (R.map .q)).toV := eN1 _ _
    have e2 : Den defs reg (.n 2) (Obj.q [.q (R.map .q), k]).toV = some k.toV := eN2 _ _ _
    have h : Den defs reg (.q #[.s "CONS", .n 2, .n 1]) (Obj.q [.q (R.map .q), k]).toV =
        some (Obj.q [k, .q (R.map .q)]).toV := by
      simp only [eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.map_some]
      rfl
    have g : Den defs reg (.q #[.s "COMP", .s "theta:gb_restof", .q #[.s "CONS", .n 2, .n 1]])
        (Obj.q [.q (R.map .q), k]).toV = some (Obj.q ((restL R k).map .q)).toV := by
      rw [eC hd.base]
      simp only [compL, Option.bind_eq_bind, Option.bind_some, h, Den_gb_restof hd k R hR]
    rw [eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, e2, g, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rfl
  have rest : Den defs reg (.s "theta:groupby1_rest") (Obj.q (R.map .q)).toV =
      some (.q ((keysL R).map fun k => (Obj.q [k, .q ((restL R k).map .q)]).toV).toArray) := by
    have h : Den defs reg (.q #[.s "CONS", .s "id", .s "theta:gb_keys"]) (Obj.q (R.map .q)).toV =
        some (.q #[(Obj.q (R.map .q)).toV, .q ((keysL R).map Obj.toV).toArray]) := by
      simp only [eS hd.base, List.mapM_cons, List.mapM_nil, eId hd.base, Den_gb_keys hd R hn, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.map_some, rel_toV (keysL R)]
    rw [Den_def defs reg hd.groupby1_rest, show L.«theta:groupby1_rest» = .q #[.s "COMP", .q #[.s "ALPHA", .q #[.s "CONS", .n 2,
      .q #[.s "COMP", .s "theta:gb_restof", .q #[.s "CONS", .n 2, .n 1]]]], .q #[.s "COMP", .s "distl",
        .q #[.s "CONS", .s "id", .s "theta:gb_keys"]]] from rfl]
    simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, h, Den_distl_v hd.toDedupDefs, List.map_map]
    exact Den_alpha hd _ (fun k => (Obj.q [.q (R.map .q), k]).toV) _ _ fun k _ => pairs k
  have firsts : ∀ k ∈ keysL R, Den defs reg (.q #[.s "CONS", .n 1, .q #[.s "COMP", .q #[.s "ALPHA", .n 1], .n 2]])
      (Obj.q [k, .q ((restL R k).map .q)]).toV = some (Obj.q [k, .q ((restL R k).map (·.headD (.q [])))]).toV := by
    intro k _
    have e1 : Den defs reg (.n 1) (Obj.q [k, .q ((restL R k).map .q)]).toV = some k.toV := eN1 _ _
    have e2 : Den defs reg (.n 2) (Obj.q [k, .q ((restL R k).map .q)]).toV =
      some (Obj.q ((restL R k).map .q)).toV := eN2 _ _ _
    have each := Den_alpha hd (reg := reg) (.n 1) (fun r : List Obj => (Obj.q r).toV) (fun r => (r.headD (.q [])).toV)
      (restL R k) fun r hr => by
        obtain ⟨r', h', rfl⟩ := List.mem_map.mp hr
        have hl := (List.mem_filter.mp h').2
        match r' with
        | [] => simp at hl
        | [x] => simp at hl
        | x :: y :: l => exact eN1 _ _
    have g : Den defs reg (.q #[.s "COMP", .q #[.s "ALPHA", .n 1], .n 2]) (Obj.q [k, .q ((restL R k).map .q)]).toV =
        some (Obj.q ((restL R k).map (·.headD (.q [])))).toV := by
      rw [eC hd.base]
      simp only [compL, Option.bind_eq_bind, Option.bind_some, e2]
      rw [rel_toV, rel_toV, List.map_map, List.map_map]
      exact each
    rw [eS hd.base]
    simp only [List.mapM_cons, List.mapM_nil, e1, g, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rfl
  rw [Den_def defs reg hd.groupby1, show L.«theta:groupby1» = .q #[.s "COMP", .q #[.s "ALPHA", .q #[.s "CONS", .n 1,
    .q #[.s "COMP", .q #[.s "ALPHA", .n 1], .n 2]]], .s "theta:groupby1_rest"] from rfl]
  simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, rest]
  refine (Den_alpha hd _ _ _ _ firsts).trans ?_
  rw [rel_toV, List.map_map]
  rfl

/-! ## Tie: the rows whose first and last columns are equal, without the last -/

/-- Codd's tie of a relation, whose rows have a column each. -/
theorem Den_tie (R : List (V × List V)) :
    Den defs reg (.s "theta:Tie") (.q (R.map fun r => V.q (r.1 :: r.2).toArray).toArray) =
      some (.q ((R.filter fun r => veq r.1 ((r.1 :: r.2).getLast (by simp))).map fun r =>
        V.q (r.1 :: r.2).dropLast.toArray).toArray) := by
  have last : ∀ r : V × List V, Den defs reg (.s "1r") (.q (r.1 :: r.2).toArray) =
      some ((r.1 :: r.2).getLast (by simp)) := by
    intro r
    rw [eP hd.last (by decide)]
    simp [primOr, Mu.prim, Mu.seq, List.getLast_eq_getElem]
  have front : ∀ r : V × List V, Den defs reg (.s "tlr") (.q (r.1 :: r.2).toArray) =
      some (.q (r.1 :: r.2).dropLast.toArray) := by
    intro r
    rw [eP hd.front (by decide)]
    simp [primOr, Mu.prim, Mu.seq, List.dropLast_eq_take]
  have keep := Den_keep hd (reg := reg) (.s "theta:tie_keep") (fun r : V × List V => V.q (r.1 :: r.2).toArray)
    (fun r => veq r.1 ((r.1 :: r.2).getLast (by simp))) R fun r _ kept => by
      have e1 : Den defs reg (.n 1) (.q #[.q (r.1 :: r.2).toArray, .q kept.toArray]) = some (.q (r.1 :: r.2).toArray) :=
        eN1 _ _
      have e2 : Den defs reg (.n 2) (.q #[.q (r.1 :: r.2).toArray, .q kept.toArray]) = some (.q kept.toArray) :=
        eN2 _ _ _
      rw [Den_def defs reg hd.tie_keep]
      simp only [L.«theta:tie_keep», eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, eN1,
        last, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
      rw [show (V.q [r.1, (r.1 :: r.2).getLast (by simp)].toArray) = .q #[r.1, (r.1 :: r.2).getLast (by simp)] from rfl,
        Den_eq_v hd.toDedupDefs, Option.bind_some, isT_tv]
      cases veq r.1 ((r.1 :: r.2).getLast (by simp)) <;> simp [e2, Den_apndl_v hd.toDedupDefs]
  rw [Den_def defs reg hd.Tie, show L.«theta:Tie» = .q #[.s "COMP", .q #[.s "ALPHA", .s "tlr"], .q #[.s "COMP",
    .q #[.s "INSERT", .s "theta:tie_keep"], .s "theta:append_phi"]] from rfl, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, keep]
  exact Den_alpha hd _ _ _ _ fun r _ => front r

/-! ## The natural join: theta:NatJoin k, for a part k of a row of the first relation and the first value of one of the
second -/

/-- Two rows as one, the value they share once. -/
def joinRow (r s : List V) : V := .q (r ++ s.tail).toArray

theorem Den_join_combine (r s : List V) (hs : s ≠ []) :
    Den defs reg (.s "theta:join_combine") (.q #[.q r.toArray, .q s.toArray]) = some (joinRow r s) := by
  obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  have e1 : Den defs reg (.n 1) (.q #[.q r.toArray, .q (a :: s).toArray]) = some (.q r.toArray) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[.q r.toArray, .q (a :: s).toArray]) = some (.q (a :: s).toArray) := eN2 _ _ _
  rw [Den_def defs reg hd.join_combine]
  simp only [L.«theta:join_combine», eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2,
    Den_tl_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  exact Den_cat_v hd.toDedupDefs _ _

/-- The test of a pair of rows, and the form that joins two relations by it. -/
def meetV (k : V) : V := .q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", k, .n 1], .q #[.s "COMP", .n 1, .n 2]]]
def natjoinV (k : V) : V := .q #[.s "COMP", .s "theta:flatten", .q #[.s "ALPHA", .q #[.s "COMP",
  .q #[.s "ALPHA", .s "theta:join_combine"], filterV (meetV k), .s "distl"]], .s "distr"]

theorem Den_natjoin0 (k : V) : Den defs reg (.s "theta:natjoin0") k = some (natjoinV k) := by
  rw [Den_def defs reg hd.natjoin0]
  simp [L.«theta:natjoin0», eS hd.base, eK hd.base, eC hd.base, eId hd.base, compL, Den_Filter hd, natjoinV, meetV]

/-- **The natural join.** Each row of the first relation with each row of the second whose first value is the part k of
it, in the order of the first and then of the second. -/
theorem Den_natjoin (k : V) (f : List V → V) (R S : List (List V))
    (hk : ∀ r ∈ R, Den defs reg k (.q r.toArray) = some (f r)) (hS : ∀ s ∈ S, s ≠ []) :
    (Den defs reg (.s "theta:NatJoin") k).bind (fun j => Den defs reg j
        (.q #[.q (R.map fun r => V.q r.toArray).toArray, .q (S.map fun s => V.q s.toArray).toArray])) =
      some (.q (R.flatMap fun r => (S.filter fun s => veq (f r) (s.headD (.q #[]))).map (joinRow r)).toArray) := by
  let row := fun r : List V => V.q r.toArray
  let Sq := V.q (S.map row).toArray
  have hN : Den defs reg (.s "theta:NatJoin") k = some (.q (.s "theta:natjoin" :: [k]).toArray) := by
    rw [Den_def defs reg hd.NatJoin]
    simp [L.«theta:NatJoin», eS hd.base, eK hd.base, eId hd.base]
  have e1 : ∀ a b : V, Den defs reg (.n 1) (.q #[a, b]) = some a := fun a b => eN1 _ _
  have e2 : ∀ a b : V, Den defs reg (.n 2) (.q #[a, b]) = some b := fun a b => eN2 _ _ _
  have meet : ∀ r ∈ R, ∀ s ∈ S, Den defs reg (meetV k) (.q #[row r, row s]) =
      some (Mu.tv (veq (f r) (s.headD (.q #[])))) := by
    intro r hr s hs
    obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil (hS s hs)
    simp only [meetV, eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, row, hk r hr, eN1,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, List.headD_cons]
    exact Den_eq_v hd.toDedupDefs _ _
  have inner : ∀ r ∈ R, Den defs reg (.q #[.s "COMP", .q #[.s "ALPHA", .s "theta:join_combine"], filterV (meetV k),
      .s "distl"]) (.q #[row r, Sq]) =
        some (.q ((S.filter fun s => veq (f r) (s.headD (.q #[]))).map (joinRow r)).toArray) := by
    intro r hr
    have fits := Den_filter hd (meetV k) (fun s => V.q #[row r, row s]) _ S (meet r hr)
    have each := Den_alpha hd (reg := reg) (.s "theta:join_combine") (fun s => V.q #[row r, row s]) (joinRow r)
      (S.filter fun s => veq (f r) (s.headD (.q #[]))) fun s hs =>
        Den_join_combine hd r s (hS s (List.mem_filter.mp hs).1)
    simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Sq, Den_distl_v hd.toDedupDefs, List.map_map]
    exact (congrArg (Option.bind · _) fits).trans each
  rw [hN, Option.bind_some, Den_meta defs reg (contains_of_some hd.natjoin), Den_def defs reg hd.natjoin]
  have hj : Den defs reg (.n 1) (.q (.s "theta:natjoin" :: [k]).toArray) = some (.s "theta:natjoin") := eN1 _ _
  have hk2 : Den defs reg (.n 2) (.q (.s "theta:natjoin" :: [k]).toArray) = some k := eN2 _ _ _
  simp only [L.«theta:natjoin», eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2,
    Den_natjoin0 hd, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  refine (Den_apply_v hd.toDedupDefs _ _).trans ?_
  have all := Den_alpha hd _ (fun r => V.q #[row r, Sq]) _ R inner
  simp only [natjoinV, eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Den_distr_v hd.toDedupDefs, List.map_map]
  refine (congrArg (Option.bind · _) all).trans ?_
  have := Den_flatten hd.toBaseDefs (reg := reg) (R.map fun r => (S.filter fun s => veq (f r) (s.headD (.q #[]))).map (joinRow r))
  rw [List.map_map] at this
  exact this.trans (by rw [List.flatMap_def])

/-- theta:natjoin1 ⟨R, S⟩: the natural join by the first value of both. -/
theorem Den_natjoin1 (R S : List (List V)) (hR : ∀ r ∈ R, r ≠ []) (hS : ∀ s ∈ S, s ≠ []) :
    Den defs reg (.s "theta:natjoin1")
        (.q #[.q (R.map fun r => V.q r.toArray).toArray, .q (S.map fun s => V.q s.toArray).toArray]) =
      some (.q (R.flatMap fun r => (S.filter fun s => veq (r.headD (.q #[])) (s.headD (.q #[]))).map (joinRow r)).toArray) := by
  have h := Den_natjoin hd (reg := reg) (.n 1) (fun r => r.headD (.q #[])) R S (fun r hr => by
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil (hR r hr)
    exact eN1 _ _) hS
  have hN : Den defs reg (.s "theta:NatJoin") (.n 1) = some (.q (.s "theta:natjoin" :: [.n 1]).toArray) := by
    rw [Den_def defs reg hd.NatJoin]
    simp [L.«theta:NatJoin», eS hd.base, eK hd.base, eId hd.base]
  rw [hN, Option.bind_some] at h
  rw [Den_def defs reg hd.natjoin1]
  simp only [L.«theta:natjoin1», eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base, hN,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  exact (Den_apply_v hd.toDedupDefs _ _).trans h

/-- theta:proj1: the first of each row in a row of its own, each once. -/
theorem Den_proj1 (R : List (List Obj)) (hR : ∀ r ∈ R, r ≠ []) (hn : R.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:proj1") (Obj.q (R.map .q)).toV =
      some (Obj.q (dedupL (R.map fun r => .q [r.headD (.q [])]))).toV := by
  have each := Den_alpha hd (reg := reg) (.q #[.s "CONS", .n 1]) (fun r : List Obj => (Obj.q r).toV)
    (fun r => (Obj.q [r.headD (.q [])]).toV) R fun r hr => by
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil (hR r hr)
      have e1 : Den defs reg (.n 1) (Obj.q (x :: l)).toV = some x.toV := eN1 _ _
      simp only [eS hd.base, List.mapM_cons, List.mapM_nil, e1, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.map_some]
      rfl
  have := Den_dedup hd.toDedupDefs (reg := reg) (R.map fun r => .q [r.headD (.q [])]) (by simpa using hn)
  rw [rel_toV, List.map_map] at this
  rw [Den_def defs reg hd.proj1, show L.«theta:proj1» = .q #[.s "COMP", .s "theta:dedup", .q #[.s "ALPHA",
    .q #[.s "CONS", .n 1]]] from rfl]
  simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, rel_toV, List.map_map]
  exact (congrArg (Option.bind · _) each).trans (this.trans (by rw [rel_toV]))

/-- theta:stream: a sequence as pairs, each of a member and the stream of the rest, the empty sequence last. -/
def streamV (l : List V) : V := l.foldr (fun a rest => .q #[a, rest]) (.q #[])

theorem Den_stream (l : List V) : Den defs reg (.s "theta:stream") (.q l.toArray) = some (streamV l) := by
  rw [Den_def defs reg hd.stream]
  simp only [L.«theta:stream», eC hd.base, compL, Option.bind_eq_bind, Option.bind_some, Den_append_phi hd.toBaseDefs]
  refine (Den_insert defs reg hd.insert _ _).trans ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨z, zs, hz⟩ : ∃ z zs, l ++ [V.q #[]] = z :: zs := by cases l <;> exact ⟨_, _, rfl⟩
    have e1 : Den defs reg (.n 1) (.q #[a, streamV l]) = some a := eN1 _ _
    have e2 : Den defs reg (.n 2) (.q #[a, streamV l]) = some (streamV l) := eN2 _ _ _
    rw [List.cons_append, hz, insL, ← hz, ih, Option.bind_some]
    simp only [eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some]
    rfl

/-- The pairs of a sequence's members, each with every one after it. -/
def pairsL : List V → List V
  | [] => []
  | a :: l => l.map (fun b => V.q #[a, b]) ++ pairsL l

/-- theta:pairs_lt: every pair of members, the earlier first. -/
theorem Den_pairs_lt (l : List V) : Den defs reg (.s "theta:pairs_lt") (.q l.toArray) = some (.q (pairsL l).toArray) := by
  have loop : ∀ (l acc : List V), Den defs reg (form "WHILE" [.q #[.s "COMP", .s "not", .s "null", .n 1], .q #[.s "CONS",
      .q #[.s "COMP", .s "tl", .n 1], .q #[.s "COMP", .s "cat", .q #[.s "CONS", .n 2, .q #[.s "COMP", .s "distl",
        .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 1], .q #[.s "COMP", .s "tl", .n 1]]]]]]])
      (.q #[.q l.toArray, .q acc.toArray]) = some (.q #[.q #[], .q (acc ++ pairsL l).toArray]) := by
    intro l
    induction l with
    | nil =>
      intro acc
      have e1 : Den defs reg (.n 1) (.q #[.q ([] : List V).toArray, .q acc.toArray]) = some (.q ([] : List V).toArray) := eN1 _ _
      rw [eW hd.whileNone]
      simp only [eC hd.base, compL, e1, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, Option.bind_eq_bind,
        Option.bind_some, isT_tv]
      simp [pairsL]
    | cons a l ih =>
      intro acc
      have e1 : Den defs reg (.n 1) (.q #[.q (a :: l).toArray, .q acc.toArray]) = some (.q (a :: l).toArray) := eN1 _ _
      have e2 : Den defs reg (.n 2) (.q #[.q (a :: l).toArray, .q acc.toArray]) = some (.q acc.toArray) := eN2 _ _ _
      have e3 : Den defs reg (.n 1) (.q (a :: l).toArray) = some a := eN1 _ _
      rw [eW hd.whileNone]
      simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, e1, e2, e3, Den_null_v hd.toDedupDefs,
        Den_not_v hd.toDedupDefs, Den_tl_v hd.toDedupDefs, Den_distl_v hd.toDedupDefs, Den_cat_v hd.toDedupDefs,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, isT_tv, List.isEmpty_cons, Bool.not_false,
        ite_true]
      refine (ih (acc ++ l.map fun b => .q #[a, b])).trans ?_
      rw [pairsL, List.append_assoc]
  rw [Den_def defs reg hd.pairs_lt, show L.«theta:pairs_lt» = .q #[.s "COMP", .n 2, form "WHILE" [.q #[.s "COMP", .s "not",
    .s "null", .n 1], .q #[.s "CONS", .q #[.s "COMP", .s "tl", .n 1], .q #[.s "COMP", .s "cat", .q #[.s "CONS", .n 2,
      .q #[.s "COMP", .s "distl", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 1], .q #[.s "COMP", .s "tl", .n 1]]]]]]],
    .q #[.s "CONS", .s "id", .q #[.s "CONST", .q #[]]]] from rfl]
  have start : Den defs reg (.q #[.s "CONS", .s "id", .q #[.s "CONST", .q #[]]]) (.q l.toArray) =
      some (.q #[.q l.toArray, .q ([] : List V).toArray]) := by
    simp only [eS hd.base, List.mapM_cons, List.mapM_nil, eId hd.base, eK hd.base, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, Option.map_some]
  rw [eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, start, loop]
  exact eN2 _ _ _

/-! ## Rows out of rows -/

/-- What flattening a sequence, while a test does not hold of it, comes to: each step joins the sequences in it. -/
inductive Unfolds (c : List V → Bool) : List V → List V → Prop
  | done {l : List V} (h : c l = true) : Unfolds c l l
  | step {ls : List (List V)} {r : List V} (h : c (ls.map fun l => .q l.toArray) = false) (t : Unfolds c ls.flatten r) :
    Unfolds c (ls.map fun l => .q l.toArray) r

theorem Den_unfold {c : List V → Bool} {t : V} (ht : ∀ l : List V, Den defs reg t (.q l.toArray) = some (Mu.tv (c l)))
    {l r : List V} (h : Unfolds c l r) :
    Den defs reg (form "WHILE" [.q #[.s "COMP", .s "not", t], .s "theta:flatten"]) (.q l.toArray) = some (.q r.toArray) := by
  induction h with
  | done h =>
    rw [eW hd.whileNone]
    simp only [eC hd.base, compL, ht, h, Den_not_v hd.toDedupDefs, Option.bind_eq_bind, Option.bind_some, isT_tv]
    simp
  | step h _ ih =>
    rw [eW hd.whileNone]
    simp only [eC hd.base, compL, ht, h, Den_not_v hd.toDedupDefs, Option.bind_eq_bind, Option.bind_some, isT_tv,
      Den_flatten hd.toBaseDefs, Bool.not_false, ite_true, ih]

/-- A form that reads an atom as no sequence: the tests of a sequence's shape all begin so. -/
theorem Den_shape (f x : V) : Den defs reg (.q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"], f]) x =
    if isAtomV x then some (Mu.tv false) else Den defs reg f x := by
  rw [eIf hd.base, Den_atom hd.toDedupDefs, Option.bind_some, isT_tv]
  cases isAtomV x
  · rfl
  · exact eK hd.base _ _

/-- What begins with an atom. -/
def isHead : V → Bool
  | .q l => match l.toList with
    | a :: _ => isAtomV a
    | [] => false
  | _ => false

/-- A sequence of two that begins with an atom. -/
def isPair : V → Bool
  | .q l => match l.toList with
    | [a, _] => isAtomV a
    | _ => false
  | _ => false

/-- A sequence of five, an atom and what is none before the rest. -/
def isDesc : V → Bool
  | .q l => match l.toList with
    | [a, b, _, _, _] => isAtomV a && !isAtomV b
    | _ => false
  | _ => false

theorem Den_headp (x : V) : Den defs reg (.s "theta:headp") x = some (Mu.tv (isHead x)) := by
  rw [Den_def defs reg hd.headp, show L.«theta:headp» = .q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"],
    .q #[.s "COND", .s "null", .q #[.s "CONST", .s "F"], .q #[.s "COMP", .s "atom", .n 1]]] from rfl, Den_shape hd]
  cases x with
  | q l =>
    obtain ⟨l⟩ := l
    simp only [isAtomV, Bool.false_eq_true, ite_false, eIf hd.base, Den_null_v hd.toDedupDefs, Option.bind_some, isT_tv]
    cases l with
    | nil => exact eK hd.base _ _
    | cons a l =>
      have e1 : Den defs reg (.n 1) (.q (a :: l).toArray) = some a := eN1 _ _
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, eC hd.base, compL, Option.bind_eq_bind, e1,
        Option.bind_some, Den_atom hd.toDedupDefs, isHead]
  | _ => rfl

theorem Den_pairp (x : V) : Den defs reg (.s "theta:pairp") x = some (Mu.tv (isPair x)) := by
  rw [Den_def defs reg hd.pairp, show L.«theta:pairp» = .q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"],
    .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "length", .q #[.s "CONST", .n 2]]],
      .q #[.s "COMP", .s "atom", .n 1], .q #[.s "CONST", .s "F"]]] from rfl, Den_shape hd]
  cases x with
  | q l =>
    obtain ⟨l⟩ := l
    have hl : veq (.n (l.length : Int)) (.n 2) = decide (l.length = 2) := by
      rw [Bool.eq_iff_iff]
      simp only [veq, beq_iff_eq, decide_eq_true_eq]
      omega
    simp only [isAtomV, Bool.false_eq_true, ite_false, eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons,
      List.mapM_nil, eK hd.base, Den_length_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some, Den_eq_v hd.toDedupDefs, hl, isT_tv]
    match l with
    | [] => rfl
    | [a] => rfl
    | [a, b] =>
      have e1 : Den defs reg (.n 1) (.q [a, b].toArray) = some a := eN1 _ _
      simp only [List.length_cons, List.length_nil, decide_true, ite_true, e1, Option.bind_some, Den_atom hd.toDedupDefs,
        isPair]
    | a :: b :: c :: l =>
      have : decide ((a :: b :: c :: l).length = 2) = false := by simp
      rw [this]
      rfl
  | _ => rfl

theorem Den_descp (x : V) : Den defs reg (.s "theta:descp") x = some (Mu.tv (isDesc x)) := by
  rw [Den_def defs reg hd.descp, show L.«theta:descp» = .q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"],
    .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "length", .q #[.s "CONST", .n 5]]],
      .q #[.s "COMP", .s "and", .q #[.s "CONS", .q #[.s "COMP", .s "atom", .n 1], .q #[.s "COMP", .s "not",
        .q #[.s "COMP", .s "atom", .n 2]]]], .q #[.s "CONST", .s "F"]]] from rfl, Den_shape hd]
  cases x with
  | q l =>
    obtain ⟨l⟩ := l
    have hl : veq (.n (l.length : Int)) (.n 5) = decide (l.length = 5) := by
      rw [Bool.eq_iff_iff]
      simp only [veq, beq_iff_eq, decide_eq_true_eq]
      omega
    simp only [isAtomV, Bool.false_eq_true, ite_false, eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons,
      List.mapM_nil, eK hd.base, Den_length_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some, Den_eq_v hd.toDedupDefs, hl, isT_tv]
    match l with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | [_, _, _] => rfl
    | [_, _, _, _] => rfl
    | [a, b, c, d, e] =>
      have e1 : Den defs reg (.n 1) (.q [a, b, c, d, e].toArray) = some a := eN1 _ _
      have e2 : Den defs reg (.n 2) (.q [a, b, c, d, e].toArray) = some b := eN2 _ _ _
      simp only [List.length_cons, List.length_nil, decide_true, ite_true, e1, e2, Option.bind_some,
        Den_atom hd.toDedupDefs, Den_not_v hd.toDedupDefs, Option.map_some]
      exact Den_and_v hd.toDedupDefs _ _
    | a :: b :: c :: d :: e :: f :: l =>
      have : decide ((a :: b :: c :: d :: e :: f :: l).length = 5) = false := by simp
      rw [this]
      rfl
  | _ => rfl

/-- A number that is no sequence. -/
def isIntV : V → Bool
  | .n _ => true
  | _ => false

/-- A decimal as lambda/base writes it: its figures and how many of them stand after the point. -/
def isDecV : V → Bool
  | .q l => match l.toList with
    | [a, b, c] => veq a (.s "decimal") && isIntV b && isIntV c
    | _ => false
  | _ => false

theorem Den_isint (x : V) : Den defs reg (.s "value:isint") x = some (Mu.tv (isIntV x)) := by
  rw [Den_def defs reg hd.isint, show L.«value:isint» = .q #[.s "COND", .s "atom", .s "system:isnum",
    .q #[.s "CONST", .s "F"]] from rfl, eIf hd.base, Den_atom hd.toDedupDefs, Option.bind_some, isT_tv]
  cases x with
  | q l => exact eK hd.base _ _
  | n k => exact Den_isnum_n hd.toDedupDefs k
  | s t => exact Den_isnum_s hd.toDedupDefs t

theorem Den_dec_is (x : V) : Den defs reg (.s "dec:is") x = some (Mu.tv (isDecV x)) := by
  rw [Den_def defs reg hd.is_, show L.«dec:is» = .q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"],
    .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .s "length", .q #[.s "CONST", .n 3]]],
      .q #[.s "COND", .q #[.s "COMP", .s "eq", .q #[.s "CONS", .n 1, .q #[.s "CONST", .s "decimal"]]],
        .q #[.s "COND", .q #[.s "COMP", .s "value:isint", .n 2], .q #[.s "COMP", .s "value:isint", .n 3],
          .q #[.s "CONST", .s "F"]], .q #[.s "CONST", .s "F"]], .q #[.s "CONST", .s "F"]]] from rfl, Den_shape hd]
  cases x with
  | q l =>
    obtain ⟨l⟩ := l
    have hl : veq (.n (l.length : Int)) (.n 3) = decide (l.length = 3) := by
      rw [Bool.eq_iff_iff]
      simp only [veq, beq_iff_eq, decide_eq_true_eq]
      omega
    simp only [isAtomV, Bool.false_eq_true, ite_false, eIf hd.base, eC hd.base, compL, eS hd.base, List.mapM_cons,
      List.mapM_nil, eK hd.base, Den_length_v hd.toDedupDefs, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some, Den_eq_v hd.toDedupDefs, hl, isT_tv]
    match l with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | [a, b, c] =>
      have e1 : Den defs reg (.n 1) (.q [a, b, c].toArray) = some a := eN1 _ _
      have e2 : Den defs reg (.n 2) (.q [a, b, c].toArray) = some b := eN2 _ _ _
      have e3 : Den defs reg (.n 3) (.q [a, b, c].toArray) = some c := by
        rw [eN]
        have := select_list [a, b, c] 2 (by simp)
        simpa using this
      have hq : Den defs reg (.s "eq") (.q [a, .s "decimal"].toArray) = some (Mu.tv (veq a (.s "decimal"))) :=
        Den_eq_v hd.toDedupDefs _ _
      simp only [List.length_cons, List.length_nil, decide_true, ite_true, e1, e2, e3, Option.bind_some, Option.map_some,
        hq, Den_isint hd, isT_tv, isDecV]
      cases veq a (.s "decimal") <;> cases isIntV b <;> rfl
    | a :: b :: c :: d :: l =>
      have : decide ((a :: b :: c :: d :: l).length = 3) = false := by simp
      rw [this]
      rfl
  | _ => rfl

/-- What stands for one value: an atom or a decimal. -/
def isValue (x : V) : Bool := isAtomV x || isDecV x

theorem Den_is_scalar (x : V) : Den defs reg (.s "value:is_scalar") x = some (Mu.tv (isValue x)) := by
  rw [Den_def defs reg hd.is_scalar, show L.«value:is_scalar» = .q #[.s "COND", .s "atom", .q #[.s "CONST", .s "T"],
    .s "dec:is"] from rfl, eIf hd.base, Den_atom hd.toDedupDefs, Option.bind_some, isT_tv, isValue]
  cases isAtomV x
  · simpa using Den_dec_is hd x
  · exact eK hd.base _ _

/-- A row: a sequence of values, one or more. -/
def isRow : V → Bool
  | .q l => !l.toList.isEmpty && l.toList.all isValue
  | _ => false

theorem Den_all_of {g : V} {c : V → Bool} (h : ∀ x, Den defs reg g x = some (Mu.tv (c x))) (l : List V) :
    Den defs reg (.q #[.s "COMP", .s "fp:and_all", .q #[.s "ALPHA", g]]) (.q l.toArray) = some (Mu.tv (l.all c)) := by
  have each := Den_alpha hd (reg := reg) g id (fun x => Mu.tv (c x)) l fun x _ => h x
  rw [List.map_id] at each
  have all := Den_all hd (reg := reg) (l.map c)
  rw [List.map_map] at all
  rw [eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, each]
  refine all.trans ?_
  rw [List.all_map]
  rfl

theorem Den_rowp (x : V) : Den defs reg (.s "theta:rowp") x = some (Mu.tv (isRow x)) := by
  rw [Den_def defs reg hd.rowp, show L.«theta:rowp» = .q #[.s "COND", .s "atom", .q #[.s "CONST", .s "F"],
    .q #[.s "COND", .s "null", .q #[.s "CONST", .s "F"], .q #[.s "COMP", .s "fp:and_all",
      .q #[.s "ALPHA", .s "value:is_scalar"]]]] from rfl, Den_shape hd]
  cases x with
  | q l =>
    obtain ⟨l⟩ := l
    simp only [isAtomV, Bool.false_eq_true, ite_false, eIf hd.base, Den_null_v hd.toDedupDefs, Option.bind_some, isT_tv,
      eK hd.base, Den_all_of hd (Den_is_scalar hd), isRow]
    cases l <;> rfl
  | _ => rfl

/-- A test of a sequence by its first member; the empty sequence passes. -/
theorem Den_by_first {g : V} {c : V → Bool} (h : ∀ x, Den defs reg g x = some (Mu.tv (c x))) (l : List V) :
    Den defs reg (.q #[.s "COND", .s "null", .q #[.s "CONST", .s "T"], .q #[.s "COMP", g, .n 1]]) (.q l.toArray) =
      some (Mu.tv (l.head?.all c)) := by
  rw [eIf hd.base, Den_null_v hd.toDedupDefs, Option.bind_some, isT_tv]
  cases l with
  | nil => exact eK hd.base _ _
  | cons a l =>
    have e1 : Den defs reg (.n 1) (.q (a :: l).toArray) = some a := eN1 _ _
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, eC hd.base, compL, Option.bind_eq_bind, e1,
      Option.bind_some, h, List.head?_cons, Option.all_some]

theorem Den_all_headp (l : List V) : Den defs reg (.s "theta:all_headp") (.q l.toArray) = some (Mu.tv (l.all isHead)) := by
  rw [Den_def defs reg hd.all_headp]; exact Den_all_of hd (Den_headp hd) l

theorem Den_all_atomp (l : List V) : Den defs reg (.s "theta:all_atomp") (.q l.toArray) = some (Mu.tv (l.all isValue)) := by
  rw [Den_def defs reg hd.all_atomp]; exact Den_all_of hd (Den_is_scalar hd) l

theorem Den_all_descp (l : List V) :
    Den defs reg (.s "theta:all_descp") (.q l.toArray) = some (Mu.tv (l.head?.all isDesc)) := by
  rw [Den_def defs reg hd.all_descp]; exact Den_by_first hd (Den_descp hd) l

theorem Den_all_rowp (l : List V) :
    Den defs reg (.s "theta:all_rowp") (.q l.toArray) = some (Mu.tv (l.head?.all isRow)) := by
  rw [Den_def defs reg hd.all_rowp]; exact Den_by_first hd (Den_rowp hd) l

theorem Den_all_pairp (l : List V) :
    Den defs reg (.s "theta:all_pairp") (.q l.toArray) = some (Mu.tv (l.head?.all isPair)) := by
  rw [Den_def defs reg hd.all_pairp]; exact Den_by_first hd (Den_pairp hd) l

/-- **The five unfoldings**: sequences within sequences are joined until what is in them has the shape asked for. -/
theorem Den_unfolds {l r : List V} :
    (Unfolds (·.head?.all isRow) l r → Den defs reg (.s "theta:unfold_rows") (.q l.toArray) = some (.q r.toArray)) ∧
    (Unfolds (·.head?.all isPair) l r → Den defs reg (.s "theta:unfold_pairs") (.q l.toArray) = some (.q r.toArray)) ∧
    (Unfolds (·.head?.all isDesc) l r → Den defs reg (.s "theta:unfold_descs") (.q l.toArray) = some (.q r.toArray)) ∧
    (Unfolds (·.all isHead) l r → Den defs reg (.s "theta:unfold_heads") (.q l.toArray) = some (.q r.toArray)) ∧
    (Unfolds (·.all isValue) l r → Den defs reg (.s "theta:unfold_atoms") (.q l.toArray) = some (.q r.toArray)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Den_def defs reg hd.unfold_rows]; exact Den_unfold hd (Den_all_rowp hd) h
  · rw [Den_def defs reg hd.unfold_pairs]; exact Den_unfold hd (Den_all_pairp hd) h
  · rw [Den_def defs reg hd.unfold_descs]; exact Den_unfold hd (Den_all_descp hd) h
  · rw [Den_def defs reg hd.unfold_heads]; exact Den_unfold hd (Den_all_headp hd) h
  · rw [Den_def defs reg hd.unfold_atoms]; exact Den_unfold hd (Den_all_atomp hd) h

end rows

end Theta
end Core
