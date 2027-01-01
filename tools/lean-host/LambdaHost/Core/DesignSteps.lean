import LambdaHost.Core.TextTests
import LambdaHost.Core.Naturals
import LambdaHost.Core.Csdp
/-
THE STEPS OF THE DESIGN PROCEDURE (csdp), which lambda/base runs over example facts: step 4
gives each fact type the smallest sets of roles on which its examples are unique, step 5 the roles that every member of their
player's population plays, step 6 the pairs of object types whose populations lie one within the other, and step 7 tells whether
each uniqueness is long enough for its fact type to be elementary. Halpin's n-1 rule (Core.Csdp) says what follows where one is not: the
examples split.
-/
namespace Core.Steps
DEFS_OF("../../../../lambda/base", "csdp:lookup", "csdp:column", "csdp:role_sets", "csdp:picked", "csdp:unique",
  "csdp:keep_unique", "csdp:unique_sets", "csdp:narrower", "csdp:lone", "csdp:keep_smallest", "csdp:smallest",
  "csdp:s4_ft", "csdp:s4", "csdp:mandatory_pos", "csdp:keep_mandatory_pos", "csdp:s5_ft", "csdp:s5",
  "csdp:subtype_pair_p", "csdp:keep_subtype_pair", "csdp:subtype_candidates", "csdp:populated_p", "csdp:s2",
  "csdp:uc_wide_p", "csdp:ft_elementary_p", "csdp:elementary_p", "csdp:s7", "csdp:s1", "csdp:s3", "csdp:s6", "csdp");
open Mu Algebra
open Core.Decimals (run2 run3 run4 run5 run6 both three four five single const when one two third nth insL_on Den_quotient add_n sub_n mul_n div_n gt_n lt_n le_n eq_n len_n num)
open Core.Texts (TextDefs)

structure StepDefs (defs : Defs) : Prop extends TextDefs defs where
  theta : Theta.ThetaDefs defs
  lookup : defs["csdp:lookup"]? = some L.«csdp:lookup»
  column : defs["csdp:column"]? = some L.«csdp:column»
  role_sets : defs["csdp:role_sets"]? = some L.«csdp:role_sets»
  pickedS : defs["csdp:picked"]? = some L.«csdp:picked»
  unique : defs["csdp:unique"]? = some L.«csdp:unique»
  keep_unique : defs["csdp:keep_unique"]? = some L.«csdp:keep_unique»
  unique_sets : defs["csdp:unique_sets"]? = some L.«csdp:unique_sets»
  narrower : defs["csdp:narrower"]? = some L.«csdp:narrower»
  lone : defs["csdp:lone"]? = some L.«csdp:lone»
  keep_smallest : defs["csdp:keep_smallest"]? = some L.«csdp:keep_smallest»
  smallest : defs["csdp:smallest"]? = some L.«csdp:smallest»
  s4_ft : defs["csdp:s4_ft"]? = some L.«csdp:s4_ft»
  s4 : defs["csdp:s4"]? = some L.«csdp:s4»
  mandatory_pos : defs["csdp:mandatory_pos"]? = some L.«csdp:mandatory_pos»
  keep_mandatory_pos : defs["csdp:keep_mandatory_pos"]? = some L.«csdp:keep_mandatory_pos»
  s5_ft : defs["csdp:s5_ft"]? = some L.«csdp:s5_ft»
  s5 : defs["csdp:s5"]? = some L.«csdp:s5»
  subtype_pair : defs["csdp:subtype_pair_p"]? = some L.«csdp:subtype_pair_p»
  keep_subtype_pair : defs["csdp:keep_subtype_pair"]? = some L.«csdp:keep_subtype_pair»
  candidates : defs["csdp:subtype_candidates"]? = some L.«csdp:subtype_candidates»
  populated : defs["csdp:populated_p"]? = some L.«csdp:populated_p»
  s2 : defs["csdp:s2"]? = some L.«csdp:s2»
  wide : defs["csdp:uc_wide_p"]? = some L.«csdp:uc_wide_p»
  ft_elementary : defs["csdp:ft_elementary_p"]? = some L.«csdp:ft_elementary_p»
  elementary : defs["csdp:elementary_p"]? = some L.«csdp:elementary_p»
  s7 : defs["csdp:s7"]? = some L.«csdp:s7»
  s1 : defs["csdp:s1"]? = some L.«csdp:s1»
  s3 : defs["csdp:s3"]? = some L.«csdp:s3»
  s6 : defs["csdp:s6"]? = some L.«csdp:s6»
  procedure : defs["csdp"]? = some L.«csdp»

/-- A set of roles, counted from 0 here and from 1 there. -/
def roles (K : List Nat) : Obj := .q (K.map fun i => .n (1 + i))

theorem roles_inj {K K' : List Nat} (h : roles K = roles K') : K = K' := by
  simp only [roles, Obj.q.injEq] at h
  induction K generalizing K' with
  | nil => cases K' with | nil => rfl | cons => cases h
  | cons i K ih =>
    cases K' with
    | nil => cases h
    | cons j K' =>
      simp only [List.map_cons, List.cons.injEq, Obj.n.injEq] at h
      rw [ih h.2, show i = j by omega]

/-- The sets of some roles, each in their order, but the empty one. -/
def sets : List Nat → List (List Nat)
  | [] => []
  | i :: l => (sets l).map (i :: ·) ++ [i] :: sets l

theorem mem_sets {K : List Nat} : ∀ {l : List Nat}, K ∈ sets l ↔ K.Sublist l ∧ K ≠ []
  | [] => by simp [sets]
  | i :: l => by
    simp only [sets, List.mem_append, List.mem_map, List.mem_cons, mem_sets (l := l)]
    constructor
    · rintro (⟨K', ⟨h, _⟩, rfl⟩ | rfl | ⟨h, hn⟩)
      · exact ⟨h.cons_cons i, by simp⟩
      · exact ⟨(List.nil_sublist l).cons_cons i, by simp⟩
      · exact ⟨h.cons i, hn⟩
    · rintro ⟨h, hn⟩
      cases h with
      | cons _ h => exact .inr (.inr ⟨h, hn⟩)
      | @cons_cons K' _ _ h =>
        by_cases e : K' = []
        · subst e; exact .inr (.inl rfl)
        · exact .inl ⟨K', ⟨h, e⟩, rfl⟩

/-- Whether no two of the rows agree on the roles K. -/
def unique? (K : List Nat) (R : List (List String)) : Bool := (ddS (R.map (key K))).length = R.length

theorem unique?_iff {K : List Nat} {R : List (List String)} (hR : R.Nodup) : unique? K R = true ↔ InjOn (key K) R := by
  rw [unique?, decide_eq_true_eq, ← ddS_map_length (key K) R hR]

/-- Whether K' lies within K and leaves a role of it out. -/
def narrower (K K' : List Nat) : Bool := K != K' && K'.all fun i => K.contains i

/-- The smallest sets of n roles on which the rows are unique. -/
def keys (n : Nat) (R : List (List String)) : List (List Nat) :=
  let Ks := (sets (List.range n)).filter fun K => unique? K R
  Ks.filter fun K => !Ks.any (narrower K)

/-- STEP 4: a uniqueness that the examples show is a set of roles, in their order, on which no two of them agree, and within which there is no other such set. -/
theorem mem_keys {n : Nat} {R : List (List String)} (hR : R.Nodup) {K : List Nat} :
    K ∈ keys n R ↔ (K.Sublist (List.range n) ∧ K ≠ []) ∧ InjOn (key K) R ∧
      ∀ K', K'.Sublist (List.range n) → K' ≠ [] → InjOn (key K') R → (∀ i ∈ K', i ∈ K) → K' = K := by
  simp only [keys, List.mem_filter, mem_sets, unique?_iff hR, Bool.not_eq_true', List.any_eq_false, narrower, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    List.contains_iff_mem, not_and, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun K' a b c d => Classical.byContradiction fun e => h4 K' ⟨a, b, c⟩ (fun e' => e e'.symm) d⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun K' a e d => e (h4 K' a.1 a.2.1 a.2.2 d).symm⟩

/-- A sequence of what stands for some things. -/
theorem toV_map {α : Type} (f : α → Obj) (l : List α) : (Obj.q (l.map f)).toV = V.q (l.map fun a => (f a).toV).toArray := by
  rw [toV_q, List.map_map]; rfl

section
variable {defs : Defs} {reg : Reg} (hd : StepDefs defs)
include hd

theorem distl_of {α : Type} (z : V) (f : α → V) (l : List α) : Den defs reg (.s "distl") (.q #[z, .q (l.map f).toArray]) = some (.q (l.map fun a => V.q #[z, f a]).toArray) := by
  rw [Den_distl_v hd.toDedupDefs, List.map_map]; rfl

theorem distr_of {α : Type} (z : V) (f : α → V) (l : List α) : Den defs reg (.s "distr") (.q #[.q (l.map f).toArray, z]) = some (.q (l.map fun a => V.q #[f a, z]).toArray) := by
  rw [Den_distr_v hd.toDedupDefs, List.map_map]; rfl

theorem Den_role_sets (n : Nat) (hn : n < 2 ^ 62) : Den defs reg (.s "csdp:role_sets") (.n n) = some (Obj.q ((sets (List.range n)).map roles)).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.role_sets]
  have it := Den_iota hd.toDedupDefs (reg := reg) n (by omega)
  have go : ∀ l : List Nat, insL (Den defs reg) (lam% S(A("COMP"), A("cat"), S(A("CONS"), S(A("COMP"), S(A("ALPHA"), A("apndl")), A("distl")), N(2))))
      ((l.map fun i => V.n ((1 + i : Nat) : Int)) ++ [V.q #[V.q #[]]]) = some (.q ((sets l).map (fun K => (roles K).toV) ++ [V.q #[]]).toArray) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      refine (insL_on (by simp) ih).trans ?_
      have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "apndl") (fun K : List Nat => V.q #[.n ((1 + i : Nat) : Int), (roles K).toV]) (fun K => (roles (i :: K)).toV) (sets l ++ [[]])
        fun K _ => by
          rw [show (roles K).toV = V.q (K.map fun i => V.n ((1 + i : Nat) : Int)).toArray by simp [roles]]
          refine (Den_apndl_v hd.toDedupDefs _ _).trans ?_
          simp [roles]
      have di := distl_of hd (reg := reg) (.n ((1 + i : Nat) : Int)) (fun K => (roles K).toV) (sets l ++ [[]])
      have e : (sets l).map (fun K => (roles K).toV) ++ [V.q #[]] = (sets l ++ [[]]).map fun K => (roles K).toV := by simp [roles]
      rw [e]
      refine run2 hD (both hD (run2 hD di al) (two _ _ [])) ((Den_cat_v hd.toDedupDefs _ _).trans ?_)
      simp only [sets, List.map_append, List.map_cons, List.map_nil, List.map_map, List.append_assoc, List.cons_append, List.nil_append]; rfl
  refine run4 hD (both hD it (const hD _ _)) (Den_apndr' hd.toDedupDefs _ _) ((Den_insert defs reg hd.insert _ _).trans (go (List.range n))) ?_
  have tl : ∀ (l : List V) (x : V), Den defs reg (.s "tlr") (.q (l ++ [x]).toArray) = some (.q l.toArray) := fun l x => by
    cases h : l ++ [x] with
    | nil => simp at h
    | cons a m => rw [Den_tlr_v hd.toDedupDefs, ← h, List.dropLast_concat]
  rw [tl, toV_map]

omit hd in
theorem toV_roles (K : List Nat) : (roles K).toV = V.q (K.map fun i => V.n ((1 + i : Nat) : Int)).toArray := by simp [roles]

omit hd in
theorem toV_row (r : List String) : (row r).toV = V.q (r.map V.s).toArray := by simp [row]

theorem Den_picked (K : List Nat) (r : List String) (h : ∀ i ∈ K, i < r.length) :
    Den defs reg (.s "csdp:picked") (.q #[(roles K).toV, (row r).toV]) = some (row (key K r)).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.pickedS, toV_roles, toV_row, toV_row]
  have di := distr_of hd (reg := reg) (V.q (r.map V.s).toArray) (fun i => V.n ((1 + i : Nat) : Int)) K
  refine run2 hD di ((Theta.Den_each hd.toBaseDefs (reg := reg) (.s "apply") _ (fun i => V.s (r[i]?.getD "")) K fun i m => ?_).trans (by simp [key]))
  refine (Den_apply_v hd.toDedupDefs _ _).trans ?_
  have := nth (defs := defs) (reg := reg) (r.map V.s) i (by simpa using h i m)
  show Den defs reg (.n ((1 + i : Nat) : Int)) _ = _
  rw [Nat.add_comm 1 i, this]
  simp [h i m]

theorem Den_unique (K : List Nat) (R : List (List String)) (h : ∀ r ∈ R, ∀ i ∈ K, i < r.length) (hR : R.length < 2 ^ 62) :
    Den defs reg (.s "csdp:unique") (.q #[(roles K).toV, (Obj.q (R.map row)).toV]) = some (Mu.tv (unique? K R)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.unique]
  have di := distl_of hd (reg := reg) (roles K).toV (fun r => (row r).toV) R
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "csdp:picked") _ (fun r => (row (key K r)).toV) R fun r m => Den_picked hd K r (h r m)
  have dd := Den_dedup hd.toDedupDefs (reg := reg) ((R.map (key K)).map row) (by simp; omega)
  rw [dedupL_rows, toV_map, toV_map, List.map_map] at dd
  have l1 := Den_length_v hd.toDedupDefs (reg := reg) ((ddS (R.map (key K))).map fun r => (row r).toV)
  have l2 := run2 hD (two (reg := reg) (roles K).toV (Obj.q (R.map row)).toV []) (show Den defs reg (.s "length") (Obj.q (R.map row)).toV = some (.n (R.length : Int)) by
    rw [toV_map, Den_length_v hd.toDedupDefs, List.length_map])
  rw [List.length_map] at l1
  rw [toV_map] at l2 ⊢
  exact eq_n hd.toDecDefs (run4 hD di al dd l1) l2

omit hd in
/-- A form of two, and two more before it. -/
theorem after (hd : StepDefs defs) {a b c d x w y v : V} (h1 : Den defs reg d x = some w) (h2 : Den defs reg c w = some y) (h : Den defs reg (.q #[.s "COMP", a, b]) y = some v) :
    Den defs reg (.q #[.s "COMP", a, b, c, d]) x = some v := by
  have hD := hd.toDecDefs
  rw [eC hd.base] at h
  simp only [compL, Option.bind_eq_bind] at h
  change (Den defs reg b y).bind (Den defs reg a) = some v at h
  cases hb : Den defs reg b y with
  | none => rw [hb] at h; cases h
  | some z => rw [hb] at h; exact run4 hD h1 h2 hb h

/-- A filter as lambda/base writes it where the members stand beside what they are tested with: the first of each pair that passes is kept. -/
theorem Den_picks {α : Type} (g p : V) (e f : α → V) (c : α → Bool) (l : List α)
    (hg : ∀ x, Den defs reg g x = Den defs reg (.q #[.s "COND", .q #[.s "COMP", p, .n 1], .q #[.s "COMP", .s "apndl", .q #[.s "CONS", .q #[.s "COMP", .n 1, .n 1], .n 2]], .n 2]) x)
    (h : ∀ a ∈ l, Den defs reg p (e a) = some (Mu.tv (c a))) (h1 : ∀ a ∈ l, Den defs reg (.n 1) (e a) = some (f a)) :
    Den defs reg (.q #[.s "COMP", .q #[.s "INSERT", g], .s "theta:append_phi"]) (.q (l.map e).toArray) = some (.q ((l.filter c).map f).toArray) := by
  have hD := hd.toDecDefs
  have := Theta.Den_gather hd.toBaseDefs (reg := reg) g e (fun a => if c a then [f a] else []) l fun a ha kept => by
    have t := run2 hD (one (reg := reg) (e a) [V.q kept.toArray]) (h a ha)
    rw [hg]
    refine when hD _ t (fun hc => ?_) fun hc => ?_
    · rw [hc]
      exact run2 hD (both hD (run2 hD (one (reg := reg) (e a) [V.q kept.toArray]) (h1 a ha)) (two _ _ [])) (Den_apndl_v hd.toDedupDefs _ _)
    · rw [hc]; exact two _ _ []
  rw [this]
  refine congrArg (fun l => some (V.q (List.toArray l))) ?_
  clear this h h1
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; cases h : c a <;> simp [h]

theorem Den_unique_sets (n : Nat) (R : List (List String)) (hn : n < 2 ^ 62) (h : ∀ r ∈ R, r.length = n) (hR : R.length < 2 ^ 62) :
    Den defs reg (.s "csdp:unique_sets") (.q #[.n n, (Obj.q (R.map row)).toV]) = some (Obj.q (((sets (List.range n)).filter fun K => unique? K R).map roles)).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.unique_sets]
  have sz := run2 hD (one (reg := reg) (.n (n : Int)) [(Obj.q (R.map row)).toV]) (Den_role_sets hd n hn)
  have di := distr_of hd (reg := reg) (Obj.q (R.map row)).toV (fun K => (roles K).toV) (sets (List.range n))
  rw [toV_map roles] at sz
  have g := Den_picks hd (reg := reg) (.s "csdp:keep_unique") (.s "csdp:unique") (fun K => V.q #[(roles K).toV, (Obj.q (R.map row)).toV]) (fun K => (roles K).toV) (fun K => unique? K R) (sets (List.range n))
    (fun x => by rw [Den_def defs reg hd.keep_unique]; rfl)
    (fun K m => Den_unique hd K R (fun r hr i hi => by rw [h r hr]; simpa using ((mem_sets.mp m).1.subset hi)) hR) (fun K _ => one _ _)
  rw [toV_map _ ((sets _).filter _)]
  exact after hd (both hD sz (two _ _ [])) di g

omit hd in
theorem roles_beq (K K' : List Nat) : Obj.beq (roles K) (roles K') = decide (K = K') := by
  rw [Bool.eq_iff_iff, DS.beq_iff, decide_eq_true_eq]
  exact ⟨roles_inj, fun h => h ▸ rfl⟩

theorem Den_narrower (K K' : List Nat) : Den defs reg (.s "csdp:narrower") (.q #[(roles K).toV, (roles K').toV]) = some (Mu.tv (narrower K K')) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.narrower]
  have e := Den_eq hd.toBaseDefs (reg := reg) (roles K) (roles K')
  rw [toV_q, toV_tv, roles_beq] at e
  refine when hD _ e (fun h => ?_) fun h => ?_
  · rw [narrower, show K = K' from of_decide_eq_true h]
    exact (const hD (V.s "F") _).trans (by simp; rfl)
  · have s := Theta.Den_subset hd.theta (reg := reg) (K'.map fun i => .n (1 + i)) (K.map fun i => .n (1 + i))
    rw [toV_q] at s
    refine run2 hD (both hD (two _ _ []) (one _ _)) (s.trans ?_)
    have ne : K ≠ K' := of_decide_eq_false h
    rw [narrower, show (K != K') = true from bne_iff_ne.mpr ne, Bool.true_and, Theta.subB, List.all_map]
    refine congrArg (fun b => some (Mu.tv b)) (List.all_congr rfl fun i => ?_)
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_def, List.any_map, List.any_eq_true, DS.beq_iff, Obj.n.injEq, List.contains_iff_mem]
    exact ⟨fun ⟨j, m, e⟩ => by rwa [show i = j by omega], fun m => ⟨i, m, rfl⟩⟩

theorem Den_smallest (Ks : List (List Nat)) :
    Den defs reg (.s "csdp:smallest") (Obj.q (Ks.map roles)).toV = some (Obj.q ((Ks.filter fun K => !Ks.any (narrower K)).map roles)).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.smallest]
  have di := distr_of hd (reg := reg) (Obj.q (Ks.map roles)).toV (fun K => (roles K).toV) Ks
  have g := Den_picks hd (reg := reg) (.s "csdp:keep_smallest") (.s "csdp:lone") (fun K => V.q #[(roles K).toV, (Obj.q (Ks.map roles)).toV]) (fun K => (roles K).toV) (fun K => !Ks.any (narrower K)) Ks
    (fun x => by rw [Den_def defs reg hd.keep_smallest]; rfl) (fun K _ => by
      rw [Den_def defs reg hd.lone]
      have di := distl_of hd (reg := reg) (roles K).toV (fun K => (roles K).toV) Ks
      rw [← toV_map] at di
      have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "csdp:narrower") _ (fun K' => Mu.tv (narrower K K')) Ks fun K' _ => Den_narrower hd K K'
      have any := Texts.Den_ors hd.toTextDefs (reg := reg) (Ks.map (narrower K))
      rw [List.map_map, List.any_map] at any
      exact run4 hD di al any (Den_not_v hd.toDedupDefs _)) (fun K _ => one _ _)
  rw [toV_map _ (Ks.filter _)]
  refine after hd (both hD (eId hd.base _) (eId hd.base _)) ?_ g
  rw [← di, ← toV_map]

/-! ## The steps over a design -/

omit hd in
/-- A fact type as the procedure holds it: its name, its players by role, its uniquenesses and its mandatory roles as it has them so far, and its example facts. -/
structure Design where
  name : String
  players : List String
  keys : List (List Nat)
  must : List Nat
  rows : List (List String)

omit hd in
def Design.obj (d : Design) : Obj := .q [.a d.name, row d.players, .q (d.keys.map roles), roles d.must, .q (d.rows.map row)]

omit hd in
/-- Each example has a value for each role, and there are fewer of them than any machine holds. -/
structure Design.Fits (d : Design) : Prop where
  wide : ∀ r ∈ d.rows, r.length = d.players.length
  roles : d.players.length < 2 ^ 62
  rows : d.rows.length < 2 ^ 62

omit hd in
/-- An object type's name and its population. -/
def typeObj (p : String × List String) : Obj := .q [.a p.1, row p.2]

omit hd in
def state (ds : List Design) (ts : List (String × List String)) : Obj := .q [.q (ds.map Design.obj), .q (ts.map typeObj)]

omit hd in
def Design.parts (d : Design) : List V := [.s d.name, (row d.players).toV, (Obj.q (d.keys.map roles)).toV, (roles d.must).toV, (Obj.q (d.rows.map row)).toV]

omit hd in
theorem toV_design (d : Design) : d.obj.toV = V.q d.parts.toArray := by rw [Design.obj, toV_q]; rfl

omit hd in
theorem part (d : Design) (i : Nat) (h : i < 5) : Den defs reg (.n ((i + 1 : Nat) : Int)) d.obj.toV = some (d.parts[i]'h) := by
  rw [toV_design]; exact nth d.parts i h

theorem Den_keys (n : Nat) (R : List (List String)) (hn : n < 2 ^ 62) (h : ∀ r ∈ R, r.length = n) (hR : R.length < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "csdp:smallest", .s "csdp:unique_sets"]) (.q #[.n n, (Obj.q (R.map row)).toV]) = some (Obj.q ((keys n R).map roles)).toV :=
  run2 hd.toDecDefs (Den_unique_sets hd n R hn h hR) (Den_smallest hd _)

/-- Step 4 on a fact type. -/
theorem Den_s4_ft (d : Design) (h : d.Fits) : Den defs reg (.s "csdp:s4_ft") d.obj.toV = some ({ d with keys := keys d.players.length d.rows } : Design).obj.toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.s4_ft]
  have len := run2 hD (part (defs := defs) (reg := reg) d 1 (by decide)) (show Den defs reg (.s "length") (row d.players).toV = some (.n (d.players.length : Int)) by
    rw [toV_row, Den_length_v hd.toDedupDefs, List.length_map])
  have ks := run3 hD (both hD len (part d 4 (by decide))) (Den_unique_sets hd d.players.length d.rows h.roles h.wide h.rows) (Den_smallest hd _)
  rw [toV_design]
  exact five hD (part d 0 (by decide)) (part d 1 (by decide)) ks (part d 3 (by decide)) (part d 4 (by decide))

omit hd in
theorem toV_state (ds ts) : (state ds ts).toV = V.q #[V.q (ds.map fun d => d.obj.toV).toArray, V.q (ts.map fun t => (typeObj t).toV).toArray] := by
  rw [state, toV_q, List.map_cons, List.map_cons, List.map_nil, toV_map, toV_map]

omit hd in
theorem state_one (ds ts) : Den defs reg (.n 1) (state ds ts).toV = some (V.q (ds.map fun d => d.obj.toV).toArray) := by rw [toV_state]; exact one _ _

omit hd in
theorem state_two (ds ts) : Den defs reg (.n 2) (state ds ts).toV = some (V.q (ts.map fun t => (typeObj t).toV).toArray) := by rw [toV_state]; exact two _ _ []

/-- STEP 4: each fact type with the uniquenesses that its examples show (mem_keys). -/
theorem Den_s4 (ds : List Design) (ts : List (String × List String)) (h : ∀ d ∈ ds, d.Fits) :
    Den defs reg (.s "csdp:s4") (state ds ts).toV = some (state (ds.map fun d => { d with keys := keys d.players.length d.rows }) ts).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.s4, toV_state (ds.map _), List.map_map]
  exact both hD (run2 hD (state_one ds ts) (Theta.Den_each hd.toBaseDefs (reg := reg) (.s "csdp:s4_ft") _ _ ds fun d m => Den_s4_ft hd d (h d m))) (state_two ds ts)

omit hd in
/-- The values that the rows have in a role. -/
def column (i : Nat) (R : List (List String)) : List String := R.map fun r => r[i]?.getD ""

omit hd in
/-- The population of a type, the first of its name. -/
def popOf (ts : List (String × List String)) (t : String) : List String := ((ts.filter fun p => p.1 == t).head?.map (·.2)).getD []

omit hd in
/-- Whether a role's player has instances, and every one of them has a value there. -/
def must? (ts : List (String × List String)) (d : Design) (i : Nat) : Bool :=
  let pop := popOf ts (d.players[i]?.getD "")
  !pop.isEmpty && pop.all fun v => (column i d.rows).contains v

theorem Den_column (i : Nat) (R : List (List String)) (h : ∀ r ∈ R, i < r.length) :
    Den defs reg (.s "csdp:column") (.q #[.n ((1 + i : Nat) : Int), (Obj.q (R.map row)).toV]) = some (row (column i R)).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.column, toV_map]
  refine run2 hD (distl_of hd _ _ R) ((Theta.Den_each hd.toBaseDefs (reg := reg) (.s "apply") _ (fun r => V.s (r[i]?.getD "")) R fun r m => ?_).trans (by rw [toV_row, column, List.map_map]; rfl))
  refine (Den_apply_v hd.toDedupDefs _ _).trans ?_
  have := nth (defs := defs) (reg := reg) (r.map V.s) i (by simpa using h r m)
  show Den defs reg (.n ((1 + i : Nat) : Int)) _ = _
  rw [Nat.add_comm 1 i, toV_row, this]
  simp [h r m]

theorem Den_lookup (t : String) (ts : List (String × List String)) (h : t ∈ ts.map (·.1)) :
    Den defs reg (.s "csdp:lookup") (.q #[.s t, (Obj.q (ts.map typeObj)).toV]) = some (row (popOf ts t)).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.lookup]
  have m := Theta.Den_matches hd.theta (reg := reg) (.a t) (ts.map fun p => [Obj.a p.1, row p.2]) fun r m => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp m; simp
  have e : ((ts.map fun p => [Obj.a p.1, row p.2]).filter fun r => Obj.beq (.a t) (r.headD (.q []))) = (ts.filter fun p => p.1 == t).map fun p => [Obj.a p.1, row p.2] := by
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun p _ => ?_)
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_def, List.headD_cons, DS.beq_iff, Obj.a.injEq, beq_iff_eq]
    exact eq_comm
  rw [e, List.map_map, List.map_map, toV_q, toV_map] at m
  obtain ⟨p, mp, hp⟩ := List.mem_map.mp h
  have ne : (ts.filter fun p => p.1 == t) ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨mp, by simpa using hp⟩)
  cases hf : ts.filter fun p => p.1 == t with
  | nil => exact absurd hf ne
  | cons q l =>
    rw [hf] at m
    have pq : popOf ts t = q.2 := by rw [popOf, hf]; rfl
    rw [pq]
    refine run2 hD m ?_
    exact run2 hD (one _ _) ((congrArg (Den defs reg (.n 2)) (show (Obj.q [Obj.a q.1, row q.2]).toV = V.q #[.s q.1, (row q.2).toV] by rw [toV_q]; rfl)).trans (two _ _ []))

theorem Den_mandatory (d : Design) (ts : List (String × List String)) (h : d.Fits) (ht : ∀ p ∈ d.players, p ∈ ts.map (·.1)) (i : Nat) (hi : i < d.players.length) :
    Den defs reg (.s "csdp:mandatory_pos") (.q #[.n ((1 + i : Nat) : Int), .q #[d.obj.toV, (Obj.q (ts.map typeObj)).toV]]) = some (Mu.tv (must? ts d i)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.mandatory_pos]
  have s2 := two (defs := defs) (reg := reg) (.n ((1 + i : Nat) : Int)) (.q #[d.obj.toV, (Obj.q (ts.map typeObj)).toV]) []
  have ft := run2 hD s2 (one _ _)
  have at_ := nth (defs := defs) (reg := reg) (d.players.map V.s) i (by simpa using hi)
  have pe : Den defs reg (.n ((1 + i : Nat) : Int)) (row d.players).toV = some (V.s (d.players[i]?.getD "")) := by
    rw [Nat.add_comm 1 i, toV_row, at_]; simp [hi]
  have pl := run2 hD (both hD (one (reg := reg) (.n ((1 + i : Nat) : Int)) _) (run2 hD ft (part d 1 (by decide)))) ((Den_apply_v hd.toDedupDefs _ _).trans pe)
  have pop := run2 hD (both hD pl (run2 hD s2 (two _ _ []))) (Den_lookup hd _ ts (ht _ (by simp [hi])))
  have col := run2 hD (both hD (one (reg := reg) (.n ((1 + i : Nat) : Int)) _) (run2 hD ft (part d 4 (by decide)))) (Den_column hd i d.rows fun r m => by rw [h.wide r m]; exact hi)
  have sm := Theta.Den_setminus hd.theta (reg := reg) ((popOf ts (d.players[i]?.getD "")).map .a) ((column i d.rows).map .a) (by simp [column]; exact h.rows)
  rw [toV_q] at sm
  have nul := Den_null_v hd.toDedupDefs (reg := reg) ((Theta.lessL ((popOf ts (d.players[i]?.getD "")).map .a) ((column i d.rows).map .a)).map Obj.toV)
  rw [← toV_q] at nul
  have none_ := Den_null_v hd.toDedupDefs (reg := reg) ((popOf ts (d.players[i]?.getD "")).map V.s)
  rw [← toV_row, List.isEmpty_map] at none_
  refine run2 hD (both hD pop col) (when hD _ (run2 hD (one _ _) none_) (fun c => ?_) fun c => run2 hD sm (nul.trans ?_))
  · rw [must?, c]; exact const hD _ _
  refine congrArg (fun b => some (Mu.tv b)) ?_
  have c' : (popOf ts (d.players[i]?.getD "")).isEmpty = false := c
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.map_eq_nil_iff, Theta.lessL, List.filter_eq_nil_iff, must?, c', Bool.not_false, Bool.true_and, List.all_eq_true]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, DS.beq_iff, List.contains_iff_mem]
  exact forall₂_congr fun v _ => ⟨fun ⟨_, ⟨w, m, e⟩, e'⟩ => by subst e; simp at e'; exact e' ▸ m, fun m => ⟨_, ⟨v, m, rfl⟩, rfl⟩⟩

omit hd in
/-- A fact type with the roles that are mandatory in the examples. -/
def Design.withMust (ts : List (String × List String)) (d : Design) : Design := { d with must := (List.range d.players.length).filter (must? ts d) }

omit hd in
/-- STEP 5: a role is mandatory in the examples where its player has instances and every one of them plays it. -/
theorem mem_must {ts : List (String × List String)} {d : Design} {i : Nat} :
    i ∈ (d.withMust ts).must ↔ i < d.players.length ∧ popOf ts (d.players[i]?.getD "") ≠ [] ∧ ∀ v ∈ popOf ts (d.players[i]?.getD ""), ∃ r ∈ d.rows, r[i]?.getD "" = v := by
  simp [Design.withMust, must?, column]

omit hd in
/-- A form of two, and one more before it. -/
theorem after1 (hd : StepDefs defs) {a b d x y v : V} (h1 : Den defs reg d x = some y) (h : Den defs reg (.q #[.s "COMP", a, b]) y = some v) :
    Den defs reg (.q #[.s "COMP", a, b, d]) x = some v := by
  have hD := hd.toDecDefs
  rw [eC hd.base] at h
  simp only [compL, Option.bind_eq_bind] at h
  change (Den defs reg b y).bind (Den defs reg a) = some v at h
  cases hb : Den defs reg b y with
  | none => rw [hb] at h; cases h
  | some z => rw [hb] at h; exact run3 hD h1 hb h

theorem Den_s5_ft (d : Design) (ts : List (String × List String)) (h : d.Fits) (ht : ∀ p ∈ d.players, p ∈ ts.map (·.1)) :
    Den defs reg (.s "csdp:s5_ft") (.q #[d.obj.toV, (Obj.q (ts.map typeObj)).toV]) = some (d.withMust ts).obj.toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.s5_ft]
  have s1 := one (defs := defs) (reg := reg) d.obj.toV [(Obj.q (ts.map typeObj)).toV]
  have len := run2 hD (run2 hD s1 (part d 1 (by decide))) (show Den defs reg (.s "length") (row d.players).toV = some (.n (d.players.length : Int)) by
    rw [toV_row, Den_length_v hd.toDedupDefs, List.length_map])
  have it := run2 hD len (Den_iota hd.toDedupDefs d.players.length (by have := h.roles; omega))
  have di := distr_of hd (reg := reg) (.q #[d.obj.toV, (Obj.q (ts.map typeObj)).toV]) (fun i => V.n ((1 + i : Nat) : Int)) (List.range d.players.length)
  have g := Den_picks hd (reg := reg) (.s "csdp:keep_mandatory_pos") (.s "csdp:mandatory_pos") (fun i : Nat => V.q #[.n ((1 + i : Nat) : Int), .q #[d.obj.toV, (Obj.q (ts.map typeObj)).toV]])
    (fun i => V.n ((1 + i : Nat) : Int)) (must? ts d) (List.range d.players.length)
    (fun x => by rw [Den_def defs reg hd.keep_mandatory_pos]; rfl) (fun i m => Den_mandatory hd d ts h ht i (List.mem_range.mp m)) (fun i _ => one _ _)
  have ms := after1 hd (run2 hD (both hD it (eId hd.base _)) di) g
  rw [toV_design (d.withMust ts)]
  refine five hD (run2 hD s1 (part d 0 (by decide))) (run2 hD s1 (part d 1 (by decide))) (run2 hD s1 (part d 2 (by decide))) (ms.trans ?_) (run2 hD s1 (part d 4 (by decide)))
  rw [← toV_roles]; rfl

/-- STEP 5: each fact type with the roles that its examples show mandatory (mem_must). -/
theorem Den_s5 (ds : List Design) (ts : List (String × List String)) (h : ∀ d ∈ ds, d.Fits) (ht : ∀ d ∈ ds, ∀ p ∈ d.players, p ∈ ts.map (·.1)) :
    Den defs reg (.s "csdp:s5") (state ds ts).toV = some (state (ds.map (Design.withMust ts)) ts).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.s5, toV_state (ds.map _), List.map_map]
  have s2 := state_two (defs := defs) (reg := reg) ds ts
  have di := distr_of hd (reg := reg) (.q (ts.map fun t => (typeObj t).toV).toArray) (fun d => d.obj.toV) ds
  exact both hD (run2 hD (run2 hD (both hD (state_one ds ts) s2) di) (Theta.Den_each hd.toBaseDefs (reg := reg) (.s "csdp:s5_ft") _ _ ds fun d m => by
    rw [← toV_map]; exact Den_s5_ft hd d ts (h d m) (ht d m))) s2

omit hd in
/-- Whether a type's population lies within that of another. -/
def within? (p q : String × List String) : Bool := p.1 != q.1 && p.2.all fun v => q.2.contains v

omit hd in
/-- STEP 6: the pairs of types of which the one may be a subtype of the other, its population lying within the other's. -/
def candidates (ts : List (String × List String)) : List (String × String) :=
  ((ts.flatMap fun p => ts.map fun q => (p, q)).filter fun pq => within? pq.1 pq.2).map fun pq => (pq.1.1, pq.2.1)

omit hd in
theorem mem_candidates {ts : List (String × List String)} {a b : String} :
    (a, b) ∈ candidates ts ↔ a ≠ b ∧ ∃ P Q, (a, P) ∈ ts ∧ (b, Q) ∈ ts ∧ ∀ v ∈ P, v ∈ Q := by
  simp only [candidates, List.mem_map, List.mem_filter, List.mem_flatMap, within?, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.contains_iff_mem, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a', P, b', Q, ⟨⟨_, _, m, _, _, m', ⟨rfl, rfl⟩, rfl, rfl⟩, ne, h⟩, rfl, rfl⟩
    exact ⟨ne, _, _, m, m', h⟩
  · rintro ⟨ne, P, Q, m, m', h⟩
    exact ⟨a, P, b, Q, ⟨⟨a, P, m, b, Q, m', ⟨rfl, rfl⟩, rfl, rfl⟩, ne, h⟩, rfl, rfl⟩

omit hd in
theorem toV_type (p : String × List String) : (typeObj p).toV = V.q #[.s p.1, (row p.2).toV] := by rw [typeObj, toV_q]; rfl

theorem Den_within (p q : String × List String) (hq : q.2.length < 2 ^ 62) :
    Den defs reg (.s "csdp:subtype_pair_p") (.q #[(typeObj p).toV, (typeObj q).toV]) = some (Mu.tv (within? p q)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.subtype_pair, toV_type, toV_type]
  have a := one (defs := defs) (reg := reg) (.q #[.s p.1, (row p.2).toV]) [.q #[.s q.1, (row q.2).toV]]
  have b := two (defs := defs) (reg := reg) (.q #[.s p.1, (row p.2).toV]) (.q #[.s q.1, (row q.2).toV]) []
  have e := run2 hD (both hD (run2 hD a (one _ [_])) (run2 hD b (one _ [_]))) (Den_eq hd.toBaseDefs (reg := reg) (.a p.1) (.a q.1))
  have sm := Theta.Den_setminus hd.theta (reg := reg) (p.2.map .a) (q.2.map .a) (by simpa using hq)
  rw [toV_q] at sm
  have nul := Den_null_v hd.toDedupDefs (reg := reg) ((Theta.lessL (p.2.map .a) (q.2.map .a)).map Obj.toV)
  rw [← toV_q] at nul
  have n := run2 hD (run2 hD (both hD (run2 hD a (two _ _ [])) (run2 hD b (two _ _ []))) sm) nul
  rw [toV_tv] at e
  refine run2 hD (both hD (run2 hD e (Den_not_v hd.toDedupDefs _)) n) ((Den_and_v hd.toDedupDefs _ _).trans ?_)
  refine congrArg (fun b => some (Mu.tv b)) ?_
  rw [Bool.eq_iff_iff, within?, Bool.and_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, Theta.lessL, List.filter_eq_nil_iff, List.all_eq_true]
  refine and_congr ?_ ?_
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, DS.beq_iff, bne_iff_ne]; simp
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, DS.beq_iff, List.contains_iff_mem]
    exact forall₂_congr fun v _ => ⟨fun ⟨_, ⟨w, m, e⟩, e'⟩ => by subst e; simp at e'; exact e' ▸ m, fun m => ⟨_, ⟨v, m, rfl⟩, rfl⟩⟩

theorem Den_candidates (ts : List (String × List String)) (h : ∀ p ∈ ts, p.2.length < 2 ^ 62) :
    Den defs reg (.s "csdp:subtype_candidates") (Obj.q (ts.map typeObj)).toV = some (Obj.q ((candidates ts).map fun ab => .q [.a ab.1, .a ab.2])).toV := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.candidates]
  have di := distr_of hd (reg := reg) (Obj.q (ts.map typeObj)).toV (fun p => (typeObj p).toV) ts
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "distl") (fun p => V.q #[(typeObj p).toV, (Obj.q (ts.map typeObj)).toV]) (fun p => V.q (ts.map fun q => V.q #[(typeObj p).toV, (typeObj q).toV]).toArray) ts fun p _ => by
    rw [toV_map]; exact distl_of hd _ _ ts
  have fl := Den_flatten hd.toBaseDefs (reg := reg) (ts.map fun p => ts.map fun q => V.q #[(typeObj p).toV, (typeObj q).toV])
  rw [List.map_map, show (ts.map fun p => ts.map fun q => V.q #[(typeObj p).toV, (typeObj q).toV]).flatten =
    (ts.flatMap fun p => ts.map fun q => (p, q)).map fun pq => V.q #[(typeObj pq.1).toV, (typeObj pq.2).toV] by
      rw [List.map_flatMap, List.flatMap_def]; simp [Function.comp_def]] at fl
  have g := Theta.Den_gather hd.toBaseDefs (reg := reg) (.s "csdp:keep_subtype_pair") (fun pq : (String × List String) × (String × List String) => V.q #[(typeObj pq.1).toV, (typeObj pq.2).toV])
    (fun pq => if within? pq.1 pq.2 then [V.q #[.s pq.1.1, .s pq.2.1]] else []) (ts.flatMap fun p => ts.map fun q => (p, q)) fun pq m kept => by
      obtain ⟨p, q⟩ := pq
      have mq : q ∈ ts := by simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at m; obtain ⟨_, _, _, h, _, rfl⟩ := m; exact h
      rw [Den_def defs reg hd.keep_subtype_pair]
      have s1 := one (defs := defs) (reg := reg) (.q #[(typeObj p).toV, (typeObj q).toV]) [.q kept.toArray]
      refine when hD _ (run2 hD s1 (Den_within hd p q (h q mq))) (fun hc => ?_) fun hc => ?_
      · simp only [hc, ite_true]
        have a : Den defs reg (.n 1) (typeObj p).toV = some (.s p.1) := by rw [toV_type]; exact one _ _
        have b : Den defs reg (.n 1) (typeObj q).toV = some (.s q.1) := by rw [toV_type]; exact one _ _
        exact run2 hD (both hD (both hD (run2 hD (run2 hD s1 (one _ _)) a) (run2 hD (run2 hD s1 (two _ _ [])) b)) (two _ _ [])) (Den_apndl_v hd.toDedupDefs _ _)
      · simp only [hc, Bool.false_eq_true, ite_false]; exact two _ _ []
  refine after1 hd (run3 hD (run2 hD (both hD (eId hd.base _) (eId hd.base _)) ((congrArg (fun z => Den defs reg (.s "distr") (.q #[z, (Obj.q (ts.map typeObj)).toV])) (toV_map typeObj ts)).trans di)) al fl) (g.trans ?_)
  rw [toV_map]
  refine congrArg (fun l => some (V.q (List.toArray l))) ?_
  rw [candidates, List.map_map]
  generalize (ts.flatMap fun p => ts.map fun q => (p, q)) = L
  induction L with
  | nil => rfl
  | cons pq L ih => rw [List.flatMap_cons, ih]; cases h : within? pq.1 pq.2 <;> simp [h]

/-! ## The checks of steps 2 and 7 -/

omit hd in
/-- STEP 2's check: every fact type has an example. -/
def populated (ds : List Design) : Bool := ds.all fun d => !d.rows.isEmpty

omit hd in
/-- STEP 7's check: every uniqueness spans all roles of its fact type but one, or all. -/
def elementary (ds : List Design) : Bool := ds.all fun d => d.keys.all fun K => decide (d.players.length ≤ K.length + 1)

theorem Den_populated (ds : List Design) (ts : List (String × List String)) : Den defs reg (.s "csdp:populated_p") (state ds ts).toV = some (Mu.tv (populated ds)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.populated]
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.q #[.s "COMP", .s "not", .s "null", .n 5]) (fun d : Design => d.obj.toV) (fun d => Mu.tv (!d.rows.isEmpty)) ds fun d _ => by
    have n := Den_null_v hd.toDedupDefs (reg := reg) ((d.rows.map row).map Obj.toV)
    rw [← toV_q, List.isEmpty_map, List.isEmpty_map] at n
    exact run3 hD (part d 4 (by decide)) n (Den_not_v hd.toDedupDefs _)
  have a := Theta.Den_all hd.theta (reg := reg) (ds.map fun d => !d.rows.isEmpty)
  rw [List.map_map, List.all_map] at a
  exact run3 hD (state_one ds ts) al a

theorem Den_s2 (ds : List Design) (ts : List (String × List String)) :
    Den defs reg (.s "csdp:s2") (state ds ts).toV = some (if populated ds then (state ds ts).toV else .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.s2]
  refine when hD _ (Den_populated hd ds ts) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left h]; exact eId hd.base _
  · rw [h]; exact const hD _ _

theorem Den_wide (n : Nat) (K : List Nat) (hK : K.length < 2 ^ 62) :
    Den defs reg (.s "csdp:uc_wide_p") (.q #[.n n, (roles K).toV]) = some (Mu.tv (decide (n ≤ K.length + 1))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.wide]
  have len := run2 hD (two (reg := reg) (.n (n : Int)) (roles K).toV []) (show Den defs reg (.s "length") (roles K).toV = some (.n (K.length : Int)) by
    rw [toV_roles, Den_length_v hd.toDedupDefs, List.length_map])
  have s := run2 hD (both hD len (const hD (.n 1) _)) (Den_plus hd.toDedupDefs (reg := reg) (K.length : Int) 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  refine run2 hD (both hD s (one _ _)) ((Den_ge_n hd.toDedupDefs _ _).trans ?_)
  refine congrArg (fun b => some (Mu.tv b)) ?_
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

theorem Den_elementary (ds : List Design) (ts : List (String × List String)) (h : ∀ d ∈ ds, ∀ K ∈ d.keys, K.length < 2 ^ 62) :
    Den defs reg (.s "csdp:elementary_p") (state ds ts).toV = some (Mu.tv (elementary ds)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.elementary]
  have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "csdp:ft_elementary_p") (fun d : Design => d.obj.toV) (fun d => Mu.tv (d.keys.all fun K => decide (d.players.length ≤ K.length + 1))) ds fun d m => by
    rw [Den_def defs reg hd.ft_elementary]
    have len := run2 hD (part (defs := defs) (reg := reg) d 1 (by decide)) (show Den defs reg (.s "length") (row d.players).toV = some (.n (d.players.length : Int)) by
      rw [toV_row, Den_length_v hd.toDedupDefs, List.length_map])
    have ks : Den defs reg (.n 3) d.obj.toV = some (V.q (d.keys.map fun K => (roles K).toV).toArray) := (part d 2 (by decide)).trans (congrArg some (toV_map roles d.keys))
    have al := Theta.Den_each hd.toBaseDefs (reg := reg) (.s "csdp:uc_wide_p") _ (fun K => Mu.tv (decide (d.players.length ≤ K.length + 1))) d.keys fun K k => Den_wide hd d.players.length K (h d m K k)
    have a := Theta.Den_all hd.theta (reg := reg) (d.keys.map fun K => decide (d.players.length ≤ K.length + 1))
    rw [List.map_map, List.all_map] at a
    exact run4 hD (both hD len ks) (distl_of hd _ _ d.keys) al a
  have a := Theta.Den_all hd.theta (reg := reg) (ds.map fun d => d.keys.all fun K => decide (d.players.length ≤ K.length + 1))
  rw [List.map_map, List.all_map] at a
  exact run3 hD (state_one ds ts) al a

theorem Den_s7 (ds : List Design) (ts : List (String × List String)) (h : ∀ d ∈ ds, ∀ K ∈ d.keys, K.length < 2 ^ 62) :
    Den defs reg (.s "csdp:s7") (state ds ts).toV = some (if elementary ds then (state ds ts).toV else .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.s7]
  refine when hD _ (Den_elementary hd ds ts h) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left h]; exact eId hd.base _
  · rw [h]; exact const hD _ _

omit hd in
/-- HALPIN'S n-1 RULE, as steps 4 and 7 apply it: where a uniqueness that the examples show leaves out two roles or more, the examples are the join of two projections, neither of every role. The
fact type is not elementary, and step 7 refuses the design. -/
theorem splits {d : Design} (h : d.Fits) (hR : d.rows.Nodup) {K : List Nat} (hK : K ∈ keys d.players.length d.rows) (hs : K.length + 1 < d.players.length) :
    ∃ A B : List Nat, (∃ j < d.players.length, j ∉ A) ∧ (∃ i < d.players.length, i ∉ B) ∧ Core.SplitsOn d.players.length d.rows A B := by
  obtain ⟨⟨sl, _⟩, inj, _⟩ := (mem_keys hR).mp hK
  have inr : ∀ i ∈ K, i < d.players.length := fun i m => by simpa using sl.subset m
  have short : Core.shortKey d.players.length K = true := by
    unfold Core.shortKey
    rw [decide_eq_true_eq]
    have e : ((List.range d.players.length).filter fun i => K.contains i).length ≤ K.length :=
      List.Nodup.length_le_of_subset (List.nodup_range.filter _) fun i m => by simpa using (List.mem_filter.mp m).2
    have sum := List.length_eq_countP_add_countP (l := List.range d.players.length) fun i => K.contains i
    rw [List.length_range, List.countP_eq_length_filter, List.countP_eq_length_filter] at sum
    have same : ((List.range d.players.length).filter fun a => decide ¬(K.contains a = true)) = (List.range d.players.length).filter fun i => !K.contains i :=
      List.filter_congr fun a _ => by cases K.contains a <;> rfl
    rw [same] at sum
    omega
  obtain ⟨A, B, hA, hB, f⟩ := Core.n_minus_one inr short
  refine ⟨A, B, hA, hB, f d.rows h.wide fun x hx y hy a => inj x hx y hy ?_⟩
  simp only [key, List.map_inj_left]
  exact fun i m => by rw [a i m]

/-! ## The whole of it -/

/-- STEP 6 asks which of the candidates are subtypes, with the design so far. -/
theorem Den_s6 (ds : List Design) (ts : List (String × List String)) (h : ∀ p ∈ ts, p.2.length < 2 ^ 62) :
    Den defs reg (.s "csdp:s6") (state ds ts).toV =
      Den defs reg (.s "csdp:accept_judgment") (.q #[(Obj.q ((candidates ts).map fun ab => .q [.a ab.1, .a ab.2])).toV, (state ds ts).toV]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.s6]
  have c := run2 hD (state_two (defs := defs) (reg := reg) ds ts) ((congrArg _ (toV_map typeObj ts).symm).trans (Den_candidates hd ts h))
  rw [show L.«csdp:s6» = .q #[.s "COMP", .s "apply", .q #[.s "CONS", .q #[.s "CONST", .s "csdp:accept_judgment"], .q #[.s "CONS", .q #[.s "COMP", .s "csdp:subtype_candidates", .n 2], .s "id"]]] from rfl, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  refine (congrArg (Option.bind · _) (both hD (const hD (.s "csdp:accept_judgment") _) (both hD c (eId hd.base _)))).trans ?_
  exact Den_apply_v hd.toDedupDefs _ _

/-- A step that asks a judgement alone. -/
theorem Den_asked {n f : String} (h : defs[n]? = some (.q #[.s "COMP", .s "apply", .q #[.s "CONS", .q #[.s "CONST", .s f], .s "id"]])) (x : V) :
    Den defs reg (.s n) x = Den defs reg (.s f) x := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg h, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  refine (congrArg (Option.bind · _) (both hD (const hD (.s f) _) (eId hd.base _))).trans ?_
  exact Den_apply_v hd.toDedupDefs _ _

/-- **THE PROCEDURE**: the facts that step 1's judgement states, each fact type with an example; the types and roles as step 3's judgement combines them; the uniquenesses
and the mandatory roles that the examples show; and the subtypes that step 6's judgement accepts of the candidates. The design that comes of it is answered where it is elementary. -/
theorem Den_procedure (x : V) {ds ds' ds'' : List Design} {ts ts' ts'' : List (String × List String)}
    (stated : Den defs reg (.s "csdp:elementarize") x = some (state ds ts).toV) (shown : populated ds = true)
    (combined : Den defs reg (.s "csdp:combine_judgment") (state ds ts).toV = some (state ds' ts').toV)
    (fits : ∀ d ∈ ds', d.Fits) (played : ∀ d ∈ ds', ∀ p ∈ d.players, p ∈ ts'.map (·.1)) (few : ∀ p ∈ ts', p.2.length < 2 ^ 62)
    (accepted : Den defs reg (.s "csdp:accept_judgment") (.q #[(Obj.q ((candidates ts').map fun ab => .q [.a ab.1, .a ab.2])).toV,
      (state (ds'.map fun d => Design.withMust ts' { d with keys := keys d.players.length d.rows }) ts').toV]) = some (state ds'' ts'').toV)
    (short : ∀ d ∈ ds'', ∀ K ∈ d.keys, K.length < 2 ^ 62) :
    Den defs reg (.s "csdp") x = some (if elementary ds'' then (state ds'' ts'').toV else .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.procedure]
  have h2 := Den_s2 hd (reg := reg) ds ts
  rw [ite_eq_left shown] at h2
  have h4 := Den_s4 hd (reg := reg) ds' ts' fits
  have h5 := Den_s5 hd (reg := reg) (ds'.map fun d => { d with keys := keys d.players.length d.rows }) ts'
    (fun d m => by obtain ⟨e, me, rfl⟩ := List.mem_map.mp m; exact ⟨(fits e me).wide, (fits e me).roles, (fits e me).rows⟩)
    (fun d m => by obtain ⟨e, me, rfl⟩ := List.mem_map.mp m; exact played e me)
  rw [List.map_map] at h5
  exact Decimals.run7 hD ((Den_asked hd hd.s1 x).trans stated) h2 ((Den_asked hd hd.s3 _).trans combined) h4 h5 ((Den_s6 hd _ ts' few).trans accepted) (Den_s7 hd ds'' ts'' short)

end
end Core.Steps
