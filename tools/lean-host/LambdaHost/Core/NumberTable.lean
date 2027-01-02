import LambdaHost.Core.NumberValues
import LambdaHost.Core.NumberPowers
import LambdaHost.Core.Aggregate
/-
WHAT THE PROOFS ABOUT NUMBERS ASSUME, LAMBDA/BASE HAS. Each of them names the definitions that it rests on; here they are looked
up in lambda/base as it is written: those that the core's table holds (OnBase.decDefs, .mulDefs, .divDefs, .floorDefs, .numDefs,
.sqrtDefs, .powerDefs), and with them the others (numberTable_read). And so a rule's sum is what its numbers add up to (sum_exact), and its average the
nearest to theirs (average_near).
-/
namespace Core
open Mu Algebra Theta

section base
variable {defs : Defs} (h : OnBase defs)
include h

omit h in
set_option maxRecDepth 8000 in
private theorem dec1 :
    coreTable["dec:ten_pow"]? = some L.«dec:ten_pow» ∧
    coreTable["dec:mod10"]? = some L.«dec:mod10» ∧
    coreTable["dec:abs"]? = some L.«dec:abs» ∧
    coreTable["dec:mk"]? = some L.«dec:mk» ∧
    coreTable["dec:mod"]? = some L.«dec:mod» ∧
    coreTable["dec:half"]? = some L.«dec:half» ∧
    coreTable["dec:up"]? = some L.«dec:up» ∧
    coreTable["dec:half2"]? = some L.«dec:half2» ∧
    coreTable["dec:digits"]? = some L.«dec:digits» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

omit h in
set_option maxRecDepth 8000 in
private theorem dec2 :
    coreTable["system:numtext"]? = some L.«system:numtext» ∧
    coreTable["dec:r14"]? = some L.«dec:r14» ∧
    coreTable["dec:r14b"]? = some L.«dec:r14b» ∧
    coreTable["dec:op14"]? = some L.«dec:op14» ∧
    coreTable["dec:op14b"]? = some L.«dec:op14b» ∧
    coreTable["dec:min"]? = some L.«dec:min» ∧
    coreTable["dec:scale14"]? = some L.«dec:scale14» ∧
    coreTable["dec:at"]? = some L.«dec:at» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

omit h in
set_option maxRecDepth 8000 in
private theorem dec3 :
    coreTable["dec:align14"]? = some L.«dec:align14» ∧
    coreTable["dec:is"]? = some L.«dec:is» ∧
    coreTable["value:isint"]? = some L.«value:isint» ∧
    coreTable["dec:of"]? = some L.«dec:of» ∧
    coreTable["dec:of14"]? = some L.«dec:of14» ∧
    coreTable["dec:add"]? = some L.«dec:add» ∧
    coreTable["dec:sub"]? = some L.«dec:sub» ∧
    coreTable["dec:sum"]? = some L.«dec:sum» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

theorem OnBase.decDefs : Decimals.DecDefs defs :=
  { toDedupDefs := h.dedupDefs,
    ten_pow := ext_some h dec1.1, mod10 := ext_some h dec1.2.1, abs := ext_some h dec1.2.2.1, made := ext_some h dec1.2.2.2.1,
    mod := ext_some h dec1.2.2.2.2.1, half := ext_some h dec1.2.2.2.2.2.1, up := ext_some h dec1.2.2.2.2.2.2.1, half2 := ext_some h dec1.2.2.2.2.2.2.2.1,
    digits := ext_some h dec1.2.2.2.2.2.2.2.2, numtext := ext_some h dec2.1, r14 := ext_some h dec2.2.1, r14b := ext_some h dec2.2.2.1,
    op14 := ext_some h dec2.2.2.2.1, op14b := ext_some h dec2.2.2.2.2.1, least := ext_some h dec2.2.2.2.2.2.1, scale14 := ext_some h dec2.2.2.2.2.2.2.1,
    scaled := ext_some h dec2.2.2.2.2.2.2.2, align14 := ext_some h dec3.1, isDec := ext_some h dec3.2.1, isInt := ext_some h dec3.2.2.1,
    dec := ext_some h dec3.2.2.2.1, of14 := ext_some h dec3.2.2.2.2.1, add := ext_some h dec3.2.2.2.2.2.1, sub := ext_some h dec3.2.2.2.2.2.2.1,
    sum := ext_some h dec3.2.2.2.2.2.2.2 }

set_option maxRecDepth 8000 in
theorem OnBase.mulDefs : Decimals.MulDefs defs :=
  { toDecDefs := h.decDefs,
    parts := ext_some h (by core_get), halves := ext_some h (by core_get), limbs := ext_some h (by core_get),
    top := ext_some h (by core_get), top2 := ext_some h (by core_get), sign := ext_some h (by core_get),
    mul := ext_some h (by core_get) }

set_option maxRecDepth 8000 in
theorem OnBase.divDefs : Decimals.DivDefs defs :=
  { toDecDefs := h.decDefs,
    fdigits := ext_some h (by core_get), div_start := ext_some h (by core_get), div_loop := ext_some h (by core_get),
    div_quot := ext_some h (by core_get), div_digits := ext_some h (by core_get), div_round := ext_some h (by core_get),
    div_sign := ext_some h (by core_get), quot := ext_some h (by core_get) }

set_option maxRecDepth 8000 in
theorem OnBase.floorDefs : Decimals.FloorDefs defs :=
  { toDecDefs := h.decDefs, floor := ext_some h (by core_get), floor2 := ext_some h (by core_get), ge' := ext_some h (by core_get) }

omit h in
set_option maxRecDepth 8000 in
private theorem held1 :
    coreTable["fp:and_all"]? = some L.«fp:and_all» ∧
    coreTable["read:kind_dval"]? = some L.«read:kind_dval» ∧
    coreTable["read:kind_int"]? = some L.«read:kind_int» ∧
    coreTable["read:kind_neg"]? = some L.«read:kind_neg» ∧
    coreTable["read:kind_number"]? = some L.«read:kind_number» ∧
    coreTable["read:kind_signed"]? = some L.«read:kind_signed» ∧
    coreTable["read:kind_fits19"]? = some L.«read:kind_fits19» ∧
    coreTable["read:kind_isint"]? = some L.«read:kind_isint» ∧
    coreTable["read:rule_isdigits"]? = some L.«read:rule_isdigits» ∧
    coreTable["charisdigit"]? = some L.«charisdigit» ∧
    coreTable["read:firstn"]? = some L.«read:firstn» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

omit h in
set_option maxRecDepth 8000 in
private theorem held2 :
    coreTable["read:dropn"]? = some L.«read:dropn» ∧
    coreTable["value:unplus"]? = some L.«value:unplus» ∧
    coreTable["text:tail"]? = some L.«text:tail» ∧
    coreTable["net:alldigits"]? = some L.«net:alldigits» ∧
    coreTable["read:pos1"]? = some L.«read:pos1» ∧
    coreTable["read:rule_idx"]? = some L.«read:rule_idx» ∧
    coreTable["read:kind_isdec"]? = some L.«read:kind_isdec» ∧
    coreTable["dec:ms_of"]? = some L.«dec:ms_of» ∧
    coreTable["dec:neg_ms"]? = some L.«dec:neg_ms» ∧
    coreTable["dec:parse"]? = some L.«dec:parse» ∧
    coreTable["dec:pad"]? = some L.«dec:pad» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

omit h in
set_option maxRecDepth 8000 in
private theorem held3 :
    coreTable["dec:utext_frac"]? = some L.«dec:utext_frac» ∧
    coreTable["dec:text"]? = some L.«dec:text» ∧
    coreTable["value:is_mantlex"]? = some L.«value:is_mantlex» ∧
    coreTable["value:is_declex"]? = some L.«value:is_declex» ∧
    coreTable["value:is_explex"]? = some L.«value:is_explex» ∧
    coreTable["value:exp_parts"]? = some L.«value:exp_parts» ∧
    coreTable["value:exp_fits"]? = some L.«value:exp_fits» ∧
    coreTable["dec:shift"]? = some L.«dec:shift» ∧
    coreTable["dec:parse_exp"]? = some L.«dec:parse_exp» ∧
    coreTable["value:dec_lex"]? = some L.«value:dec_lex» ∧
    coreTable["value:lexof"]? = some L.«value:lexof» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

omit h in
set_option maxRecDepth 8000 in
private theorem held4 :
    coreTable["value:as_dec"]? = some L.«value:as_dec» ∧
    coreTable["value:text"]? = some L.«value:text» ∧
    coreTable["fp:or2"]? = some L.«fp:or2» ∧
    coreTable["value:numbers"]? = some L.«value:numbers» ∧
    coreTable["value:plus"]? = some L.«value:plus» ∧
    coreTable["value:minus"]? = some L.«value:minus» ∧
    coreTable["value:times"]? = some L.«value:times» ∧
    coreTable["value:over"]? = some L.«value:over» ∧
    coreTable["value:rounded"]? = some L.«value:rounded» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

theorem OnBase.numDefs : Numerals.NumDefs defs :=
  { toDecDefs := h.decDefs, onBase := h,
    and_all := ext_some h held1.1, dval := ext_some h held1.2.1, int := ext_some h held1.2.2.1, neg := ext_some h held1.2.2.2.1,
    number := ext_some h held1.2.2.2.2.1, signed := ext_some h held1.2.2.2.2.2.1, fits19 := ext_some h held1.2.2.2.2.2.2.1,
    whole := ext_some h held1.2.2.2.2.2.2.2.1, isdigits := ext_some h held1.2.2.2.2.2.2.2.2.1,
    isdigit := ext_some h held1.2.2.2.2.2.2.2.2.2.1, firstn := ext_some h held1.2.2.2.2.2.2.2.2.2.2,
    dropn := ext_some h held2.1, unplus := ext_some h held2.2.1, tail := ext_some h held2.2.2.1,
    alldigits := ext_some h held2.2.2.2.1, pos1 := ext_some h held2.2.2.2.2.1, idx := ext_some h held2.2.2.2.2.2.1,
    isdec := ext_some h held2.2.2.2.2.2.2.1, msof := ext_some h held2.2.2.2.2.2.2.2.1,
    negms := ext_some h held2.2.2.2.2.2.2.2.2.1, parse := ext_some h held2.2.2.2.2.2.2.2.2.2.1,
    pad := ext_some h held2.2.2.2.2.2.2.2.2.2.2, frac := ext_some h held3.1, text := ext_some h held3.2.1,
    mantlex := ext_some h held3.2.2.1, declex := ext_some h held3.2.2.2.1, explex := ext_some h held3.2.2.2.2.1,
    parts := ext_some h held3.2.2.2.2.2.1, fits := ext_some h held3.2.2.2.2.2.2.1, shift := ext_some h held3.2.2.2.2.2.2.2.1,
    parseexp := ext_some h held3.2.2.2.2.2.2.2.2.1, declexed := ext_some h held3.2.2.2.2.2.2.2.2.2.1,
    lexof := ext_some h held3.2.2.2.2.2.2.2.2.2.2, asdec := ext_some h held4.1, shown := ext_some h held4.2.1,
    or2 := ext_some h held4.2.2.1, numbers := ext_some h held4.2.2.2.1, vplus := ext_some h held4.2.2.2.2.1,
    vminus := ext_some h held4.2.2.2.2.2.1, vtimes := ext_some h held4.2.2.2.2.2.2.1, vover := ext_some h held4.2.2.2.2.2.2.2.1,
    vrounded := ext_some h held4.2.2.2.2.2.2.2.2 }

set_option maxRecDepth 8000 in
theorem OnBase.sqrtDefs : Decimals.SqrtDefs defs :=
  { toFloorDefs := h.floorDefs, digit := ext_some h (by core_get), put := ext_some h (by core_get),
    step := ext_some h (by core_get), loop := ext_some h (by core_get), sqrt := ext_some h (by core_get),
    sqrt_of := ext_some h (by core_get), sqrt_start := ext_some h (by core_get), sqrt_f := ext_some h (by core_get),
    sqrt_f0 := ext_some h (by core_get), sqrt_pairs := ext_some h (by core_get), sqrt_fin := ext_some h (by core_get) }

set_option maxRecDepth 8000 in
theorem OnBase.powerDefs : Numerals.PowerDefs defs :=
  { toNumDefs := h.numDefs, root := ext_some h (by core_get), power := ext_some h (by core_get),
    powered := ext_some h (by core_get), dpower := ext_some h (by core_get), by_ := ext_some h (by core_get),
    sq := ext_some h (by core_get) }

end base

/-- The definitions that the proofs about numbers name and the core's table doesn't hold. -/
def numberNamed : List (String × V) :=
  [("theta:aton", Numerals.L.«theta:aton»), ("json:scalar", Numerals.L.«json:scalar»)]

/-- The core's table and those. -/
def numberTable : Defs := numberNamed.foldr (fun p t => t.insert p.1 p.2) coreTable

set_option maxRecDepth 8000 in
theorem numberNamed_fresh : ∀ p ∈ numberNamed, coreTable[p.1]? = none ∧ Unresolved (fun _ => none) p.1 := by
  simp only [numberNamed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_⟩ <;>
    exact ⟨by core_get, by decide, by decide, fun _ => rfl, rfl⟩

theorem numberTable_on : OnBase numberTable := by
  intro k
  rw [numberTable, get_named]
  cases h : numberNamed.lookup k with
  | none => exact .inl (by simp)
  | some v => exact .inr (numberNamed_fresh (k, v) (mem_of_named h))

theorem number_at {k : String} {v : V} (h : numberNamed.lookup k = some v) : numberTable[k]? = some v := by
  rw [numberTable, get_named, h]; rfl

/-- lambda/base's definitions are what the proofs about a decimal's whole part, its order and its root assume. -/
theorem numberTable_sqrt : Decimals.SqrtDefs numberTable := numberTable_on.sqrtDefs

theorem numberTable_read : numberTable["theta:aton"]? = some Numerals.L.«theta:aton» ∧ numberTable["json:scalar"]? = some Numerals.L.«json:scalar» :=
  ⟨number_at rfl, number_at rfl⟩

/-! ## The sum and the average of a rule -/

namespace Agg
open Numerals
open Decimals (obj added trim kept_self)

/-- A text's number in units of 10^-S. -/
def units (S : Nat) (t : String) : Int := (spelling t).1 * 10 ^ (S - (spelling t).2)

theorem under_units {S : Nat} {t : String} {b : Nat} (h : (units S t).natAbs < b) : (spelling t).1.natAbs < b := by
  unfold units at h
  rw [Int.natAbs_mul, Int.natAbs_pow] at h
  exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) h

/-- The text that a decimal is written as spells it. -/
theorem spelling_back (m : Int) (s : Nat) (h0 : s = 0 → MIN ≤ m ∧ m ≤ MAX) (h1 : 0 < s → m.natAbs < 10 ^ 18 ∧ s ≤ 17 ∧ m % 10 ≠ 0) :
    spelled (String.ofList (writing m s)) = true ∧ spelling (String.ofList (writing m s)) = (m, s) := by
  obtain ⟨p, d⟩ := decimal_back m s h0 h1
  have pl : plain (String.ofList (writing m s)) = true := Bool.or_eq_true_iff.mpr p
  have up := unpowered _ pl
  refine ⟨by unfold spelled; rw [pl]; rfl, ?_⟩
  unfold spelling
  rw [up, ite_eq_right (by decide), d]

/-- Two texts that are numbers have as their sum the text of their exact sum, where its units are less than 10^14. -/
theorem added_back (S : Nat) (hS : S ≤ 17) (t u : String) (ht : (spelling t).2 ≤ S) (hu : (spelling u).2 ≤ S)
    (h : (units S t).natAbs + (units S u).natAbs < 10 ^ 14) :
    let d := added (spelling t) (spelling u)
    let r := String.ofList (writing d.1 d.2)
    spelled r = true ∧ (spelling r).2 ≤ S ∧ units S r = units S t + units S u := by
  have a1 := under_units (show (units S t).natAbs < 10 ^ 14 by omega)
  have b1 := under_units (show (units S u).natAbs < 10 ^ 14 by omega)
  simp only
  have split_ten : ∀ (m : Int) (s M : Nat), s ≤ M → M ≤ S → m * 10 ^ (S - s) = m * 10 ^ (M - s) * 10 ^ (S - M) := fun m s M h1 h2 => by
    rw [Int.mul_assoc, ← Int.pow_add, show M - s + (S - M) = S - s by omega]
  have hu' : units S t + units S u = ((spelling t).1 * 10 ^ (max (spelling t).2 (spelling u).2 - (spelling t).2) +
      (spelling u).1 * 10 ^ (max (spelling t).2 (spelling u).2 - (spelling u).2)) * 10 ^ (S - max (spelling t).2 (spelling u).2) := by
    unfold units
    rw [Int.add_mul, ← split_ten _ _ _ (by omega) (by omega), ← split_ten _ _ _ (by omega) (by omega)]
  have hM : max (spelling t).2 (spelling u).2 ≤ S := by omega
  have ex := fun h => Decimals.added_exact (spelling t) (spelling u) a1 b1 (.inr (.inr h))
  generalize max (spelling t).2 (spelling u).2 = M at *
  generalize (spelling t).1 * 10 ^ (M - (spelling t).2) + (spelling u).1 * 10 ^ (M - (spelling u).2) = c at *
  have hc : c.natAbs < 10 ^ 14 := by
    have : (units S t + units S u).natAbs < 10 ^ 14 := by omega
    rw [hu', Int.natAbs_mul, Int.natAbs_pow] at this
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) this
  rw [ex hc]
  obtain ⟨k, k1, k2, k3⟩ := Decimals.trim_same c M
  have le := Decimals.trim_le M c
  generalize trim c M = d at *
  obtain ⟨m, s⟩ := d
  simp only at k1 k2 k3 le ⊢
  have back := spelling_back m s (fun _ => by simp only [MIN, MAX]; omega) (fun hs => ⟨by omega, by omega, fun z => by
    rcases k3 with c | c
    · omega
    · exact c (Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero z))⟩)
  refine ⟨back.1, by rw [back.2]; simp only; omega, ?_⟩
  rw [hu', k2]
  unfold units
  rw [back.2, split_ten m s M (by omega) hM, show M - s = k by omega]

theorem fits_under {d : Int × Nat} (h : d.1.natAbs < 10 ^ 14) (hs : d.2 ≤ 17) : Decimals.Fits d :=
  ⟨Nat.lt_of_lt_of_le h (by decide), Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)), by omega⟩

theorem numeric_text {t : String} (h : spelled t = true) : numeric (.s t) = some (spelling t) := ite_eq_left h

set_option maxRecDepth 8000 in
/-- One step of a sum: the operation that the core leaves to the mu answers the text of the two numbers' sum. -/
theorem text_add (t u : String) (ht : spelled t = true) (hu : spelled u = true) (ft : Decimals.Fits (spelling t)) (fu : Decimals.Fits (spelling u)) (v : Obj)
    (h : prim "value:text_add" (.q [.a t, .a u]) = some v) :
    v = .a (String.ofList (writing (added (spelling t) (spelling u)).1 (added (spelling t) (spelling u)).2)) := by
  have hd := onBase_core.numDefs
  have hD := hd.toDecDefs
  have g := den_given (reg := fun _ => none) onBase_core.baseDefs "value:text_add" (by decide) (.q [.a t, .a u]) v (by rw [← h]; simp [prim, givenNames])
  have held : ∀ t : String, Held (.s t) := fun t => ⟨rfl, fun _ h => by cases h⟩
  have isint : ∀ t : String, Den coreTable (fun _ => none) (.s "value:isint") (.s t) = some (Mu.tv false) := fun t => by
    rw [Den_def _ _ hD.isInt]
    exact Decimals.when hD true (Den_atom hD.toDedupDefs _) (fun _ => Den_isnum_s hD.toDedupDefs t) fun z => absurd z (by decide)
  have hadd : coreTable["value:add"]? = some L.«value:add» := by core_get
  have plus : Den coreTable (fun _ => none) (.s "value:add") (.q #[.s t, .s u]) = some (obj (added (spelling t) (spelling u))) := by
    rw [Den_def _ _ hadd]
    refine Decimals.when hD false (Decimals.run2 hD (Decimals.both hD (Decimals.run2 hD (Decimals.one _ [_]) (isint t)) (Decimals.run2 hD (Decimals.two _ _ []) (isint u))) (Den_and_v hD.toDedupDefs _ _))
      (fun z => absurd z (by decide)) fun _ => ?_
    exact (taken_first hd hD.add (rest := [.s "dec:sum"]) rfl _ _ (held t) (held u) _ _ (numeric_text ht) (numeric_text hu) ft fu).trans
      (Decimals.Den_add hD _ _ ft fu)
  have kt := Decimals.kept_le ft
  have ku := Decimals.kept_le fu
  have ft2 := ft.2.2
  have fu2 := fu.2.2
  have le := Decimals.summed_bounds (Decimals.kept (spelling t)) (Decimals.kept (spelling u)) kt.1 ku.1 (by omega) (by omega)
  have out := Decimals.run2 hD plus (Den_shown hd _ _ le.2.2 le.1 le.2.1)
  have e := Option.some.inj (g.symm.trans out)
  cases v with
  | a r => exact congrArg Obj.a (V.s.inj e)
  | n k => exact absurd e (by simp [Obj.toV])
  | q l => exact absurd e (by simp [Obj.toV])

/-- **A rule's sum is exact.** Where a sum answers of texts that are numbers, and these are together less than 10^14 units of the
finest scale among them (S, at most 17 places), the answer spells what they add up to. -/
theorem sum_exact (S : Nat) (hS : S ≤ 17) (ts : List String) (h : ∀ t ∈ ts, spelled t = true ∧ (spelling t).2 ≤ S)
    (total : (ts.map fun t => (units S t).natAbs).sum < 10 ^ 14) (v : Obj) (hv : evF sumF (.q (ts.map .a)) = some v) :
    ∃ r, v = .a r ∧ spelled r = true ∧ (spelling r).2 ≤ S ∧ units S r = (ts.map (units S)).sum := by
  have under : ∀ ts : List String, ((ts.map (units S)).sum).natAbs ≤ (ts.map fun t => (units S t).natAbs).sum := fun ts => by
    induction ts with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons]; omega
  have fold : ∀ (ts : List String), (∀ t ∈ ts, spelled t = true ∧ (spelling t).2 ≤ S) → (ts.map fun t => (units S t).natAbs).sum < 10 ^ 14 →
      ∀ w, insO (evF (.prim "value:text_add")) (ts.map .a) = some w → ∃ r, w = .a r ∧ spelled r = true ∧ (spelling r).2 ≤ S ∧ units S r = (ts.map (units S)).sum := by
    intro ts
    induction ts with
    | nil => intro _ _ w hw; simp [insO] at hw
    | cons t ts ih =>
      intro h total w hw
      cases ts with
      | nil =>
        simp only [List.map_cons, List.map_nil, insO, Option.some.injEq] at hw
        exact ⟨t, hw.symm, (h t (by simp)).1, (h t (by simp)).2, by simp⟩
      | cons u ts =>
        have un := under (u :: ts)
        rw [List.map_cons, List.sum_cons] at total
        rw [List.map_cons, List.map_cons, insO, ← List.map_cons] at hw
        cases hi : insO (evF (.prim "value:text_add")) ((u :: ts).map Obj.a) with
        | none => rw [hi] at hw; cases hw
        | some acc =>
          rw [hi, Option.bind_some, evF_prim] at hw
          obtain ⟨r, rfl, r1, r2, r3⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega) acc hi
          obtain ⟨t1, t2⟩ := h t (by simp)
          have small : (units S t).natAbs + (units S r).natAbs < 10 ^ 14 := by rw [r3]; omega
          have e := text_add t r t1 r1 (fits_under (under_units (S := S) (by omega)) (by omega)) (fits_under (under_units (S := S) (by omega)) (by omega)) w hw
          obtain ⟨b1, b2, b3⟩ := added_back S hS t r t2 r2 small
          exact ⟨_, e, b1, b2, by rw [b3, r3]; simp only [List.map_cons, List.sum_cons]⟩
  rw [sumF, evF_comp] at hv
  cases hi : evF (.insert (.prim "value:text_add")) (.q (ts.map .a)) with
  | none => rw [hi] at hv; cases hv
  | some w =>
    rw [hi, Option.bind_some, evF_prim] at hv
    obtain ⟨r, rfl, r1, r2, r3⟩ := fold ts h total w (by rw [← hi]; rfl)
    refine ⟨r, ?_, r1, r2, r3⟩
    have hd := onBase_core.numDefs
    have g := den_given (reg := fun _ => none) onBase_core.baseDefs "value:text" (by decide) (.a r) v (by rw [← hv]; simp [prim, givenNames])
    have own : Den coreTable (fun _ => none) (.s "value:text") (.s r) = some (.s r) := by
      rw [Den_def _ _ hd.shown]
      exact Decimals.when hd.toDecDefs false (Den_isdec_atom hd _ rfl) (fun z => absurd z (by decide)) fun _ => eId hd.base _
    have e := Option.some.inj (g.symm.trans own)
    cases v with
    | a r => exact congrArg Obj.a (V.s.inj e)
    | n k => exact absurd e (by simp [Obj.toV])
    | q l => exact absurd e (by simp [Obj.toV])

/-- An operation of two texts that the core leaves to the mu answers the text that the mu answers. -/
theorem text_op {p : String} (hp : givenNames.contains p = true) (hv : givenV p = .s p) (own : ∀ x, prim p x = givenPrim p x) {t u r : String} {v : Obj}
    (h : prim p (.q [.a t, .a u]) = some v) (run : Den coreTable (fun _ => none) (.s p) (.q #[.s t, .s u]) = some (.s r)) : v = .a r := by
  have g := den_given (reg := fun _ => none) onBase_core.baseDefs p hp (.q [.a t, .a u]) v (by rw [← own]; exact h)
  rw [hv] at g
  have e := Option.some.inj (g.symm.trans run)
  cases v with
  | a r => exact congrArg Obj.a (V.s.inj e)
  | n k => exact absurd e (by simp [Obj.toV])
  | q l => exact absurd e (by simp [Obj.toV])

/-- A count's text spells it. -/
theorem spelling_count (n : Nat) (h : n < 10 ^ 14) : spelled (toString n) = true ∧ spelling (toString n) = ((n : Int), 0) := by
  have b := spelling_back n 0 (fun _ => by simp only [MIN, MAX]; omega) fun z => absurd z (by decide)
  have e : String.ofList (writing (n : Int) 0) = toString n := by
    rw [show writing (n : Int) 0 = (toString (n : Int)).toList from rfl, String.ofList_toList]; rfl
  rwa [e] at b

/-- **A rule's average is the nearest to the exact one**, in the digits that a quotient keeps (Decimals.nearest_bounds): the sum
(sum_exact) over the number of the values. -/
theorem average_near (S : Nat) (hS : S ≤ 17) (ts : List String) (h : ∀ t ∈ ts, spelled t = true ∧ (spelling t).2 ≤ S)
    (total : (ts.map fun t => (units S t).natAbs).sum < 10 ^ 14) (some_ : 0 < ts.length) (few : ts.length < 10 ^ 14) (v : Obj)
    (hv : evF avgF (.q (ts.map .a)) = some v) :
    ∃ r, units S r = (ts.map (units S)).sum ∧ let q := Decimals.quotient (spelling r) ((ts.length : Int), 0); v = .a (String.ofList (writing q.1 q.2)) := by
  rw [evF_avgF] at hv
  cases hs : evF sumF (.q (ts.map .a)) with
  | none => rw [hs] at hv; cases hv
  | some s =>
    have hc : evF countF (.q (ts.map .a)) = some (.a (toString ts.length)) := by
      simp [countF, evF, prim_length, Nested.given_ntoa]
    rw [hs, hc, Option.bind_some, Option.bind_some] at hv
    obtain ⟨r, rfl, r1, r2, r3⟩ := sum_exact S hS ts h total s hs
    refine ⟨r, r3, ?_⟩
    obtain ⟨c1, c2⟩ := spelling_count ts.length few
    have under : ∀ ts : List String, ((ts.map (units S)).sum).natAbs ≤ (ts.map fun t => (units S t).natAbs).sum := fun ts => by
      induction ts with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons]; omega
    have small : (spelling r).1.natAbs < 10 ^ 14 := under_units (S := S) (by rw [r3]; exact Nat.lt_of_le_of_lt (under ts) total)
    have kr := kept_self small
    have kn := kept_self (d := ((ts.length : Int), 0)) (by simp only; omega)
    have hd := onBase_core.numDefs
    have held : ∀ t : String, Held (.s t) := fun t => ⟨rfl, fun _ h => by cases h⟩
    refine text_op (by decide) rfl (fun x => by cases x <;> simp [prim, givenNames]) hv
      (Den_value_over hd onBase_core.divDefs _ _ (held r) (held _) _ _ (numeric_text r1) ((numeric_text c1).trans (congrArg some c2))
        (fits_under small (by omega)) (fits_under (by simp only; omega) (by simp)) (by simp only; omega) (by rw [kn]; simp only; omega) ?_)
    rw [kr, kn]
    simp only [Nat.max_zero, Nat.sub_self, Int.pow_zero, Int.mul_one]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

end Agg
end Core
