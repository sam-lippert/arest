import LambdaHost.Core.DedupRuns
import LambdaHost.Core.Keyed
/-
THE KEYED LOOKUP, UNDER THE MU. lambda/base keys rows once (theta:keyed) and finds a key by halving (theta:below,
theta:at_key, theta:has_key); Core.FP states what each answers (keyedP, atKeyP, hasKeyP) and Core.Keyed what that is.
This file proves that lambda/base's definitions, as Core.Tables reads them, answer the same: theta:pows doubles a
stride while it fits (Den_pows), theta:keyed keys and sorts by rmap:msort (Den_keyed), theta:below tries each stride
from the greatest (Den_below), and theta:at_text and theta:has_text read from the place after it (Den_at_text,
Den_has_text). So dedupTable meets CoreDefs (dedupTable_core), and the app's create and the verdict over a relation
are stated over it (createW_lambda, compileUCr_lambda).

Every count stays below 2^62, the bound keyedP and keyedIn hold the rows and strides to, so each + and * the loops
make stays within the mu's numbers.
-/

namespace Core
open Mu Algebra

/-- The definitions the keyed lookup reads, besides theta:dedup's: lambda/base's as written. -/
structure KeyedDefs (defs : Defs) : Prop extends DedupDefs defs where
  pows : defs["theta:pows"]? = some L.«theta:pows»
  keyed : defs["theta:keyed"]? = some L.«theta:keyed»
  below : defs["theta:below"]? = some L.«theta:below»
  at_text : defs["theta:at_text"]? = some L.«theta:at_text»
  at_key : defs["theta:at_key"]? = some L.«theta:at_key»
  has_text : defs["theta:has_text"]? = some L.«theta:has_text»
  has_key : defs["theta:has_key"]? = some L.«theta:has_key»

section prims
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

theorem Den_ge_s (a b : String) :
    Den defs reg (.s "ge") (.q #[.s a, .s b]) = some (Mu.tv (compare a b != .lt)) := by
  rw [eP hd.ge (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms]

/-- lambda/base's lt, not ∘ ge, on texts. -/
theorem Den_lt_s (a b : String) :
    Den defs reg (.s "lt") (.q #[.s a, .s b]) = some (Mu.tv (compare a b == .lt)) := by
  rw [Den_def defs reg hd.lt, lt_body]
  have : (!(compare a b != .lt)) = (compare a b == .lt) := by cases compare a b <;> rfl
  simp [eC hd.base, compL, Den_ge_s hd, Den_not_v hd.toDedupDefs, this]

theorem Den_times_v (a b : Int) (h₁ : MIN ≤ a * b) (h₂ : a * b ≤ MAX) :
    Den defs reg (.s "*") (.q #[.n a, .n b]) = some (.n (a * b)) := by
  rw [eP hd.times (by decide)]
  have : ¬ (a * b < MIN ∨ a * b > MAX) := by omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num, this]

end prims

/-! ## theta:pows -/

/-- The stride 2^i, as the mu's number. -/
def strideV (i : Nat) : V := .n ((2 ^ i : Nat) : Int)

/-- The strides 2^j, ..., 2, 1. -/
def stridesV (j : Nat) : List V := (List.range (j + 1)).reverse.map strideV

theorem stridesV_succ (j : Nat) : stridesV (j + 1) = strideV (j + 1) :: stridesV j := by
  simp only [stridesV]
  rw [List.range_succ, List.reverse_append, List.map_append]
  rfl

theorem stridesV_head (j : Nat) : stridesV j = strideV j :: (stridesV j).tail := by
  cases j with
  | zero => rfl
  | succ j => rw [stridesV_succ]; rfl

def powsP : V := lam% S(A("COMP"), A("le"), S(A("CONS"), S(A("COMP"), A("*"), S(A("CONS"), K(N(2)),
  S(A("COMP"), N(1), N(2)))), N(1)))
def powsG : V := lam% S(A("CONS"), N(1), S(A("COMP"), A("apndl"), S(A("CONS"), S(A("COMP"), A("*"),
  S(A("CONS"), K(N(2)), S(A("COMP"), N(1), N(2)))), N(2))))

theorem pows_body : L.«theta:pows» = .q #[.s "COND", lam% S(A("COMP"), A("eq"), S(A("CONS"), A("id"), K(N(0)))),
    lam% K(PHI()), .q #[.s "COMP", .n 2, .q #[.s "WHILE", powsP, powsG], lam% S(A("CONS"), A("id"), K(S(N(1))))]] :=
  rfl

section pows
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

theorem Den_twice (j : Nat) (hj : 2 ^ j < 2 ^ 62) :
    Den defs reg (.s "*") (.q #[.n 2, strideV j]) = some (strideV (j + 1)) := by
  have e : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  simp only [strideV, e]
  generalize 2 ^ j = k at hj ⊢
  rw [Den_times_v hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
  congr 2 <;> omega

theorem Den_le_strideV (j n : Nat) :
    Den defs reg (.s "le") (.q #[strideV j, .n (n : Int)]) = some (Mu.tv (decide (2 ^ j ≤ n))) := by
  rw [strideV, Den_le_n hd.toDedupDefs]
  generalize 2 ^ j = k
  simp

theorem pows_test (n j : Nat) (hj : 2 ^ j ≤ n) (hn : n < 2 ^ 62) :
    Den defs reg powsP (.q #[.n (n : Int), .q (stridesV j).toArray]) = some (Mu.tv (decide (2 ^ (j + 1) ≤ n))) := by
  rw [stridesV_head j]
  simp [powsP, eC hd.base, eS hd.base, eK hd.base, compL, eN1, eN2, Den_twice hd j (by omega), Den_le_strideV hd]

theorem pows_step (n j : Nat) (hj : 2 ^ j ≤ n) (hn : n < 2 ^ 62) :
    Den defs reg powsG (.q #[.n (n : Int), .q (stridesV j).toArray]) =
      some (.q #[.n (n : Int), .q (stridesV (j + 1)).toArray]) := by
  rw [stridesV_succ, stridesV_head j]
  simp [powsG, eC hd.base, eS hd.base, eK hd.base, compL, eN1, eN2, Den_twice hd j (by omega),
    Den_apndl_v hd.toDedupDefs]

theorem pows_loop (n : Nat) (hn : n < 2 ^ 62) (h0 : n ≠ 0) : ∀ (m j : Nat), j + m = n.log2 →
    Den defs reg (.q #[.s "WHILE", powsP, powsG]) (.q #[.n (n : Int), .q (stridesV j).toArray]) =
      some (.q #[.n (n : Int), .q (stridesV n.log2).toArray])
  | 0, j, hm => by
    have hj : j = n.log2 := by omega
    subst hj
    have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    rw [W_stop hd.while_ (pows_test hd n n.log2 (Nat.log2_self_le h0) hn)]
    simpa [isT_tv] using hlt
  | m + 1, j, hm => by
    have hle : 2 ^ (j + 1) ≤ n :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le h0)
    have hj : 2 ^ j ≤ n := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hle
    rw [W_step hd.while_ (pows_test hd n j hj hn) (by simp [isT_tv, hle]) (pows_step hd n j hj hn)]
    exact pows_loop n hn h0 m (j + 1) (by omega)

/-- theta:pows: a count to the powers of two not above it, the greatest first. -/
theorem Den_pows (n : Nat) (hn : n < 2 ^ 62) :
    Den defs reg (.s "theta:pows") (.n (n : Int)) = some (.q ((powsL n).map fun p : Nat => V.n (p : Int)).toArray) := by
  rw [Den_def defs reg hd.pows, pows_body, eIf hd.base]
  by_cases h0 : n = 0
  · subst h0
    simp [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL, Den_eq_v hd.toDedupDefs, veq, powsL, isT_tv]
  · have hpw : ((powsL n).map fun p : Nat => V.n (p : Int)) = stridesV n.log2 := by
      simp [powsL, h0, stridesV, strideV, List.map_map, Function.comp_def]
    have h1 : (#[V.n 1] : Array V) = (stridesV 0).toArray := rfl
    have hl := pows_loop hd (reg := reg) n hn h0 n.log2 0 (by omega)
    simp [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL, Den_eq_v hd.toDedupDefs, veq, h0, isT_tv]
    rw [h1, hl, hpw, Option.bind_some, eN2]

end pows

/-! ## theta:keyed -/

/-- A row beside the text of its first, as theta:keyed pairs them. -/
def keyedA : V := lam% S(A("CONS"), S(A("COMP"), A("rmap:vtext"), A("apply"), S(A("CONS"), N(1), N(2))), N(2))

theorem keyed_body : L.«theta:keyed» = .q #[.s "COMP", lam% S(A("CONS"), S(A("COMP"), A("theta:pows"), A("length")),
    A("id")), .s "rmap:msort", .q #[.s "ALPHA", keyedA], .s "distl"] := rfl

/-- The text a row is ordered by, as the keyed order reads it from its value. -/
theorem keyS_toV : ∀ o : Obj, keyS o.toV = keyK o
  | .q (.a _ :: _) => rfl
  | .q (.n _ :: _) => rfl
  | .q (.q _ :: _) => rfl
  | .q [] => rfl
  | .a _ => rfl
  | .n _ => rfl

theorem keyEntry_some (r e : Obj) (h : keyEntry r = some e) :
    ∃ k rest, r = .q (k :: rest) ∧ e = .q [.a (DS.vt k), .q (k :: rest)] := by
  match r, h with
  | .q (k :: rest), h => exact ⟨k, rest, rfl, by simp [keyEntry] at h; exact h.symm⟩

theorem keyEntry_mapM : ∀ (rows es : List Obj), rows.mapM keyEntry = some es →
    es.length = rows.length ∧ ∀ e ∈ es, ∃ t r, e = .q [.a t, r]
  | [], es, h => by simp at h; subst h; simp
  | r :: rows, es, h => by
    rw [List.mapM_cons] at h
    cases he : keyEntry r with
    | none => simp [he] at h
    | some e =>
      cases hr : rows.mapM keyEntry with
      | none => simp [he, hr] at h
      | some es' =>
        simp [he, hr] at h
        subst h
        obtain ⟨hl, hs⟩ := keyEntry_mapM rows es' hr
        obtain ⟨k, rest, _, rfl⟩ := keyEntry_some r e he
        refine ⟨by simp [hl], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, _, rfl⟩
        · exact hs x hx

section keyed
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

theorem Den_keyEntry (r e : Obj) (h : keyEntry r = some e) :
    Den defs reg keyedA (Obj.q [.n 1, r]).toV = some e.toV := by
  obtain ⟨k, rest, rfl, rfl⟩ := keyEntry_some r e h
  simp [keyedA, eS hd.base, eC hd.base, compL, Obj.toV, Obj.toVL, eN1, eN2, Den_apply_v hd.toDedupDefs]
  rw [Den_vtext hd.toDedupDefs]
  rfl

theorem keyed_mapM : ∀ (rows es : List Obj), rows.mapM keyEntry = some es →
    (rows.map fun r => (Obj.q [.n 1, r]).toV).mapM (Den defs reg keyedA) = some (es.map Obj.toV)
  | [], es, h => by simp at h; subst h; rfl
  | r :: rows, es, h => by
    rw [List.mapM_cons] at h
    cases he : keyEntry r with
    | none => simp [he] at h
    | some e =>
      cases hr : rows.mapM keyEntry with
      | none => simp [he, hr] at h
      | some es' =>
        simp [he, hr] at h
        subst h
        rw [List.map_cons, List.mapM_cons, Den_keyEntry hd r e he, keyed_mapM rows es' hr]
        rfl

/-- theta:keyed of rows keyed by their first: the strides of their count, and each row beside the text of its first,
ordered by that text (keyedP). -/
theorem Den_keyed (rows es : List Obj) (hm : rows.mapM keyEntry = some es) (hn : rows.length < 2 ^ 62) :
    Den defs reg (.s "theta:keyed") (Obj.q [.n 1, .q rows]).toV =
      some (Obj.q [.q ((powsL rows.length).map .n), .q (DS.isort leK es)]).toV := by
  obtain ⟨hlen, hshape⟩ := keyEntry_mapM rows es hm
  have hA : Den defs reg (.q #[.s "ALPHA", keyedA]) (Obj.q (rows.map fun z => .q [.n 1, z])).toV =
      some (.q (es.map Obj.toV).toArray) := by
    rw [toV_q, eA hd.base, List.toList_toArray, List.map_map]
    rw [show (Obj.toV ∘ fun z => Obj.q [.n 1, z]) = fun r => (Obj.q [.n 1, r]).toV from rfl, keyed_mapM hd rows es hm]
    rfl
  have hc : Cmp (defs := defs) (reg := reg) (fun v => V.s (keyS v)) leV (es.map Obj.toV) := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, r, rfl⟩ := hshape a ha
    obtain ⟨t', r', rfl⟩ := hshape b hb
    refine ⟨by simp [Obj.toV, Obj.toVL, keyS, select], by simp [Obj.toV, Obj.toVL, keyS, select], ?_⟩
    rw [Den_le_s hd.toDedupDefs]; rfl
  have hs := Den_msort hd.toDedupDefs (reg := reg) (fun v => V.s (keyS v)) leV (es.map Obj.toV) hc
    (by simp [hlen]; omega)
    (fun a b h => Keyed.leE_tot (keyS a, .n 0) (keyS b, .n 0) h)
    (fun a b c h₁ h₂ => Keyed.leE_trans (keyS a, .n 0) (keyS b, .n 0) (keyS c, .n 0) h₁ h₂)
  rw [DS.isort_map (le := leK) Obj.toV (fun a b => by simp only [leV, leK, keyS_toV])] at hs
  have hsl : (DS.isort leK es).length = rows.length := by rw [(DS.isort_perm _).length_eq, hlen]
  rw [Den_def defs reg hd.keyed, keyed_body, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_distl hd.toBaseDefs, Option.bind_some, hA, Option.bind_some, hs, Option.bind_some]
  simp [eS hd.base, eC hd.base, compL, eId hd.base, Den_length_v hd.toDedupDefs, hsl, Den_pows hd _ hn, Obj.toV]
  simp only [Obj.toVL, toV_q, List.map_map]
  rfl

end keyed

/-! ## theta:below, theta:at_text and theta:has_text -/

/-- A count as the mu's number. -/
def natV (k : Nat) : V := .n (k : Int)
/-- Strides as the mu's numbers. -/
def psV (ns : List Nat) : List V := ns.map natV
/-- Keyed entries as the mu's values. -/
def esV (ents : List (String × Obj)) : List V := ents.map fun e => (Keyed.enc e).toV
/-- The entry at a place from 0. -/
def entryAt (ents : List (String × Obj)) (i : Nat) : String × Obj := ents.getD i ("", .n 0)

/-- theta:below's state: the place reached, the strides left, the text and the entries. -/
def belowState (pos : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) : V :=
  .q #[natV pos, .q (psV ns).toArray, .s t, .q (esV ents).toArray]
/-- theta:at_text's state: the place, the place the key's rows start, the text and the entries. -/
def atState (i j : Nat) (t : String) (ents : List (String × Obj)) : V :=
  .q #[natV i, natV j, .s t, .q (esV ents).toArray]

def belowP : V := lam% S(A("COMP"), A("not"), A("null"), N(2))
def reachV : V := lam% S(A("COMP"), A("+"), S(A("CONS"), N(1), S(A("COMP"), N(1), N(2))))
def belowLe : V := .q #[.s "COMP", .s "le", .q #[.s "CONS", reachV, lam% S(A("COMP"), A("length"), N(4))]]
def belowLt : V := .q #[.s "COMP", .s "lt", .q #[.s "CONS", .q #[.s "COMP", .n 1, .s "apply",
  .q #[.s "CONS", reachV, .n 4]], .n 3]]
def belowC : V := .q #[.s "COND", belowLe, belowLt, lam% K(A("F"))]
def belowG : V := .q #[.s "CONS", .q #[.s "COND", belowC, reachV, .n 1], lam% S(A("COMP"), A("tl"), N(2)), .n 3, .n 4]

theorem below_body : L.«theta:below» = .q #[.s "COMP", .n 1, .q #[.s "WHILE", belowP, belowG],
    lam% S(A("CONS"), K(N(0)), S(A("COMP"), N(1), N(2)), N(1), S(A("COMP"), N(2), N(2)))] := rfl

def atP : V := lam% S(A("COND"), S(A("COMP"), A("le"), S(A("CONS"), N(1), S(A("COMP"), A("length"), N(4)))),
  S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), N(1), A("apply"), S(A("CONS"), N(1), N(4))), N(3))), K(A("F")))
def atG : V := lam% S(A("CONS"), S(A("COMP"), A("+"), S(A("CONS"), N(1), K(N(1)))), N(2), N(3), N(4))
/-- The rows from the place the key's rows start to the place reached, read by their places. -/
def atF : V := lam% S(A("COMP"), S(A("ALPHA"), S(A("COMP"), N(2), A("apply"))), A("distr"), S(A("CONS"),
  S(A("COMP"), S(A("ALPHA"), A("+")), A("distr"), S(A("CONS"), S(A("COMP"), A("theta:iota"), S(A("COMP"), A("-"),
  S(A("CONS"), N(1), N(2)))), S(A("COMP"), A("-"), S(A("CONS"), N(2), K(N(1)))))), N(4)))

theorem at_text_body : L.«theta:at_text» = .q #[.s "COMP", atF, .q #[.s "WHILE", atP, atG],
    lam% S(A("CONS"), N(1), N(1), N(2), N(3)),
    lam% S(A("CONS"), S(A("COMP"), A("+"), S(A("CONS"), A("theta:below"), K(N(1)))), N(1),
      S(A("COMP"), N(2), N(2)))] := rfl

def hasC : V := lam% S(A("COND"), S(A("COMP"), A("le"), S(A("CONS"), N(1), S(A("COMP"), A("length"), N(3)))),
  S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), N(1), A("apply"), S(A("CONS"), N(1), N(3))), N(2))), K(A("F")))

theorem has_text_body : L.«theta:has_text» = .q #[.s "COMP", hasC, lam% S(A("CONS"), S(A("COMP"), A("+"),
    S(A("CONS"), A("theta:below"), K(N(1)))), N(1), S(A("COMP"), N(2), N(2)))] := rfl

theorem at_key_body : L.«theta:at_key» =
    lam% S(A("COMP"), A("theta:at_text"), S(A("CONS"), S(A("COMP"), A("rmap:vtext"), N(1)), N(2))) := rfl

theorem has_key_body : L.«theta:has_key» =
    lam% S(A("COMP"), A("theta:has_text"), S(A("CONS"), S(A("COMP"), A("rmap:vtext"), N(1)), N(2))) := rfl

theorem esV_length (ents : List (String × Obj)) : (esV ents).length = ents.length := by simp [esV]

theorem esV_get (ents : List (String × Obj)) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ ents.length) :
    (esV ents)[i - 1]'(by rw [esV_length]; omega) =
      V.q #[.s (entryAt ents (i - 1)).1, (entryAt ents (i - 1)).2.toV] := by
  have hi : i - 1 < ents.length := by omega
  simp [esV, entryAt, Keyed.enc, Obj.toV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

section sel
variable {defs : Defs} {reg : Reg}

theorem belowState_1 (pos : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 1) (belowState pos ns t ents) = some (natV pos) := eN1 _ _
theorem belowState_2 (pos : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 2) (belowState pos ns t ents) = some (.q (psV ns).toArray) := eN2 _ _ _
theorem belowState_3 (pos : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 3) (belowState pos ns t ents) = some (.s t) := eN3 _ _ _ _
theorem belowState_4 (pos : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 4) (belowState pos ns t ents) = some (.q (esV ents).toArray) := eN4 _ _ _ _ _
theorem atState_1 (i j : Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 1) (atState i j t ents) = some (natV i) := eN1 _ _
theorem atState_2 (i j : Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 2) (atState i j t ents) = some (natV j) := eN2 _ _ _
theorem atState_3 (i j : Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 3) (atState i j t ents) = some (.s t) := eN3 _ _ _ _
theorem atState_4 (i j : Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (.n 4) (atState i j t ents) = some (.q (esV ents).toArray) := eN4 _ _ _ _ _

end sel

/-- A key's rows are no more than the entries they are read from. -/
theorem runL_length_le (t : String) : ∀ l : List (String × Obj), (runL t l).length ≤ l.length
  | [] => Nat.le_refl _
  | e :: es => by
    have := runL_length_le t es
    simp only [runL]
    split
    · simp only [List.length_cons]; omega
    · simp

/-- A key's rows, read by their places among the entries they start. -/
theorem runL_places (t : String) (l : List (String × Obj)) :
    (List.range (runL t l).length).map (fun m => (l.getD m ("", .n 0)).2) = runL t l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.1 = t
    · have hr : runL t (e :: es) = e.2 :: runL t es := by simp [runL, h]
      rw [hr, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      conv => rhs; rw [← ih]
      first | rfl | simp [Function.comp_def]
    · simp [runL, h]

theorem entryAt_drop (ents : List (String × Obj)) (b m : Nat) :
    (ents.drop b).getD m ("", .n 0) = entryAt ents (b + m) := by
  simp [entryAt, List.getD_eq_getElem?_getD, List.getElem?_drop]

section below
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

theorem Den_plus_natV (a b : Nat) (h : a + b < 2 ^ 63) :
    Den defs reg (.s "+") (.q #[natV a, natV b]) = some (natV (a + b)) := by
  simp only [natV]
  rw [Den_plus hd.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
  congr 2 <;> omega

theorem Den_succ_natV (a : Nat) (h : a + 1 < 2 ^ 63) :
    Den defs reg (.s "+") (.q #[natV a, .n 1]) = some (natV (a + 1)) := Den_plus_natV hd a 1 h

theorem Den_le_natV (a b : Nat) : Den defs reg (.s "le") (.q #[natV a, natV b]) = some (Mu.tv (decide (a ≤ b))) := by
  simp only [natV]; rw [Den_le_n hd.toDedupDefs]; simp

theorem Den_length_natV (l : List V) : Den defs reg (.s "length") (.q l.toArray) = some (natV l.length) :=
  Den_length_v hd.toDedupDefs l

/-- The entry at a place from 1, as apply reads it. -/
theorem Den_entry (ents : List (String × Obj)) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ ents.length) :
    Den defs reg (.s "apply") (.q #[natV i, .q (esV ents).toArray]) =
      some (V.q #[.s (entryAt ents (i - 1)).1, (entryAt ents (i - 1)).2.toV]) := by
  rw [Den_apply_v hd.toDedupDefs, ← esV_get ents i h1 h2]
  exact eNi (esV ents) i h1 (by rw [esV_length]; exact h2)

theorem Den_reach (pos p : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) (h : pos + p < 2 ^ 63) :
    Den defs reg reachV (belowState pos (p :: ns) t ents) = some (natV (pos + p)) := by
  have h2 : Den defs reg (.n 1) (V.q (psV (p :: ns)).toArray) = some (natV p) := eN1 _ _
  simp [reachV, eC hd.base, eS hd.base, compL, belowState_1, belowState_2, h2, Den_plus_natV hd pos p h]

theorem Den_belowLe (pos p : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) (h : pos + p < 2 ^ 63) :
    Den defs reg belowLe (belowState pos (p :: ns) t ents) = some (Mu.tv (decide (pos + p ≤ ents.length))) := by
  simp [belowLe, eC hd.base, eS hd.base, compL, Den_reach hd pos p ns t ents h, belowState_4, Den_length_natV hd,
    esV_length, Den_le_natV hd]

theorem Den_belowLt (pos p : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) (hp : 0 < p)
    (hr : pos + p ≤ ents.length) (h : pos + p < 2 ^ 63) :
    Den defs reg belowLt (belowState pos (p :: ns) t ents) =
      some (Mu.tv (compare (entryAt ents (pos + p - 1)).1 t == .lt)) := by
  have ha := Den_entry hd (reg := reg) ents (pos + p) (by omega) hr
  simp [belowLt, eC hd.base, eS hd.base, compL, Den_reach hd pos p ns t ents h, belowState_3, belowState_4, ha, eN1,
    Den_lt_s hd]

theorem Den_belowC (pos p : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) (hp : 0 < p)
    (h : pos + p < 2 ^ 63) :
    Den defs reg belowC (belowState pos (p :: ns) t ents) =
      some (Mu.tv (decide (pos + p ≤ ents.length ∧ (compare (entryAt ents (pos + p - 1)).1 t == .lt) = true))) := by
  rw [belowC, eIf hd.base, Den_belowLe hd pos p ns t ents h, Option.bind_some, isT_tv]
  by_cases h1 : pos + p ≤ ents.length
  · simp only [h1, decide_true, ite_true]
    rw [Den_belowLt hd pos p ns t ents hp h1 h]
    generalize (compare (entryAt ents (pos + p - 1)).1 t == .lt) = c
    cases c <;> simp
  · simp [h1, eK hd.base] <;> rfl

theorem below_step (pos p : Nat) (ns : List Nat) (t : String) (ents : List (String × Obj)) (hp : 0 < p)
    (hpos : pos ≤ ents.length) (hE : ents.length < 2 ^ 62) (hp2 : p < 2 ^ 62) :
    Den defs reg belowG (belowState pos (p :: ns) t ents) =
      some (belowState (if pos + p ≤ ents.length ∧ (compare (entryAt ents (pos + p - 1)).1 t == .lt) = true then pos + p
        else pos) ns t ents) := by
  have h : pos + p < 2 ^ 63 := by omega
  have htl : Den defs reg (lam% S(A("COMP"), A("tl"), N(2))) (belowState pos (p :: ns) t ents) =
      some (.q (psV ns).toArray) := by
    simp [eC hd.base, compL, belowState_2, psV, Den_tl_v hd.toDedupDefs]
  have hif : Den defs reg (.q #[.s "COND", belowC, reachV, .n 1]) (belowState pos (p :: ns) t ents) =
      some (natV (if pos + p ≤ ents.length ∧ (compare (entryAt ents (pos + p - 1)).1 t == .lt) = true then pos + p
        else pos)) := by
    rw [eIf hd.base, Den_belowC hd pos p ns t ents hp h, Option.bind_some, isT_tv]
    by_cases hc : pos + p ≤ ents.length ∧ (compare (entryAt ents (pos + p - 1)).1 t == .lt) = true
    · simp only [hc, and_self, decide_true, ite_true]
      exact Den_reach hd pos p ns t ents h
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      exact belowState_1 pos (p :: ns) t ents
  rw [belowG, eS hd.base]
  simp [hif, htl, belowState_3, belowState_4] <;> rfl

theorem below_loop (t : String) (ents : List (String × Obj)) (hE : ents.length < 2 ^ 62) :
    ∀ (ns : List Nat) (pos : Nat), (∀ p ∈ ns, 0 < p ∧ p < 2 ^ 62) → pos ≤ ents.length →
    Den defs reg (.q #[.s "WHILE", belowP, belowG]) (belowState pos ns t ents) =
      some (belowState (belowL t ents ns pos) [] t ents)
  | [], pos, _, _ => by
    rw [W_stop hd.while_ (b := Mu.tv false)]
    · rfl
    · simp [belowP, eC hd.base, compL, belowState_2, psV, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs]
    · rfl
  | p :: ns, pos, hns, hpos => by
    have hp := hns p (by simp)
    have hnext : (if pos + p ≤ ents.length ∧ (compare (entryAt ents (pos + p - 1)).1 t == .lt) = true then pos + p
        else pos) ≤ ents.length := by
      split
      · rename_i hc; exact hc.1
      · exact hpos
    rw [W_step hd.while_ (b := Mu.tv true) (hg := below_step hd pos p ns t ents hp.1 hpos hE hp.2)]
    · rw [below_loop t ents hE ns _ (fun q hq => hns q (by simp [hq])) hnext]
      rfl
    · simp [belowP, eC hd.base, compL, belowState_2, psV, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs]
    · rfl

/-- theta:below: how many entries' keys are less than the text, found by trying each stride from the greatest. -/
theorem Den_below (t : String) (ns : List Nat) (ents : List (String × Obj)) (hE : ents.length < 2 ^ 62)
    (hns : ∀ p ∈ ns, 0 < p ∧ p < 2 ^ 62) :
    Den defs reg (.s "theta:below") (.q #[.s t, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) =
      some (natV (belowL t ents ns 0)) := by
  have hi : Den defs reg (lam% S(A("CONS"), K(N(0)), S(A("COMP"), N(1), N(2)), N(1), S(A("COMP"), N(2), N(2))))
      (.q #[.s t, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) = some (belowState 0 ns t ents) := by
    simp [eS hd.base, eC hd.base, eK hd.base, compL, eN1, eN2] <;> rfl
  rw [Den_def defs reg hd.below, below_body, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [hi, Option.bind_some, below_loop hd t ents hE ns 0 hns (Nat.zero_le _), Option.bind_some, belowState_1]

omit hd in
theorem belowL_le (t : String) (ents : List (String × Obj)) :
    ∀ (ns : List Nat) (pos : Nat), pos ≤ ents.length → belowL t ents ns pos ≤ ents.length
  | [], _, h => h
  | p :: ns, pos, h => by
    simp only [belowL]
    apply belowL_le t ents ns
    split
    · rename_i hc; exact hc.1
    · exact h

theorem Den_atLe (i j : Nat) (t : String) (ents : List (String × Obj)) :
    Den defs reg (lam% S(A("COMP"), A("le"), S(A("CONS"), N(1), S(A("COMP"), A("length"), N(4)))))
      (atState i j t ents) = some (Mu.tv (decide (i ≤ ents.length))) := by
  simp [eC hd.base, eS hd.base, compL, atState_1, atState_4, Den_length_natV hd, esV_length, Den_le_natV hd]

theorem at_test (t : String) (ents : List (String × Obj)) (j s : Nat) (hj : j < ents.length) :
    Den defs reg atP (atState (j + 1) s t ents) = some (Mu.tv ((entryAt ents j).1 == t)) := by
  have ha := Den_entry hd (reg := reg) ents (j + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at ha
  rw [atP, eIf hd.base, Den_atLe hd, Option.bind_some, isT_tv,
    decide_eq_true (show j + 1 ≤ ents.length by omega)]
  simp [eC hd.base, eS hd.base, compL, atState_1, atState_3, atState_4, ha, eN1, Den_eq_v hd.toDedupDefs, veq]

theorem at_test_end (t : String) (ents : List (String × Obj)) (j s : Nat) (hj : ents.length ≤ j) :
    Den defs reg atP (atState (j + 1) s t ents) = some (Mu.tv false) := by
  rw [atP, eIf hd.base, Den_atLe hd, Option.bind_some, isT_tv,
    decide_eq_false (show ¬ j + 1 ≤ ents.length by omega)]
  simp [eK hd.base] <;> rfl

/-- A step moves the place on; the place the rows start stays. -/
theorem at_step (t : String) (ents : List (String × Obj)) (j s : Nat) (hj : j < ents.length)
    (hE : ents.length < 2 ^ 62) :
    Den defs reg atG (atState (j + 1) s t ents) = some (atState (j + 2) s t ents) := by
  have hs := Den_succ_natV hd (reg := reg) (j + 1) (by omega)
  simp [atG, eC hd.base, eS hd.base, eK hd.base, compL, atState_1, atState_2, atState_3, atState_4, hs] <;> rfl

/-- The loop moves the place past the entries from j whose text is the text, and reads no row. -/
theorem at_loop (t : String) (ents : List (String × Obj)) (hE : ents.length < 2 ^ 62) (s : Nat) :
    ∀ (m j : Nat), j + m = ents.length →
    Den defs reg (.q #[.s "WHILE", atP, atG]) (atState (j + 1) s t ents) =
      some (atState (j + 1 + (runL t (ents.drop j)).length) s t ents)
  | 0, j, hm => by
    have hj : ents.drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [hj, W_stop hd.while_ (at_test_end hd t ents j s (by omega)) rfl]
    simp [runL]
  | m + 1, j, hm => by
    have hj : j < ents.length := by omega
    have hdrop : ents.drop j = entryAt ents j :: ents.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj]
      simp [entryAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    by_cases he : (entryAt ents j).1 = t
    · have hl : (runL t (entryAt ents j :: ents.drop (j + 1))).length = (runL t (ents.drop (j + 1))).length + 1 := by
        simp [runL, he]
      rw [W_step hd.while_ (at_test hd t ents j s hj) (by simp [isT_tv, he]) (at_step hd t ents j s hj hE),
        show j + 2 = j + 1 + 1 by omega, at_loop t ents hE s m (j + 1) (by omega), hdrop, hl,
        show j + 1 + 1 + (runL t (ents.drop (j + 1))).length = j + 1 + ((runL t (ents.drop (j + 1))).length + 1) by omega]
    · rw [W_stop hd.while_ (at_test hd t ents j s hj) (by simp [isT_tv, he]), hdrop]
      simp [runL, he]

/-- The rows of the places j to i - 1, counted from 1, read by their places. -/
theorem at_slice (t : String) (ents : List (String × Obj)) (i j : Nat) (hj : 1 ≤ j) (hij : j ≤ i)
    (hi : i ≤ ents.length + 1) (hE : ents.length < 2 ^ 62) :
    Den defs reg atF (atState i j t ents) =
      some (.q ((List.range (i - j)).map fun m => (entryAt ents (j - 1 + m)).2.toV).toArray) := by
  have hsub : Den defs reg (.s "-") (.q #[natV i, natV j]) = some (natV (i - j)) := by
    simp only [natV]
    rw [Den_minus hd.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
    congr 2; omega
  have hsub1 : Den defs reg (.s "-") (.q #[natV j, .n 1]) = some (natV (j - 1)) := by
    simp only [natV]
    rw [Den_minus hd.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
    congr 2; omega
  have hio : Den defs reg (.s "theta:iota") (natV (i - j)) = some (.q (nums 1 (i - j)).toArray) :=
    Den_iota hd.toDedupDefs (i - j) (by omega)
  have hplus : ((nums 1 (i - j)).map fun y => V.q #[y, natV (j - 1)]).mapM (Den defs reg (.s "+")) =
      some (nums j (i - j)) := by
    rw [nums, List.map_map, mapM_map, nums, mapM_some _ (fun m : Nat => V.n ((j + m : Nat) : Int))]
    intro m hm
    simp at hm
    simp only [Function.comp_apply, natV]
    rw [Den_plus hd.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
    congr 2; omega
  have happ : ((nums j (i - j)).map fun y => V.q #[y, .q (esV ents).toArray]).mapM
      (Den defs reg (lam% S(A("COMP"), N(2), A("apply")))) =
      some ((List.range (i - j)).map fun m => (entryAt ents (j - 1 + m)).2.toV) := by
    rw [nums, List.map_map, mapM_map, mapM_some _ (fun m : Nat => (entryAt ents (j - 1 + m)).2.toV)]
    intro m hm
    simp only [List.mem_range] at hm
    have ha := Den_entry hd (reg := reg) ents (j + m) (by omega) (by omega)
    rw [show j + m - 1 = j - 1 + m by omega] at ha
    show Den defs reg (lam% S(A("COMP"), N(2), A("apply"))) (V.q #[natV (j + m), V.q (esV ents).toArray]) =
      some (entryAt ents (j - 1 + m)).2.toV
    rw [eC hd.base]
    simp only [compL, Option.bind_eq_bind, Option.bind_some, ha, eN2]
  simp [atF, eC hd.base, eS hd.base, eA hd.base, eK hd.base, compL, atState_1, atState_2, atState_4, hsub, hsub1,
    hio, Den_distr_v hd.toDedupDefs, hplus, happ]

/-- theta:at_text: the rows of the entries whose text is the text, read from the place after those below it. -/
theorem Den_at_text (t : String) (ns : List Nat) (ents : List (String × Obj)) (hE : ents.length < 2 ^ 62)
    (hns : ∀ p ∈ ns, 0 < p ∧ p < 2 ^ 62) :
    Den defs reg (.s "theta:at_text") (.q #[.s t, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) =
      some (.q ((runL t (ents.drop (belowL t ents ns 0))).map Obj.toV).toArray) := by
  have hb := Den_below hd (reg := reg) t ns ents hE hns
  have hbl := belowL_le t ents ns 0 (Nat.zero_le _)
  have hs := Den_succ_natV hd (reg := reg) (belowL t ents ns 0) (by omega)
  generalize belowL t ents ns 0 = b at hb hbl hs ⊢
  have hi : Den defs reg (lam% S(A("CONS"), S(A("COMP"), A("+"), S(A("CONS"), A("theta:below"), K(N(1)))), N(1),
      S(A("COMP"), N(2), N(2)))) (.q #[.s t, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) =
      some (.q #[natV (b + 1), .s t, .q (esV ents).toArray]) := by
    simp [eS hd.base, eC hd.base, eK hd.base, compL, eN1, eN2, hb, hs]
  have hd2 : Den defs reg (lam% S(A("CONS"), N(1), N(1), N(2), N(3))) (.q #[natV (b + 1), .s t, .q (esV ents).toArray]) =
      some (atState (b + 1) (b + 1) t ents) := by
    simp [eS hd.base, eN1, eN2, eN3, atState]
  have hlen := runL_length_le t (ents.drop b)
  simp only [List.length_drop] at hlen
  have hL : (List.range (b + 1 + (runL t (ents.drop b)).length - (b + 1))).map
      (fun m => (entryAt ents (b + 1 - 1 + m)).2.toV) = (runL t (ents.drop b)).map Obj.toV := by
    rw [show b + 1 + (runL t (ents.drop b)).length - (b + 1) = (runL t (ents.drop b)).length by omega,
      show b + 1 - 1 = b by omega]
    conv => rhs; rw [← runL_places t (ents.drop b)]
    rw [List.map_map]
    congr 1
    funext m
    simp only [Function.comp_apply, entryAt_drop]
  rw [Den_def defs reg hd.at_text, at_text_body, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [hi, Option.bind_some, hd2, Option.bind_some,
    at_loop hd (reg := reg) t ents hE (b + 1) (ents.length - b) b (by omega), Option.bind_some,
    at_slice hd (reg := reg) t ents _ _ (by omega) (by omega) (by omega) hE, hL]

/-- theta:has_text: whether the entry after those below the text has the text. -/
theorem Den_has_text (t : String) (ns : List Nat) (ents : List (String × Obj)) (hE : ents.length < 2 ^ 62)
    (hns : ∀ p ∈ ns, 0 < p ∧ p < 2 ^ 62) :
    Den defs reg (.s "theta:has_text") (.q #[.s t, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) =
      some (Mu.tv (((ents.drop (belowL t ents ns 0)).head?.map (·.1 == t)).getD false)) := by
  have hb := Den_below hd (reg := reg) t ns ents hE hns
  have hbl := belowL_le t ents ns 0 (Nat.zero_le _)
  have hs := Den_succ_natV hd (reg := reg) (belowL t ents ns 0) (by omega)
  generalize belowL t ents ns 0 = b at hb hbl hs ⊢
  have hi : Den defs reg (lam% S(A("CONS"), S(A("COMP"), A("+"), S(A("CONS"), A("theta:below"), K(N(1)))), N(1),
      S(A("COMP"), N(2), N(2)))) (.q #[.s t, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) =
      some (.q #[natV (b + 1), .s t, .q (esV ents).toArray]) := by
    simp [eS hd.base, eC hd.base, eK hd.base, compL, eN1, eN2, hb, hs]
  rw [Den_def defs reg hd.has_text, has_text_body, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [hi, Option.bind_some, hasC, eIf hd.base]
  by_cases hlt : b < ents.length
  · have ha := Den_entry hd (reg := reg) ents (b + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at ha
    have hh : (ents.drop b).head? = some (entryAt ents b) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp [entryAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp [eC hd.base, eS hd.base, compL, eN1, eN2, eN3, Den_length_natV hd, esV_length, Den_le_natV hd, ha,
      Den_eq_v hd.toDedupDefs, veq, hh, isT_tv, show b + 1 ≤ ents.length by omega]
  · have hh : (ents.drop b).head? = none := by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    simp [eC hd.base, eS hd.base, eK hd.base, compL, eN1, eN3, Den_length_natV hd, esV_length, Den_le_natV hd, hh,
      isT_tv, show ¬ b + 1 ≤ ents.length by omega] <;> rfl

/-- theta:at_key: the rows of a key, the key read as its text. -/
theorem Den_at_key (k : Obj) (ns : List Nat) (ents : List (String × Obj)) (hE : ents.length < 2 ^ 62)
    (hns : ∀ p ∈ ns, 0 < p ∧ p < 2 ^ 62) :
    Den defs reg (.s "theta:at_key") (.q #[k.toV, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) =
      some (.q ((runL (DS.vt k) (ents.drop (belowL (DS.vt k) ents ns 0))).map Obj.toV).toArray) := by
  rw [Den_def defs reg hd.at_key, at_key_body]
  simp [eC hd.base, eS hd.base, compL, eN1, eN2, Den_vtext hd.toDedupDefs, Den_at_text hd _ ns ents hE hns]

/-- theta:has_key: whether a key has rows, the key read as its text. -/
theorem Den_has_key (k : Obj) (ns : List Nat) (ents : List (String × Obj)) (hE : ents.length < 2 ^ 62)
    (hns : ∀ p ∈ ns, 0 < p ∧ p < 2 ^ 62) :
    Den defs reg (.s "theta:has_key") (.q #[k.toV, .q #[.q (psV ns).toArray, .q (esV ents).toArray]]) =
      some (Mu.tv (((ents.drop (belowL (DS.vt k) ents ns 0)).head?.map (·.1 == DS.vt k)).getD false)) := by
  rw [Den_def defs reg hd.has_key, has_key_body]
  simp [eC hd.base, eS hd.base, compL, eN1, eN2, Den_vtext hd.toDedupDefs, Den_has_text hd _ ns ents hE hns]

end below

/-! ## The keyed lookup over lambda/base -/

theorem mapM_inv {α : Type} (f : Obj → Option α) (g : α → Obj) (hg : ∀ x a, f x = some a → x = g a) :
    ∀ (xs : List Obj) (as : List α), xs.mapM f = some as → xs = as.map g
  | [], as, h => by simp at h; subst h; rfl
  | x :: xs, as, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some a =>
      cases hr : xs.mapM f with
      | none => simp [hx, hr] at h
      | some as' =>
        simp [hx, hr] at h
        subst h
        rw [hg x a hx, mapM_inv f g hg xs as' hr]
        rfl

theorem natOf_some (x : Obj) (n : Nat) (h : natOf x = some n) : x = .n n := by
  cases x with
  | n k => simp [natOf] at h; subst h; rfl
  | a _ => simp [natOf] at h
  | q _ => simp [natOf] at h

theorem pairOf_some (x : Obj) (e : String × Obj) (h : pairOf x = some e) : x = Keyed.enc e := by
  unfold pairOf at h
  split at h
  · injection h with h
    subst h
    rfl
  · cases h

theorem keyedIn_some (x : Obj) (t : String) (ents : List (String × Obj)) (ns : List Nat)
    (h : keyedIn x = some (t, ents, ns)) :
    ∃ k, x = .q [k, .q [.q (ns.map .n), .q (ents.map Keyed.enc)]] ∧ t = DS.vt k ∧ ents.length < 2 ^ 62 ∧
      ∀ p ∈ ns, 0 < p ∧ p < 2 ^ 62 := by
  unfold keyedIn at h
  split at h
  · rename_i k ps es
    split at h
    · rename_i ns' ents' hps hes
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨k, ?_, rfl, hc.1, ?_⟩
        · rw [mapM_inv natOf Obj.n natOf_some ps _ hps, mapM_inv pairOf Keyed.enc pairOf_some es _ hes]
        · intro p hp
          have := List.all_eq_true.mp hc.2 p hp
          simpa using this
      · cases h
    · cases h
  · cases h

theorem keyedV (k : Obj) (ns : List Nat) (ents : List (String × Obj)) :
    (Obj.q [k, .q [.q (ns.map .n), .q (ents.map Keyed.enc)]]).toV =
      .q #[k.toV, .q #[.q (psV ns).toArray, .q (esV ents).toArray]] := by
  simp only [toV_q, List.map_cons, List.map_nil, List.map_map, psV, esV]
  rfl

section table
variable {defs : Defs} (hd : KeyedDefs defs)
include hd

theorem keyedD_of : ∀ x v, keyedP x = some v → Den defs (fun _ => none) (.s "theta:keyed") x.toV = some v.toV := by
  intro x v h
  unfold keyedP at h
  split at h
  · rename_i rows
    split at h
    · rename_i hn
      cases hm : rows.mapM keyEntry with
      | none => rw [hm] at h; cases h
      | some es =>
        rw [hm, Option.map_some] at h
        injection h with h
        subst h
        exact Den_keyed hd rows es hm hn
    · cases h
  · cases h

theorem atKeyD_of : ∀ x v, atKeyP x = some v → Den defs (fun _ => none) (.s "theta:at_key") x.toV = some v.toV := by
  intro x v h
  unfold atKeyP at h
  cases hk : keyedIn x with
  | none => rw [hk] at h; cases h
  | some r =>
    obtain ⟨t, ents, ns⟩ := r
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨k, rfl, rfl, hE, hns⟩ := keyedIn_some x t ents ns hk
    rw [keyedV, Den_at_key hd k ns ents hE hns, toV_q]

theorem hasKeyD_of : ∀ x v, hasKeyP x = some v → Den defs (fun _ => none) (.s "theta:has_key") x.toV = some v.toV := by
  intro x v h
  unfold hasKeyP at h
  cases hk : keyedIn x with
  | none => rw [hk] at h; cases h
  | some r =>
    obtain ⟨t, ents, ns⟩ := r
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨k, rfl, rfl, hE, hns⟩ := keyedIn_some x t ents ns hk
    rw [keyedV, Den_has_key hd k ns ents hE hns, toV_tv]

end table

set_option maxRecDepth 4000 in
/-- dedupTable holds the keyed lookup's definitions of lambda/base as written. -/
theorem keyedTable_defs : KeyedDefs dedupTable := by
  refine ⟨dedupTable_defs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [dedupTable, coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

/-- dedupTable meets CoreDefs: lambda/base's definitions as written answer the core's primitives, the keyed lookup
among them. -/
theorem dedupTable_core : CoreDefs dedupTable :=
  ⟨dedupTable_defs.toBaseDefs, keyedD_of keyedTable_defs, atKeyD_of keyedTable_defs, hasKeyD_of keyedTable_defs⟩

/-- The app's create, closing: its meaning under lambda's own mu (Den, with no fuel bound) over dedupTable, where
VerdictsFit holds of the model of the entered facts and each aggregate's fold answers on each of its groups (createW_mu
with dedupSpec). -/
theorem createW_lambda (reg : Reg) (S : CSchema) (hS : WF S) (P I : List Fact) (h : PosOn S.mcPos (P ++ I))
    (hR : VerdictsFit S (modelSpec S (entered S.lv (P ++ I)))) (hA : answersSpec S (entered S.lv (P ++ I)) = true) :
    Den dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (createWSpec S P I).toV :=
  createW_mu dedupTable_core (dedupSpec dedupTable_defs) S hS P I h hR hA

/-- The verdict over a relation, its meaning under lambda's own mu (Den, with no fuel bound) over dedupTable, for a
relation of fewer than 2^63 - 1 facts whose facts hold every key role (compileUCr_mu with dedupSpec). -/
theorem compileUCr_lambda (reg : Reg) (P : List Fact) (ft : String) (ks : List Nat)
    (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) (hR : (ofType P ft).length < 2 ^ 63 - 1) :
    Den dedupTable reg (compileUCr ks).toV (relObj (ofType P ft)).toV = some (tv (ucSpec P ft ks).isEmpty).toV :=
  compileUCr_mu dedupTable_core (dedupSpec dedupTable_defs) P ft ks h hR

end Core
