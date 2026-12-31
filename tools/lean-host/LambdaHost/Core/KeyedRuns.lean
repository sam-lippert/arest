import LambdaHost.Core.RunsCost
import LambdaHost.Core.TextCost
import LambdaHost.Core.Keyed
/-
THE KEYED LOOKUP, UNDER THE MU. lambda/base keys rows once (theta:keyed) into the function from a key's text to its
rows, as an object the mu applies by metacomposition (Backus 13.3.2), and applies it to a key's text (theta:at_key,
theta:has_key); Core.FP states what each answers (keyedP, atKeyP, hasKeyP) and Core.Keyed what that is. This file proves
that lambda/base's definitions, as Core.Tables reads them, answer the same, and in how many steps: a leaf 11 or 13
(k_leaf), a condition over halves 7 beside the half it takes (k_past), so a lookup in the function of n rows' keys at
most 13 and 7 for each binary digit of n (lookK_tree), and theta:tree over n leaves 181n - 150 (k_tree). With the key's
text (vtK) theta:at_key takes 13 steps more (k_at_key) and theta:has_key 17 (k_has_key), whatever number of rows it
finds. theta:keyed takes its rows' texts and one sort beside a number of steps for each row (k_keyed, keyedK).

So dedupTable meets CoreDefs (dedupTable_core), and the app's create and the verdict over a relation are stated over it
(createW_lambda, compileUCr_lambda). The rows are fewer than 2^62, the bound keyedP holds them to, so each + the places
are counted by stays within the mu's numbers.
-/

namespace Core
open Mu Algebra

/-- The definitions the keyed lookup reads, besides theta:dedup's: lambda/base's as written. -/
structure KeyedDefs (defs : Defs) : Prop extends DedupDefs defs where
  past : defs["theta:past"]? = some L.«theta:past»
  leaf : defs["theta:leaf"]? = some L.«theta:leaf»
  tree : defs["theta:tree"]? = some L.«theta:tree»
  node : defs["theta:node"]? = some L.«theta:node»
  keyed : defs["theta:keyed"]? = some L.«theta:keyed»
  at_key : defs["theta:at_key"]? = some L.«theta:at_key»
  has_key : defs["theta:has_key"]? = some L.«theta:has_key»

theorem past_body : L.«theta:past» = lam% S(A("COMP"), A("le"), N(2), A("distr")) := rfl
theorem leaf_body : L.«theta:leaf» = lam% S(A("COMP"), S(A("COND"), S(A("COMP"), A("eq"), N(2)),
    S(A("COMP"), N(1), N(3)), K(PHI())), A("distr")) := rfl
theorem tree_body : L.«theta:tree» = lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), N(3), K(N(1)))),
    S(A("COMP"), A("apply"), S(A("CONS"), N(2), N(1))), S(A("COMP"), A("theta:node"), S(A("CONS"), N(1), N(2), N(3),
    S(A("COMP"), A("/"), S(A("CONS"), N(3), K(N(2))))))) := rfl
def midV : V := lam% S(A("COMP"), A("+"), S(A("CONS"), N(2), N(4)))
def nodeT : V := .q #[.s "COMP", .n 2, .s "apply", .q #[.s "CONS", midV, .n 1]]
def nodeR : V := .q #[.s "COMP", .s "theta:tree", .q #[.s "CONS", .n 1, midV,
  lam% S(A("COMP"), A("-"), S(A("CONS"), N(3), N(4)))]]
def nodeL : V := lam% S(A("COMP"), A("theta:tree"), S(A("CONS"), N(1), N(2), N(4)))
theorem node_body : L.«theta:node» = .q #[.s "CONS", lam% K(A("COND")),
    .q #[.s "CONS", lam% K(A("theta:past")), nodeT], nodeR, nodeL] := rfl
/-- A row beside the text of its first, as theta:keyed pairs them. -/
def keyedA : V := lam% S(A("CONS"), S(A("COMP"), A("rmap:vtext"), A("apply")), N(2))
/-- A run of such pairs as a leaf. -/
def leafA : V := lam% S(A("CONS"), K(A("theta:leaf")), S(A("COMP"), N(1), N(1)), S(A("ALPHA"), N(2)))
def treeA : V := lam% S(A("COND"), A("null"), K(S(A("CONST"), PHI())), S(A("COMP"), A("theta:tree"), S(A("CONS"),
  A("id"), K(N(1)), A("length"))))
theorem keyed_body : L.«theta:keyed» = .q #[.s "COMP", treeA, .q #[.s "ALPHA", leafA], .s "rmap:runs", .s "rmap:msort",
    .q #[.s "ALPHA", keyedA], .s "distl"] := rfl
theorem at_key_body : L.«theta:at_key» =
    lam% S(A("COMP"), A("apply"), S(A("CONS"), N(2), S(A("COMP"), A("rmap:vtext"), N(1)))) := rfl
theorem has_key_body : L.«theta:has_key» = lam% S(A("COMP"), A("not"), A("null"), A("theta:at_key")) := rfl

/-! ## The function theta:keyed answers, applied to a text -/

/-- One answer in one count, however the count is added up. -/
theorem in_steps {v : V} {a b : Nat} (h : a = b) : some (v, a) = some (v, b) := by rw [h]

/-- The steps the function takes at the text t: 7 for each condition it asks, and a leaf's 11 where the text is the
leaf's, 13 where it is not. -/
def lookK (t : String) : Obj → Nat
  | .q [.a _, .q [.a _, .a k], r, l] => 7 + if compare k t != .gt then lookK t r else lookK t l
  | .q [.a _, .a k, .q _] => if k = t then 11 else 13
  | _ => 5

/-- The conditions asked over n leaves, at most: the halvings that leave one of n. -/
theorem passes_mono {a b : Nat} (h : a ≤ b) : passes a ≤ passes b := by
  unfold passes
  split
  · exact Nat.zero_le _
  · rw [ite_eq_right (by omega)]
    have h1 := Nat.log2_self_le (n := a - 1) (by omega)
    have h2 := Nat.lt_log2_self (n := b - 1)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (show 2 ^ (a - 1).log2 < 2 ^ ((b - 1).log2 + 1) by omega)
    omega

/-- The function of n leaves takes at most 13 steps and 7 for each halving that leaves one of n. -/
theorem lookK_tree (t : String) (gs : List (String × List Obj)) : lookK t (treeO gs) ≤ 13 + 7 * passes gs.length := by
  induction hn : gs.length using Nat.strongRecOn generalizing gs with
  | ind n ih =>
  match gs, hn with
  | [], _ => rw [treeO, lookK] <;> first | omega | (intros; simp_all)
  | [g], _ => rw [treeO, leafO, lookK]; split <;> omega
  | g :: g' :: r, hn =>
    have hlen : r.length + 2 = n := by simpa using hn
    rw [treeO, nodeO, lookK, passes_half n (by omega)]
    have hR := ih ((g :: g' :: r).drop ((r.length + 2) / 2)).length (by simp; omega) _ rfl
    have hL := ih ((g :: g' :: r).take ((r.length + 2) / 2)).length (by simp; omega) _ rfl
    have mR := passes_mono (a := ((g :: g' :: r).drop ((r.length + 2) / 2)).length) (b := (n + 1) / 2) (by simp; omega)
    have mL := passes_mono (a := ((g :: g' :: r).take ((r.length + 2) / 2)).length) (b := (n + 1) / 2) (by simp; omega)
    split <;> omega

section look
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

theorem k_le_s (a b : String) :
    DenK defs reg (.s "le") (.q #[.s a, .s b]) = some (Mu.tv (compare a b != .gt), 1) := by
  rw [kP hd.le (by decide), Den_le_s hd.toDedupDefs]; rfl

/-- theta:past: 6 steps. -/
theorem k_past (k t : String) : DenK defs reg (.q #[.s "theta:past", .s k]) (.s t) =
    some (Mu.tv (compare k t != .gt), 6) := by
  have hr := k_distr hd.toDedupDefs (reg := reg) [.s "theta:past", .s k] (.s t)
  rw [show V.q #[.s "theta:past", .s k] = V.q (.s "theta:past" :: [.s k]).toArray from rfl, kMeta hd.past,
    kD hd.past, past_body, kC hd.base]
  simp only [Steps.compR, hr, List.map_cons, List.map_nil, kN2, k_le_s hd, Option.bind_some, Option.map_some]

/-- theta:leaf: 11 steps at its own text and 13 at another. -/
theorem k_leaf (k t : String) (rows : List V) : DenK defs reg (.q #[.s "theta:leaf", .s k, .q rows.toArray]) (.s t) =
    some (.q (if k = t then rows else []).toArray, if k = t then 11 else 13) := by
  have hr := k_distr hd.toDedupDefs (reg := reg) [.s "theta:leaf", .s k, .q rows.toArray] (.s t)
  have hq : veq (.s k) (.s t) = decide (k = t) := by rw [Bool.eq_iff_iff]; simp [veq]
  rw [show V.q #[.s "theta:leaf", .s k, .q rows.toArray] = V.q (.s "theta:leaf" :: [.s k, .q rows.toArray]).toArray
    from rfl, kMeta hd.leaf, kD hd.leaf, leaf_body, kC hd.base]
  simp only [Steps.compR, hr, List.map_cons, List.map_nil, Option.bind_some, kIf hd.base, kC hd.base, kN2,
    k_eq hd.toDedupDefs, hq, Option.map_some, isT_tv]
  by_cases h : k = t
  · simp only [h, decide_true, ite_true, kN3, kN1, Option.bind_some, Option.map_some]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, kK hd.base, Option.map_some]
    rfl

/-- An object of the shape theta:keyed answers, applied to a text, answers what lookO says of it in lookK steps. -/
theorem k_look (t : String) (ix : Obj) : ∀ v, lookO t ix = some v →
    DenK defs reg ix.toV (.s t) = some (v.toV, lookK t ix) := by
  induction hn : sizeOf ix using Nat.strongRecOn generalizing ix with
  | ind n ih =>
  intro v h
  unfold lookO at h
  split at h
  · rename_i h1 h2 k r l
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [toV_q, List.map_cons, List.map_nil, toV_a]
      rw [show (V.q [V.s "COND", V.q [V.s "theta:past", V.s k].toArray, r.toV, l.toV].toArray) =
        V.q #[.s "COND", V.q #[.s "theta:past", .s k], r.toV, l.toV] from rfl, kIf hd.base, k_past hd, Option.bind_some,
        isT_tv, lookK]
      split at h
      · rename_i ht
        simp only [ht, ite_true]
        rw [ih _ (by subst hn; simp; omega) r rfl v h]
        rfl
      · rename_i ht
        simp only [ht, ite_false, Bool.false_eq_true]
        rw [ih _ (by subst hn; simp; omega) l rfl v h]
        rfl
    · cases h
  · rename_i h1 k rows
    split at h
    · rename_i hc
      subst hc
      injection h with h
      subst h
      simp only [toV_q, List.map_cons, List.map_nil, toV_a, lookK]
      rw [show (V.q [V.s "theta:leaf", V.s k, V.q (rows.map Obj.toV).toArray].toArray) =
        V.q #[.s "theta:leaf", .s k, .q (rows.map Obj.toV).toArray] from rfl, k_leaf hd]
      by_cases hk : k = t <;> simp [hk]
    · cases h
  · rename_i h1
    split at h
    · rename_i hc
      subst hc
      injection h with h
      subst h
      exact kK hd.base _ _
    · cases h
  · cases h

/-- theta:at_key: the function applied to the key's text, 14 steps beside its own and the text's. -/
theorem k_at_key (k ix v : Obj) (h : lookO (DS.vt k) ix = some v) :
    DenK defs reg (.s "theta:at_key") (Obj.q [k, ix]).toV = some (v.toV, 14 + vtK k + lookK (DS.vt k) ix) := by
  have hl := k_look hd (reg := reg) (DS.vt k) ix v h
  rw [kD hd.at_key, at_key_body, toV_q]
  simp only [List.map_cons, List.map_nil, kC hd.base, kS hd.base, Steps.compR, seqK, kN1, kN2,
    k_vtext hd.toDedupDefs, k_apply hd.toDedupDefs, hl, Option.bind_some, Option.map_some, List.length_cons,
    List.length_nil]
  congr 2
  omega

/-- theta:has_key: whether that answers a row, 4 steps more. -/
theorem k_has_key (k ix v : Obj) (rows : List Obj) (h : lookO (DS.vt k) ix = some (.q rows))
    (hv : v = tv !rows.isEmpty) :
    DenK defs reg (.s "theta:has_key") (Obj.q [k, ix]).toV = some (v.toV, 18 + vtK k + lookK (DS.vt k) ix) := by
  subst hv
  rw [kD hd.has_key, has_key_body, kC hd.base]
  simp only [Steps.compR, k_at_key hd k ix _ h, Option.bind_some]
  simp only [toV_q rows, k_null hd.toDedupDefs, k_not hd.toDedupDefs, Option.bind_some, Option.map_some,
    List.isEmpty_map, toV_tv]
  exact in_steps (by omega)

end look

/-! ## theta:tree -/

/-- A leaf as the mu's value. -/
abbrev leafV (g : String × List Obj) : V := (leafO g).toV

section tree
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

/-- theta:tree over a part of the leaves, one or more: the function of those leaves (treeO), in 181 steps for each and
150 fewer. -/
theorem k_tree (gs : List (String × List Obj)) (hE : gs.length < 2 ^ 62) :
    ∀ (n : Nat) (pre mid post : List (String × List Obj)), gs = pre ++ mid ++ post → mid.length = n → 1 ≤ n →
      DenK defs reg (.s "theta:tree")
          (.q #[.q (gs.map leafV).toArray, .n ((pre.length + 1 : Nat) : Int), .n (n : Int)]) =
        some ((treeO mid).toV, 181 * n - 150) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro pre mid post hgs hmid h1
  have hlen : gs.length = pre.length + mid.length + post.length := by rw [hgs]; simp [Nat.add_assoc]
  have ht : DenK defs reg (lam% S(A("COMP"), A("eq"), S(A("CONS"), N(3), K(N(1)))))
      (.q #[.q (gs.map leafV).toArray, .n ((pre.length + 1 : Nat) : Int), .n (n : Int)]) =
      some (Mu.tv (decide (n = 1)), 16) := by
    have hq : veq (.n (n : Int)) (.n 1) = decide (n = 1) := by
      by_cases h : n = 1 <;> simp [veq, h]
      omega
    simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN3, k_eq hd.toDedupDefs, hq, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil]
  rw [kD hd.tree, tree_body, kIf hd.base, ht, Option.bind_some, isT_tv]
  by_cases hn1 : n = 1
  · obtain ⟨g, rfl⟩ : ∃ g, mid = [g] := List.length_eq_one_iff.mp (hmid.trans hn1)
    have hp := k_place hd.toDedupDefs (reg := reg) (gs.map leafV) (pre.length + 1) (by omega) (by simp; omega)
    have hg : (gs.map leafV)[pre.length + 1 - 1]'(by simp; omega) = leafV g := by
      simp [hgs, List.getElem_append]
    rw [hg] at hp
    subst hn1
    rw [treeO]
    simp only [decide_true, ite_true, kC hd.base, kS hd.base, Steps.compR, seqK, kN1, kN2, hp, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil]
  · have hdiv := k_half hd.toDedupDefs (reg := reg) n (by simp only [MAX]; omega)
    have hst : DenK defs reg (lam% S(A("CONS"), N(1), N(2), N(3), S(A("COMP"), A("/"), S(A("CONS"), N(3), K(N(2)))))) 
        (.q #[.q (gs.map leafV).toArray, .n ((pre.length + 1 : Nat) : Int), .n (n : Int)]) =
        some (.q #[.q (gs.map leafV).toArray, .n ((pre.length + 1 : Nat) : Int), .n (n : Int),
          .n ((n / 2 : Nat) : Int)], 29) := by
      simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN1, kN2, kN3, hdiv, Option.bind_some,
        Option.map_some, List.length_cons, List.length_nil]
    generalize hh : n / 2 = h at hst
    have hplus : DenK defs reg (.s "+") (.q #[.n ((pre.length + 1 : Nat) : Int), .n (h : Int)]) =
        some (.n ((pre.length + h + 1 : Nat) : Int), 1) := by
      rw [k_plus hd.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
      congr 3; omega
    have hminus : DenK defs reg (.s "-") (.q #[.n (n : Int), .n (h : Int)]) = some (.n ((n - h : Nat) : Int), 1) := by
      rw [k_minus hd.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
      congr 3; omega
    generalize hx : V.q #[.q (gs.map leafV).toArray, .n ((pre.length + 1 : Nat) : Int), .n (n : Int), .n (h : Int)] = x
      at hst
    have s1 : DenK defs reg (.n 1) x = some (.q (gs.map leafV).toArray, 1) := by rw [← hx]; exact kN1 _ _
    have s2 : DenK defs reg (.n 2) x = some (.n ((pre.length + 1 : Nat) : Int), 1) := by rw [← hx]; exact kN2 _ _ _
    have s3 : DenK defs reg (.n 3) x = some (.n (n : Int), 1) := by rw [← hx]; exact kN3 _ _ _ _
    have s4 : DenK defs reg (.n 4) x = some (.n (h : Int), 1) := by rw [← hx]; exact kN4 _ _ _ _ _
    have hmid4 : DenK defs reg midV x = some (.n ((pre.length + h + 1 : Nat) : Int), 12) := by
      simp only [midV, kC hd.base, kS hd.base, Steps.compR, seqK, s2, s4, hplus, Option.bind_some, Option.map_some,
        List.length_cons, List.length_nil]
    have hhm : h < mid.length := by omega
    have htd : mid.take h ++ mid.drop h = mid := List.take_append_drop h mid
    have hR := ih (n - h) (by omega) (pre ++ mid.take h) (mid.drop h) post
      (by rw [hgs]; simp only [List.append_assoc]; rw [← List.append_assoc (mid.take h), htd])
      (by simp; omega) (by omega)
    have hL := ih h (by omega) pre (mid.take h) (mid.drop h ++ post)
      (by rw [hgs]; simp only [List.append_assoc]; rw [← List.append_assoc (mid.take h), htd])
      (by simp; omega) (by omega)
    rw [show (pre ++ mid.take h).length + 1 = pre.length + h + 1 by simp; omega] at hR
    have hp := k_place hd.toDedupDefs (reg := reg) (gs.map leafV) (pre.length + h + 1) (by omega) (by simp; omega)
    have hg : (gs.map leafV)[pre.length + h + 1 - 1]'(by simp; omega) = leafV (mid[h]'hhm) := by
      simp [hgs, List.getElem_append, hhm]
    rw [hg] at hp
    have hT : DenK defs reg nodeT x = some (.s (mid[h]'hhm).1, 25) := by
      have h2 : DenK defs reg (.n 2) (leafV (mid[h]'hhm)) = some (.s (mid[h]'hhm).1, 1) := kN2 _ _ _
      simp only [nodeT, kC hd.base, kS hd.base, Steps.compR, seqK, hmid4, s1, hp, h2, Option.bind_some, Option.map_some,
        List.length_cons, List.length_nil]
    have hRR : DenK defs reg nodeR x = some ((treeO (mid.drop h)).toV, 35 + (181 * (n - h) - 150)) := by
      simp only [nodeR, kC hd.base, kS hd.base, Steps.compR, seqK, hmid4, s1, s3, s4, hminus, hR, Option.bind_some,
        Option.map_some, List.length_cons, List.length_nil]
      exact in_steps (by omega)
    have hLL : DenK defs reg nodeL x = some ((treeO (mid.take h)).toV, 13 + (181 * h - 150)) := by
      simp only [nodeL, kC hd.base, kS hd.base, Steps.compR, seqK, s1, s2, s4, hL, Option.bind_some, Option.map_some,
        List.length_cons, List.length_nil]
      exact in_steps (by omega)
    have hN : DenK defs reg (.s "theta:node") x =
        some (V.q #[.s "COND", .q #[.s "theta:past", .s (mid[h]'hhm).1], (treeO (mid.drop h)).toV,
          (treeO (mid.take h)).toV], 102 + (181 * (n - h) - 150) + (181 * h - 150)) := by
      rw [kD hd.node, node_body]
      simp only [kS hd.base, kK hd.base, seqK, hT, hRR, hLL, Option.bind_some, Option.map_some, List.length_cons,
        List.length_nil]
      exact in_steps (by omega)
    have htree : (treeO mid).toV = V.q #[.s "COND", .q #[.s "theta:past", .s (mid[h]'hhm).1], (treeO (mid.drop h)).toV,
        (treeO (mid.take h)).toV] := by
      match mid, hmid, hhm with
      | [], hmid, _ => simp at hmid; omega
      | [_], hmid, _ => simp at hmid; omega
      | g :: g' :: r, hmid, hhm =>
        have hr : (r.length + 2) / 2 = h := by simp at hmid; omega
        rw [treeO, hr, nodeO, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhm, Option.getD_some]
        simp only [toV_q, List.map_cons, List.map_nil, toV_a]
    simp only [hn1, decide_false, Bool.false_eq_true, ite_false, kC hd.base, Steps.compR, hst, hN, Option.bind_some,
      Option.map_some, htree]
    exact in_steps (by omega)

end tree

/-! ## theta:keyed -/

/-- The text a row is ordered by, as the keyed order reads it from its value, and the row as the mu's value. -/
def encE (e : String × Obj) : V := .q #[.s e.1, e.2.toV]

/-- The steps of the text a row is keyed by, its first's. -/
def rowTextK : Obj → Nat
  | .q (k :: _) => vtK k
  | _ => 0

/-- The most steps rmap:msort takes at n members (k_msort). -/
def sortK (n : Nat) : Nat := 26 + 690 * n + (n.log2 + 1) * (636 + 195 * n)

/-- The most steps theta:keyed takes at rows keyed by their first: their firsts' texts, one sort, one cut into runs, and
213 for each row. -/
def keyedK (rows : List Obj) : Nat :=
  26 + 213 * rows.length + (rows.map rowTextK).sum + sortK rows.length + runsK rows.length

theorem keyEnt_some (r : Obj) (e : String × Obj) (h : keyEnt r = some e) :
    ∃ k rest, r = .q (k :: rest) ∧ e = (DS.vt k, .q (k :: rest)) := by
  match r, h with
  | .q (k :: rest), h => exact ⟨k, rest, rfl, by simp [keyEnt] at h; exact h.symm⟩

theorem keyEnt_length : ∀ (rows : List Obj) (es : List (String × Obj)), rows.mapM keyEnt = some es →
    es.length = rows.length
  | [], es, h => by simp at h; subst h; rfl
  | r :: rows, es, h => by
    rw [List.mapM_cons] at h
    cases he : keyEnt r with
    | none => simp [he] at h
    | some e =>
      cases hr : rows.mapM keyEnt with
      | none => simp [he, hr] at h
      | some es' =>
        simp [he, hr] at h
        subst h
        simp [keyEnt_length rows es' hr]

theorem runsL_map {β γ : Type} (same : β → β → Bool) (same' : γ → γ → Bool) (f : β → γ)
    (h : ∀ a b, same' (f a) (f b) = same a b) :
    ∀ l : List β, DS.runsL same' (l.map f) = (DS.runsL same l).map (·.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := runsL_map same same' f h (b :: l)
    simp only [List.map_cons] at ih
    simp only [List.map_cons, DS.runsL, h, ih]
    split
    · cases DS.runsL same (b :: l) <;> rfl
    · rfl

section keyed
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

theorem k_keyEnt (r : Obj) (e : String × Obj) (h : keyEnt r = some e) :
    DenK defs reg keyedA (Obj.q [.n 1, r]).toV = some (encE e, 12 + rowTextK r) := by
  obtain ⟨k, rest, rfl, rfl⟩ := keyEnt_some r e h
  have hv := k_vtext hd.toDedupDefs (reg := reg) k
  have ha : DenK defs reg (.s "apply") (V.q (V.n 1 :: V.q (k.toV :: Obj.toVL rest).toArray :: []).toArray) =
      some (k.toV, 2) := by
    have := k_apply hd.toDedupDefs (reg := reg) (.n 1) (V.q (k.toV :: Obj.toVL rest).toArray)
    rw [kN1] at this
    exact this
  have hx : (Obj.q [.n 1, .q (k :: rest)]).toV = V.q (V.n 1 :: V.q (k.toV :: Obj.toVL rest).toArray :: []).toArray := by
    simp [Obj.toV, Obj.toVL]
  rw [hx]
  simp only [keyedA, kS hd.base, kC hd.base, Steps.compR, seqK, kN2, ha, hv, Option.bind_some, Option.map_some,
    List.length_cons, List.length_nil, rowTextK]
  congr 1
  refine Prod.ext ?_ (by simp only; omega)
  simp [encE, Obj.toV, Obj.toVL]

theorem k_keyRows : ∀ (rows : List Obj) (es : List (String × Obj)), rows.mapM keyEnt = some es →
    seqK (DenK defs reg keyedA) (rows.map fun r => (Obj.q [.n 1, r]).toV) =
      some (es.map encE, 12 * rows.length + (rows.map rowTextK).sum)
  | [], es, h => by simp at h; subst h; rfl
  | r :: rows, es, h => by
    rw [List.mapM_cons] at h
    cases he : keyEnt r with
    | none => simp [he] at h
    | some e =>
      cases hr : rows.mapM keyEnt with
      | none => simp [he, hr] at h
      | some es' =>
        simp [he, hr] at h
        subst h
        simp only [List.map_cons, seqK, k_keyEnt hd r e he, k_keyRows rows es' hr, Option.bind_some, Option.map_some,
          List.length_cons, List.sum_cons]
        congr 2
        omega

/-- A run of pairs as a leaf: 18 steps and one for each pair. -/
theorem k_leafA (r : List (String × Obj)) (hr : r ≠ []) :
    DenK defs reg leafA (.q (r.map encE).toArray) = some (leafV (leafOf r), 18 + r.length) := by
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hr
  have h2 : seqK (DenK defs reg (.n 2)) ((e :: es).map encE) =
      some ((e :: es).map fun e => e.2.toV, 1 * (e :: es).length) := by
    rw [seqK_map]
    exact seqK_const _ _ 1 _ fun x _ => kN2 _ _ _
  have h1 : DenK defs reg (.n 1) (.q ((e :: es).map encE).toArray) = some (encE e, 1) := kN1 _ _
  have h1' : DenK defs reg (.n 1) (encE e) = some (.s e.1, 1) := kN1 _ _
  simp only [leafA, kS hd.base, kC hd.base, kA hd.base, kK hd.base, Steps.compR, seqK, h1, h1', h2, Option.bind_some,
    Option.map_some, List.length_cons, List.length_nil]
  refine congrArg some (Prod.ext ?_ (by simp only; omega))
  simp [leafV, leafO, leafOf, Function.comp_def]

/-- theta:keyed of rows, fewer than 2^62, by any key: the function from a text to the rows it is the key's text of, where
the key of each row is found and its text made in c steps for all of them. -/
theorem k_keyedBy (key : Obj) (rows : List Obj) (es : List (String × Obj)) (c : Nat) (hlen : es.length = rows.length)
    (hk : seqK (DenK defs reg keyedA) (rows.map fun r => (Obj.q [key, r]).toV) = some (es.map encE, c))
    (hn : rows.length < 2 ^ 62) :
    Within defs reg (.s "theta:keyed") (Obj.q [key, .q rows]).toV (treeO (groupsL (DS.isort leE es))).toV
      (26 + 201 * rows.length + c + sortK rows.length + runsK rows.length) := by
  have hl : DenK defs reg (.s "distl") (Obj.q [key, .q rows]).toV =
      some ((Obj.q (rows.map fun z => .q [key, z])).toV, 1) := by
    rw [kP hd.distl (by decide), Den_distl hd.toBaseDefs]; rfl
  have hA : DenK defs reg (.q #[.s "ALPHA", keyedA]) (Obj.q (rows.map fun z => .q [key, z])).toV =
      some (.q (es.map encE).toArray, 1 + c) := by
    rw [toV_q, kA hd.base, List.toList_toArray, List.map_map]
    rw [show (Obj.toV ∘ fun z => Obj.q [key, z]) = fun r => (Obj.q [key, r]).toV from rfl, hk]
    rfl
  have hc : Cmp (defs := defs) (reg := reg) (fun v => V.s (keyS v)) leV (es.map encE) := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    refine ⟨by simp [encE, keyS, select], by simp [encE, keyS, select], ?_⟩
    rw [Den_le_s hd.toDedupDefs]; rfl
  obtain ⟨cs, hs, hscle⟩ := k_msort hd.toDedupDefs (reg := reg) (fun v => V.s (keyS v)) leV (es.map encE) hc
    (by simp [hlen]; omega)
    (fun a b h => Keyed.leE_tot (keyS a, .n 0) (keyS b, .n 0) h)
    (fun a b c h₁ h₂ => Keyed.leE_trans (keyS a, .n 0) (keyS b, .n 0) (keyS c, .n 0) h₁ h₂)
  rw [DS.isort_map (le := leE) encE (fun a b => rfl)] at hs
  rw [List.length_map, hlen] at hscle
  generalize hS : DS.isort leE es = srt at hs ⊢
  have hsl : srt.length = rows.length := by rw [← hS, (DS.isort_perm _).length_eq, hlen]
  obtain ⟨cr, hr, hrcle⟩ := k_runs hd.toDedupDefs (reg := reg) (fun v => V.s (keyS v)) (srt.map encE)
    (by simp [hsl]; omega) (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      simp [encE, keyS, select])
  rw [runsL_map sameE _ encE (fun a b => by simp [sameK, encE, keyS, veq, sameE]), encR, List.map_map] at hr
  rw [List.length_map, hsl] at hrcle
  have hne := runsL_ne sameE srt
  have hrl := runsL_length sameE srt
  have hfl := congrArg List.length (runsL_flatten sameE srt)
  have hgl : (groupsL srt).length = (DS.runsL sameE srt).length := by simp [groupsL]
  have hleaves : seqK (DenK defs reg leafA) ((DS.runsL sameE srt).map
      ((fun r : List V => V.q r.toArray) ∘ fun r => r.map encE)) =
      some ((groupsL srt).map leafV, ((DS.runsL sameE srt).map fun r => 18 + r.length).sum) := by
    rw [seqK_map, groupsL, List.map_map]
    exact seqK_each _ _ _ _ fun r hr => k_leafA hd r (hne r hr).1
  have hsum : ∀ L : List (List (String × Obj)), (L.map fun r => 18 + r.length).sum =
      18 * L.length + L.flatten.length := by
    intro L
    induction L with
    | nil => rfl
    | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.length_append, ih]
      omega
  rw [hsum, hfl, ← hgl, hsl] at hleaves
  rw [← hgl, hsl] at hrl
  have hT : Within defs reg treeA (.q ((groupsL srt).map leafV).toArray) (treeO (groupsL srt)).toV
      (20 + 181 * (groupsL srt).length) := by
    generalize groupsL srt = gs at hrl
    cases gs with
    | nil =>
      refine ⟨1 + 1 + 5, ?_, by omega⟩
      rw [treeA, kIf hd.base]
      have := k_null hd.toDedupDefs (reg := reg) []
      rw [List.map_nil, this]
      simp only [List.isEmpty_nil, isT_tv, Option.bind_some, ite_true, kK hd.base, Option.map_some]
      rw [treeO]; rfl
    | cons g gs =>
      have ht : DenK defs reg (.s "theta:tree") (.q #[.q ((g :: gs).map leafV).toArray, .n 1,
          .n ((g :: gs).length : Int)]) = some ((treeO (g :: gs)).toV, 181 * (g :: gs).length - 150) :=
        k_tree hd (reg := reg) (g :: gs) (by omega) (g :: gs).length [] (g :: gs) [] (by simp) rfl (by simp)
      have hL := k_length hd.toDedupDefs (reg := reg) ((g :: gs).map leafV)
      rw [List.length_map] at hL
      have hN := k_null hd.toDedupDefs (reg := reg) ((g :: gs).map leafV)
      have he : ((g :: gs).map leafV).isEmpty = false := rfl
      generalize (g :: gs).map leafV = ls at ht hL hN he ⊢
      generalize (g :: gs).length = m at ht hL ⊢
      refine ⟨1 + 1 + (1 + (0 + 16 + (181 * m - 150))), ?_, by omega⟩
      have hs : DenK defs reg (lam% S(A("CONS"), A("id"), K(N(1)), A("length"))) (.q ls.toArray) =
          some (.q #[.q ls.toArray, .n 1, .n (m : Int)], 16) := by
        simp only [kS hd.base, kK hd.base, kId hd.base, seqK, hL, Option.bind_some, Option.map_some, List.length_cons,
          List.length_nil]
      rw [treeA, kIf hd.base, hN, he]
      simp only [isT_tv, Option.bind_some, Bool.false_eq_true, ite_false, kC hd.base, Steps.compR, hs, ht,
        Option.map_some]
  obtain ⟨ct, hct, hctle⟩ := hT
  refine ⟨1 + (1 + (0 + 1 + (1 + c) + cs + cr +
    (1 + (18 * (groupsL srt).length + rows.length)) + ct)), ?_, ?_⟩
  · rw [kD hd.keyed, keyed_body, kC hd.base]
    simp only [Steps.compR, hl, hA, hs, hr, kA hd.base, hleaves, hct, Option.bind_some, Option.map_some]
  · unfold sortK
    omega

/-- theta:keyed of rows keyed by their first, fewer than 2^62: the function from a text to the rows it is the first's
text of (keyedP), in at most keyedK steps. -/
theorem k_keyed (rows : List Obj) (es : List (String × Obj)) (hm : rows.mapM keyEnt = some es)
    (hn : rows.length < 2 ^ 62) :
    Within defs reg (.s "theta:keyed") (Obj.q [.n 1, .q rows]).toV (treeO (groupsL (DS.isort leE es))).toV
      (keyedK rows) := by
  obtain ⟨c, h, hle⟩ := k_keyedBy hd (.n 1) rows es _ (keyEnt_length rows es hm) (k_keyRows hd rows es hm) hn
  exact ⟨c, h, by unfold keyedK; omega⟩

/-- theta:keyed of objects by themselves: the function from a text to the objects it is the text of. -/
theorem k_keyedSelf (rows : List Obj) (hn : rows.length < 2 ^ 62) :
    ∃ n, Within defs reg (.s "theta:keyed") (Obj.q [.a "id", .q rows]).toV
      (treeO (groupsL (DS.isort leE (rows.map fun r => (DS.vt r, r))))).toV n := by
  have one : ∀ r : Obj, ∃ c, DenK defs reg keyedA (Obj.q [.a "id", r]).toV = some (encE (DS.vt r, r), c) := by
    intro r
    have hv := k_vtext hd.toDedupDefs (reg := reg) r
    have ha : DenK defs reg (.s "apply") (V.q (V.s "id" :: r.toV :: []).toArray) = some (r.toV, 2) := by
      have := k_apply hd.toDedupDefs (reg := reg) (.s "id") r.toV
      rw [kId hd.base] at this
      exact this
    have hx : (Obj.q [.a "id", r]).toV = V.q (V.s "id" :: r.toV :: []).toArray := by simp [Obj.toV, Obj.toVL]
    rw [hx]
    simp only [keyedA, kS hd.base, kC hd.base, Steps.compR, seqK, kN2, ha, hv, Option.bind_some, Option.map_some]
    exact ⟨_, rfl⟩
  have all : ∀ rows : List Obj, ∃ c, seqK (DenK defs reg keyedA) (rows.map fun r => (Obj.q [.a "id", r]).toV) =
      some ((rows.map fun r => (DS.vt r, r)).map encE, c) := by
    intro rows
    induction rows with
    | nil => exact ⟨0, rfl⟩
    | cons r rows ih =>
      obtain ⟨a, ha⟩ := one r
      obtain ⟨b, hb⟩ := ih
      simp only [List.map_cons, seqK, ha, hb, Option.bind_some, Option.map_some]
      exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := all rows
  exact ⟨_, k_keyedBy hd (.a "id") rows _ c (by simp) hc hn⟩

end keyed

/-! ## The keyed lookup over lambda/base -/

section table
variable {defs : Defs} {reg : Reg} (hd : KeyedDefs defs)
include hd

/-- The steps of the keyed lookups, at any operand keyedP, atKeyP and hasKeyP answer. -/
theorem k_keyedP (x v : Obj) (h : keyedP x = some v) :
    ∃ rows, x = .q [.n 1, .q rows] ∧ Within defs reg (.s "theta:keyed") x.toV v.toV (keyedK rows) := by
  unfold keyedP at h
  split at h
  · rename_i rows
    split at h
    · rename_i hn
      cases hm : rows.mapM keyEnt with
      | none => rw [hm] at h; cases h
      | some es =>
        rw [hm, Option.map_some] at h
        injection h with h
        subst h
        exact ⟨rows, rfl, k_keyed hd rows es hm hn⟩
    · cases h
  · cases h

theorem k_atKeyP (x v : Obj) (h : atKeyP x = some v) :
    ∃ k ix, x = .q [k, ix] ∧
      DenK defs reg (.s "theta:at_key") x.toV = some (v.toV, 14 + vtK k + lookK (DS.vt k) ix) := by
  unfold atKeyP at h
  split at h
  · exact ⟨_, _, rfl, k_at_key hd _ _ v h⟩
  · cases h

theorem k_hasKeyP (x v : Obj) (h : hasKeyP x = some v) :
    ∃ k ix, x = .q [k, ix] ∧
      DenK defs reg (.s "theta:has_key") x.toV = some (v.toV, 18 + vtK k + lookK (DS.vt k) ix) := by
  unfold hasKeyP at h
  cases ha : atKeyP x with
  | none => rw [ha] at h; cases h
  | some w =>
    rw [ha, Option.bind_some] at h
    unfold someO at h
    split at h
    · rename_i rows
      injection h with h
      unfold atKeyP at ha
      split at ha
      · exact ⟨_, _, rfl, k_has_key hd _ _ v rows ha h.symm⟩
      · cases ha
    · cases h

end table

set_option maxRecDepth 4000 in
/-- dedupTable holds the keyed lookup's definitions of lambda/base as written. -/
theorem keyedTable_defs : KeyedDefs dedupTable := by
  refine ⟨dedupTable_defs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [dedupTable, coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

/-- dedupTable meets CoreDefs: lambda/base's definitions as written answer the core's primitives, the keyed lookup
among them. -/
theorem dedupTable_core : CoreDefs dedupTable :=
  ⟨dedupTable_defs.toBaseDefs, fun x v h => (k_keyedP keyedTable_defs x v h).choose_spec.2.den,
    fun x v h => Den_of_DenK (k_atKeyP keyedTable_defs x v h).choose_spec.choose_spec.2,
    fun x v h => Den_of_DenK (k_hasKeyP keyedTable_defs x v h).choose_spec.choose_spec.2⟩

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
