import LambdaHost.Core.Theta
/-
THE SQUARE ROOT BY PAIRS OF DIGITS, AS LAMBDA/BASE WRITES IT. dec:sqrt takes a root as it is taken by hand: two digits of
the number at a time come down beside what is left, and the next digit of the root is the greatest d whose (20 p + d) d is
no more than that, where p is the root so far. Den_root_loop says what the loop over the pairs answers: the whole root p of
the number N that the pairs write, with N - p * p left, which is no more than 2 p (root_is: p * p ≤ N < (p + 1) * (p + 1)).
dec:sqrt_fin adds one where more than p is left, which is the whole number nearest to the root (root_near).

The bound is the integers of the hosts: a root of at most sixteen digits, and dec:sqrt asks for fourteen.
-/
DEFS_OF("../../../../lambda/base", "dec:sqrt_digit", "dec:sqrt_put", "dec:sqrt_step", "dec:sqrt_loop", "dec:sqrt_fin");
namespace Core
namespace Theta
open Mu Algebra

/-- The square root's loop, as lambda/base writes it. -/
structure RootDefs (defs : Defs) : Prop extends DedupDefs defs where
  digit : defs["dec:sqrt_digit"]? = some L.«dec:sqrt_digit»
  put : defs["dec:sqrt_put"]? = some L.«dec:sqrt_put»
  step : defs["dec:sqrt_step"]? = some L.«dec:sqrt_step»
  loop : defs["dec:sqrt_loop"]? = some L.«dec:sqrt_loop»

theorem isT_root (b : Bool) : isT (Mu.tv b) = b := by cases b <;> rfl

section root
variable {defs : Defs} {reg : Reg} (hd : RootDefs defs)
include hd

theorem Den_times_n (a b : Int) (h₁ : MIN ≤ a * b) (h₂ : a * b ≤ MAX) :
    Den defs reg (.s "*") (.q #[.n a, .n b]) = some (.n (a * b)) := by
  rw [eP hd.times (by decide)]
  have : ¬ (a * b < MIN ∨ a * b > MAX) := by omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num, this]

theorem Den_gt_r (a b : Int) : Den defs reg (.s "gt") (.q #[.n a, .n b]) = some (Mu.tv (decide (b < a))) := by
  rw [eP hd.gt (by decide)]
  have : (compare a b == .gt) = decide (b < a) := by
    have h1 := @Int.compare_eq_gt a b
    cases h : compare a b <;> simp_all <;> omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms, this]

omit hd in
/-- Two functions' answers put to a third. -/
theorem Den_two (hb : Base defs) {h f g x a b c : V} (hf : Den defs reg f x = some a) (hg : Den defs reg g x = some b)
    (hh : Den defs reg h (.q #[a, b]) = some c) : Den defs reg (.q #[.s "COMP", h, .q #[.s "CONS", f, g]]) x = some c := by
  simp only [eC hb, compL, eS hb, List.mapM_cons, List.mapM_nil, hf, hg, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_some]
  exact hh

omit hd in
/-- One function after another. -/
theorem Den_after (hb : Base defs) {f g x a : V} (hg : Den defs reg g x = some a) :
    Den defs reg (.q #[.s "COMP", f, g]) x = Den defs reg f a := by
  simp only [eC hb, compL, hg, Option.bind_eq_bind, Option.bind_some]

/-- Arithmetic under the bound of the hosts' integers. -/
theorem times_nat {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b))
    (h : a * b < 2 ^ 63) : Den defs reg (.q #[.s "COMP", .s "*", .q #[.s "CONS", f, g]]) x = some (.n ((a * b : Nat) : Int)) := by
  refine Den_two hd.base hf hg ?_
  have e : ((a * b : Nat) : Int) = (a : Int) * b := by push_cast; rfl
  rw [e]
  exact Den_times_n hd a b (by rw [← e]; simp only [MIN]; omega) (by rw [← e]; simp only [MAX]; omega)

theorem plus_nat {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b))
    (h : a + b < 2 ^ 63) : Den defs reg (.q #[.s "COMP", .s "+", .q #[.s "CONS", f, g]]) x = some (.n ((a + b : Nat) : Int)) := by
  refine Den_two hd.base hf hg ?_
  have e : ((a + b : Nat) : Int) = (a : Int) + b := by push_cast; rfl
  rw [e]
  exact Den_plus hd.toDedupDefs a b (by rw [← e]; simp only [MIN]; omega) (by rw [← e]; simp only [MAX]; omega)

theorem minus_nat {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b))
    (h : b ≤ a) (ha : a < 2 ^ 63) :
    Den defs reg (.q #[.s "COMP", .s "-", .q #[.s "CONS", f, g]]) x = some (.n ((a - b : Nat) : Int)) := by
  refine Den_two hd.base hf hg ?_
  have e : ((a - b : Nat) : Int) = (a : Int) - b := by omega
  rw [e]
  exact Den_minus hd.toDedupDefs a b (by rw [← e]; simp only [MIN]; omega) (by rw [← e]; simp only [MAX]; omega)

theorem gt_nat {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) :
    Den defs reg (.q #[.s "COMP", .s "gt", .q #[.s "CONS", f, g]]) x = some (Mu.tv (decide (b < a))) := by
  refine Den_two hd.base hf hg ?_
  rw [Den_gt_r hd]
  congr 2
  simp

/-- (20 p + d) d, in the row ⟨d, p, r⟩. -/
abbrev triedV : V := .q #[.s "COMP", .s "*", .q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS",
  .q #[.s "COMP", .s "*", .q #[.s "CONS", .q #[.s "CONST", .n 20], .n 2]], .n 1]], .n 1]]

/-- The loop that tries a digit and the ones under it. -/
abbrev digitV : V := .q #[.s "WHILE", .q #[.s "COMP", .s "gt", .q #[.s "CONS", triedV, .n 3]],
  .q #[.s "CONS", .q #[.s "COMP", .s "-", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 1]]], .n 2, .n 3]]

/-- The greatest digit no more than d whose (20p + d) d is no more than r. -/
def digitOf (p r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => if (20 * p + (d + 1)) * (d + 1) ≤ r then d + 1 else digitOf p r d

theorem digit_loop (p r : Nat) (hp : p < 10 ^ 16) (d : Nat) (hd9 : d ≤ 9) :
    Den defs reg digitV (.q #[.n d, .n p, .n r]) = some (.q #[.n (digitOf p r d), .n p, .n r]) := by
  have hb := hd.base
  have e1 : ∀ d : Nat, Den defs reg (.n 1) (.q #[.n d, .n p, .n r]) = some (.n d) := fun d => eN1 _ _
  have e2 : ∀ d : Nat, Den defs reg (.n 2) (.q #[.n d, .n p, .n r]) = some (.n p) := fun d => eN2 _ _ _
  have e3 : ∀ d : Nat, Den defs reg (.n 3) (.q #[.n d, .n p, .n r]) = some (.n r) := fun d => eN3 _ _ _ _
  have test : ∀ d : Nat, d ≤ 9 → Den defs reg (.q #[.s "COMP", .s "gt", .q #[.s "CONS", triedV, .n 3]])
      (.q #[.n d, .n p, .n r]) = some (Mu.tv (decide (r < (20 * p + d) * d))) := by
    intro d hd9
    have hm : (20 * p + d) * d ≤ (20 * p + 9) * 9 := Nat.mul_le_mul (by omega) hd9
    exact gt_nat hd (times_nat hd (plus_nat hd (times_nat hd (a := 20) (eK hb _ _) (e2 d) (by omega)) (e1 d) (by omega))
      (e1 d) (by omega)) (e3 d)
  induction d with
  | zero => rw [digitV, eW hd.while_, test 0 (by omega), Option.bind_some, isT_root]; simp [digitOf]
  | succ d ih =>
    rw [digitV, eW hd.while_, test (d + 1) hd9, Option.bind_some, isT_root, digitOf]
    by_cases h : (20 * p + (d + 1)) * (d + 1) ≤ r
    · rw [ite_eq_left h, decide_eq_false (by omega)]; rfl
    · rw [ite_eq_right h, decide_eq_true (by omega)]
      have less := minus_nat hd (reg := reg) (e1 (d + 1)) (eK hb (.n 1) _) (b := 1) (by omega) (by omega)
      have next : Den defs reg (.q #[.s "CONS", .q #[.s "COMP", .s "-", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 1]]], .n 2, .n 3])
          (.q #[.n ((d + 1 : Nat) : Int), .n p, .n r]) = some (.q #[.n d, .n p, .n r]) := by
        simp only [eS hb, List.mapM_cons, List.mapM_nil, less, e2, e3, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.map_some]
        rfl
      simp only [↓reduceIte, next, Option.bind_some]
      exact ih (by omega)

omit hd in
/-- What the digit found is: the greatest under ten whose (20p + d) d is no more than r. -/
theorem digitOf_le (p r : Nat) : ∀ d, digitOf p r d ≤ d ∧ (20 * p + digitOf p r d) * digitOf p r d ≤ r ∧
    (digitOf p r d < d → r < (20 * p + (digitOf p r d + 1)) * (digitOf p r d + 1))
  | 0 => by simp [digitOf]
  | d + 1 => by
    have ⟨h1, h2, h3⟩ := digitOf_le p r d
    unfold digitOf
    split
    · rename_i h
      exact ⟨Nat.le_refl _, h, fun h => absurd h (Nat.lt_irrefl _)⟩
    · rename_i h
      refine ⟨by omega, h2, fun _ => ?_⟩
      by_cases hl : digitOf p r d < d
      · exact h3 hl
      · have : digitOf p r d = d := by omega
        rw [this]
        omega

omit hd in
/-- One pair brought down: where p is the whole root of N and r what is left, the digit found makes the root of a
hundred N and the pair, and what is left of that. -/
theorem root_step {p r N q : Nat} (h : p * p + r = N) (hr : r ≤ 2 * p) (hq : q < 100) :
    let r' := r * 100 + q
    let d := digitOf p r' 9
    (p * 10 + d) * (p * 10 + d) + (r' - (20 * p + d) * d) = N * 100 + q ∧ r' - (20 * p + d) * d ≤ 2 * (p * 10 + d) := by
  intro r' d
  have ⟨h1, h2, h3⟩ := digitOf_le p r' 9
  change d ≤ 9 at h1
  change (20 * p + d) * d ≤ r' at h2
  change d < 9 → r' < (20 * p + (d + 1)) * (d + 1) at h3
  have e1 : (p * 10 + d) * (p * 10 + d) = 100 * (p * p) + (20 * p + d) * d := by grind
  have e2 : (20 * p + (d + 1)) * (d + 1) = (20 * p + d) * d + 20 * p + 2 * d + 1 := by grind
  refine ⟨by omega, ?_⟩
  by_cases hd9 : d < 9
  · have := h3 hd9
    omega
  · have : d = 9 := by omega
    rw [this] at h2 ⊢
    omega

/-- The pairs of digits, each under a hundred, as the number they are. -/
def pairsN (N : Nat) (qs : List Nat) : Nat := qs.foldl (fun N q => N * 100 + q) N

/-- A state of the loop. -/
abbrev stateV (p r : Nat) (qs : List Nat) (f : V) : V := .q #[.n p, .n r, .q (qs.map fun q : Nat => V.n q).toArray, f]

theorem Den_digit (p r : Nat) (hp : p < 10 ^ 16) :
    Den defs reg (.s "dec:sqrt_digit") (.q #[.n p, .n r]) = some (.n (digitOf p r 9)) := by
  have hb := hd.base
  have e1 : Den defs reg (.n 1) (.q #[.n p, .n r]) = some (.n p) := eN1 _ _
  have e2 : Den defs reg (.n 2) (.q #[.n p, .n r]) = some (.n r) := eN2 _ _ _
  have start : Den defs reg (.q #[.s "CONS", .q #[.s "CONST", .n 9], .n 1, .n 2]) (.q #[.n p, .n r]) =
      some (.q #[.n ((9 : Nat) : Int), .n p, .n r]) := by
    simp only [eS hb, List.mapM_cons, List.mapM_nil, eK hb, e1, e2, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some]
    rfl
  rw [Den_def defs reg hd.digit, show L.«dec:sqrt_digit» = .q #[.s "COMP", .n 1, digitV, .q #[.s "CONS", .q #[.s "CONST", .n 9],
    .n 1, .n 2]] from rfl]
  have loop := digit_loop hd (reg := reg) p r hp 9 (by omega)
  generalize digitV = W at loop ⊢
  simp only [eC hb, compL, start, loop, Option.bind_eq_bind, Option.bind_some]
  exact eN1 _ _

theorem Den_step (p r q : Nat) (qs : List Nat) (f : V) (hp : p < 10 ^ 15) (hr : r ≤ 2 * p) (hq : q < 100) :
    Den defs reg (.s "dec:sqrt_step") (stateV p r (q :: qs) f) =
      some (stateV (p * 10 + digitOf p (r * 100 + q) 9)
        (r * 100 + q - (20 * p + digitOf p (r * 100 + q) 9) * digitOf p (r * 100 + q) 9) qs f) := by
  have hb := hd.base
  let x := stateV p r (q :: qs) f
  let d := digitOf p (r * 100 + q) 9
  let Q : V := .q (qs.map fun q : Nat => V.n q).toArray
  have ⟨h1, h2, _⟩ := digitOf_le p (r * 100 + q) 9
  change d ≤ 9 at h1
  change (20 * p + d) * d ≤ r * 100 + q at h2
  have x1 : Den defs reg (.n 1) x = some (.n p) := eN1 _ _
  have x2 : Den defs reg (.n 2) x = some (.n r) := eN2 _ _ _
  have x3 : Den defs reg (.n 3) x = some (.q ((q :: qs).map fun q : Nat => V.n q).toArray) := eN3 _ _ _ _
  have x4 : Den defs reg (.n 4) x = some f := by rw [eN]; rfl
  have head : Den defs reg (.q #[.s "COMP", .n 1, .n 3]) x = some (.n q) := (Den_after hb x3).trans (eN1 _ _)
  have tail : Den defs reg (.q #[.s "COMP", .s "tl", .n 3]) x = some Q := (Den_after hb x3).trans (Den_tl_v hd.toDedupDefs _ _)
  have down := plus_nat hd (times_nat hd (b := 100) x2 (eK hb _ _) (by omega)) head (by omega)
  -- the row the digit is put to
  let y : V := .q #[.n p, .n ((r * 100 + q : Nat) : Int), Q, f]
  have y1 : Den defs reg (.n 1) y = some (.n p) := eN1 _ _
  have y2 : Den defs reg (.n 2) y = some (.n ((r * 100 + q : Nat) : Int)) := eN2 _ _ _
  have y3 : Den defs reg (.n 3) y = some Q := eN3 _ _ _ _
  have y4 : Den defs reg (.n 4) y = some f := by rw [eN]; rfl
  have y5 : Den defs reg (.q #[.s "COMP", .s "dec:sqrt_digit", .q #[.s "CONS", .n 1, .n 2]]) y = some (.n d) :=
    Den_two hb y1 y2 (Den_digit hd p _ (by omega))
  let z : V := .q #[.n p, .n ((r * 100 + q : Nat) : Int), Q, f, .n d]
  have z1 : Den defs reg (.n 1) z = some (.n p) := eN1 _ _
  have z2 : Den defs reg (.n 2) z = some (.n ((r * 100 + q : Nat) : Int)) := eN2 _ _ _
  have z3 : Den defs reg (.n 3) z = some Q := eN3 _ _ _ _
  have z4 : Den defs reg (.n 4) z = some f := by rw [eN]; rfl
  have z5 : Den defs reg (.n 5) z = some (.n d) := by rw [eN]; rfl
  have new := plus_nat hd (times_nat hd (b := 10) z1 (eK hb _ _) (by omega)) z5 (by omega)
  have left := minus_nat hd z2 (times_nat hd (plus_nat hd (times_nat hd (a := 20) (eK hb _ _) z1 (by omega)) z5 (by omega)) z5
    (by omega)) h2 (by omega)
  have row1 : Den defs reg (.q #[.s "CONS", .n 1, .n 2, .n 3, .n 4,
      .q #[.s "COMP", .s "dec:sqrt_digit", .q #[.s "CONS", .n 1, .n 2]]]) y = some z := by
    generalize V.q #[.s "COMP", .s "dec:sqrt_digit", .q #[.s "CONS", .n 1, .n 2]] = g at y5 ⊢
    simp only [eS hb, List.mapM_cons, List.mapM_nil, y1, y2, y3, y4, y5, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some]
    rfl
  have row2 : Den defs reg (.q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS", .q #[.s "COMP", .s "*", .q #[.s "CONS", .n 1,
      .q #[.s "CONST", .n 10]]], .n 5]], .q #[.s "COMP", .s "-", .q #[.s "CONS", .n 2, .q #[.s "COMP", .s "*", .q #[.s "CONS",
      .q #[.s "COMP", .s "+", .q #[.s "CONS", .q #[.s "COMP", .s "*", .q #[.s "CONS", .q #[.s "CONST", .n 20], .n 1]], .n 5]],
      .n 5]]]], .n 3, .n 4]) z = some (stateV (p * 10 + d) (r * 100 + q - (20 * p + d) * d) qs f) := by
    generalize V.q #[.s "COMP", .s "+", .q #[.s "CONS", .q #[.s "COMP", .s "*", .q #[.s "CONS", .n 1,
      .q #[.s "CONST", .n 10]]], .n 5]] = g at new ⊢
    generalize V.q #[.s "COMP", .s "-", .q #[.s "CONS", .n 2, .q #[.s "COMP", .s "*", .q #[.s "CONS",
      .q #[.s "COMP", .s "+", .q #[.s "CONS", .q #[.s "COMP", .s "*", .q #[.s "CONS", .q #[.s "CONST", .n 20], .n 1]], .n 5]],
      .n 5]]]] = g' at left ⊢
    simp only [eS hb, List.mapM_cons, List.mapM_nil, new, left, z3, z4, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some]
    rfl
  have put : Den defs reg (.s "dec:sqrt_put") y = some (stateV (p * 10 + d) (r * 100 + q - (20 * p + d) * d) qs f) := by
    rw [Den_def defs reg hd.put, show L.«dec:sqrt_put» = .q #[.s "COMP", .q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS",
      .q #[.s "COMP", .s "*", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 10]]], .n 5]], .q #[.s "COMP", .s "-", .q #[.s "CONS", .n 2,
      .q #[.s "COMP", .s "*", .q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS", .q #[.s "COMP", .s "*", .q #[.s "CONS",
      .q #[.s "CONST", .n 20], .n 1]], .n 5]], .n 5]]]], .n 3, .n 4], .q #[.s "CONS", .n 1, .n 2, .n 3, .n 4,
      .q #[.s "COMP", .s "dec:sqrt_digit", .q #[.s "CONS", .n 1, .n 2]]]] from rfl]
    exact (Den_after hb row1).trans row2
  rw [Den_def defs reg hd.step, show L.«dec:sqrt_step» = .q #[.s "COMP", .s "dec:sqrt_put", .q #[.s "CONS", .n 1,
    .q #[.s "COMP", .s "+", .q #[.s "CONS", .q #[.s "COMP", .s "*", .q #[.s "CONS", .n 2, .q #[.s "CONST", .n 100]]],
    .q #[.s "COMP", .n 1, .n 3]]], .q #[.s "COMP", .s "tl", .n 3], .n 4]] from rfl]
  refine (Den_after hb (a := y) ?_).trans put
  show Den defs reg _ x = _
  generalize V.q #[.s "COMP", .s "+", .q #[.s "CONS", .q #[.s "COMP", .s "*", .q #[.s "CONS", .n 2, .q #[.s "CONST", .n 100]]],
    .q #[.s "COMP", .n 1, .n 3]]] = g at down ⊢
  generalize V.q #[.s "COMP", .s "tl", .n 3] = g' at tail ⊢
  simp only [eS hb, List.mapM_cons, List.mapM_nil, x1, down, tail, x4, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.map_some]
  rfl

/-- **The root by pairs of digits.** Where p is the whole root of N and r what is left, the loop over some pairs, each
under a hundred, answers the whole root of N with those pairs after it, and what is left. -/
theorem Den_root_loop (f : V) : ∀ (qs : List Nat) (p r N : Nat), (∀ q ∈ qs, q < 100) → p * p + r = N → r ≤ 2 * p →
    (p + 1) * 10 ^ qs.length ≤ 10 ^ 16 →
    ∃ p' r', Den defs reg (.s "dec:sqrt_loop") (stateV p r qs f) = some (stateV p' r' [] f) ∧
      p' * p' + r' = pairsN N qs ∧ r' ≤ 2 * p' ∧ p' < 10 ^ 16 := by
  have hb := hd.base
  have open_ : ∀ x, Den defs reg (.s "dec:sqrt_loop") x =
      Den defs reg (.q #[.s "WHILE", .q #[.s "COMP", .s "not", .s "null", .n 3], .s "dec:sqrt_step"]) x := fun x => by
    rw [Den_def defs reg hd.loop]; rfl
  have test : ∀ (p r : Nat) (qs : List Nat), Den defs reg (.q #[.s "COMP", .s "not", .s "null", .n 3]) (stateV p r qs f) =
      some (Mu.tv !qs.isEmpty) := by
    intro p r qs
    have x3 : Den defs reg (.n 3) (stateV p r qs f) = some (.q (qs.map fun q : Nat => V.n q).toArray) := eN3 _ _ _ _
    simp only [eC hb, compL, x3, Den_null_v hd.toDedupDefs, Den_not_v hd.toDedupDefs, Option.bind_eq_bind, Option.bind_some,
      List.isEmpty_map]
  intro qs
  induction qs with
  | nil =>
    intro p r N _ h hr hp
    refine ⟨p, r, ?_, h, hr, by simp at hp; omega⟩
    rw [open_, eW hd.while_, test, Option.bind_some, isT_root]
    rfl
  | cons q qs ih =>
    intro p r N hq h hr hp
    have hq1 := hq q List.mem_cons_self
    have hpow : 1 ≤ 10 ^ qs.length := Nat.one_le_pow _ _ (by omega)
    have hp10 : (p + 1) * 10 * 10 ^ qs.length ≤ 10 ^ 16 := by
      rw [List.length_cons, Nat.pow_succ] at hp
      calc (p + 1) * 10 * 10 ^ qs.length = (p + 1) * (10 ^ qs.length * 10) := by grind
        _ ≤ _ := hp
    have hp1 : (p + 1) * 10 ≤ 10 ^ 16 := Nat.le_trans (Nat.le_mul_of_pos_right _ hpow) hp10
    have step := Den_step hd (reg := reg) p r q qs f (by omega) hr hq1
    have ⟨s1, s2⟩ := root_step h hr hq1
    have h9 := (digitOf_le p (r * 100 + q) 9).1
    obtain ⟨p', r', g1, g2, g3, g4⟩ := ih _ _ (N * 100 + q) (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) s1 s2
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hp10)
    refine ⟨p', r', ?_, g2, g3, g4⟩
    rw [open_, eW hd.while_, test, Option.bind_some, isT_root]
    rw [open_] at g1
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, step, Option.bind_some]
    exact g1

omit hd in
/-- A root and what is left say which whole number the root is. -/
theorem root_is {p r N : Nat} (h : p * p + r = N) (hr : r ≤ 2 * p) : p * p ≤ N ∧ N < (p + 1) * (p + 1) := by
  have : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by grind
  omega

omit hd in
/-- One more where what is left is greater than the root: the whole number nearest to the root, a half upwards. -/
theorem root_near {p r N : Nat} (h : p * p + r = N) (hr : r ≤ 2 * p) :
    let n := p + if p < r then 1 else 0
    4 * N < (2 * n + 1) * (2 * n + 1) ∧ (0 < n → (2 * n - 1) * (2 * n - 1) ≤ 4 * N) := by
  intro n
  by_cases hp : p < r
  · have hn : n = p + 1 := by simp [n, hp]
    rw [hn]
    have e1 : (2 * (p + 1) + 1) * (2 * (p + 1) + 1) = 4 * (p * p) + 12 * p + 9 := by grind
    have e2 : (2 * (p + 1) - 1) = 2 * p + 1 := by omega
    have e3 : (2 * p + 1) * (2 * p + 1) = 4 * (p * p) + 4 * p + 1 := by grind
    rw [e2]
    omega
  · have hn : n = p := by simp [n, hp]
    rw [hn]
    have e1 : (2 * p + 1) * (2 * p + 1) = 4 * (p * p) + 4 * p + 1 := by grind
    refine ⟨by omega, fun h0 => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have e3 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by grind
    have e4 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
    rw [e2]
    omega

end root
end Theta
end Core
