import LambdaHost.Core.ReachReads
import LambdaHost.Core.KeyedCost

/-! # A bound on a run, read off the program

What a form takes is bounded here by how much its operand holds, for every operand at once and by its text alone.
mass is what an object holds. A Tariff says of each operation, over an operand that holds n, how many steps it takes at
most and how much its answer holds at most; cost and most are the same of a form, by recursion on it. Runs T f x v says
that f answers v at x, and within both. It is put together by the same rules as an answer is (Ans), so that what proves
a program's answer proves its bound. -/
namespace Core.Reach
open Mu Algebra

/-! ## What an object holds -/

mutual
/-- What an object holds: one, and its text's length, its number, or what its members hold. -/
def mass : Obj → Nat
  | .a s => 1 + s.length
  | .n n => 1 + n
  | .q xs => 1 + massL xs
def massL : List Obj → Nat
  | [] => 0
  | x :: xs => mass x + massL xs
end

theorem mass_q (xs : List Obj) : mass (.q xs) = 1 + massL xs := by rw [mass]
theorem mass_pos (x : Obj) : 1 ≤ mass x := by cases x <;> simp only [mass] <;> omega
theorem massL_cons (x : Obj) (xs : List Obj) : massL (x :: xs) = mass x + massL xs := by rw [massL]
theorem massL_append : ∀ xs ys : List Obj, massL (xs ++ ys) = massL xs + massL ys
  | [], ys => by simp [massL]
  | x :: xs, ys => by rw [List.cons_append, massL, massL, massL_append xs ys]; omega
theorem mass_mem {x : Obj} : ∀ {xs : List Obj}, x ∈ xs → mass x ≤ massL xs
  | y :: ys, h => by
    rw [massL]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := mass_mem h; omega
theorem length_massL : ∀ xs : List Obj, xs.length ≤ massL xs
  | [] => Nat.le_refl _
  | x :: xs => by rw [massL, List.length_cons]; have := mass_pos x; have := length_massL xs; omega
theorem massL_sublist {xs ys : List Obj} (h : xs.Sublist ys) : massL xs ≤ massL ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons y _ ih => rw [massL]; omega
  | cons_cons y _ ih => rw [massL, massL]; omega
theorem massL_le {k : Nat} : ∀ {xs : List Obj}, (∀ x ∈ xs, mass x ≤ k) → massL xs ≤ xs.length * k
  | [], _ => by simp [massL]
  | x :: xs, h => by
    rw [massL, List.length_cons, Nat.succ_mul]
    have := h x List.mem_cons_self
    have := massL_le fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega
theorem massL_perm {xs ys : List Obj} (h : xs.Perm ys) : massL xs = massL ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [massL, massL, ih]
  | swap x y l => rw [massL, massL, massL, massL]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-! ## Tariffs -/

/-- Of each operation, over an operand that holds n: the steps it takes at most, and what its answer holds at most. -/
structure Tariff where
  steps : String → Nat → Nat
  size : String → Nat → Nat
  stepsUp : ∀ p {m n}, m ≤ n → steps p m ≤ steps p n
  sizeUp : ∀ p {m n}, m ≤ n → size p m ≤ size p n

/-- Further and further, n times over. -/
def grown (g : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => grown g k (a + g a)

theorem grown_ge (g : Nat → Nat) : ∀ k a, a ≤ grown g k a
  | 0, _ => Nat.le_refl _
  | k + 1, a => Nat.le_trans (Nat.le_add_right a (g a)) (grown_ge g k _)
theorem grown_up {g h : Nat → Nat} (gh : ∀ {a b}, a ≤ b → g a ≤ h b) : ∀ {k j a b}, k ≤ j → a ≤ b → grown g k a ≤ grown h j b
  | 0, j, a, b, _, ab => Nat.le_trans ab (grown_ge h j b)
  | k + 1, 0, _, _, kj, _ => by omega
  | k + 1, j + 1, a, b, kj, ab => by
    have := gh ab
    exact grown_up (k := k) (j := j) gh (Nat.le_of_succ_le_succ kj) (Nat.add_le_add ab this)
termination_by k => k

/-- What the answer of a form holds at most, over an operand that holds n. -/
def most (T : Tariff) : Form → Nat → Nat
  | .prim p, n => T.size p n
  | .sel _, n => n
  | .const c, _ => mass c
  | .comp f g, n => most T f (most T g n)
  | .pair f g, n => 1 + most T f n + most T g n
  | .alpha f, n => 1 + n * most T f n
  | .filter _, n => n
  | .cond _ f g, n => most T f n + most T g n
  | .iter k f, n => grown (most T f) k n
  | .insert f, n => grown (fun a => most T f (1 + n + a)) n n

/-- The steps that a form takes at most, over an operand that holds n. -/
def cost (T : Tariff) : Form → Nat → Nat
  | .prim p, n => T.steps p n
  | .sel _, _ => 1
  | .const _, _ => 5
  | .comp f g, n => 1 + cost T g n + cost T f (most T g n)
  | .pair f g, n => 8 + cost T f n + cost T g n
  | .alpha f, n => 1 + n * cost T f n
  | .filter p, n => 22 + 10 * n + n * cost T p n
  | .cond p f g, n => 1 + cost T p n + cost T f n + cost T g n
  | .iter k f, n => 34 + k * (42 + cost T f (most T (.iter k f) n))
  | .insert f, n => 1 + n * cost T f (1 + n + most T (.insert f) n)

/-- One tariff is no more than another. -/
structure Tariff.Le (T T' : Tariff) : Prop where
  steps : ∀ p n, T.steps p n ≤ T'.steps p n
  size : ∀ p n, T.size p n ≤ T'.size p n

theorem Tariff.Le.refl (T : Tariff) : T.Le T := ⟨fun _ _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
theorem Tariff.Le.trans {T T' T'' : Tariff} (h : T.Le T') (h' : T'.Le T'') : T.Le T'' :=
  ⟨fun p n => Nat.le_trans (h.steps p n) (h'.steps p n), fun p n => Nat.le_trans (h.size p n) (h'.size p n)⟩

theorem most_up {T T' : Tariff} (h : T.Le T') : ∀ (f : Form) {m n : Nat}, m ≤ n → most T f m ≤ most T' f n
  | .prim p, m, n, mn => Nat.le_trans (T.sizeUp p mn) (h.size p n)
  | .sel _, _, _, mn => mn
  | .const _, _, _, _ => Nat.le_refl _
  | .comp f g, _, _, mn => most_up h f (most_up h g mn)
  | .pair f g, _, _, mn => by have := most_up h f mn; have := most_up h g mn; simp only [most]; omega
  | .alpha f, _, _, mn => by have := Nat.mul_le_mul mn (most_up h f mn); simp only [most]; omega
  | .filter _, _, _, mn => mn
  | .cond _ f g, _, _, mn => by have := most_up h f mn; have := most_up h g mn; simp only [most]; omega
  | .iter k f, _, _, mn => grown_up (fun ab => most_up h f ab) (Nat.le_refl k) mn
  | .insert f, _, _, mn => grown_up (fun ab => most_up h f (by omega)) mn mn

theorem cost_up {T T' : Tariff} (h : T.Le T') : ∀ (f : Form) {m n : Nat}, m ≤ n → cost T f m ≤ cost T' f n
  | .prim p, _, n, mn => Nat.le_trans (T.stepsUp p mn) (h.steps p n)
  | .sel _, _, _, _ => Nat.le_refl _
  | .const _, _, _, _ => Nat.le_refl _
  | .comp f g, _, _, mn => by
    have := cost_up h g mn; have := cost_up h f (most_up h g mn); simp only [cost]; omega
  | .pair f g, _, _, mn => by have := cost_up h f mn; have := cost_up h g mn; simp only [cost]; omega
  | .alpha f, _, _, mn => by have := Nat.mul_le_mul mn (cost_up h f mn); simp only [cost]; omega
  | .filter p, _, _, mn => by have := Nat.mul_le_mul mn (cost_up h p mn); simp only [cost]; omega
  | .cond p f g, _, _, mn => by
    have := cost_up h p mn; have := cost_up h f mn; have := cost_up h g mn; simp only [cost]; omega
  | .iter k f, _, _, mn => by
    have := Nat.mul_le_mul_left k (Nat.add_le_add_left (cost_up h f (most_up h (.iter k f) mn)) 42); simp only [cost]; omega
  | .insert f, _, _, mn => by
    have a := most_up h (.insert f) mn
    have := Nat.mul_le_mul mn (cost_up h f (Nat.add_le_add (Nat.add_le_add_left mn 1) a)); simp only [cost]; omega

/-! ## Every run of a form of the core's operations keeps within its bound -/

/-- A tariff is fair where no operation of the core takes more, or answers more, than it says. ps is what each takes at
most at an operand. -/
def Fair (ps : String → Obj → Nat) (T : Tariff) : Prop :=
  ∀ p x v, p ≠ "dedup" → Core.prim p x = some v → ps p x ≤ T.steps p (mass x) ∧ mass v ≤ T.size p (mass x)

section fair
variable {ps : String → Obj → Nat} {T : Tariff}

theorem sumC_most {f : Obj → Option (Obj × Nat)} {m c : Nat} : ∀ {xs vs : List Obj} {s : Nat},
    (∀ x ∈ xs, ∀ v k, f x = some (v, k) → mass v ≤ m ∧ k ≤ c) → sumC f xs = some (vs, s) →
      massL vs ≤ xs.length * m ∧ s ≤ xs.length * c ∧ vs.length = xs.length
  | [], vs, s, _, h => by simp only [sumC, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [massL]
  | x :: xs, vs, s, hf, h => by
    rw [sumC] at h
    obtain ⟨⟨v, k⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ws, d⟩, hw, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have a := hf x List.mem_cons_self v k hv
    have b := sumC_most (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hw
    rw [massL, List.length_cons, List.length_cons, Nat.succ_mul, Nat.succ_mul]
    omega

/-- What an insert holds as it goes, and takes. -/
theorem insC_most {f : Obj → Option (Obj × Nat)} {g : Nat → Nat} {c n : Nat} (up : ∀ {a b}, a ≤ b → g a ≤ g b) : ∀ {xs : List Obj} {v : Obj} {s : Nat},
    (∀ x ∈ xs, mass x ≤ n) → (∀ x ∈ xs, ∀ w v k, mass w ≤ grown g xs.length n → f (.q [x, w]) = some (v, k) → mass v ≤ g (mass w) ∧ k ≤ c) →
      insC f xs = some (v, s) → mass v ≤ grown g xs.length n ∧ s ≤ xs.length * c
  | [], _, _, _, _, h => by cases h
  | [x], v, s, hn, _, h => by
    simp only [insC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_trans (hn x List.mem_cons_self) (grown_ge _ _ _), Nat.zero_le _⟩
  | x :: y :: l, v, s, hn, hf, h => by
    rw [insC] at h
    obtain ⟨⟨acc, d⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨w, k⟩, hw, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have less : grown g (y :: l).length n ≤ grown g (x :: y :: l).length n :=
      grown_up (fun ab => up ab) (by simp) (Nat.le_refl _)
    have ih := insC_most up (fun z hz => hn z (List.mem_cons_of_mem _ hz))
      (fun z hz w v k hw => hf z (List.mem_cons_of_mem _ hz) w v k (Nat.le_trans hw less)) ha
    have a := hf x List.mem_cons_self acc w k (Nat.le_trans ih.1 less) hw
    refine ⟨?_, ?_⟩
    · have last : ∀ k a, grown g k a + g (grown g k a) = grown g (k + 1) a := by
        intro k
        induction k with
        | zero => intro a; rfl
        | succ k ih => intro a; exact ih _
      have e := last (y :: l).length n
      have := up ih.1
      rw [List.length_cons, ← e]; omega
    · rw [List.length_cons, Nat.succ_mul]; omega

theorem repeat_most {f : Form} {g : Nat → Nat} {c : Nat} {κ : Charges} (up : ∀ {a b}, a ≤ b → g a ≤ g b) :
    ∀ (k : Nat) {x v : Obj} {s s' : Nat}, (∀ y w d, mass y ≤ grown g k (mass x) → evK κ f y = some (w, d) → mass w ≤ g (mass y) ∧ d ≤ c) →
      Nat.repeat (stepK κ f) k (some (x, s)) = some (v, s') → mass v ≤ grown g k (mass x) ∧ s' ≤ s + k * (κ.iterEach + c)
  | 0, x, v, s, s', _, h => by
    simp only [Nat.repeat, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, by omega⟩
  | k + 1, x, v, s, s', hf, h => by
    rw [repeatK_front] at h
    obtain ⟨⟨w, d⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
    have a := hf x w d (grown_ge _ _ _) hw
    have le : mass w ≤ mass x + g (mass x) := by omega
    have more : grown g k (mass w) ≤ grown g (k + 1) (mass x) := grown_up (j := k) (fun ab => up ab) (Nat.le_refl k) le
    have ih := repeat_most up k (fun y w d hy => hf y w d (Nat.le_trans hy more)) h
    refine ⟨Nat.le_trans ih.1 more, ?_⟩
    rw [Nat.succ_mul]; omega

/-- **A run of a form keeps within what its text says of its operand's size**, where the tariff is fair to the core's
operations. -/
theorem evK_bound (fair : Fair ps T) : ∀ (f : Form), f.usesDedup = false → ∀ {x v : Obj} {c : Nat},
    evK (muK ps) f x = some (v, c) → c ≤ cost T f (mass x) ∧ mass v ≤ most T f (mass x) := by
  intro f
  induction f with
  | prim p =>
    intro hu x v c h
    obtain ⟨hp, rfl⟩ := evK_prim_inv h
    exact fair p x v (by simpa [Form.usesDedup] using hu) hp
  | sel k =>
    intro _ x v c h
    obtain ⟨xs, rfl, _, hv, rfl⟩ := evK_sel_inv h
    refine ⟨Nat.le_refl _, ?_⟩
    have := mass_mem (List.mem_of_getElem? hv)
    rw [most, mass_q]; omega
  | const o =>
    intro _ x v c h
    obtain ⟨rfl, rfl⟩ := evK_const_inv h
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | comp f g ihf ihg =>
    intro hu x v c h
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    obtain ⟨u, a, b, hg, hf, rfl⟩ := evK_comp_inv h
    have h1 := ihg hu.2 hg
    have h2 := ihf hu.1 hf
    have h3 := cost_up (.refl T) f h1.2
    have h4 := most_up (.refl T) f h1.2
    simp only [cost, most, muK]; omega
  | pair f g ihf ihg =>
    intro hu x v c h
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    obtain ⟨u, w, a, b, hf, hg, rfl, rfl⟩ := evK_pair_inv h
    have h1 := ihf hu.1 hf
    have h2 := ihg hu.2 hg
    simp only [cost, most, muK, mass, massL]; omega
  | alpha f ih =>
    intro hu x v c h
    obtain ⟨xs, vs, s, rfl, hs, rfl, rfl⟩ := evK_alpha_inv h
    have each := sumC_most (m := most T f (mass (.q xs))) (c := cost T f (mass (.q xs))) (fun y hy w k hw => by
      have a := ih hu hw
      have le : mass y ≤ mass (.q xs) := by have := mass_mem hy; rw [mass_q]; omega
      exact ⟨Nat.le_trans a.2 (most_up (.refl T) f le), Nat.le_trans a.1 (cost_up (.refl T) f le)⟩) hs
    have len : xs.length ≤ mass (.q xs) := by have := length_massL xs; rw [mass_q]; omega
    have h1 := Nat.mul_le_mul_right (most T f (mass (.q xs))) len
    have h2 := Nat.mul_le_mul_right (cost T f (mass (.q xs))) len
    simp only [cost, most, muK, mass_q vs]; omega
  | filter p ih =>
    intro hu x v c h
    obtain ⟨xs, bs, s, rfl, hs, rfl, rfl⟩ := evK_filter_inv h
    have each := sumC_most (m := most T p (mass (.q xs))) (c := cost T p (mass (.q xs))) (fun y hy w k hw => by
      have a := ih hu hw
      have le : mass y ≤ mass (.q xs) := by have := mass_mem hy; rw [mass_q]; omega
      exact ⟨Nat.le_trans a.2 (most_up (.refl T) p le), Nat.le_trans a.1 (cost_up (.refl T) p le)⟩) hs
    have len : xs.length ≤ mass (.q xs) := by have := length_massL xs; rw [mass_q]; omega
    have h2 := Nat.mul_le_mul_right (cost T p (mass (.q xs))) len
    have sub : (((xs.zip bs).filter fun yb => holds (some yb.2)).map (·.1)).Sublist xs := by
      refine (List.Sublist.map (fun p => p.1) (List.filter_sublist (l := xs.zip bs))).trans ?_
      rw [show (xs.zip bs).map (fun p => p.1) = xs from List.map_fst_zip (by omega)]
      exact List.Sublist.refl _
    have h3 := massL_sublist sub
    simp only [cost, most, muK, mass_q]
    simp only [mass_q] at h2 each len
    omega
  | cond p f g ihp ihf ihg =>
    intro hu x v c h
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    have h' := evK_cond_inv h
    clear h
    obtain ⟨t, a, b, hp, rfl, h⟩ := h'
    have h1 := ihp hu.1.1 hp
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · have h2 := ihf hu.1.2 h; simp only [cost, most, muK]; omega
    · have h2 := ihg hu.2 h; simp only [cost, most, muK]; omega
  | iter k f ih =>
    intro hu x v c h
    rw [evK_iter] at h
    have r := repeat_most (g := most T f) (c := cost T f (most T (.iter k f) (mass x))) (fun ab => most_up (.refl T) f ab) k (fun y w d hy hw => by
      have a := ih hu hw
      exact ⟨a.2, Nat.le_trans a.1 (cost_up (.refl T) f hy)⟩) h
    exact ⟨r.2, r.1⟩
  | insert f ih =>
    intro hu x v c h
    obtain ⟨xs, s, rfl, hs, rfl⟩ := evK_insert_inv h
    have len : xs.length ≤ mass (.q xs) := by have := length_massL xs; rw [mass_q]; omega
    have le : ∀ y ∈ xs, mass y ≤ mass (.q xs) := fun y hy => by have := mass_mem hy; rw [mass_q]; omega
    have bigger : grown (fun a => most T f (1 + mass (.q xs) + a)) xs.length (mass (.q xs)) ≤ most T (.insert f) (mass (.q xs)) :=
      grown_up (fun ab => most_up (.refl T) f (by omega)) len (Nat.le_refl _)
    have r := insC_most (g := fun a => most T f (1 + mass (.q xs) + a)) (c := cost T f (1 + mass (.q xs) + most T (.insert f) (mass (.q xs))))
      (fun ab => most_up (.refl T) f (by omega)) le (fun y hy w v k hw hv => by
        have a := ih hu hv
        have m : mass (.q [y, w]) ≤ 1 + mass (.q xs) + mass w := by
          have := le y hy; rw [mass_q [y, w], massL, massL, massL]; omega
        refine ⟨Nat.le_trans a.2 (most_up (.refl T) f m), Nat.le_trans a.1 (cost_up (.refl T) f ?_)⟩
        have := Nat.le_trans hw bigger
        omega) hs
    refine ⟨?_, Nat.le_trans r.1 bigger⟩
    have h2 := Nat.mul_le_mul_right (cost T f (1 + mass (.q xs) + most T (.insert f) (mass (.q xs)))) len
    simp only [cost, muK]; omega

end fair

/-! ## Runs within their bounds -/

/-- f answers v at x, in no more steps, and with no more in its answer, than its text says over what x holds. -/
def Runs (defs : Defs) (reg : Reg) (T : Tariff) (f : Form) (x v : Obj) : Prop :=
  ∃ k, Steps.Steps defs reg f.toV x.toV v.toV k ∧ k ≤ cost T f (mass x) ∧ mass v ≤ most T f (mass x)

/-- What a bound is asked over: a table that has lambda/base's definitions, and a tariff fair to them. -/
structure Paid (defs : Defs) (T : Tariff) : Prop where
  on : OnBase defs
  fair : Fair (psCore pkBase) T

section
variable {defs : Defs} {reg : Reg} {T : Tariff}

theorem Runs.ans {f : Form} {x v : Obj} (h : Runs defs reg T f x v) : Ans defs reg f x v := by
  obtain ⟨k, hk, _⟩ := h
  exact Steps.Steps.den_iff.mp ⟨k, hk⟩

/-- A bound of a tariff is one of a larger. -/
theorem Runs.up {T' : Tariff} (le : T.Le T') {f : Form} {x v : Obj} (h : Runs defs reg T f x v) : Runs defs reg T' f x v := by
  obtain ⟨k, hk, a, b⟩ := h
  exact ⟨k, hk, Nat.le_trans a (cost_up le f (Nat.le_refl _)), Nat.le_trans b (most_up le f (Nat.le_refl _))⟩

variable (hp : Paid defs T)
include hp

theorem Runs.pure {f : Form} (hu : f.usesDedup = false) {x v : Obj} (h : evF f x = some v) : Runs defs reg T f x v := by
  have hb := hp.on.baseDefs
  have kv := evK_val (muK (psCore pkBase)) f x
  rw [h] at kv
  obtain ⟨⟨w, c⟩, hk, rfl⟩ := Option.map_eq_some_iff.mp kv
  obtain ⟨k, hs, hle⟩ := bridge_steps hb (primSteps_core (reg := reg) hb (keyedSteps_base hp.on reg)) f hu x w c hk
  have := evK_bound hp.fair f hu hk
  exact ⟨k, hs, Nat.le_trans hle this.1, this.2⟩

theorem Runs.comp {f g : Form} {x u v : Obj} (hg : Runs defs reg T g x u) (hf : Runs defs reg T f u v) : Runs defs reg T (.comp f g) x v := by
  obtain ⟨a, ha, ha1, ha2⟩ := hg
  obtain ⟨b, hb, hb1, hb2⟩ := hf
  refine ⟨1 + a + b, (Steps.steps_comp2 hp.on.baseDefs.base.comp).mpr ⟨_, _, _, ha, hb, rfl⟩, ?_, Nat.le_trans hb2 (most_up (.refl T) f ha2)⟩
  have := cost_up (.refl T) f ha2
  simp only [cost]; omega

theorem Runs.pair {f g : Form} {x u v : Obj} (hf : Runs defs reg T f x u) (hg : Runs defs reg T g x v) :
    Runs defs reg T (.pair f g) x (.q [u, v]) := by
  obtain ⟨a, ha, ha1, ha2⟩ := hf
  obtain ⟨b, hb, hb1, hb2⟩ := hg
  refine ⟨8 + a + b, steps_cons2 hp.on.baseDefs.base ha hb, ?_, ?_⟩
  · simp only [cost]; omega
  · simp only [most, mass, massL]; omega

theorem Runs.each {α : Type} {f : Form} {enc out : α → Obj} {xs : List α} (h : ∀ a ∈ xs, Runs defs reg T f (enc a) (out a)) :
    Runs defs reg T (.alpha f) (.q (xs.map enc)) (.q (xs.map out)) := by
  have hb := hp.on.baseDefs.base
  have le : ∀ a ∈ xs, mass (enc a) ≤ mass (.q (xs.map enc)) := fun a ha => by
    have := mass_mem (List.mem_map_of_mem (f := enc) ha); rw [mass_q]; omega
  have len : xs.length ≤ mass (.q (xs.map enc)) := by have := length_massL (xs.map enc); rw [mass_q]; rw [List.length_map] at this; omega
  obtain ⟨K, hK, hle⟩ := seqK_within (fun a => DenK defs reg f.toV (enc a).toV) (fun a => (out a).toV)
    (fun _ => cost T f (mass (.q (xs.map enc)))) xs (fun a ha => by
      obtain ⟨k, hk, h1, _⟩ := h a ha
      exact ⟨k, DenK_iff.mpr hk, Nat.le_trans h1 (cost_up (.refl T) f (le a ha))⟩)
  refine ⟨1 + K, DenK_iff.mp ?_, ?_, ?_⟩
  · have e := kA (reg := reg) hb f.toV ((xs.map enc).map Obj.toV).toArray
    rw [toV_q, toV_q, Form.toV, e, show ((xs.map enc).map Obj.toV).toArray.toList = xs.map (fun a => (enc a).toV) from by simp,
      seqK_map, hK]
    simp
  · have : (xs.map fun _ => cost T f (mass (.q (xs.map enc)))).sum = xs.length * cost T f (mass (.q (xs.map enc))) := by
      clear hle hK le len h
      generalize cost T f (mass (.q (xs.map enc))) = c
      induction xs with
      | nil => simp
      | cons a l ih => rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]; omega
    have h2 := Nat.mul_le_mul_right (cost T f (mass (.q (xs.map enc)))) len
    simp only [cost]; omega
  · have := massL_le (k := most T f (mass (.q (xs.map enc)))) (xs := xs.map out) (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      obtain ⟨_, _, _, h2⟩ := h a ha
      exact Nat.le_trans h2 (most_up (.refl T) f (le a ha)))
    rw [List.length_map] at this
    have h2 := Nat.mul_le_mul_right (most T f (mass (.q (xs.map enc)))) len
    rw [mass_q (xs.map out)]
    simp only [most]; omega

theorem Runs.cond {p f g : Form} {x v : Obj} {b : Bool} (hq : Runs defs reg T p x (tv b))
    (hf : b = true → Runs defs reg T f x v) (hg : b = false → Runs defs reg T g x v) : Runs defs reg T (.cond p f g) x v := by
  obtain ⟨a, ha, ha1, _⟩ := hq
  have hc := hp.on.baseDefs.base.cond
  cases b with
  | true =>
    obtain ⟨c, hc', h1, h2⟩ := hf rfl
    refine ⟨1 + a + c, (Steps.steps_cond hc).mpr ⟨_, _, _, ha, by rw [isT_toV, holds_tv]; exact hc', rfl⟩, ?_, ?_⟩
    · simp only [cost]; omega
    · simp only [most]; omega
  | false =>
    obtain ⟨c, hc', h1, h2⟩ := hg rfl
    refine ⟨1 + a + c, (Steps.steps_cond hc).mpr ⟨_, _, _, ha, by rw [isT_toV, holds_tv]; exact hc', rfl⟩, ?_, ?_⟩
    · simp only [cost]; omega
    · simp only [most]; omega

theorem Runs.nil {x : Obj} : Runs defs reg T (listF []) x (.q []) := .pure hp rfl rfl

theorem Runs.cons {f : Form} {fs : List Form} {x v : Obj} {vs : List Obj} (hf : Runs defs reg T f x v)
    (hs : Runs defs reg T (listF fs) x (.q vs)) : Runs defs reg T (listF (f :: fs)) x (.q (v :: vs)) :=
  .comp hp (.pair hp hf hs) (.pure hp rfl (by rw [evF_prim, prim_apndl]))

theorem Runs.op {k : String} {f : Form} {x u v : Obj} (hk : (k == "dedup") = false) (hf : Runs defs reg T f x u)
    (h : prim k u = some v) : Runs defs reg T (op k f) x v := .comp hp hf (.pure (f := .prim k) hp hk h)

theorem Runs.bin {k : String} {f g : Form} {x a b v : Obj} (hk : (k == "dedup") = false) (hf : Runs defs reg T f x a)
    (hg : Runs defs reg T g x b) (h : prim k (.q [a, b]) = some v) : Runs defs reg T (bin k f g) x v :=
  .op hp hk (.pair hp hf hg) h

theorem Runs.const {o x : Obj} : Runs defs reg T (.const o) x o := .pure hp rfl rfl

theorem Runs.one {f : Form} {x v : Obj} (h : Runs defs reg T f x v) : Runs defs reg T (.alpha f) (.q [x]) (.q [v]) :=
  .each (α := Unit) hp (xs := [()]) (enc := fun _ => x) (out := fun _ => v) fun _ _ => h

theorem Runs.when {p f g : Form} {x v : Obj} {b : Bool} (hu : p.usesDedup = false) (hq : evF p x = some (tv b))
    (hf : b = true → Runs defs reg T f x v) (hg : b = false → Runs defs reg T g x v) : Runs defs reg T (.cond p f g) x v :=
  .cond hp (.pure hp hu hq) hf hg

/-- A list kept once. The tariff says what the library takes for it. -/
theorem Runs.once (hT : ∀ xs : List Obj, dedupAtK (.q xs) ≤ T.steps "dedup" (mass (.q xs)) ∧ mass (.q (dedupL xs)) ≤ T.size "dedup" (mass (.q xs)))
    {xs : List Obj} (small : xs.length < 2 ^ 62) : Runs defs reg T (.prim "dedup") (.q xs) (.q (dedupL xs)) := by
  obtain ⟨k, hk, hle⟩ := (keyedSteps_base hp.on reg).2 xs small
  refine ⟨k, hk, Nat.le_trans hle ?_, (hT xs).2⟩
  rw [pkBase, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  exact (hT xs).1

end
end Core.Reach
