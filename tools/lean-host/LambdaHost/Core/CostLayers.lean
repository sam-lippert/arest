import LambdaHost.Core.Paying

/-! # A tariff for an app, a layer at a time

The definitions that a write runs are written in layers: the two that read a state, over the store's own; those that the
compile writes of each fact type, over these; apply, which asks one of them by its name; and the two loops of a level, over
all of them. What a layer takes is the text of its forms over the tariff of the layers below, so the tariff of an app
follows from the app alone and from what its store answers of a lookup. -/
namespace Core.Reach
open Mu Algebra

/-- The operations that a form names. -/
def Form.names : Form → List String
  | .prim p => [p]
  | .sel _ | .const _ => []
  | .comp f g | .pair f g => names f ++ names g
  | .alpha f | .filter f | .iter _ f | .insert f => names f
  | .cond p f g => names p ++ names f ++ names g

/-- Two tariffs that say the same of what a form names bound it alike. -/
theorem same_bound {T T' : Tariff} : ∀ (f : Form), (∀ p ∈ Form.names f, T.steps p = T'.steps p ∧ T.size p = T'.size p) →
    most T f = most T' f ∧ cost T f = cost T' f
  | .prim p, h => ⟨funext fun n => congrFun (h p (by simp [Form.names])).2 n, funext fun n => congrFun (h p (by simp [Form.names])).1 n⟩
  | .sel _, _ => ⟨rfl, rfl⟩
  | .const _, _ => ⟨rfl, rfl⟩
  | .comp f g, h => by
    obtain ⟨a, b⟩ := same_bound f fun p hp => h p (by simp [Form.names, hp])
    obtain ⟨c, d⟩ := same_bound g fun p hp => h p (by simp [Form.names, hp])
    exact ⟨funext fun n => by simp only [most, a, c], funext fun n => by simp only [cost, b, c, d]⟩
  | .pair f g, h => by
    obtain ⟨a, b⟩ := same_bound f fun p hp => h p (by simp [Form.names, hp])
    obtain ⟨c, d⟩ := same_bound g fun p hp => h p (by simp [Form.names, hp])
    exact ⟨funext fun n => by simp only [most, a, c], funext fun n => by simp only [cost, b, d]⟩
  | .alpha f, h => by
    obtain ⟨a, b⟩ := same_bound f fun p hp => h p (by simpa [Form.names] using hp)
    exact ⟨funext fun n => by simp only [most, a], funext fun n => by simp only [cost, b]⟩
  | .filter f, h => by
    obtain ⟨_, b⟩ := same_bound f fun p hp => h p (by simpa [Form.names] using hp)
    exact ⟨rfl, funext fun n => by simp only [cost, b]⟩
  | .cond p f g, h => by
    obtain ⟨_, b0⟩ := same_bound p fun q hq => h q (by simp [Form.names, hq])
    obtain ⟨a, b⟩ := same_bound f fun p hp => h p (by simp [Form.names, hp])
    obtain ⟨c, d⟩ := same_bound g fun p hp => h p (by simp [Form.names, hp])
    exact ⟨funext fun n => by simp only [most, a, c], funext fun n => by simp only [cost, b0, b, d]⟩
  | .iter k f, h => by
    obtain ⟨a, b⟩ := same_bound f fun p hp => h p (by simpa [Form.names] using hp)
    exact ⟨funext fun n => by simp only [most, a], funext fun n => by simp only [cost, most, a, b]⟩
  | .insert f, h => by
    obtain ⟨a, b⟩ := same_bound f fun p hp => h p (by simpa [Form.names] using hp)
    exact ⟨funext fun n => by simp only [most, a], funext fun n => by simp only [cost, most, a, b]⟩

/-- A tariff that says something else of some names. -/
def Tariff.but (T : Tariff) (is : String → Bool) (s m : String → Nat → Nat) (hs : ∀ p {a b}, a ≤ b → s p a ≤ s p b)
    (hm : ∀ p {a b}, a ≤ b → m p a ≤ m p b) : Tariff where
  steps p n := if is p then s p n else T.steps p n
  size p n := if is p then m p n else T.size p n
  stepsUp p _ _ h := by
    split
    · exact hs p h
    · exact T.stepsUp p h
  sizeUp p _ _ h := by
    split
    · exact hm p h
    · exact T.sizeUp p h

/-- A definition by its name: the form that it stands for, and what it takes beside it as it is written (Takes). -/
structure Written where
  name : String
  form : Form
  more : Nat
  times : Nat

/-- The sum over those of a name. -/
def ofName (ds : List Written) (g : Written → Nat → Nat) (p : String) (n : Nat) : Nat := ((ds.filter (·.name == p)).map (g · n)).sum

theorem sum_up {α : Type} {g h : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, g a ≤ h a) → (l.map g).sum ≤ (l.map h).sum
  | [], _ => Nat.le_refl _
  | a :: l, k => by
    have := k a List.mem_cons_self
    have := sum_up fun b hb => k b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_ge {α : Type} {g : α → Nat} {a : α} : ∀ {l : List α}, a ∈ l → g a ≤ (l.map g).sum
  | b :: l, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := sum_ge (g := g) h; omega

theorem ofName_up {ds : List Written} {g : Written → Nat → Nat} (hg : ∀ d {a b}, a ≤ b → g d a ≤ g d b) (p : String) {a b : Nat} (h : a ≤ b) :
    ofName ds g p a ≤ ofName ds g p b := sum_up fun d _ => hg d h
theorem ofName_ge {ds : List Written} {g : Written → Nat → Nat} {d : Written} (hd : d ∈ ds) (n : Nat) : g d n ≤ ofName ds g d.name n :=
  sum_ge (g := fun d => g d n) (List.mem_filter.mpr ⟨hd, beq_self_eq_true _⟩)

/-- The steps and the answer of definitions over a tariff. -/
def stepsOver (T : Tariff) (d : Written) (n : Nat) : Nat := d.more + d.times * cost T d.form n
def sizeOver (T : Tariff) (d : Written) (n : Nat) : Nat := most T d.form n
theorem stepsOver_up (T : Tariff) (d : Written) {a b : Nat} (h : a ≤ b) : stepsOver T d a ≤ stepsOver T d b :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost_up (.refl T) d.form h)) _
theorem sizeOver_up (T : Tariff) (d : Written) {a b : Nat} (h : a ≤ b) : sizeOver T d a ≤ sizeOver T d b := most_up (.refl T) d.form h

def isOf (ds : List Written) (p : String) : Bool := ds.any (·.name == p)
theorem isOf_mem {ds : List Written} {d : Written} (h : d ∈ ds) : isOf ds d.name = true := List.any_eq_true.mpr ⟨d, h, by simp⟩

/-- What a layer of definitions adds to a tariff. -/
def Tariff.layer (G : Tariff) (ds : List Written) : Tariff :=
  G.but (isOf ds) (ofName ds (stepsOver (library G))) (ofName ds (sizeOver (library G)))
    (fun p _ _ h => ofName_up (fun d => stepsOver_up _ d) p h) (fun p _ _ h => ofName_up (fun d => sizeOver_up _ d) p h)

/-- The names of the store's own operations, of the library's and of the functions of values. -/
def basic : List String := ours ++ givenNames ++ ["rmap:runs", "implode", "file:at", "file:read"]

/-- How a store answers a lookup: the steps that it takes at most and what the answer holds at most, by how much the lookup is
asked with, and by nothing else. -/
structure Pace where
  steps : Nat → Nat
  size : Nat → Nat
  stepsUp : ∀ {m n}, m ≤ n → steps m ≤ steps n
  sizeUp : ∀ {m n}, m ≤ n → size m ≤ size n

/-- The tariff of these, where the store answers a lookup at this pace. -/
noncomputable def storeG (P : Pace) : Tariff :=
  givenTariff.but (fun p => p == "rmap:runs" || p == "implode" || p == "file:at" || p == "file:read")
    (fun p n => if p = "rmap:runs" then 165 + 361 * n else if p = "implode" then 1 else P.steps n)
    (fun p n => if p = "rmap:runs" then 2 * n else if p = "implode" then 1 + n + n * n else P.size n)
    (fun p a b h => by repeat' split
                       all_goals first | exact P.stepsUp h | omega)
    (fun p a b h => by have := Nat.mul_le_mul h h; repeat' split
                       all_goals first | exact P.sizeUp h | omega)

/-- Layers of definitions, one over another. -/
def Tariff.over : Tariff → List (List Written) → Tariff
  | G, [] => G
  | G, L :: Ls => (G.layer L).over Ls

/-- Each layer names what stands below it, and defines nothing that does. -/
def Layered (known : String → Prop) : List (List Written) → Prop
  | [] => True
  | L :: Ls => (∀ d ∈ L, (∀ p ∈ Form.names d.form, known p) ∧ ¬ known d.name) ∧ Layered (fun p => known p ∨ isOf L p = true) Ls

theorem Layered.above : ∀ {Ls : List (List Written)} {known : String → Prop}, Layered known Ls → ∀ {p : String}, known p → ∀ L ∈ Ls, isOf L p = false
  | L :: Ls, known, h, p, k, L', hL => by
    rcases List.mem_cons.mp hL with rfl | hL
    · rw [isOf, List.any_eq_false]
      exact fun d hd e => (h.1 d hd).2 (beq_iff_eq.mp e ▸ k)
    · exact h.2.above (.inl k) L' hL

theorem over_of : ∀ {Ls : List (List Written)} {G : Tariff} {p : String}, (∀ L ∈ Ls, isOf L p = false) →
    (G.over Ls).steps p = G.steps p ∧ (G.over Ls).size p = G.size p
  | [], _, _, _ => ⟨rfl, rfl⟩
  | L :: Ls, G, p, h => by
    have a := over_of (Ls := Ls) (G := G.layer L) fun L' hL => h L' (List.mem_cons_of_mem _ hL)
    have b : (G.layer L).steps p = G.steps p ∧ (G.layer L).size p = G.size p := by
      have := h L List.mem_cons_self
      exact ⟨funext fun _ => ite_eq_right (by simp [this]), funext fun _ => ite_eq_right (by simp [this])⟩
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem library_same {G G' : Tariff} {p : String} (h : G.steps p = G'.steps p ∧ G.size p = G'.size p) :
    (library G).steps p = (library G').steps p ∧ (library G).size p = (library G').size p :=
  ⟨funext fun n => by simp only [library, h.1], funext fun n => by simp only [library, h.2]⟩

/-- Each definition takes, over all the layers, no more than they say of its name. -/
theorem Layered.within : ∀ {Ls : List (List Written)} {known : String → Prop} {G : Tariff}, Layered known Ls → ∀ L ∈ Ls, ∀ d ∈ L, ∀ n,
    stepsOver (library (G.over Ls)) d n ≤ (G.over Ls).steps d.name n ∧ sizeOver (library (G.over Ls)) d n ≤ (G.over Ls).size d.name n
  | L :: Ls, known, G, h, L', hL, d, hd, n => by
    rcases List.mem_cons.mp hL with rfl | hL
    · have all : ∀ {p : String}, known p → ∀ L ∈ L' :: Ls, isOf L p = false := h.above
      have same := same_bound (T := library (G.over (L' :: Ls))) (T' := library G) d.form fun p hp => library_same (over_of (all ((h.1 d hd).1 p hp)))
      have up := over_of (Ls := Ls) (G := G.layer L') (h.2.above (.inr (isOf_mem hd)))
      have at_ : (G.layer L').steps d.name n = ofName L' (stepsOver (library G)) d.name n ∧ (G.layer L').size d.name n = ofName L' (sizeOver (library G)) d.name n :=
        ⟨ite_eq_left (isOf_mem hd), ite_eq_left (isOf_mem hd)⟩
      simp only [stepsOver, sizeOver, same.1, same.2]
      rw [Tariff.over, up.1, up.2, at_.1, at_.2]
      exact ⟨ofName_ge (g := stepsOver (library G)) hd n, ofName_ge (g := sizeOver (library G)) hd n⟩
    · exact h.2.within (G := G.layer L) L' hL d hd n

/-- The layers of an app. -/
structure Layers where
  /-- what reads a state, and what the compile writes of each fact type, a layer over another -/
  mids : List (List Written)
  /-- the loops of a level, each by its body -/
  top : List Written

namespace Layers
variable (D : Layers) (P : Pace) (rounds M : Nat)

noncomputable def g2 : Tariff := (storeG P).over D.mids

/-- apply asks one of the definitions: it takes no more than all of them would. -/
noncomputable def g3 : Tariff :=
  (D.g2 P).but (· == "apply") (fun _ n => (D.mids.flatten.map fun d => (D.g2 P).steps d.name n + 1).sum)
    (fun _ n => (D.mids.flatten.map fun d => (D.g2 P).size d.name n).sum)
    (fun _ _ _ h => sum_up fun d _ => Nat.succ_le_succ ((D.g2 P).stepsUp d.name h)) (fun _ _ _ h => sum_up fun d _ => (D.g2 P).sizeUp d.name h)

/-- A loop takes its rounds, each holding M at most. -/
noncomputable def g4 : Tariff :=
  (D.g3 P).but (isOf D.top) (ofName D.top fun d _ => d.more + d.times * roundsK (library (D.g3 P)) (someAt 2) d.form rounds M) (fun _ _ => M)
    (fun p _ _ h => ofName_up (fun _ => fun _ => Nat.le_refl _) p h) (fun _ _ _ _ => Nat.le_refl _)

/-- Each layer names what stands below it, and no name has two meanings. -/
structure Ordered : Prop where
  mids : Layered (· ∈ basic) D.mids
  ne : ∀ d ∈ D.mids.flatten, d.name ≠ "apply" ∧ isOf D.top d.name = false
  top : ∀ d ∈ D.top, (∀ p ∈ Form.names d.form, p ∈ basic ∨ isOf D.mids.flatten p = true ∨ p = "apply") ∧ d.name ∉ basic ∧ d.name ≠ "apply"

end Layers

section
variable {D : Layers} {P : Pace} {rounds M : Nat} (o : D.Ordered)
include o

omit o in
theorem but_of {T : Tariff} {is : String → Bool} {s m} {hs hm} {p : String} (h : is p = false) :
    (T.but is s m hs hm).steps p = T.steps p ∧ (T.but is s m hs hm).size p = T.size p :=
  ⟨funext fun _ => ite_eq_right (by simp [h]), funext fun _ => ite_eq_right (by simp [h])⟩

omit o in
theorem but_at {T : Tariff} {is : String → Bool} {s m} {hs hm} {p : String} (h : is p = true) :
    (T.but is s m hs hm).steps p = s p ∧ (T.but is s m hs hm).size p = m p :=
  ⟨funext fun _ => ite_eq_left h, funext fun _ => ite_eq_left h⟩

omit o in
theorem g3_of {p : String} (h : p ≠ "apply") : (D.g3 P).steps p = (D.g2 P).steps p ∧ (D.g3 P).size p = (D.g2 P).size p :=
  but_of (by simpa using h)
omit o in
theorem g3_at (n : Nat) : (D.g3 P).steps "apply" n = (D.mids.flatten.map fun d => (D.g2 P).steps d.name n + 1).sum ∧
    (D.g3 P).size "apply" n = (D.mids.flatten.map fun d => (D.g2 P).size d.name n).sum := ⟨rfl, rfl⟩
omit o in
theorem g4_of {p : String} (h : isOf D.top p = false) :
    (D.g4 P rounds M).steps p = (D.g3 P).steps p ∧ (D.g4 P rounds M).size p = (D.g3 P).size p := but_of h
omit o in
theorem g4_at {p : String} (h : isOf D.top p = true) (n : Nat) :
    (D.g4 P rounds M).steps p n = ofName D.top (fun d _ => d.more + d.times * roundsK (library (D.g3 P)) (someAt 2) d.form rounds M) p n ∧
      (D.g4 P rounds M).size p n = M := ⟨ite_eq_left h, ite_eq_left h⟩

theorem isOf_basic {p : String} (h : p ∈ basic) : isOf D.top p = false ∧ p ≠ "apply" := by
  refine ⟨?_, ?_⟩
  · rw [isOf, List.any_eq_false]
    exact fun d hd e => (o.top d hd).2.1 (beq_iff_eq.mp e ▸ h)
  · rintro rfl
    exact absurd h (by decide)

theorem isOf_mid {p : String} (h : isOf D.mids.flatten p = true) : isOf D.top p = false ∧ p ≠ "apply" := by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp e
  subst e
  exact ⟨(o.ne d hd).2, (o.ne d hd).1⟩

/-- What the store's own operations take is the same over every layer. -/
theorem basic_same {p : String} (h : p ∈ basic) :
    ((D.g4 P rounds M).steps p = (storeG P).steps p ∧ (D.g4 P rounds M).size p = (storeG P).size p) := by
  obtain ⟨c, d⟩ := isOf_basic o h
  have h4 := g4_of (P := P) (rounds := rounds) (M := M) c
  have h3 := g3_of (D := D) (P := P) d
  have h2 := over_of (G := storeG P) (o.mids.above h)
  exact ⟨(h4.1.trans h3.1).trans h2.1, (h4.2.trans h3.2).trans h2.2⟩

theorem defs_same {p : String} (h : isOf D.top p = false) (ne : p ≠ "apply") :
    ((D.g4 P rounds M).steps p = (D.g2 P).steps p ∧ (D.g4 P rounds M).size p = (D.g2 P).size p) := by
  have h4 := g4_of (P := P) (rounds := rounds) (M := M) h
  have h3 := g3_of (D := D) (P := P) ne
  exact ⟨h4.1.trans h3.1, h4.2.trans h3.2⟩

theorem top_apply : isOf D.top "apply" = false := by
  rw [isOf, List.any_eq_false]
  exact fun d hd e => (o.top d hd).2.2 (beq_iff_eq.mp e)

omit o in
theorem ours_basic {p : String} (h : p ∉ basic) : p ∉ ours := fun k => h (List.mem_append_left _ (List.mem_append_left _ k))

/-- No definition of a layer has a name of the store's or the library's. -/
theorem mid_basic {d : Written} (hd : d ∈ D.mids.flatten) : d.name ∉ basic := fun h => by
  obtain ⟨L, hL, hd⟩ := List.mem_flatten.mp hd
  have := o.mids.above h L hL
  rw [isOf_mem hd] at this; cases this

/-- apply takes what any definition does, and one more. -/
theorem apply_ge {d : Written} (hd : d ∈ D.mids.flatten) (n : Nat) :
    (library (D.g4 P rounds M)).steps d.name n + 1 ≤ (library (D.g4 P rounds M)).steps "apply" n ∧
      (library (D.g4 P rounds M)).size d.name n ≤ (library (D.g4 P rounds M)).size "apply" n := by
  have a := library_of (G := D.g4 P rounds M) (ours_basic (mid_basic o hd))
  have b := library_of (G := D.g4 P rounds M) (p := "apply") (by decide)
  have c := defs_same (P := P) (rounds := rounds) (M := M) o (o.ne d hd).2 (o.ne d hd).1
  have e := g4_of (P := P) (rounds := rounds) (M := M) (top_apply o)
  have f := g3_at (D := D) (P := P) n
  rw [a.1, a.2, b.1, b.2, c.1, c.2, e.1, e.2]
  exact ⟨by rw [f.1]; exact sum_ge (g := fun d => (D.g2 P).steps d.name n + 1) hd,
    by rw [f.2]; exact sum_ge (g := fun d => (D.g2 P).size d.name n) hd⟩

omit o in
/-- What a definition of a layer names stands below the loops. -/
theorem names_mid : ∀ {Ls : List (List Written)} {known : String → Prop}, Layered known Ls → ∀ L ∈ Ls, ∀ d ∈ L, ∀ p ∈ Form.names d.form, known p ∨ isOf Ls.flatten p = true
  | L :: Ls, known, h, L', hL, d, hd, p, hp => by
    rcases List.mem_cons.mp hL with rfl | hL
    · exact .inl ((h.1 d hd).1 p hp)
    · rcases names_mid h.2 L' hL d hd p hp with (k | k) | k
      · exact .inl k
      · exact .inr (by rw [List.flatten_cons, isOf, List.any_append]; simp only [isOf] at k; simp [k])
      · exact .inr (by rw [List.flatten_cons, isOf, List.any_append]; simp only [isOf] at k; simp [k])

variable {defs : Defs} {reg : Reg}

/-- **What the compile writes of a fact type takes what the tariff says.** -/
theorem mid_std {d : Written} (hd : d ∈ D.mids.flatten) (takes : Takes defs reg d.name d.form.toV d.more d.times) :
    (paying defs reg (library (D.g4 P rounds M)) rounds M).Std d.name d.form := by
  obtain ⟨L, hL, hd'⟩ := List.mem_flatten.mp hd
  refine ⟨d.more, d.times, takes, fun n => ?_⟩
  have same := same_bound (T := library (D.g4 P rounds M)) (T' := library (D.g2 P)) d.form fun p hp => library_same (by
    rcases names_mid o.mids L hL d hd' p hp with h | h
    · exact defs_same o (isOf_basic o h).1 (isOf_basic o h).2
    · exact defs_same o (isOf_mid o h).1 (isOf_mid o h).2)
  have a := library_of (G := D.g4 P rounds M) (ours_basic (mid_basic o hd))
  have b := defs_same (P := P) (rounds := rounds) (M := M) o (o.ne d hd).2 (o.ne d hd).1
  have w := o.mids.within (G := storeG P) L hL d hd' n
  refine ⟨?_, ?_, apply_ge o hd n⟩
  · rw [same.2, a.1, b.1]; exact w.1
  · rw [same.1, a.2, b.2]; exact w.2

/-- **And a loop of a level, of as many rounds and as much in each as it may hold.** -/
theorem top_loop {d : Written} (hd : d ∈ D.top) (takes : Takes defs reg d.name (form "WHILE" [(someAt 2).toV, d.form.toV]) d.more d.times) :
    (paying defs reg (library (D.g4 P rounds M)) rounds M).Loop d.name d.form := by
  obtain ⟨names, nb, ne⟩ := o.top d hd
  refine ⟨d.more, d.times, takes, fun n => ?_⟩
  have sm : ∀ p, (p ∈ basic ∨ isOf D.mids.flatten p = true ∨ p = "apply") →
      (library (D.g4 P rounds M)).steps p = (library (D.g3 P)).steps p ∧ (library (D.g4 P rounds M)).size p = (library (D.g3 P)).size p :=
    fun p hp => library_same (g4_of (by
      rcases hp with h | h | rfl
      · exact (isOf_basic o h).1
      · exact (isOf_mid o h).1
      · exact top_apply o))
  have same := same_bound d.form fun p hp => sm p (names p hp)
  have test := same_bound (someAt 2) fun p hp => sm p (.inl (by
    simp only [someAt, op, Form.names, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide))
  have a := library_of (G := D.g4 P rounds M) (ours_basic nb)
  have c := g4_at (P := P) (rounds := rounds) (M := M) (isOf_mem hd) n
  constructor
  · rw [roundsK, same.2, test.2, a.1, c.1]
    exact ofName_ge (g := fun d _ => d.more + d.times * roundsK (library (D.g3 P)) (someAt 2) d.form rounds M) hd n
  · rw [a.2, c.2]; exact Nat.le_refl _

theorem layers_fair : FairGiven (D.g4 P rounds M) := fun p hp x v h => by
  have a := basic_same (P := P) (rounds := rounds) (M := M) o (p := p) (List.mem_append_left _ (List.mem_append_right _ hp))
  have b : (storeG P).steps p = givenTariff.steps p ∧ (storeG P).size p = givenTariff.size p := but_of (by
    have : ∀ q ∈ givenNames, (q == "rmap:runs" || q == "implode" || q == "file:at" || q == "file:read") = false := by decide
    exact this p hp)
  rw [a.1, a.2, b.1, b.2]; exact givenTariff_fair p hp x v h

/-- **An app's tariff is steady**: of the store's lookups it says what they take, and all else follows from the app. -/
theorem layers_steady (hB : OnBase defs) : Steady (paying defs reg (library (D.g4 P rounds M)) rounds M) := by
  have at' : ∀ p ∈ ["rmap:runs", "implode"], (D.g4 P rounds M).steps p = (storeG P).steps p ∧ (D.g4 P rounds M).size p = (storeG P).size p :=
    fun p hp => basic_same o (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide)
  refine paying_steady hB (layers_fair o) (fun n => ?_) (fun n => ?_) rounds M
  · rw [(at' "rmap:runs" (by simp)).1, (at' "rmap:runs" (by simp)).2]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rw [(at' "implode" (by simp)).1, (at' "implode" (by simp)).2]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- What a lookup takes and holds, over the whole. -/
theorem lookup_tariff {p : String} (h : p = "file:at" ∨ p = "file:read") (n : Nat) :
    (library (D.g4 P rounds M)).steps p n = P.steps n ∧ (library (D.g4 P rounds M)).size p n = P.size n := by
  have a := library_of (G := D.g4 P rounds M) (p := p) (by rcases h with rfl | rfl <;> decide)
  have b := basic_same (P := P) (rounds := rounds) (M := M) o (p := p) (by rcases h with rfl | rfl <;> decide)
  rw [a.1, a.2, b.1, b.2]
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

end
end Core.Reach
