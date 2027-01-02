import LambdaHost.Core.Calc
import LambdaHost.Core.WayRuns

/-! # The two ways that there are of answering a whole write

That the mu answers so (answering), which needs no limit, and that it does in no more steps than a tariff says (paying).
A definition may be written otherwise than the form it stands for, as an object that its function is made of or with a part
that recurs kept once, so its steps are the form's times b and a more (Takes). -/
namespace Core.Reach
open Mu Algebra

section
variable (defs : Defs) (reg : Reg)

/-- That the mu answers so. -/
def answering (rounds : Nat) : Calc where
  R := Ans defs reg
  C k x v := Den defs reg (.s k) x.toV = some v.toV
  Std k f := Reach.Stands defs reg k f
  Loop k f := Den defs reg (.s k) = Den defs reg (form "WHILE" [(someAt 2).toV, f.toV])
  rounds := rounds
  small _ := True

/-- Asked by a name, what a function answers in j steps takes at most b times as many and a more. -/
def Takes (k : String) (g : V) (a b : Nat) : Prop :=
  ∀ x v j, Steps.Steps defs reg g x v j → ∃ i, i ≤ a + b * j ∧ Steps.Steps defs reg (.s k) x v i

/-- The steps of a loop of so many rounds at most, of which each holds M at most. -/
def roundsK (T : Tariff) (test f : Form) (n M : Nat) : Nat := 1 + cost T test M + n * (cost T test M + cost T f M)

theorem roundsK_up (T : Tariff) (test f : Form) {m n : Nat} (h : m ≤ n) (M : Nat) : roundsK T test f m M ≤ roundsK T test f n M := by
  have := Nat.mul_le_mul_right (cost T test M + cost T f M) h
  simp only [roundsK]; omega

/-- That the mu answers so within a tariff, where a loop takes so many rounds at most and holds M at most. -/
def paying (T : Tariff) (rounds M : Nat) : Calc where
  R := Runs defs reg T
  C k x v := ∃ j, Steps.Steps defs reg (.s k) x.toV v.toV j ∧ j + 1 ≤ T.steps "apply" (mass x) ∧ mass v ≤ T.size "apply" (mass x)
  Std k f := ∃ a b, Takes defs reg k f.toV a b ∧ ∀ n, a + b * cost T f n ≤ T.steps k n ∧ most T f n ≤ T.size k n ∧
    T.steps k n + 1 ≤ T.steps "apply" n ∧ T.size k n ≤ T.size "apply" n
  Loop k f := ∃ a b, Takes defs reg k (form "WHILE" [(someAt 2).toV, f.toV]) a b ∧
    ∀ n, a + b * roundsK T (someAt 2) f rounds M ≤ T.steps k n ∧ M ≤ T.size k n
  rounds := rounds
  small x := mass x ≤ M

end

theorem Rounds.last {c : Calc} {test f : Form} {n : Nat} {x v : Obj} (h : Rounds c test f n x v) : c.small v := by
  induction h with
  | stop _ h => exact h
  | step _ _ _ _ ih => exact ih

section
variable {defs : Defs} {reg : Reg}

/-- A loop's rounds are its answer. -/
theorem Rounds.den (hB : OnBase defs) {c : Calc} (hc : ∀ {f x v}, c.R f x v → Ans defs reg f x v) {test f : Form} (hu : test.usesDedup = false)
    {n : Nat} {x v : Obj} (h : Rounds c test f n x v) : Den defs reg (form "WHILE" [test.toV, f.toV]) x.toV = some v.toV := by
  have hw := hB.dedupDefs.while_
  induction h with
  | stop t _ =>
    obtain ⟨a, ha⟩ := Steps.Steps.den_iff.mpr (Ans.pure (reg := reg) hB.coreDefs hu t)
    exact Steps.Steps.den_iff.mp ⟨_, steps_while_stop hw ha (by rw [isT_toV, holds_tv])⟩
  | step t _ b _ ih =>
    obtain ⟨a, ha⟩ := Steps.Steps.den_iff.mpr (Ans.pure (reg := reg) hB.coreDefs hu t)
    obtain ⟨k, hk⟩ := Steps.Steps.den_iff.mpr (hc b)
    obtain ⟨j, hj⟩ := Steps.Steps.den_iff.mpr ih
    exact Steps.Steps.den_iff.mp ⟨_, steps_while_step hw ha (by rw [isT_toV, holds_tv]) hk hj⟩

/-- A loop's rounds are its answer, and what each may hold bounds its steps. -/
theorem Rounds.steps {T : Tariff} (hp : Paid defs T) {c : Calc} (hc : ∀ {f x v}, c.R f x v → Runs defs reg T f x v) {M : Nat}
    (hM : ∀ {x}, c.small x → mass x ≤ M) {test f : Form} (hu : test.usesDedup = false) {n : Nat} {x v : Obj} (h : Rounds c test f n x v) :
    ∃ j, j ≤ roundsK T test f n M ∧ Steps.Steps defs reg (form "WHILE" [test.toV, f.toV]) x.toV v.toV j := by
  have hw := hp.on.dedupDefs.while_
  induction h with
  | stop t s =>
    obtain ⟨a, ha, le, _⟩ := Runs.pure (reg := reg) hp hu t
    refine ⟨_, ?_, steps_while_stop hw ha (by rw [isT_toV, holds_tv])⟩
    have := Nat.le_trans le (cost_up (.refl T) test (hM s))
    simp only [roundsK]; omega
  | @step n x y z t s b _ ih =>
    obtain ⟨a, ha, le, _⟩ := Runs.pure (reg := reg) hp hu t
    obtain ⟨k, hk, le', _⟩ := hc b
    obtain ⟨j, le'', hj⟩ := ih
    refine ⟨_, ?_, steps_while_step hw ha (by rw [isT_toV, holds_tv]) hk hj⟩
    have h1 := Nat.le_trans le (cost_up (.refl T) test (hM s))
    have h2 := Nat.le_trans le' (cost_up (.refl T) f (hM s))
    simp only [roundsK, Nat.succ_mul] at le'' ⊢; omega

/-- rmap:runs over pairs of a name and something: the neighbours of one name together, and the steps for them. -/
theorem runs_steps (hB : OnBase defs) {α : Type} (name : α → String) (enc : α → Obj) (xs : List α) (few : xs.length < 2 ^ 61) :
    ∃ k, k ≤ runsK xs.length ∧ Steps.Steps defs reg (.s "rmap:runs") (Obj.q (xs.map fun x => .q [.a (name x), enc x])).toV
      (Obj.q ((DS.runsL (fun a b => name a == name b) xs).map fun r => .q (r.map fun x => .q [.a (name x), enc x]))).toV k := by
  let key : V → V := fun v => match v with | .q a => a.getD 0 (.s "") | _ => .s ""
  let e : α → V := fun x => (Obj.q [.a (name x), enc x]).toV
  have hk : ∀ x ∈ xs.map e, (select (m := Except String) 1 x).toOption = some (key x) := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    simp only [e, toV_pair]
    rfl
  have h := k_runs (reg := reg) hB.dedupDefs key (xs.map e) (by simp [Small]; omega) hk
  have same : ∀ a b, sameK key (e a) (e b) = (name a == name b) := by
    intro a b
    simp only [sameK, key, e, toV_pair]
    show veq (.s (name a)) (.s (name b)) = _
    exact veq_toV (.a (name a)) (.a (name b)) |>.trans (by simp [Obj.beq])
  rw [runsL_map _ _ e same] at h
  have hx : (Obj.q (xs.map fun x => .q [.a (name x), enc x])).toV = .q (xs.map e).toArray := by
    rw [toV_q, List.map_map]; rfl
  have hv : encR ((DS.runsL (fun a b => name a == name b) xs).map (·.map e)) =
      (Obj.q ((DS.runsL (fun a b => name a == name b) xs).map fun r => .q (r.map fun x => .q [.a (name x), enc x]))).toV := by
    rw [encR, toV_q, List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, toV_q, List.map_map]
    rfl
  obtain ⟨k, hk, le⟩ := h
  rw [hv, ← hx] at hk
  exact ⟨k, by simpa using le, DenK_iff.mp hk⟩

theorem implode_ans (hB : OnBase defs) (sep : String) (ys : List String) :
    Den defs reg (.s "implode") (Obj.q [.a sep, .q (ys.map .a)]).toV = some (Obj.a (sep.intercalate ys)).toV := by
  have := Den_implode (reg := reg) hB.dedupDefs sep (ys.map fun y => (Obj.a y).toV) (by
    intro p hp
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    rfl)
  rw [show (ys.map fun y => (Obj.a y).toV).map txt = ys from by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)] at this
  rw [toV_pair, toV_q, List.map_map]
  exact this

/-- **That the mu answers so is steady.** -/
theorem answering_steady (hB : OnBase defs) (rounds : Nat) : Steady (answering defs reg rounds) where
  toWay := .ans hB
  same h h' := Option.some.inj (Eq.trans (Eq.symm h) h')
  runs name enc xs few := by
    obtain ⟨k, _, h⟩ := runs_steps (reg := reg) hB name enc xs few
    exact Steps.Steps.den_iff.mp ⟨k, h⟩
  implode sep ys := implode_ans hB sep ys
  apply {k x v} h := by
    show Den defs reg (.s "apply") (Obj.q [.a k, x]).toV = _
    rw [toV_pair, Den_apply defs reg hB.baseDefs.base.apply _ _]
    exact h
  said h r := (congrFun h _).trans r
  named {k f x v} e h r := by
    show Den defs reg (primV k) x.toV = _
    rw [e]; exact (congrFun h _).trans r
  loop {k f n x v} e h _ r := by
    show Den defs reg (primV k) x.toV = _
    rw [e]
    exact (congrFun h _).trans (r.den hB (fun h => h) (test := someAt 2) rfl)

theorem library_of {G : Tariff} {p : String} (h : p ∉ ours) : (library G).steps p = G.steps p ∧ (library G).size p = G.size p :=
  ⟨funext fun _ => ite_eq_right h, funext fun _ => ite_eq_right h⟩

theorem massL_map_texts : ∀ ys : List String, massL (ys.map .a) = ys.length + (ys.map String.length).sum
  | [] => by simp [massL]
  | y :: ys => by rw [List.map_cons, massL, mass, massL_map_texts ys]; simp; omega

theorem intercalate_length (sep : String) : ∀ ys : List String, (sep.intercalate ys).length ≤ (ys.map String.length).sum + ys.length * sep.length
  | [] => by simp
  | [y] => by simp
  | y :: z :: ys => by
    have := intercalate_length sep (z :: ys)
    rw [String.intercalate_cons_cons, String.length_append, String.length_append, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem runs_mass {α : Type} (same : α → α → Bool) (e : α → Obj) (xs : List α) :
    mass (.q ((DS.runsL same xs).map fun r => .q (r.map e))) ≤ 2 * mass (.q (xs.map e)) := by
  have all : ∀ rs : List (List α), massL (rs.map fun r => .q (r.map e)) = rs.length + massL (rs.flatten.map e) := by
    intro rs
    induction rs with
    | nil => simp [massL]
    | cons r rs ih => rw [List.map_cons, massL, mass_q, ih, List.flatten_cons, List.map_append, massL_append, List.length_cons]; omega
  have h1 := runsL_length same xs
  have h2 := length_massL (xs.map e)
  rw [List.length_map] at h2
  rw [mass_q, mass_q, all, runsL_flatten]; omega

/-- **That the mu answers so within a tariff is steady**, where the tariff is the library's over one that is fair to the
functions of values and says enough of rmap:runs and implode. -/
theorem paying_steady {G : Tariff} (hB : OnBase defs) (hG : FairGiven G)
    (hr : ∀ n, 165 + 361 * n ≤ G.steps "rmap:runs" n ∧ 2 * n ≤ G.size "rmap:runs" n)
    (hi : ∀ n, 1 ≤ G.steps "implode" n ∧ 1 + n + n * n ≤ G.size "implode" n) (rounds M : Nat) :
    Steady (paying defs reg (library G) rounds M) :=
  have hp : Paid defs (library G) := ⟨hB, library_fair hG⟩
  { toWay := .runs hB hG
    same := fun h h' => Option.some.inj (Eq.trans (Eq.symm h.ans) h'.ans)
    runs := fun {α} name enc xs few => by
      obtain ⟨k, le, h⟩ := runs_steps (reg := reg) hB name enc xs few
      have len : xs.length ≤ mass (.q (xs.map fun x => .q [.a (name x), enc x])) := by
        have := length_massL (xs.map fun x => Obj.q [.a (name x), enc x])
        rw [List.length_map] at this; rw [mass_q]; omega
      refine ⟨k, h, ?_, ?_⟩
      · have := iotaK_le xs.length
        have := (hr (mass (.q (xs.map fun x => .q [.a (name x), enc x])))).1
        show k ≤ (library G).steps "rmap:runs" _
        rw [(library_of (G := G) (p := "rmap:runs") (by decide)).1]
        simp only [runsK] at le; omega
      · show _ ≤ (library G).size "rmap:runs" _
        rw [(library_of (G := G) (p := "rmap:runs") (by decide)).2]
        exact Nat.le_trans (runs_mass _ _ xs) (hr _).2
    implode := fun sep ys => by
      refine ⟨1, steps_atom hB.dedupDefs.implode (by decide) (implode_ans hB sep ys), ?_, ?_⟩
      · show 1 ≤ (library G).steps "implode" _
        rw [(library_of (G := G) (p := "implode") (by decide)).1]
        exact (hi _).1
      · show _ ≤ (library G).size "implode" _
        rw [(library_of (G := G) (p := "implode") (by decide)).2]
        refine Nat.le_trans ?_ (hi _).2
        have h1 := intercalate_length sep ys
        have h2 : mass (.q [.a sep, .q (ys.map .a)]) = 3 + sep.length + ys.length + (ys.map String.length).sum := by
          simp only [mass, massL, massL_map_texts]; omega
        rw [h2, mass]
        have h3 := Nat.mul_le_mul (show ys.length ≤ 3 + sep.length + ys.length + (ys.map String.length).sum by omega)
          (show sep.length ≤ 3 + sep.length + ys.length + (ys.map String.length).sum by omega)
        omega
    apply := fun {k x v} h => by
      obtain ⟨j, hj, h1, h2⟩ := h
      have le : mass x ≤ mass (.q [.a k, x]) := by simp only [mass, massL]; omega
      refine ⟨1 + j, ?_, ?_, Nat.le_trans h2 ((library G).sizeUp "apply" le)⟩
      · show Steps.Steps defs reg (.s "apply") (Obj.q [.a k, x]).toV _ _
        rw [toV_pair]
        exact DenK_iff.mp (by rw [kAp hB.baseDefs.base.apply, show DenK defs reg (Obj.a k).toV x.toV = some (v.toV, j) from DenK_iff.mpr hj]; rfl)
      · have := (library G).stepsUp "apply" le
        show _ ≤ (library G).steps "apply" _
        omega
    said := fun {k f x v} h r => by
      obtain ⟨a, b, takes, le⟩ := h
      obtain ⟨j, hj, h1, h2⟩ := r
      obtain ⟨i, hi, hs⟩ := takes _ _ _ hj
      obtain ⟨l1, l2, l3, l4⟩ := le (mass x)
      have := Nat.mul_le_mul_left b h1
      exact ⟨i, hs, by omega, by omega⟩
    named := fun {k f x v} e h r => by
      obtain ⟨a, b, takes, le⟩ := h
      obtain ⟨j, hj, h1, h2⟩ := r
      obtain ⟨i, hi, hs⟩ := takes _ _ _ hj
      obtain ⟨l1, l2, _, _⟩ := le (mass x)
      have := Nat.mul_le_mul_left b h1
      refine ⟨i, ?_, ?_, ?_⟩
      · show Steps.Steps defs reg (primV k) _ _ _
        rw [e]; exact hs
      · show _ ≤ (library G).steps k _; omega
      · show _ ≤ (library G).size k _; omega
    loop := fun {k f n x v} e h le r => by
      obtain ⟨a, b, takes, most⟩ := h
      obtain ⟨j, hj, hs⟩ := r.steps hp (fun h => h) (fun h => h) (test := someAt 2) rfl
      obtain ⟨i, hi, hs⟩ := takes _ _ _ hs
      obtain ⟨l1, l2⟩ := most (mass x)
      have le : n ≤ rounds := le
      have := Nat.mul_le_mul_left b (Nat.le_trans hj (roundsK_up (library G) (someAt 2) f le M))
      refine ⟨i, ?_, ?_, ?_⟩
      · show Steps.Steps defs reg (primV k) _ _ _
        rw [e]; exact hs
      · show _ ≤ (library G).steps k _; omega
      · have : mass v ≤ M := r.last
        show _ ≤ (library G).size k _; omega }

end
end Core.Reach
