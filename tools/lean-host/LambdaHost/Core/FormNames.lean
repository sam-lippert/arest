import LambdaHost.Core.CostLayers
import LambdaHost.Core.ChangeApp

/-! # What the definitions of an app name

A definition asks others by their names. Those of an app stand in layers: what reads a state asks the store alone; what the
mandatory constraints owe asks that too; and every other definition of a fact type, a constraint or an aggregate asks those
two. So each is counted once those below it are. -/
namespace Core.Reach

/-- Every operation that a form names is one of these. -/
def Names (K : String → Prop) (f : Form) : Prop := ∀ p ∈ Form.names f, K p

namespace Names
variable {K : String → Prop} {f g h : Form}
theorem prim {p : String} (k : K p) : Names K (.prim p) := fun q hq => by rw [List.mem_singleton.mp hq]; exact k
theorem sel {n : Nat} : Names K (.sel n) := fun _ h => by cases h
theorem const {c : Obj} : Names K (.const c) := fun _ h => by cases h
theorem comp (a : Names K f) (b : Names K g) : Names K (.comp f g) := fun p hp => (List.mem_append.mp hp).elim (a p) (b p)
theorem pair (a : Names K f) (b : Names K g) : Names K (.pair f g) := fun p hp => (List.mem_append.mp hp).elim (a p) (b p)
theorem alpha (a : Names K f) : Names K (.alpha f) := a
theorem filter (a : Names K f) : Names K (.filter f) := a
theorem iter {n : Nat} (a : Names K f) : Names K (.iter n f) := a
theorem insert (a : Names K f) : Names K (.insert f) := a
theorem cond (a : Names K f) (b : Names K g) (c : Names K h) : Names K (.cond f g h) := fun p hp =>
  (List.mem_append.mp hp).elim (fun hp => (List.mem_append.mp hp).elim (a p) (b p)) (c p)
theorem up {K' : String → Prop} (k : ∀ p, K p → K' p) (a : Names K f) : Names K' f := fun p hp => k p (a p hp)
theorem ite {c : Prop} [Decidable c] (a : Names K f) (b : Names K g) : Names K (if c then f else g) := by split <;> assumption

theorem listF : ∀ {fs : List Form}, (∀ f ∈ fs, Names K f) → K "apndl" → Names K (Core.listF fs)
  | [], _, _ => const
  | f :: fs, h, k => comp (prim k) (pair (h f List.mem_cons_self) (listF (fun f hf => h f (List.mem_cons_of_mem _ hf)) k))
theorem catF : ∀ {fs : List Form}, (∀ f ∈ fs, Names K f) → K "concat" → Names K (Core.catF fs)
  | [], _, _ => const
  | f :: fs, h, k => comp (prim k) (pair (h f List.mem_cons_self) (catF (fun f hf => h f (List.mem_cons_of_mem _ hf)) k))

/-- A function that a model gives names what a function may use, and no more. -/
theorem within (k : ∀ p ∈ Fn.allowed, K p) : ∀ f : Form, Names K (Fn.within f)
  | .prim p => by
    unfold Fn.within; split
    · rename_i h; exact prim (k p (List.contains_iff_mem.mp h))
    · exact sel
  | .sel _ => sel
  | .const _ => const
  | .comp f g => comp (within k f) (within k g)
  | .pair f g => pair (within k f) (within k g)
  | .alpha f => alpha (within k f)
  | .filter f => filter (within k f)
  | .cond p f g => cond (within k p) (within k f) (within k g)
  | .iter _ f => iter (within k f)
  | .insert f => insert (within k f)
end Names

set_option hygiene false in
/-- Names of a form by its parts, where k says that the library's are among them. -/
macro "form_names" : tactic => `(tactic| repeat' first
  | assumption
  | exact Names.sel
  | exact Names.const
  | (refine Names.prim ?_; first | assumption | exact k _ (by decide +kernel))
  | refine Names.listF ?_ (k _ (by decide +kernel))
  | refine Names.catF ?_ (k _ (by decide +kernel))
  | exact fun _ h => absurd h List.not_mem_nil
  | refine Names.comp ?_ ?_
  | refine Names.pair ?_ ?_
  | refine Names.alpha ?_
  | refine Names.filter ?_
  | refine Names.insert ?_
  | refine Names.iter ?_
  | refine Names.cond ?_ ?_ ?_
  | refine Names.ite ?_ ?_
  | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

section
variable {K : String → Prop} (k : ∀ p ∈ basic, K p)
include k

omit k in
/-- The operations of a form that is written out are found by looking. -/
theorem names_closed {f : Form} (k : ∀ p ∈ basic, K p) (h : (Form.names f).all (fun p => decide (p ∈ basic)) = true) : Names K f :=
  fun p hp => k p (of_decide_eq_true (List.all_eq_true.mp h p hp))

theorem names_fold (o : Agg.AggOp) : Names K o.fold := by
  cases o with
  | «calc» f =>
    show Names K (Fn.formOf f)
    unfold Fn.formOf; split
    · refine Names.within (fun p hp => k p ?_) _
      have : ∀ p ∈ Fn.allowed, p ∈ basic := fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ ((by decide : ∀ p ∈ ["tl", "eq", "not", "and", "distl", "distr", "apndl", "id", "null", "length", "gt", "+", "*", "chars", "concat", "member"], p ∈ ours) p h))
        · exact List.mem_append_left _ (List.mem_append_right _ h)
      exact this p hp
    · exact .const
  | count => exact names_closed k (f := Agg.countF) (by decide +kernel)
  | sum => exact names_closed k (f := Agg.sumF) (by decide +kernel)
  | avg => exact names_closed k (f := Agg.avgF) (by decide +kernel)
  | max => exact names_closed k (f := Compare.maxF) (by decide +kernel)
  | min => exact names_closed k (f := Compare.minF) (by decide +kernel)

theorem names_holds (o : Join.Op) : Names K (Compare.holdsF o) := by cases o <;> exact names_closed k (by decide +kernel)
theorem names_cut (cs : List Char) : Names K (DataTypes.cutF cs) := by unfold DataTypes.cutF DataTypes.cutStep DataTypes.isOne DataTypes.oneOf; form_names
theorem names_one (cs : List Char) : Names K (DataTypes.isOne cs) := .comp (.prim (k _ (by decide +kernel))) (.pair (.prim (k _ (by decide +kernel))) .const)
theorem names_shape (s : DataTypes.Shape) : Names K s.form := by
  have null : Names K (.prim "null") := .prim (k _ (by decide +kernel))
  have uncut : Names K DataTypes.uncutF := .comp null .sel
  induction s with
  | digits n =>
    have d : Names K DataTypes.digitsF := .comp null (.filter (.comp (.prim (k _ (by decide +kernel))) (names_one k _)))
    have e : Names K (Compare.eqF (.prim "length") (.const (.n n))) := .comp (.prim (k _ (by decide +kernel))) (.pair (.prim (k _ (by decide +kernel))) .const)
    exact .cond null .const (.ite d (.cond d e .const))
  | among ts => exact .comp (.prim (k _ (by decide +kernel))) (.pair (.prim (k _ (by decide +kernel))) .const)
  | signed cs s a =>
    have id : Names K (.prim "id") := .prim (k _ (by decide +kernel))
    exact .comp a (.cond null id (.cond (.comp (names_one k cs) .sel) (.prim (k _ (by decide +kernel))) id))
  | cut cs a b ha hb => exact .comp (.cond uncut .const (.cond (.comp ha .sel) (.comp hb (.comp .sel .sel)) .const)) (names_cut k cs)
  | maybe cs a b ha hb => exact .comp (.cond (.comp ha .sel) (.cond uncut .const (.comp hb (.comp .sel .sel))) .const) (names_cut k cs)
  | either a b ha hb => exact .cond ha .const hb
theorem names_type (t : String) : Names K (DataTypes.typeF t) := by
  unfold DataTypes.typeF; split
  · exact .comp (names_shape k _) (.prim (k _ (by decide +kernel)))
  · exact .const

omit k in
theorem of_mapM {α β : Type} {g : α → Option β} : ∀ {l : List α} {out : List β}, l.mapM g = some out → ∀ y ∈ out, ∃ x ∈ l, g x = some y
  | [], out, h, y, hy => by simp at h; subst h; cases hy
  | a :: l, out, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, e⟩ := of_mapM hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-! ## The joins -/

theorem names_src (s : JoinForm.Src) : Names K (JoinForm.srcF s) := by cases s <;> (simp only [JoinForm.srcF, JoinForm.colOf, JoinForm.fieldF]; form_names)
theorem names_chk (j : Nat) (c : JoinForm.Chk) : Names K (JoinForm.chkF j c) := by
  cases c with
  | src s => have := names_src k s; simp only [JoinForm.chkF, JoinForm.eqF, JoinForm.fieldF]; form_names
  | val c => simp only [JoinForm.chkF, JoinForm.eqF, JoinForm.fieldF]; form_names
  | fresh => exact .const
theorem names_chks : ∀ (cs : List JoinForm.Chk) (j : Nat), Names K (JoinForm.chksF j cs)
  | [], _ => .const
  | c :: cs, j => by
    have a := names_chk k j c; have b := names_chks cs (j + 1)
    simp only [JoinForm.chksF]; form_names
theorem names_test (n : Nat) (cs : List JoinForm.Chk) : Names K (JoinForm.testF n cs) := by
  have a := names_chks k cs 0
  simp only [JoinForm.testF, JoinForm.eqF]; form_names
theorem names_sels {α : Type} (g : α → Nat) (xs : List α) : Names K (listF (xs.map fun x => .sel (g x))) :=
  .listF (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact .sel) (k _ (by decide +kernel))
theorem names_rowKey (cs : List JoinForm.Chk) : Names K (JoinForm.rowKeyF cs) := names_sels k _ _
theorem names_factKey (cs : List JoinForm.Chk) : Names K (JoinForm.factKeyF cs) := names_sels k _ _
theorem names_index (cs : List JoinForm.Chk) : Names K (JoinForm.factIndexF cs) := by
  have := names_factKey k cs; simp only [JoinForm.factIndexF]; form_names
theorem names_byKey : Names K JoinForm.byKeyF := names_closed k (by decide +kernel)
theorem names_keyed (cs : List JoinForm.Chk) {f : Form} (h : Names K f) : Names K (JoinForm.keyedF cs f) := by
  have a := names_factKey k cs; have b := names_rowKey k cs
  unfold JoinForm.keyedF; split <;> form_names
theorem names_pairs (cs : List JoinForm.Chk) : Names K (JoinForm.legPairsF cs) := by
  have a := names_keyed k cs (f := .sel 2) .sel; have b := names_rowKey k cs; have c := names_index k cs; have d := names_byKey k
  unfold JoinForm.legPairsF; split
  · unfold pairs2F; form_names
  · unfold JoinForm.pairsKeyedF pairs2F; form_names
theorem names_legOn {rd : String → Form} (h : ∀ ft, Names K (rd ft)) (ft : String) (n : Nat) (cs : List JoinForm.Chk) : Names K (JoinForm.legOnF ft n cs rd) := by
  have a := h ft; have b := names_test k n (cs.map JoinForm.dropRow)
  simp only [JoinForm.legOnF, JoinForm.factOkF]; form_names
theorem names_keepTest (b : Bool) {f : Form} (h : Names K f) : Names K (JoinForm.keepTest b f) := .ite h (.comp (.prim (k _ (by decide +kernel))) h)
theorem names_keep (b : Bool) (cs : List JoinForm.Chk) : Names K (JoinForm.keepF b cs) := by
  have a := names_rowKey k cs; have c := names_index k cs; have d := names_byKey k; have e := names_factKey k cs
  have m : Names K (JoinForm.keepMemberF b cs) := by
    have := names_keepTest k b (f := .comp (.prim "member") (.pair (.comp (JoinForm.rowKeyF cs) (.sel 1)) (.sel 2))) (by form_names)
    simp only [JoinForm.keepMemberF]; form_names
  have n : Names K (JoinForm.keepKeyedF b cs) := by
    have := names_keepTest k b (f := .comp (.prim "theta:has_key") (.pair (.comp (JoinForm.rowKeyF cs) (.sel 1)) (.sel 2))) (by form_names)
    simp only [JoinForm.keepKeyedF]; form_names
  unfold JoinForm.keepF; split <;> form_names
theorem names_proj (S : List JoinForm.Src) : Names K (JoinForm.projF S) :=
  .listF (fun f hf => by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; exact names_src k s) (k _ (by decide +kernel))
theorem names_leg {rd : String → Form} (h : ∀ ft, Names K (rd ft)) (B : List Nat) (l : Join.Leg) : Names K (JoinForm.legForm B l rd) := by
  have on := names_legOn k h l.ft l.args.length (JoinForm.planLeg B l).1
  have keep := fun b => names_keep k b (JoinForm.planLeg B l).1
  have pos := Names.comp (.alpha (names_proj k (JoinForm.planLeg B l).2.2))
    (.comp (.filter (names_test k l.args.length (JoinForm.planLeg B l).1)) (.comp (names_pairs k (JoinForm.planLeg B l).1) on))
  unfold JoinForm.legForm
  refine .pair ?_ .sel
  split
  · exact .comp (keep false) on
  · split
    · exact .comp (keep true) on
    · exact pos
theorem names_rows (ft : String) : Names K (rowsF ft) := by unfold rowsF; form_names
theorem names_out {B : List Nat} {a : Join.Arg} {f : Form} (h : JoinForm.outF B a = some f) : Names K f := by
  cases a with
  | val c => injection h with h; subst h; exact .const
  | var i =>
    simp only [JoinForm.outF, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; exact .sel
theorem names_outs {B : List Nat} {as : List Join.Arg} {fs : List Form} (h : as.mapM (JoinForm.outF B) = some fs) : ∀ f ∈ fs, Names K f := fun f hf => by
  obtain ⟨a, _, e⟩ := of_mapM h f hf
  exact names_out k e
theorem names_cmps (B : List Nat) : ∀ cs : List Join.Comp, Names K (JoinForm.cmpsF B cs)
  | [] => .const
  | c :: cs => by
    have rest := names_cmps B cs
    have this : Names K (JoinForm.cmpF B c) := by
      unfold JoinForm.cmpF; split
      · rename_i fa fb ha hb
        have a := names_out k ha; have b := names_out k hb
        unfold JoinForm.askF; split
        · exact .comp (names_type k _) a
        · exact .comp (.comp (.prim (k _ (by decide +kernel))) (names_type k _)) a
        · exact .comp (names_holds k _) (.pair a b)
      · exact .const
    unfold JoinForm.cmpsF Compare.andF; form_names
theorem names_pass (B : List Nat) (cs : List Join.Comp) : Names K (JoinForm.passF B cs) := by
  unfold JoinForm.passF; split
  · exact .prim (k _ (by decide +kernel))
  · exact .filter (names_cmps k B cs)

end
end Core.Reach
