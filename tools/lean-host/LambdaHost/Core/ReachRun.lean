import LambdaHost.Core.ReachCorrect

/-! # What a form answers

The evaluator's answer for a form (Ans) and how the answers of its parts give it: what a read of the store is proved
through (Core.ReachReads). -/
namespace Core.Reach
open Mu Algebra

/-! ## What a form answers -/

section
variable {defs : Defs} {reg : Reg}

/-- The evaluator answers v for a form at x. -/
def Ans (defs : Defs) (reg : Reg) (f : Form) (x v : Obj) : Prop := Den defs reg f.toV x.toV = some v.toV

variable (hd : CoreDefs defs)
include hd

theorem Ans.pure {f : Form} (hu : f.usesDedup = false) {x v : Obj} (h : evF f x = some v) : Ans defs reg f x v :=
  bridge_pure hd f hu x v h

theorem Ans.comp {f g : Form} {x u v : Obj} (hg : Ans defs reg g x u) (hf : Ans defs reg f u v) :
    Ans defs reg (.comp f g) x v := by
  simp only [Ans, Form.toV] at *
  rw [Den_comp2 hd.base, hg, Option.bind_some, hf]

theorem Ans.pair {f g : Form} {x u v : Obj} (hf : Ans defs reg f x u) (hg : Ans defs reg g x v) :
    Ans defs reg (.pair f g) x (.q [u, v]) := by
  simp only [Ans, Form.toV] at *
  rw [show V.q #[V.s "CONS", f.toV, g.toV] = form "CONS" [f.toV, g.toV] from rfl, Den_cons reg hd.base]
  simp [hf, hg]

theorem Ans.each {α : Type} {f : Form} {enc out : α → Obj} {xs : List α}
    (h : ∀ a ∈ xs, Ans defs reg f (enc a) (out a)) :
    Ans defs reg (.alpha f) (.q (xs.map enc)) (.q (xs.map out)) := by
  simp only [Ans, Form.toV, toV_q]
  rw [show V.q #[V.s "ALPHA", f.toV] = form "ALPHA" [f.toV] from rfl, Den_alpha defs reg hd.base.alpha]
  have : ((xs.map enc).map Obj.toV).mapM (Den defs reg f.toV) = some ((xs.map out).map Obj.toV) := by
    rw [List.map_map, List.map_map]
    exact mapM_map_some _ _ _ xs h
  rw [show ((xs.map enc).map Obj.toV).toArray.toList = (xs.map enc).map Obj.toV from rfl, this]
  rfl

theorem Ans.nil {x : Obj} : Ans defs reg (listF []) x (.q []) := .pure hd rfl rfl

theorem Ans.cons {f : Form} {fs : List Form} {x v : Obj} {vs : List Obj} (hf : Ans defs reg f x v)
    (hs : Ans defs reg (listF fs) x (.q vs)) : Ans defs reg (listF (f :: fs)) x (.q (v :: vs)) :=
  .comp hd (.pair hd hf hs) (.pure hd rfl (by rw [evF_prim, prim_apndl]))

theorem Ans.op {k : String} {f : Form} {x u v : Obj} (hk : (k == "dedup") = false) (hf : Ans defs reg f x u)
    (h : prim k u = some v) : Ans defs reg (op k f) x v := .comp hd hf (.pure (f := .prim k) hd hk h)

theorem Ans.bin {k : String} {f g : Form} {x a b v : Obj} (hk : (k == "dedup") = false) (hf : Ans defs reg f x a)
    (hg : Ans defs reg g x b) (h : prim k (.q [a, b]) = some v) : Ans defs reg (bin k f g) x v :=
  .op hd hk (.pair hd hf hg) h

omit hd in
theorem Ans.dedup (hd : CoreDefs defs) (hq : DedupSpec defs reg) {f : Form} {x : Obj} {xs : List Obj}
    (hf : Ans defs reg f x (.q xs)) (small : xs.length < 2 ^ 62) : Ans defs reg (Reach.op "dedup" f) x (.q (dedupL xs)) :=
  .comp hd hf (hq xs (by omega))

end

/-! ## A name that stands for a form -/

/-- A name stands for a form where the table gives it what the form means. Its definition need not be the form: the
census writes a form that recurs once, by a name of its own (Core.Share), and what it prints gives each name the meaning
of the form it was given for it (serve_means). -/
def Stands (defs : Defs) (reg : Reg) (k : String) (f : Form) : Prop :=
  Den defs reg (.s k) = Den defs reg f.toV

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

theorem Ans.cond {p f g : Form} {x v : Obj} {b : Bool} (hp : Ans defs reg p x (tv b))
    (hf : b = true → Ans defs reg f x v) (hg : b = false → Ans defs reg g x v) : Ans defs reg (.cond p f g) x v := by
  simp only [Ans, Form.toV] at *
  rw [show V.q #[V.s "COND", p.toV, f.toV, g.toV] = form "COND" [p.toV, f.toV, g.toV] from rfl,
    Den_cond defs reg hd.base.cond, hp, toV_tv]
  cases b
  · exact hg rfl
  · exact hf rfl

omit hd in
theorem Ans.named {k : String} {f : Form} {x v : Obj} (hk : primV k = .s k) (h : Stands defs reg k f)
    (hf : Ans defs reg f x v) : Ans defs reg (.prim k) x v := by
  simp only [Ans, Form.toV] at *
  rw [hk, h]
  exact hf

theorem Ans.const {o x : Obj} : Ans defs reg (.const o) x o := .pure hd rfl rfl

/-- A form over a sequence of one. -/
theorem Ans.one {f : Form} {x v : Obj} (h : Ans defs reg f x v) : Ans defs reg (.alpha f) (.q [x]) (.q [v]) :=
  .each (α := Unit) hd (xs := [()]) (enc := fun _ => x) (out := fun _ => v) fun _ _ => h

/-- A test a form answers purely decides as it does. -/
theorem Ans.when {p f g : Form} {x v : Obj} {b : Bool} (hu : p.usesDedup = false) (hp : evF p x = some (tv b))
    (hf : b = true → Ans defs reg f x v) (hg : b = false → Ans defs reg g x v) : Ans defs reg (.cond p f g) x v :=
  .cond hd (.pure hd hu hp) hf hg
end

/-! ## Facts written as objects -/

theorem obj_inj {f g : Fact} : Obj.beq f.obj g.obj = decide (f = g) := by
  apply Bool.eq_iff_iff.mpr
  rw [DS.beq_iff, decide_eq_true_eq]
  constructor
  · intro h
    simp only [Fact.obj, Obj.q.injEq, List.cons.injEq, Obj.a.injEq] at h
    refine Prod.ext h.1 ?_
    have := congrArg (List.map fun o => match o with | Obj.a s => s | _ => "") h.2
    simpa [List.map_map, Function.comp_def] using this
  · rintro rfl; rfl

theorem except_emb {α : Type} [DecidableEq α] {enc : α → Obj} (h : ∀ x y, Obj.beq (enc x) (enc y) = decide (x = y))
    (xs ys : List α) : except (xs.map enc) (ys.map enc) = (xs.filter fun x => !decide (x ∈ ys)).map enc := by
  rw [except, List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by simp only [Function.comp_apply, any_beq_emb enc h]

theorem each_ev {α : Type} {f : Form} {enc out : α → Obj} {xs : List α} (h : ∀ a ∈ xs, evF f (enc a) = some (out a)) :
    evF (.alpha f) (.q (xs.map enc)) = some (.q (xs.map out)) := by
  rw [evF_alpha, mapM_map_some _ _ out xs h]; rfl

theorem keyed_find {α : Type} (L : List α) (key : α → Obj) (rest : α → List Obj) (hn : L.length < 2 ^ 62) (k : Obj) :
    prim "theta:at_key" (.q [k, Sql.keyed (L.map fun d => .q (key d :: rest d))]) =
      some (.q ((L.filter fun d => Obj.beq (key d) k).map fun d => .q (key d :: rest d))) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (L.map fun d => .q (key d :: rest d))
    (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using hn)
  rw [Sql.keyed, hix, Option.getD_some, JoinForm.prim_atKey, (hk k).1, List.filter_map]
  rfl

end Core.Reach
